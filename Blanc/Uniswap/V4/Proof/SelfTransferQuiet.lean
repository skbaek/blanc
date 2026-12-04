import Blanc.Chain.ScanWindow
import Blanc.Lift.QuietFrameStorage
import Blanc.Lift.UniswapV4.PoolManager.SelfTransferSelector
import Blanc.Lift.UniswapV4.PoolManager.ManagerOps
import Blanc.Uniswap.V4.Proof.OwedCodeHistory
import Blanc.Uniswap.V4.Proof.RuleBookExecution

/-!
# The manager's transfer to itself writes no storage (`v4_self_transfer_quiet`)

Goal `blanc-uniswap-line-v1`, unit F6. When the token is the manager itself, a classified manager
transfer is a `CALL` from the manager to the manager, with value `0` and `transfer(address,uint256)`'s
calldata. From the manager's root on, that child runs the manager's runtime (its code is the stored
code of its recipient, `spawn_code_at_recipient`), which the transfer selector makes quiet: no
`SSTORE`, no message operation (`transferCalldata_quiet`), and, when it finishes, no `SELFDESTRUCT`
(`managerFrame_noDelegateOrDestruct`). So every point of the call's window (`InWindow`) holds every
storage word of the child's checkpoint (`self_transfer_window_words`): the call site, the child's
points (`quiet_points_words`), a value-free entry, and the world resumed on after the result. By the
transition lemma (`scan_window`), both points of every transition while the call is open are in its
window, so the token's balances, read from storage, do not change.

With `scan_static_keeps`, two of F6's three obligations are theorems; `v4_solvent_by_rules_of_noRoot`
proves the draft F6 statement from the remaining one, `v4_no_manager_root_caller`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.V4

/-- A value-free value transfer keeps every storage word. -/
theorem transfer_words_of_zero {m : Message} {w w' : World} (h : m.transfer w = .ok w') (hv : m.context.value = 0) :
    WordsKept w w' := fun a k => by
  rw [(transfer_storageKept h fun _ hne => absurd hv hne).2 a]

/-- **Every point of the window of a manager transfer to the manager holds the storage words of the
child's checkpoint**, for a call site at or after the manager's root. -/
theorem self_transfer_window_words {hist : History} (hcov : UnderManagerForks hist) {p : hist.Place}
    (rooted : ManagerRooted hist p) {i : hist.Place} (hpi : p ≤ i) {v : Frame.Run.Visit} {sp : Spawn}
    (hv : (hist.pt i).visit = some v) (hsp : spawnOf v = some sp)
    (hrec : v.node.start.context.recipient = manager) (hkind : sp.child.message.kind = .call)
    (htarget : sp.child.message.context.recipient = manager) (hval : sp.child.message.context.value = 0)
    {recipient : Address} {amount : U256}
    (hcd : sp.child.message.context.calldata = (wordOf selTransfer).drop 28 ++ addrWord recipient ++ amount.toBytes) :
    ∀ pt, InWindow sp pt → WordsKept sp.child.checkpoint.world pt.world := by
  obtain ⟨⟨pp, pc, hs⟩, hrun⟩ := spawnOf_valid hsp
  have hpc := Owed.manager_code_at_or_after_root hist hcov p i rooted hpi
  obtain ⟨-, hnd⟩ := hpc.2 v hv (beq_iff_eq.mpr hrec)
  have hworld := visit_world hist i.val (hist.pt i) v (getElem?_pt hist i) hv
  have hstored : v.node.start.state.world.state.getCode manager = managerCode := by
    rw [← hworld]; exact hpc.1
  have hcode : sp.child.message.context.code = managerCode :=
    spawn_code_at_recipient hs (hist.visit_noStateGas hcov.noStateGas hv) htarget managerCode_size_ne hstored
      Owed.managerCode_not_designator (fun _ => hnd.2.2) (fun _ => hnd.2.1)
  have hcp : WordsKept v.node.start.state.world sp.child.checkpoint.world :=
    WordsKept.of_state (checkpoint_call_world hs hkind).1
  -- the child's run, when it ran code, is quiet and starts entered
  have hquiet : ∀ {cr : Frame.Running} {raw : Except Fault Frame.Exit} (t : Frame.Run cr (.exit raw)),
      enter sp.child = .run cr → cr.Entered ∧ cr.context.code = managerCode ∧
        ∀ x ∈ Frame.Run.spine t, QuietNode x := by
    intro cr raw t he
    have hent := step_spawn_enter_entered hs he (hist.visit_gasMeasure_lt hv)
    have hctx := Frame.enter_run_context he
    have hcc : cr.context.code = managerCode := by rw [hctx]; exact hcode
    refine ⟨hent, hcc, fun x hx => ?_⟩
    have hq := Lift.UniswapV4.PoolManager.transferCalldata_quiet (F := ⟨cr, raw, t⟩)
      (hcc.trans Lift.UniswapV4.PoolManager.code_eq_managerCode.symm) hent.pc hent.stack
      (by rw [hctx]; exact hcd) x hx
    have hxc : x.start.context.code = Lift.UniswapV4.PoolManager.code := by
      rw [spine_context_of_mem (y := ⟨cr, raw, t⟩) hx]
      exact hcc.trans Lift.UniswapV4.PoolManager.code_eq_managerCode.symm
    unfold Lift.UniswapV4.PoolManager.quietAt at hq
    rw [← hxc] at hq
    refine ⟨fun op h => ?_, fun h => ?_⟩ <;> rw [h] at hq <;> cases hq
  intro pt hw
  rcases hw with ⟨v', hsp', hw⟩ | ⟨res, hres, hw⟩ | ⟨cr, raw, t, b, c, o, path, kept, enc, counter, he, hmem⟩
  · obtain ⟨⟨p', pc', hs'⟩, -⟩ := spawnOf_valid hsp'
    rw [hw]
    exact WordsKept.of_state (checkpoint_call_world hs' hkind).1.symm
  · rw [hw]
    cases res with
    | success out gas sg w sub trail =>
      rcases hrun with hd | ⟨cr, raw, ⟨t⟩, he, hr⟩
      · rw [hres] at hd
        exact transfer_words_of_zero ((enter_call_world hkind).2 out gas sg w sub trail hd) hval
      · obtain ⟨hent, hcc, hq⟩ := hquiet t he
        rw [hres] at hr
        obtain ⟨ex, hraw, hsettle⟩ := Except.bind_eq_ok hr.symm
        have hww := (settle_world hsettle).1 hkind
        subst hww
        rcases ex with ⟨bytes, s⟩ | ⟨bytes, s⟩ | ⟨reason, s⟩
        · have hfin : Frame.rawFinished (Frame.Run.Node.exit ⟨cr, raw, t⟩) = true := by
            show Frame.rawFinished raw = true
            rw [hraw]; rfl
          have hsd := Lift.UniswapV4.PoolManager.managerFrame_noDelegateOrDestruct (F := ⟨cr, raw, t⟩) hcc hent hfin
          exact (transfer_words_of_zero ((enter_call_world hkind).1 cr he) hval).trans
            ((quiet_points_words t raw rfl hq).2 bytes s hraw fun x hx => (hsd x hx).1)
        · simp only [settle] at hsettle; cases hsettle
        · simp only [settle] at hsettle; cases hsettle
    | revert => exact WordsKept.refl _
    | halt => exact WordsKept.refl _
  · obtain ⟨-, -, hq⟩ := hquiet t he
    exact (transfer_words_of_zero ((enter_call_world hkind).1 cr he) hval).trans
      ((quiet_points_words t raw rfl hq).1 b c o path kept true enc counter pt hmem)

/-- **`v4_self_transfer_quiet`**: while a classified manager transfer to the manager itself is the
innermost token invocation, a transition that is not an undoing does not lower the manager's
balance. -/
theorem v4_self_transfer_quiet_holds : v4_self_transfer_quiet := by
  intro hist hcov B p q rooted _ htok t role hres hcall htr
  obtain ⟨e, v, enters, ⟨inner, outer, hstack, -⟩, hat, hctx, hmatch⟩ := hcall
  cases role with
  | transfer currency recipient amount =>
    obtain ⟨hrec, -, hkind, -, -, -, -, hval, hcd⟩ := hmatch
    obtain ⟨-, -, -, -, -, -, hrecip, -⟩ := enters
    have hmem : e ∈ (B.scan hist.points p.val t.index manager).stack := by
      rw [hstack]
      exact List.mem_append_right _ List.mem_cons_self
    have hsrec : e.siteCtx.recipient = manager := by rw [hctx]; exact hrec
    obtain ⟨hpsite, -, -⟩ := B.managerSite_of_rooted rooted q.val t e hmem hsrec
    obtain ⟨spt, hspt, hsv, hsp⟩ := hat
    have hslt := (List.getElem?_eq_some_iff.mp hspt).1
    have hsv' : (hist.pt ⟨e.site, hslt⟩).visit = some v := by rw [pt_of_getElem? hspt hslt]; exact hsv
    have key := self_transfer_window_words hcov rooted (i := ⟨e.site, hslt⟩) hpsite hsv' hsp hrec hkind
      (hrecip.trans htok) hval hcd
    -- the transition's place
    have hidx : t.index = (t.index - 1) + 1 := by have := t.afterStart; omega
    have hjlt : t.index - 1 < hist.points.length := (List.getElem?_eq_some_iff.mp t.priorPoint).1
    let j : hist.Place := ⟨t.index - 1, hjlt⟩
    have hnext : hist.points[j.val + 1]? = some t.after := by rw [← hidx]; exact t.currentPoint
    have hmem' : e ∈ (scanAt manager B.token.addr (fun w => B.token.balance w manager) p.val hist.points
        j.val).stack := by
      have h : B.scan hist.points p.val t.index manager =
          scanAt manager B.token.addr (fun w => B.token.balance w manager) p.val hist.points j.val := by
        unfold RuleBook.scan
        rw [hidx, scanBefore_succ]
      rw [← h]
      exact hmem
    obtain ⟨w1, w2⟩ := scan_window manager B.token.addr _ p.val hist j t.after e hnext hmem'
    have hbefore : hist.pt j = t.before :=
      Option.some.inj ((getElem?_pt hist j).symm.trans t.priorPoint)
    rw [hbefore] at w1
    have k1 := key _ w1
    have k2 := key _ (w2 hres)
    have heq := B.token.balance_local t.before.world t.after.world fun a _ k => by rw [k1 a k, k2 a k]
    rw [heq]
  | _ => cases htr

/-- **The draft F6 statement from its remaining obligation**: the static fact and the
self-transfer obligation are theorems (`scan_static_keeps`, `v4_self_transfer_quiet_holds`). -/
theorem v4_solvent_by_rules_of_noRoot (noRoot : v4_no_manager_root_caller) : v4_solvent_by_rules :=
  v4_solvent_by_rules_of_obligations noRoot scan_static_keeps v4_self_transfer_quiet_holds

end Blanc.V4.Proof
