import Blanc.Uniswap.V4.Usdc.UpgraderCarry
import Blanc.Uniswap.V4.Usdc.PlacePoints
import Blanc.Uniswap.V4.Usdc.ProxySuccess
import Blanc.Uniswap.V4.Usdc.ChangeAdminEffect
import Blanc.Chain.DeletionWord
import Blanc.Chain.RootDeletion
import Blanc.Chain.SpawnFinished
import Blanc.Uniswap.V4.Proof.F7BeforeHook

/-! # An upgrader's deletion implies the admin is home

A root can settle an upgrader's deletion only after the upgrader successfully calls
`changeAdmin(usdcAdmin)`. If every admin-slot store in the root writes `usdcAdmin`, the
hand-back survives the rest of the deleting frame and the root's settlement.
-/

namespace Blanc.V4.Usdc.UpgraderDeath

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.V4.Headline
  Blanc.V4.Usdc Blanc.V4.Usdc.ProxyWindows Blanc.V4.Usdc.ProxyWalk Blanc.V4.Usdc.PlacePoints
  Blanc.V4.Usdc.UpgraderCarry Blanc.Lift

/-- A hand-back to the deployed proxy cannot succeed at entry as a precompile. -/
private theorem handback_runs {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn f p pc)) (hn : r.context.block.rules.stateGas = none)
    (hrec : f.message.context.recipient = usdc) (coded : (r.state.world.state.get usdc).code.size ≠ 0)
    (noCallcode : r.getOp ≠ some (.next (.message .callcode)))
    (noDelegate : r.getOp ≠ some (.next (.message .delegatecall))) :
    ∀ res, enter f ≠ .done (.ok res) := by
  obtain ⟨op, hop, spawn⟩ := spawn_opcode hs
  have hkind := (create_recipient_ne hs coded).resolve_right fun h => h hrec
  have route : f.message.disablePrecompiles = false →
      f.message.codeAddress = some f.message.context.recipient := by
    cases op with
    | call => exact Blanc.V4.Proof.call_spawn_codeAddress hn spawn
    | staticcall => exact Blanc.V4.Proof.staticcall_spawn_codeAddress hn spawn
    | callcode => exact (noCallcode hop).elim
    | delegatecall => exact (noDelegate hop).elim
    | create =>
      have h := message_create_kind r.context r.state
      rw [spawn] at h
      cases h.symm.trans hkind
    | create2 =>
      have h := message_create2_kind r.context r.state
      rw [spawn] at h
      cases h.symm.trans hkind
  intro res entry
  have small := Blanc.V4.Proof.enter_done_small route entry
  rw [hrec] at small
  exact (show ¬ usdc.toU256.toNat < 0x200 by decide +kernel) small

/-- An allowed implementation cannot make a non-admin hand-back finish. -/
def ImplAdminMiss (S : UsdcPlaceSetup) : Prop :=
  ∀ t ∈ S.impls, ∀ G : Frame.Run.Node, G.start.Entered → G.start.context.code = S.codeOf t →
    AdminSelector G.start.context → Frame.rawFinished G.exit = false

/-- A committed deletion of the upgrader leaves the USDC admin word at its home address. -/
theorem death_home {root : TopLevel.Execution} {S : UsdcPlaceSetup} {w : UsdcWindow} {codeU : ByteArray}
    (P : UsdcRootInputs S [usdcAdmin] root)
    (hca : CodesAtRoot (usdc :: S.members) S.codeOf root)
    (hent : root.running.Entered)
    (hinv : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world))
    (hup : RootCodeAt root w.upgrader codeU) (hsize : codeU.size ≠ 0) (hnd : ¬ isValidDelegation codeU)
    (keeps : UpgraderKeeps codeU) (dies : UpgraderDiesAfterHandback w codeU)
    (slots : SlotsInv w (wordsOf w.upgrader root.frame.checkpoint.world))
    (miss : ImplAdminMiss S)
    (notPre : ∀ t ∈ S.impls, ¬ root.running.context.block.rules.isPrecompile t)
    (fresh : w.upgrader ∉ root.running.state.selfDestructs)
    (del : w.upgrader ∈ settledDeleting root) :
    wordsOf usdc (settledWorld root) usdcAdminSlot.toU256 = usdcAdmin.toU256 := by
  have codeRoot := hca usdc List.mem_cons_self
  have proxySize := P.memberCodes.size_ne usdc List.mem_cons_self
  have hn := codeRoot.noStateGas
  have vi := Root.visits_at_root P hca hent hinv
  have hnVisit : ∀ F, VisitIn (rootNode root) F → F.start.context.block.rules.stateGas = none := by
    intro F hF
    rw [(Root.visit_facts P.toUsdcSetupFacts hca hent hF).2.1]
    exact hn
  have stored : ∀ F, VisitIn (rootNode root) F → ∀ x ∈ Frame.Run.spine F.run,
      x.start.state.world.state.getCode usdc = S.codeOf usdc := by
    intro F hF x hx
    have held := (Root.visit_facts P.toUsdcSetupFacts hca hent hF).2.2
    exact (spine_keep_code F.run proxySize (held usdc List.mem_cons_self)).1 x hx
  have stores : ∀ F, VisitIn (rootNode root) F → ∀ x ∈ Frame.Run.spine F.run,
      IsSStoreNode x → x.start.context.recipient = usdc → SStoreKey x = usdcAdminSlot.toU256 →
      SStoreVal x = usdcAdmin.toU256 := by
    intro F hF x hx hs hr hk
    obtain ⟨a, ha, heq⟩ := Root.admin_stores P hca hent hinv hF hx hs hr hk
    rwa [List.mem_singleton.mp ha] at heq
  refine root_deletion_word hn fresh codeRoot.depositOther ?_ ?_ ?_ ?_ del
  · intro v hv
    obtain ⟨u, hu, hfs, -, hsp, -⟩ := root_visit_on_spine codeRoot.pcZero hv
    change (v.node.start.state.world.state.getCode usdc).size ≠ 0
    rw [stored u.node ⟨u, hu, hfs, rfl⟩ v.node hsp]
    exact proxySize
  · intro v hv st hr hk
    obtain ⟨u, hu, hfs, -, hsp, -⟩ := root_visit_on_spine codeRoot.pcZero hv
    exact stores u.node ⟨u, hu, hfs, rfl⟩ v.node hsp st hr hk
  · intro v hv hr sd
    obtain ⟨u, hu, hfs, -, hsp, hctx⟩ := root_visit_on_spine codeRoot.pcZero hv
    have hU : VisitIn (rootNode root) u.node := ⟨u, hu, hfs, rfl⟩
    obtain ⟨hentU, -, -⟩ := Root.visit_facts P.toUsdcSetupFacts hca hent hU
    have hrU : u.node.start.context.recipient = w.upgrader :=
      (congrArg CallContext.recipient hctx).symm.trans hr
    have codeU' := visit_runs_code keeps hsize hnd hup hent u hu hrU
    have spineSlots := upgrader_root_spines (fun _ v h => slotsInv_update v h)
      keeps hsize hnd hup hent slots u hu hfs
    obtain ⟨c, hc, hcSp, ⟨i, j, hi, hj, hij⟩, hrecv, hsel, harg, hok⟩ :=
      dies u.node hentU (hnVisit _ hU) codeU' (arrayBound_of_spine hrU spineSlots) v.node hsp sd
    have slotsC := spineSlots _ hcSp
    rw [hrU] at hrecv harg
    change _ = wordsOf w.upgrader c.site.node.start.state.world (1 : Nat).toU256 &&& mask160 at hrecv
    change _ = wordsOf w.upgrader c.site.node.start.state.world (3 : Nat).toU256 &&& mask160 at harg
    rw [slotsC.1, mask_addr] at hrecv
    rw [slotsC.2.2.1, mask_addr] at harg
    have recv := Address.toU256_inj hrecv
    have ns := keeps u.node hentU codeU' c.site.node hcSp
    have hnC : c.site.node.start.context.block.rules.stateGas = none := by
      rw [spine_context u.node.run _ hcSp]
      exact hnVisit _ hU
    obtain ⟨pending, pc, stepC⟩ := Frame.Run.calls_step_spawn hc
    have codedC : (c.site.node.start.state.world.state.get usdc).code.size ≠ 0 := by
      change (c.site.node.start.state.world.state.getCode usdc).size ≠ 0
      rw [stored _ hU _ hcSp]
      exact proxySize
    obtain ⟨rc, hf, hcNode, kept⟩ := call_ranAt hc hi hj hij hok
      (handback_runs stepC hnC recv codedC ns.2.2 ns.2.1)
    let G := rc.childNode
    have hG : VisitIn (rootNode root) G := visitIn_child hU rc.node_mem rfl
    obtain ⟨hentG, blockG, heldG⟩ := Root.visit_facts P.toUsdcSetupFacts hca hent hG
    have ctxG : G.start.context = c.child.message.context := by
      change rc.cr.context = _
      rw [Frame.enter_run_context rc.entered, hf]
    have recvG : G.start.context.recipient = usdc := by rw [ctxG]; exact recv
    have selG : selW G.start.context = selChangeAdmin := by rw [ctxG]; exact hsel
    have codeG : G.start.context.code = proxyCode := by
      rw [ctxG]
      exact spawn_code_at_recipient stepC hnC recv
        (P.proxyOf ▸ proxySize) ((stored _ hU _ hcSp).trans P.proxyOf)
        (P.proxyOf ▸ P.memberCodes.not_designator usdc List.mem_cons_self)
        (fun _ => ns.2.2) (fun _ => ns.2.1)
    have finG : Frame.rawFinished G.exit = true :=
      Frame.finished_of_settlementCommits ((succeeded_bind_settle rc.f rc.raw).symm.trans kept)
    have invG : UsdcInv S.impls S.admins (wordsOf usdc G.start.state.world) := by
      obtain ⟨visitG, hvisitG, -, hvG⟩ := hG
      exact hvG ▸ (vi _ hvisitG).1
    obtain ⟨t, ht, htWord⟩ := invG.1
    have implG : implW G.start.context G.start.state.world = t.toU256 := by
      unfold implW
      rw [recvG]
      exact htWord
    have codeT := heldG t (List.mem_cons_of_mem _ (P.implsMembers t ht))
    have callerG := ProxySuccess.proxy_caller_admin_at codeG hentG (hnVisit _ hG) (.inl selG) finG
      implG (by rw [blockG]; exact notPre t ht)
      (codeT ▸ P.memberCodes.not_designator t (List.mem_cons_of_mem _ (P.implsMembers t ht)))
      (fun V ent code sel => miss t ht V ent (code.trans codeT) sel)
    have codedG : ∀ n ∈ Frame.Run.spine G.run,
        (n.start.state.world.state.getCode G.start.context.recipient).size ≠ 0 := by
      intro n hn
      rw [recvG, stored G hG n hn]
      exact proxySize
    have rcCoded : (rc.r.state.world.state.get usdc).code.size ≠ 0 := by
      change (rc.node.start.state.world.state.get usdc).code.size ≠ 0
      rwa [hcNode]
    obtain ⟨e, raw, back⟩ := rc.returned_kept rcCoded kept
    have wordG := ChangeAdminEffect.changeAdmin_effect codeG hentG (hnVisit _ hG) selG callerG codedG e raw finG
    rw [recvG, ctxG, harg] at wordG
    have nextWord : wordsOf usdc rc.state.world usdcAdminSlot.toU256 = usdcAdmin.toU256 :=
      (congrFun (words_eq_of_storage back.storage) usdcAdminSlot.toU256).trans wordG
    have nextCode : (rc.state.world.state.getCode usdc).size ≠ 0 := by
      have next := List.mem_of_getElem? rc.next_onSpine
      exact (stored _ hU _ next) ▸ proxySize
    exact spine_suffix_word hnVisit stores hU rc.next_onSpine hj (by omega) nextCode nextWord
  · intro v hv hs hvWord
    have frame : VisitIn (rootNode root) v.node := ⟨v, hv, hs, rfl⟩
    have visit : OnVisit (rootNode root) v.node := ⟨_, frame, spine_self_mem _⟩
    have code := stored _ frame _ (spine_self_mem _)
    exact (place_carry_frameD (onVisit_word_rules hnVisit stores) proxySize v.node visit code hvWord).2.1

end Blanc.V4.Usdc.UpgraderDeath
