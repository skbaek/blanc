import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanRequest

/-!
# The request carry (C2, unit U6, part 2b)

Goal `blanc-uniswap-line-v1`, C2 unit U6, part 2. From the weak invariant `Wk` where a frame of
the owner's request starts (`ReqFrm`), `Wk` holds where the frame finishes, and every outside call
that the frame, or a frame of the two contracts reached from it by calls, tried is `Good`
(`requestCarry`). Outside calls are crossed by `OutsideCrossF`, proved in part 3 by the
integrity carry rebased at the call's start.

The children of a request frame that run the two contracts are request frames
(`ReqFrm.child`): a frame of the position manager is entered with the removal, the callback
request, the bundle's legs, or an entry no row licenses (F1, H-unlock, H-multi, F2, H-fwd, C3a);
a frame of the manager sent `unlock` by the position manager runs `unlockRequest` of the
removal's actions (F1 and H-unlock).

`OutsideCrossF` asks for the child's finished exit; it takes the place of part 2a's
`OutsideCross`, whose children were not tied to their call's success.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **The crossing rule for an outside call, at a child that finishes**: a call to outside code
whose child finishes, listed in the span's run with what the child did, under the premises
`Prem` of its inside, entered where `Wk` holds: the integrity invariant rebased at the child's
start holds at the child's exit, and inside it nobody new may act and whoever may act leaves the
position the same. -/
def OutsideCrossF (hist : History) (run : List Item) (read : World) (t : U256)
    (Prem : CallMade → Prop) : Prop :=
  ∀ (G : Frame.Run.Node) (made : Call) (after : World), FrameEntryFacts G →
    G.start.state.world.state.getCode Posm.addr = Posm.code →
    made.message.context = G.start.context → made.start = G.start.state.world →
    ¬ Lp.Ours G.start.context → Frame.rawFinished G.exit = true → succeeded made.result = true →
    Item.call made (did G.run) after ∈ everywhere run → Prem ⟨made, did G.run, after⟩ →
    Wk hist run read t G.start.state.world →
    (∀ e, G.exit = .ok e → IntegrityInvIn hist run G.start.state.world t e.state.world) ∧
      NobodyNewIn hist read t run (did G.run) ∧ LeftTheSame t (did G.run)

/-- **What the request carry assumes**: the walk facts, the manager's facts over the span's run,
the code fact, the reading's position, and the crossing rule. -/
structure ReqCore (hist : History) (run : List Item) (read : World) (t : U256) (deadline : Nat)
    (acts : List PosmAction) (Prem : CallMade → Prop) : Prop where
  rules : PosmFrameRules
  spares : PosmRequestSpares
  unlockEntry : PosmUnlockEntry
  unlockForwards : PosmUnlockForwards
  multicall : PosmMulticallDelegates
  self : PosmCallsSelfOutsideRows
  forwards : ForwardsHyp run
  callsBack : ManagerCallsBackToUnlocker run
  codeRuns : PosmCodeRunsIn run
  exists_ : Lp.owner read t ≠ 0
  keyFiled : KeyFiled read t
  ownerApart : PosmSlotsApart hist read t (Lp.owner read t) run
  actsSpare : ∀ act ∈ acts, act.Spares
  cross : OutsideCrossF hist run read t Prem

theorem selModifyLiquidities_mem_rows : selModifyLiquidities ∈ allRows := by decide +kernel

theorem selMulticall_mem_rows : selMulticall ∈ allRows := by decide +kernel

namespace ReqFrm

variable {hist : History} {run : List Item} {read : World} {t : U256} {deadline : Nat}
  {acts : List PosmAction} {Prem : CallMade → Prop} {F : Frame.Run.Node}

/-- A frame of the position manager inside the request meets the step rule's hypotheses. -/
theorem posmHypsCore (frm : ReqFrm run t deadline acts Prem F)
    (core : ReqCore hist run read t deadline acts Prem) (recipient : F.start.context.recipient = Posm.addr) :
    PosmReqHyps hist run read t deadline acts F :=
  have frame := frm.scope.posmFrame recipient
  ⟨core.rules F, core.spares, frame, allStaticProtectedKept F, frm.facts.frameSized_core,
    fun _ apartA => frame.preApart_of_seen apartA (.inr frm.hashSeen), core.exists_, core.keyFiled,
    core.ownerApart, core.actsSpare, frm.posm recipient, frm.lockKept core.rules core.codeRuns,
    frm.scope.posmCodedStart⟩

/-- A request frame of the position manager that sends `unlock` to the manager runs the removal,
and so sends `unlockRequest` of its actions (F1, H-unlock). -/
theorem unlockSent (frm : ReqFrm run t deadline acts Prem F)
    (core : ReqCore hist run read t deadline acts Prem) (recipient : F.start.context.recipient = Posm.addr)
    {n : Frame.Run.Node} {sp : Spawn} (member : n ∈ Frame.Run.spine F.run) (spawn : nodeSpawn n = some sp)
    (toManager : sp.child.message.context.recipient = manager)
    (sel : calldataSelector sp.child.message.context.calldata = selUnlockSent) :
    sp.child.message.context.calldata = unlockRequest acts := by
  have frame := frm.scope.posmFrame recipient
  have static := allStaticProtectedKept F
  have sized := frm.facts.frameSized_core
  have entry := core.unlockEntry F frame static sized n sp member spawn toManager sel
  unfold entrySelector at entry
  rcases frm.posm recipient with h | h | h | h | h
  · exact core.unlockForwards F frame static sized deadline acts h n sp member spawn toManager sel
  · rw [h, callbackRequest_selector] at entry
    exact absurd entry (by decide +kernel)
  · rw [h, bundle_selector] at entry
    exact absurd entry (by decide +kernel)
  · rw [h, unsubscribeCall_selector] at entry
    exact absurd entry (by decide +kernel)
  · unfold entrySelector at h
    rw [entry] at h
    exact absurd selModifyLiquidities_mem_rows h

/-- **The children of a request frame that run the two contracts are request frames.** A child of
the position manager: under a `multicall` parent, one of the bundle's legs (H-multi); under another
parent of the position manager, an entry no row licenses (F2); under a manager parent,
`unlockCallback` or an entry no row licenses (H-fwd (ii)), and with `unlockCallback` the manager
parent serves the position manager's `unlock` (C3a), so forwards the callback request of the
removal's actions (H-fwd (i)). A child of the manager sent `unlock` by the position manager has a
parent of the position manager (the manager's code makes no `DELEGATECALL`), which runs the
removal (F1, H-unlock). -/
theorem child (frm : ReqFrm run t deadline acts Prem F) (core : ReqCore hist run read t deadline acts Prem)
    {n : Frame.Run.Node} (member : n ∈ Frame.Run.spine F.run) {f : Frame} {p : Pending} {pc : Nat}
    {cr : Frame.Running} {raw : Except Fault Frame.Exit} (stepped : step n.start = .ok (.spawn f p pc))
    (entered : enter f = .run cr) (childRun : Frame.Run cr (.exit raw)) {sp : Spawn}
    (spawn : nodeSpawn n = some sp) (spChild : sp.child = f)
    {made : Call} {inside : List Item} {after : World}
    (listed : Item.call made inside after ∈ everywhere run)
    (caller : made.caller = some n.start.context) (message : made.message = f.message)
    (ours : Lp.Ours f.message.context) (view : ViewIn run (tried childRun))
    (prem : PremIn Prem (tried childRun)) :
    ReqFrm run t deadline acts Prem ⟨cr, raw, childRun⟩ := by
  subst spChild
  have ctxC : cr.context = sp.child.message.context := Frame.enter_run_context entered
  have ctxP : n.start.context = F.start.context := spine_context F.run n member
  have coded : (n.start.state.world.state.get Posm.addr).code.size ≠ 0 := frm.scope.posmCoded member
  have static := allStaticProtectedKept F
  have sized := frm.facts.frameSized_core
  refine ⟨frm.facts.childAt member childRun stepped entered, ?_, ?_, ?_, ?_, view, prem⟩
  · change (cr.state.world.state.get Posm.addr).code = Posm.code
    rw [(enter_code stepped coded).1 cr entered]
    exact frm.scope.posmAt member
  · change Lp.Ours cr.context
    rw [ctxC]
    exact ours
  · intro recipient
    change cr.context.recipient = Posm.addr at recipient
    rw [ctxC] at recipient
    unfold PosmTreeClass entrySelector
    change cr.context.calldata = _ ∨ cr.context.calldata = _ ∨ cr.context.calldata = _ ∨
      cr.context.calldata = _ ∨ calldataSelector cr.context.calldata ∉ allRows
    rw [ctxC]
    by_cases parent : F.start.context.recipient = Posm.addr
    · have frame := frm.scope.posmFrame parent
      by_cases multi : entrySelector F = selMulticall
      · have isBundle : F.start.context.calldata =
            bundle (unsubscribeCall t) (actionsRequest (.unlocking deadline) acts) := by
          unfold entrySelector at multi
          rcases frm.posm parent with h | h | h | h | h
          · rw [h, actionsRequest_selector] at multi
            exact absurd multi (by decide +kernel)
          · rw [h, callbackRequest_selector] at multi
            exact absurd multi (by decide +kernel)
          · exact h
          · rw [h, unsubscribeCall_selector] at multi
            exact absurd multi (by decide +kernel)
          · unfold entrySelector at h
            rw [multi] at h
            exact absurd selMulticall_mem_rows h
        rcases core.multicall F frame static sized _ _ isBundle n sp member spawn with h | h
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inl h
      · exact .inr (.inr (.inr (.inr (core.self F frame static sized multi n sp member spawn recipient))))
    · have mgr : F.start.context.recipient = manager := by
        rcases frm.ours with ⟨m, -⟩ | ⟨q, -⟩
        · exact m
        · exact absurd q parent
      have code := frm.facts.executes mgr
      have fwd := core.forwards made inside after listed n.start.context caller (by rw [ctxP]; exact mgr)
        (by rw [ctxP]; exact code)
      rw [message] at fwd
      rcases fwd.2 recipient with cb | out
      · obtain ⟨unlockSel, recipEq⟩ := core.callsBack made inside after listed n.start.context caller
          (by rw [ctxP]; exact mgr) (by rw [ctxP]; exact code) (by rw [message]; exact cb)
        rw [message] at recipEq
        rw [ctxP] at unlockSel recipEq
        have req := frm.mgr mgr (by unfold senderOf; exact recipEq.symm.trans recipient) unlockSel
        exact .inr (.inl (fwd.1 acts (by rw [ctxP]; exact req) cb))
      · exact .inr (.inr (.inr (.inr out)))
  · intro recipient sender sel
    change cr.context.recipient = manager at recipient
    change cr.context.caller = Posm.addr at sender
    change calldataSelector cr.context.calldata = selUnlockSent at sel
    change cr.context.calldata = unlockRequest acts
    rw [ctxC] at recipient sender sel ⊢
    have noGas : n.start.context.block.rules.stateGas = none := by
      rw [ctxP]
      exact frm.facts.noStateGas
    obtain ⟨op, hop, route⟩ := step_spawn_callerRoute stepped noGas
    have parent : F.start.context.recipient = Posm.addr := by
      rcases route with callerEq | ⟨hd, -, recipEq⟩
      · rw [← ctxP, ← callerEq]
        exact sender
      · exfalso
        subst hd
        have mgrP : F.start.context.recipient = manager := by
          rw [← ctxP, ← recipEq]
          exact recipient
        exact (code_spine_safe (a := manager) (code := managerCode) frm.facts.entered.pc frm.facts.executes
          n member (by rw [ctxP]; exact mgrP)).2.1 hop
    exact frm.unlockSent core parent member spawn recipient sel

end ReqFrm


/-! ## The step rules for the weak invariant, in any request frame -/

section
variable {hist : History} {run : List Item} {read : World} {t : U256} {deadline : Nat}
  {acts : List PosmAction} {Prem : CallMade → Prop} {F : Frame.Run.Node}

theorem innerView_ours {made : Call} (inside : List Item) (ours : Lp.Ours made.message.context) :
    innerView made inside = keeping Lp.Ours inside := by
  unfold innerView
  rw [ite_eq_left ours]

theorem innerView_failed {made : Call} (inside : List Item) (out : ¬ Lp.Ours made.message.context)
    (failed : ¬ succeeded made.result = true) : innerView made inside = [] := by
  unfold innerView
  rw [ite_eq_right out, ite_eq_right failed]

theorem innerView_kept {made : Call} {cr : Frame.Running} {raw : Except Fault Frame.Exit}
    (childRun : Frame.Run cr (.exit raw)) (out : ¬ Lp.Ours made.message.context)
    (kept : succeeded made.result = true) (finished : Frame.rawFinished raw = true) :
    innerView made (tried childRun) = did childRun := by
  unfold innerView
  rw [ite_eq_right out, ite_eq_left kept]
  exact keeping_never_tried childRun fun _ exited => by cases exited; exact finished

/-- `next`, in any request frame. -/
theorem ReqFrm.wkNext (frm : ReqFrm run t deadline acts Prem F)
    (core : ReqCore hist run read t deadline acts Prem) {i : Nat} (c : NextAt F i)
    (upTo : SpineUpTo (Wk hist run read t) F i) : Wk hist run read t c.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have ctx : c.r.context = F.start.context := spine_context F.run node member
  by_cases recipient : F.start.context.recipient = Posm.addr
  · exact (frm.posmHypsCore core recipient).next c upTo
  · exact (upTo i (Nat.le_refl i) node c.onSpine).of_posm
      (c.sload_other (frm.scope.posmCoded member) (by rw [ctx]; exact recipient))

/-- `halt`, in any request frame. -/
theorem ReqFrm.wkHalt (frm : ReqFrm run t deadline acts Prem F) {i : Nat} (c : HaltAt F i)
    (upTo : SpineUpTo (Wk hist run read t) F i) :
    ∀ e, c.out = .ok e → Frame.rawFinished c.out = true → Wk hist run read t e.state.world := by
  intro e exited finished
  let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have ctx : c.r.context = F.start.context := spine_context F.run node member
  have safe : c.r.context.recipient ≠ Posm.addr ∨ c.r.getOp ≠ some (.halt .selfdestruct) := by
    by_cases recipient : F.start.context.recipient = Posm.addr
    · exact .inr ((frm.scope.posmFrame recipient).not_selfdestruct member)
    · exact .inl (by rw [ctx]; exact recipient)
  have storage := c.storage_kept (protected_of_code (frm.scope.posmCoded member)) safe e exited finished
  exact (upTo i (Nat.le_refl i) node c.onSpine).of_posm fun k => by unfold sload; rw [storage]

end

/-! ## The request carry -/

/-- **The crossing rule, with more said of the child's inside**: `OutsideCrossF`'s conclusion and
`Extra` of what the child did. -/
def OutsideCrossFX (hist : History) (run : List Item) (read : World) (t : U256)
    (Prem : CallMade → Prop) (Extra : List Item → Prop) : Prop :=
  ∀ (G : Frame.Run.Node) (made : Call) (after : World), FrameEntryFacts G →
    G.start.state.world.state.getCode Posm.addr = Posm.code →
    made.message.context = G.start.context → made.start = G.start.state.world →
    ¬ Lp.Ours G.start.context → Frame.rawFinished G.exit = true → succeeded made.result = true →
    Item.call made (did G.run) after ∈ everywhere run → Prem ⟨made, did G.run, after⟩ →
    Wk hist run read t G.start.state.world →
    ((∀ e, G.exit = .ok e → IntegrityInvIn hist run G.start.state.world t e.state.world) ∧
      NobodyNewIn hist read t run (did G.run) ∧ LeftTheSame t (did G.run)) ∧ Extra (did G.run)

/-- The crossing rule gives the one with nothing more said. -/
theorem OutsideCrossF.toX {hist : History} {run : List Item} {read : World} {t : U256}
    {Prem : CallMade → Prop} (cross : OutsideCrossF hist run read t Prem) :
    OutsideCrossFX hist run read t Prem (fun _ => True) :=
  fun G made after facts stored ctx start out finished ok listed prem wk =>
    ⟨cross G made after facts stored ctx start out finished ok listed prem wk, trivial⟩

/-- **An outside call `Good`, with `Extra` of its inside.** -/
abbrev GoodAnd (hist : History) (run : List Item) (read : World) (t : U256) (Extra : List Item → Prop)
    (c : CallMade) : Prop :=
  Good hist run read t c ∧ Extra c.inside

/-- **The request carry, with what more the crossing rule says of an outside call's inside.** In a
request frame entered where `Wk` holds: `Wk` holds at its finished exit, and every outside call
that it, or a request frame it reaches, tried is `Good` and its inside meets `Extra`, given a
crossing rule that concludes `Extra` of what the child did (`OutsideCrossFX`) and `Extra` of
nothing. -/
theorem requestCarryX {hist : History} {run : List Item} {read : World} {t : U256} {deadline : Nat}
    {acts : List PosmAction} {Prem : CallMade → Prop} {Extra : List Item → Prop}
    (core : ReqCore hist run read t deadline acts Prem) (cross : OutsideCrossFX hist run read t Prem Extra)
    (extraNil : Extra []) :
    ∀ F, ReqFrm run t deadline acts Prem F → Wk hist run read t F.start.state.world →
      (∀ e, F.exit = .ok e → Frame.rawFinished F.exit = true → Wk hist run read t e.state.world) ∧
        PremIn (GoodAnd hist run read t Extra) (tried F.run) := by
  suffices main : ∀ n : Frame.Run.Node, ∀ F i, ReqFrm run t deadline acts Prem F →
      (Frame.Run.spine F.run)[i]? = some n → SpineUpTo (Wk hist run read t) F i →
      ViewIn run (tried n.run) → PremIn Prem (tried n.run) →
      (∀ e, n.exit = .ok e → Frame.rawFinished n.exit = true → Wk hist run read t e.state.world) ∧
        PremIn (GoodAnd hist run read t Extra) (tried n.run) from
    fun F frm wk => main F F 0 frm (spine_zero_node F) (SpineUpTo.zero wk) frm.view frm.prem
  intro n
  induction n using Frame.Run.Node.strongRec with
  | step n ih =>
  intro F i frm at_ upTo view prem
  have member : n ∈ Frame.Run.spine F.run := List.mem_of_getElem? at_
  have wkHere : Wk hist run read t n.start.state.world := upTo i (Nat.le_refl i) n at_
  have coded := frm.scope.posmCoded member
  have mcoded := frm.scope.managerCoded member
  rcases n with ⟨r, out, nrun⟩
  cases nrun with
  | halt stepped =>
    rw [tried]
    exact ⟨frm.wkHalt ⟨r, out, stepped, at_⟩ upTo, PremIn.cons_step premIn_nil⟩
  | next stepped rest =>
    rw [tried] at view prem ⊢
    have wkNext := frm.wkNext core ⟨r, _, _, out, stepped, rest, at_⟩ upTo
    have at' := spine_succ_of_parentNext (m := ⟨_, out, rest⟩) at_ rfl
    have restIH := ih ⟨_, out, rest⟩ (.single List.mem_cons_self) F (i + 1) frm at'
      (upTo.succ at' wkNext) view.of_step prem.of_step
    exact ⟨restIH.1, PremIn.cons_step restIH.2⟩
  | @callDone _ f pending pc result state _ stepped entered returned rest =>
    rw [tried] at view prem ⊢
    let c : DoneAt F i := ⟨r, f, pending, pc, result, state, out, stepped, entered, returned, rest, at_⟩
    obtain ⟨-, kept⟩ := c.kept
    have kp := kept Posm.addr (.inr coded)
    have km := kept manager (.inr mcoded)
    have wkAfter : Wk hist run read t state.world := wkHere.of_posm kp.sload_eq
    have same : SameBooks f.enteredWorld state.world :=
      ⟨fun k => (kp.sload_eq k).trans
          (callDone_entry_words (a := Posm.addr) (n := ⟨r, out, .callDone stepped entered returned rest⟩) rfl k).symm,
        fun k => (km.sload_eq k).trans
          (callDone_entry_words (a := manager) (n := ⟨r, out, .callDone stepped entered returned rest⟩) rfl k).symm⟩
    have at' := spine_succ_of_parentNext (m := ⟨_, out, rest⟩) at_ rfl
    have restIH := ih ⟨_, out, rest⟩ (.single List.mem_cons_self) F (i + 1) frm at'
      (upTo.succ at' wkAfter) view.of_step.of_call.2.2 prem.of_step.of_call.2.2
    refine ⟨restIH.1, PremIn.cons_step (PremIn.cons_call (fun _ => ?_) (fun _ => premIn_nil) restIH.2)⟩
    rw [innerView_nil]
    exact ⟨good_of_sameBooks same, extraNil⟩
  | @callDoneEnd _ f pending pc result out' stepped entered returned =>
    rw [tried]
    refine ⟨fun e _ finished => ?_, PremIn.cons_step (PremIn.cons_call (fun _ => ?_) (fun _ => premIn_nil) premIn_nil)⟩
    · change Frame.rawFinished out = true at finished
      rw [resumeCaller_error_rawFinished returned] at finished
      cases finished
    · rw [innerView_nil]
      exact ⟨good_of_sameBooks ⟨fun _ => rfl, fun _ => rfl⟩, extraNil⟩
  | @callRan _ f pending pc cr raw state _ stepped entered childRun returned rest =>
    rw [tried] at view prem ⊢
    let c : RanAt F i :=
      ⟨r, f, pending, pc, cr, raw, state, out, stepped, entered, childRun, returned, rest, at_⟩
    have v1 := view.of_step.of_call
    have p1 := prem.of_step.of_call
    have ctxC : cr.context = f.message.context := Frame.enter_run_context entered
    have wkEnter : Wk hist run read t cr.state.world :=
      wkHere.of_posm (spawn_entry_words stepped entered coded).1
    have crossed : Wk hist run read t state.world ∧
        (¬ Lp.Ours c.made.message.context →
          GoodAnd hist run read t Extra ⟨c.made, innerView c.made (tried childRun), state.world⟩) ∧
        (Lp.Ours c.made.message.context → PremIn (GoodAnd hist run read t Extra) (tried childRun)) := by
      by_cases ours : Lp.Ours f.message.context
      · have viewC : ViewIn run (tried childRun) := by
          have h := v1.2.1
          rw [innerView_ours _ ours] at h
          exact h
        have premC := p1.2.1 ours
        have frmC := frm.child core member stepped entered childRun (sp := ⟨f, raw >>= settle f, false,
          Frame.settlementCommits f raw⟩) rfl rfl v1.1 rfl rfl ours viewC premC
        have ihC := ih ⟨cr, raw, childRun⟩ (.single List.mem_cons_self) ⟨cr, raw, childRun⟩ 0 frmC
          (spine_zero_node _) (SpineUpTo.zero wkEnter) viewC premC
        refine ⟨?_, fun h => absurd ours h, fun _ => ihC.2⟩
        by_cases kept : succeeded c.made.result = true
        · obtain ⟨e, rawEq, keptA⟩ := c.returned_kept coded kept
          exact (ihC.1 e rawEq (Frame.finished_of_settlementCommits
            ((succeeded_bind_settle f raw).symm.trans kept))).of_posm keptA.sload_eq
        · exact c.rollback_of_words (wk_readsWords hist run read t) (Bool.eq_false_iff.mpr kept) wkHere
      · refine ⟨?_, fun _ => ?_, fun h => absurd h ours⟩ <;>
          by_cases kept : succeeded c.made.result = true
        · have finished : Frame.rawFinished raw = true :=
            Frame.finished_of_settlementCommits ((succeeded_bind_settle f raw).symm.trans kept)
          have innerEq := innerView_kept childRun ours kept finished
          have listedD : Item.call c.made (did childRun) state.world ∈ everywhere run := innerEq ▸ v1.1
          have premD := innerEq ▸ p1.1 ours
          have stored : cr.state.world.state.getCode Posm.addr = Posm.code := by
            change (cr.state.world.state.get Posm.addr).code = Posm.code
            rw [(enter_code stepped coded).1 cr entered]
            exact frm.scope.posmAt member
          have outC : ¬ Lp.Ours cr.context := by rw [ctxC]; exact ours
          have over := cross ⟨cr, raw, childRun⟩ c.made state.world
            (frm.facts.childAt member childRun stepped entered) stored ctxC.symm rfl outC finished kept listedD
            premD wkEnter
          obtain ⟨e, rawEq, keptP⟩ := c.returned_kept coded kept
          exact (wkEnter.of_rebased (over.1.1 e rawEq)).of_posm keptP.sload_eq
        · exact c.rollback_of_words (wk_readsWords hist run read t) (Bool.eq_false_iff.mpr kept) wkHere
        · have finished : Frame.rawFinished raw = true :=
            Frame.finished_of_settlementCommits ((succeeded_bind_settle f raw).symm.trans kept)
          have innerEq := innerView_kept childRun ours kept finished
          have listedD : Item.call c.made (did childRun) state.world ∈ everywhere run := innerEq ▸ v1.1
          have premD := innerEq ▸ p1.1 ours
          have stored : cr.state.world.state.getCode Posm.addr = Posm.code := by
            change (cr.state.world.state.get Posm.addr).code = Posm.code
            rw [(enter_code stepped coded).1 cr entered]
            exact frm.scope.posmAt member
          have outC : ¬ Lp.Ours cr.context := by rw [ctxC]; exact ours
          have over := cross ⟨cr, raw, childRun⟩ c.made state.world
            (frm.facts.childAt member childRun stepped entered) stored ctxC.symm rfl outC finished kept listedD
            premD wkEnter
          obtain ⟨e, rawEq, keptP⟩ := c.returned_kept coded kept
          obtain ⟨e', rawEq', keptM⟩ := c.returned_kept mcoded kept
          rw [rawEq] at rawEq'
          cases rawEq'
          have same : SameBooks e.state.world state.world := ⟨keptP.sload_eq, keptM.sload_eq⟩
          rw [innerEq]
          exact ⟨⟨over.1.2.1, over.1.2.2, same.samePosition (over.1.1 e rawEq).1.1⟩, over.2⟩
        · rw [innerView_failed _ ours kept]
          obtain ⟨-, accounts⟩ := c.rollback_words (Bool.eq_false_iff.mpr kept)
          refine ⟨good_of_sameBooks ⟨fun k => ?_, fun k => ?_⟩, extraNil⟩
          · change sload Posm.addr state.world k = sload Posm.addr cr.state.world k
            rw [(spawn_entry_words stepped entered coded).1 k]
            unfold sload
            rw [(accounts Posm.addr).1]
          · change sload manager state.world k = sload manager cr.state.world k
            rw [(spawn_entry_words stepped entered mcoded).1 k]
            unfold sload
            rw [(accounts manager).1]
    have at' := spine_succ_of_parentNext (m := ⟨_, out, rest⟩) at_ rfl
    have restIH := ih ⟨_, out, rest⟩ (.single (List.mem_cons_of_mem _ List.mem_cons_self)) F (i + 1) frm
      at' (upTo.succ at' crossed.1) v1.2.2 p1.2.2
    exact ⟨restIH.1, PremIn.cons_step (PremIn.cons_call crossed.2.1 crossed.2.2 restIH.2)⟩
  | @callRanEnd _ f pending pc cr raw out' stepped entered childRun returned =>
    rw [tried] at view prem ⊢
    let made : Call := ⟨some r.context, f.message, true, cr.state.world, raw >>= settle f⟩
    have v1 := view.of_step.of_call
    have p1 := prem.of_step.of_call
    have ctxC : cr.context = f.message.context := Frame.enter_run_context entered
    have wkEnter : Wk hist run read t cr.state.world :=
      wkHere.of_posm (spawn_entry_words stepped entered coded).1
    refine ⟨fun e _ finished => ?_, PremIn.cons_step (PremIn.cons_call (made := made) (fun ours => ?_) (fun ours => ?_)
      premIn_nil)⟩
    · change Frame.rawFinished out = true at finished
      rw [resumeCaller_error_rawFinished returned] at finished
      cases finished
    · by_cases kept : succeeded made.result = true
      · have finished : Frame.rawFinished raw = true :=
          Frame.finished_of_settlementCommits ((succeeded_bind_settle f raw).symm.trans kept)
        have innerEq := innerView_kept childRun ours kept finished
        have listedD : Item.call made (did childRun) cr.state.world ∈ everywhere run := innerEq ▸ v1.1
        have premD := innerEq ▸ p1.1 ours
        have stored : cr.state.world.state.getCode Posm.addr = Posm.code := by
          change (cr.state.world.state.get Posm.addr).code = Posm.code
          rw [(enter_code stepped coded).1 cr entered]
          exact frm.scope.posmAt member
        have outC : ¬ Lp.Ours cr.context := by rw [ctxC]; exact ours
        have over := cross ⟨cr, raw, childRun⟩ made cr.state.world
          (frm.facts.childAt member childRun stepped entered) stored ctxC.symm rfl outC finished kept listedD
          premD wkEnter
        rw [innerEq]
        exact ⟨⟨over.1.2.1, over.1.2.2, samePosition_refl t cr.state.world⟩, over.2⟩
      · rw [innerView_failed _ ours kept]
        exact ⟨good_of_sameBooks ⟨fun _ => rfl, fun _ => rfl⟩, extraNil⟩
    · have viewC : ViewIn run (tried childRun) := by
        have h := v1.2.1
        rw [innerView_ours _ ours] at h
        exact h
      have premC := p1.2.1 ours
      have frmC := frm.child core member stepped entered childRun (sp := ⟨f, raw >>= settle f, false,
        Frame.settlementCommits f raw⟩) rfl rfl v1.1 rfl rfl ours viewC premC
      exact (ih ⟨cr, raw, childRun⟩ (.single List.mem_cons_self) ⟨cr, raw, childRun⟩ 0 frmC
        (spine_zero_node _) (SpineUpTo.zero wkEnter) viewC premC).2

/-- **The request carry.** In a request frame entered where `Wk` holds: `Wk` holds at its finished
exit, and every outside call that it, or a request frame it reaches, tried is `Good`. -/
theorem requestCarry {hist : History} {run : List Item} {read : World} {t : U256} {deadline : Nat}
    {acts : List PosmAction} {Prem : CallMade → Prop} (core : ReqCore hist run read t deadline acts Prem) :
    ∀ F, ReqFrm run t deadline acts Prem F → Wk hist run read t F.start.state.world →
      (∀ e, F.exit = .ok e → Frame.rawFinished F.exit = true → Wk hist run read t e.state.world) ∧
        GoodIn hist run read t (tried F.run) := by
  intro F frm wk
  obtain ⟨exits, good⟩ := requestCarryX core core.cross.toX trivial F frm wk
  exact ⟨exits, fun c member out => (good c member out).1⟩


/-! ## The crossing rule, by the integrity carry rebased at the call's start -/

/-- **What the span gives of an outside call's inside**: the accounts that may act at the reading
keep the position and let nobody in, no permit is accepted, the callers' slots are apart, and no
call to the position manager comes from the zero address. -/
def OutPrem (hist : History) (read : World) (t : U256) (run : List Item) (c : CallMade) : Prop :=
  KeptBy hist read t run c.inside ∧ NoPermitAccepted (Lp.owner read t) t c.inside ∧
    CallersSlotsApartIn hist read t run c.inside ∧ NoCallFromZero c.inside

/-- What is listed inside a listed call is listed. -/
theorem everywhere_inside :
    ∀ (items : List Item) {made : Call} {inside : List Item} {after : World},
      Item.call made inside after ∈ everywhere items → ∀ x ∈ everywhere inside, x ∈ everywhere items
  | [], _, _, _, member => by
    rw [everywhere] at member
    cases member
  | .step b :: rest, _, _, _, member => by
    rw [everywhere] at member ⊢
    rcases List.mem_cons.mp member with h | h
    · cases h
    · exact fun x seen => List.mem_cons_of_mem _ (everywhere_inside rest h x seen)
  | .call c i a :: rest, made, inside, after, member => by
    rw [everywhere] at member ⊢
    rcases List.mem_cons.mp member with h | h
    · cases h
      exact fun x seen => List.mem_cons_of_mem _ (List.mem_append_left _ seen)
    · rcases List.mem_append.mp h with h | h
      · exact fun x seen => List.mem_cons_of_mem _ (List.mem_append_left _ (everywhere_inside i h x seen))
      · exact fun x seen => List.mem_cons_of_mem _ (List.mem_append_right _ (everywhere_inside rest h x seen))
termination_by items => sizeOf items

theorem mem_everywhere_single_call {made : Call} {inside : List Item} {after : World} {x : Item} :
    x ∈ everywhere [Item.call made inside after] ↔ x = Item.call made inside after ∨ x ∈ everywhere inside := by
  rw [everywhere, everywhere, List.append_nil, List.mem_cons]

/-- **The crossing rule** (`OutsideCrossF`, for the premises `OutPrem`): run the filed-key carry
and then the integrity carry with the call's start `s` for the reading, over the call's own item;
`Wk` at `s` makes every word they watch the reading's, and their conclusions come back to the
reading by `Wk.seen_of_rebased`. -/
theorem outsideCross {hist : History} {run : List Item} {read : World} {t : U256}
    (rules : PosmFrameRules) (codeRuns : PosmCodeRunsIn run) (callsBack : ManagerCallsBackToUnlocker run)
    (exists_ : Lp.owner read t ≠ 0) (keyFiled : KeyFiled read t)
    (ownerApart : PosmSlotsApart hist read t (Lp.owner read t) run)
    (mgrApart : ManagerSlotsApart hist read t run) :
    OutsideCrossF hist run read t (OutPrem hist read t run) := by
  intro G made after facts stored ctx start out finished ok listed prem wk
  obtain ⟨keptBy, noPermit, callers, noZero⟩ := prem
  have within : ∀ x ∈ everywhere (did G.run), x ∈ everywhere run := everywhere_inside run listed
  have notPosm : ¬ Lp.RunsPosm made.message.context := fun h => out (by rw [← ctx]; exact .inr h)
  have posmExec : G.start.context.recipient = Posm.addr → G.start.context.code = Posm.code := by
    intro recipient
    rw [← ctx] at recipient ⊢
    exact codeRuns made _ after listed recipient
  have notPosmG : G.start.context.recipient ≠ Posm.addr := fun recipient =>
    out (.inr ⟨recipient, posmExec recipient⟩)
  have notMgrG : G.start.context.recipient ≠ manager := fun recipient =>
    out (.inl ⟨recipient, facts.executes recipient⟩)
  obtain ⟨e, exitEq⟩ : ∃ e, G.exit = .ok e := by
    rcases G with ⟨r, exit, nrun⟩
    rcases exit with _ | e
    · cases finished
    · exact ⟨e, rfl⟩
  let L : List Item := [Item.call made (did G.run) e.state.world]
  have inL : ∀ x ∈ everywhere L, x = Item.call made (did G.run) e.state.world ∨ x ∈ everywhere (did G.run) :=
    fun _ member => mem_everywhere_single_call.mp member
  have listedL : Listed L G := fun x seen => mem_everywhere_single_call.mpr (.inr seen)
  have scope : ScopeFrame L G := ⟨facts, stored, posmExec, listedL⟩
  have runsL : PosmCodeRunsIn L := by
    intro m i a member recipient
    rcases inL _ member with h | h
    · cases h
      exact codeRuns made _ after listed recipient
    · exact codeRuns m i a (within _ h) recipient
  have hashSeen : ∀ F, Listed L F → HashStepsSeen F run := by
    intro F listedF n inSpine hashing
    rcases inL _ (listedF _ (mem_everywhere (spine_step_mem_did F.run n inSpine))) with h | h
    · cases h
    · exact within _ h
  have filedHyps : FiledHyps hist run G.start.state.world t L :=
    ⟨rules, runsL, wk.keyFiled keyFiled, by rw [wk.1]; exact (wk.slotsApart_iff _ run).mpr ownerApart,
      fun F listedF frame _ apartA => frame.preApart_of_seen apartA (.inr (hashSeen F listedF))⟩
  have filedSelf : FiledKept G.start.state.world t G.start.state.world := fun _ _ => rfl
  obtain ⟨-, filedExit, filedSeen⟩ := (filedCarry filedHyps).frame G ⟨scope, finished⟩ filedSelf
  have carryHyps : CarryHyps hist run G.start.state.world t L :=
    { filedHyps with
      exists_ := by rw [wk.1]; exact exists_
      keptBy := by
        intro m i a member runs may
        rcases inL _ member with h | h
        · cases h
          exact absurd runs notPosm
        · obtain ⟨same, closedAfter, nested⟩ := keptBy m i a h runs (wk.2.2.2 _ (callers m i a h runs) may)
          exact ⟨same, fun account apart => closedAfter account ((wk.slotsApart_iff _ run).mp apart),
            fun n ni na nm account apart => nested n ni na nm account ((wk.slotsApart_iff _ run).mp apart)⟩
      noPermit := by
        intro m i a member accepted
        rcases inL _ member with h | h
        · cases h
          exact notPosm accepted.1
        · rw [wk.1] at accepted
          exact noPermit m i a h accepted
      noZero := by
        intro m i a member runs
        rcases inL _ member with h | h
        · cases h
          exact absurd runs notPosm
        · exact noZero m i a h runs
      callers := by
        intro m i a member runs
        rcases inL _ member with h | h
        · cases h
          exact absurd runs notPosm
        · exact (wk.slotsApart_iff _ run).mpr (callers m i a h runs)
      callsBack := by
        intro m i a member
        rcases inL _ member with h | h
        · cases h
          exact callsBack made _ after listed
        · exact callsBack m i a (within _ h)
      managerApart := fun F listedF frame finishedF sized => by
        rw [wk.position_eq]
        exact managerApart_of_hashed mgrApart frame finishedF sized fun b own => List.mem_append_right _
          (ownHashes_mem_hashedBy frame.runsAs (hashSeen F listedF) b own)
      filedAfter := by
        intro m i a member
        rcases inL _ member with h | h
        · cases h
          exact filedExit e exitEq finished
        · exact filedSeen _ h }
  have frm : CarryFrm hist run G.start.state.world t L G :=
    ⟨scope, finished, ⟨made, _, _, mem_everywhere_single_call.mpr (.inl rfl), ctx, ok⟩,
      fun recipient => absurd recipient notPosmG, fun recipient => absurd recipient notPosmG,
      fun recipient => absurd recipient notPosmG, fun recipient => absurd recipient notMgrG,
      fun recipient => absurd recipient notMgrG⟩
  have inv0 : IntegrityInvIn hist run G.start.state.world t G.start.state.world :=
    ⟨keptAtIn_read hist run _ t, filedSelf⟩
  obtain ⟨-, exits, seen⟩ := (integrityCarry carryHyps).frame G frm inv0
  have nobody : NobodyNewIn hist read t run (did G.run) :=
    fun m i a member => wk.seen_of_rebased (seen _ member)
  exact ⟨fun e' exitEq' => exits e' exitEq' finished, nobody,
    leftTheSame_of_nobodyNew keptBy callers nobody⟩


end Blanc.V4.Proof
