import Blanc.Composition.Uniswap.V4.Proof.ConductGivesKeptInside

/-!
# Integrity inside a withdrawal call

For the call statement (`v4_withdraws_in_call_headline`): across each call the two contracts make
to outside code in what the call tried, the position is the same (`outsideCall_samePosition_inCall`).
It is the request carry (`requestCarryX`) from the frame the call ran (`callTried_frame`), as in
`keptAsReadInside_of_conduct`, with the span's premise of each outside call `OutPrem` over the
call's hash list: the statement's conduct premise (`KeptAsReadInside`, both parts) and its virtually
certain premise (`CertainInside`: the callers' hash premise and no call from the zero address), and
the crossing rule `outsideCross`. The reading is where the call starts, so `Wk` there is that
world's own (`integrityInvIn_read`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **Across every outside call of a withdrawal call's attempt the position is the same**, and
nobody new may act on it inside: the outside calls are `Good`, from the call statement's premises. -/
theorem outsideCall_good_inCall {gasFigure : Lp.GasFigure} {hist : History}
    {freshAt posmFreshAt : Nat} {held : Holding} {ask : Ask} {depth : Nat}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {c : CallTried} (readFor : ReadForCall hist freshAt posmFreshAt held)
    (triedIn : TriedInNext landing tx admitted execution c)
    (asks : Asks gasFigure held ask depth c.made.call) (ready : ReadyAt c held (sentBy c.made.call))
    (kept : KeptAsReadInside hist c.made.call.start held.t (callHashed landing c) c.made.attempt)
    (certain : CertainInside hist posmFreshAt landing held c) :
    ∀ c' ∈ callsAmong (ownCalls [c.made.attempt]), ¬ Lp.Ours c'.call.message.context →
      Good hist (callHashed landing c) c.made.call.start held.t c' := by
  have spacingOf : c.made.call.ranCode = true → held.pool.tickSpacing.val ≠ 0 := fun ranCode =>
    spacing_ne_zero_at_call readFor triedIn ranCode ready asks.2.2.2.2.2.2.2.1 certain.2.1.1
  obtain ⟨forks, placed, -⟩ := readFor
  obtain ⟨plain, runsPosm, calldata, -, -, -, fits⟩ := asks
  obtain ⟨heldAs, sender, -, -, -⟩ := ready
  obtain ⟨noZero, ⟨mgrApart, posmApart⟩, callers, -⟩ := certain
  have ownerEq : Lp.owner c.made.call.start held.t = held.owner := heldAs.2.1
  have exists_ : Lp.owner c.made.call.start held.t ≠ 0 := by
    rw [ownerEq]
    exact heldAs.1
  have ownerApart : PosmSlotsApart hist c.made.call.start held.t (Lp.owner c.made.call.start held.t)
      (callHashed landing c) := by
    rw [ownerEq, ← sender]
    exact posmApart
  have runsSpan := posmCodeRunsIn_callHashed posmDelegatesToSelf forks placed triedIn
  have callsBackSpan := managerCallsBackToUnlocker_callHashed forks placed triedIn
  have fwdSpan := managerForwardsTo_callHashed forks placed triedIn
  have rootOurs : Lp.Ours c.made.call.message.context := .inr runsPosm
  have good : ∀ c' ∈ callsAmong (ownCalls (keeping Lp.Ours c.made.inside)),
      ¬ Lp.Ours c'.call.message.context →
        Good hist (callHashed landing c) c.made.call.start held.t c' := by
    have codes : CodesAt landing.state :=
      ⟨(posmLanding_rootCode forks placed.2 landing).1, (landing_rootCode forks placed.1 landing).1⟩
    obtain ⟨notRan, ran⟩ := callTried_frame codes triedIn
    cases ranCode : c.made.call.ranCode
    · rw [notRan ranCode]
      intro c' member
      rw [keeping, ownCalls] at member
      cases member
    obtain ⟨G, -, frame, start, ctx, insideEq, -⟩ := ran ranCode
    have filed : KeyFiled c.made.call.start held.t := keyFiled_of_poolKey heldAs.2.2.1 (spacingOf ranCode)
    have frm : ReqFrm (callHashed landing c) held.t ask.deadline (removalActions held.pool held.t ask)
        (OutPrem hist c.made.call.start held.t (callHashed landing c)) G := by
      refine ⟨frame.facts, frame.posmStored, ?_, fun _ => ?_, fun mgr => ?_, ?_, ?_⟩
      · rw [ctx]
        exact rootOurs
      · unfold PosmTreeClass
        rw [ctx, calldata]
        unfold requestOf
        rw [removalCallWith_eq_actionsRequest]
        by_cases sub : held.subscribed = true
        · rw [ite_eq_left sub]
          exact .inr (.inr (.inl rfl))
        · rw [ite_eq_right sub]
          exact .inl rfl
      · rw [ctx, plain.1.2] at mgr
        exact absurd mgr.symm CarryFrm.manager_ne_posm
      · intro x member
        rw [← insideEq] at member
        unfold callHashed
        refine mem_everywhere_append.mpr (.inr ?_)
        rw [CallMade.attempt, everywhere, everywhere, List.append_nil]
        exact List.mem_cons_of_mem _ member
      · intro c' member out
        rw [← insideEq] at member
        have inA := (attempt_outside_iff rootOurs out).mpr member
        have callMem : Item.call c'.call c'.inside c'.after ∈ everywhere [c.made.attempt] :=
          mem_everywhere_of_ownCalls _ (mem_of_callsAmong inA)
        have hit : c' ∈ contractCalls [c.made.attempt] := by rwa [contractCalls_eq]
        exact ⟨kept.1 c' hit out, kept.2 c' hit out, callers c' hit out,
          fun m i a mem => noZero m i a (everywhere_inside _ callMem _ mem)⟩
    have core : ReqCore hist (callHashed landing c) c.made.call.start held.t ask.deadline
        (removalActions held.pool held.t ask) (OutPrem hist c.made.call.start held.t (callHashed landing c)) :=
      ⟨posmFrameRules, posmRequestSpares, posmUnlockEntry, posmUnlockForwards, posmMulticallDelegates,
        posmCallsSelfOutsideRows, fwdSpan, callsBackSpan, runsSpan, exists_, filed, ownerApart,
        removalActions_spare _ _ _,
        outsideCross posmFrameRules runsSpan callsBackSpan exists_ filed ownerApart mgrApart⟩
    have atStart : Wk hist (callHashed landing c) c.made.call.start held.t G.start.state.world := by
      rw [← start]
      exact Wk.of_inv (integrityInvIn_read hist _ _ held.t)
    have carried := (requestCarryX core core.cross.toX trivial G frm atStart).2
    intro c' member out
    rw [insideEq] at member
    exact (carried c' member out).1
  exact fun c' member out => good c' ((attempt_outside_iff rootOurs out).mp member) out

/-- **Across every outside call of a withdrawal call's attempt the position is the same**
(`outsideCall_good_inCall`, its third part). -/
theorem outsideCall_samePosition_inCall {gasFigure : Lp.GasFigure} {hist : History}
    {freshAt posmFreshAt : Nat} {held : Holding} {ask : Ask} {depth : Nat}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {c : CallTried} (readFor : ReadForCall hist freshAt posmFreshAt held)
    (triedIn : TriedInNext landing tx admitted execution c)
    (asks : Asks gasFigure held ask depth c.made.call) (ready : ReadyAt c held (sentBy c.made.call))
    (kept : KeptAsReadInside hist c.made.call.start held.t (callHashed landing c) c.made.attempt)
    (certain : CertainInside hist posmFreshAt landing held c) :
    ∀ c' ∈ callsAmong (ownCalls [c.made.attempt]), ¬ Lp.Ours c'.call.message.context →
      SamePosition held.t c'.call.start c'.after :=
  fun c' member out =>
    (outsideCall_good_inCall readFor triedIn asks ready kept certain c' member out).2.2

end Blanc.V4.Proof
