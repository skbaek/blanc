import Blanc.Composition.Uniswap.V4.Proof.CallTriedFrame
import Blanc.Composition.Uniswap.V4.Proof.CallTriedCodeFacts
import Blanc.Composition.Uniswap.V4.Proof.ConductGivesKeptThroughout
import Blanc.Composition.Uniswap.V4.Proof.IntegrityDelegates
import Blanc.Composition.Uniswap.V4.Proof.SpacingAtCall

/-!
# The one conduct premise gives the call statement's

Goal `blanc-uniswap-line-v1`, the per-call layer, part 3: `v4_conduct_gives_kept_inside`
(`Headline/Conduct.lean`), the call-rooted form of `v4_conduct_gives_kept_throughout`.

The request carry (`requestCarryX`) runs from the frame the call ran (`callTried_frame`) in place of
the transaction's own frame, with the call's hash list `callHashed landing c` for the span's run
and the world the call starts in for the reading:

* **The reading is where the call starts.** `KeptAsReadInside` reads the accounts that may act on
  the position in the world the call starts in, and so does the request carry: the weak invariant
  `Wk` at the frame's start is that world's own (`integrityInvIn_read`). No invariant has to be
  carried to the call's start from an earlier reading.
* **The request frame** (`ReqFrm`): the frame's entry facts and the position manager's code where
  it starts (`TriedFrame`), its context (the call's: `Asks` makes it a call of the position
  manager's code with the withdrawal request), what it tried listed in the call's attempt, and the
  outside calls' premises: the one conduct premise read over what outside code did inside the call,
  the callers' hash premise and no call from the zero address (`CertainInside`).
* **The walk facts over the call's hash list** (`*_callHashed`), the position from `HeldAs` and
  the pool's tick spacing proved from the liquidity `Asks` reads (`spacing_ne_zero_at_call`, for a
  call whose code ran), the hash premises from
  `CertainInside`; the crossing rule with `KeptBy` inside (`outsideCrossK`) gives `KeptBy` over
  each outside call.

A call whose code did not run tried nothing, so nothing is asked of it. The signature part is the
one premise's part 3 (`noPermitAccepted_of_ownersSideSendsNothing`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **The outside calls of a call's attempt are those of what its code tried**, kept to the two
contracts, for a call of one of the two contracts. -/
theorem attempt_outside_iff {made : CallMade} (ours : Lp.Ours made.call.message.context)
    {c : CallMade} (out : ¬ Lp.Ours c.call.message.context) :
    c ∈ callsAmong (ownCalls [made.attempt]) ↔ c ∈ callsAmong (ownCalls (keeping Lp.Ours made.inside)) := by
  rw [CallMade.attempt, ownCalls_call, ite_eq_left ours]
  constructor
  · intro member
    rcases List.mem_cons.mp member with rfl | member
    · exact absurd ours out
    rcases List.mem_append.mp member with member | member
    · exact member
    · rw [ownCalls] at member
      cases member
  · intro member
    exact List.mem_cons_of_mem _ (List.mem_append_left _ member)

/-- **The one conduct premise gives the call statement's conduct premise** (`KeptAsReadInside`),
from the call statement's other premises: the request carry from the frame the call ran. -/
theorem keptAsReadInside_of_conduct {gasFigure : Lp.GasFigure} {hist : History}
    {freshAt posmFreshAt : Nat} {held : Holding} {ask : Ask} {depth : Nat}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {c : CallTried} (readFor : ReadForCall hist freshAt posmFreshAt held)
    (triedIn : TriedInNext landing tx admitted execution c)
    (asks : Asks gasFigure held ask depth c.made.call) (ready : ReadyAt c held (sentBy c.made.call))
    (quiet : InsideOutsideCode c.made.attempt (OwnersSideSendsNothing c.made.call.start held.t))
    (certain : CertainInside hist posmFreshAt landing held c) :
    KeptAsReadInside hist c.made.call.start held.t (callHashed landing c) c.made.attempt := by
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
  have kept : ∀ c' ∈ callsAmong (ownCalls (keeping Lp.Ours c.made.inside)),
      ¬ Lp.Ours c'.call.message.context →
        KeptBy hist c.made.call.start held.t (callHashed landing c) c'.inside := by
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
        (OutPremW hist c.made.call.start held.t (callHashed landing c)) G := by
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
        exact ⟨quiet c' hit out, callers c' hit out,
          fun m i a mem => noZero m i a (everywhere_inside _ callMem _ mem)⟩
    have core : ReqCore hist (callHashed landing c) c.made.call.start held.t ask.deadline
        (removalActions held.pool held.t ask) (OutPremW hist c.made.call.start held.t (callHashed landing c)) :=
      ⟨posmFrameRules, posmRequestSpares, posmUnlockEntry, posmUnlockForwards, posmMulticallDelegates,
        posmCallsSelfOutsideRows, fwdSpan, callsBackSpan, runsSpan, exists_, filed, ownerApart,
        removalActions_spare _ _ _,
        outsideCrossW posmFrameRules posm_token_entries_name posm_requests_name posmUnlockEntry
          posmUnlockForwards runsSpan callsBackSpan fwdSpan exists_ filed ownerApart mgrApart⟩
    have atStart : Wk hist (callHashed landing c) c.made.call.start held.t G.start.state.world := by
      rw [← start]
      exact Wk.of_inv (integrityInvIn_read hist _ _ held.t)
    have carried := (requestCarryX core
      (outsideCrossK posmFrameRules posm_token_entries_name posm_requests_name posmUnlockEntry
        posmUnlockForwards runsSpan callsBackSpan fwdSpan exists_ filed ownerApart mgrApart)
      (keptBy_nil hist _ held.t _) G frm atStart).2
    intro c' member out
    rw [insideEq] at member
    exact (carried c' member out).2
  exact ⟨fun c' member out => kept c' ((attempt_outside_iff rootOurs out).mp
      (by rwa [contractCalls_eq] at member)) out,
    fun c' member out => noPermitAccepted_of_ownersSideSendsNothing (quiet c' member out)⟩

end Blanc.V4.Proof

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Proof

/-- **The one conduct premise gives the call statement's** (`v4_conduct_gives_kept_inside`), by
`keptAsReadInside_of_conduct`. -/
theorem v4_conduct_gives_kept_inside_proved : v4_conduct_gives_kept_inside := by
  intro gasFigure hist freshAt posmFreshAt held ask depth landing tx admitted execution c readFor triedIn
    asks ready quiet certain
  exact keptAsReadInside_of_conduct readFor triedIn asks ready quiet certain

end Blanc.V4.Headline
