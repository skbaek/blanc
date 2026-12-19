import Blanc.Uniswap.V4.Proof.F3SessionReturn

/-! # The manager operation rule with arbitrary child calls

The spine determines the next call or return. The witness carries a full
protocol balance from each boundary to the next segment. The recursive
premise concerns only the committed children and the external balances.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Lift Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PoolManager

/-- The account changes, fee step and two backing inequalities all refer
to the same two deployed boundaries. -/
structure FundedSegment (v : SessionReading) (S : List Bytes) (F : Frame.Run.Node)
    (prev : Option Frame.Run.Node) (n m : Frame.Run.Node) (a b : Nat) : Prop where
  start : SegStartDone F prev n
  stop : SegEndN n m
  entry : v.entry S F prev n a
  deltas : AccountedDeltas (S ++ segPreN n m) (nodeWorldN n) (nodeWorldN m)
  move : ProtocolMove F S prev n m v.currency a b
  boundary : v.boundary S F m b

/-- From a segment's start through the finishing instruction. The child
return links the two full claims that are handed across the call. -/
inductive FundedSpine (v : SessionReading) (S : List Bytes) (F : Frame.Run.Node) :
    Option Frame.Run.Node → Frame.Run.Node → Nat → Frame.Run.Node → Nat → Prop where
  | finish {prev n m a b} (segment : FundedSegment v S F prev n m a b)
      (last : IsFinishNode m = true) : FundedSpine v S F prev n a m b
  | next {prev n m u last a b d e} (segment : FundedSegment v S F prev n m a b)
      (edge : (u = m ∧ IsDoneCall m = true) ∨ (m.parentNext = some u ∧ IsRanCall m = true))
      (resume : SessionReturn m u b d)
      (tail : FundedSpine v S F (some m) u d last e) : FundedSpine v S F prev n a last e

variable {v : SessionReading} {S : List Bytes} {F n m last : Frame.Run.Node}
    {prev : Option Frame.Run.Node} {a b : Nat}

private theorem SessionReading.entry.related (funds : v.entry S F prev n a) :
    ∃ G, RelOn S (nodeWorldN n) G := by
  obtain ⟨G, rel, _⟩ := SessionFunds.books funds
  exact ⟨G, rel⟩

theorem FundedSpine.result (walk : FundedSpine v S F prev n a last b) :
    IsFinishNode last = true ∧ a / 2 ^ 256 ≤ b / 2 ^ 256 ∧
    SessionFunds S v.currency (nodeWorldN last) v.pending (v.outgoing last)
      (v.balance (nodeWorldN last)) b := by
  induction walk with
  | finish segment done =>
    have funds := segment.boundary
    unfold SessionReading.boundary at funds
    rw [pendingOf_finishNode done, Int.add_zero] at funds
    exact ⟨done, segment.move.carry_le (SessionFunds.counter segment.entry), funds⟩
  | next segment _ resume _ ih =>
    have le := segment.move.carry_le (SessionFunds.counter segment.entry)
    refine ⟨ih.1, le.trans (le_trans ?_ ih.2.1), ih.2.2⟩
    cases resume with
    | immediate | rolledBack => exact le_rfl
    | committed _ _ _ excess => exact excess

/-- One manager operation. No list of calls or postings is supplied.
The segment and child hypotheses use the balance reader, replies and
allowances at the actual calls in this frame. -/
theorem manager_session_funded {seeds listed : List Bytes}
    (facts : FrameEntryFacts F) (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (apart : PreApart (seeds ++ listed ++ constantPres)) (hashed : HashedAmong seeds (did F.run))
    (flow : ∀ prev n m, SegStartDone F prev n → SegEndN n m →
      SegmentFunds F prev n m v.currency (v.incoming n) (v.outgoing m)
        (v.balance (nodeWorldN n)) (v.balance (nodeWorldN m)))
    (children : SessionChildren v (seeds ++ listed) F)
    (initial : v.entry (seeds ++ listed) F none F a) :
    ∃ last ∈ Frame.Run.spine F.run, ∃ b, FundedSpine v (seeds ++ listed) F none F a last b := by
  let S := seeds ++ listed
  have prior : ∀ x, PriorFrameHashes F x S :=
    fun _ => priorFrameHashes_of_seeds hashed frame.runsAs listed
  have traverse : ∀ (len : Nat) (n : Frame.Run.Node) (prev : Option Frame.Run.Node) (t : Nat),
      (Frame.Run.spine n.run).length = len → SegStartDone F prev n →
      v.entry S F prev n t → PriorKeepsPrice F n S →
      (∀ prevX x, SegStartDone F prevX x → n ∈ Frame.Run.spine x.run →
        ∃ G, PriorKeepsPrice F x S ∧ RelOn S (nodeWorldN x) G) →
      ∃ last ∈ Frame.Run.spine F.run, ∃ b, FundedSpine v S F prev n t last b := by
    intro len
    induction len using Nat.strong_induction_on with
    | ind len ih =>
      intro n prev t length start funds price carried
      obtain ⟨m, stop⟩ := retainedSegment_hasEnd finished start
      have starts := priorStartsRelated_of_fixedBooks prior carried
      have unlock := seededSegment_priorUnlock apart facts finished hashed start
      have tracked : ∀ x ∈ segPreN n m, x ∈ S := segPreN_mem_seeds hashed frame.runsAs start
      obtain ⟨posted, prices, b, move, bound⟩ := SessionFunds.segment
        (pending := v.pending) funds facts frame finished start stop (prior n) unlock price starts
        apart tracked (flow prev n m start stop)
      have segment : FundedSegment v S F prev n m t b := ⟨start, stop, funds, posted, move, bound⟩
      have mem := mem_spine_trans start.mem stop.1
      by_cases call : IsCallNode m = true
      · obtain ⟨u, startU, edge, smaller⟩ := retainedSegment_nextStart finished start stop call
        obtain ⟨resumed, d, step, fundsU⟩ := children.resume mem edge segment.boundary
        have priceU : PriorKeepsPrice F u S :=
          fun hk nz => resumed _ hk (prices _ hk (price hk nz))
        have nextCarried : ∀ prevX x, SegStartDone F prevX x → u ∈ Frame.Run.spine x.run →
            ∃ G, PriorKeepsPrice F x S ∧ RelOn S (nodeWorldN x) G := by
          intro prevX x startX reaches
          rcases retainedSegment_priorStart start stop edge startX reaches with old | rfl
          · exact carried prevX x startX old
          obtain ⟨G, rel⟩ := fundsU.related
          exact ⟨G, priceU, rel⟩
        obtain ⟨last, member, e, tail⟩ := ih _ (length ▸ smaller) u (some m) d rfl
          startU fundsU priceU nextCarried
        exact ⟨last, member, e, .next segment edge step tail⟩
      · have done := stop.2.1
        rw [Bool.eq_false_iff.mpr call, Bool.false_or] at done
        exact ⟨m, mem, b, .finish segment done⟩
  refine traverse _ F none a rfl (segStartDone_entry F) initial (fun _ h => h) ?_
  intro prevX x startX reaches
  have same := spine_mem_antisymm startX.mem reaches
  subst x
  obtain ⟨G, rel⟩ := initial.related
  exact ⟨G, fun _ h => h, rel⟩

end Blanc.V4.Proof
