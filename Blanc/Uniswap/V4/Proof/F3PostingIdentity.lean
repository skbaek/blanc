import Blanc.Uniswap.V4.Proof.LiquidityPostings
import Blanc.Uniswap.V4.Proof.SegmentClear

/-! # Individual accounts across a chain of postings

The sum over accounts in a currency can hide a change to two offsetting
accounts. Read one listed cell through every posting, including the case
where the caller and hook are the same account. Clearing a credit writes
zero directly and has its own pointwise rule.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

variable {T : List Bytes} {w w' : World} {L : List Posting} {x c : Address}

/-- A posting's signed contribution to one account in one currency. -/
def Posting.contribution (x c : Address) (p : Posting) : Int :=
  if x = p.target ∧ c = p.cur then p.amount.toInt else 0

/-- Amounts in the same cell add, even when the list names it more than once. -/
theorem Postings.point (apart : PreApart (T ++ constantPres))
    (posted : Postings w L w') (listed : PostingsListed T L) (read : deltaPre x c ∈ T) :
    delta w' x c = delta w x c + (L.map (Posting.contribution x c)).sum := by
  induction L generalizing w with
  | nil =>
    cases posted
    exact (add_zero _).symm
  | cons p rest ih =>
    obtain ⟨mid, step, tail⟩ := posted
    have first := deltaPosting_point apart (listed p List.mem_cons_self) step read
    have later := ih tail fun q hq => listed q (List.mem_cons_of_mem _ hq)
    rw [later, first, List.map_cons, List.sum_cons, add_assoc]
    rfl

/-- A change requires a nonzero posting naming this account and currency. -/
theorem Postings.changed (apart : PreApart (T ++ constantPres))
    (posted : Postings w L w') (listed : PostingsListed T L) (read : deltaPre x c ∈ T)
    (change : delta w' x c ≠ delta w x c) :
    ∃ p ∈ L, p.target = x ∧ p.cur = c ∧ p.amount ≠ 0 := by
  by_contra none
  have zero : (L.map (Posting.contribution x c)).sum = 0 := by
    apply List.sum_eq_zero
    intro a ha
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
    unfold Posting.contribution
    split
    · rename_i atCell
      have eq : p.amount = 0 :=
        Classical.byContradiction fun nz => none ⟨p, hp, atCell.1.symm, atCell.2.symm, nz⟩
      rw [eq]
      rfl
    · rfl
  exact change (by rw [Postings.point apart posted listed read, zero, add_zero])

/-- In particular the actual liquidity tail gives the four contributions
in order, with no requirement that the hook differ from the caller. -/
theorem LiquidityPosted.point {ctx : CallContext} {first last n : Frame.Run.Node}
    {hook : Address} {c0 c1 hookDelta callerDelta fees : U256} {ok : Prop}
    (posted : LiquidityPosted ctx first last w hook c0 c1 hookDelta callerDelta fees ok)
    (recipient : ctx.recipient = manager) (inFrame : first ∈ Frame.Run.spine n.run)
    (bound : (IsCallNode last || IsFinishNode last) = true)
    (apart : PreApart (T ++ segPreN n last ++ constantPres))
    (read : deltaPre x c ∈ T ++ segPreN n last) :
    delta last.start.state.world x c = delta w x c +
      ((liquidityPostings hook ctx.caller c0.toAddress c1.toAddress hookDelta callerDelta).map
        (Posting.contribution x c)).sum := by
  obtain ⟨steps, listed⟩ := LiquidityPosted.postings posted recipient inFrame bound apart
  exact Postings.point apart steps listed read

/-- Clearing removes just the caller's credit. -/
theorem ClearWorldEffect.point {target currency : Address}
    (effect : ClearWorldEffect target currency w w') (apart : PreApart (T ++ constantPres))
    (written : deltaPre target currency ∈ T) (read : deltaPre x c ∈ T) :
    delta w' x c = if x = target ∧ c = currency then 0 else delta w x c := by
  split
  · rename_i same
    rw [same.1, same.2]
    unfold delta
    rw [effect.newDelta, Nat.cast_zero, wrapI_zero]
  · rename_i other
    have distinct : hashSlot (deltaPre x c) 0 ≠ hashSlot (deltaPre target currency) 0 := hashSlot_ne_of_preApart apart (List.mem_append_left _ read)
      (List.mem_append_left _ written) (mem_slotOffsets (by decide))
      (mem_slotOffsets (by decide)) (Or.inl fun eq => other (deltaPre_inj eq))
    have count : hashSlot (deltaPre x c) 0 ≠ countSlot :=
      deltaSlot_ne_constantSlot apart read (by decide) slotOffsets_max_mem
    unfold delta
    rw [effect.other _ (hashSlot_lt _ _) distinct count]

/-- If a listed balance changes during a segment, the segment supplies either
a checked, bounded series of postings naming this account and currency, or
a direct clear of this account's credit. The same list gives the exact net change. -/
theorem AccountedDeltas.changed (steps : AccountedDeltas T w w')
    (apart : PreApart (T ++ constantPres)) (read : deltaPre x c ∈ T)
    (change : delta w' x c ≠ delta w x c) :
    (∃ before after L, DeltasKept T w before ∧ Postings before L after ∧ PostingsListed T L ∧
      L.length ≤ 4 ∧ DeltasKept T after w' ∧
      delta w' x c = delta w x c + (L.map (Posting.contribution x c)).sum ∧
      ∃ p ∈ L, p.target = x ∧ p.cur = c ∧ p.amount ≠ 0) ∨
    (ClearWorldEffect x c w w' ∧ delta w' x c = 0) := by
  cases steps with
  | @posted before after L start posted listed bound finish =>
    have cell := mem_deltaPresOf_of read (a := x) (c := c) rfl
    have left : delta before x c = delta w x c := by
      unfold delta
      rw [start _ cell]
    have right : delta w' x c = delta after x c := by
      unfold delta
      rw [finish _ cell]
    refine Or.inl ⟨before, after, L, start, posted, listed, bound, finish, ?_,
      Postings.changed apart posted listed read ?_⟩
    · rw [right, Postings.point apart posted listed read, left]
    · rwa [right, ← left] at change
  | @cleared target currency written effect =>
    have point := effect.point apart written read
    by_cases same : x = target ∧ c = currency
    · rw [ite_eq_left same] at point
      obtain ⟨rfl, rfl⟩ := same
      exact Or.inr ⟨effect, point⟩
    · rw [ite_eq_right same] at point
      exact (change point).elim

end Blanc.V4.Proof
