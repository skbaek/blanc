import Blanc.Uniswap.V4.Headline.WithdrawalPays
import Blanc.Uniswap.V4.Exec.AdditionsCheck
import Blanc.Chain.HistoryInProgress

/-! # Checking payment from a reading immediately before the removal

The witnesses here have no intervening pool operations. The checker identifies the removal
in both traversals of the execution, including the complete retained children and post-world.
It then checks the formula on each currency directly. -/

namespace Blanc.V4.Witness.Review2

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline
open Blanc.V4.Witness.Additions

private theorem own_mem {item : Item} : ∀ xs : List Item, item ∈ ownCallsC xs → item ∈ everywhere xs
  | [], h => by rw [ownCallsC] at h; cases h
  | .step b :: rest, h => by
    rw [ownCallsC] at h
    rw [everywhere]
    exact List.mem_cons_of_mem _ (own_mem rest h)
  | .call made inside after :: rest, h => by
    rw [ownCallsC] at h
    rw [everywhere]
    simp only [List.mem_cons, List.mem_append] at h ⊢
    rcases h with head | child | tail
    · exact Or.inl head
    · split at child
      · exact Or.inr (Or.inl (own_mem inside child))
      · cases child
    · exact Or.inr (Or.inr (own_mem rest tail))
termination_by xs => sizeOf xs

private theorem liquidity_mem {kept : Item} {liq : CallMade} (h : liq ∈ liquidityCallsC kept) :
    Item.call liq.call liq.inside liq.after ∈ everywhere [kept] := by
  obtain ⟨item, hm, hv⟩ := List.mem_filterMap.mp (List.mem_filter.mp h).1
  cases item with
  | step => cases hv
  | call made inside after =>
    cases hv
    exact own_mem [kept] hm

private def allEarly : List Item → Bool
  | [] => true
  | .step _ :: rest => allEarly rest
  | .call made inside _ :: rest => !takesEffectLate made inside && allEarly inside && allEarly rest

private theorem effectOrder_of_early : ∀ xs : List Item, allEarly xs = true →
    everywhereBy takesEffectLate xs = everywhere xs
  | [], _ => by rw [everywhereBy, everywhere]
  | .step _ :: rest, h => by
    rw [allEarly] at h
    rw [everywhereBy, everywhere, effectOrder_of_early rest h]
  | .call made inside after :: rest, h => by
    simp only [allEarly, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [everywhereBy, everywhere, h.1.1]
    simp only [Bool.false_eq_true, ↓reduceIte, effectOrder_of_early inside h.1.2,
      effectOrder_of_early rest h.2]
termination_by xs => sizeOf xs

/-- With one operation, the two selectors identify exactly the same call, including its worlds. -/
private theorem onlyOp {prior : List Item} {kept : Item} {key : PoolKey} {liq : CallMade}
    (unique : liquidityCallsC kept = [liq]) (early : allEarly (prior ++ [kept]) = true)
    (onPool : isOpOn key liq.call = true) (one : (opsAmong (prior ++ [kept]) key).length = 1) :
    opsAmong (prior ++ [kept]) key = [⟨liq.call, liq.inside, liq.after⟩] := by
  have hmem := liquidity_mem (unique ▸ List.mem_singleton_self liq)
  have seen : (⟨liq.call, liq.inside, liq.after⟩ : PoolOp) ∈ opsAmong (prior ++ [kept]) key := by
    apply List.mem_filterMap.mpr
    refine ⟨.call liq.call liq.inside liq.after, ?_, ?_⟩
    · rw [inEffectOrder, effectOrder_of_early _ early]
      exact CallView.mem_everywhere_append.mpr (Or.inr hmem)
    · simp only [onPool, ↓reduceIte]
  obtain ⟨op, singleton⟩ := List.length_eq_one_iff.mp one
  rw [singleton, List.mem_singleton] at seen
  rw [singleton, seen]

/-- A sufficient check when the first moment after the reading is the removal. -/
def paidAtFirstB (held : Holding) (ask : Ask) (read : World) (prior : List Item) (kept : Item) :
    Bool :=
  let x := Lp.position read held.t
  let items := prior ++ [kept]
  match liquidityCallsC kept with
  | [liq] =>
    allEarly items && isOpOn held.pool liq.call && decide ((opsAmong items held.pool).length = 1) &&
      decide (Lp.liquidity liq.call.start held.t = held.liquidity) &&
      bothSides fun side => decide (Lp.owed liq.call.start held.t ask.amount side.idx =
        Blanc.CL.principalDown side.idx ask.amount x.lo x.hi
          (sqrtPrice liq.call.start x.key) (tick liq.call.start x.key) +
          (accruedGrowth read x side + 0).toNat * held.liquidity / 2 ^ 128)
  | _ => false

theorem paidAtFirst_of_check {held : Holding} {ask : Ask} {read : World} {prior : List Item}
    {kept : Item} (h : paidAtFirstB held ask read prior kept = true) :
    PaidFromReading held ask read ((opsAmong (prior ++ [kept]) held.pool).map .op) 0 kept := by
  unfold paidAtFirstB at h
  dsimp only at h
  split at h
  · rename_i liq unique
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨early, onPool⟩, one⟩, liquidity⟩, sides⟩ := h
    refine ⟨0, ⟨liq.call, liq.inside, liq.after⟩, ⟨?_, (liquidityCallsC_eq _).symm.trans unique⟩,
      ?_, liquidity, fun side => ⟨0, rfl, of_decide_eq_true (of_bothSides sides side)⟩⟩
    · rw [onlyOp unique early onPool one]
      rfl
    · intro between op lo hi
      omega
  · cases h

end Blanc.V4.Witness.Review2
