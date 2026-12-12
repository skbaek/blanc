import Blanc.Uniswap.V4.Headline.WithdrawalPays
import Blanc.Uniswap.V4.Exec.AdditionsCheck
import Blanc.Chain.HistoryInProgress

/-! # Checking payment from a reading through a withdrawal

The checker identifies the removal
in both traversals of the execution, including the complete retained children and post-world.
It checks the intervening moments and computes the credits on each currency directly. -/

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
  have hcall := (List.mem_filter.mp h).1
  rw [contractCallsC_eq, contractCalls_eq, ← ownCallsC_eq] at hcall
  obtain ⟨item, hm, hv⟩ := List.mem_filterMap.mp hcall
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

private def quietAt (x : Pos) : Option Moment → Bool
  | some (.op op) => decide (calldataSelector op.call.message.context.calldata ≠ selModifyLiquidity ∨
      positionNamed op.call ≠ x)
  | _ => true

private def quietB (moments : List Moment) (x : Pos) (place count : Nat) : Bool :=
  (List.range count).all fun i => quietAt x moments[place + i]?

private theorem undisturbed_of_quiet {moments : List Moment} {x : Pos} {place count : Nat}
    (h : quietB moments x place count = true) : Undisturbed moments x place count := by
  intro between op lo hi atOp hl
  have offset : between - place ∈ List.range count := List.mem_range.mpr (by omega)
  have q := List.all_eq_true.mp h _ offset
  change quietAt x moments[place + (between - place)]? = true at q
  rw [show place + (between - place) = between by omega, atOp] at q
  exact (of_decide_eq_true q).elim (fun hn => hn hl.1) (fun hn => hn hl.2)

private def amountsFromB (moments : List Moment) (place count : Nat) (held : Holding) (ask : Ask)
    (read start : World) (side : Side) : Bool :=
  let x := Lp.position read held.t
  match creditedFrom moments x side place count with
  | .ok credited => decide (Lp.owed start held.t ask.amount side.idx =
      Blanc.CL.principalDown side.idx ask.amount x.lo x.hi (sqrtPrice start x.key) (tick start x.key) +
        (accruedGrowth read x side + credited).toNat * held.liquidity / 2 ^ 128)
  | _ => false

/-- Check the conclusion with the unique removal as the first pool operation in the withdrawal's
block. Completed blocks may contain swaps and other operations between the reading and removal. -/
def paidAfterHistoryB (before : List Moment) (place : Nat) (held : Holding) (ask : Ask)
    (read : World) (prior : List Item) (kept : Item) : Bool :=
  let items := prior ++ [kept]
  let ops := opsAmong items held.pool
  let moments := before ++ ops.map .op
  let count := before.length - place
  match liquidityCallsC kept with
  | [liq] =>
    allEarly items && isOpOn held.pool liq.call && decide (ops.length = 1) &&
      decide (place ≤ before.length) && quietB moments (Lp.position read held.t) place count &&
      decide (Lp.liquidity liq.call.start held.t = held.liquidity) &&
      bothSides (amountsFromB moments place count held ask read liq.call.start)
  | _ => false

theorem paidAfterHistory_of_check {before : List Moment} {place : Nat} {held : Holding}
    {ask : Ask} {read : World} {prior : List Item} {kept : Item}
    (h : paidAfterHistoryB before place held ask read prior kept = true) :
    PaidFromReading held ask read (before ++ (opsAmong (prior ++ [kept]) held.pool).map .op)
      place kept := by
  unfold paidAfterHistoryB at h
  dsimp only at h
  split at h
  · rename_i liq unique
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨early, onPool⟩, one⟩, bound⟩, quiet⟩, liquidity⟩, sides⟩ := h
    refine ⟨before.length - place, ⟨liq.call, liq.inside, liq.after⟩,
      ⟨?_, (liquidityCallsC_eq _).symm.trans unique⟩, undisturbed_of_quiet quiet, liquidity, ?_⟩
    · rw [show place + (before.length - place) = before.length by omega,
        List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, onlyOp unique early onPool one]
      rfl
    · intro side
      have hs := of_bothSides sides side
      unfold amountsFromB at hs
      dsimp only at hs
      split at hs
      · exact ⟨_, by assumption, of_decide_eq_true hs⟩
      · cases hs
  · cases h

abbrev paidAtFirstB := paidAfterHistoryB [] 0

theorem paidAtFirst_of_check {held : Holding} {ask : Ask} {read : World} {prior : List Item}
    {kept : Item} (h : paidAtFirstB held ask read prior kept = true) :
    PaidFromReading held ask read ((opsAmong (prior ++ [kept]) held.pool).map .op) 0 kept :=
  paidAfterHistory_of_check h

end Blanc.V4.Witness.Review2
