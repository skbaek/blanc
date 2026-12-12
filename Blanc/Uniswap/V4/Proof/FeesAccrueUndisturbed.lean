import Blanc.Uniswap.V4.Headline.FeesOwed
import Blanc.Lift.WordBits

/-!
# Uniswap v4: what an undisturbed position accrues, from the statement from moment to moment

`fees_accrue_undisturbed_of_fees_owed` proves `v4_fees_accrue_undisturbed` (a position read at a
block's end, and any later moment before which no liquidity call on it has taken effect) from
`v4_fees_owed_headline` (each moment to the next). Nothing here is about the manager's code: it is
list arithmetic and one induction on the number of moments in between.

So the statement from a block's end is owed exactly as far as the statement from moment to moment
is.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-- In a list built from a first entry and then, block by block, some entries and one closing
entry: the closing entry of the `d`-th block (the first entry, for `d = 0`) comes after every
entry of the blocks before it and after its own block's. -/
private theorem getElem?_closing {α β : Type} (entries : β → List α) (closing : β → α) :
    ∀ (blocks : List β) (first : α) (d : Nat), d ≤ blocks.length →
      (first :: blocks.flatMap fun b => entries b ++ [closing b])[
          ((blocks.take d).map fun b => (entries b).length + 1).sum]? =
        match d with
        | 0 => some first
        | d' + 1 => blocks[d']?.map closing
  | _, first, 0, _ => by
    simp only [List.take_zero, List.map_nil, List.sum_nil, List.length_cons, List.length_flatMap,
      List.length_append, List.length_nil, zero_add, List.sum_map_add, List.map_const',
      List.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_one, add_pos_iff, zero_lt_one, or_true,
      getElem?_pos, List.getElem_cons_zero]
  | [], first, d + 1, h => by
    simp only [List.length_nil, nonpos_iff_eq_zero, Nat.add_eq_zero_iff, one_ne_zero,
      and_false] at h
  | b :: blocks, first, d + 1, h => by
    have ih := getElem?_closing entries closing blocks (closing b) d
      (by simpa only [List.length_cons, add_le_add_iff_right] using h)
    simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons]
    rw [show (entries b).length + 1 + ((blocks.take d).map fun b => (entries b).length + 1).sum =
        ((blocks.take d).map fun b => (entries b).length + 1).sum + (entries b).length + 1 by omega,
      List.getElem?_cons_succ, List.append_assoc, List.getElem?_append_right (by omega),
      Nat.add_sub_cancel, List.singleton_append, ih]
    cases d with
    | zero =>
      simp only [List.length_cons, lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true,
        getElem?_pos, List.getElem_cons_zero, Option.map_some]
    | succ d => simp only [List.getElem?_cons_succ]

/-- **The end of block `m` is the moment at `blockEndPlace`.** -/
theorem momentsOnPool_blockEndPlace (hist : History) (key : PoolKey) (freshAt m : Nat)
    (le : freshAt ≤ m) (inHist : m < hist.runs.length) :
    (momentsOnPool hist key freshAt)[blockEndPlace hist key freshAt m]? =
      some (.blockEnd hist.runs[m].post.state) := by
  have freshIn : freshAt < hist.runs.length := by omega
  have closing := getElem?_closing (fun block => (opsIn block key).map Moment.op)
    (fun block => Moment.blockEnd block.post.state) (hist.runs.drop (freshAt + 1))
    (.blockEnd hist.runs[freshAt].post.state) (m - freshAt)
    (by rw [List.length_drop]; omega)
  simp only [List.length_map] at closing
  unfold momentsOnPool blockEndPlace
  rw [List.getElem?_eq_getElem freshIn]
  simp only [Option.toList_some, List.map_cons, List.map_nil, List.singleton_append]
  rw [closing]
  obtain rfl | later := Nat.eq_or_lt_of_le le
  · simp only [tsub_self]
  · obtain ⟨d, rfl⟩ : ∃ d, m = freshAt + 1 + d := ⟨m - freshAt - 1, by omega⟩
    rw [show freshAt + 1 + d - freshAt = d + 1 by omega]
    simp only [List.getElem?_drop, List.getElem?_eq_getElem inHist, Option.map_some]

/-- A moment that is no liquidity call on the position leaves the liquidity replayed for it as it
was. -/
theorem replayedLiquidity_succ_of_quiet (moments : List Moment) (y : Pos) (i : Nat) (m : Moment)
    (isMoment : moments[i]? = some m) (quiet : ∀ op, m = .op op → ¬ op.IsLiquidityCallOn y) :
    replayedLiquidity moments y (i + 1) = replayedLiquidity moments y i := by
  unfold replayedLiquidity
  rw [List.take_add_one, isMoment]
  cases m with
  | blockEnd w =>
    simp only [Option.toList_some, List.map_append, List.map_take, List.map_cons, List.map_nil,
      List.sum_append, List.sum_cons, List.sum_nil, add_zero]
  | op op =>
    simp only [Option.toList_some, List.map_append, List.map_take, List.map_cons, quiet op rfl,
      ↓reduceIte, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, add_zero]

/-- A moment that is no liquidity call on the position adds what it credits to the position's
accrued growth. -/
theorem accruedGrowthAfter_of_quiet (moments : List Moment) (i : Nat) (x : Pos) (side : Side)
    (m : Moment) (before : U256) (quiet : ∀ op, m = .op op → ¬ op.IsLiquidityCallOn x) :
    accruedGrowthAfter moments i x side m before =
      (growthCredited moments i x side m).map (before + ·) := by
  cases m with
  | blockEnd w =>
    simp only [accruedGrowthAfter, Blanc.CL.Outcome.map, growthCredited, U256.add_zero]
  | op op =>
    unfold accruedGrowthAfter growthCredited
    by_cases sel : calldataSelector op.call.message.context.calldata = selModifyLiquidity
    · have ne : positionNamed op.call ≠ x := fun eq => quiet op rfl ⟨sel, eq⟩
      simp only [sel, ↓reduceIte, ne, Blanc.CL.Outcome.map, U256.add_zero]
    · simp only [sel, ite_false]
      cases callCredits (positionsView moments i op.reads x.key) x.key side op.call op.inside <;> rfl

/-- **What an undisturbed position accrues, over any moments** for which clauses 1 and 3 of
`v4_fees_owed_headline` hold (its liquidity is the replayed liquidity, and its accrued growth moves
from each moment to the next as the moment says): from a block end `read` at `place` where it holds
liquidity, to any later moment with no liquidity call on it in between. The induction of
`fees_accrue_undisturbed_of_fees_owed`, for any list of moments (`feesOwed_of_momentChain` gives
the clauses over any chain of moments). -/
theorem accrue_undisturbed_of_clauses {moments : List Moment} {position : Pos} {side : Side}
    {place : Nat} {read : State}
    (liquidityIs : ∀ (i : Nat) (moment : Moment), moments[i]? = some moment →
      (positionLiquidityAt moment.state position : Int) = replayedLiquidity moments position i)
    (step : ∀ (i : Nat) (moment next : Moment), moments[i]? = some moment →
      moments[i + 1]? = some next → 0 < positionLiquidityAt next.state position →
      accruedGrowthAfter moments i position side moment (accruedGrowthInState moment.state position side) =
        .ok (accruedGrowthInState next.state position side))
    (start : moments[place]? = some (.blockEnd read)) (holds : 0 < positionLiquidityAt read position) :
    ∀ (count : Nat) (later : Moment), moments[place + count]? = some later →
      Undisturbed moments position place count →
      positionLiquidityAt later.state position = positionLiquidityAt read position ∧
        ∃ credited, creditedFrom moments position side place count = .ok credited ∧
          accruedGrowthInState later.state position side =
            accruedGrowthInState read position side + credited := by
  intro count
  induction count with
  | zero =>
    intro later isLater _
    obtain rfl : Moment.blockEnd read = later := Option.some.inj (start.symm.trans isLater)
    exact ⟨rfl, 0, rfl, (U256.add_zero _).symm⟩
  | succ count ih =>
    intro later isLater undisturbed
    obtain ⟨mid, isMid⟩ : ∃ mid, moments[place + count]? = some mid := by
      have inRange : place + count < moments.length := by
        have := (List.getElem?_eq_some_iff.mp isLater).1
        omega
      exact ⟨moments[place + count], List.getElem?_eq_getElem inRange⟩
    have quiet : ∀ op, mid = .op op → ¬ op.IsLiquidityCallOn position := fun op eq =>
      undisturbed (place + count) op (by omega) (by omega) (eq ▸ isMid)
    obtain ⟨sameLiquidity, credited, creditedIs, growthIs⟩ :=
      ih mid isMid fun between op lo hi => undisturbed between op lo (by omega)
    have liquidityLater :
        positionLiquidityAt later.state position = positionLiquidityAt read position := by
      have atLater := liquidityIs (place + count + 1) later isLater
      have atMid := liquidityIs (place + count) mid isMid
      rw [replayedLiquidity_succ_of_quiet moments position (place + count) mid isMid quiet,
        ← atMid, sameLiquidity] at atLater
      exact_mod_cast atLater
    have stepIs := step (place + count) mid later isMid isLater (by rw [liquidityLater]; exact holds)
    rw [accruedGrowthAfter_of_quiet moments (place + count) position side mid _ quiet,
      growthIs] at stepIs
    refine ⟨liquidityLater, ?_⟩
    cases credit : growthCredited moments (place + count) position side mid with
    | ok d =>
      rw [credit] at stepIs
      refine ⟨credited + d, ?_, ?_⟩
      · simp only [creditedFrom, creditedIs, isMid, Blanc.CL.Outcome.map, credit]
      · exact (Blanc.CL.Outcome.ok.inj stepIs).symm.trans
          (Blanc.Lift.WordBits.U256.add_assoc _ _ _)
    | revert => rw [credit] at stepIs; cases stepIs
    | outOfFuel => rw [credit] at stepIs; cases stepIs

/-- **The statement from a block's end follows from the statement from moment to moment.** -/
theorem fees_accrue_undisturbed_of_fees_owed (owed : v4_fees_owed_headline) :
    v4_fees_accrue_undisturbed := by
  intro hist forks position side freshAt readAt inHist fresh le apart moments place read holds count
  obtain ⟨liquidityIs, -, step⟩ := owed hist forks position side freshAt fresh apart
  exact accrue_undisturbed_of_clauses liquidityIs step
    (momentsOnPool_blockEndPlace hist position.key freshAt readAt le inHist) holds count

end Blanc.V4.Headline
