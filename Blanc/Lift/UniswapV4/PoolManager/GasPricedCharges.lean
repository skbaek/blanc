import Blanc.Lift.UniswapV4.PoolManager.GasModifyTicks

/-!
# The manager's `modifyLiquidity` charges for a removal, priced by what the walk knows

The parts of the removal's charge (the shape of the headline figure's `Lp.modifyFigureAt`), with
the numerals the priced walks prove, each beside the lemma that proves it:

1. `15292` in place of `53692` for the head and both tick updates (`ticks_walk_priced`,
   `tickFlagsChargePriced`): both ticks' first words are written warm and nonzero.
2. The bitmap flips, `24432` and `24450` when taken, unchanged (the bit-set fact a cheaper price
   needs is not one the walk carries).
3. `2297 + insideBranchReserve + 2365 + 3187` in place of `… + 24387`: the position word is re-read
   warm and written warm and nonzero (`positionLoad_walk_priced`, `positionUpdate_walk_priced`);
   `to_position_fees_priced` composes 1–3.
4. `48924` for the fees owed, unchanged (the checkpoint words may be set from zero).
5. `15161` and `15155` in place of `66461` and `66455` for a cleared tick's record
   (`clearTicks_walkPriced`: each word is written zero).
6. The principal by side: `5439` below and `5124` above unchanged; in range `13134` in place of
   `32334`, the pool's active liquidity written warm and nonzero
   (`principal_inside_active_store_priced`, `7261` in place of `26461`, to be threaded through the
   route's in-range arm).
7. `3217 + 1392` unchanged.
-/

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift

/-- **The removal's manager charge by branch, as the walks counted it** (every read cold and every
write `22100`): `inside` is the fee-growth branch's reserve and `route` the principal's charge for
the price side. -/
def modifyChargeAt (lowerClear upperClear : Bool) (inside route : Nat) : Nat :=
  53692 + (if lowerClear then 24432 else 10) + (if upperClear then 24450 else 29) +
    2297 + inside + 2365 + 24387 + 48924 +
    ((if lowerClear then 66461 else 26) + (if upperClear then 66455 else 20) + 15 + route) +
    3217 + 1392

/-- **The removal's manager charge by branch, priced by what the walk knows.** `route` is the
priced principal charge for the side: `5439` below, `13134` in range, `5124` above. -/
def modifyChargePriced (lowerClear upperClear : Bool) (inside route : Nat) : Nat :=
  15292 + (if lowerClear then 24432 else 10) + (if upperClear then 24450 else 29) +
    2297 + inside + 2365 + 3187 + 48924 +
    ((if lowerClear then 15161 else 26) + (if upperClear then 15155 else 20) + 15 + route) +
    3217 + 1392

/-- **Each part's priced numeral, in one place.** The head and tick updates save `38400`
(`tickFlagsChargePriced`), the position update `21200`, each cleared tick `51300`, and the in-range
principal `19200`; the branch charge falls by their sum. -/
theorem modifyCharges_priced :
    (∀ W ctx, tickFlagsChargePriced W ctx + 38400 = tickFlagsCharge W ctx) ∧
    3187 + 21200 = 24387 ∧ 15161 + 51300 = 66461 ∧ 15155 + 51300 = 66455 ∧
    7261 + 19200 = 26461 ∧ 13134 + 19200 = 32334 ∧
    (∀ lowerClear upperClear inside route,
      modifyChargePriced lowerClear upperClear inside route + 38400 + 21200 +
          (if lowerClear then 51300 else 0) + (if upperClear then 51300 else 0) =
        modifyChargeAt lowerClear upperClear inside route) := by
  refine ⟨tickFlagsChargePriced_add, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro lowerClear upperClear inside route
  unfold modifyChargePriced modifyChargeAt
  cases lowerClear <;> cases upperClear <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The in-range branch without a clear: `181452` as walked, `102652` priced. -/
theorem modifyCharge_inside_noClear :
    modifyChargeAt false false 12744 32334 = 181452 ∧
      modifyChargePriced false false 12744 13134 = 102652 := ⟨rfl, rfl⟩

end Blanc.Lift.UniswapV4.PoolManager.GasModify
