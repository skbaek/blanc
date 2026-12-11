import Blanc.Lift.UniswapV4.PoolManager.GasModifyTicks

/-!
# The manager's `modifyLiquidity` charges for a removal, priced by what the walk knows

The parts of the removal's charge (the shape of the headline figure's `Lp.modifyFigureAt`), with
the numerals the priced walks prove, each beside the lemma that proves it:

1. `15292` in place of `53692` for the head and both tick updates (`ticks_walk_priced`,
   `tickFlagsChargePriced`): both ticks' first words are written warm and nonzero.
2. The bitmap flips, `22332` and `22350` in place of `24432` and `24450` when taken
   (`tickFlags_walk_priced`): each word is read just before it is written, so the write is warm
   (whether it sets a clear word needs a bit-set fact the walk does not carry).
3. `297 + insideBranchReserve + 2365 + 3187` in place of `2297 + … + 24387`: the pool's first word
   is re-read warm at `0x1681` (`inside_to_first_branch_priced`, the head reads it at `0x3577`,
   `head_walk_mark`), and the position word is re-read warm and written warm and nonzero
   (`positionLoad_walk_priced`, `positionUpdate_walk_priced`); `to_position_fees_priced`
   composes 1–3 and hands on the pool's first word's warmth.
4. `44724` in place of `48924` for the fees owed (`position_fees_forward_priced`): both
   checkpoint words are read before they are written, so both writes are warm (they may be set
   from zero, so not cheaper).
5. `15161` and `15155` in place of `66461` and `66455` for a cleared tick's record
   (`clearTicks_walkPriced`: each word is written zero).
6. The principal by side, with the pool's first word read warm at `0x189c`
   (`principal_nonzero_route_priced`, `2000` less on each side): `3439` below and `3124` above
   in place of `5439` and `5124`; in range `9134` in place of `32334`, the pool's active liquidity
   also re-read warm and written warm and nonzero (`principal_inside_active_store_priced`, `5261`
   in place of `26461`).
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
priced principal charge for the side: `3439` below, `9134` in range, `3124` above. -/
def modifyChargePriced (lowerClear upperClear : Bool) (inside route : Nat) : Nat :=
  15292 + (if lowerClear then 22332 else 10) + (if upperClear then 22350 else 29) +
    297 + inside + 2365 + 3187 + 44724 +
    ((if lowerClear then 15161 else 26) + (if upperClear then 15155 else 20) + 15 + route) +
    3217 + 1392

/-- **Each part's priced numeral, in one place.** The head and tick updates save `38400`
(`tickFlagsChargePriced`), each taken flip `2100`, the pool's first word's re-read `2000`, the
position update `21200`, the fee checkpoints `4200`, each cleared tick `51300`; the principal
saves `2000` on each side for its read of the pool's first word and, in range, `21200` more for
the active liquidity. Outside the route, the branch charge falls by `65800`, and `53400` per
cleared tick. -/
theorem modifyCharges_priced :
    (∀ W ctx, tickFlagsChargePriced W ctx + 38400 +
        (if U256.eqCheck (lowerSame W ctx) 0 = 0 then 0 else 2100) +
        (if U256.eqCheck (upperSame W ctx) 0 = 0 then 0 else 2100) = tickFlagsCharge W ctx) ∧
    22332 + 2100 = 24432 ∧ 22350 + 2100 = 24450 ∧ 297 + 2000 = 2297 ∧
    3187 + 21200 = 24387 ∧ 44724 + 4200 = 48924 ∧
    15161 + 51300 = 66461 ∧ 15155 + 51300 = 66455 ∧
    5261 + 21200 = 26461 ∧
    3439 + 2000 = 5439 ∧ 9134 + 2000 + 21200 = 32334 ∧ 3124 + 2000 = 5124 ∧
    (∀ lowerClear upperClear inside route,
      modifyChargePriced lowerClear upperClear inside route + 65800 +
          (if lowerClear then 53400 else 0) + (if upperClear then 53400 else 0) =
        modifyChargeAt lowerClear upperClear inside route) := by
  refine ⟨tickFlagsChargePriced_add, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro lowerClear upperClear inside route
  unfold modifyChargePriced modifyChargeAt
  cases lowerClear <;> cases upperClear <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

/-- The in-range branch without a clear: `181452` as walked, `92452` priced. -/
theorem modifyCharge_inside_noClear :
    modifyChargeAt false false 12744 32334 = 181452 ∧
      modifyChargePriced false false 12744 9134 = 92452 := ⟨rfl, rfl⟩

/-- The other branches, as walked and priced: below without a clear `150276` and `82476`; above
without a clear `149999` and `82199`; in range with both ticks cleared `363165` (the worst case,
`Lp.modifyFigure`) and `167365`. -/
theorem modifyCharge_branches :
    modifyChargeAt false false 8463 5439 = 150276 ∧
      modifyChargePriced false false 8463 3439 = 82476 ∧
    modifyChargeAt false false 8501 5124 = 149999 ∧
      modifyChargePriced false false 8501 3124 = 82199 ∧
    modifyChargeAt true true 12744 32334 = 363165 ∧
      modifyChargePriced true true 12744 9134 = 167365 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end Blanc.Lift.UniswapV4.PoolManager.GasModify
