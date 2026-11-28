import Blanc.Uniswap.V4.Exec.Cases

/-!
# Item 2: the extreme prices and the per-tick cap, on the bytecode

* A pool initialised at `MIN_SQRT_PRICE` (tick `MIN_TICK`), one full-range position, a swap to
  `MAX_SQRT_PRICE − 1` across every bitmap word of spacing 1; and the mirror from
  `MAX_SQRT_PRICE − 1`.
* Spacing 1: the per-tick cap `maxLiquidityPerTick 1` on `[MIN, MIN+1)` and `[MAX−1, MAX)`; one
  more unit reverts (`TickLiquidityOverflow`); exact inputs of `10^20` to both price limits;
  removals.
-/

namespace Blanc.V4.Exec

open Jaune Blanc.V4 Blanc.Chain Blanc.CL

def key1s : PoolKey := ⟨0, token, 3000, tickIx 1, 0⟩

def caseMinPrice : Case := ⟨"init at MIN price", key1s, [
  .init TickMath.minSqrtPrice, .modify (-887272) 887272 (10 ^ 18) 0,
  .swap false (-(10 ^ 38)) (TickMath.maxSqrtPrice - 1),
  .modify (-887272) 887272 (-(10 ^ 18)) 0]⟩

def caseMaxPrice : Case := ⟨"init at MAX price - 1", key1s, [
  .init (TickMath.maxSqrtPrice - 1), .modify (-887272) 887272 (10 ^ 18) 0,
  .swap true (-(10 ^ 38)) (TickMath.minSqrtPrice + 1),
  .modify (-887272) 887272 (-(10 ^ 18)) 0]⟩

def capLiq : Nat := Model.maxLiquidityPerTick 1

def caseCap : Case := ⟨"extremes + cap", key1s, [
  .init Q, .modify (-887272) (-887271) capLiq 0, .modify 887271 887272 capLiq 0,
  .modify (-887272) (-887271) 1 1,
  .swap true (-(10 ^ 20)) (TickMath.minSqrtPrice + 1),
  .swap false (-(10 ^ 20)) (TickMath.maxSqrtPrice - 1),
  .modify (-887272) (-887271) (-capLiq) 0, .modify 887271 887272 (-capLiq) 0]⟩

#eval show IO Unit from do
  for c in [caseCap, caseMinPrice, caseMaxPrice] do
    let _ ← runCase c (verbose := true)

end Blanc.V4.Exec
