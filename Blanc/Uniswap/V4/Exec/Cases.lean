import Blanc.Uniswap.V4.Exec.Lockstep

/-!
# Item 2: the model's adversarial cases and the C1 review's boundary cases, on the bytecode

The constructed cases of `evidence/.../model/c2/c2-model.md` (milestone 2) and the three boundary
cases of `model/c1-review/REVIEW.md` (point 1), each reached from a valid initialisation by real
calls on the deployed bytes and run in lockstep with the C2 model and the C1 specification
(`Blanc.V4.Exec.runCase`). The dust and extreme cases are in `CasesDust.lean` and
`CasesExtreme.lean`. Each `#eval` fails the module if any row differs.
-/

namespace Blanc.V4.Exec

open Jaune Blanc.V4 Blanc.Chain Blanc.CL

def P (t : Int) : Nat := TickMath.sqrtPriceAtTick t
def Q : Nat := 2 ^ 96

def key60 : PoolKey := ⟨0, token, 3000, tickIx 60, 0⟩

/-- Appendix E8: price `Q`, liquidity `2Q`, exact input 2 of token 1, target `Q + 1`. -/
def caseE8 : Case := ⟨"E8", key60, [
  .init Q, .modify (-60) 60 (2 ^ 97) 0,
  .swap false (-2) (Q + 1),
  .modify (-60) 60 0 0,
  .modify (-60) 60 (-(2 ^ 97)) 0]⟩

/-- A swap ending exactly on an initialised tick going down (stored tick −1 at price `P(0)`),
then a donation, an addition above, a poke, a rightward swap re-crossing 0, and the removals. -/
def caseEndOnTick : Case := ⟨"end on tick going down", key60, [
  .init (P 300), .modify 0 600 (10 ^ 18) 0, .modify (-600) 0 (10 ^ 18) 0,
  .swap true (-(10 ^ 30)) (P 0),
  .donate 1000 1000,
  .modify 0 600 (10 ^ 17) 0,
  .modify 0 600 0 0, .modify (-600) 0 0 0,
  .swap false (-(10 ^ 30)) (P 120 + 7),
  .modify 0 600 (-(11 * 10 ^ 17)) 0, .modify (-600) 0 (-(10 ^ 18)) 0]⟩

/-- Swaps across ticks with no liquidity, both ways, and an exact output. -/
def caseEmptyTicks : Case := ⟨"empty ticks", key60, [
  .init Q, .modify (-1200) (-600) (10 ^ 18) 0, .modify 600 1200 (10 ^ 18) 0,
  .swap true (-(10 ^ 24)) (P (-900)),
  .swap false (-(10 ^ 25)) (P 900),
  .swap true (10 ^ 15) (TickMath.minSqrtPrice + 1),
  .modify (-1200) (-600) (-(10 ^ 18)) 0, .modify 600 1200 (-(10 ^ 18)) 0]⟩

def key100 : PoolKey := ⟨0, token, 1000000, tickIx 60, 0⟩

/-- A 100% LP fee with a protocol fee of 1000 pips each way; the exact output reverts. -/
def caseFee100 : Case := ⟨"fee 100% + protocol", key100, [
  .init Q, .setProtocolFee (1000 + 1000 * 4096), .modify (-600) 600 (10 ^ 18) 0,
  .swap true (-(10 ^ 6)) (TickMath.minSqrtPrice + 1),
  .swap false (-(10 ^ 6)) (TickMath.maxSqrtPrice - 1),
  .swap true 1000 (TickMath.minSqrtPrice + 1),
  .donate 500 500,
  .modify (-600) 600 0 0,
  .modify (-600) 600 (-(10 ^ 18)) 0]⟩

/-- The C1 review's boundary cases: the stored tick exactly on a range boundary (60 is the lower
end of `[60, 120)` and the upper end of `[0, 60)` and `[-60, 60)`), a swap starting on a tick
price and ending exactly on one going up (stored tick 120, an upper end), and one going down from
there ending exactly on `P(60)`. -/
def caseBoundary : Case := ⟨"boundary", key60, [
  .init (P 60), .modify 60 120 (10 ^ 18) 0, .modify 0 60 (10 ^ 18) 0, .modify (-60) 60 (10 ^ 18) 0,
  .donate 1000 1000,
  .modify 60 120 0 0, .modify 0 60 0 0, .modify (-60) 60 0 0,
  .swap false (-(10 ^ 30)) (P 120),
  .donate 1000 1000,
  .modify 60 120 0 0, .modify 0 60 0 0, .modify (-60) 60 0 0,
  .swap true (-(10 ^ 30)) (P 60),
  .donate 1000 1000,
  .modify 60 120 0 0, .modify 0 60 0 0, .modify (-60) 60 0 0,
  .modify 60 120 (-(10 ^ 18)) 0, .modify 0 60 (-(10 ^ 18)) 0, .modify (-60) 60 (-(10 ^ 18)) 0]⟩

/-- Fee growth wrapping: a position of liquidity 1 takes three donations of `2^127 − 1` on each
side, so each global growth passes `2^256`; then `10^18` joins, a swap, pokes, removals. -/
def caseWrap : Case := ⟨"growth wraps", key60, [
  .init Q, .modify (-60) 60 1 0,
  .donate (2 ^ 127 - 1) (2 ^ 127 - 1), .donate (2 ^ 127 - 1) (2 ^ 127 - 1),
  .donate (2 ^ 127 - 1) (2 ^ 127 - 1),
  .modify (-60) 60 (10 ^ 18) 1,
  .swap true (-(10 ^ 15)) (P (-30)),
  .modify (-60) 60 0 0, .modify (-60) 60 0 1,
  .modify (-60) 60 (-1) 0, .modify (-60) 60 (-(10 ^ 18)) 1]⟩

#eval show IO Unit from do
  for c in [caseE8, caseEndOnTick, caseEmptyTicks, caseFee100, caseBoundary, caseWrap] do
    let _ ← runCase c (verbose := true)

end Blanc.V4.Exec
