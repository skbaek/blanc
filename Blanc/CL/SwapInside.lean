import Blanc.CL.Swap
import Blanc.CL.TickMathBracket
import Blanc.CL.TickMathMono
import Blanc.CL.TickMathRevert
import Blanc.CL.TickMathWord
import Blanc.CL.StepLaws
import Blanc.CL.Principal

/-!
# A swap raises the fee growth inside a range by exactly its step credits in the range (H11)

Goal `blanc-uniswap-line-v1`, unit hist-e (C1 arithmetic for F11). For `swap v q = .ok res` and
two ticks `lo < hi` whose bits are set in `v`'s bitmap (each a multiple of the spacing), the fee
growth inside `[lo, hi)` (`getFeeGrowthInside`, wrapping) of `res.view` on the side paid in is
that of `v` plus the growth of every step credit whose tick lies in `[lo, hi)`, modulo `2^256`;
on the other side it is unchanged.

**Why on the specification's view, not on the model.** The swap hypothesis of the interface
(`Blanc.V4.Proof.SwapRefines`) computes the swap on the raw stored words at the update place,
and no C2 model pool refines the raw words (risk R1: an unhashed word may collide with a written
slot); the interface states no fact that the swap reads only hashed words, so the swap on the raw
view cannot be moved to the masked view the ghost refines. The statement therefore asks of the
view only what the history can supply from the masked view on the hashed preimages: the stored
tick and price agree (`tickPrice`), both in range, the spacing valid, the active liquidity a
`uint128`, and the bits of `lo` and `hi` set (`BitSet`). Every other bitmap word and tick record
may be arbitrary: a crossing of any other tick changes neither outside growth of `lo` or `hi`.

* `BitSet bm sp t`: `t` is a multiple of `sp` and its bit is set in `bm`;
* `insideAt`: the fee growth inside `[lo, hi)` of a view on a side;
* `creditsIn lo hi cs`: the sum of the growth of the credits of `cs` whose tick lies in `[lo, hi)`;
* `SwapInsideStatement`: H11.
-/

namespace Blanc.CL

open TickMath SqrtPriceMath SwapMath

/-- **The bit of tick `t` is set** in the bitmap `bm` at spacing `sp`: `t` is a multiple of `sp`
and the bit of its compressed index `t / sp` (word `t / sp / 256`, bit `(t / sp) % 256`) is set. -/
def BitSet (bm : Int → Nat) (sp t : Int) : Prop :=
  t % sp = 0 ∧ (bm (t / sp / 256)).testBit ((t / sp) % 256).toNat = true

/-- The side a swap pays in: side 0 for `zeroForOne`, side 1 otherwise. -/
def paidSide (zf : Bool) : Fin 2 := if zf then 0 else 1

/-- **The fee growth inside `[lo, hi)`** of a view on side `i` (`Pool.getFeeGrowthInside`). -/
def insideAt (v : PoolView) (lo hi : Int) (i : Fin 2) : Nat :=
  getFeeGrowthInside v.tick lo hi (v.feeGrowthGlobal i) ((v.ticks lo).outside i) ((v.ticks hi).outside i)

/-- The credits of `cs` at a tick in `[lo, hi)`, summed. -/
def creditsIn (lo hi : Int) (cs : List StepCredit) : Nat :=
  ((cs.filter fun c => decide (lo ≤ c.tick ∧ c.tick < hi)).map (·.growth)).sum

/-- **H11, `swap_inside`.** A returning swap from a view whose stored tick and price agree, whose
spacing is valid, whose active liquidity is a `uint128` and every bitmap word a `uint256`, and in
whose bitmap the bits of `lo < hi` are set: on the side paid in, the growth inside `[lo, hi)`
after is the growth before plus the step credits at ticks in `[lo, hi)`, modulo `2^256`; on the
other side it is unchanged. -/
def SwapInsideStatement : Prop :=
  ∀ (v : PoolView) (q : SwapParams) (res : SwapResult) (lo hi : Int),
    swap v q = .ok res → lo < hi →
    1 ≤ v.tickSpacing → v.tickSpacing ≤ 32767 → (∀ w, v.bitmap w < 2 ^ 256) →
    BitSet v.bitmap v.tickSpacing lo → BitSet v.bitmap v.tickSpacing hi →
    -887272 ≤ v.tick → v.tick < 887272 →
    minSqrtPrice ≤ v.sqrtPrice → v.sqrtPrice < maxSqrtPrice →
    sqrtPriceAtTick v.tick ≤ v.sqrtPrice → v.sqrtPrice ≤ sqrtPriceAtTick (v.tick + 1) →
    v.liquidity < 2 ^ 128 →
    ∀ i : Fin 2, insideAt res.view lo hi i =
      (insideAt v lo hi i + if i = paidSide q.zeroForOne then creditsIn lo hi res.credits else 0) % 2 ^ 256

end Blanc.CL
