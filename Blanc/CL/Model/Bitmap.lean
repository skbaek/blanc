import Blanc.CL.Model.State
import Blanc.CL.SwapFuel

/-!
# The bitmap search against the tick records

`TickBitmap.nextInitializedTickWithinOneWord`, run on a bitmap whose bit for compressed index
`256·w + j` is set exactly when the tick `(256·w + j)·spacing` has gross liquidity, with every
tick that has gross liquidity a multiple of the spacing, returns:

* searching at or below (`lte`): a tick `tn ≤ τ` such that no tick in `(tn, τ]` has gross
  liquidity, and the flag is set exactly when `tn` has gross liquidity (`nextInit_lte_spec`);
* searching above: a tick `tn > τ` such that no tick in `(τ, tn)` has gross liquidity, and the
  flag is set exactly when `tn` has (`nextInit_gt_spec`).

Both are stated over an abstract bitmap `W` and gross function `G` (`Blanc.CL.nextInit_lte_spec`,
`nextInit_gt_spec`, in `Blanc/CL/TickBitmap.lean`); here the model's `Pool.bitmapWord` is shown to
be such a bitmap (`bitmapWord_spec`).
-/

namespace Blanc.CL.Model

open TickMath

/-! ### Bits -/

variable {K : Type} [PositionKey K]

/-- The model's bitmap word: below `2^256`, bit `j` set iff tick `(256·w + j)·spacing` has gross
liquidity. -/
theorem bitmapWord_spec (s : Pool K) (w : Int) :
    s.bitmapWord w < 2 ^ 256 ∧ ∀ j < 256, (s.bitmapWord w).testBit j
      = decide (0 < (s.ticks ((w * 256 + (j : Int)) * s.tickSpacing)).gross) :=
  foldBits_spec (fun b : Nat => 0 < (s.ticks ((w * 256 + (b : Int)) * s.tickSpacing)).gross) 256

/-- The model's bitmap depends only on the gross liquidity and the spacing. -/
theorem bitmapWord_congr {s s' : Pool K} (hsp : s'.tickSpacing = s.tickSpacing)
    (hg : ∀ t, (s'.ticks t).gross = (s.ticks t).gross) : s'.bitmapWord = s.bitmapWord := by
  funext w
  unfold Pool.bitmapWord
  simp only [hsp, hg]

/-! ### The `int24` arithmetic of the search does not wrap -/

/-! ### The search -/



end Blanc.CL.Model
