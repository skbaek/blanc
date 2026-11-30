import Blanc.Lift.UniswapV4.PoolManager.GasModifyKit

/-!
# W12: the manager's `modifyLiquidity`, the vocabulary of the two tick updates (generated in part)

What the walk of the two tick updates of a removal (`GasModifyTicks.lean`) reads and names: the
words and the two worlds it names, the tests it needs (`TickFacts`), the memory versions it adds
and the words read back. The module is written by `hgen.py`/`hmk2.py` from an independent
symbolic trace of the deployed bytes; the kernel checks every statement, and the generator is
not trusted.
-/

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-! ### Words and worlds the walk names -/

/-- The lower tick's storage slot, `ticks[lower]` (the tick hashed with the pool's slot plus `4`)
  (step 608, pc `0x1b3b`). -/
def lowerSlot (ctx : CallContext) : U256 :=
  (keccakTwoWords (U256.signextend 0x2 (U256.signextend 0x2 (cw ctx 0xa4))) ((poolSlot ctx) + 0x4))

/-- The lower tick's first word (`liquidityNet | liquidityGross`) before the removal (step 611, pc
  `0x1b40`). -/
def lowerWord (W : World) (ctx : CallContext) : U256 :=
  (sget W ctx (lowerSlot ctx))

/-- The lower tick's gross liquidity after the removal, before it is masked to 128 bits (step 631,
  pc `0x4587`). -/
def lowerGross (W : World) (ctx : CallContext) : U256 :=
  ((U256.and (U256.and (lowerWord W ctx) 0xffffffffffffffffffffffffffffffff)
    0xffffffffffffffffffffffffffffffff) + (U256.signextend 0xf (U256.signextend 0xf
    (U256.signextend 0xf (cw ctx 0xe4)))))

/-- Whether the lower tick's gross liquidity is zero after exactly when it was before (the tick is
  not flipped) (step 647, pc `0x1b69`). -/
def lowerSame (W : World) (ctx : CallContext) : U256 :=
  (U256.eqCheck (U256.eqCheck (U256.and (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff) 0)
    (U256.eqCheck (U256.and (lowerWord W ctx) 0xffffffffffffffffffffffffffffffff) 0))

/-- The lower tick's net liquidity after the removal (the net before plus the delta), as a word
  (step 669, pc `0x3d43`). -/
def lowerNet (W : World) (ctx : CallContext) : U256 :=
  ((U256.signextend 0xf (U256.arithmeticShiftRight (lowerWord W ctx) (U256.toNat 0x80))) +
    (U256.signextend 0xf (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4)))))

/-- Whether the lower tick's new net liquidity is outside an `int128` (step 677, pc `0x3d7b`). -/
def lowerNetOut (W : World) (ctx : CallContext) : U256 :=
  (U256.or (U256.sgtCheck (lowerNet W ctx) 0x7fffffffffffffffffffffffffffffff) (U256.sltCheck
    (lowerNet W ctx) 0xffffffffffffffffffffffffffffffff80000000000000000000000000000000))

/-- The world after the lower tick's first word is written (step 687, pc `0x1b85`). -/
def worldLower (W : World) (ctx : CallContext) : World :=
  (sstoreWorld W ctx.recipient (lowerSlot ctx) (U256.or (U256.and (lowerGross W ctx)
    0xffffffffffffffffffffffffffffffff) ((lowerNet W ctx) <<< U256.toNat 0x80)))

/-- The upper tick's storage slot, `ticks[upper]` (step 703, pc `0x1b99`). -/
def upperSlot (ctx : CallContext) : U256 :=
  (keccakTwoWords (U256.signextend 0x2 (U256.signextend 0x2 (cw ctx 0xc4))) ((poolSlot ctx) + 0x4))

/-- The upper tick's first word, read after the lower tick's is written (step 705, pc `0x1b9b`). -/
def upperWord (W : World) (ctx : CallContext) : U256 :=
  (sget (worldLower W ctx) ctx (upperSlot ctx))

/-- The upper tick's gross liquidity after the removal, before it is masked to 128 bits (step 725,
  pc `0x4587`). -/
def upperGross (W : World) (ctx : CallContext) : U256 :=
  ((U256.and (U256.and (upperWord W ctx) 0xffffffffffffffffffffffffffffffff)
    0xffffffffffffffffffffffffffffffff) + (U256.signextend 0xf (U256.signextend 0xf
    (U256.signextend 0xf (cw ctx 0xe4)))))

/-- Whether the upper tick's gross liquidity is zero after exactly when it was before (the tick is
  not flipped) (step 742, pc `0x1bd5`). -/
def upperSame (W : World) (ctx : CallContext) : U256 :=
  (U256.eqCheck (U256.eqCheck (U256.and (upperGross W ctx) 0xffffffffffffffffffffffffffffffff) 0)
    (U256.eqCheck (U256.and (upperWord W ctx) 0xffffffffffffffffffffffffffffffff) 0))

/-- The upper tick's net liquidity after the removal (the net before minus the delta), as a word
  (step 756, pc `0x1be8`). -/
def upperNet (W : World) (ctx : CallContext) : U256 :=
  ((U256.signextend 0xf (U256.arithmeticShiftRight (upperWord W ctx) (U256.toNat 0x80))) -
    (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))))

/-- Whether the upper tick's new net liquidity is outside an `int128` (step 764, pc `0x1c20`). -/
def upperNetOut (W : World) (ctx : CallContext) : U256 :=
  (U256.or (U256.sltCheck (upperNet W ctx)
    0xffffffffffffffffffffffffffffffff80000000000000000000000000000000) (U256.sgtCheck (upperNet W
    ctx) 0x7fffffffffffffffffffffffffffffff))

/-- The world after both ticks' first words are written (step 778, pc `0x1c41`). -/
def worldTicks (W : World) (ctx : CallContext) : World :=
  (sstoreWorld (worldLower W ctx) ctx.recipient (upperSlot ctx) (U256.or (U256.and (upperGross W
    ctx) 0xffffffffffffffffffffffffffffffff) ((upperNet W ctx) <<< U256.toNat 0x80)))

/-! ### What the path tests

Each field is the word a `JUMPI` of the path pops, with the value the path needs of it. -/

/-- **What the two tick updates need of the world**, for a delta that is not zero, as the words
their tests pop. -/
structure TickFacts (W : World) (ctx : CallContext) : Prop where
  /-- The liquidity delta is not zero (pc `0x1659`). -/
  removing : (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))) ≠ 0
  /-- The lower tick's gross liquidity is at least the amount removed: the sum does not carry past
    128 bits (`LiquidityMath.addDelta`, pc `0x4590`). -/
  lowerGrossFits : ((lowerGross W ctx) >>> U256.toNat 0x80) = 0x0
  /-- The lower tick's gross liquidity is not zero before the removal (pc `0x1b6f`). -/
  lowerGrossBefore : (U256.eqCheck (U256.and (lowerWord W ctx) 0xffffffffffffffffffffffffffffffff)
    0) = 0x0
  /-- The lower tick's new net liquidity is an `int128` (pc `0x3d7f`). -/
  lowerNetFits : (lowerNetOut W ctx) = 0x0
  /-- The upper tick's gross liquidity is at least the amount removed (`LiquidityMath.addDelta`, pc
    `0x4590`). -/
  upperGrossFits : ((upperGross W ctx) >>> U256.toNat 0x80) = 0x0
  /-- The upper tick's gross liquidity is not zero before the removal (pc `0x1bdb`). -/
  upperGrossBefore : (U256.eqCheck (U256.and (upperWord W ctx) 0xffffffffffffffffffffffffffffffff)
    0) = 0x0
  /-- The upper tick's new net liquidity is an `int128` (pc `0x1c24`). -/
  upperNetFits : (upperNetOut W ctx) = 0x0
  /-- The liquidity delta is negative (pc `0x1c57`). -/
  deltaNegative : (U256.eqCheck (U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf (cw ctx
    0xe4))) 0x0) 0) = 0x0

/-! ### The memory the path builds -/

/-- The memory after step 600 (pc `0x1b31`): a word written at `0x0`. -/
def mm28 (ctx : CallContext) : Memory :=
  (mm27 ctx).write (U256.toNat 0x0) (U256.toBytes (U256.signextend 0x2 (U256.signextend 0x2 (cw ctx
    0xa4))))

theorem mm28_size (ctx : CallContext) : (mm28 ctx).size = 768 :=
  (size_mstore (mm27_size ctx) (by decide) (U256.toNat 0x0) (U256.signextend 0x2 (U256.signextend
    0x2 (cw ctx 0xa4)))).trans (by decide +kernel)

/-- The memory after step 603 (pc `0x1b35`): a word written at `0x20`. -/
def mm29 (ctx : CallContext) : Memory :=
  (mm28 ctx).write (U256.toNat 0x20) (U256.toBytes ((poolSlot ctx) + 0x4))

theorem mm29_size (ctx : CallContext) : (mm29 ctx).size = 768 :=
  (size_mstore (mm28_size ctx) (by decide) (U256.toNat 0x20) ((poolSlot ctx) + 0x4)).trans
    (by decide +kernel)

/-- The memory after step 691 (pc `0x1b8a`): a word written at `0x2a0`. -/
def mm30 (W : World) (ctx : CallContext) : Memory :=
  (mm29 ctx).write (U256.toNat 0x2a0) (U256.toBytes (U256.and (lowerGross W ctx)
    0xffffffffffffffffffffffffffffffff))

theorem mm30_size (W : World) (ctx : CallContext) : (mm30 W ctx).size = 768 :=
  (size_mstore (mm29_size ctx) (by decide) (U256.toNat 0x2a0) (U256.and (lowerGross W ctx)
    0xffffffffffffffffffffffffffffffff)).trans (by decide +kernel)

/-- The memory after step 693 (pc `0x1b8c`): a word written at `0x280`. -/
def mm31 (W : World) (ctx : CallContext) : Memory :=
  (mm30 W ctx).write (U256.toNat 0x280) (U256.toBytes (U256.eqCheck (lowerSame W ctx) 0))

theorem mm31_size (W : World) (ctx : CallContext) : (mm31 W ctx).size = 768 :=
  (size_mstore (mm30_size W ctx) (by decide) (U256.toNat 0x280) (U256.eqCheck (lowerSame W ctx)
    0)).trans (by decide +kernel)

/-- The memory after step 698 (pc `0x1b92`): a word written at `0x0`. -/
def mm32 (W : World) (ctx : CallContext) : Memory :=
  (mm31 W ctx).write (U256.toNat 0x0) (U256.toBytes (U256.signextend 0x2 (U256.signextend 0x2 (cw
    ctx 0xc4))))

theorem mm32_size (W : World) (ctx : CallContext) : (mm32 W ctx).size = 768 :=
  (size_mstore (mm31_size W ctx) (by decide) (U256.toNat 0x0) (U256.signextend 0x2 (U256.signextend
    0x2 (cw ctx 0xc4)))).trans (by decide +kernel)

/-- The memory after step 700 (pc `0x1b95`): a word written at `0x20`. -/
def mm33 (W : World) (ctx : CallContext) : Memory :=
  (mm32 W ctx).write (U256.toNat 0x20) (U256.toBytes ((poolSlot ctx) + 0x4))

theorem mm33_size (W : World) (ctx : CallContext) : (mm33 W ctx).size = 768 :=
  (size_mstore (mm32_size W ctx) (by decide) (U256.toNat 0x20) ((poolSlot ctx) + 0x4)).trans
    (by decide +kernel)

/-- The memory after step 783 (pc `0x1c47`): a word written at `0x2e0`. -/
def mm34 (W : World) (ctx : CallContext) : Memory :=
  (mm33 W ctx).write (U256.toNat 0x2e0) (U256.toBytes (U256.and (upperGross W ctx)
    0xffffffffffffffffffffffffffffffff))

theorem mm34_size (W : World) (ctx : CallContext) : (mm34 W ctx).size = 768 :=
  (size_mstore (mm33_size W ctx) (by decide) (U256.toNat 0x2e0) (U256.and (upperGross W ctx)
    0xffffffffffffffffffffffffffffffff)).trans (by decide +kernel)

/-- The memory after step 787 (pc `0x1c4c`): a word written at `0x2c0`. -/
def mm35 (W : World) (ctx : CallContext) : Memory :=
  (mm34 W ctx).write (U256.toNat 0x2c0) (U256.toBytes (U256.eqCheck (upperSame W ctx) 0))

theorem mm35_size (W : World) (ctx : CallContext) : (mm35 W ctx).size = 768 :=
  (size_mstore (mm34_size W ctx) (by decide) (U256.toNat 0x2c0) (U256.eqCheck (upperSame W ctx)
    0)).trans (by decide +kernel)

/-! ### Words read back from the memory -/

theorem mm27_w80 (ctx : CallContext) :
    (mm27 ctx).wordAt (U256.toNat 0x80) = (poolSlot ctx) :=
  (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x2e0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x2c0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x2a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x280) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x40) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x260) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x240) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x220) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x200) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x1e0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x1c0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x40) _ (by decide +kernel)).trans <|
    (mm15_w80 ctx)

theorem mm29_w0 (ctx : CallContext) :
    (mm29 ctx).wordAt (U256.toNat 0x0) = (U256.signextend 0x2 (U256.signextend 0x2 (cw ctx 0xa4)))
      :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem mm29_w20 (ctx : CallContext) :
    (mm29 ctx).wordAt (U256.toNat 0x20) = ((poolSlot ctx) + 0x4) :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem mm33_w0 (W : World) (ctx : CallContext) :
    (mm33 W ctx).wordAt (U256.toNat 0x0) = (U256.signextend 0x2 (U256.signextend 0x2 (cw ctx
      0xc4))) :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem mm33_w20 (W : World) (ctx : CallContext) :
    (mm33 W ctx).wordAt (U256.toNat 0x20) = ((poolSlot ctx) + 0x4) :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem mm35_w280 (W : World) (ctx : CallContext) :
    (mm35 W ctx).wordAt (U256.toNat 0x280) = (U256.eqCheck (lowerSame W ctx) 0) :=
  (wordAt_mstore_ne _ (U256.toNat 0x280) (U256.toNat 0x2c0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x280) (U256.toNat 0x2e0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x280) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x280) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x280) _

/-! ### The jump destinations of the path -/

theorem jd1b25 : jumpdestOk code (0x1b25 : U256).toNat = true := by decide +kernel

theorem jd1b61 : jumpdestOk code (0x1b61 : U256).toNat = true := by decide +kernel

theorem jd1b7e : jumpdestOk code (0x1b7e : U256).toNat = true := by decide +kernel

theorem jd1bbc : jumpdestOk code (0x1bbc : U256).toNat = true := by decide +kernel

theorem jd3d3a : jumpdestOk code (0x3d3a : U256).toNat = true := by decide +kernel

theorem jd456e : jumpdestOk code (0x456e : U256).toNat = true := by decide +kernel

end Blanc.Lift.UniswapV4.PoolManager.GasModify
