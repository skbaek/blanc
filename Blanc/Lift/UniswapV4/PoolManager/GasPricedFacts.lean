import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityPosition

/-!
# What a removal tells the priced walk about the words it rewrites

A removal adds a negative liquidity delta `d` to a stored liquidity word's low half and checks
that the sum fits in 128 bits (`positionLiquiditySum old d >>> 128 = 0`, the deployed
`LiquidityMath.addDelta`). If the stored word were zero the sum would be `d` itself, whose top
bit is set: so the stored word is not zero, and its write-back does not set a clear word
(`Sh.sstore_nz`, `Sh.sstore_warm_nz`). This holds for the position's liquidity word and, in
range, for the pool's active liquidity word.
-/

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift

/-- **A stored liquidity word a removal fits under is not zero**: with `d` negative and the
checked sum `positionLiquiditySum old d` within 128 bits, `old ≠ 0`. -/
theorem word_ne_zero_of_neg_fits {old d : U256}
    (neg : U256.eqCheck (U256.sltCheck d 0) 0 = 0)
    (fits : positionLiquiditySum old d >>> (128 : Nat) = 0) : old ≠ 0 := by
  rintro rfl
  have hand : ((0 : U256).and mask128W).and mask128W = 0 := by decide
  have hsum : positionLiquiditySum 0 d = d := by
    unfold positionLiquiditySum
    rw [hand]
    apply U256.toNat_inj
    rw [U256.toNat_add, show (0 : U256).toNat = 0 from rfl, Nat.zero_add]
    exact Nat.lowBits_eq_of_lt (U256.toNat_lt d)
  rw [hsum] at fits
  have small : d.toNat < 2 ^ 128 := by
    have h := congrArg U256.toNat fits
    rw [U256.toNat_shiftRight, show (0 : U256).toNat = 0 from rfl, Nat.shiftRight_eq_div_pow] at h
    exact (Nat.div_eq_zero_iff_lt (by positivity)).1 h
  have slt : U256.sltCheck d 0 ≠ 0 := by
    intro hz
    rw [hz] at neg
    exact U256.eqCheck_ne_zero_iff.2 rfl neg
  have hneg := U256.sltCheck_ne_zero_iff.1 slt
  have hd : d.toInt = d.toNat := by
    unfold U256.toInt
    rw [if_pos (by omega)]
  have h0 : (0 : U256).toInt = 0 := by decide
  rw [hd, h0] at hneg
  omega

end Blanc.Lift.UniswapV4.PoolManager.GasModify
