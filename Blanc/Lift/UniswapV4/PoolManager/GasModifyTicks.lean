import Blanc.Lift.UniswapV4.PoolManager.GasModifyTicksA
import Blanc.Lift.UniswapV4.PoolManager.GasModifyTicksB

/-!
# W12: the manager's `modifyLiquidity`, the two tick updates of a removal walked with their gas

From the head's last state (`head_walk`, the test of the liquidity delta against zero at pc
`0x1659`), for a delta that is not zero, to the test of the lower tick's flip flag at pc `0x1c5e`:
210 own steps, at most **49179 gas** (`ticks_walk`; 53692 from the frame's entry). For each of the
two ticks in turn: the tick's slot (`ticks[tick]`, the tick hashed with the pool's slot plus
`4`); its first word read (`SLOAD`, priced cold); the gross liquidity lowered by the amount
(`LiquidityMath.addDelta`, tested for underflow) and found not zero before; the net liquidity
moved by the amount (the lower tick's down, the upper tick's up, each tested for an `int128`);
the word written back (`SSTORE`, priced at its worst case `22100`); and the flip flag and the
gross liquidity after kept in memory.

The world the stretch ends in is the entry world with the two words written (`worldLower`,
`worldTicks`): the second read is of the world after the first write, so no premise about the two
slots being apart is made here.
-/

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- **The two tick updates of a removal, walked** (pc `0x1659` to `0x1c5e`, 210 own steps, at most
49179 gas: two storage reads priced cold and two writes priced at `22100`): from the head's
last state, with a liquidity delta that is not zero and the tests of `TickFacts` passing, the
frame reaches the test of the lower tick's flip flag, in the world with both ticks' first
words written, having spent exactly the count stated of a start figure `G'` between `G` and
`G + 48200`. -/
theorem ticks_walk {s : Frame.State} {G : Nat} (R : Req ctx) (T : TickFacts W ctx)
    (h590 : Sh W s [0x1b25, (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))), 0x0, 0x140,
      (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf
      (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm27 ctx) G 4513)
    (hg : 53692 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 48200 → Sh (worldTicks W ctx) s' [0x1c85, (U256.eqCheck
      (lowerSame W ctx) 0), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw
      ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
      0x1c0, 0x5a6bcfda]
      (mm35 W ctx) G' 53692 → Reach ⟨0x1c5e, ctx, s'⟩ P) :
    Reach ⟨0x1659, ctx, s⟩ P := by
  refine tb0 R T h590 (by omega) fun s1 G1 l1 u1 q1 => ?_
  refine tb1 R T q1 (by omega) fun s2 G2 l2 u2 q2 => ?_
  refine tb2 R T q2 (by omega) fun s3 G3 l3 u3 q3 => ?_
  refine tb3 R T q3 (by omega) fun s4 G4 l4 u4 q4 => ?_
  refine tb4 R q4 (by omega) fun s5 G5 l5 u5 q5 => ?_
  refine tb5 R T q5 (by omega) fun s6 G6 l6 u6 q6 => ?_
  refine tb6 R T q6 (by omega) fun s7 G7 l7 u7 q7 => ?_
  refine tb7 R T q7 (by omega) fun s8 G8 l8 u8 q8 => ?_
  refine tb8 R T q8 (by omega) fun s9 G9 l9 u9 q9 => ?_
  exact k _ _ (by omega) (by omega) q9

end Blanc.Lift.UniswapV4.PoolManager.GasModify
