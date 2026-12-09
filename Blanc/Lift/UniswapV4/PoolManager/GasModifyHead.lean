import Blanc.Lift.UniswapV4.PoolManager.GasModifyHeadA
import Blanc.Lift.UniswapV4.PoolManager.GasModifyHeadB
import Blanc.Lift.UniswapV4.PoolManager.GasModifyHeadC

/-!
# W12: the manager's `modifyLiquidity`, its head walked with its gas

The deployed pool manager from pc `0`, entered with the call data of `modifyLiquidity` for a
removal with empty hook data (`Req`), in a world and on call data that pass the path's tests
(`Facts`), to the test of the liquidity delta against zero at pc `0x1659`: 590 own steps,
**4513 gas** with the pool's first storage word read at the cold price (`head_walk`).

The path: the prologue and the dispatcher (seventeen comparisons); the decoding of the pool key
and the parameters into memory, each word tested for its width; the hook data's offset and
length; the lock flag (`TLOAD`), found set; the pool's id (`KECCAK256` of the key in memory) and
its storage slot (`pools[id]`, the id hashed with slot `6`); the pool's first word (`SLOAD`),
its price found not zero; the hook's permissions (the caller is not the hook, the delta is not
positive, and the hook's address does not ask for `beforeRemoveLiquidity`); the liquidity delta
cast to an `int128`; the parameters copied into a second record with the caller as owner; the
ticks tested (`lower < upper`, `MIN_TICK ≤ lower`, `upper ≤ MAX_TICK`); and a zeroed record for
the two ticks' flags and liquidity.

No step of this stretch writes storage or reads return data, a balance or code.
-/

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- **The head of `modifyLiquidity`, walked** (pc `0` to `0x1659`, 590 own steps, 4513 gas
with the one storage read priced cold): a fresh frame that is what `Req` says, in a world and
on call data that pass the path's tests (`Facts`), with at least that much gas, reaches the
test of the liquidity delta against zero with the stack and the memory stated, having spent
exactly that count of a start figure `G'` between `G` and `G + 2000`. -/
theorem head_walk {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (h0 : Sh W s []
      Memory.empty G 0)
    (hg : 4513 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [0x1b25, (U256.signextend 0xf (U256.signextend
      0xf (cw ctx 0xe4))), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw
      ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
      0x1c0, 0x5a6bcfda]
      (mm27 ctx) G' 4513 → Reach ⟨0x1659, ctx, s'⟩ P) :
    Reach ⟨0x0, ctx, s⟩ P := by
  refine hb0 R h0 (by omega) fun s1 G1 l1 u1 q1 => ?_
  refine hb1 R q1 (by omega) fun s2 G2 l2 u2 q2 => ?_
  refine hb2 R q2 (by omega) fun s3 G3 l3 u3 q3 => ?_
  refine hb3 R q3 (by omega) fun s4 G4 l4 u4 q4 => ?_
  refine hb4 R q4 (by omega) fun s5 G5 l5 u5 q5 => ?_
  refine hb5 R q5 (by omega) fun s6 G6 l6 u6 q6 => ?_
  refine hb6 R F q6 (by omega) fun s7 G7 l7 u7 q7 => ?_
  refine hb7 R F q7 (by omega) fun s8 G8 l8 u8 q8 => ?_
  refine hb8 R F q8 (by omega) fun s9 G9 l9 u9 q9 => ?_
  refine hb9 R q9 (by omega) fun s10 G10 l10 u10 q10 => ?_
  refine hb10 R F q10 (by omega) fun s11 G11 l11 u11 q11 => ?_
  refine hb11 R F q11 (by omega) fun s12 G12 l12 u12 q12 => ?_
  refine hb12 R q12 (by omega) fun s13 G13 l13 u13 q13 => ?_
  refine hb13 R F q13 (by omega) fun s14 G14 l14 u14 q14 => ?_
  refine hb14 R q14 (by omega) fun s15 G15 l15 u15 q15 => ?_
  refine hb15 R F q15 (by omega) fun s16 G16 l16 u16 q16 => ?_
  refine hb16 R F q16 (by omega) fun s17 G17 l17 u17 q17 => ?_
  refine hb17 R F q17 (by omega) fun s18 G18 l18 u18 q18 => ?_
  refine hb18 R q18 (by omega) fun s19 G19 l19 u19 q19 => ?_
  refine hb19 R F q19 (by omega) fun s20 G20 l20 u20 q20 => ?_
  refine hb20 R q20 (by omega) fun s21 G21 l21 u21 q21 => ?_
  refine hb21 R q21 (by omega) fun s22 G22 l22 u22 q22 => ?_
  refine hb22 R F q22 (by omega) fun s23 G23 l23 u23 q23 => ?_
  refine hb23 R q23 (by omega) fun s24 G24 l24 u24 q24 => ?_
  refine hb24 R q24 (by omega) fun s25 G25 l25 u25 q25 => ?_
  exact k _ _ (by omega) (by omega) q25

end Blanc.Lift.UniswapV4.PoolManager.GasModify
