import Blanc.Lift.UniswapV4.PoolManager.GasModifyHeadA
import Blanc.Lift.UniswapV4.PoolManager.GasModifyHeadB
import Blanc.Lift.UniswapV4.PoolManager.GasModifyHeadC
import Blanc.Lift.GasWalkPriced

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


/-! ### The head, handing on the pool's first word's warmth

The head reads the pool's first word (`slot0`, at `poolSlot`) at `0x3577`; a later read of it in
the same frame is warm. `hb15_mark` is `hb15` with that read handing on its warmth, and
`head_walk_mark` is `head_walk` with the warmth carried to its end (no step after it makes a
call). The count is unchanged. -/

/-- `hb15` (steps 360 to 383), handing on the warmth of the pool's first word. -/
theorem hb15_mark {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (h360 : Sh W s [0x0, 0x40, 0x164, 0x140, 0x0, 0xa0, (poolId ctx), 0x5a6bcfda]
      (mm14 ctx) G 1556)
    (hg : 3777 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [(U256.and (cw ctx 0x84)
      0xffffffffffffffffffffffffffffffffffffffff), (cw ctx 0x84), 0x164, 0x140, 0x0, 0xa0, (poolId
      ctx), 0x5a6bcfda]
      (mm15 ctx) G' 3777 → (ctx.recipient, poolSlot ctx) ∈ s'.accessedStorageKeys →
      Reach ⟨0x157f, ctx, s'⟩ P) :
    Reach ⟨0x1554, ctx, s⟩ P := by
  have hc := R.code
  refine h360.keccak hc (pc := 0x1554) (nextAt_trie (by decide +kernel))
    (by rw [(mm14_size ctx)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (poolSlot ctx) (scratch_hash _ _ _ (mm14_w0 ctx) (mm14_w20 ctx)) 1598 rfl fun s361 h361 => ?_
  refine h361.push hc (pc := 0x1555) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 1601 (by decide +kernel) rfl fun s362 h362 => ?_
  refine h362.mstore hc (pc := 0x1557) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mm14_size ctx)]; decide +kernel) (by omega) 1604
    rfl fun s363 h363m => ?_
  have h363 := h363m.mem_eq (m' := (mm15 ctx)) rfl
  refine h363.push hc (pc := 0x1558) [0x15, 0x62] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1562 1607 (by decide +kernel) rfl fun s364 h364 => ?_
  refine h364.push hc (pc := 0x155b) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 1610 (by decide +kernel) rfl fun s365 h365 => ?_
  refine h365.mload hc (pc := 0x155d) (nextAt_trie (by decide +kernel))
    (by rw [(mm15_size ctx)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (poolSlot ctx) (mm15_w80 ctx) 1613 rfl fun s366 h366 => ?_
  refine h366.push hc (pc := 0x155e) [0x35, 0x76] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3576 1616 (by decide +kernel) rfl fun s367 h367 => ?_
  refine h367.jump hc (pc := 0x1561) (jumpAt_trie (by decide +kernel)) jd3576 (by omega) 0x3576
    1624 (by decide +kernel) rfl fun s368 h368 => ?_
  refine h368.jumpdest hc (pc := 0x3576) (jumpAt_trie (by decide +kernel)) (by omega) 1625 rfl fun
    s369 h369 => ?_
  refine h369.sload_mark hc (pc := 0x3577) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 3725 rfl fun s370 G370 hG370 hG370' h370r hot => ?_
  refine Sh.warm (pc' := 0x157f) (R := fun t => Sh W t [(U256.and (cw ctx 0x84)
      0xffffffffffffffffffffffffffffffffffffffff), (cw ctx 0x84), 0x164, 0x140, 0x0, 0xa0, (poolId
      ctx), 0x5a6bcfda] (mm15 ctx) G370 3777) hot ?_
    fun t ready warm => k t G370 hG370 hG370' ready warm
  intro P' kw
  have h370 := h370r.top_eq (b := (slot0 W ctx)) rfl
  refine h370.push hc (pc := 0x3578) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff 3728 (by decide +kernel) rfl fun s371 h371 => ?_
  refine h371.bin hc (op := .and) rfl (pc := 0x358d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (priceWord W ctx) rfl 3731 rfl fun s372 h372 => ?_
  refine h372.un hc (op := .iszero) rfl (pc := 0x358e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.eqCheck (priceWord W ctx) 0) rfl 3734 rfl fun s373 h373 => ?_
  refine h373.push hc (pc := 0x358f) [0x35, 0x94] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3594 3737 (by decide +kernel) rfl fun s374 h374 => ?_
  refine (h374.snd_eq F.initialized).jumpi_fall hc (pc := 0x3592) (jumpAt_trie (by decide +kernel))
    (by omega) 3747 rfl fun s375 h375 => ?_
  refine h375.jump hc (pc := 0x3593) (jumpAt_trie (by decide +kernel)) jd1562 (by omega) 0x1562
    3755 (by decide +kernel) rfl fun s376 h376 => ?_
  refine h376.jumpdest hc (pc := 0x1562) (jumpAt_trie (by decide +kernel)) (by omega) 3756 rfl fun
    s377 h377 => ?_
  refine h377.push hc (pc := 0x1563) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 3759 (by decide +kernel) rfl fun s378 h378 => ?_
  refine h378.dup hc 4 (v := 0xa0) rfl (pc := 0x1565) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 3762 rfl fun s379 h379 => ?_
  refine h379.bin hc (op := .add) rfl (pc := 0x1566) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x120 (by decide +kernel) 3765 rfl fun s380 h380 => ?_
  refine h380.mload hc (pc := 0x1567) (nextAt_trie (by decide +kernel))
    (by rw [(mm15_size ctx)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (cw ctx 0x84) (mm15_w120 ctx) 3768 rfl fun s381 h381 => ?_
  refine h381.push hc (pc := 0x1568) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff 3771 (by decide +kernel) rfl fun s382 h382 => ?_
  refine h382.dup hc 1 (v := (cw ctx 0x84)) rfl (pc := 0x157d) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 3774 rfl fun s383 h383 => ?_
  refine h383.bin hc (op := .and) rfl (pc := 0x157e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (cw ctx 0x84) 0xffffffffffffffffffffffffffffffffffffffff) rfl 3777 rfl fun s384 h384
      => ?_
  exact kw _ h384


/-- **`head_walk`, handing on the warmth of the pool's first word** (`poolSlot ctx`, read at
`0x3577`): the same stretch and count, `4513`. -/
theorem head_walk_mark {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (h0 : Sh W s []
      Memory.empty G 0)
    (hg : 4513 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [0x1b25, (U256.signextend 0xf (U256.signextend
      0xf (cw ctx 0xe4))), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw
      ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
      0x1c0, 0x5a6bcfda]
      (mm27 ctx) G' 4513 → (ctx.recipient, poolSlot ctx) ∈ s'.accessedStorageKeys →
      Reach ⟨0x1659, ctx, s'⟩ P) :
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
  refine hb15_mark R F q15 (by omega) fun s16 G16 l16 u16 q16 hot => ?_
  refine Sh.warm (pc' := 0x1659) (R := fun t => ∃ G', G16 ≤ G' ∧ G' ≤ G16 ∧ Sh W t [0x1b25,
      (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))), 0x0, 0x140, (poolId ctx), 0x280,
      0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)),
      (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda] (mm27 ctx) G' 4513) hot ?_ ?_
  · intro P' kw
    refine hb16 R F q16 (by omega) fun s17 G17 l17 u17 q17 => ?_
    refine hb17 R F q17 (by omega) fun s18 G18 l18 u18 q18 => ?_
    refine hb18 R q18 (by omega) fun s19 G19 l19 u19 q19 => ?_
    refine hb19 R F q19 (by omega) fun s20 G20 l20 u20 q20 => ?_
    refine hb20 R q20 (by omega) fun s21 G21 l21 u21 q21 => ?_
    refine hb21 R q21 (by omega) fun s22 G22 l22 u22 q22 => ?_
    refine hb22 R F q22 (by omega) fun s23 G23 l23 u23 q23 => ?_
    refine hb23 R q23 (by omega) fun s24 G24 l24 u24 q24 => ?_
    refine hb24 R q24 (by omega) fun s25 G25 l25 u25 q25 => ?_
    exact kw _ ⟨G25, by omega, by omega, q25⟩
  · rintro t ⟨G25, l, u, q25⟩ warm
    exact k t G25 (by omega) (by omega) q25 warm

end Blanc.Lift.UniswapV4.PoolManager.GasModify
