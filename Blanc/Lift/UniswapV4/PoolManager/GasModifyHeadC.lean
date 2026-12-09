import Blanc.Lift.UniswapV4.PoolManager.GasModifyKit

/-!
# W12: the manager's `modifyLiquidity`, steps 480 to 589 of the walk (generated)

The per-step lines of the pool manager's `modifyLiquidity` for a removal with no hook,
from pc `0x15b4` to pc `0x1659` (110 own steps, 400 gas with every
storage access priced at its worst case), written by `hgen.py`/`hmk2.py` from an independent
symbolic trace of the deployed bytes (see `GasModifyKit.lean`). The kernel checks every decode
(through the certified trie), word and
charge; the generator is not trusted.
-/

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- Steps 480 to 503 (pc `0x15b4` to `0x15da`, 24 steps, 81 gas):
2 `MLOAD`, 2 `MSTORE`, `CALLER`. -/
theorem hb20 {s : Frame.State} {G : Nat} (R : Req ctx)
    (h480 : Sh W s [0x1a0, (poolId ctx), 0x140, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
      (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
      (U256.signextend 0x2 (cw ctx 0x64)), 0x5a6bcfda]
      (mm15 ctx) G 4113)
    (hg : 4194 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x1c0, 0x20, (U256.signextend 0x2 (cw ctx 0xa4)),
      (U256.signextend 0x2 (cw ctx 0x64)), (cw ctx 0x104), (poolId ctx), 0x140, 0x164, 0x0,
      (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend
      0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm17 ctx) G' 4194 → Reach ⟨0x15da, ctx, s'⟩ P) :
    Reach ⟨0x15b4, ctx, s⟩ P := by
  have hc := R.code
  refine h480.mload hc (pc := 0x15b4) (nextAt_trie (by decide +kernel))
    (by rw [(mm15_size ctx)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (cw ctx 0x104) (mm15_w1a0 ctx) 4116 rfl fun s481 h481 => ?_
  refine h481.push hc (pc := 0x15b5) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 4119 (by decide +kernel) rfl fun s482 h482 => ?_
  refine h482.mload hc (pc := 0x15b7) (nextAt_trie (by decide +kernel))
    (by rw [(mm15_size ctx)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x1c0 (mm15_w40 ctx) 4122 rfl fun s483 h483 => ?_
  refine h483.swap hc 9 (S' := [(U256.signextend 0x2 (cw ctx 0x64)), (cw ctx 0x104), (poolId ctx),
    0x140, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)),
    (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x15b8)
    (nextAt_trie (by decide +kernel))
    (by omega) 4125 rfl fun s484 h484 => ?_
  refine h484.push hc (pc := 0x15b9) [0xc0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xc0 4128 (by decide +kernel) rfl fun s485 h485 => ?_
  refine h485.dup hc 11 (v := 0x1c0) rfl (pc := 0x15bb) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 4131 rfl fun s486 h486 => ?_
  refine h486.bin hc (op := .add) rfl (pc := 0x15bc) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x280 (by decide +kernel) 4134 rfl fun s487 h487 => ?_
  refine h487.dup hc 11 (v := 0x1c0) rfl (pc := 0x15bd) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 4137 rfl fun s488 h488 => ?_
  refine h488.dup hc 1 (v := 0x280) rfl (pc := 0x15be) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4140 rfl fun s489 h489 => ?_
  refine h489.bin hc (op := .lt) rfl (pc := 0x15bf) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 4143 rfl fun s490 h490 => ?_
  refine h490.push hc (pc := 0x15c0) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 4146 (by decide +kernel) rfl fun s491 h491 => ?_
  refine h491.dup hc 2 (v := 0x280) rfl (pc := 0x15c9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4149 rfl fun s492 h492 => ?_
  refine h492.bin hc (op := .gt) rfl (pc := 0x15ca) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 4152 rfl fun s493 h493 => ?_
  refine h493.bin hc (op := .or) rfl (pc := 0x15cb) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 4155 rfl fun s494 h494 => ?_
  refine h494.push hc (pc := 0x15cc) [0x1e, 0xb1] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1eb1 4158 (by decide +kernel) rfl fun s495 h495 => ?_
  refine h495.jumpi_fall hc (pc := 0x15cf) (jumpAt_trie (by decide +kernel)) (by omega) 4168 rfl
    fun s496 h496 => ?_
  refine h496.push hc (pc := 0x15d0) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 4171 (by decide +kernel) rfl fun s497 h497 => ?_
  refine h497.mstore hc (pc := 0x15d2) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mm15_size ctx)]; decide +kernel) (by omega) 4174
    rfl fun s498 h498m => ?_
  have h498 := h498m.mem_eq (m' := (mm16 ctx)) rfl
  refine h498.caller hc (pc := 0x15d3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4176 rfl fun s499 h499 => ?_
  refine h499.dup hc 11 (v := 0x1c0) rfl (pc := 0x15d4) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 4179 rfl fun s500 h500 => ?_
  refine h500.mstore hc (pc := 0x15d5) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mm16_size ctx)]; decide +kernel) (by omega) 4185
    rfl fun s501 h501m => ?_
  have h501 := h501m.mem_eq (m' := (mm17 ctx)) rfl
  refine h501.dup hc 8 (v := (U256.signextend 0x2 (cw ctx 0xa4))) rfl (pc := 0x15d6)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 4188 rfl fun s502 h502 =>
    ?_
  refine h502.push hc (pc := 0x15d7) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 4191 (by decide +kernel) rfl fun s503 h503 => ?_
  refine h503.dup hc 12 (v := 0x1c0) rfl (pc := 0x15d9) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 4194 rfl fun s504 h504 => ?_
  exact k _ _ (by omega) (by omega) h504

/-- Steps 504 to 527 (pc `0x15da` to `0x15f7`, 24 steps, 88 gas):
5 `MSTORE`. -/
theorem hb21 {s : Frame.State} {G : Nat} (R : Req ctx)
    (h504 : Sh W s [0x1c0, 0x20, (U256.signextend 0x2 (cw ctx 0xa4)), (U256.signextend 0x2 (cw ctx
      0x64)), (cw ctx 0x104), (poolId ctx), 0x140, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
      (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0,
      0x5a6bcfda]
      (mm17 ctx) G 4194)
    (hg : 4282 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x140, (poolId ctx), 0x0, 0x164, 0x0,
      (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend
      0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm22 ctx) G' 4282 → Reach ⟨0x15f7, ctx, s'⟩ P) :
    Reach ⟨0x15da, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h504.bin hc (op := .add) rfl (pc := 0x15da) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1e0 (by decide +kernel) 4197 rfl fun s505 h505 => ?_
  refine h505.mstore hc (pc := 0x15db) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mm17_size ctx)]; decide +kernel) (by omega) 4203
    rfl fun s506 h506m => ?_
  have h506 := h506m.mem_eq (m' := (mm18 ctx)) rfl
  refine h506.dup hc 6 (v := (U256.signextend 0x2 (cw ctx 0xc4))) rfl (pc := 0x15dc)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 4206 rfl fun s507 h507 =>
    ?_
  refine h507.push hc (pc := 0x15dd) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 4209 (by decide +kernel) rfl fun s508 h508 => ?_
  refine h508.dup hc 12 (v := 0x1c0) rfl (pc := 0x15df) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 4212 rfl fun s509 h509 => ?_
  refine h509.bin hc (op := .add) rfl (pc := 0x15e0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x200 (by decide +kernel) 4215 rfl fun s510 h510 => ?_
  refine h510.mstore hc (pc := 0x15e1) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mm18_size ctx)]; decide +kernel) (by omega) 4221
    rfl fun s511 h511m => ?_
  have h511 := h511m.mem_eq (m' := (mm19 ctx)) rfl
  refine h511.dup hc 7 (v := (U256.signextend 0xf (cw ctx 0xe4))) rfl (pc := 0x15e2)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 4224 rfl fun s512 h512 =>
    ?_
  refine h512.push hc (pc := 0x15e3) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xf 4227 (by decide +kernel) rfl fun s513 h513 => ?_
  refine h513.binLow hc (op := .signextend) rfl (pc := 0x15e5) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))) rfl 4232 rfl fun s514 h514 => ?_
  refine h514.push hc (pc := 0x15e6) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 4235 (by decide +kernel) rfl fun s515 h515 => ?_
  refine h515.dup hc 12 (v := 0x1c0) rfl (pc := 0x15e8) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 4238 rfl fun s516 h516 => ?_
  refine h516.bin hc (op := .add) rfl (pc := 0x15e9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x220 (by decide +kernel) 4241 rfl fun s517 h517 => ?_
  refine h517.mstore hc (pc := 0x15ea) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mm19_size ctx)]; decide +kernel) (by omega) 4247
    rfl fun s518 h518m => ?_
  have h518 := h518m.mem_eq (m' := (mm20 ctx)) rfl
  refine h518.push hc (pc := 0x15eb) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 4250 (by decide +kernel) rfl fun s519 h519 => ?_
  refine h519.dup hc 11 (v := 0x1c0) rfl (pc := 0x15ed) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 4253 rfl fun s520 h520 => ?_
  refine h520.bin hc (op := .add) rfl (pc := 0x15ee) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x240 (by decide +kernel) 4256 rfl fun s521 h521 => ?_
  refine h521.mstore hc (pc := 0x15ef) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mm20_size ctx)]; decide +kernel) (by omega) 4262
    rfl fun s522 h522m => ?_
  have h522 := h522m.mem_eq (m' := (mm21 ctx)) rfl
  refine h522.push hc (pc := 0x15f0) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 4265 (by decide +kernel) rfl fun s523 h523 => ?_
  refine h523.dup hc 10 (v := 0x1c0) rfl (pc := 0x15f2) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 4268 rfl fun s524 h524 => ?_
  refine h524.bin hc (op := .add) rfl (pc := 0x15f3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x260 (by decide +kernel) 4271 rfl fun s525 h525 => ?_
  refine h525.mstore hc (pc := 0x15f4) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mm21_size ctx)]; decide +kernel) (by omega) 4277
    rfl fun s526 h526m => ?_
  have h526 := h526m.mem_eq (m' := (mm22 ctx)) rfl
  refine h526.push0 hc (pc := 0x15f5) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 4279 rfl fun s527 h527 => ?_
  refine h527.swap hc 1 (S' := [0x140, (poolId ctx), 0x0, 0x164, 0x0, (U256.signextend 0x2 (cw ctx
    0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0,
    0x5a6bcfda]) rfl (pc := 0x15f6) (nextAt_trie (by decide +kernel))
    (by omega) 4282 rfl fun s528 h528 => ?_
  exact k _ _ (by omega) (by omega) h528

/-- Steps 528 to 551 (pc `0x15f7` to `0x2ddb`, 24 steps, 96 gas):
`MLOAD`. -/
theorem hb22 {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (h528 : Sh W s [0x140, (poolId ctx), 0x0, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
      (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0,
      0x5a6bcfda]
      (mm22 ctx) G 4282)
    (hg : 4378 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x280, 0x163c, 0x0, 0x140, (poolId ctx), 0x280,
      0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)),
      (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm22 ctx) G' 4378 → Reach ⟨0x2ddb, ctx, s'⟩ P) :
    Reach ⟨0x15f7, ctx, s⟩ P := by
  have hc := R.code
  refine h528.dup hc 5 (v := (U256.signextend 0x2 (cw ctx 0xc4))) rfl (pc := 0x15f7)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 4285 rfl fun s529 h529 =>
    ?_
  refine h529.dup hc 8 (v := (U256.signextend 0x2 (cw ctx 0xa4))) rfl (pc := 0x15f8)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 4288 rfl fun s530 h530 =>
    ?_
  refine h530.bin hc (op := .slt) rfl (pc := 0x15f9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.sltCheck (U256.signextend 0x2 (cw ctx 0xa4)) (U256.signextend 0x2 (cw ctx 0xc4))) rfl
      4291 rfl fun s531 h531 => ?_
  refine h531.un hc (op := .iszero) rfl (pc := 0x15fa) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.eqCheck (U256.sltCheck (U256.signextend 0x2 (cw ctx 0xa4)) (U256.signextend 0x2 (cw ctx
      0xc4))) 0) rfl 4294 rfl fun s532 h532 => ?_
  refine h532.push hc (pc := 0x15fb) [0x1e, 0x7a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1e7a 4297 (by decide +kernel) rfl fun s533 h533 => ?_
  refine (h533.snd_eq F.ticksOrdered).jumpi_fall hc (pc := 0x15fe)
    (jumpAt_trie (by decide +kernel)) (by omega) 4307 rfl fun s534 h534 => ?_
  refine h534.push hc (pc := 0x15ff) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xf2, 0x76, 0x18] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff27618 4310 (by decide +kernel) rfl
      fun s535 h535 => ?_
  refine h535.dup hc 8 (v := (U256.signextend 0x2 (cw ctx 0xa4))) rfl (pc := 0x1620)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 4313 rfl fun s536 h536 =>
    ?_
  refine h536.bin hc (op := .slt) rfl (pc := 0x1621) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.sltCheck (U256.signextend 0x2 (cw ctx 0xa4))
      0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff27618) rfl 4316 rfl fun s537
      h537 => ?_
  refine h537.push hc (pc := 0x1622) [0x1e, 0x4e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1e4e 4319 (by decide +kernel) rfl fun s538 h538 => ?_
  refine (h538.snd_eq F.lowerInRange).jumpi_fall hc (pc := 0x1625)
    (jumpAt_trie (by decide +kernel)) (by omega) 4329 rfl fun s539 h539 => ?_
  refine h539.push hc (pc := 0x1626) [0x0d, 0x89, 0xe8] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xd89e8 4332 (by decide +kernel) rfl fun s540 h540 => ?_
  refine h540.dup hc 6 (v := (U256.signextend 0x2 (cw ctx 0xc4))) rfl (pc := 0x162a)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 4335 rfl fun s541 h541 =>
    ?_
  refine h541.bin hc (op := .sgt) rfl (pc := 0x162b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.sgtCheck (U256.signextend 0x2 (cw ctx 0xc4)) 0xd89e8) rfl 4338 rfl fun s542 h542 => ?_
  refine h542.push hc (pc := 0x162c) [0x1e, 0x22] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1e22 4341 (by decide +kernel) rfl fun s543 h543 => ?_
  refine (h543.snd_eq F.upperInRange).jumpi_fall hc (pc := 0x162f)
    (jumpAt_trie (by decide +kernel)) (by omega) 4351 rfl fun s544 h544 => ?_
  refine h544.push hc (pc := 0x1630) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 4354 (by decide +kernel) rfl fun s545 h545 => ?_
  refine h545.mload hc (pc := 0x1632) (nextAt_trie (by decide +kernel))
    (by rw [(mm22_size ctx)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x280 (mm22_w40 ctx) 4357 rfl fun s546 h546 => ?_
  refine h546.swap hc 2 (S' := [0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2
    (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
    0x1c0, 0x5a6bcfda]) rfl (pc := 0x1633) (nextAt_trie (by decide +kernel))
    (by omega) 4360 rfl fun s547 h547 => ?_
  refine h547.push hc (pc := 0x1634) [0x16, 0x3c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x163c 4363 (by decide +kernel) rfl fun s548 h548 => ?_
  refine h548.dup hc 4 (v := 0x280) rfl (pc := 0x1637) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4366 rfl fun s549 h549 => ?_
  refine h549.push hc (pc := 0x1638) [0x2d, 0xda] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2dda 4369 (by decide +kernel) rfl fun s550 h550 => ?_
  refine h550.jump hc (pc := 0x163b) (jumpAt_trie (by decide +kernel)) jd2dda (by omega) 0x2dda
    4377 (by decide +kernel) rfl fun s551 h551 => ?_
  refine h551.jumpdest hc (pc := 0x2dda) (jumpAt_trie (by decide +kernel)) (by omega) 4378 rfl fun
    s552 h552 => ?_
  exact k _ _ (by omega) (by omega) h552

/-- Steps 552 to 575 (pc `0x2ddb` to `0x1646`, 24 steps, 86 gas):
3 `MSTORE`. -/
theorem hb23 {s : Frame.State} {G : Nat} (R : Req ctx)
    (h552 : Sh W s [0x280, 0x163c, 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend
      0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)),
      0xa0, 0x1c0, 0x5a6bcfda]
      (mm22 ctx) G 4378)
    (hg : 4464 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0,
      (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend
      0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm25 ctx) G' 4464 → Reach ⟨0x1646, ctx, s'⟩ P) :
    Reach ⟨0x2ddb, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h552.push hc (pc := 0x2ddb) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 4381 (by decide +kernel) rfl fun s553 h553 => ?_
  refine h553.dup hc 1 (v := 0x280) rfl (pc := 0x2ddd) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4384 rfl fun s554 h554 => ?_
  refine h554.bin hc (op := .add) rfl (pc := 0x2dde) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x300 (by decide +kernel) 4387 rfl fun s555 h555 => ?_
  refine h555.swap hc 0 (S' := [0x280, 0x300, 0x163c, 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0,
    (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2
    (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x2ddf) (nextAt_trie (by decide +kernel))
    (by omega) 4390 rfl fun s556 h556 => ?_
  refine h556.dup hc 1 (v := 0x300) rfl (pc := 0x2de0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4393 rfl fun s557 h557 => ?_
  refine h557.bin hc (op := .lt) rfl (pc := 0x2de1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 4396 rfl fun s558 h558 => ?_
  refine h558.push hc (pc := 0x2de2) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 4399 (by decide +kernel) rfl fun s559 h559 => ?_
  refine h559.dup hc 2 (v := 0x300) rfl (pc := 0x2deb) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4402 rfl fun s560 h560 => ?_
  refine h560.bin hc (op := .gt) rfl (pc := 0x2dec) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 4405 rfl fun s561 h561 => ?_
  refine h561.bin hc (op := .or) rfl (pc := 0x2ded) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 4408 rfl fun s562 h562 => ?_
  refine h562.push hc (pc := 0x2dee) [0x1e, 0xb1] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1eb1 4411 (by decide +kernel) rfl fun s563 h563 => ?_
  refine h563.jumpi_fall hc (pc := 0x2df1) (jumpAt_trie (by decide +kernel)) (by omega) 4421 rfl
    fun s564 h564 => ?_
  refine h564.push hc (pc := 0x2df2) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 4424 (by decide +kernel) rfl fun s565 h565 => ?_
  refine h565.mstore hc (pc := 0x2df4) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mm22_size ctx)]; decide +kernel) (by omega) 4427
    rfl fun s566 h566m => ?_
  have h566 := h566m.mem_eq (m' := (mm23 ctx)) rfl
  refine h566.jump hc (pc := 0x2df5) (jumpAt_trie (by decide +kernel)) jd163c (by omega) 0x163c
    4435 (by decide +kernel) rfl fun s567 h567 => ?_
  refine h567.jumpdest hc (pc := 0x163c) (jumpAt_trie (by decide +kernel)) (by omega) 4436 rfl fun
    s568 h568 => ?_
  refine h568.push0 hc (pc := 0x163d) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 4438 rfl fun s569 h569 => ?_
  refine h569.dup hc 4 (v := 0x280) rfl (pc := 0x163e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4441 rfl fun s570 h570 => ?_
  refine h570.mstore hc (pc := 0x163f) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mm23_size ctx)]; decide +kernel) (by omega) 4447
    rfl fun s571 h571m => ?_
  have h571 := h571m.mem_eq (m' := (mm24 ctx)) rfl
  refine h571.push0 hc (pc := 0x1640) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 4449 rfl fun s572 h572 => ?_
  refine h572.push hc (pc := 0x1641) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 4452 (by decide +kernel) rfl fun s573 h573 => ?_
  refine h573.dup hc 5 (v := 0x280) rfl (pc := 0x1643) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4455 rfl fun s574 h574 => ?_
  refine h574.bin hc (op := .add) rfl (pc := 0x1644) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2a0 (by decide +kernel) 4458 rfl fun s575 h575 => ?_
  refine h575.mstore hc (pc := 0x1645) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mm24_size ctx)]; decide +kernel) (by omega) 4464
    rfl fun s576 h576m => ?_
  have h576 := h576m.mem_eq (m' := (mm25 ctx)) rfl
  exact k _ _ (by omega) (by omega) h576

/-- Steps 576 to 589 (pc `0x1646` to `0x1659`, 14 steps, 49 gas):
2 `MSTORE`. -/
theorem hb24 {s : Frame.State} {G : Nat} (R : Req ctx)
    (h576 : Sh W s [0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx
      0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
      0x1c0, 0x5a6bcfda]
      (mm25 ctx) G 4464)
    (hg : 4513 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x1b25, (U256.signextend 0xf (U256.signextend 0xf
      (cw ctx 0xe4))), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx
      0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
      0x1c0, 0x5a6bcfda]
      (mm27 ctx) G' 4513 → Reach ⟨0x1659, ctx, s'⟩ P) :
    Reach ⟨0x1646, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h576.push0 hc (pc := 0x1646) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 4466 rfl fun s577 h577 => ?_
  refine h577.push hc (pc := 0x1647) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 4469 (by decide +kernel) rfl fun s578 h578 => ?_
  refine h578.dup hc 5 (v := 0x280) rfl (pc := 0x1649) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4472 rfl fun s579 h579 => ?_
  refine h579.bin hc (op := .add) rfl (pc := 0x164a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2c0 (by decide +kernel) 4475 rfl fun s580 h580 => ?_
  refine h580.mstore hc (pc := 0x164b) (nextAt_trie (by decide +kernel)) (k := 7)
    (by rw [(mm25_size ctx)]; decide +kernel) (by omega) 4482
    rfl fun s581 h581m => ?_
  have h581 := h581m.mem_eq (m' := (mm26 ctx)) rfl
  refine h581.push0 hc (pc := 0x164c) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 4484 rfl fun s582 h582 => ?_
  refine h582.push hc (pc := 0x164d) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 4487 (by decide +kernel) rfl fun s583 h583 => ?_
  refine h583.dup hc 5 (v := 0x280) rfl (pc := 0x164f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4490 rfl fun s584 h584 => ?_
  refine h584.bin hc (op := .add) rfl (pc := 0x1650) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2e0 (by decide +kernel) 4493 rfl fun s585 h585 => ?_
  refine h585.mstore hc (pc := 0x1651) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mm26_size ctx)]; decide +kernel) (by omega) 4499
    rfl fun s586 h586m => ?_
  have h586 := h586m.mem_eq (m' := (mm27 ctx)) rfl
  refine h586.dup hc 7 (v := (U256.signextend 0xf (cw ctx 0xe4))) rfl (pc := 0x1652)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 4502 rfl fun s587 h587 =>
    ?_
  refine h587.push hc (pc := 0x1653) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xf 4505 (by decide +kernel) rfl fun s588 h588 => ?_
  refine h588.binLow hc (op := .signextend) rfl (pc := 0x1655) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))) rfl 4510 rfl fun s589 h589 => ?_
  refine h589.push hc (pc := 0x1656) [0x1b, 0x25] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1b25 4513 (by decide +kernel) rfl fun s590 h590 => ?_
  exact k _ _ (by omega) (by omega) h590

end Blanc.Lift.UniswapV4.PoolManager.GasModify
