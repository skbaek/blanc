import Blanc.Lift.UniswapV4.PositionManager.GasMulticallKit

/-!
# The position manager's `multicall(bytes[])`: between the two `DELEGATECALL`s, and to the `RETURN`

Straight-line blocks of the two-call bundle's walk (`GasMulticallKit.lean`), each a chain of
`Sh` steps over the deployed bytes. Written by a script from an independent Python trace of the
bytes; the kernel checks every step.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.GasMulticall

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- Steps 443 to 466 (pc `0x2468` to `0x2802`, 24 steps, 90 gas). -/
theorem wb0 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h443 : Sh W s [0x0, 0x1be9, 0x1, 0x0, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc7 ctx.calldata) G 17)
    (hg : 107 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0x2, 0x80, 0x0, 0x1bfd, 0x60, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc7 ctx.calldata) G 107 → Reach ⟨0x2802, ctx, s'⟩ P) :
    Reach ⟨0x2468, ctx, s⟩ P := by
  have hc := R.code
  refine h443.un hc (op := .iszero) rfl (pc := 0x2468) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 20 rfl fun s444 h444 => ?_
  refine h444.push hc (pc := 0x2469) [0x24, 0x90] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2490 23 (by decide +kernel) rfl fun s445 h445 => ?_
  refine h445.jumpi_taken hc (pc := 0x246c) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd2490 (by omega) 0x2490 33
    (by decide +kernel) rfl fun s446 h446 => ?_
  refine h446.jumpdest hc (pc := 0x2490) (jumpAt_trie (by decide +kernel)) (by omega) 34 rfl fun
    s447 h447 => ?_
  refine h447.push hc (pc := 0x2491) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 37 (by decide +kernel) rfl fun s448 h448 => ?_
  refine h448.swap hc 0 (S' := [0x1be9, 0x60, 0x1, 0x0, 0x2, 0x44, 0x80, 0xac9650d8]) rfl
    (pc := 0x2493) (nextAt_trie (by decide +kernel))
    (by omega) 40 rfl fun s449 h449 => ?_
  refine h449.jump hc (pc := 0x2494) (jumpAt_trie (by decide +kernel)) jd1be9 (by omega) 0x1be9 48
    (by decide +kernel) rfl fun s450 h450 => ?_
  refine h450.jumpdest hc (pc := 0x1be9) (jumpAt_trie (by decide +kernel)) (by omega) 49 rfl fun
    s451 h451 => ?_
  refine h451.swap hc 0 (S' := [0x1, 0x60, 0x0, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1bea)
    (nextAt_trie (by decide +kernel))
    (by omega) 52 rfl fun s452 h452 => ?_
  refine h452.un hc (op := .iszero) rfl (pc := 0x1beb) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 55 rfl fun s453 h453 => ?_
  refine h453.push hc (pc := 0x1bec) [0x1c, 0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1c0f 58 (by decide +kernel) rfl fun s454 h454 => ?_
  refine h454.jumpi_fall hc (pc := 0x1bef) (jumpAt_trie (by decide +kernel)) (by omega) 68 rfl fun
    s455 h455 => ?_
  refine h455.swap hc 0 (S' := [0x0, 0x60, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1bf0)
    (nextAt_trie (by decide +kernel))
    (by omega) 71 rfl fun s456 h456 => ?_
  refine h456.push hc (pc := 0x1bf1) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 74 (by decide +kernel) rfl fun s457 h457 => ?_
  refine h457.swap hc 1 (S' := [0x60, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1bf3)
    (nextAt_trie (by decide +kernel))
    (by omega) 77 rfl fun s458 h458 => ?_
  refine h458.push hc (pc := 0x1bf4) [0x1b, 0xfd] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1bfd 80 (by decide +kernel) rfl fun s459 h459 => ?_
  refine h459.dup hc 2 (v := 0x0) rfl (pc := 0x1bf7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 83 rfl fun s460 h460 => ?_
  refine h460.dup hc 7 (v := 0x80) rfl (pc := 0x1bf8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 86 rfl fun s461 h461 => ?_
  refine h461.push hc (pc := 0x1bf9) [0x27, 0xfe] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x27fe 89 (by decide +kernel) rfl fun s462 h462 => ?_
  refine h462.jump hc (pc := 0x1bfc) (jumpAt_trie (by decide +kernel)) jd27fe (by omega) 0x27fe 97
    (by decide +kernel) rfl fun s463 h463 => ?_
  refine h463.jumpdest hc (pc := 0x27fe) (jumpAt_trie (by decide +kernel)) (by omega) 98 rfl fun
    s464 h464 => ?_
  refine h464.dup hc 0 (v := 0x80) rfl (pc := 0x27ff) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 101 rfl fun s465 h465 => ?_
  refine h465.mload hc (pc := 0x2800) (nextAt_trie (by decide +kernel))
    (by rw [(mc7_size ctx.calldata)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x2 (mc7_w80 ctx.calldata) 104 rfl fun s466 h466 => ?_
  refine h466.dup hc 2 (v := 0x0) rfl (pc := 0x2801) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 107 rfl fun s467 h467 => ?_
  exact k _ h467

/-- Steps 467 to 490 (pc `0x2802` to `0x2803`, 24 steps, 85 gas). -/
theorem wb1 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h467 : Sh W s [0x0, 0x2, 0x80, 0x0, 0x1bfd, 0x60, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc7 ctx.calldata) G 107)
    (hg : 192 ≤ G)
    (k : ∀ s', Sh W s' [0x1, 0x80, 0x0, 0x1c08, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc8 ctx.calldata) G 192 → Reach ⟨0x2803, ctx, s'⟩ P) :
    Reach ⟨0x2802, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h467.bin hc (op := .lt) rfl (pc := 0x2802) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 110 rfl fun s468 h468 => ?_
  refine h468.un hc (op := .iszero) rfl (pc := 0x2803) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 113 rfl fun s469 h469 => ?_
  refine h469.push hc (pc := 0x2804) [0x27, 0xec] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x27ec 116 (by decide +kernel) rfl fun s470 h470 => ?_
  refine h470.jumpi_fall hc (pc := 0x2807) (jumpAt_trie (by decide +kernel)) (by omega) 126 rfl fun
    s471 h471 => ?_
  refine h471.push hc (pc := 0x2808) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 129 (by decide +kernel) rfl fun s472 h472 => ?_
  refine h472.swap hc 1 (S' := [0x0, 0x80, 0x20, 0x1bfd, 0x60, 0x0, 0x1, 0x2, 0x44, 0x80,
    0xac9650d8]) rfl (pc := 0x280a) (nextAt_trie (by decide +kernel))
    (by omega) 132 rfl fun s473 h473 => ?_
  refine h473.push hc (pc := 0x280b) [0x05] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x5 135 (by decide +kernel) rfl fun s474 h474 => ?_
  refine h474.shl hc (pc := 0x280d) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 138 rfl fun s475 h475 => ?_
  refine h475.bin hc (op := .add) rfl (pc := 0x280e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x80 (by decide +kernel) 141 rfl fun s476 h476 => ?_
  refine h476.bin hc (op := .add) rfl (pc := 0x280f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa0 (by decide +kernel) 144 rfl fun s477 h477 => ?_
  refine h477.swap hc 0 (S' := [0x1bfd, 0xa0, 0x60, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]) rfl
    (pc := 0x2810) (nextAt_trie (by decide +kernel))
    (by omega) 147 rfl fun s478 h478 => ?_
  refine h478.jump hc (pc := 0x2811) (jumpAt_trie (by decide +kernel)) jd1bfd (by omega) 0x1bfd 155
    (by decide +kernel) rfl fun s479 h479 => ?_
  refine h479.jumpdest hc (pc := 0x1bfd) (jumpAt_trie (by decide +kernel)) (by omega) 156 rfl fun
    s480 h480 => ?_
  refine h480.mstore hc (pc := 0x1bfe) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mc7_size ctx.calldata)]; decide +kernel) (by omega) 159
    rfl fun s481 h481m => ?_
  have h481 := h481m.mem_eq (m' := (mc8 ctx.calldata)) rfl
  refine h481.push hc (pc := 0x1bff) [0x1c, 0x08] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1c08 162 (by decide +kernel) rfl fun s482 h482 => ?_
  refine h482.dup hc 1 (v := 0x0) rfl (pc := 0x1c02) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 165 rfl fun s483 h483 => ?_
  refine h483.dup hc 6 (v := 0x80) rfl (pc := 0x1c03) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 168 rfl fun s484 h484 => ?_
  refine h484.push hc (pc := 0x1c04) [0x27, 0xfe] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x27fe 171 (by decide +kernel) rfl fun s485 h485 => ?_
  refine h485.jump hc (pc := 0x1c07) (jumpAt_trie (by decide +kernel)) jd27fe (by omega) 0x27fe 179
    (by decide +kernel) rfl fun s486 h486 => ?_
  refine h486.jumpdest hc (pc := 0x27fe) (jumpAt_trie (by decide +kernel)) (by omega) 180 rfl fun
    s487 h487 => ?_
  refine h487.dup hc 0 (v := 0x80) rfl (pc := 0x27ff) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 183 rfl fun s488 h488 => ?_
  refine h488.mload hc (pc := 0x2800) (nextAt_trie (by decide +kernel))
    (by rw [(mc8_size ctx.calldata)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x2 (mc8_w80 ctx.calldata) 186 rfl fun s489 h489 => ?_
  refine h489.dup hc 2 (v := 0x0) rfl (pc := 0x2801) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 189 rfl fun s490 h490 => ?_
  refine h490.bin hc (op := .lt) rfl (pc := 0x2802) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 192 rfl fun s491 h491 => ?_
  exact k _ h491

/-- Steps 491 to 514 (pc `0x2803` to `0x1bc1`, 24 steps, 88 gas). -/
theorem wb2 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h491 : Sh W s [0x1, 0x80, 0x0, 0x1c08, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc8 ctx.calldata) G 192)
    (hg : 280 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc8 ctx.calldata) G 280 → Reach ⟨0x1bc1, ctx, s'⟩ P) :
    Reach ⟨0x2803, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h491.un hc (op := .iszero) rfl (pc := 0x2803) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 195 rfl fun s492 h492 => ?_
  refine h492.push hc (pc := 0x2804) [0x27, 0xec] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x27ec 198 (by decide +kernel) rfl fun s493 h493 => ?_
  refine h493.jumpi_fall hc (pc := 0x2807) (jumpAt_trie (by decide +kernel)) (by omega) 208 rfl fun
    s494 h494 => ?_
  refine h494.push hc (pc := 0x2808) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 211 (by decide +kernel) rfl fun s495 h495 => ?_
  refine h495.swap hc 1 (S' := [0x0, 0x80, 0x20, 0x1c08, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8])
    rfl (pc := 0x280a) (nextAt_trie (by decide +kernel))
    (by omega) 214 rfl fun s496 h496 => ?_
  refine h496.push hc (pc := 0x280b) [0x05] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x5 217 (by decide +kernel) rfl fun s497 h497 => ?_
  refine h497.shl hc (pc := 0x280d) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 220 rfl fun s498 h498 => ?_
  refine h498.bin hc (op := .add) rfl (pc := 0x280e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x80 (by decide +kernel) 223 rfl fun s499 h499 => ?_
  refine h499.bin hc (op := .add) rfl (pc := 0x280f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa0 (by decide +kernel) 226 rfl fun s500 h500 => ?_
  refine h500.swap hc 0 (S' := [0x1c08, 0xa0, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]) rfl
    (pc := 0x2810) (nextAt_trie (by decide +kernel))
    (by omega) 229 rfl fun s501 h501 => ?_
  refine h501.jump hc (pc := 0x2811) (jumpAt_trie (by decide +kernel)) jd1c08 (by omega) 0x1c08 237
    (by decide +kernel) rfl fun s502 h502 => ?_
  refine h502.jumpdest hc (pc := 0x1c08) (jumpAt_trie (by decide +kernel)) (by omega) 238 rfl fun
    s503 h503 => ?_
  refine h503.pop hc (pc := 0x1c09) (nextAt_trie (by decide +kernel)) (by omega) 240 rfl fun s504
    h504 => ?_
  refine h504.bin hc (op := .add) rfl (pc := 0x1c0a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 243 rfl fun s505 h505 => ?_
  refine h505.push hc (pc := 0x1c0b) [0x1b, 0xaa] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1baa 246 (by decide +kernel) rfl fun s506 h506 => ?_
  refine h506.jump hc (pc := 0x1c0e) (jumpAt_trie (by decide +kernel)) jd1baa (by omega) 0x1baa 254
    (by decide +kernel) rfl fun s507 h507 => ?_
  refine h507.jumpdest hc (pc := 0x1baa) (jumpAt_trie (by decide +kernel)) (by omega) 255 rfl fun
    s508 h508 => ?_
  refine h508.dup hc 1 (v := 0x2) rfl (pc := 0x1bab) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 258 rfl fun s509 h509 => ?_
  refine h509.dup hc 1 (v := 0x1) rfl (pc := 0x1bac) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 261 rfl fun s510 h510 => ?_
  refine h510.bin hc (op := .lt) rfl (pc := 0x1bad) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 264 rfl fun s511 h511 => ?_
  refine h511.push hc (pc := 0x1bae) [0x1b, 0xbf] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1bbf 267 (by decide +kernel) rfl fun s512 h512 => ?_
  refine h512.jumpi_taken hc (pc := 0x1bb1) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd1bbf (by omega) 0x1bbf 277
    (by decide +kernel) rfl fun s513 h513 => ?_
  refine h513.jumpdest hc (pc := 0x1bbf) (jumpAt_trie (by decide +kernel)) (by omega) 278 rfl fun
    s514 h514 => ?_
  refine h514.push0 hc (pc := 0x1bc0) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 280 rfl fun s515 h515 => ?_
  exact k _ h515

/-- Steps 515 to 538 (pc `0x1bc1` to `0x27c0`, 24 steps, 81 gas). -/
theorem wb3 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h515 : Sh W s [0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc8 ctx.calldata) G 280)
    (hg : 361 ≤ G)
    (k : ∀ s', Sh W s' [0x3c4, 0x44,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1, 0x44, 0xa0, 0x1bcc, 0x0,
      0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc8 ctx.calldata) G 361 → Reach ⟨0x27c0, ctx, s'⟩ P) :
    Reach ⟨0x1bc1, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h515.dup hc 0 (v := 0x0) rfl (pc := 0x1bc1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 283 rfl fun s516 h516 => ?_
  refine h516.push hc (pc := 0x1bc2) [0x1b, 0xcc] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1bcc 286 (by decide +kernel) rfl fun s517 h517 => ?_
  refine h517.dup hc 3 (v := 0x1) rfl (pc := 0x1bc5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 289 rfl fun s518 h518 => ?_
  refine h518.dup hc 5 (v := 0x2) rfl (pc := 0x1bc6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 292 rfl fun s519 h519 => ?_
  refine h519.dup hc 7 (v := 0x44) rfl (pc := 0x1bc7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 295 rfl fun s520 h520 => ?_
  refine h520.push hc (pc := 0x1bc8) [0x27, 0x8c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x278c 298 (by decide +kernel) rfl fun s521 h521 => ?_
  refine h521.jump hc (pc := 0x1bcb) (jumpAt_trie (by decide +kernel)) jd278c (by omega) 0x278c 306
    (by decide +kernel) rfl fun s522 h522 => ?_
  refine h522.jumpdest hc (pc := 0x278c) (jumpAt_trie (by decide +kernel)) (by omega) 307 rfl fun
    s523 h523 => ?_
  refine h523.swap hc 1 (S' := [0x1, 0x2, 0x44, 0x1bcc, 0x0, 0x0, 0x1, 0x2, 0x44, 0x80,
    0xac9650d8]) rfl (pc := 0x278d) (nextAt_trie (by decide +kernel))
    (by omega) 310 rfl fun s524 h524 => ?_
  refine h524.swap hc 0 (S' := [0x2, 0x1, 0x44, 0x1bcc, 0x0, 0x0, 0x1, 0x2, 0x44, 0x80,
    0xac9650d8]) rfl (pc := 0x278e) (nextAt_trie (by decide +kernel))
    (by omega) 313 rfl fun s525 h525 => ?_
  refine h525.dup hc 1 (v := 0x1) rfl (pc := 0x278f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 316 rfl fun s526 h526 => ?_
  refine h526.bin hc (op := .lt) rfl (pc := 0x2790) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 319 rfl fun s527 h527 => ?_
  refine h527.un hc (op := .iszero) rfl (pc := 0x2791) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 322 rfl fun s528 h528 => ?_
  refine h528.push hc (pc := 0x2792) [0x27, 0xec] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x27ec 325 (by decide +kernel) rfl fun s529 h529 => ?_
  refine h529.jumpi_fall hc (pc := 0x2795) (jumpAt_trie (by decide +kernel)) (by omega) 335 rfl fun
    s530 h530 => ?_
  refine h530.push hc (pc := 0x2796) [0x05] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x5 338 (by decide +kernel) rfl fun s531 h531 => ?_
  refine h531.shl hc (pc := 0x2798) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x20 (by decide +kernel) 341 rfl fun s532 h532 => ?_
  refine h532.dup hc 1 (v := 0x44) rfl (pc := 0x2799) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 344 rfl fun s533 h533 => ?_
  refine h533.bin hc (op := .add) rfl (pc := 0x279a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x64 (by decide +kernel) 347 rfl fun s534 h534 => ?_
  refine h534.calldataload hc (pc := 0x279b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 350 rfl fun s535 h535r => ?_
  have h535 := h535r.top_eq R.w64
  refine h535.swap hc 0 (S' := [0x44, 0xa0, 0x1bcc, 0x0, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8])
    rfl (pc := 0x279c) (nextAt_trie (by decide +kernel))
    (by omega) 353 rfl fun s536 h536 => ?_
  refine h536.push hc (pc := 0x279d) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xe1] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1 356 (by decide +kernel) rfl
      fun s537 h537 => ?_
  refine h537.dup hc 1 (v := 0x44) rfl (pc := 0x27be) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 359 rfl fun s538 h538 => ?_
  refine h538.calldatasize hc (pc := 0x27bf) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 361 rfl fun s539 h539r => ?_
  have h539 := h539r.top_eq R.sizeWord
  exact k _ h539

/-- Steps 539 to 562 (pc `0x27c0` to `0x27e5`, 24 steps, 85 gas). -/
theorem wb4 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h539 : Sh W s [0x3c4, 0x44,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1, 0x44, 0xa0, 0x1bcc, 0x0,
      0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc8 ctx.calldata) G 361)
    (hg : 446 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0x104, 0x1bcc, 0x2a4, 0x0, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc8 ctx.calldata) G 446 → Reach ⟨0x27e5, ctx, s'⟩ P) :
    Reach ⟨0x27c0, ctx, s⟩ P := by
  have hc := R.code
  refine h539.bin hc (op := .sub) rfl (pc := 0x27c0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x380 (by decide +kernel) 364 rfl fun s540 h540 => ?_
  refine h540.bin hc (op := .add) rfl (pc := 0x27c1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x361 (by decide +kernel) 367 rfl fun s541 h541 => ?_
  refine h541.dup hc 2 (v := 0xa0) rfl (pc := 0x27c2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 370 rfl fun s542 h542 => ?_
  refine h542.bin hc (op := .slt) rfl (pc := 0x27c3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 373 rfl fun s543 h543 => ?_
  refine h543.un hc (op := .iszero) rfl (pc := 0x27c4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 376 rfl fun s544 h544 => ?_
  refine h544.push hc (pc := 0x27c5) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 379 (by decide +kernel) rfl fun s545 h545 => ?_
  refine h545.jumpi_fall hc (pc := 0x27c8) (jumpAt_trie (by decide +kernel)) (by omega) 389 rfl fun
    s546 h546 => ?_
  refine h546.bin hc (op := .add) rfl (pc := 0x27c9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xe4 (by decide +kernel) 392 rfl fun s547 h547 => ?_
  refine h547.swap hc 0 (S' := [0x1bcc, 0xe4, 0x0, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]) rfl
    (pc := 0x27ca) (nextAt_trie (by decide +kernel))
    (by omega) 395 rfl fun s548 h548 => ?_
  refine h548.dup hc 1 (v := 0xe4) rfl (pc := 0x27cb) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 398 rfl fun s549 h549 => ?_
  refine h549.calldataload hc (pc := 0x27cc) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 401 rfl fun s550 h550r => ?_
  have h550 := h550r.top_eq R.we4
  refine h550.swap hc 1 (S' := [0xe4, 0x1bcc, 0x2a4, 0x0, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8])
    rfl (pc := 0x27cd) (nextAt_trie (by decide +kernel))
    (by omega) 404 rfl fun s551 h551 => ?_
  refine h551.push hc (pc := 0x27ce) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 407 (by decide +kernel) rfl fun s552 h552 => ?_
  refine h552.dup hc 3 (v := 0x2a4) rfl (pc := 0x27d7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 410 rfl fun s553 h553 => ?_
  refine h553.bin hc (op := .gt) rfl (pc := 0x27d8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 413 rfl fun s554 h554 => ?_
  refine h554.push hc (pc := 0x27d9) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 416 (by decide +kernel) rfl fun s555 h555 => ?_
  refine h555.jumpi_fall hc (pc := 0x27dc) (jumpAt_trie (by decide +kernel)) (by omega) 426 rfl fun
    s556 h556 => ?_
  refine h556.push hc (pc := 0x27dd) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 429 (by decide +kernel) rfl fun s557 h557 => ?_
  refine h557.bin hc (op := .add) rfl (pc := 0x27df) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x104 (by decide +kernel) 432 rfl fun s558 h558 => ?_
  refine h558.dup hc 2 (v := 0x2a4) rfl (pc := 0x27e0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 435 rfl fun s559 h559 => ?_
  refine h559.calldatasize hc (pc := 0x27e1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 437 rfl fun s560 h560r => ?_
  have h560 := h560r.top_eq R.sizeWord
  refine h560.bin hc (op := .sub) rfl (pc := 0x27e2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x120 (by decide +kernel) 440 rfl fun s561 h561 => ?_
  refine h561.dup hc 1 (v := 0x104) rfl (pc := 0x27e3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 443 rfl fun s562 h562 => ?_
  refine h562.bin hc (op := .sgt) rfl (pc := 0x27e4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 446 rfl fun s563 h563 => ?_
  exact k _ h563

/-- Steps 563 to 586 (pc `0x27e5` to `0x27f9`, 24 steps, 209 gas). -/
theorem wb5 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h563 : Sh W s [0x0, 0x104, 0x1bcc, 0x2a4, 0x0, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc8 ctx.calldata) G 446)
    (hg : 655 ≤ G)
    (k : ∀ s', Sh W s' [0x384, 0x1bdc, 0xe0, 0xe0, 0x0, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc9 ctx.calldata) G 655 → Reach ⟨0x27f9, ctx, s'⟩ P) :
    Reach ⟨0x27e5, ctx, s⟩ P := by
  have hc := R.code
  refine h563.push hc (pc := 0x27e5) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 449 (by decide +kernel) rfl fun s564 h564 => ?_
  refine h564.jumpi_fall hc (pc := 0x27e8) (jumpAt_trie (by decide +kernel)) (by omega) 459 rfl fun
    s565 h565 => ?_
  refine h565.swap hc 1 (S' := [0x2a4, 0x1bcc, 0x104, 0x0, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8])
    rfl (pc := 0x27e9) (nextAt_trie (by decide +kernel))
    (by omega) 462 rfl fun s566 h566 => ?_
  refine h566.swap hc 0 (S' := [0x1bcc, 0x2a4, 0x104, 0x0, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8])
    rfl (pc := 0x27ea) (nextAt_trie (by decide +kernel))
    (by omega) 465 rfl fun s567 h567 => ?_
  refine h567.jump hc (pc := 0x27eb) (jumpAt_trie (by decide +kernel)) jd1bcc (by omega) 0x1bcc 473
    (by decide +kernel) rfl fun s568 h568 => ?_
  refine h568.jumpdest hc (pc := 0x1bcc) (jumpAt_trie (by decide +kernel)) (by omega) 474 rfl fun
    s569 h569 => ?_
  refine h569.swap hc 0 (S' := [0x104, 0x2a4, 0x0, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]) rfl
    (pc := 0x1bcd) (nextAt_trie (by decide +kernel))
    (by omega) 477 rfl fun s570 h570 => ?_
  refine h570.push hc (pc := 0x1bce) [0x1b, 0xdc] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1bdc 480 (by decide +kernel) rfl fun s571 h571 => ?_
  refine h571.push hc (pc := 0x1bd1) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 483 (by decide +kernel) rfl fun s572 h572 => ?_
  refine h572.mload hc (pc := 0x1bd3) (nextAt_trie (by decide +kernel))
    (by rw [(mc8_size ctx.calldata)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0xe0 (mc8_w40 ctx.calldata) 486 rfl fun s573 h573 => ?_
  refine h573.dup hc 0 (v := 0xe0) rfl (pc := 0x1bd4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 489 rfl fun s574 h574 => ?_
  refine h574.swap hc 3 (S' := [0x2a4, 0xe0, 0x1bdc, 0x104, 0xe0, 0x0, 0x0, 0x1, 0x2, 0x44, 0x80,
    0xac9650d8]) rfl (pc := 0x1bd5) (nextAt_trie (by decide +kernel))
    (by omega) 492 rfl fun s575 h575 => ?_
  refine h575.dup hc 1 (v := 0xe0) rfl (pc := 0x1bd6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 495 rfl fun s576 h576 => ?_
  refine h576.swap hc 3 (S' := [0x104, 0x2a4, 0xe0, 0x1bdc, 0xe0, 0xe0, 0x0, 0x0, 0x1, 0x2, 0x44,
    0x80, 0xac9650d8]) rfl (pc := 0x1bd7) (nextAt_trie (by decide +kernel))
    (by omega) 498 rfl fun s577 h577 => ?_
  refine h577.push hc (pc := 0x1bd8) [0x27, 0xf1] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x27f1 501 (by decide +kernel) rfl fun s578 h578 => ?_
  refine h578.jump hc (pc := 0x1bdb) (jumpAt_trie (by decide +kernel)) jd27f1 (by omega) 0x27f1 509
    (by decide +kernel) rfl fun s579 h579 => ?_
  refine h579.jumpdest hc (pc := 0x27f1) (jumpAt_trie (by decide +kernel)) (by omega) 510 rfl fun
    s580 h580 => ?_
  refine h580.swap hc 0 (S' := [0x2a4, 0x104, 0xe0, 0x1bdc, 0xe0, 0xe0, 0x0, 0x0, 0x1, 0x2, 0x44,
    0x80, 0xac9650d8]) rfl (pc := 0x27f2) (nextAt_trie (by decide +kernel))
    (by omega) 513 rfl fun s581 h581 => ?_
  refine h581.dup hc 0 (v := 0x2a4) rfl (pc := 0x27f3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 516 rfl fun s582 h582 => ?_
  refine h582.swap hc 2 (S' := [0xe0, 0x2a4, 0x104, 0x2a4, 0x1bdc, 0xe0, 0xe0, 0x0, 0x0, 0x1, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x27f4) (nextAt_trie (by decide +kernel))
    (by omega) 519 rfl fun s583 h583 => ?_
  refine h583.swap hc 1 (S' := [0x104, 0x2a4, 0xe0, 0x2a4, 0x1bdc, 0xe0, 0xe0, 0x0, 0x0, 0x1, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x27f5) (nextAt_trie (by decide +kernel))
    (by omega) 522 rfl fun s584 h584 => ?_
  refine h584.dup hc 2 (v := 0xe0) rfl (pc := 0x27f6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 525 rfl fun s585 h585 => ?_
  refine h585.calldatacopy hc (pc := 0x27f7) (nextAt_trie (by decide +kernel)) (k := 127)
    (by rw [(mc8_size ctx.calldata)]; decide +kernel) (by omega) 652
    rfl fun s586 h586m => ?_
  have h586 := h586m.mem_eq (m' := (mc9 ctx.calldata)) rfl
  refine h586.bin hc (op := .add) rfl (pc := 0x27f8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x384 (by decide +kernel) 655 rfl fun s587 h587 => ?_
  exact k _ h587

/-- Steps 587 to 596 (pc `0x27f9` to `0x1be1`, 10 steps, 33 gas). -/
theorem wb6 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h587 : Sh W s [0x384, 0x1bdc, 0xe0, 0xe0, 0x0, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc9 ctx.calldata) G 655)
    (hg : 688 ≤ G)
    (k : ∀ s', Sh W s' [(G - 688).toU256, 0xbd216513d74c8cf14cf4747e6aaa6420ff64ee9e, 0xe0, 0x2a4,
      0x0, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc10 ctx.calldata) G 688 → Reach ⟨0x1be1, ctx, s'⟩ P) :
    Reach ⟨0x27f9, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h587.push0 hc (pc := 0x27f9) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 657 rfl fun s588 h588 => ?_
  refine h588.dup hc 1 (v := 0x384) rfl (pc := 0x27fa) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 660 rfl fun s589 h589 => ?_
  refine h589.mstore hc (pc := 0x27fb) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mc9_size ctx.calldata)]; decide +kernel) (by omega) 666
    rfl fun s590 h590m => ?_
  have h590 := h590m.mem_eq (m' := (mc10 ctx.calldata)) rfl
  refine h590.swap hc 0 (S' := [0x1bdc, 0x384, 0xe0, 0xe0, 0x0, 0x0, 0x1, 0x2, 0x44, 0x80,
    0xac9650d8]) rfl (pc := 0x27fc) (nextAt_trie (by decide +kernel))
    (by omega) 669 rfl fun s591 h591 => ?_
  refine h591.jump hc (pc := 0x27fd) (jumpAt_trie (by decide +kernel)) jd1bdc (by omega) 0x1bdc 677
    (by decide +kernel) rfl fun s592 h592 => ?_
  refine h592.jumpdest hc (pc := 0x1bdc) (jumpAt_trie (by decide +kernel)) (by omega) 678 rfl fun
    s593 h593 => ?_
  refine h593.bin hc (op := .sub) rfl (pc := 0x1bdd) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2a4 (by decide +kernel) 681 rfl fun s594 h594 => ?_
  refine h594.swap hc 0 (S' := [0xe0, 0x2a4, 0x0, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]) rfl
    (pc := 0x1bde) (nextAt_trie (by decide +kernel))
    (by omega) 684 rfl fun s595 h595 => ?_
  refine h595.address hc (pc := 0x1bdf) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 686 rfl fun s596 h596r => ?_
  have h596 := h596r.top_eq R.selfWord
  refine h596.gasop hc (pc := 0x1be0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 688 rfl fun s597 h597 => ?_
  exact k _ h597

/-- From the first call's reply to the second `DELEGATECALL` (steps 443 to 596, pc `0x2468` to
  `0x1be1`, 671 gas). -/
theorem wb_walk {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h : Sh W s [0x0, 0x1be9, 0x1, 0x0, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc7 ctx.calldata) G 17)
    (hg : 688 ≤ G)
    (k : ∀ s', Sh W s' [(G - 688).toU256, 0xbd216513d74c8cf14cf4747e6aaa6420ff64ee9e, 0xe0, 0x2a4,
      0x0, 0x0, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc10 ctx.calldata) G 688 → Reach ⟨0x1be1, ctx, s'⟩ P) :
    Reach ⟨0x2468, ctx, s⟩ P := by
  refine wb0 R h (by omega) fun s1 h1 => ?_
  refine wb1 R h1 (by omega) fun s2 h2 => ?_
  refine wb2 R h2 (by omega) fun s3 h3 => ?_
  refine wb3 R h3 (by omega) fun s4 h4 => ?_
  refine wb4 R h4 (by omega) fun s5 h5 => ?_
  refine wb5 R h5 (by omega) fun s6 h6 => ?_
  refine wb6 R h6 (by omega) fun s7 h7 => ?_
  exact k _ h7

/-- Steps 603 to 626 (pc `0x2468` to `0x2802`, 24 steps, 90 gas). -/
theorem wc0 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h603 : Sh W s [0x0, 0x1be9, 0x1, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc10 ctx.calldata) G 17)
    (hg : 107 ≤ G)
    (k : ∀ s', Sh W s' [0x1, 0x2, 0x80, 0x1, 0x1bfd, 0x60, 0x1, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc10 ctx.calldata) G 107 → Reach ⟨0x2802, ctx, s'⟩ P) :
    Reach ⟨0x2468, ctx, s⟩ P := by
  have hc := R.code
  refine h603.un hc (op := .iszero) rfl (pc := 0x2468) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 20 rfl fun s604 h604 => ?_
  refine h604.push hc (pc := 0x2469) [0x24, 0x90] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2490 23 (by decide +kernel) rfl fun s605 h605 => ?_
  refine h605.jumpi_taken hc (pc := 0x246c) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd2490 (by omega) 0x2490 33
    (by decide +kernel) rfl fun s606 h606 => ?_
  refine h606.jumpdest hc (pc := 0x2490) (jumpAt_trie (by decide +kernel)) (by omega) 34 rfl fun
    s607 h607 => ?_
  refine h607.push hc (pc := 0x2491) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 37 (by decide +kernel) rfl fun s608 h608 => ?_
  refine h608.swap hc 0 (S' := [0x1be9, 0x60, 0x1, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]) rfl
    (pc := 0x2493) (nextAt_trie (by decide +kernel))
    (by omega) 40 rfl fun s609 h609 => ?_
  refine h609.jump hc (pc := 0x2494) (jumpAt_trie (by decide +kernel)) jd1be9 (by omega) 0x1be9 48
    (by decide +kernel) rfl fun s610 h610 => ?_
  refine h610.jumpdest hc (pc := 0x1be9) (jumpAt_trie (by decide +kernel)) (by omega) 49 rfl fun
    s611 h611 => ?_
  refine h611.swap hc 0 (S' := [0x1, 0x60, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1bea)
    (nextAt_trie (by decide +kernel))
    (by omega) 52 rfl fun s612 h612 => ?_
  refine h612.un hc (op := .iszero) rfl (pc := 0x1beb) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 55 rfl fun s613 h613 => ?_
  refine h613.push hc (pc := 0x1bec) [0x1c, 0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1c0f 58 (by decide +kernel) rfl fun s614 h614 => ?_
  refine h614.jumpi_fall hc (pc := 0x1bef) (jumpAt_trie (by decide +kernel)) (by omega) 68 rfl fun
    s615 h615 => ?_
  refine h615.swap hc 0 (S' := [0x1, 0x60, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1bf0)
    (nextAt_trie (by decide +kernel))
    (by omega) 71 rfl fun s616 h616 => ?_
  refine h616.push hc (pc := 0x1bf1) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 74 (by decide +kernel) rfl fun s617 h617 => ?_
  refine h617.swap hc 1 (S' := [0x60, 0x1, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1bf3)
    (nextAt_trie (by decide +kernel))
    (by omega) 77 rfl fun s618 h618 => ?_
  refine h618.push hc (pc := 0x1bf4) [0x1b, 0xfd] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1bfd 80 (by decide +kernel) rfl fun s619 h619 => ?_
  refine h619.dup hc 2 (v := 0x1) rfl (pc := 0x1bf7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 83 rfl fun s620 h620 => ?_
  refine h620.dup hc 7 (v := 0x80) rfl (pc := 0x1bf8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 86 rfl fun s621 h621 => ?_
  refine h621.push hc (pc := 0x1bf9) [0x27, 0xfe] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x27fe 89 (by decide +kernel) rfl fun s622 h622 => ?_
  refine h622.jump hc (pc := 0x1bfc) (jumpAt_trie (by decide +kernel)) jd27fe (by omega) 0x27fe 97
    (by decide +kernel) rfl fun s623 h623 => ?_
  refine h623.jumpdest hc (pc := 0x27fe) (jumpAt_trie (by decide +kernel)) (by omega) 98 rfl fun
    s624 h624 => ?_
  refine h624.dup hc 0 (v := 0x80) rfl (pc := 0x27ff) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 101 rfl fun s625 h625 => ?_
  refine h625.mload hc (pc := 0x2800) (nextAt_trie (by decide +kernel))
    (by rw [(mc10_size ctx.calldata)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x2 (mc10_w80 ctx.calldata) 104 rfl fun s626 h626 => ?_
  refine h626.dup hc 2 (v := 0x1) rfl (pc := 0x2801) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 107 rfl fun s627 h627 => ?_
  exact k _ h627

/-- Steps 627 to 650 (pc `0x2802` to `0x2803`, 24 steps, 85 gas). -/
theorem wc1 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h627 : Sh W s [0x1, 0x2, 0x80, 0x1, 0x1bfd, 0x60, 0x1, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc10 ctx.calldata) G 107)
    (hg : 192 ≤ G)
    (k : ∀ s', Sh W s' [0x1, 0x80, 0x1, 0x1c08, 0x1, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc11 ctx.calldata) G 192 → Reach ⟨0x2803, ctx, s'⟩ P) :
    Reach ⟨0x2802, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h627.bin hc (op := .lt) rfl (pc := 0x2802) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 110 rfl fun s628 h628 => ?_
  refine h628.un hc (op := .iszero) rfl (pc := 0x2803) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 113 rfl fun s629 h629 => ?_
  refine h629.push hc (pc := 0x2804) [0x27, 0xec] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x27ec 116 (by decide +kernel) rfl fun s630 h630 => ?_
  refine h630.jumpi_fall hc (pc := 0x2807) (jumpAt_trie (by decide +kernel)) (by omega) 126 rfl fun
    s631 h631 => ?_
  refine h631.push hc (pc := 0x2808) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 129 (by decide +kernel) rfl fun s632 h632 => ?_
  refine h632.swap hc 1 (S' := [0x1, 0x80, 0x20, 0x1bfd, 0x60, 0x1, 0x1, 0x2, 0x44, 0x80,
    0xac9650d8]) rfl (pc := 0x280a) (nextAt_trie (by decide +kernel))
    (by omega) 132 rfl fun s633 h633 => ?_
  refine h633.push hc (pc := 0x280b) [0x05] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x5 135 (by decide +kernel) rfl fun s634 h634 => ?_
  refine h634.shl hc (pc := 0x280d) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x20 (by decide +kernel) 138 rfl fun s635 h635 => ?_
  refine h635.bin hc (op := .add) rfl (pc := 0x280e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa0 (by decide +kernel) 141 rfl fun s636 h636 => ?_
  refine h636.bin hc (op := .add) rfl (pc := 0x280f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xc0 (by decide +kernel) 144 rfl fun s637 h637 => ?_
  refine h637.swap hc 0 (S' := [0x1bfd, 0xc0, 0x60, 0x1, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]) rfl
    (pc := 0x2810) (nextAt_trie (by decide +kernel))
    (by omega) 147 rfl fun s638 h638 => ?_
  refine h638.jump hc (pc := 0x2811) (jumpAt_trie (by decide +kernel)) jd1bfd (by omega) 0x1bfd 155
    (by decide +kernel) rfl fun s639 h639 => ?_
  refine h639.jumpdest hc (pc := 0x1bfd) (jumpAt_trie (by decide +kernel)) (by omega) 156 rfl fun
    s640 h640 => ?_
  refine h640.mstore hc (pc := 0x1bfe) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mc10_size ctx.calldata)]; decide +kernel) (by omega) 159
    rfl fun s641 h641m => ?_
  have h641 := h641m.mem_eq (m' := (mc11 ctx.calldata)) rfl
  refine h641.push hc (pc := 0x1bff) [0x1c, 0x08] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1c08 162 (by decide +kernel) rfl fun s642 h642 => ?_
  refine h642.dup hc 1 (v := 0x1) rfl (pc := 0x1c02) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 165 rfl fun s643 h643 => ?_
  refine h643.dup hc 6 (v := 0x80) rfl (pc := 0x1c03) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 168 rfl fun s644 h644 => ?_
  refine h644.push hc (pc := 0x1c04) [0x27, 0xfe] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x27fe 171 (by decide +kernel) rfl fun s645 h645 => ?_
  refine h645.jump hc (pc := 0x1c07) (jumpAt_trie (by decide +kernel)) jd27fe (by omega) 0x27fe 179
    (by decide +kernel) rfl fun s646 h646 => ?_
  refine h646.jumpdest hc (pc := 0x27fe) (jumpAt_trie (by decide +kernel)) (by omega) 180 rfl fun
    s647 h647 => ?_
  refine h647.dup hc 0 (v := 0x80) rfl (pc := 0x27ff) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 183 rfl fun s648 h648 => ?_
  refine h648.mload hc (pc := 0x2800) (nextAt_trie (by decide +kernel))
    (by rw [(mc11_size ctx.calldata)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x2 (mc11_w80 ctx.calldata) 186 rfl fun s649 h649 => ?_
  refine h649.dup hc 2 (v := 0x1) rfl (pc := 0x2801) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 189 rfl fun s650 h650 => ?_
  refine h650.bin hc (op := .lt) rfl (pc := 0x2802) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 192 rfl fun s651 h651 => ?_
  exact k _ h651

/-- Steps 651 to 674 (pc `0x2803` to `0x1bb5`, 24 steps, 91 gas). -/
theorem wc2 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h651 : Sh W s [0x1, 0x80, 0x1, 0x1c08, 0x1, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc11 ctx.calldata) G 192)
    (hg : 283 ≤ G)
    (k : ∀ s', Sh W s' [0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc11 ctx.calldata) G 283 → Reach ⟨0x1bb5, ctx, s'⟩ P) :
    Reach ⟨0x2803, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h651.un hc (op := .iszero) rfl (pc := 0x2803) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 195 rfl fun s652 h652 => ?_
  refine h652.push hc (pc := 0x2804) [0x27, 0xec] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x27ec 198 (by decide +kernel) rfl fun s653 h653 => ?_
  refine h653.jumpi_fall hc (pc := 0x2807) (jumpAt_trie (by decide +kernel)) (by omega) 208 rfl fun
    s654 h654 => ?_
  refine h654.push hc (pc := 0x2808) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 211 (by decide +kernel) rfl fun s655 h655 => ?_
  refine h655.swap hc 1 (S' := [0x1, 0x80, 0x20, 0x1c08, 0x1, 0x1, 0x2, 0x44, 0x80, 0xac9650d8])
    rfl (pc := 0x280a) (nextAt_trie (by decide +kernel))
    (by omega) 214 rfl fun s656 h656 => ?_
  refine h656.push hc (pc := 0x280b) [0x05] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x5 217 (by decide +kernel) rfl fun s657 h657 => ?_
  refine h657.shl hc (pc := 0x280d) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x20 (by decide +kernel) 220 rfl fun s658 h658 => ?_
  refine h658.bin hc (op := .add) rfl (pc := 0x280e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa0 (by decide +kernel) 223 rfl fun s659 h659 => ?_
  refine h659.bin hc (op := .add) rfl (pc := 0x280f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xc0 (by decide +kernel) 226 rfl fun s660 h660 => ?_
  refine h660.swap hc 0 (S' := [0x1c08, 0xc0, 0x1, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]) rfl
    (pc := 0x2810) (nextAt_trie (by decide +kernel))
    (by omega) 229 rfl fun s661 h661 => ?_
  refine h661.jump hc (pc := 0x2811) (jumpAt_trie (by decide +kernel)) jd1c08 (by omega) 0x1c08 237
    (by decide +kernel) rfl fun s662 h662 => ?_
  refine h662.jumpdest hc (pc := 0x1c08) (jumpAt_trie (by decide +kernel)) (by omega) 238 rfl fun
    s663 h663 => ?_
  refine h663.pop hc (pc := 0x1c09) (nextAt_trie (by decide +kernel)) (by omega) 240 rfl fun s664
    h664 => ?_
  refine h664.bin hc (op := .add) rfl (pc := 0x1c0a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2 (by decide +kernel) 243 rfl fun s665 h665 => ?_
  refine h665.push hc (pc := 0x1c0b) [0x1b, 0xaa] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1baa 246 (by decide +kernel) rfl fun s666 h666 => ?_
  refine h666.jump hc (pc := 0x1c0e) (jumpAt_trie (by decide +kernel)) jd1baa (by omega) 0x1baa 254
    (by decide +kernel) rfl fun s667 h667 => ?_
  refine h667.jumpdest hc (pc := 0x1baa) (jumpAt_trie (by decide +kernel)) (by omega) 255 rfl fun
    s668 h668 => ?_
  refine h668.dup hc 1 (v := 0x2) rfl (pc := 0x1bab) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 258 rfl fun s669 h669 => ?_
  refine h669.dup hc 1 (v := 0x2) rfl (pc := 0x1bac) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 261 rfl fun s670 h670 => ?_
  refine h670.bin hc (op := .lt) rfl (pc := 0x1bad) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 264 rfl fun s671 h671 => ?_
  refine h671.push hc (pc := 0x1bae) [0x1b, 0xbf] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1bbf 267 (by decide +kernel) rfl fun s672 h672 => ?_
  refine h672.jumpi_fall hc (pc := 0x1bb1) (jumpAt_trie (by decide +kernel)) (by omega) 277 rfl fun
    s673 h673 => ?_
  refine h673.push hc (pc := 0x1bb2) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 280 (by decide +kernel) rfl fun s674 h674 => ?_
  refine h674.mload hc (pc := 0x1bb4) (nextAt_trie (by decide +kernel))
    (by rw [(mc11_size ctx.calldata)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0xe0 (mc11_w40 ctx.calldata) 283 rfl fun s675 h675 => ?_
  exact k _ h675

/-- Steps 675 to 698 (pc `0x1bb5` to `0x1ac5`, 24 steps, 75 gas). -/
theorem wc3 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h675 : Sh W s [0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc11 ctx.calldata) G 283)
    (hg : 358 ≤ G)
    (k : ∀ s', Sh W s' [0x40, 0x20, 0xe0, 0x2, 0x120, 0x80, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44,
      0x80, 0xac9650d8]
      (mc13 ctx.calldata) G 358 → Reach ⟨0x1ac5, ctx, s'⟩ P) :
    Reach ⟨0x1bb5, ctx, s⟩ P := by
  have hc := R.code
  refine h675.dup hc 0 (v := 0xe0) rfl (pc := 0x1bb5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 286 rfl fun s676 h676 => ?_
  refine h676.push hc (pc := 0x1bb6) [0x04, 0xf3] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4f3 289 (by decide +kernel) rfl fun s677 h677 => ?_
  refine h677.dup hc 6 (v := 0x80) rfl (pc := 0x1bb9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 292 rfl fun s678 h678 => ?_
  refine h678.dup hc 2 (v := 0xe0) rfl (pc := 0x1bba) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 295 rfl fun s679 h679 => ?_
  refine h679.push hc (pc := 0x1bbb) [0x1a, 0xae] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1aae 298 (by decide +kernel) rfl fun s680 h680 => ?_
  refine h680.jump hc (pc := 0x1bbe) (jumpAt_trie (by decide +kernel)) jd1aae (by omega) 0x1aae 306
    (by decide +kernel) rfl fun s681 h681 => ?_
  refine h681.jumpdest hc (pc := 0x1aae) (jumpAt_trie (by decide +kernel)) (by omega) 307 rfl fun
    s682 h682 => ?_
  refine h682.push hc (pc := 0x1aaf) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 310 (by decide +kernel) rfl fun s683 h683 => ?_
  refine h683.dup hc 1 (v := 0xe0) rfl (pc := 0x1ab1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 313 rfl fun s684 h684 => ?_
  refine h684.bin hc (op := .add) rfl (pc := 0x1ab2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x100 (by decide +kernel) 316 rfl fun s685 h685 => ?_
  refine h685.push hc (pc := 0x1ab3) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 319 (by decide +kernel) rfl fun s686 h686 => ?_
  refine h686.dup hc 2 (v := 0xe0) rfl (pc := 0x1ab5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 322 rfl fun s687 h687 => ?_
  refine h687.mstore hc (pc := 0x1ab6) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mc11_size ctx.calldata)]; decide +kernel) (by omega) 325
    rfl fun s688 h688m => ?_
  have h688 := h688m.mem_eq (m' := (mc12 ctx.calldata)) rfl
  refine h688.dup hc 2 (v := 0x80) rfl (pc := 0x1ab7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 328 rfl fun s689 h689 => ?_
  refine h689.mload hc (pc := 0x1ab8) (nextAt_trie (by decide +kernel))
    (by rw [(mc12_size ctx.calldata)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x2 (mc12_w80 ctx.calldata) 331 rfl fun s690 h690 => ?_
  refine h690.dup hc 0 (v := 0x2) rfl (pc := 0x1ab9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 334 rfl fun s691 h691 => ?_
  refine h691.swap hc 1 (S' := [0x100, 0x2, 0x2, 0xe0, 0x80, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44,
    0x80, 0xac9650d8]) rfl (pc := 0x1aba) (nextAt_trie (by decide +kernel))
    (by omega) 337 rfl fun s692 h692 => ?_
  refine h692.mstore hc (pc := 0x1abb) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mc12_size ctx.calldata)]; decide +kernel) (by omega) 340
    rfl fun s693 h693m => ?_
  have h693 := h693m.mem_eq (m' := (mc13 ctx.calldata)) rfl
  refine h693.push hc (pc := 0x1abc) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 343 (by decide +kernel) rfl fun s694 h694 => ?_
  refine h694.dup hc 2 (v := 0xe0) rfl (pc := 0x1abe) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 346 rfl fun s695 h695 => ?_
  refine h695.bin hc (op := .add) rfl (pc := 0x1abf) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x120 (by decide +kernel) 349 rfl fun s696 h696 => ?_
  refine h696.swap hc 1 (S' := [0xe0, 0x2, 0x120, 0x80, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80,
    0xac9650d8]) rfl (pc := 0x1ac0) (nextAt_trie (by decide +kernel))
    (by omega) 352 rfl fun s697 h697 => ?_
  refine h697.push hc (pc := 0x1ac1) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 355 (by decide +kernel) rfl fun s698 h698 => ?_
  refine h698.push hc (pc := 0x1ac3) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 358 (by decide +kernel) rfl fun s699 h699 => ?_
  exact k _ h699

/-- Steps 699 to 722 (pc `0x1ac5` to `0x1ae8`, 24 steps, 74 gas). -/
theorem wc4 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h699 : Sh W s [0x40, 0x20, 0xe0, 0x2, 0x120, 0x80, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80,
      0xac9650d8]
      (mc13 ctx.calldata) G 358)
    (hg : 432 ≤ G)
    (k : ∀ s', Sh W s' [0x20, 0x160, 0xe0, 0x120, 0x0, 0x2, 0xa0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
      0x44, 0x80, 0xac9650d8]
      (mc13 ctx.calldata) G 432 → Reach ⟨0x1ae8, ctx, s'⟩ P) :
    Reach ⟨0x1ac5, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h699.dup hc 3 (v := 0x2) rfl (pc := 0x1ac5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 361 rfl fun s700 h700 => ?_
  refine h700.push hc (pc := 0x1ac6) [0x05] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x5 364 (by decide +kernel) rfl fun s701 h701 => ?_
  refine h701.shl hc (pc := 0x1ac8) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x40 (by decide +kernel) 367 rfl fun s702 h702 => ?_
  refine h702.dup hc 3 (v := 0xe0) rfl (pc := 0x1ac9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 370 rfl fun s703 h703 => ?_
  refine h703.bin hc (op := .add) rfl (pc := 0x1aca) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x120 (by decide +kernel) 373 rfl fun s704 h704 => ?_
  refine h704.bin hc (op := .add) rfl (pc := 0x1acb) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x160 (by decide +kernel) 376 rfl fun s705 h705 => ?_
  refine h705.swap hc 4 (S' := [0x80, 0x20, 0xe0, 0x2, 0x120, 0x160, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1acc) (nextAt_trie (by decide +kernel))
    (by omega) 379 rfl fun s706 h706 => ?_
  refine h706.bin hc (op := .add) rfl (pc := 0x1acd) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa0 (by decide +kernel) 382 rfl fun s707 h707 => ?_
  refine h707.swap hc 2 (S' := [0x120, 0xe0, 0x2, 0xa0, 0x160, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44,
    0x80, 0xac9650d8]) rfl (pc := 0x1ace) (nextAt_trie (by decide +kernel))
    (by omega) 385 rfl fun s708 h708 => ?_
  refine h708.push0 hc (pc := 0x1acf) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 387 rfl fun s709 h709 => ?_
  refine h709.swap hc 1 (S' := [0xe0, 0x120, 0x0, 0x2, 0xa0, 0x160, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1ad0) (nextAt_trie (by decide +kernel))
    (by omega) 390 rfl fun s710 h710 => ?_
  refine h710.jumpdest hc (pc := 0x1ad1) (jumpAt_trie (by decide +kernel)) (by omega) 391 rfl fun
    s711 h711 => ?_
  refine h711.dup hc 3 (v := 0x2) rfl (pc := 0x1ad2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 394 rfl fun s712 h712 => ?_
  refine h712.dup hc 3 (v := 0x0) rfl (pc := 0x1ad3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 397 rfl fun s713 h713 => ?_
  refine h713.bin hc (op := .lt) rfl (pc := 0x1ad4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 400 rfl fun s714 h714 => ?_
  refine h714.push hc (pc := 0x1ad5) [0x1a, 0xe0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1ae0 403 (by decide +kernel) rfl fun s715 h715 => ?_
  refine h715.jumpi_taken hc (pc := 0x1ad8) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd1ae0 (by omega) 0x1ae0 413
    (by decide +kernel) rfl fun s716 h716 => ?_
  refine h716.jumpdest hc (pc := 0x1ae0) (jumpAt_trie (by decide +kernel)) (by omega) 414 rfl fun
    s717 h717 => ?_
  refine h717.swap hc 0 (S' := [0x120, 0xe0, 0x0, 0x2, 0xa0, 0x160, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1ae1) (nextAt_trie (by decide +kernel))
    (by omega) 417 rfl fun s718 h718 => ?_
  refine h718.swap hc 1 (S' := [0x0, 0xe0, 0x120, 0x2, 0xa0, 0x160, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1ae2) (nextAt_trie (by decide +kernel))
    (by omega) 420 rfl fun s719 h719 => ?_
  refine h719.swap hc 2 (S' := [0x2, 0xe0, 0x120, 0x0, 0xa0, 0x160, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1ae3) (nextAt_trie (by decide +kernel))
    (by omega) 423 rfl fun s720 h720 => ?_
  refine h720.swap hc 3 (S' := [0xa0, 0xe0, 0x120, 0x0, 0x2, 0x160, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1ae4) (nextAt_trie (by decide +kernel))
    (by omega) 426 rfl fun s721 h721 => ?_
  refine h721.swap hc 4 (S' := [0x160, 0xe0, 0x120, 0x0, 0x2, 0xa0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1ae5) (nextAt_trie (by decide +kernel))
    (by omega) 429 rfl fun s722 h722 => ?_
  refine h722.push hc (pc := 0x1ae6) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 432 (by decide +kernel) rfl fun s723 h723 => ?_
  exact k _ h723

/-- Steps 723 to 746 (pc `0x1ae8` to `0x310`, 24 steps, 75 gas). -/
theorem wc5 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h723 : Sh W s [0x20, 0x160, 0xe0, 0x120, 0x0, 0x2, 0xa0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44,
      0x80, 0xac9650d8]
      (mc13 ctx.calldata) G 432)
    (hg : 507 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0x60, 0x20, 0x1f,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x160, 0x20, 0x1b1c,
      0x20, 0x20, 0x1, 0xe0, 0x120, 0x0, 0x2, 0xa0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80,
      0xac9650d8]
      (mc14 ctx.calldata) G 507 → Reach ⟨0x310, ctx, s'⟩ P) :
    Reach ⟨0x1ae8, ctx, s⟩ P := by
  have hc := R.code
  refine h723.dup hc 0 (v := 0x20) rfl (pc := 0x1ae8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 435 rfl fun s724 h724 => ?_
  refine h724.push hc (pc := 0x1ae9) [0x1b, 0x1c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1b1c 438 (by decide +kernel) rfl fun s725 h725 => ?_
  refine h725.dup hc 3 (v := 0x160) rfl (pc := 0x1aec) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 441 rfl fun s726 h726 => ?_
  refine h726.push hc (pc := 0x1aed) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xc0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 444 (by decide +kernel) rfl
      fun s727 h727 => ?_
  refine h727.dup hc 6 (v := 0xe0) rfl (pc := 0x1b0e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 447 rfl fun s728 h728 => ?_
  refine h728.push hc (pc := 0x1b0f) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 450 (by decide +kernel) rfl fun s729 h729 => ?_
  refine h729.swap hc 6 (S' := [0x160, 0xe0,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0, 0x160, 0x1b1c, 0x20, 0x20,
    0x1, 0xe0, 0x120, 0x0, 0x2, 0xa0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8]) rfl
    (pc := 0x1b11) (nextAt_trie (by decide +kernel))
    (by omega) 453 rfl fun s730 h730 => ?_
  refine h730.bin hc (op := .sub) rfl (pc := 0x1b12) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x80 (by decide +kernel) 456 rfl fun s731 h731 => ?_
  refine h731.bin hc (op := .add) rfl (pc := 0x1b13) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x40 (by decide +kernel) 459 rfl fun s732 h732 => ?_
  refine h732.dup hc 7 (v := 0x120) rfl (pc := 0x1b14) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 462 rfl fun s733 h733 => ?_
  refine h733.mstore hc (pc := 0x1b15) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mc13_size ctx.calldata)]; decide +kernel) (by omega) 465
    rfl fun s734 h734m => ?_
  have h734 := h734m.mem_eq (m' := (mc14 ctx.calldata)) rfl
  refine h734.dup hc 9 (v := 0xa0) rfl (pc := 0x1b16) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 468 rfl fun s735 h735 => ?_
  refine h735.mload hc (pc := 0x1b17) (nextAt_trie (by decide +kernel))
    (by rw [(mc14_size ctx.calldata)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x60 (mc14_wa0 ctx.calldata) 471 rfl fun s736 h736 => ?_
  refine h736.push hc (pc := 0x1b18) [0x02, 0xe5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2e5 474 (by decide +kernel) rfl fun s737 h737 => ?_
  refine h737.jump hc (pc := 0x1b1b) (jumpAt_trie (by decide +kernel)) jd2e5 (by omega) 0x2e5 482
    (by decide +kernel) rfl fun s738 h738 => ?_
  refine h738.jumpdest hc (pc := 0x2e5) (jumpAt_trie (by decide +kernel)) (by omega) 483 rfl fun
    s739 h739 => ?_
  refine h739.swap hc 0 (S' := [0x160, 0x60, 0x1b1c, 0x20, 0x20, 0x1, 0xe0, 0x120, 0x0, 0x2, 0xa0,
    0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x2e6)
    (nextAt_trie (by decide +kernel))
    (by omega) 486 rfl fun s740 h740 => ?_
  refine h740.push hc (pc := 0x2e7) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 489 (by decide +kernel) rfl
      fun s741 h741 => ?_
  refine h741.push hc (pc := 0x308) [0x1f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f 492 (by decide +kernel) rfl fun s742 h742 => ?_
  refine h742.push hc (pc := 0x30a) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 495 (by decide +kernel) rfl fun s743 h743 => ?_
  refine h743.dup hc 0 (v := 0x20) rfl (pc := 0x30c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 498 rfl fun s744 h744 => ?_
  refine h744.swap hc 4 (S' := [0x60, 0x20, 0x1f,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x160, 0x20, 0x1b1c, 0x20,
    0x20, 0x1, 0xe0, 0x120, 0x0, 0x2, 0xa0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8])
    rfl (pc := 0x30d) (nextAt_trie (by decide +kernel))
    (by omega) 501 rfl fun s745 h745 => ?_
  refine h745.dup hc 0 (v := 0x60) rfl (pc := 0x30e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 504 rfl fun s746 h746 => ?_
  refine h746.mload hc (pc := 0x30f) (nextAt_trie (by decide +kernel))
    (by rw [(mc14_size ctx.calldata)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x0 (mc14_w60 ctx.calldata) 507 rfl fun s747 h747 => ?_
  exact k _ h747

/-- Steps 747 to 770 (pc `0x310` to `0x1b1c`, 24 steps, 76 gas). -/
theorem wc6 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h747 : Sh W s [0x0, 0x60, 0x20, 0x1f,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x160, 0x20, 0x1b1c,
      0x20, 0x20, 0x1, 0xe0, 0x120, 0x0, 0x2, 0xa0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80,
      0xac9650d8]
      (mc14 ctx.calldata) G 507)
    (hg : 583 ≤ G)
    (k : ∀ s', Sh W s' [0x180, 0x20, 0x20, 0x1, 0xe0, 0x120, 0x0, 0x2, 0xa0, 0x4f3, 0xe0, 0xe0,
      0x2, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc16 ctx.calldata) G 583 → Reach ⟨0x1b1c, ctx, s'⟩ P) :
    Reach ⟨0x310, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h747.swap hc 1 (S' := [0x20, 0x60, 0x0, 0x1f,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x160, 0x20, 0x1b1c, 0x20,
    0x20, 0x1, 0xe0, 0x120, 0x0, 0x2, 0xa0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8])
    rfl (pc := 0x310) (nextAt_trie (by decide +kernel))
    (by omega) 510 rfl fun s748 h748 => ?_
  refine h748.dup hc 2 (v := 0x0) rfl (pc := 0x311) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 513 rfl fun s749 h749 => ?_
  refine h749.swap hc 1 (S' := [0x60, 0x20, 0x0, 0x0, 0x1f,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x160, 0x20, 0x1b1c, 0x20,
    0x20, 0x1, 0xe0, 0x120, 0x0, 0x2, 0xa0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8])
    rfl (pc := 0x312) (nextAt_trie (by decide +kernel))
    (by omega) 516 rfl fun s750 h750 => ?_
  refine h750.dup hc 2 (v := 0x0) rfl (pc := 0x313) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 519 rfl fun s751 h751 => ?_
  refine h751.dup hc 7 (v := 0x160) rfl (pc := 0x314) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 522 rfl fun s752 h752 => ?_
  refine h752.mstore hc (pc := 0x315) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mc14_size ctx.calldata)]; decide +kernel) (by omega) 525
    rfl fun s753 h753m => ?_
  have h753 := h753m.mem_eq (m' := (mc15 ctx.calldata)) rfl
  refine h753.bin hc (op := .add) rfl (pc := 0x316) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x80 (by decide +kernel) 528 rfl fun s754 h754 => ?_
  refine h754.dup hc 6 (v := 0x20) rfl (pc := 0x317) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 531 rfl fun s755 h755 => ?_
  refine h755.dup hc 6 (v := 0x160) rfl (pc := 0x318) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 534 rfl fun s756 h756 => ?_
  refine h756.bin hc (op := .add) rfl (pc := 0x319) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x180 (by decide +kernel) 537 rfl fun s757 h757 => ?_
  refine h757.mcopyEmpty (dec_plain hc (nextAt_trie (by decide +kernel))) R.fork.mcopy (by omega)
    (c' := 540) rfl fun s758 h758 => ?_
  refine h758.push0 hc (pc := 0x31b) (by decide) (nextAt_trie (by decide +kernel)) hop.1 (by omega)
    (of_decide_eq_true rfl) 542 rfl fun s759 h759 => ?_
  refine h759.dup hc 5 (v := 0x20) rfl (pc := 0x31c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 545 rfl fun s760 h760 => ?_
  refine h760.dup hc 2 (v := 0x0) rfl (pc := 0x31d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 548 rfl fun s761 h761 => ?_
  refine h761.dup hc 6 (v := 0x160) rfl (pc := 0x31e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 551 rfl fun s762 h762 => ?_
  refine h762.bin hc (op := .add) rfl (pc := 0x31f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x160 (by decide +kernel) 554 rfl fun s763 h763 => ?_
  refine h763.bin hc (op := .add) rfl (pc := 0x320) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x180 (by decide +kernel) 557 rfl fun s764 h764 => ?_
  refine h764.mstore hc (pc := 0x321) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mc15_size ctx.calldata)]; decide +kernel) (by omega) 560
    rfl fun s765 h765m => ?_
  have h765 := h765m.mem_eq (m' := (mc16 ctx.calldata)) rfl
  refine h765.bin hc (op := .add) rfl (pc := 0x322) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1f (by decide +kernel) 563 rfl fun s766 h766 => ?_
  refine h766.bin hc (op := .and) rfl (pc := 0x323) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 566 rfl fun s767 h767 => ?_
  refine h767.bin hc (op := .add) rfl (pc := 0x324) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x160 (by decide +kernel) 569 rfl fun s768 h768 => ?_
  refine h768.bin hc (op := .add) rfl (pc := 0x325) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x180 (by decide +kernel) 572 rfl fun s769 h769 => ?_
  refine h769.swap hc 0 (S' := [0x1b1c, 0x180, 0x20, 0x20, 0x1, 0xe0, 0x120, 0x0, 0x2, 0xa0, 0x4f3,
    0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x326)
    (nextAt_trie (by decide +kernel))
    (by omega) 575 rfl fun s770 h770 => ?_
  refine h770.jump hc (pc := 0x327) (jumpAt_trie (by decide +kernel)) jd1b1c (by omega) 0x1b1c 583
    (by decide +kernel) rfl fun s771 h771 => ?_
  exact k _ h771

/-- Steps 771 to 794 (pc `0x1b1c` to `0x1ae5`, 24 steps, 78 gas). -/
theorem wc7 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h771 : Sh W s [0x180, 0x20, 0x20, 0x1, 0xe0, 0x120, 0x0, 0x2, 0xa0, 0x4f3, 0xe0, 0xe0, 0x2,
      0x2, 0x44, 0x80, 0xac9650d8]
      (mc16 ctx.calldata) G 583)
    (hg : 661 ≤ G)
    (k : ∀ s', Sh W s' [0xc0, 0xe0, 0x140, 0x1, 0x2, 0x180, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44,
      0x80, 0xac9650d8]
      (mc16 ctx.calldata) G 661 → Reach ⟨0x1ae5, ctx, s'⟩ P) :
    Reach ⟨0x1b1c, ctx, s⟩ P := by
  have hc := R.code
  refine h771.jumpdest hc (pc := 0x1b1c) (jumpAt_trie (by decide +kernel)) (by omega) 584 rfl fun
    s772 h772 => ?_
  refine h772.swap hc 7 (S' := [0xa0, 0x20, 0x20, 0x1, 0xe0, 0x120, 0x0, 0x2, 0x180, 0x4f3, 0xe0,
    0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1b1d) (nextAt_trie (by decide +kernel))
    (by omega) 587 rfl fun s773 h773 => ?_
  refine h773.bin hc (op := .add) rfl (pc := 0x1b1e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xc0 (by decide +kernel) 590 rfl fun s774 h774 => ?_
  refine h774.swap hc 3 (S' := [0x120, 0x20, 0x1, 0xe0, 0xc0, 0x0, 0x2, 0x180, 0x4f3, 0xe0, 0xe0,
    0x2, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1b1f) (nextAt_trie (by decide +kernel))
    (by omega) 593 rfl fun s775 h775 => ?_
  refine h775.bin hc (op := .add) rfl (pc := 0x1b20) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x140 (by decide +kernel) 596 rfl fun s776 h776 => ?_
  refine h776.swap hc 3 (S' := [0x0, 0x1, 0xe0, 0xc0, 0x140, 0x2, 0x180, 0x4f3, 0xe0, 0xe0, 0x2,
    0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1b21) (nextAt_trie (by decide +kernel))
    (by omega) 599 rfl fun s777 h777 => ?_
  refine h777.bin hc (op := .add) rfl (pc := 0x1b22) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 602 rfl fun s778 h778 => ?_
  refine h778.swap hc 1 (S' := [0xc0, 0xe0, 0x1, 0x140, 0x2, 0x180, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1b23) (nextAt_trie (by decide +kernel))
    (by omega) 605 rfl fun s779 h779 => ?_
  refine h779.swap hc 3 (S' := [0x2, 0xe0, 0x1, 0x140, 0xc0, 0x180, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1b24) (nextAt_trie (by decide +kernel))
    (by omega) 608 rfl fun s780 h780 => ?_
  refine h780.swap hc 2 (S' := [0x140, 0xe0, 0x1, 0x2, 0xc0, 0x180, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1b25) (nextAt_trie (by decide +kernel))
    (by omega) 611 rfl fun s781 h781 => ?_
  refine h781.swap hc 0 (S' := [0xe0, 0x140, 0x1, 0x2, 0xc0, 0x180, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1b26) (nextAt_trie (by decide +kernel))
    (by omega) 614 rfl fun s782 h782 => ?_
  refine h782.push hc (pc := 0x1b27) [0x1a, 0xd1] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1ad1 617 (by decide +kernel) rfl fun s783 h783 => ?_
  refine h783.jump hc (pc := 0x1b2a) (jumpAt_trie (by decide +kernel)) jd1ad1 (by omega) 0x1ad1 625
    (by decide +kernel) rfl fun s784 h784 => ?_
  refine h784.jumpdest hc (pc := 0x1ad1) (jumpAt_trie (by decide +kernel)) (by omega) 626 rfl fun
    s785 h785 => ?_
  refine h785.dup hc 3 (v := 0x2) rfl (pc := 0x1ad2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 629 rfl fun s786 h786 => ?_
  refine h786.dup hc 3 (v := 0x1) rfl (pc := 0x1ad3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 632 rfl fun s787 h787 => ?_
  refine h787.bin hc (op := .lt) rfl (pc := 0x1ad4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 635 rfl fun s788 h788 => ?_
  refine h788.push hc (pc := 0x1ad5) [0x1a, 0xe0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1ae0 638 (by decide +kernel) rfl fun s789 h789 => ?_
  refine h789.jumpi_taken hc (pc := 0x1ad8) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd1ae0 (by omega) 0x1ae0 648
    (by decide +kernel) rfl fun s790 h790 => ?_
  refine h790.jumpdest hc (pc := 0x1ae0) (jumpAt_trie (by decide +kernel)) (by omega) 649 rfl fun
    s791 h791 => ?_
  refine h791.swap hc 0 (S' := [0x140, 0xe0, 0x1, 0x2, 0xc0, 0x180, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1ae1) (nextAt_trie (by decide +kernel))
    (by omega) 652 rfl fun s792 h792 => ?_
  refine h792.swap hc 1 (S' := [0x1, 0xe0, 0x140, 0x2, 0xc0, 0x180, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1ae2) (nextAt_trie (by decide +kernel))
    (by omega) 655 rfl fun s793 h793 => ?_
  refine h793.swap hc 2 (S' := [0x2, 0xe0, 0x140, 0x1, 0xc0, 0x180, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1ae3) (nextAt_trie (by decide +kernel))
    (by omega) 658 rfl fun s794 h794 => ?_
  refine h794.swap hc 3 (S' := [0xc0, 0xe0, 0x140, 0x1, 0x2, 0x180, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1ae4) (nextAt_trie (by decide +kernel))
    (by omega) 661 rfl fun s795 h795 => ?_
  exact k _ h795

/-- Steps 795 to 818 (pc `0x1ae5` to `0x30e`, 24 steps, 75 gas). -/
theorem wc8 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h795 : Sh W s [0xc0, 0xe0, 0x140, 0x1, 0x2, 0x180, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80,
      0xac9650d8]
      (mc16 ctx.calldata) G 661)
    (hg : 736 ≤ G)
    (k : ∀ s', Sh W s' [0x60, 0x20, 0x1f,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x180, 0x20, 0x1b1c,
      0x20, 0x20, 0x1, 0xe0, 0x140, 0x1, 0x2, 0xc0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80,
      0xac9650d8]
      (mc17 ctx.calldata) G 736 → Reach ⟨0x30e, ctx, s'⟩ P) :
    Reach ⟨0x1ae5, ctx, s⟩ P := by
  have hc := R.code
  refine h795.swap hc 4 (S' := [0x180, 0xe0, 0x140, 0x1, 0x2, 0xc0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1ae5) (nextAt_trie (by decide +kernel))
    (by omega) 664 rfl fun s796 h796 => ?_
  refine h796.push hc (pc := 0x1ae6) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 667 (by decide +kernel) rfl fun s797 h797 => ?_
  refine h797.dup hc 0 (v := 0x20) rfl (pc := 0x1ae8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 670 rfl fun s798 h798 => ?_
  refine h798.push hc (pc := 0x1ae9) [0x1b, 0x1c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1b1c 673 (by decide +kernel) rfl fun s799 h799 => ?_
  refine h799.dup hc 3 (v := 0x180) rfl (pc := 0x1aec) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 676 rfl fun s800 h800 => ?_
  refine h800.push hc (pc := 0x1aed) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xc0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0 679 (by decide +kernel) rfl
      fun s801 h801 => ?_
  refine h801.dup hc 6 (v := 0xe0) rfl (pc := 0x1b0e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 682 rfl fun s802 h802 => ?_
  refine h802.push hc (pc := 0x1b0f) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 685 (by decide +kernel) rfl fun s803 h803 => ?_
  refine h803.swap hc 6 (S' := [0x180, 0xe0,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc0, 0x180, 0x1b1c, 0x20, 0x20,
    0x1, 0xe0, 0x140, 0x1, 0x2, 0xc0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8]) rfl
    (pc := 0x1b11) (nextAt_trie (by decide +kernel))
    (by omega) 688 rfl fun s804 h804 => ?_
  refine h804.bin hc (op := .sub) rfl (pc := 0x1b12) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa0 (by decide +kernel) 691 rfl fun s805 h805 => ?_
  refine h805.bin hc (op := .add) rfl (pc := 0x1b13) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x60 (by decide +kernel) 694 rfl fun s806 h806 => ?_
  refine h806.dup hc 7 (v := 0x140) rfl (pc := 0x1b14) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 697 rfl fun s807 h807 => ?_
  refine h807.mstore hc (pc := 0x1b15) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mc16_size ctx.calldata)]; decide +kernel) (by omega) 700
    rfl fun s808 h808m => ?_
  have h808 := h808m.mem_eq (m' := (mc17 ctx.calldata)) rfl
  refine h808.dup hc 9 (v := 0xc0) rfl (pc := 0x1b16) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 703 rfl fun s809 h809 => ?_
  refine h809.mload hc (pc := 0x1b17) (nextAt_trie (by decide +kernel))
    (by rw [(mc17_size ctx.calldata)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x60 (mc17_wc0 ctx.calldata) 706 rfl fun s810 h810 => ?_
  refine h810.push hc (pc := 0x1b18) [0x02, 0xe5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2e5 709 (by decide +kernel) rfl fun s811 h811 => ?_
  refine h811.jump hc (pc := 0x1b1b) (jumpAt_trie (by decide +kernel)) jd2e5 (by omega) 0x2e5 717
    (by decide +kernel) rfl fun s812 h812 => ?_
  refine h812.jumpdest hc (pc := 0x2e5) (jumpAt_trie (by decide +kernel)) (by omega) 718 rfl fun
    s813 h813 => ?_
  refine h813.swap hc 0 (S' := [0x180, 0x60, 0x1b1c, 0x20, 0x20, 0x1, 0xe0, 0x140, 0x1, 0x2, 0xc0,
    0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x2e6)
    (nextAt_trie (by decide +kernel))
    (by omega) 721 rfl fun s814 h814 => ?_
  refine h814.push hc (pc := 0x2e7) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 724 (by decide +kernel) rfl
      fun s815 h815 => ?_
  refine h815.push hc (pc := 0x308) [0x1f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f 727 (by decide +kernel) rfl fun s816 h816 => ?_
  refine h816.push hc (pc := 0x30a) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 730 (by decide +kernel) rfl fun s817 h817 => ?_
  refine h817.dup hc 0 (v := 0x20) rfl (pc := 0x30c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 733 rfl fun s818 h818 => ?_
  refine h818.swap hc 4 (S' := [0x60, 0x20, 0x1f,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x180, 0x20, 0x1b1c, 0x20,
    0x20, 0x1, 0xe0, 0x140, 0x1, 0x2, 0xc0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8])
    rfl (pc := 0x30d) (nextAt_trie (by decide +kernel))
    (by omega) 736 rfl fun s819 h819 => ?_
  exact k _ h819

/-- Steps 819 to 842 (pc `0x30e` to `0x326`, 24 steps, 71 gas). -/
theorem wc9 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h819 : Sh W s [0x60, 0x20, 0x1f,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x180, 0x20, 0x1b1c,
      0x20, 0x20, 0x1, 0xe0, 0x140, 0x1, 0x2, 0xc0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80,
      0xac9650d8]
      (mc17 ctx.calldata) G 736)
    (hg : 807 ≤ G)
    (k : ∀ s', Sh W s' [0x1a0, 0x1b1c, 0x20, 0x20, 0x1, 0xe0, 0x140, 0x1, 0x2, 0xc0, 0x4f3, 0xe0,
      0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc19 ctx.calldata) G 807 → Reach ⟨0x326, ctx, s'⟩ P) :
    Reach ⟨0x30e, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h819.dup hc 0 (v := 0x60) rfl (pc := 0x30e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 739 rfl fun s820 h820 => ?_
  refine h820.mload hc (pc := 0x30f) (nextAt_trie (by decide +kernel))
    (by rw [(mc17_size ctx.calldata)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x0 (mc17_w60 ctx.calldata) 742 rfl fun s821 h821 => ?_
  refine h821.swap hc 1 (S' := [0x20, 0x60, 0x0, 0x1f,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x180, 0x20, 0x1b1c, 0x20,
    0x20, 0x1, 0xe0, 0x140, 0x1, 0x2, 0xc0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8])
    rfl (pc := 0x310) (nextAt_trie (by decide +kernel))
    (by omega) 745 rfl fun s822 h822 => ?_
  refine h822.dup hc 2 (v := 0x0) rfl (pc := 0x311) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 748 rfl fun s823 h823 => ?_
  refine h823.swap hc 1 (S' := [0x60, 0x20, 0x0, 0x0, 0x1f,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x180, 0x20, 0x1b1c, 0x20,
    0x20, 0x1, 0xe0, 0x140, 0x1, 0x2, 0xc0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8])
    rfl (pc := 0x312) (nextAt_trie (by decide +kernel))
    (by omega) 751 rfl fun s824 h824 => ?_
  refine h824.dup hc 2 (v := 0x0) rfl (pc := 0x313) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 754 rfl fun s825 h825 => ?_
  refine h825.dup hc 7 (v := 0x180) rfl (pc := 0x314) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 757 rfl fun s826 h826 => ?_
  refine h826.mstore hc (pc := 0x315) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mc17_size ctx.calldata)]; decide +kernel) (by omega) 760
    rfl fun s827 h827m => ?_
  have h827 := h827m.mem_eq (m' := (mc18 ctx.calldata)) rfl
  refine h827.bin hc (op := .add) rfl (pc := 0x316) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x80 (by decide +kernel) 763 rfl fun s828 h828 => ?_
  refine h828.dup hc 6 (v := 0x20) rfl (pc := 0x317) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 766 rfl fun s829 h829 => ?_
  refine h829.dup hc 6 (v := 0x180) rfl (pc := 0x318) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 769 rfl fun s830 h830 => ?_
  refine h830.bin hc (op := .add) rfl (pc := 0x319) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1a0 (by decide +kernel) 772 rfl fun s831 h831 => ?_
  refine h831.mcopyEmpty (dec_plain hc (nextAt_trie (by decide +kernel))) R.fork.mcopy (by omega)
    (c' := 775) rfl fun s832 h832 => ?_
  refine h832.push0 hc (pc := 0x31b) (by decide) (nextAt_trie (by decide +kernel)) hop.1 (by omega)
    (of_decide_eq_true rfl) 777 rfl fun s833 h833 => ?_
  refine h833.dup hc 5 (v := 0x20) rfl (pc := 0x31c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 780 rfl fun s834 h834 => ?_
  refine h834.dup hc 2 (v := 0x0) rfl (pc := 0x31d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 783 rfl fun s835 h835 => ?_
  refine h835.dup hc 6 (v := 0x180) rfl (pc := 0x31e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 786 rfl fun s836 h836 => ?_
  refine h836.bin hc (op := .add) rfl (pc := 0x31f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x180 (by decide +kernel) 789 rfl fun s837 h837 => ?_
  refine h837.bin hc (op := .add) rfl (pc := 0x320) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1a0 (by decide +kernel) 792 rfl fun s838 h838 => ?_
  refine h838.mstore hc (pc := 0x321) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mc18_size ctx.calldata)]; decide +kernel) (by omega) 795
    rfl fun s839 h839m => ?_
  have h839 := h839m.mem_eq (m' := (mc19 ctx.calldata)) rfl
  refine h839.bin hc (op := .add) rfl (pc := 0x322) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1f (by decide +kernel) 798 rfl fun s840 h840 => ?_
  refine h840.bin hc (op := .and) rfl (pc := 0x323) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 801 rfl fun s841 h841 => ?_
  refine h841.bin hc (op := .add) rfl (pc := 0x324) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x180 (by decide +kernel) 804 rfl fun s842 h842 => ?_
  refine h842.bin hc (op := .add) rfl (pc := 0x325) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1a0 (by decide +kernel) 807 rfl fun s843 h843 => ?_
  exact k _ h843

/-- Steps 843 to 866 (pc `0x326` to `0x1adc`, 24 steps, 82 gas). -/
theorem wc10 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h843 : Sh W s [0x1a0, 0x1b1c, 0x20, 0x20, 0x1, 0xe0, 0x140, 0x1, 0x2, 0xc0, 0x4f3, 0xe0, 0xe0,
      0x2, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc19 ctx.calldata) G 807)
    (hg : 889 ≤ G)
    (k : ∀ s', Sh W s' [0x2, 0xe0, 0x1a0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc19 ctx.calldata) G 889 → Reach ⟨0x1adc, ctx, s'⟩ P) :
    Reach ⟨0x326, ctx, s⟩ P := by
  have hc := R.code
  refine h843.swap hc 0 (S' := [0x1b1c, 0x1a0, 0x20, 0x20, 0x1, 0xe0, 0x140, 0x1, 0x2, 0xc0, 0x4f3,
    0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x326)
    (nextAt_trie (by decide +kernel))
    (by omega) 810 rfl fun s844 h844 => ?_
  refine h844.jump hc (pc := 0x327) (jumpAt_trie (by decide +kernel)) jd1b1c (by omega) 0x1b1c 818
    (by decide +kernel) rfl fun s845 h845 => ?_
  refine h845.jumpdest hc (pc := 0x1b1c) (jumpAt_trie (by decide +kernel)) (by omega) 819 rfl fun
    s846 h846 => ?_
  refine h846.swap hc 7 (S' := [0xc0, 0x20, 0x20, 0x1, 0xe0, 0x140, 0x1, 0x2, 0x1a0, 0x4f3, 0xe0,
    0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1b1d) (nextAt_trie (by decide +kernel))
    (by omega) 822 rfl fun s847 h847 => ?_
  refine h847.bin hc (op := .add) rfl (pc := 0x1b1e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xe0 (by decide +kernel) 825 rfl fun s848 h848 => ?_
  refine h848.swap hc 3 (S' := [0x140, 0x20, 0x1, 0xe0, 0xe0, 0x1, 0x2, 0x1a0, 0x4f3, 0xe0, 0xe0,
    0x2, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1b1f) (nextAt_trie (by decide +kernel))
    (by omega) 828 rfl fun s849 h849 => ?_
  refine h849.bin hc (op := .add) rfl (pc := 0x1b20) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x160 (by decide +kernel) 831 rfl fun s850 h850 => ?_
  refine h850.swap hc 3 (S' := [0x1, 0x1, 0xe0, 0xe0, 0x160, 0x2, 0x1a0, 0x4f3, 0xe0, 0xe0, 0x2,
    0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1b21) (nextAt_trie (by decide +kernel))
    (by omega) 834 rfl fun s851 h851 => ?_
  refine h851.bin hc (op := .add) rfl (pc := 0x1b22) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2 (by decide +kernel) 837 rfl fun s852 h852 => ?_
  refine h852.swap hc 1 (S' := [0xe0, 0xe0, 0x2, 0x160, 0x2, 0x1a0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1b23) (nextAt_trie (by decide +kernel))
    (by omega) 840 rfl fun s853 h853 => ?_
  refine h853.swap hc 3 (S' := [0x2, 0xe0, 0x2, 0x160, 0xe0, 0x1a0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1b24) (nextAt_trie (by decide +kernel))
    (by omega) 843 rfl fun s854 h854 => ?_
  refine h854.swap hc 2 (S' := [0x160, 0xe0, 0x2, 0x2, 0xe0, 0x1a0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1b25) (nextAt_trie (by decide +kernel))
    (by omega) 846 rfl fun s855 h855 => ?_
  refine h855.swap hc 0 (S' := [0xe0, 0x160, 0x2, 0x2, 0xe0, 0x1a0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1b26) (nextAt_trie (by decide +kernel))
    (by omega) 849 rfl fun s856 h856 => ?_
  refine h856.push hc (pc := 0x1b27) [0x1a, 0xd1] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1ad1 852 (by decide +kernel) rfl fun s857 h857 => ?_
  refine h857.jump hc (pc := 0x1b2a) (jumpAt_trie (by decide +kernel)) jd1ad1 (by omega) 0x1ad1 860
    (by decide +kernel) rfl fun s858 h858 => ?_
  refine h858.jumpdest hc (pc := 0x1ad1) (jumpAt_trie (by decide +kernel)) (by omega) 861 rfl fun
    s859 h859 => ?_
  refine h859.dup hc 3 (v := 0x2) rfl (pc := 0x1ad2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 864 rfl fun s860 h860 => ?_
  refine h860.dup hc 3 (v := 0x2) rfl (pc := 0x1ad3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 867 rfl fun s861 h861 => ?_
  refine h861.bin hc (op := .lt) rfl (pc := 0x1ad4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 870 rfl fun s862 h862 => ?_
  refine h862.push hc (pc := 0x1ad5) [0x1a, 0xe0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1ae0 873 (by decide +kernel) rfl fun s863 h863 => ?_
  refine h863.jumpi_fall hc (pc := 0x1ad8) (jumpAt_trie (by decide +kernel)) (by omega) 883 rfl fun
    s864 h864 => ?_
  refine h864.pop hc (pc := 0x1ad9) (nextAt_trie (by decide +kernel)) (by omega) 885 rfl fun s865
    h865 => ?_
  refine h865.pop hc (pc := 0x1ada) (nextAt_trie (by decide +kernel)) (by omega) 887 rfl fun s866
    h866 => ?_
  refine h866.pop hc (pc := 0x1adb) (nextAt_trie (by decide +kernel)) (by omega) 889 rfl fun s867
    h867 => ?_
  exact k _ h867

/-- Steps 867 to 873 (pc `0x1adc` to `0x4f6`, 7 steps, 22 gas). -/
theorem wc11 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h867 : Sh W s [0x2, 0xe0, 0x1a0, 0x4f3, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc19 ctx.calldata) G 889)
    (hg : 911 ≤ G)
    (k : ∀ s', Sh W s' [0xe0, 0xc0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc19 ctx.calldata) G 911 → Reach ⟨0x4f6, ctx, s'⟩ P) :
    Reach ⟨0x1adc, ctx, s⟩ P := by
  have hc := R.code
  refine h867.pop hc (pc := 0x1adc) (nextAt_trie (by decide +kernel)) (by omega) 891 rfl fun s868
    h868 => ?_
  refine h868.pop hc (pc := 0x1add) (nextAt_trie (by decide +kernel)) (by omega) 893 rfl fun s869
    h869 => ?_
  refine h869.swap hc 0 (S' := [0x4f3, 0x1a0, 0xe0, 0xe0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8]) rfl
    (pc := 0x1ade) (nextAt_trie (by decide +kernel))
    (by omega) 896 rfl fun s870 h870 => ?_
  refine h870.jump hc (pc := 0x1adf) (jumpAt_trie (by decide +kernel)) jd4f3 (by omega) 0x4f3 904
    (by decide +kernel) rfl fun s871 h871 => ?_
  refine h871.jumpdest hc (pc := 0x4f3) (jumpAt_trie (by decide +kernel)) (by omega) 905 rfl fun
    s872 h872 => ?_
  refine h872.bin hc (op := .sub) rfl (pc := 0x4f4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xc0 (by decide +kernel) 908 rfl fun s873 h873 => ?_
  refine h873.swap hc 0 (S' := [0xe0, 0xc0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x4f5)
    (nextAt_trie (by decide +kernel))
    (by omega) 911 rfl fun s874 h874 => ?_
  exact k _ h874

/-- From the second call's reply to the `RETURN` (steps 603 to 873, pc `0x2468` to `0x4f6`, 894
  gas). -/
theorem wc_walk {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h : Sh W s [0x0, 0x1be9, 0x1, 0x1, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc10 ctx.calldata) G 17)
    (hg : 911 ≤ G)
    (k : ∀ s', Sh W s' [0xe0, 0xc0, 0x2, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc19 ctx.calldata) G 911 → Reach ⟨0x4f6, ctx, s'⟩ P) :
    Reach ⟨0x2468, ctx, s⟩ P := by
  refine wc0 R h (by omega) fun s1 h1 => ?_
  refine wc1 R h1 (by omega) fun s2 h2 => ?_
  refine wc2 R h2 (by omega) fun s3 h3 => ?_
  refine wc3 R h3 (by omega) fun s4 h4 => ?_
  refine wc4 R h4 (by omega) fun s5 h5 => ?_
  refine wc5 R h5 (by omega) fun s6 h6 => ?_
  refine wc6 R h6 (by omega) fun s7 h7 => ?_
  refine wc7 R h7 (by omega) fun s8 h8 => ?_
  refine wc8 R h8 (by omega) fun s9 h9 => ?_
  refine wc9 R h9 (by omega) fun s10 h10 => ?_
  refine wc10 R h10 (by omega) fun s11 h11 => ?_
  refine wc11 R h11 (by omega) fun s12 h12 => ?_
  exact k _ h12

end Blanc.Lift.UniswapV4.PositionManager.GasMulticall
