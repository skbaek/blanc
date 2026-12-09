import Blanc.Lift.UniswapV4.PoolManager.GasModifyKit

/-!
# W12: the manager's `modifyLiquidity`, steps 0 to 239 of the walk (generated)

The per-step lines of the pool manager's `modifyLiquidity` for a removal with no hook,
from pc `0x0` to pc `0x2dee` (240 own steps, 952 gas with every
storage access priced at its worst case), written by `hgen.py`/`hmk2.py` from an independent
symbolic trace of the deployed bytes (see `GasModifyKit.lean`). The kernel checks every decode
(through the certified trie), word and
charge; the generator is not trusted.
-/

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- Steps 0 to 23 (pc `0x0` to `0x2a`, 24 steps, 90 gas):
`MSTORE`, `CALLDATASIZE`, `CALLDATALOAD`. -/
theorem hb0 {s : Frame.State} {G : Nat} (R : Req ctx)
    (h0 : Sh W s []
      Memory.empty G 0)
    (hg : 90 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x1ffc9a7, 0x5a6bcfda, 0x5a6bcfda]
      mm1 G' 90 → Reach ⟨0x2a, ctx, s'⟩ P) :
    Reach ⟨0x0, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h0.push hc (pc := 0x0) [0xa0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xa0 3 (by decide +kernel) rfl fun s1 h1 => ?_
  refine h1.dup hc 0 (v := 0xa0) rfl (pc := 0x2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 6 rfl fun s2 h2 => ?_
  refine h2.push hc (pc := 0x3) [0x40] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x40 9 (by decide +kernel) rfl fun s3 h3 => ?_
  refine h3.mstore hc (pc := 0x5) (nextAt_trie (by decide +kernel)) (k := 12)
    (by rw [empty_size]; decide +kernel) (by omega) 21
    rfl fun s4 h4m => ?_
  have h4 := h4m.mem_eq (m' := mm1) rfl
  refine h4.push hc (pc := 0x6) [0x04] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x4 24 (by decide +kernel) rfl fun s5 h5 => ?_
  refine h5.calldatasize hc (pc := 0x8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 26 rfl fun s6 h6r => ?_
  have h6 := h6r.top_eq R.sizeWord
  refine h6.bin hc (op := .lt) rfl (pc := 0x9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 29 rfl fun s7 h7 => ?_
  refine h7.un hc (op := .iszero) rfl (pc := 0xa) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 32 rfl fun s8 h8 => ?_
  refine h8.push hc (pc := 0xb) [0x00, 0x12] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x12 35 (by decide +kernel) rfl fun s9 h9 => ?_
  refine h9.jumpi_taken hc (pc := 0xe) (jumpAt_trie (by decide +kernel)) (by decide +kernel) jd12
    (by omega) 0x12 45
    (by decide +kernel) rfl fun s10 h10 => ?_
  refine h10.jumpdest hc (pc := 0x12) (jumpAt_trie (by decide +kernel)) (by omega) 46 rfl fun s11
    h11 => ?_
  refine h11.push0 hc (pc := 0x13) (by decide) (nextAt_trie (by decide +kernel)) hop.1 (by omega)
    (of_decide_eq_true rfl) 48 rfl fun s12 h12 => ?_
  refine h12.calldataload hc (pc := 0x14) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 51 rfl fun s13 h13r => ?_
  have h13 := h13r.top_eq (b := (cw ctx 0x0)) rfl
  refine h13.push hc (pc := 0x15) [0xe0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xe0 54 (by decide +kernel) rfl fun s14 h14 => ?_
  refine h14.shr hc (pc := 0x17) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl) 57 rfl fun s15 h15r => ?_
  have h15 := h15r.top_eq R.sel
  refine h15.swap hc 0 (S' := [0xa0, 0x5a6bcfda]) rfl (pc := 0x18) (nextAt_trie (by decide +kernel))
    (by omega) 60 rfl fun s16 h16 => ?_
  refine h16.dup hc 1 (v := 0x5a6bcfda) rfl (pc := 0x19) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 63 rfl fun s17 h17 => ?_
  refine h17.push hc (pc := 0x1a) [0xfd, 0xd5, 0x8e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xfdd58e 66 (by decide +kernel) rfl fun s18 h18 => ?_
  refine h18.bin hc (op := .eq) rfl (pc := 0x1e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 69 rfl fun s19 h19 => ?_
  refine h19.push hc (pc := 0x1f) [0x2c, 0xd5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2cd5 72 (by decide +kernel) rfl fun s20 h20 => ?_
  refine h20.jumpi_fall hc (pc := 0x22) (jumpAt_trie (by decide +kernel)) (by omega) 82 rfl fun s21
    h21 => ?_
  refine h21.pop hc (pc := 0x23) (nextAt_trie (by decide +kernel)) (by omega) 84 rfl fun s22 h22 =>
    ?_
  refine h22.dup hc 0 (v := 0x5a6bcfda) rfl (pc := 0x24) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 87 rfl fun s23 h23 => ?_
  refine h23.push hc (pc := 0x25) [0x01, 0xff, 0xc9, 0xa7] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x1ffc9a7 90 (by decide +kernel) rfl fun s24 h24 => ?_
  exact k _ _ (by omega) (by omega) h24

/-- Steps 24 to 47 (pc `0x2a` to `0x5c`, 24 steps, 107 gas). -/
theorem hb1 {s : Frame.State} {G : Nat} (R : Req ctx)
    (h24 : Sh W s [0x1ffc9a7, 0x5a6bcfda, 0x5a6bcfda]
      mm1 G 90)
    (hg : 197 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x5a6bcfda, 0x5a6bcfda]
      mm1 G' 197 → Reach ⟨0x5c, ctx, s'⟩ P) :
    Reach ⟨0x2a, ctx, s⟩ P := by
  have hc := R.code
  refine h24.bin hc (op := .eq) rfl (pc := 0x2a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 93 rfl fun s25 h25 => ?_
  refine h25.push hc (pc := 0x2b) [0x2c, 0x16] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2c16 96 (by decide +kernel) rfl fun s26 h26 => ?_
  refine h26.jumpi_fall hc (pc := 0x2e) (jumpAt_trie (by decide +kernel)) (by omega) 106 rfl fun
    s27 h27 => ?_
  refine h27.dup hc 0 (v := 0x5a6bcfda) rfl (pc := 0x2f) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 109 rfl fun s28 h28 => ?_
  refine h28.push hc (pc := 0x30) [0x09, 0x5b, 0xcd, 0xb6] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x95bcdb6 112 (by decide +kernel) rfl fun s29 h29 => ?_
  refine h29.bin hc (op := .eq) rfl (pc := 0x35) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 115 rfl fun s30 h30 => ?_
  refine h30.push hc (pc := 0x36) [0x2b, 0x6c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2b6c 118 (by decide +kernel) rfl fun s31 h31 => ?_
  refine h31.jumpi_fall hc (pc := 0x39) (jumpAt_trie (by decide +kernel)) (by omega) 128 rfl fun
    s32 h32 => ?_
  refine h32.dup hc 0 (v := 0x5a6bcfda) rfl (pc := 0x3a) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 131 rfl fun s33 h33 => ?_
  refine h33.push hc (pc := 0x3b) [0x0b, 0x0d, 0x9c, 0x09] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xb0d9c09 134 (by decide +kernel) rfl fun s34 h34 => ?_
  refine h34.bin hc (op := .eq) rfl (pc := 0x40) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 137 rfl fun s35 h35 => ?_
  refine h35.push hc (pc := 0x41) [0x2a, 0xe0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2ae0 140 (by decide +kernel) rfl fun s36 h36 => ?_
  refine h36.jumpi_fall hc (pc := 0x44) (jumpAt_trie (by decide +kernel)) (by omega) 150 rfl fun
    s37 h37 => ?_
  refine h37.dup hc 0 (v := 0x5a6bcfda) rfl (pc := 0x45) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 153 rfl fun s38 h38 => ?_
  refine h38.push hc (pc := 0x46) [0x11, 0xda, 0x60, 0xb4] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x11da60b4 156 (by decide +kernel) rfl fun s39 h39 => ?_
  refine h39.bin hc (op := .eq) rfl (pc := 0x4b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 159 rfl fun s40 h40 => ?_
  refine h40.push hc (pc := 0x4c) [0x2a, 0x85] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a85 162 (by decide +kernel) rfl fun s41 h41 => ?_
  refine h41.jumpi_fall hc (pc := 0x4f) (jumpAt_trie (by decide +kernel)) (by omega) 172 rfl fun
    s42 h42 => ?_
  refine h42.dup hc 0 (v := 0x5a6bcfda) rfl (pc := 0x50) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 175 rfl fun s43 h43 => ?_
  refine h43.push hc (pc := 0x51) [0x15, 0x6e, 0x29, 0xf6] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x156e29f6 178 (by decide +kernel) rfl fun s44 h44 => ?_
  refine h44.bin hc (op := .eq) rfl (pc := 0x56) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 181 rfl fun s45 h45 => ?_
  refine h45.push hc (pc := 0x57) [0x29, 0xd5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x29d5 184 (by decide +kernel) rfl fun s46 h46 => ?_
  refine h46.jumpi_fall hc (pc := 0x5a) (jumpAt_trie (by decide +kernel)) (by omega) 194 rfl fun
    s47 h47 => ?_
  refine h47.dup hc 0 (v := 0x5a6bcfda) rfl (pc := 0x5b) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 197 rfl fun s48 h48 => ?_
  exact k _ _ (by omega) (by omega) h48

/-- Steps 48 to 71 (pc `0x5c` to `0x92`, 24 steps, 107 gas). -/
theorem hb2 {s : Frame.State} {G : Nat} (R : Req ctx)
    (h48 : Sh W s [0x5a6bcfda, 0x5a6bcfda]
      mm1 G 197)
    (hg : 304 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x5a6bcfda]
      mm1 G' 304 → Reach ⟨0x92, ctx, s'⟩ P) :
    Reach ⟨0x5c, ctx, s⟩ P := by
  have hc := R.code
  refine h48.push hc (pc := 0x5c) [0x1e, 0x2e, 0xae, 0xaf] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x1e2eaeaf 200 (by decide +kernel) rfl fun s49 h49 => ?_
  refine h49.bin hc (op := .eq) rfl (pc := 0x61) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 203 rfl fun s50 h50 => ?_
  refine h50.push hc (pc := 0x62) [0x29, 0x9b] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x299b 206 (by decide +kernel) rfl fun s51 h51 => ?_
  refine h51.jumpi_fall hc (pc := 0x65) (jumpAt_trie (by decide +kernel)) (by omega) 216 rfl fun
    s52 h52 => ?_
  refine h52.dup hc 0 (v := 0x5a6bcfda) rfl (pc := 0x66) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 219 rfl fun s53 h53 => ?_
  refine h53.push hc (pc := 0x67) [0x23, 0x42, 0x66, 0xd7] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x234266d7 222 (by decide +kernel) rfl fun s54 h54 => ?_
  refine h54.bin hc (op := .eq) rfl (pc := 0x6c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 225 rfl fun s55 h55 => ?_
  refine h55.push hc (pc := 0x6d) [0x26, 0xfc] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x26fc 228 (by decide +kernel) rfl fun s56 h56 => ?_
  refine h56.jumpi_fall hc (pc := 0x70) (jumpAt_trie (by decide +kernel)) (by omega) 238 rfl fun
    s57 h57 => ?_
  refine h57.dup hc 0 (v := 0x5a6bcfda) rfl (pc := 0x71) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 241 rfl fun s58 h58 => ?_
  refine h58.push hc (pc := 0x72) [0x2d, 0x77, 0x13, 0x89] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x2d771389 244 (by decide +kernel) rfl fun s59 h59 => ?_
  refine h59.bin hc (op := .eq) rfl (pc := 0x77) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 247 rfl fun s60 h60 => ?_
  refine h60.push hc (pc := 0x78) [0x26, 0x51] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2651 250 (by decide +kernel) rfl fun s61 h61 => ?_
  refine h61.jumpi_fall hc (pc := 0x7b) (jumpAt_trie (by decide +kernel)) (by omega) 260 rfl fun
    s62 h62 => ?_
  refine h62.dup hc 0 (v := 0x5a6bcfda) rfl (pc := 0x7c) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 263 rfl fun s63 h63 => ?_
  refine h63.push hc (pc := 0x7d) [0x35, 0xfd, 0x63, 0x1a] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x35fd631a 266 (by decide +kernel) rfl fun s64 h64 => ?_
  refine h64.bin hc (op := .eq) rfl (pc := 0x82) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 269 rfl fun s65 h65 => ?_
  refine h65.push hc (pc := 0x83) [0x25, 0xdd] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x25dd 272 (by decide +kernel) rfl fun s66 h66 => ?_
  refine h66.jumpi_fall hc (pc := 0x86) (jumpAt_trie (by decide +kernel)) (by omega) 282 rfl fun
    s67 h67 => ?_
  refine h67.dup hc 0 (v := 0x5a6bcfda) rfl (pc := 0x87) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 285 rfl fun s68 h68 => ?_
  refine h68.push hc (pc := 0x88) [0x3d, 0xd4, 0x5a, 0xdb] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x3dd45adb 288 (by decide +kernel) rfl fun s69 h69 => ?_
  refine h69.bin hc (op := .eq) rfl (pc := 0x8d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 291 rfl fun s70 h70 => ?_
  refine h70.push hc (pc := 0x8e) [0x25, 0x79] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2579 294 (by decide +kernel) rfl fun s71 h71 => ?_
  refine h71.jumpi_fall hc (pc := 0x91) (jumpAt_trie (by decide +kernel)) (by omega) 304 rfl fun
    s72 h72 => ?_
  exact k _ _ (by omega) (by omega) h72

/-- Steps 72 to 95 (pc `0x92` to `0xc8`, 24 steps, 100 gas). -/
theorem hb3 {s : Frame.State} {G : Nat} (R : Req ctx)
    (h72 : Sh W s [0x5a6bcfda]
      mm1 G 304)
    (hg : 404 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x1fe3, 0x0, 0x5a6bcfda]
      mm1 G' 404 → Reach ⟨0xc8, ctx, s'⟩ P) :
    Reach ⟨0x92, ctx, s⟩ P := by
  have hc := R.code
  refine h72.dup hc 0 (v := 0x5a6bcfda) rfl (pc := 0x92) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 307 rfl fun s73 h73 => ?_
  refine h73.push hc (pc := 0x93) [0x42, 0x6a, 0x84, 0x93] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x426a8493 310 (by decide +kernel) rfl fun s74 h74 => ?_
  refine h74.bin hc (op := .eq) rfl (pc := 0x98) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 313 rfl fun s75 h75 => ?_
  refine h75.push hc (pc := 0x99) [0x24, 0xf5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x24f5 316 (by decide +kernel) rfl fun s76 h76 => ?_
  refine h76.jumpi_fall hc (pc := 0x9c) (jumpAt_trie (by decide +kernel)) (by omega) 326 rfl fun
    s77 h77 => ?_
  refine h77.dup hc 0 (v := 0x5a6bcfda) rfl (pc := 0x9d) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 329 rfl fun s78 h78 => ?_
  refine h78.push hc (pc := 0x9e) [0x48, 0xc8, 0x94, 0x91] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x48c89491 332 (by decide +kernel) rfl fun s79 h79 => ?_
  refine h79.bin hc (op := .eq) rfl (pc := 0xa3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 335 rfl fun s80 h80 => ?_
  refine h80.push hc (pc := 0xa4) [0x22, 0x6a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x226a 338 (by decide +kernel) rfl fun s81 h81 => ?_
  refine h81.jumpi_fall hc (pc := 0xa7) (jumpAt_trie (by decide +kernel)) (by omega) 348 rfl fun
    s82 h82 => ?_
  refine h82.dup hc 0 (v := 0x5a6bcfda) rfl (pc := 0xa8) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 351 rfl fun s83 h83 => ?_
  refine h83.push hc (pc := 0xa9) [0x52, 0x75, 0x96, 0x51] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x52759651 354 (by decide +kernel) rfl fun s84 h84 => ?_
  refine h84.bin hc (op := .eq) rfl (pc := 0xae) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 357 rfl fun s85 h85 => ?_
  refine h85.push hc (pc := 0xaf) [0x21, 0x52] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2152 360 (by decide +kernel) rfl fun s86 h86 => ?_
  refine h86.jumpi_fall hc (pc := 0xb2) (jumpAt_trie (by decide +kernel)) (by omega) 370 rfl fun
    s87 h87 => ?_
  refine h87.dup hc 0 (v := 0x5a6bcfda) rfl (pc := 0xb3) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 373 rfl fun s88 h88 => ?_
  refine h88.push hc (pc := 0xb4) [0x55, 0x8a, 0x72, 0x97] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x558a7297 376 (by decide +kernel) rfl fun s89 h89 => ?_
  refine h89.bin hc (op := .eq) rfl (pc := 0xb9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 379 rfl fun s90 h90 => ?_
  refine h90.push hc (pc := 0xba) [0x20, 0x7b] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x207b 382 (by decide +kernel) rfl fun s91 h91 => ?_
  refine h91.jumpi_fall hc (pc := 0xbd) (jumpAt_trie (by decide +kernel)) (by omega) 392 rfl fun
    s92 h92 => ?_
  refine h92.dup hc 0 (v := 0x5a6bcfda) rfl (pc := 0xbe) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 395 rfl fun s93 h93 => ?_
  refine h93.push hc (pc := 0xbf) [0x59, 0x8a, 0xf9, 0xe7] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x598af9e7 398 (by decide +kernel) rfl fun s94 h94 => ?_
  refine h94.bin hc (op := .eq) rfl (pc := 0xc4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 401 rfl fun s95 h95 => ?_
  refine h95.push hc (pc := 0xc5) [0x1f, 0xe3] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1fe3 404 (by decide +kernel) rfl fun s96 h96 => ?_
  exact k _ _ (by omega) (by omega) h96

/-- Steps 96 to 119 (pc `0xc8` to `0x2ea5`, 24 steps, 98 gas):
`CALLVALUE`, 2 `CALLDATASIZE`. -/
theorem hb4 {s : Frame.State} {G : Nat} (R : Req ctx)
    (h96 : Sh W s [0x1fe3, 0x0, 0x5a6bcfda]
      mm1 G 404)
    (hg : 502 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0xa0,
      0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc, 0x164, 0x1488, 0x5a6bcfda]
      mm1 G' 502 → Reach ⟨0x2ea5, ctx, s'⟩ P) :
    Reach ⟨0xc8, ctx, s⟩ P := by
  have hc := R.code
  refine h96.jumpi_fall hc (pc := 0xc8) (jumpAt_trie (by decide +kernel)) (by omega) 414 rfl fun
    s97 h97 => ?_
  refine h97.dup hc 0 (v := 0x5a6bcfda) rfl (pc := 0xc9) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 417 rfl fun s98 h98 => ?_
  refine h98.push hc (pc := 0xca) [0x5a, 0x6b, 0xcf, 0xda] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x5a6bcfda 420 (by decide +kernel) rfl fun s99 h99 => ?_
  refine h99.bin hc (op := .eq) rfl (pc := 0xcf) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 423 rfl fun s100 h100 => ?_
  refine h100.push hc (pc := 0xd0) [0x14, 0x4f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x144f 426 (by decide +kernel) rfl fun s101 h101 => ?_
  refine h101.jumpi_taken hc (pc := 0xd3) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd144f (by omega) 0x144f 436
    (by decide +kernel) rfl fun s102 h102 => ?_
  refine h102.jumpdest hc (pc := 0x144f) (jumpAt_trie (by decide +kernel)) (by omega) 437 rfl fun
    s103 h103 => ?_
  refine h103.callvalue hc (pc := 0x1450) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 439 rfl fun s104 h104r => ?_
  have h104 := h104r.top_eq R.noValue
  refine h104.push hc (pc := 0x1451) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 442 (by decide +kernel) rfl fun s105 h105 => ?_
  refine h105.jumpi_fall hc (pc := 0x1454) (jumpAt_trie (by decide +kernel)) (by omega) 452 rfl fun
    s106 h106 => ?_
  refine h106.push hc (pc := 0x1455) [0x01, 0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x140 455 (by decide +kernel) rfl fun s107 h107 => ?_
  refine h107.push hc (pc := 0x1458) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xfc] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 458 (by decide +kernel) rfl
      fun s108 h108 => ?_
  refine h108.calldatasize hc (pc := 0x1479) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 460 rfl fun s109 h109r => ?_
  have h109 := h109r.top_eq R.sizeWord
  refine h109.bin hc (op := .add) rfl (pc := 0x147a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x160 (by decide +kernel) 463 rfl fun s110 h110 => ?_
  refine h110.bin hc (op := .slt) rfl (pc := 0x147b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 466 rfl fun s111 h111 => ?_
  refine h111.push hc (pc := 0x147c) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 469 (by decide +kernel) rfl fun s112 h112 => ?_
  refine h112.jumpi_fall hc (pc := 0x147f) (jumpAt_trie (by decide +kernel)) (by omega) 479 rfl fun
    s113 h113 => ?_
  refine h113.push hc (pc := 0x1480) [0x14, 0x88] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1488 482 (by decide +kernel) rfl fun s114 h114 => ?_
  refine h114.calldatasize hc (pc := 0x1483) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 484 rfl fun s115 h115r => ?_
  have h115 := h115r.top_eq R.sizeWord
  refine h115.push hc (pc := 0x1484) [0x2e, 0x81] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2e81 487 (by decide +kernel) rfl fun s116 h116 => ?_
  refine h116.jump hc (pc := 0x1487) (jumpAt_trie (by decide +kernel)) jd2e81 (by omega) 0x2e81 495
    (by decide +kernel) rfl fun s117 h117 => ?_
  refine h117.jumpdest hc (pc := 0x2e81) (jumpAt_trie (by decide +kernel)) (by omega) 496 rfl fun
    s118 h118 => ?_
  refine h118.push hc (pc := 0x2e82) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xfc] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 499 (by decide +kernel) rfl
      fun s119 h119 => ?_
  refine h119.push hc (pc := 0x2ea3) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 502 (by decide +kernel) rfl fun s120 h120 => ?_
  exact k _ _ (by omega) (by omega) h120

/-- Steps 120 to 143 (pc `0x2ea5` to `0x2e29`, 24 steps, 82 gas):
`MLOAD`. -/
theorem hb5 {s : Frame.State} {G : Nat} (R : Req ctx)
    (h120 : Sh W s [0xa0, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc,
      0x164, 0x1488, 0x5a6bcfda]
      mm1 G 502)
    (hg : 584 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x1eb1, 0x0, 0x140, 0x2eb8, 0x1488, 0xa0,
      0x5a6bcfda]
      mm1 G' 584 → Reach ⟨0x2e29, ctx, s'⟩ P) :
    Reach ⟨0x2ea5, ctx, s⟩ P := by
  have hc := R.code
  refine h120.swap hc 1 (S' := [0x164,
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc, 0xa0, 0x1488, 0x5a6bcfda])
    rfl (pc := 0x2ea5) (nextAt_trie (by decide +kernel))
    (by omega) 505 rfl fun s121 h121 => ?_
  refine h121.bin hc (op := .add) rfl (pc := 0x2ea6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x160 (by decide +kernel) 508 rfl fun s122 h122 => ?_
  refine h122.bin hc (op := .slt) rfl (pc := 0x2ea7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 511 rfl fun s123 h123 => ?_
  refine h123.push hc (pc := 0x2ea8) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 514 (by decide +kernel) rfl fun s124 h124 => ?_
  refine h124.jumpi_fall hc (pc := 0x2eab) (jumpAt_trie (by decide +kernel)) (by omega) 524 rfl fun
    s125 h125 => ?_
  refine h125.push hc (pc := 0x2eac) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 527 (by decide +kernel) rfl fun s126 h126 => ?_
  refine h126.mload hc (pc := 0x2eae) (nextAt_trie (by decide +kernel))
    (by rw [mm1_size]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0xa0 mm1_w40 530 rfl fun s127 h127 => ?_
  refine h127.swap hc 0 (S' := [0x1488, 0xa0, 0x5a6bcfda]) rfl (pc := 0x2eaf)
    (nextAt_trie (by decide +kernel))
    (by omega) 533 rfl fun s128 h128 => ?_
  refine h128.push hc (pc := 0x2eb0) [0x2e, 0xb8] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2eb8 536 (by decide +kernel) rfl fun s129 h129 => ?_
  refine h129.dup hc 2 (v := 0xa0) rfl (pc := 0x2eb3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 539 rfl fun s130 h130 => ?_
  refine h130.push hc (pc := 0x2eb4) [0x2e, 0x12] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2e12 542 (by decide +kernel) rfl fun s131 h131 => ?_
  refine h131.jump hc (pc := 0x2eb7) (jumpAt_trie (by decide +kernel)) jd2e12 (by omega) 0x2e12 550
    (by decide +kernel) rfl fun s132 h132 => ?_
  refine h132.jumpdest hc (pc := 0x2e12) (jumpAt_trie (by decide +kernel)) (by omega) 551 rfl fun
    s133 h133 => ?_
  refine h133.push hc (pc := 0x2e13) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 554 (by decide +kernel) rfl fun s134 h134 => ?_
  refine h134.dup hc 1 (v := 0xa0) rfl (pc := 0x2e15) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 557 rfl fun s135 h135 => ?_
  refine h135.bin hc (op := .add) rfl (pc := 0x2e16) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x140 (by decide +kernel) 560 rfl fun s136 h136 => ?_
  refine h136.swap hc 0 (S' := [0xa0, 0x140, 0x2eb8, 0x1488, 0xa0, 0x5a6bcfda]) rfl (pc := 0x2e17)
    (nextAt_trie (by decide +kernel))
    (by omega) 563 rfl fun s137 h137 => ?_
  refine h137.dup hc 1 (v := 0x140) rfl (pc := 0x2e18) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 566 rfl fun s138 h138 => ?_
  refine h138.bin hc (op := .lt) rfl (pc := 0x2e19) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 569 rfl fun s139 h139 => ?_
  refine h139.push hc (pc := 0x2e1a) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 572 (by decide +kernel) rfl fun s140 h140 => ?_
  refine h140.dup hc 2 (v := 0x140) rfl (pc := 0x2e23) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 575 rfl fun s141 h141 => ?_
  refine h141.bin hc (op := .gt) rfl (pc := 0x2e24) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 578 rfl fun s142 h142 => ?_
  refine h142.bin hc (op := .or) rfl (pc := 0x2e25) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 581 rfl fun s143 h143 => ?_
  refine h143.push hc (pc := 0x2e26) [0x1e, 0xb1] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1eb1 584 (by decide +kernel) rfl fun s144 h144 => ?_
  exact k _ _ (by omega) (by omega) h144

/-- Steps 144 to 167 (pc `0x2e29` to `0x2ef8`, 24 steps, 98 gas):
2 `MSTORE`, 2 `CALLDATALOAD`. -/
theorem hb6 {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (h144 : Sh W s [0x1eb1, 0x0, 0x140, 0x2eb8, 0x1488, 0xa0, 0x5a6bcfda]
      mm1 G 584)
    (hg : 682 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [((cw ctx 0x24) - (U256.and (cw ctx 0x24)
      0xffffffffffffffffffffffffffffffffffffffff)), (cw ctx 0x24), 0xa0, 0x1488, 0xa0, 0x5a6bcfda]
      (mm3 ctx) G' 682 → Reach ⟨0x2ef8, ctx, s'⟩ P) :
    Reach ⟨0x2e29, ctx, s⟩ P := by
  have hc := R.code
  refine h144.jumpi_fall hc (pc := 0x2e29) (jumpAt_trie (by decide +kernel)) (by omega) 594 rfl fun
    s145 h145 => ?_
  refine h145.push hc (pc := 0x2e2a) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 597 (by decide +kernel) rfl fun s146 h146 => ?_
  refine h146.mstore hc (pc := 0x2e2c) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [mm1_size]; decide +kernel) (by omega) 600
    rfl fun s147 h147m => ?_
  have h147 := h147m.mem_eq (m' := mm2) rfl
  refine h147.jump hc (pc := 0x2e2d) (jumpAt_trie (by decide +kernel)) jd2eb8 (by omega) 0x2eb8 608
    (by decide +kernel) rfl fun s148 h148 => ?_
  refine h148.jumpdest hc (pc := 0x2eb8) (jumpAt_trie (by decide +kernel)) (by omega) 609 rfl fun
    s149 h149 => ?_
  refine h149.dup hc 1 (v := 0xa0) rfl (pc := 0x2eb9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 612 rfl fun s150 h150 => ?_
  refine h150.push hc (pc := 0x2eba) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 615 (by decide +kernel) rfl fun s151 h151 => ?_
  refine h151.calldataload hc (pc := 0x2ebc) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 618 rfl fun s152 h152r => ?_
  have h152 := h152r.top_eq (b := (cw ctx 0x4)) rfl
  refine h152.push hc (pc := 0x2ebd) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff 621 (by decide +kernel) rfl fun s153 h153 => ?_
  refine h153.dup hc 1 (v := (cw ctx 0x4)) rfl (pc := 0x2ed2) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 624 rfl fun s154 h154 => ?_
  refine h154.bin hc (op := .and) rfl (pc := 0x2ed3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (cw ctx 0x4) 0xffffffffffffffffffffffffffffffffffffffff) rfl 627 rfl fun s155 h155 =>
      ?_
  refine h155.dup hc 1 (v := (cw ctx 0x4)) rfl (pc := 0x2ed4) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 630 rfl fun s156 h156 => ?_
  refine h156.bin hc (op := .sub) rfl (pc := 0x2ed5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    ((cw ctx 0x4) - (U256.and (cw ctx 0x4) 0xffffffffffffffffffffffffffffffffffffffff)) rfl 633 rfl
      fun s157 h157 => ?_
  refine h157.push hc (pc := 0x2ed6) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 636 (by decide +kernel) rfl fun s158 h158 => ?_
  refine (h158.snd_eq F.c0Addr).jumpi_fall hc (pc := 0x2ed9) (jumpAt_trie (by decide +kernel))
    (by omega) 646 rfl fun s159 h159 => ?_
  refine h159.dup hc 1 (v := 0xa0) rfl (pc := 0x2eda) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 649 rfl fun s160 h160 => ?_
  refine h160.mstore hc (pc := 0x2edb) (nextAt_trie (by decide +kernel)) (k := 12)
    (by rw [mm2_size]; decide +kernel) (by omega) 661
    rfl fun s161 h161m => ?_
  have h161 := h161m.mem_eq (m' := (mm3 ctx)) rfl
  refine h161.push hc (pc := 0x2edc) [0x24] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x24 664 (by decide +kernel) rfl fun s162 h162 => ?_
  refine h162.calldataload hc (pc := 0x2ede) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 667 rfl fun s163 h163r => ?_
  have h163 := h163r.top_eq (b := (cw ctx 0x24)) rfl
  refine h163.push hc (pc := 0x2edf) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff 670 (by decide +kernel) rfl fun s164 h164 => ?_
  refine h164.dup hc 1 (v := (cw ctx 0x24)) rfl (pc := 0x2ef4) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 673 rfl fun s165 h165 => ?_
  refine h165.bin hc (op := .and) rfl (pc := 0x2ef5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (cw ctx 0x24) 0xffffffffffffffffffffffffffffffffffffffff) rfl 676 rfl fun s166 h166
      => ?_
  refine h166.dup hc 1 (v := (cw ctx 0x24)) rfl (pc := 0x2ef6) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 679 rfl fun s167 h167 => ?_
  refine h167.bin hc (op := .sub) rfl (pc := 0x2ef7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    ((cw ctx 0x24) - (U256.and (cw ctx 0x24) 0xffffffffffffffffffffffffffffffffffffffff)) rfl 682
      rfl fun s168 h168 => ?_
  exact k _ _ (by omega) (by omega) h168

/-- Steps 168 to 191 (pc `0x2ef8` to `0x2f1c`, 24 steps, 94 gas):
2 `MSTORE`, 2 `CALLDATALOAD`. -/
theorem hb7 {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (h168 : Sh W s [((cw ctx 0x24) - (U256.and (cw ctx 0x24)
      0xffffffffffffffffffffffffffffffffffffffff)), (cw ctx 0x24), 0xa0, 0x1488, 0xa0, 0x5a6bcfda]
      (mm3 ctx) G 682)
    (hg : 776 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [(U256.signextend 0x2 (cw ctx 0x64)), (cw ctx
      0x64), 0xa0, 0x1488, 0xa0, 0x5a6bcfda]
      (mm5 ctx) G' 776 → Reach ⟨0x2f1c, ctx, s'⟩ P) :
    Reach ⟨0x2ef8, ctx, s⟩ P := by
  have hc := R.code
  refine h168.push hc (pc := 0x2ef8) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 685 (by decide +kernel) rfl fun s169 h169 => ?_
  refine (h169.snd_eq F.c1Addr).jumpi_fall hc (pc := 0x2efb) (jumpAt_trie (by decide +kernel))
    (by omega) 695 rfl fun s170 h170 => ?_
  refine h170.push hc (pc := 0x2efc) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 698 (by decide +kernel) rfl fun s171 h171 => ?_
  refine h171.dup hc 2 (v := 0xa0) rfl (pc := 0x2efe) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 701 rfl fun s172 h172 => ?_
  refine h172.bin hc (op := .add) rfl (pc := 0x2eff) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xc0 (by decide +kernel) 704 rfl fun s173 h173 => ?_
  refine h173.mstore hc (pc := 0x2f00) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mm3_size ctx)]; decide +kernel) (by omega) 710
    rfl fun s174 h174m => ?_
  have h174 := h174m.mem_eq (m' := (mm4 ctx)) rfl
  refine h174.push hc (pc := 0x2f01) [0x44] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x44 713 (by decide +kernel) rfl fun s175 h175 => ?_
  refine h175.calldataload hc (pc := 0x2f03) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 716 rfl fun s176 h176r => ?_
  have h176 := h176r.top_eq (b := (cw ctx 0x44)) rfl
  refine h176.push hc (pc := 0x2f04) [0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffff 719 (by decide +kernel) rfl fun s177 h177 => ?_
  refine h177.dup hc 1 (v := (cw ctx 0x44)) rfl (pc := 0x2f08) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 722 rfl fun s178 h178 => ?_
  refine h178.bin hc (op := .and) rfl (pc := 0x2f09) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (cw ctx 0x44) 0xffffff) rfl 725 rfl fun s179 h179 => ?_
  refine h179.dup hc 1 (v := (cw ctx 0x44)) rfl (pc := 0x2f0a) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 728 rfl fun s180 h180 => ?_
  refine h180.bin hc (op := .sub) rfl (pc := 0x2f0b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    ((cw ctx 0x44) - (U256.and (cw ctx 0x44) 0xffffff)) rfl 731 rfl fun s181 h181 => ?_
  refine h181.push hc (pc := 0x2f0c) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 734 (by decide +kernel) rfl fun s182 h182 => ?_
  refine (h182.snd_eq F.feeWidth).jumpi_fall hc (pc := 0x2f0f) (jumpAt_trie (by decide +kernel))
    (by omega) 744 rfl fun s183 h183 => ?_
  refine h183.push hc (pc := 0x2f10) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 747 (by decide +kernel) rfl fun s184 h184 => ?_
  refine h184.dup hc 2 (v := 0xa0) rfl (pc := 0x2f12) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 750 rfl fun s185 h185 => ?_
  refine h185.bin hc (op := .add) rfl (pc := 0x2f13) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xe0 (by decide +kernel) 753 rfl fun s186 h186 => ?_
  refine h186.mstore hc (pc := 0x2f14) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mm4_size ctx)]; decide +kernel) (by omega) 759
    rfl fun s187 h187m => ?_
  have h187 := h187m.mem_eq (m' := (mm5 ctx)) rfl
  refine h187.push hc (pc := 0x2f15) [0x64] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x64 762 (by decide +kernel) rfl fun s188 h188 => ?_
  refine h188.calldataload hc (pc := 0x2f17) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 765 rfl fun s189 h189r => ?_
  have h189 := h189r.top_eq (b := (cw ctx 0x64)) rfl
  refine h189.dup hc 0 (v := (cw ctx 0x64)) rfl (pc := 0x2f18) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 768 rfl fun s190 h190 => ?_
  refine h190.push hc (pc := 0x2f19) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 771 (by decide +kernel) rfl fun s191 h191 => ?_
  refine h191.binLow hc (op := .signextend) rfl (pc := 0x2f1b) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (cw ctx 0x64)) rfl 776 rfl fun s192 h192 => ?_
  exact k _ _ (by omega) (by omega) h192

/-- Steps 192 to 215 (pc `0x2f1c` to `0x148b`, 24 steps, 95 gas):
2 `MSTORE`, `CALLDATALOAD`. -/
theorem hb8 {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (h192 : Sh W s [(U256.signextend 0x2 (cw ctx 0x64)), (cw ctx 0x64), 0xa0, 0x1488, 0xa0,
      0x5a6bcfda]
      (mm5 ctx) G 776)
    (hg : 871 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x80, 0xa0, 0x5a6bcfda]
      (mm7 ctx) G' 871 → Reach ⟨0x148b, ctx, s'⟩ P) :
    Reach ⟨0x2f1c, ctx, s⟩ P := by
  have hc := R.code
  refine h192.dup hc 1 (v := (cw ctx 0x64)) rfl (pc := 0x2f1c) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 779 rfl fun s193 h193 => ?_
  refine h193.bin hc (op := .sub) rfl (pc := 0x2f1d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    ((cw ctx 0x64) - (U256.signextend 0x2 (cw ctx 0x64))) rfl 782 rfl fun s194 h194 => ?_
  refine h194.push hc (pc := 0x2f1e) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 785 (by decide +kernel) rfl fun s195 h195 => ?_
  refine (h195.snd_eq F.spacingWidth).jumpi_fall hc (pc := 0x2f21)
    (jumpAt_trie (by decide +kernel)) (by omega) 795 rfl fun s196 h196 => ?_
  refine h196.push hc (pc := 0x2f22) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 798 (by decide +kernel) rfl fun s197 h197 => ?_
  refine h197.dup hc 2 (v := 0xa0) rfl (pc := 0x2f24) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 801 rfl fun s198 h198 => ?_
  refine h198.bin hc (op := .add) rfl (pc := 0x2f25) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x100 (by decide +kernel) 804 rfl fun s199 h199 => ?_
  refine h199.mstore hc (pc := 0x2f26) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mm5_size ctx)]; decide +kernel) (by omega) 810
    rfl fun s200 h200m => ?_
  have h200 := h200m.mem_eq (m' := (mm6 ctx)) rfl
  refine h200.push hc (pc := 0x2f27) [0x84] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x84 813 (by decide +kernel) rfl fun s201 h201 => ?_
  refine h201.calldataload hc (pc := 0x2f29) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 816 rfl fun s202 h202r => ?_
  have h202 := h202r.top_eq (b := (cw ctx 0x84)) rfl
  refine h202.swap hc 0 (S' := [0xa0, (cw ctx 0x84), 0x1488, 0xa0, 0x5a6bcfda]) rfl (pc := 0x2f2a)
    (nextAt_trie (by decide +kernel))
    (by omega) 819 rfl fun s203 h203 => ?_
  refine h203.push hc (pc := 0x2f2b) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff 822 (by decide +kernel) rfl fun s204 h204 => ?_
  refine h204.dup hc 2 (v := (cw ctx 0x84)) rfl (pc := 0x2f40) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 825 rfl fun s205 h205 => ?_
  refine h205.bin hc (op := .and) rfl (pc := 0x2f41) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (cw ctx 0x84) 0xffffffffffffffffffffffffffffffffffffffff) rfl 828 rfl fun s206 h206
      => ?_
  refine h206.dup hc 2 (v := (cw ctx 0x84)) rfl (pc := 0x2f42) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 831 rfl fun s207 h207 => ?_
  refine h207.bin hc (op := .sub) rfl (pc := 0x2f43) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    ((cw ctx 0x84) - (U256.and (cw ctx 0x84) 0xffffffffffffffffffffffffffffffffffffffff)) rfl 834
      rfl fun s208 h208 => ?_
  refine h208.push hc (pc := 0x2f44) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 837 (by decide +kernel) rfl fun s209 h209 => ?_
  refine (h209.snd_eq F.hooksAddr).jumpi_fall hc (pc := 0x2f47) (jumpAt_trie (by decide +kernel))
    (by omega) 847 rfl fun s210 h210 => ?_
  refine h210.push hc (pc := 0x2f48) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 850 (by decide +kernel) rfl fun s211 h211 => ?_
  refine h211.bin hc (op := .add) rfl (pc := 0x2f4a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x120 (by decide +kernel) 853 rfl fun s212 h212 => ?_
  refine h212.mstore hc (pc := 0x2f4b) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mm6_size ctx)]; decide +kernel) (by omega) 859
    rfl fun s213 h213m => ?_
  have h213 := h213m.mem_eq (m' := (mm7 ctx)) rfl
  refine h213.jump hc (pc := 0x2f4c) (jumpAt_trie (by decide +kernel)) jd1488 (by omega) 0x1488 867
    (by decide +kernel) rfl fun s214 h214 => ?_
  refine h214.jumpdest hc (pc := 0x1488) (jumpAt_trie (by decide +kernel)) (by omega) 868 rfl fun
    s215 h215 => ?_
  refine h215.push hc (pc := 0x1489) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 871 (by decide +kernel) rfl fun s216 h216 => ?_
  exact k _ _ (by omega) (by omega) h216

/-- Steps 216 to 239 (pc `0x148b` to `0x2dee`, 24 steps, 81 gas):
`CALLDATASIZE`, `MLOAD`. -/
theorem hb9 {s : Frame.State} {G : Nat} (R : Req ctx)
    (h216 : Sh W s [0x80, 0xa0, 0x5a6bcfda]
      (mm7 ctx) G 871)
    (hg : 952 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x0, 0x1c0, 0x14bf, 0xa0, 0x140, 0x5a6bcfda]
      (mm7 ctx) G' 952 → Reach ⟨0x2dee, ctx, s'⟩ P) :
    Reach ⟨0x148b, ctx, s⟩ P := by
  have hc := R.code
  refine h216.push hc (pc := 0x148b) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0x5c] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff5c 874 (by decide +kernel) rfl
      fun s217 h217 => ?_
  refine h217.calldatasize hc (pc := 0x14ac) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 876 rfl fun s218 h218r => ?_
  have h218 := h218r.top_eq R.sizeWord
  refine h218.bin hc (op := .add) rfl (pc := 0x14ad) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xc0 (by decide +kernel) 879 rfl fun s219 h219 => ?_
  refine h219.bin hc (op := .slt) rfl (pc := 0x14ae) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 882 rfl fun s220 h220 => ?_
  refine h220.push hc (pc := 0x14af) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 885 (by decide +kernel) rfl fun s221 h221 => ?_
  refine h221.jumpi_fall hc (pc := 0x14b2) (jumpAt_trie (by decide +kernel)) (by omega) 895 rfl fun
    s222 h222 => ?_
  refine h222.push hc (pc := 0x14b3) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 898 (by decide +kernel) rfl fun s223 h223 => ?_
  refine h223.mload hc (pc := 0x14b5) (nextAt_trie (by decide +kernel))
    (by rw [(mm7_size ctx)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x140 (mm7_w40 ctx) 901 rfl fun s224 h224 => ?_
  refine h224.swap hc 0 (S' := [0xa0, 0x140, 0x5a6bcfda]) rfl (pc := 0x14b6)
    (nextAt_trie (by decide +kernel))
    (by omega) 904 rfl fun s225 h225 => ?_
  refine h225.push hc (pc := 0x14b7) [0x14, 0xbf] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x14bf 907 (by decide +kernel) rfl fun s226 h226 => ?_
  refine h226.dup hc 2 (v := 0x140) rfl (pc := 0x14ba) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 910 rfl fun s227 h227 => ?_
  refine h227.push hc (pc := 0x14bb) [0x2d, 0xda] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2dda 913 (by decide +kernel) rfl fun s228 h228 => ?_
  refine h228.jump hc (pc := 0x14be) (jumpAt_trie (by decide +kernel)) jd2dda (by omega) 0x2dda 921
    (by decide +kernel) rfl fun s229 h229 => ?_
  refine h229.jumpdest hc (pc := 0x2dda) (jumpAt_trie (by decide +kernel)) (by omega) 922 rfl fun
    s230 h230 => ?_
  refine h230.push hc (pc := 0x2ddb) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 925 (by decide +kernel) rfl fun s231 h231 => ?_
  refine h231.dup hc 1 (v := 0x140) rfl (pc := 0x2ddd) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 928 rfl fun s232 h232 => ?_
  refine h232.bin hc (op := .add) rfl (pc := 0x2dde) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1c0 (by decide +kernel) 931 rfl fun s233 h233 => ?_
  refine h233.swap hc 0 (S' := [0x140, 0x1c0, 0x14bf, 0xa0, 0x140, 0x5a6bcfda]) rfl (pc := 0x2ddf)
    (nextAt_trie (by decide +kernel))
    (by omega) 934 rfl fun s234 h234 => ?_
  refine h234.dup hc 1 (v := 0x1c0) rfl (pc := 0x2de0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 937 rfl fun s235 h235 => ?_
  refine h235.bin hc (op := .lt) rfl (pc := 0x2de1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 940 rfl fun s236 h236 => ?_
  refine h236.push hc (pc := 0x2de2) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 943 (by decide +kernel) rfl fun s237 h237 => ?_
  refine h237.dup hc 2 (v := 0x1c0) rfl (pc := 0x2deb) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 946 rfl fun s238 h238 => ?_
  refine h238.bin hc (op := .gt) rfl (pc := 0x2dec) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 949 rfl fun s239 h239 => ?_
  refine h239.bin hc (op := .or) rfl (pc := 0x2ded) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 952 rfl fun s240 h240 => ?_
  exact k _ _ (by omega) (by omega) h240

end Blanc.Lift.UniswapV4.PoolManager.GasModify
