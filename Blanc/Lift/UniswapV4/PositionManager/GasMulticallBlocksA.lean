import Blanc.Lift.UniswapV4.PositionManager.GasMulticallKit

/-!
# The position manager's `multicall(bytes[])`: from the start to the first `DELEGATECALL`

Straight-line blocks of the two-call bundle's walk (`GasMulticallKit.lean`), each a chain of
`Sh` steps over the deployed bytes. Written by a script from an independent Python trace of the
bytes; the kernel checks every step.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.GasMulticall

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- Steps 0 to 23 (pc `0x0` to `0x3d`, 24 steps, 98 gas). -/
theorem wa0 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h0 : Sh W s []
      Memory.empty G 0)
    (hg : 98 ≤ G)
    (k : ∀ s', Sh W s' [0xac9650d8]
      mc1 G 98 → Reach ⟨0x3d, ctx, s'⟩ P) :
    Reach ⟨0x0, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h0.push hc (pc := 0x0) [0x80] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x80 3 (by decide +kernel) rfl fun s1 h1 => ?_
  refine h1.push hc (pc := 0x2) [0x40] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x40 6 (by decide +kernel) rfl fun s2 h2 => ?_
  refine h2.mstore hc (pc := 0x4) (nextAt_trie (by decide +kernel)) (k := 12)
    (by rw [mcE_size]; decide +kernel) (by omega) 18
    rfl fun s3 h3m => ?_
  have h3 := h3m.mem_eq (m' := mc1) rfl
  refine h3.push hc (pc := 0x5) [0x04] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x4 21 (by decide +kernel) rfl fun s4 h4 => ?_
  refine h4.calldatasize hc (pc := 0x7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 23 rfl fun s5 h5r => ?_
  have h5 := h5r.top_eq R.sizeWord
  refine h5.bin hc (op := .lt) rfl (pc := 0x8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 26 rfl fun s6 h6 => ?_
  refine h6.un hc (op := .iszero) rfl (pc := 0x9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 29 rfl fun s7 h7 => ?_
  refine h7.push hc (pc := 0xa) [0x00, 0x22] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x22 32 (by decide +kernel) rfl fun s8 h8 => ?_
  refine h8.jumpi_taken hc (pc := 0xd) (jumpAt_trie (by decide +kernel)) (by decide +kernel) jd22
    (by omega) 0x22 42
    (by decide +kernel) rfl fun s9 h9 => ?_
  refine h9.jumpdest hc (pc := 0x22) (jumpAt_trie (by decide +kernel)) (by omega) 43 rfl fun s10
    h10 => ?_
  refine h10.push0 hc (pc := 0x23) (by decide) (nextAt_trie (by decide +kernel)) hop.1 (by omega)
    (of_decide_eq_true rfl) 45 rfl fun s11 h11 => ?_
  refine h11.calldataload hc (pc := 0x24) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 48 rfl fun s12 h12r => ?_
  have h12 := h12r.top_eq R.w0
  refine h12.push hc (pc := 0x25) [0xe0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xe0 51 (by decide +kernel) rfl fun s13 h13 => ?_
  refine h13.shr hc (pc := 0x27) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl) 54 rfl fun s14 h14r => ?_
  have h14 := h14r.top_eq (b := 0xac9650d8) (by decide +kernel)
  refine h14.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x28) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 57 rfl fun s15 h15 => ?_
  refine h15.push hc (pc := 0x29) [0x2a, 0x3e, 0x3a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a3e3a 60 (by decide +kernel) rfl fun s16 h16 => ?_
  refine h16.bin hc (op := .eq) rfl (pc := 0x2d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 63 rfl fun s17 h17 => ?_
  refine h17.push hc (pc := 0x2e) [0x02, 0x90] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x290 66 (by decide +kernel) rfl fun s18 h18 => ?_
  refine h18.jumpi_fall hc (pc := 0x31) (jumpAt_trie (by decide +kernel)) (by omega) 76 rfl fun s19
    h19 => ?_
  refine h19.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x32) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 79 rfl fun s20 h20 => ?_
  refine h20.push hc (pc := 0x33) [0x01, 0xff, 0xc9, 0xa7] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x1ffc9a7 82 (by decide +kernel) rfl fun s21 h21 => ?_
  refine h21.bin hc (op := .eq) rfl (pc := 0x38) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 85 rfl fun s22 h22 => ?_
  refine h22.push hc (pc := 0x39) [0x02, 0x8b] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x28b 88 (by decide +kernel) rfl fun s23 h23 => ?_
  refine h23.jumpi_fall hc (pc := 0x3c) (jumpAt_trie (by decide +kernel)) (by omega) 98 rfl fun s24
    h24 => ?_
  exact k _ h24

/-- Steps 24 to 47 (pc `0x3d` to `0x73`, 24 steps, 100 gas). -/
theorem wa1 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h24 : Sh W s [0xac9650d8]
      mc1 G 98)
    (hg : 198 ≤ G)
    (k : ∀ s', Sh W s' [0x272, 0x0, 0xac9650d8]
      mc1 G 198 → Reach ⟨0x73, ctx, s'⟩ P) :
    Reach ⟨0x3d, ctx, s⟩ P := by
  have hc := R.code
  refine h24.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x3d) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 101 rfl fun s25 h25 => ?_
  refine h25.push hc (pc := 0x3e) [0x05, 0xc1, 0xee, 0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x5c1ee20 104 (by decide +kernel) rfl fun s26 h26 => ?_
  refine h26.bin hc (op := .eq) rfl (pc := 0x43) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 107 rfl fun s27 h27 => ?_
  refine h27.push hc (pc := 0x44) [0x02, 0x86] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x286 110 (by decide +kernel) rfl fun s28 h28 => ?_
  refine h28.jumpi_fall hc (pc := 0x47) (jumpAt_trie (by decide +kernel)) (by omega) 120 rfl fun
    s29 h29 => ?_
  refine h29.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x48) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 123 rfl fun s30 h30 => ?_
  refine h30.push hc (pc := 0x49) [0x06, 0xfd, 0xde, 0x03] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x6fdde03 126 (by decide +kernel) rfl fun s31 h31 => ?_
  refine h31.bin hc (op := .eq) rfl (pc := 0x4e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 129 rfl fun s32 h32 => ?_
  refine h32.push hc (pc := 0x4f) [0x02, 0x81] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x281 132 (by decide +kernel) rfl fun s33 h33 => ?_
  refine h33.jumpi_fall hc (pc := 0x52) (jumpAt_trie (by decide +kernel)) (by omega) 142 rfl fun
    s34 h34 => ?_
  refine h34.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x53) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 145 rfl fun s35 h35 => ?_
  refine h35.push hc (pc := 0x54) [0x08, 0x18, 0x12, 0xfc] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x81812fc 148 (by decide +kernel) rfl fun s36 h36 => ?_
  refine h36.bin hc (op := .eq) rfl (pc := 0x59) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 151 rfl fun s37 h37 => ?_
  refine h37.push hc (pc := 0x5a) [0x02, 0x7c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x27c 154 (by decide +kernel) rfl fun s38 h38 => ?_
  refine h38.jumpi_fall hc (pc := 0x5d) (jumpAt_trie (by decide +kernel)) (by omega) 164 rfl fun
    s39 h39 => ?_
  refine h39.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x5e) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 167 rfl fun s40 h40 => ?_
  refine h40.push hc (pc := 0x5f) [0x09, 0x5e, 0xa7, 0xb3] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x95ea7b3 170 (by decide +kernel) rfl fun s41 h41 => ?_
  refine h41.bin hc (op := .eq) rfl (pc := 0x64) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 173 rfl fun s42 h42 => ?_
  refine h42.push hc (pc := 0x65) [0x02, 0x77] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x277 176 (by decide +kernel) rfl fun s43 h43 => ?_
  refine h43.jumpi_fall hc (pc := 0x68) (jumpAt_trie (by decide +kernel)) (by omega) 186 rfl fun
    s44 h44 => ?_
  refine h44.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x69) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 189 rfl fun s45 h45 => ?_
  refine h45.push hc (pc := 0x6a) [0x0f, 0x57, 0x30, 0xf1] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xf5730f1 192 (by decide +kernel) rfl fun s46 h46 => ?_
  refine h46.bin hc (op := .eq) rfl (pc := 0x6f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 195 rfl fun s47 h47 => ?_
  refine h47.push hc (pc := 0x70) [0x02, 0x72] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x272 198 (by decide +kernel) rfl fun s48 h48 => ?_
  exact k _ h48

/-- Steps 48 to 71 (pc `0x73` to `0xa7`, 24 steps, 107 gas). -/
theorem wa2 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h48 : Sh W s [0x272, 0x0, 0xac9650d8]
      mc1 G 198)
    (hg : 305 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0xac9650d8]
      mc1 G 305 → Reach ⟨0xa7, ctx, s'⟩ P) :
    Reach ⟨0x73, ctx, s⟩ P := by
  have hc := R.code
  refine h48.jumpi_fall hc (pc := 0x73) (jumpAt_trie (by decide +kernel)) (by omega) 208 rfl fun
    s49 h49 => ?_
  refine h49.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x74) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 211 rfl fun s50 h50 => ?_
  refine h50.push hc (pc := 0x75) [0x12, 0x26, 0x1e, 0xe7] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x12261ee7 214 (by decide +kernel) rfl fun s51 h51 => ?_
  refine h51.bin hc (op := .eq) rfl (pc := 0x7a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 217 rfl fun s52 h52 => ?_
  refine h52.push hc (pc := 0x7b) [0x02, 0x6d] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x26d 220 (by decide +kernel) rfl fun s53 h53 => ?_
  refine h53.jumpi_fall hc (pc := 0x7e) (jumpAt_trie (by decide +kernel)) (by omega) 230 rfl fun
    s54 h54 => ?_
  refine h54.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x7f) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 233 rfl fun s55 h55 => ?_
  refine h55.push hc (pc := 0x80) [0x16, 0xa2, 0x41, 0x31] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x16a24131 236 (by decide +kernel) rfl fun s56 h56 => ?_
  refine h56.bin hc (op := .eq) rfl (pc := 0x85) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 239 rfl fun s57 h57 => ?_
  refine h57.push hc (pc := 0x86) [0x02, 0x68] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x268 242 (by decide +kernel) rfl fun s58 h58 => ?_
  refine h58.jumpi_fall hc (pc := 0x89) (jumpAt_trie (by decide +kernel)) (by omega) 252 rfl fun
    s59 h59 => ?_
  refine h59.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x8a) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 255 rfl fun s60 h60 => ?_
  refine h60.push hc (pc := 0x8b) [0x1e, 0xfe, 0xed, 0x33] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x1efeed33 258 (by decide +kernel) rfl fun s61 h61 => ?_
  refine h61.bin hc (op := .eq) rfl (pc := 0x90) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 261 rfl fun s62 h62 => ?_
  refine h62.push hc (pc := 0x91) [0x02, 0x63] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x263 264 (by decide +kernel) rfl fun s63 h63 => ?_
  refine h63.jumpi_fall hc (pc := 0x94) (jumpAt_trie (by decide +kernel)) (by omega) 274 rfl fun
    s64 h64 => ?_
  refine h64.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x95) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 277 rfl fun s65 h65 => ?_
  refine h65.push hc (pc := 0x96) [0x23, 0xb8, 0x72, 0xdd] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x23b872dd 280 (by decide +kernel) rfl fun s66 h66 => ?_
  refine h66.bin hc (op := .eq) rfl (pc := 0x9b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 283 rfl fun s67 h67 => ?_
  refine h67.push hc (pc := 0x9c) [0x02, 0x5e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x25e 286 (by decide +kernel) rfl fun s68 h68 => ?_
  refine h68.jumpi_fall hc (pc := 0x9f) (jumpAt_trie (by decide +kernel)) (by omega) 296 rfl fun
    s69 h69 => ?_
  refine h69.dup hc 0 (v := 0xac9650d8) rfl (pc := 0xa0) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 299 rfl fun s70 h70 => ?_
  refine h70.push hc (pc := 0xa1) [0x2b, 0x67, 0xb5, 0x70] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x2b67b570 302 (by decide +kernel) rfl fun s71 h71 => ?_
  refine h71.bin hc (op := .eq) rfl (pc := 0xa6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 305 rfl fun s72 h72 => ?_
  exact k _ h72

/-- Steps 72 to 95 (pc `0xa7` to `0xdd`, 24 steps, 107 gas). -/
theorem wa3 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h72 : Sh W s [0x0, 0xac9650d8]
      mc1 G 305)
    (hg : 412 ≤ G)
    (k : ∀ s', Sh W s' [0x4767565f, 0xac9650d8, 0xac9650d8]
      mc1 G 412 → Reach ⟨0xdd, ctx, s'⟩ P) :
    Reach ⟨0xa7, ctx, s⟩ P := by
  have hc := R.code
  refine h72.push hc (pc := 0xa7) [0x02, 0x59] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x259 308 (by decide +kernel) rfl fun s73 h73 => ?_
  refine h73.jumpi_fall hc (pc := 0xaa) (jumpAt_trie (by decide +kernel)) (by omega) 318 rfl fun
    s74 h74 => ?_
  refine h74.dup hc 0 (v := 0xac9650d8) rfl (pc := 0xab) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 321 rfl fun s75 h75 => ?_
  refine h75.push hc (pc := 0xac) [0x2b, 0x92, 0x61, 0xde] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x2b9261de 324 (by decide +kernel) rfl fun s76 h76 => ?_
  refine h76.bin hc (op := .eq) rfl (pc := 0xb1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 327 rfl fun s77 h77 => ?_
  refine h77.push hc (pc := 0xb2) [0x02, 0x54] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x254 330 (by decide +kernel) rfl fun s78 h78 => ?_
  refine h78.jumpi_fall hc (pc := 0xb5) (jumpAt_trie (by decide +kernel)) (by omega) 340 rfl fun
    s79 h79 => ?_
  refine h79.dup hc 0 (v := 0xac9650d8) rfl (pc := 0xb6) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 343 rfl fun s80 h80 => ?_
  refine h80.push hc (pc := 0xb7) [0x36, 0x44, 0xe5, 0x15] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x3644e515 346 (by decide +kernel) rfl fun s81 h81 => ?_
  refine h81.bin hc (op := .eq) rfl (pc := 0xbc) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 349 rfl fun s82 h82 => ?_
  refine h82.push hc (pc := 0xbd) [0x02, 0x4f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x24f 352 (by decide +kernel) rfl fun s83 h83 => ?_
  refine h83.jumpi_fall hc (pc := 0xc0) (jumpAt_trie (by decide +kernel)) (by omega) 362 rfl fun
    s84 h84 => ?_
  refine h84.dup hc 0 (v := 0xac9650d8) rfl (pc := 0xc1) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 365 rfl fun s85 h85 => ?_
  refine h85.push hc (pc := 0xc2) [0x3a, 0xea, 0x60, 0xf0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x3aea60f0 368 (by decide +kernel) rfl fun s86 h86 => ?_
  refine h86.bin hc (op := .eq) rfl (pc := 0xc7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 371 rfl fun s87 h87 => ?_
  refine h87.push hc (pc := 0xc8) [0x02, 0x4a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x24a 374 (by decide +kernel) rfl fun s88 h88 => ?_
  refine h88.jumpi_fall hc (pc := 0xcb) (jumpAt_trie (by decide +kernel)) (by omega) 384 rfl fun
    s89 h89 => ?_
  refine h89.dup hc 0 (v := 0xac9650d8) rfl (pc := 0xcc) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 387 rfl fun s90 h90 => ?_
  refine h90.push hc (pc := 0xcd) [0x42, 0x84, 0x2e, 0x0e] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x42842e0e 390 (by decide +kernel) rfl fun s91 h91 => ?_
  refine h91.bin hc (op := .eq) rfl (pc := 0xd2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 393 rfl fun s92 h92 => ?_
  refine h92.push hc (pc := 0xd3) [0x02, 0x45] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x245 396 (by decide +kernel) rfl fun s93 h93 => ?_
  refine h93.jumpi_fall hc (pc := 0xd6) (jumpAt_trie (by decide +kernel)) (by omega) 406 rfl fun
    s94 h94 => ?_
  refine h94.dup hc 0 (v := 0xac9650d8) rfl (pc := 0xd7) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 409 rfl fun s95 h95 => ?_
  refine h95.push hc (pc := 0xd8) [0x47, 0x67, 0x56, 0x5f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x4767565f 412 (by decide +kernel) rfl fun s96 h96 => ?_
  exact k _ h96

/-- Steps 96 to 119 (pc `0xdd` to `0x10f`, 24 steps, 107 gas). -/
theorem wa4 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h96 : Sh W s [0x4767565f, 0xac9650d8, 0xac9650d8]
      mc1 G 412)
    (hg : 519 ≤ G)
    (k : ∀ s', Sh W s' [0xac9650d8, 0xac9650d8]
      mc1 G 519 → Reach ⟨0x10f, ctx, s'⟩ P) :
    Reach ⟨0xdd, ctx, s⟩ P := by
  have hc := R.code
  refine h96.bin hc (op := .eq) rfl (pc := 0xdd) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 415 rfl fun s97 h97 => ?_
  refine h97.push hc (pc := 0xde) [0x02, 0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x240 418 (by decide +kernel) rfl fun s98 h98 => ?_
  refine h98.jumpi_fall hc (pc := 0xe1) (jumpAt_trie (by decide +kernel)) (by omega) 428 rfl fun
    s99 h99 => ?_
  refine h99.dup hc 0 (v := 0xac9650d8) rfl (pc := 0xe2) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 431 rfl fun s100 h100 => ?_
  refine h100.push hc (pc := 0xe3) [0x4a, 0xa4, 0xa4, 0xfc] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x4aa4a4fc 434 (by decide +kernel) rfl fun s101 h101 => ?_
  refine h101.bin hc (op := .eq) rfl (pc := 0xe8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 437 rfl fun s102 h102 => ?_
  refine h102.push hc (pc := 0xe9) [0x02, 0x3b] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x23b 440 (by decide +kernel) rfl fun s103 h103 => ?_
  refine h103.jumpi_fall hc (pc := 0xec) (jumpAt_trie (by decide +kernel)) (by omega) 450 rfl fun
    s104 h104 => ?_
  refine h104.dup hc 0 (v := 0xac9650d8) rfl (pc := 0xed) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 453 rfl fun s105 h105 => ?_
  refine h105.push hc (pc := 0xee) [0x4a, 0xfe, 0x39, 0x3c] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x4afe393c 456 (by decide +kernel) rfl fun s106 h106 => ?_
  refine h106.bin hc (op := .eq) rfl (pc := 0xf3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 459 rfl fun s107 h107 => ?_
  refine h107.push hc (pc := 0xf4) [0x02, 0x36] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x236 462 (by decide +kernel) rfl fun s108 h108 => ?_
  refine h108.jumpi_fall hc (pc := 0xf7) (jumpAt_trie (by decide +kernel)) (by omega) 472 rfl fun
    s109 h109 => ?_
  refine h109.dup hc 0 (v := 0xac9650d8) rfl (pc := 0xf8) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 475 rfl fun s110 h110 => ?_
  refine h110.push hc (pc := 0xf9) [0x50, 0x2e, 0x1a, 0x16] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x502e1a16 478 (by decide +kernel) rfl fun s111 h111 => ?_
  refine h111.bin hc (op := .eq) rfl (pc := 0xfe) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 481 rfl fun s112 h112 => ?_
  refine h112.push hc (pc := 0xff) [0x02, 0x31] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x231 484 (by decide +kernel) rfl fun s113 h113 => ?_
  refine h113.jumpi_fall hc (pc := 0x102) (jumpAt_trie (by decide +kernel)) (by omega) 494 rfl fun
    s114 h114 => ?_
  refine h114.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x103) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 497 rfl fun s115 h115 => ?_
  refine h115.push hc (pc := 0x104) [0x5a, 0x9d, 0x7a, 0x68] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x5a9d7a68 500 (by decide +kernel) rfl fun s116 h116 => ?_
  refine h116.bin hc (op := .eq) rfl (pc := 0x109) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 503 rfl fun s117 h117 => ?_
  refine h117.push hc (pc := 0x10a) [0x02, 0x2c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x22c 506 (by decide +kernel) rfl fun s118 h118 => ?_
  refine h118.jumpi_fall hc (pc := 0x10d) (jumpAt_trie (by decide +kernel)) (by omega) 516 rfl fun
    s119 h119 => ?_
  refine h119.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x10e) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 519 rfl fun s120 h120 => ?_
  exact k _ h120

/-- Steps 120 to 143 (pc `0x10f` to `0x145`, 24 steps, 107 gas). -/
theorem wa5 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h120 : Sh W s [0xac9650d8, 0xac9650d8]
      mc1 G 519)
    (hg : 626 ≤ G)
    (k : ∀ s', Sh W s' [0xac9650d8]
      mc1 G 626 → Reach ⟨0x145, ctx, s'⟩ P) :
    Reach ⟨0x10f, ctx, s⟩ P := by
  have hc := R.code
  refine h120.push hc (pc := 0x10f) [0x63, 0x52, 0x21, 0x1e] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x6352211e 522 (by decide +kernel) rfl fun s121 h121 => ?_
  refine h121.bin hc (op := .eq) rfl (pc := 0x114) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 525 rfl fun s122 h122 => ?_
  refine h122.push hc (pc := 0x115) [0x02, 0x27] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x227 528 (by decide +kernel) rfl fun s123 h123 => ?_
  refine h123.jumpi_fall hc (pc := 0x118) (jumpAt_trie (by decide +kernel)) (by omega) 538 rfl fun
    s124 h124 => ?_
  refine h124.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x119) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 541 rfl fun s125 h125 => ?_
  refine h125.push hc (pc := 0x11a) [0x70, 0xa0, 0x82, 0x31] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x70a08231 544 (by decide +kernel) rfl fun s126 h126 => ?_
  refine h126.bin hc (op := .eq) rfl (pc := 0x11f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 547 rfl fun s127 h127 => ?_
  refine h127.push hc (pc := 0x120) [0x02, 0x22] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x222 550 (by decide +kernel) rfl fun s128 h128 => ?_
  refine h128.jumpi_fall hc (pc := 0x123) (jumpAt_trie (by decide +kernel)) (by omega) 560 rfl fun
    s129 h129 => ?_
  refine h129.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x124) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 563 rfl fun s130 h130 => ?_
  refine h130.push hc (pc := 0x125) [0x75, 0x79, 0x4a, 0x3c] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x75794a3c 566 (by decide +kernel) rfl fun s131 h131 => ?_
  refine h131.bin hc (op := .eq) rfl (pc := 0x12a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 569 rfl fun s132 h132 => ?_
  refine h132.push hc (pc := 0x12b) [0x02, 0x1d] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x21d 572 (by decide +kernel) rfl fun s133 h133 => ?_
  refine h133.jumpi_fall hc (pc := 0x12e) (jumpAt_trie (by decide +kernel)) (by omega) 582 rfl fun
    s134 h134 => ?_
  refine h134.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x12f) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 585 rfl fun s135 h135 => ?_
  refine h135.push hc (pc := 0x130) [0x7b, 0xa0, 0x3a, 0xad] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x7ba03aad 588 (by decide +kernel) rfl fun s136 h136 => ?_
  refine h136.bin hc (op := .eq) rfl (pc := 0x135) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 591 rfl fun s137 h137 => ?_
  refine h137.push hc (pc := 0x136) [0x02, 0x18] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x218 594 (by decide +kernel) rfl fun s138 h138 => ?_
  refine h138.jumpi_fall hc (pc := 0x139) (jumpAt_trie (by decide +kernel)) (by omega) 604 rfl fun
    s139 h139 => ?_
  refine h139.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x13a) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 607 rfl fun s140 h140 => ?_
  refine h140.push hc (pc := 0x13b) [0x86, 0xb6, 0xbe, 0x7d] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x86b6be7d 610 (by decide +kernel) rfl fun s141 h141 => ?_
  refine h141.bin hc (op := .eq) rfl (pc := 0x140) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 613 rfl fun s142 h142 => ?_
  refine h142.push hc (pc := 0x141) [0x02, 0x13] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x213 616 (by decide +kernel) rfl fun s143 h143 => ?_
  refine h143.jumpi_fall hc (pc := 0x144) (jumpAt_trie (by decide +kernel)) (by omega) 626 rfl fun
    s144 h144 => ?_
  exact k _ h144

/-- Steps 144 to 167 (pc `0x145` to `0x17b`, 24 steps, 100 gas). -/
theorem wa6 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h144 : Sh W s [0xac9650d8]
      mc1 G 626)
    (hg : 726 ≤ G)
    (k : ∀ s', Sh W s' [0x1fa, 0x1, 0xac9650d8]
      mc1 G 726 → Reach ⟨0x17b, ctx, s'⟩ P) :
    Reach ⟨0x145, ctx, s⟩ P := by
  have hc := R.code
  refine h144.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x145) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 629 rfl fun s145 h145 => ?_
  refine h145.push hc (pc := 0x146) [0x89, 0x09, 0x7a, 0x6a] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x89097a6a 632 (by decide +kernel) rfl fun s146 h146 => ?_
  refine h146.bin hc (op := .eq) rfl (pc := 0x14b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 635 rfl fun s147 h147 => ?_
  refine h147.push hc (pc := 0x14c) [0x02, 0x0e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20e 638 (by decide +kernel) rfl fun s148 h148 => ?_
  refine h148.jumpi_fall hc (pc := 0x14f) (jumpAt_trie (by decide +kernel)) (by omega) 648 rfl fun
    s149 h149 => ?_
  refine h149.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x150) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 651 rfl fun s150 h150 => ?_
  refine h150.push hc (pc := 0x151) [0x91, 0xdd, 0x73, 0x46] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x91dd7346 654 (by decide +kernel) rfl fun s151 h151 => ?_
  refine h151.bin hc (op := .eq) rfl (pc := 0x156) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 657 rfl fun s152 h152 => ?_
  refine h152.push hc (pc := 0x157) [0x02, 0x09] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x209 660 (by decide +kernel) rfl fun s153 h153 => ?_
  refine h153.jumpi_fall hc (pc := 0x15a) (jumpAt_trie (by decide +kernel)) (by omega) 670 rfl fun
    s154 h154 => ?_
  refine h154.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x15b) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 673 rfl fun s155 h155 => ?_
  refine h155.push hc (pc := 0x15c) [0x95, 0xd8, 0x9b, 0x41] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x95d89b41 676 (by decide +kernel) rfl fun s156 h156 => ?_
  refine h156.bin hc (op := .eq) rfl (pc := 0x161) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 679 rfl fun s157 h157 => ?_
  refine h157.push hc (pc := 0x162) [0x02, 0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x204 682 (by decide +kernel) rfl fun s158 h158 => ?_
  refine h158.jumpi_fall hc (pc := 0x165) (jumpAt_trie (by decide +kernel)) (by omega) 692 rfl fun
    s159 h159 => ?_
  refine h159.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x166) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 695 rfl fun s160 h160 => ?_
  refine h160.push hc (pc := 0x167) [0xa2, 0x2c, 0xb4, 0x65] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xa22cb465 698 (by decide +kernel) rfl fun s161 h161 => ?_
  refine h161.bin hc (op := .eq) rfl (pc := 0x16c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 701 rfl fun s162 h162 => ?_
  refine h162.push hc (pc := 0x16d) [0x01, 0xff] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1ff 704 (by decide +kernel) rfl fun s163 h163 => ?_
  refine h163.jumpi_fall hc (pc := 0x170) (jumpAt_trie (by decide +kernel)) (by omega) 714 rfl fun
    s164 h164 => ?_
  refine h164.dup hc 0 (v := 0xac9650d8) rfl (pc := 0x171) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 717 rfl fun s165 h165 => ?_
  refine h165.push hc (pc := 0x172) [0xac, 0x96, 0x50, 0xd8] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xac9650d8 720 (by decide +kernel) rfl fun s166 h166 => ?_
  refine h166.bin hc (op := .eq) rfl (pc := 0x177) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 723 rfl fun s167 h167 => ?_
  refine h167.push hc (pc := 0x178) [0x01, 0xfa] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1fa 726 (by decide +kernel) rfl fun s168 h168 => ?_
  exact k _ h168

/-- Steps 168 to 191 (pc `0x17b` to `0x1b50`, 24 steps, 92 gas). -/
theorem wa7 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h168 : Sh W s [0x1fa, 0x1, 0xac9650d8]
      mc1 G 726)
    (hg : 818 ≤ G)
    (k : ∀ s', Sh W s' [0x20, 0x3c4, 0x1b57, 0xac9650d8]
      mc1 G 818 → Reach ⟨0x1b50, ctx, s'⟩ P) :
    Reach ⟨0x17b, ctx, s⟩ P := by
  have hc := R.code
  refine h168.jumpi_taken hc (pc := 0x17b) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd1fa (by omega) 0x1fa 736
    (by decide +kernel) rfl fun s169 h169 => ?_
  refine h169.jumpdest hc (pc := 0x1fa) (jumpAt_trie (by decide +kernel)) (by omega) 737 rfl fun
    s170 h170 => ?_
  refine h170.push hc (pc := 0x1fb) [0x1b, 0x2b] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1b2b 740 (by decide +kernel) rfl fun s171 h171 => ?_
  refine h171.jump hc (pc := 0x1fe) (jumpAt_trie (by decide +kernel)) jd1b2b (by omega) 0x1b2b 748
    (by decide +kernel) rfl fun s172 h172 => ?_
  refine h172.jumpdest hc (pc := 0x1b2b) (jumpAt_trie (by decide +kernel)) (by omega) 749 rfl fun
    s173 h173 => ?_
  refine h173.push hc (pc := 0x1b2c) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 752 (by decide +kernel) rfl fun s174 h174 => ?_
  refine h174.push hc (pc := 0x1b2e) [0x03] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3 755 (by decide +kernel) rfl fun s175 h175 => ?_
  refine h175.un hc (op := .not) rfl (pc := 0x1b30) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc (by decide +kernel) 758 rfl
      fun s176 h176 => ?_
  refine h176.calldatasize hc (pc := 0x1b31) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 760 rfl fun s177 h177r => ?_
  have h177 := h177r.top_eq R.sizeWord
  refine h177.bin hc (op := .add) rfl (pc := 0x1b32) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x3c0 (by decide +kernel) 763 rfl fun s178 h178 => ?_
  refine h178.bin hc (op := .slt) rfl (pc := 0x1b33) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 766 rfl fun s179 h179 => ?_
  refine h179.push hc (pc := 0x1b34) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 769 (by decide +kernel) rfl fun s180 h180 => ?_
  refine h180.jumpi_fall hc (pc := 0x1b37) (jumpAt_trie (by decide +kernel)) (by omega) 779 rfl fun
    s181 h181 => ?_
  refine h181.push hc (pc := 0x1b38) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 782 (by decide +kernel) rfl fun s182 h182 => ?_
  refine h182.calldataload hc (pc := 0x1b3a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 785 rfl fun s183 h183r => ?_
  have h183 := h183r.top_eq R.w4
  refine h183.push hc (pc := 0x1b3b) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 788 (by decide +kernel) rfl fun s184 h184 => ?_
  refine h184.dup hc 1 (v := 0x20) rfl (pc := 0x1b44) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 791 rfl fun s185 h185 => ?_
  refine h185.bin hc (op := .gt) rfl (pc := 0x1b45) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 794 rfl fun s186 h186 => ?_
  refine h186.push hc (pc := 0x1b46) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 797 (by decide +kernel) rfl fun s187 h187 => ?_
  refine h187.jumpi_fall hc (pc := 0x1b49) (jumpAt_trie (by decide +kernel)) (by omega) 807 rfl fun
    s188 h188 => ?_
  refine h188.push hc (pc := 0x1b4a) [0x1b, 0x57] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1b57 810 (by decide +kernel) rfl fun s189 h189 => ?_
  refine h189.swap hc 0 (S' := [0x20, 0x1b57, 0xac9650d8]) rfl (pc := 0x1b4d)
    (nextAt_trie (by decide +kernel))
    (by omega) 813 rfl fun s190 h190 => ?_
  refine h190.calldatasize hc (pc := 0x1b4e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 815 rfl fun s191 h191r => ?_
  have h191 := h191r.top_eq R.sizeWord
  refine h191.swap hc 0 (S' := [0x20, 0x3c4, 0x1b57, 0xac9650d8]) rfl (pc := 0x1b4f)
    (nextAt_trie (by decide +kernel))
    (by omega) 818 rfl fun s192 h192 => ?_
  exact k _ h192

/-- Steps 192 to 215 (pc `0x1b50` to `0x14c8`, 24 steps, 89 gas). -/
theorem wa8 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h192 : Sh W s [0x20, 0x3c4, 0x1b57, 0xac9650d8]
      mc1 G 818)
    (hg : 907 ≤ G)
    (k : ∀ s', Sh W s' [0x20, 0x20, 0x3c4, 0x1b57, 0x2, 0x24, 0xac9650d8]
      mc1 G 907 → Reach ⟨0x14c8, ctx, s'⟩ P) :
    Reach ⟨0x1b50, ctx, s⟩ P := by
  have hc := R.code
  refine h192.push hc (pc := 0x1b50) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 821 (by decide +kernel) rfl fun s193 h193 => ?_
  refine h193.bin hc (op := .add) rfl (pc := 0x1b52) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x24 (by decide +kernel) 824 rfl fun s194 h194 => ?_
  refine h194.push hc (pc := 0x1b53) [0x14, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x14a6 827 (by decide +kernel) rfl fun s195 h195 => ?_
  refine h195.jump hc (pc := 0x1b56) (jumpAt_trie (by decide +kernel)) jd14a6 (by omega) 0x14a6 835
    (by decide +kernel) rfl fun s196 h196 => ?_
  refine h196.jumpdest hc (pc := 0x14a6) (jumpAt_trie (by decide +kernel)) (by omega) 836 rfl fun
    s197 h197 => ?_
  refine h197.swap hc 1 (S' := [0x1b57, 0x3c4, 0x24, 0xac9650d8]) rfl (pc := 0x14a7)
    (nextAt_trie (by decide +kernel))
    (by omega) 839 rfl fun s198 h198 => ?_
  refine h198.dup hc 1 (v := 0x3c4) rfl (pc := 0x14a8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 842 rfl fun s199 h199 => ?_
  refine h199.push hc (pc := 0x14a9) [0x1f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f 845 (by decide +kernel) rfl fun s200 h200 => ?_
  refine h200.dup hc 4 (v := 0x24) rfl (pc := 0x14ab) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 848 rfl fun s201 h201 => ?_
  refine h201.bin hc (op := .add) rfl (pc := 0x14ac) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x43 (by decide +kernel) 851 rfl fun s202 h202 => ?_
  refine h202.bin hc (op := .slt) rfl (pc := 0x14ad) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 854 rfl fun s203 h203 => ?_
  refine h203.un hc (op := .iszero) rfl (pc := 0x14ae) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 857 rfl fun s204 h204 => ?_
  refine h204.push hc (pc := 0x14af) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 860 (by decide +kernel) rfl fun s205 h205 => ?_
  refine h205.jumpi_fall hc (pc := 0x14b2) (jumpAt_trie (by decide +kernel)) (by omega) 870 rfl fun
    s206 h206 => ?_
  refine h206.dup hc 2 (v := 0x24) rfl (pc := 0x14b3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 873 rfl fun s207 h207 => ?_
  refine h207.calldataload hc (pc := 0x14b4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 876 rfl fun s208 h208r => ?_
  have h208 := h208r.top_eq R.w24
  refine h208.swap hc 1 (S' := [0x3c4, 0x1b57, 0x2, 0x24, 0xac9650d8]) rfl (pc := 0x14b5)
    (nextAt_trie (by decide +kernel))
    (by omega) 879 rfl fun s209 h209 => ?_
  refine h209.push hc (pc := 0x14b6) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 882 (by decide +kernel) rfl fun s210 h210 => ?_
  refine h210.dup hc 3 (v := 0x2) rfl (pc := 0x14bf) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 885 rfl fun s211 h211 => ?_
  refine h211.bin hc (op := .gt) rfl (pc := 0x14c0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 888 rfl fun s212 h212 => ?_
  refine h212.push hc (pc := 0x14c1) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 891 (by decide +kernel) rfl fun s213 h213 => ?_
  refine h213.jumpi_fall hc (pc := 0x14c4) (jumpAt_trie (by decide +kernel)) (by omega) 901 rfl fun
    s214 h214 => ?_
  refine h214.push hc (pc := 0x14c5) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 904 (by decide +kernel) rfl fun s215 h215 => ?_
  refine h215.dup hc 0 (v := 0x20) rfl (pc := 0x14c7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 907 rfl fun s216 h216 => ?_
  exact k _ h216

/-- Steps 216 to 239 (pc `0x14c8` to `0x2757`, 24 steps, 92 gas). -/
theorem wa9 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h216 : Sh W s [0x20, 0x20, 0x3c4, 0x1b57, 0x2, 0x24, 0xac9650d8]
      mc1 G 907)
    (hg : 999 ≤ G)
    (k : ∀ s', Sh W s' [0x2, 0x1b61, 0x44, 0x2, 0xac9650d8]
      mc1 G 999 → Reach ⟨0x2757, ctx, s'⟩ P) :
    Reach ⟨0x14c8, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h216.dup hc 5 (v := 0x24) rfl (pc := 0x14c8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 910 rfl fun s217 h217 => ?_
  refine h217.bin hc (op := .add) rfl (pc := 0x14c9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x44 (by decide +kernel) 913 rfl fun s218 h218 => ?_
  refine h218.swap hc 4 (S' := [0x24, 0x20, 0x3c4, 0x1b57, 0x2, 0x44, 0xac9650d8]) rfl
    (pc := 0x14ca) (nextAt_trie (by decide +kernel))
    (by omega) 916 rfl fun s219 h219 => ?_
  refine h219.dup hc 4 (v := 0x2) rfl (pc := 0x14cb) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 919 rfl fun s220 h220 => ?_
  refine h220.push hc (pc := 0x14cc) [0x05] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x5 922 (by decide +kernel) rfl fun s221 h221 => ?_
  refine h221.shl hc (pc := 0x14ce) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x40 (by decide +kernel) 925 rfl fun s222 h222 => ?_
  refine h222.bin hc (op := .add) rfl (pc := 0x14cf) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x64 (by decide +kernel) 928 rfl fun s223 h223 => ?_
  refine h223.bin hc (op := .add) rfl (pc := 0x14d0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x84 (by decide +kernel) 931 rfl fun s224 h224 => ?_
  refine h224.bin hc (op := .gt) rfl (pc := 0x14d1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 934 rfl fun s225 h225 => ?_
  refine h225.push hc (pc := 0x14d2) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 937 (by decide +kernel) rfl fun s226 h226 => ?_
  refine h226.jumpi_fall hc (pc := 0x14d5) (jumpAt_trie (by decide +kernel)) (by omega) 947 rfl fun
    s227 h227 => ?_
  refine h227.jump hc (pc := 0x14d6) (jumpAt_trie (by decide +kernel)) jd1b57 (by omega) 0x1b57 955
    (by decide +kernel) rfl fun s228 h228 => ?_
  refine h228.jumpdest hc (pc := 0x1b57) (jumpAt_trie (by decide +kernel)) (by omega) 956 rfl fun
    s229 h229 => ?_
  refine h229.swap hc 0 (S' := [0x44, 0x2, 0xac9650d8]) rfl (pc := 0x1b58)
    (nextAt_trie (by decide +kernel))
    (by omega) 959 rfl fun s230 h230 => ?_
  refine h230.push hc (pc := 0x1b59) [0x1b, 0x61] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1b61 962 (by decide +kernel) rfl fun s231 h231 => ?_
  refine h231.dup hc 2 (v := 0x2) rfl (pc := 0x1b5c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 965 rfl fun s232 h232 => ?_
  refine h232.push hc (pc := 0x1b5d) [0x27, 0x47] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2747 968 (by decide +kernel) rfl fun s233 h233 => ?_
  refine h233.jump hc (pc := 0x1b60) (jumpAt_trie (by decide +kernel)) jd2747 (by omega) 0x2747 976
    (by decide +kernel) rfl fun s234 h234 => ?_
  refine h234.jumpdest hc (pc := 0x2747) (jumpAt_trie (by decide +kernel)) (by omega) 977 rfl fun
    s235 h235 => ?_
  refine h235.push hc (pc := 0x2748) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 980 (by decide +kernel) rfl fun s236 h236 => ?_
  refine h236.dup hc 1 (v := 0x2) rfl (pc := 0x2751) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 983 rfl fun s237 h237 => ?_
  refine h237.bin hc (op := .gt) rfl (pc := 0x2752) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 986 rfl fun s238 h238 => ?_
  refine h238.push hc (pc := 0x2753) [0x06, 0xa9] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x6a9 989 (by decide +kernel) rfl fun s239 h239 => ?_
  refine h239.jumpi_fall hc (pc := 0x2756) (jumpAt_trie (by decide +kernel)) (by omega) 999 rfl fun
    s240 h240 => ?_
  exact k _ h240

/-- Steps 240 to 263 (pc `0x2757` to `0x6d8`, 24 steps, 78 gas). -/
theorem wa10 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h240 : Sh W s [0x2, 0x1b61, 0x44, 0x2, 0xac9650d8]
      mc1 G 999)
    (hg : 1077 ≤ G)
    (k : ∀ s', Sh W s' [0xe0, 0x80, 0x1b6f, 0x2, 0x44, 0x80, 0xac9650d8]
      mc1 G 1077 → Reach ⟨0x6d8, ctx, s'⟩ P) :
    Reach ⟨0x2757, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h240.push hc (pc := 0x2757) [0x05] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x5 1002 (by decide +kernel) rfl fun s241 h241 => ?_
  refine h241.shl hc (pc := 0x2759) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x40 (by decide +kernel) 1005 rfl fun s242 h242 => ?_
  refine h242.push hc (pc := 0x275a) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 1008 (by decide +kernel) rfl fun s243 h243 => ?_
  refine h243.bin hc (op := .add) rfl (pc := 0x275c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x60 (by decide +kernel) 1011 rfl fun s244 h244 => ?_
  refine h244.swap hc 0 (S' := [0x1b61, 0x60, 0x44, 0x2, 0xac9650d8]) rfl (pc := 0x275d)
    (nextAt_trie (by decide +kernel))
    (by omega) 1014 rfl fun s245 h245 => ?_
  refine h245.jump hc (pc := 0x275e) (jumpAt_trie (by decide +kernel)) jd1b61 (by omega) 0x1b61
    1022 (by decide +kernel) rfl fun s246 h246 => ?_
  refine h246.jumpdest hc (pc := 0x1b61) (jumpAt_trie (by decide +kernel)) (by omega) 1023 rfl fun
    s247 h247 => ?_
  refine h247.swap hc 1 (S' := [0x2, 0x44, 0x60, 0xac9650d8]) rfl (pc := 0x1b62)
    (nextAt_trie (by decide +kernel))
    (by omega) 1026 rfl fun s248 h248 => ?_
  refine h248.push hc (pc := 0x1b63) [0x1b, 0x6f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1b6f 1029 (by decide +kernel) rfl fun s249 h249 => ?_
  refine h249.push hc (pc := 0x1b66) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 1032 (by decide +kernel) rfl fun s250 h250 => ?_
  refine h250.mload hc (pc := 0x1b68) (nextAt_trie (by decide +kernel))
    (by rw [mc1_size]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x80 mc1_w40 1035 rfl fun s251 h251 => ?_
  refine h251.swap hc 3 (S' := [0x60, 0x1b6f, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x1b69)
    (nextAt_trie (by decide +kernel))
    (by omega) 1038 rfl fun s252 h252 => ?_
  refine h252.dup hc 4 (v := 0x80) rfl (pc := 0x1b6a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1041 rfl fun s253 h253 => ?_
  refine h253.push hc (pc := 0x1b6b) [0x06, 0xae] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x6ae 1044 (by decide +kernel) rfl fun s254 h254 => ?_
  refine h254.jump hc (pc := 0x1b6e) (jumpAt_trie (by decide +kernel)) jd6ae (by omega) 0x6ae 1052
    (by decide +kernel) rfl fun s255 h255 => ?_
  refine h255.jumpdest hc (pc := 0x6ae) (jumpAt_trie (by decide +kernel)) (by omega) 1053 rfl fun
    s256 h256 => ?_
  refine h256.swap hc 0 (S' := [0x60, 0x80, 0x1b6f, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x6af)
    (nextAt_trie (by decide +kernel))
    (by omega) 1056 rfl fun s257 h257 => ?_
  refine h257.push hc (pc := 0x6b0) [0x1f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f 1059 (by decide +kernel) rfl fun s258 h258 => ?_
  refine h258.push hc (pc := 0x6b2) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 1062 (by decide +kernel) rfl
      fun s259 h259 => ?_
  refine h259.swap hc 1 (S' := [0x60, 0x1f,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x80, 0x1b6f, 0x2, 0x44,
    0x80, 0xac9650d8]) rfl (pc := 0x6d3) (nextAt_trie (by decide +kernel))
    (by omega) 1065 rfl fun s260 h260 => ?_
  refine h260.bin hc (op := .add) rfl (pc := 0x6d4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x7f (by decide +kernel) 1068 rfl fun s261 h261 => ?_
  refine h261.bin hc (op := .and) rfl (pc := 0x6d5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x60 (by decide +kernel) 1071 rfl fun s262 h262 => ?_
  refine h262.dup hc 1 (v := 0x80) rfl (pc := 0x6d6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1074 rfl fun s263 h263 => ?_
  refine h263.bin hc (op := .add) rfl (pc := 0x6d7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xe0 (by decide +kernel) 1077 rfl fun s264 h264 => ?_
  exact k _ h264

/-- Steps 264 to 287 (pc `0x6d8` to `0x2752`, 24 steps, 91 gas). -/
theorem wa11 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h264 : Sh W s [0xe0, 0x80, 0x1b6f, 0x2, 0x44, 0x80, 0xac9650d8]
      mc1 G 1077)
    (hg : 1168 ≤ G)
    (k : ∀ s', Sh W s' [0x2, 0xffffffffffffffff, 0x2, 0x1b9c,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x2, 0x44, 0x80,
      0xac9650d8]
      mc3 G 1168 → Reach ⟨0x2752, ctx, s'⟩ P) :
    Reach ⟨0x6d8, ctx, s⟩ P := by
  have hc := R.code
  refine h264.swap hc 0 (S' := [0x80, 0xe0, 0x1b6f, 0x2, 0x44, 0x80, 0xac9650d8]) rfl (pc := 0x6d8)
    (nextAt_trie (by decide +kernel))
    (by omega) 1080 rfl fun s265 h265 => ?_
  refine h265.dup hc 1 (v := 0xe0) rfl (pc := 0x6d9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1083 rfl fun s266 h266 => ?_
  refine h266.bin hc (op := .lt) rfl (pc := 0x6da) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1086 rfl fun s267 h267 => ?_
  refine h267.push hc (pc := 0x6db) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 1089 (by decide +kernel) rfl fun s268 h268 => ?_
  refine h268.dup hc 2 (v := 0xe0) rfl (pc := 0x6e4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1092 rfl fun s269 h269 => ?_
  refine h269.bin hc (op := .gt) rfl (pc := 0x6e5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1095 rfl fun s270 h270 => ?_
  refine h270.bin hc (op := .or) rfl (pc := 0x6e6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1098 rfl fun s271 h271 => ?_
  refine h271.push hc (pc := 0x6e7) [0x06, 0xa9] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x6a9 1101 (by decide +kernel) rfl fun s272 h272 => ?_
  refine h272.jumpi_fall hc (pc := 0x6ea) (jumpAt_trie (by decide +kernel)) (by omega) 1111 rfl fun
    s273 h273 => ?_
  refine h273.push hc (pc := 0x6eb) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 1114 (by decide +kernel) rfl fun s274 h274 => ?_
  refine h274.mstore hc (pc := 0x6ed) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [mc1_size]; decide +kernel) (by omega) 1117
    rfl fun s275 h275m => ?_
  have h275 := h275m.mem_eq (m' := mc2) rfl
  refine h275.jump hc (pc := 0x6ee) (jumpAt_trie (by decide +kernel)) jd1b6f (by omega) 0x1b6f 1125
    (by decide +kernel) rfl fun s276 h276 => ?_
  refine h276.jumpdest hc (pc := 0x1b6f) (jumpAt_trie (by decide +kernel)) (by omega) 1126 rfl fun
    s277 h277 => ?_
  refine h277.dup hc 0 (v := 0x2) rfl (pc := 0x1b70) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1129 rfl fun s278 h278 => ?_
  refine h278.dup hc 3 (v := 0x80) rfl (pc := 0x1b71) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1132 rfl fun s279 h279 => ?_
  refine h279.mstore hc (pc := 0x1b72) (nextAt_trie (by decide +kernel)) (k := 9)
    (by rw [mc2_size]; decide +kernel) (by omega) 1141
    rfl fun s280 h280m => ?_
  have h280 := h280m.mem_eq (m' := mc3) rfl
  refine h280.push hc (pc := 0x1b73) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 1144 (by decide +kernel) rfl
      fun s281 h281 => ?_
  refine h281.push hc (pc := 0x1b94) [0x1b, 0x9c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1b9c 1147 (by decide +kernel) rfl fun s282 h282 => ?_
  refine h282.dup hc 2 (v := 0x2) rfl (pc := 0x1b97) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1150 rfl fun s283 h283 => ?_
  refine h283.push hc (pc := 0x1b98) [0x27, 0x47] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2747 1153 (by decide +kernel) rfl fun s284 h284 => ?_
  refine h284.jump hc (pc := 0x1b9b) (jumpAt_trie (by decide +kernel)) jd2747 (by omega) 0x2747
    1161 (by decide +kernel) rfl fun s285 h285 => ?_
  refine h285.jumpdest hc (pc := 0x2747) (jumpAt_trie (by decide +kernel)) (by omega) 1162 rfl fun
    s286 h286 => ?_
  refine h286.push hc (pc := 0x2748) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 1165 (by decide +kernel) rfl fun s287 h287 => ?_
  refine h287.dup hc 1 (v := 0x2) rfl (pc := 0x2751) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1168 rfl fun s288 h288 => ?_
  exact k _ h288

/-- Steps 288 to 311 (pc `0x2752` to `0x1c1f`, 24 steps, 84 gas). -/
theorem wa12 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h288 : Sh W s [0x2, 0xffffffffffffffff, 0x2, 0x1b9c,
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x2, 0x44, 0x80,
      0xac9650d8]
      mc3 G 1168)
    (hg : 1252 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0x20, 0x60, 0x0, 0x20, 0x40, 0x2, 0x44, 0x80, 0xac9650d8]
      mc3 G 1252 → Reach ⟨0x1c1f, ctx, s'⟩ P) :
    Reach ⟨0x2752, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h288.bin hc (op := .gt) rfl (pc := 0x2752) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1171 rfl fun s289 h289 => ?_
  refine h289.push hc (pc := 0x2753) [0x06, 0xa9] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x6a9 1174 (by decide +kernel) rfl fun s290 h290 => ?_
  refine h290.jumpi_fall hc (pc := 0x2756) (jumpAt_trie (by decide +kernel)) (by omega) 1184 rfl
    fun s291 h291 => ?_
  refine h291.push hc (pc := 0x2757) [0x05] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x5 1187 (by decide +kernel) rfl fun s292 h292 => ?_
  refine h292.shl hc (pc := 0x2759) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x40 (by decide +kernel) 1190 rfl fun s293 h293 => ?_
  refine h293.push hc (pc := 0x275a) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 1193 (by decide +kernel) rfl fun s294 h294 => ?_
  refine h294.bin hc (op := .add) rfl (pc := 0x275c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x60 (by decide +kernel) 1196 rfl fun s295 h295 => ?_
  refine h295.swap hc 0 (S' := [0x1b9c, 0x60,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x2, 0x44, 0x80,
    0xac9650d8]) rfl (pc := 0x275d) (nextAt_trie (by decide +kernel))
    (by omega) 1199 rfl fun s296 h296 => ?_
  refine h296.jump hc (pc := 0x275e) (jumpAt_trie (by decide +kernel)) jd1b9c (by omega) 0x1b9c
    1207 (by decide +kernel) rfl fun s297 h297 => ?_
  refine h297.jumpdest hc (pc := 0x1b9c) (jumpAt_trie (by decide +kernel)) (by omega) 1208 rfl fun
    s298 h298 => ?_
  refine h298.bin hc (op := .add) rfl (pc := 0x1b9d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x40 (by decide +kernel) 1211 rfl fun s299 h299 => ?_
  refine h299.push0 hc (pc := 0x1b9e) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 1213 rfl fun s300 h300 => ?_
  refine h300.jumpdest hc (pc := 0x1b9f) (jumpAt_trie (by decide +kernel)) (by omega) 1214 rfl fun
    s301 h301 => ?_
  refine h301.dup hc 1 (v := 0x40) rfl (pc := 0x1ba0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1217 rfl fun s302 h302 => ?_
  refine h302.dup hc 1 (v := 0x0) rfl (pc := 0x1ba1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1220 rfl fun s303 h303 => ?_
  refine h303.bin hc (op := .lt) rfl (pc := 0x1ba2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 1223 rfl fun s304 h304 => ?_
  refine h304.push hc (pc := 0x1ba3) [0x1c, 0x17] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1c17 1226 (by decide +kernel) rfl fun s305 h305 => ?_
  refine h305.jumpi_taken hc (pc := 0x1ba6) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd1c17 (by omega) 0x1c17 1236
    (by decide +kernel) rfl fun s306 h306 => ?_
  refine h306.jumpdest hc (pc := 0x1c17) (jumpAt_trie (by decide +kernel)) (by omega) 1237 rfl fun
    s307 h307 => ?_
  refine h307.dup hc 0 (v := 0x0) rfl (pc := 0x1c18) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1240 rfl fun s308 h308 => ?_
  refine h308.push hc (pc := 0x1c19) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 1243 (by decide +kernel) rfl fun s309 h309 => ?_
  refine h309.push hc (pc := 0x1c1b) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 1246 (by decide +kernel) rfl fun s310 h310 => ?_
  refine h310.dup hc 0 (v := 0x20) rfl (pc := 0x1c1d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1249 rfl fun s311 h311 => ?_
  refine h311.swap hc 3 (S' := [0x0, 0x20, 0x60, 0x0, 0x20, 0x40, 0x2, 0x44, 0x80, 0xac9650d8]) rfl
    (pc := 0x1c1e) (nextAt_trie (by decide +kernel))
    (by omega) 1252 rfl fun s312 h312 => ?_
  exact k _ h312

/-- Steps 312 to 335 (pc `0x1c1f` to `0x1c24`, 24 steps, 86 gas). -/
theorem wa13 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h312 : Sh W s [0x0, 0x20, 0x60, 0x0, 0x20, 0x40, 0x2, 0x44, 0x80, 0xac9650d8]
      mc3 G 1252)
    (hg : 1338 ≤ G)
    (k : ∀ s', Sh W s' [0x40, 0x40, 0x2, 0x44, 0x80, 0xac9650d8]
      mc5 G 1338 → Reach ⟨0x1c24, ctx, s'⟩ P) :
    Reach ⟨0x1c1f, ctx, s⟩ P := by
  have hc := R.code
  refine h312.dup hc 8 (v := 0x80) rfl (pc := 0x1c1f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1255 rfl fun s313 h313 => ?_
  refine h313.bin hc (op := .add) rfl (pc := 0x1c20) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x80 (by decide +kernel) 1258 rfl fun s314 h314 => ?_
  refine h314.bin hc (op := .add) rfl (pc := 0x1c21) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa0 (by decide +kernel) 1261 rfl fun s315 h315 => ?_
  refine h315.mstore hc (pc := 0x1c22) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [mc3_size]; decide +kernel) (by omega) 1267
    rfl fun s316 h316m => ?_
  have h316 := h316m.mem_eq (m' := mc4) rfl
  refine h316.bin hc (op := .add) rfl (pc := 0x1c23) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x20 (by decide +kernel) 1270 rfl fun s317 h317 => ?_
  refine h317.push hc (pc := 0x1c24) [0x1b, 0x9f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1b9f 1273 (by decide +kernel) rfl fun s318 h318 => ?_
  refine h318.jump hc (pc := 0x1c27) (jumpAt_trie (by decide +kernel)) jd1b9f (by omega) 0x1b9f
    1281 (by decide +kernel) rfl fun s319 h319 => ?_
  refine h319.jumpdest hc (pc := 0x1b9f) (jumpAt_trie (by decide +kernel)) (by omega) 1282 rfl fun
    s320 h320 => ?_
  refine h320.dup hc 1 (v := 0x40) rfl (pc := 0x1ba0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1285 rfl fun s321 h321 => ?_
  refine h321.dup hc 1 (v := 0x20) rfl (pc := 0x1ba1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1288 rfl fun s322 h322 => ?_
  refine h322.bin hc (op := .lt) rfl (pc := 0x1ba2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 1291 rfl fun s323 h323 => ?_
  refine h323.push hc (pc := 0x1ba3) [0x1c, 0x17] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1c17 1294 (by decide +kernel) rfl fun s324 h324 => ?_
  refine h324.jumpi_taken hc (pc := 0x1ba6) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd1c17 (by omega) 0x1c17 1304
    (by decide +kernel) rfl fun s325 h325 => ?_
  refine h325.jumpdest hc (pc := 0x1c17) (jumpAt_trie (by decide +kernel)) (by omega) 1305 rfl fun
    s326 h326 => ?_
  refine h326.dup hc 0 (v := 0x20) rfl (pc := 0x1c18) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1308 rfl fun s327 h327 => ?_
  refine h327.push hc (pc := 0x1c19) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 1311 (by decide +kernel) rfl fun s328 h328 => ?_
  refine h328.push hc (pc := 0x1c1b) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 1314 (by decide +kernel) rfl fun s329 h329 => ?_
  refine h329.dup hc 0 (v := 0x20) rfl (pc := 0x1c1d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1317 rfl fun s330 h330 => ?_
  refine h330.swap hc 3 (S' := [0x20, 0x20, 0x60, 0x20, 0x20, 0x40, 0x2, 0x44, 0x80, 0xac9650d8])
    rfl (pc := 0x1c1e) (nextAt_trie (by decide +kernel))
    (by omega) 1320 rfl fun s331 h331 => ?_
  refine h331.dup hc 8 (v := 0x80) rfl (pc := 0x1c1f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1323 rfl fun s332 h332 => ?_
  refine h332.bin hc (op := .add) rfl (pc := 0x1c20) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa0 (by decide +kernel) 1326 rfl fun s333 h333 => ?_
  refine h333.bin hc (op := .add) rfl (pc := 0x1c21) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xc0 (by decide +kernel) 1329 rfl fun s334 h334 => ?_
  refine h334.mstore hc (pc := 0x1c22) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [mc4_size]; decide +kernel) (by omega) 1335
    rfl fun s335 h335m => ?_
  have h335 := h335m.mem_eq (m' := mc5) rfl
  refine h335.bin hc (op := .add) rfl (pc := 0x1c23) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x40 (by decide +kernel) 1338 rfl fun s336 h336 => ?_
  exact k _ h336

/-- Steps 336 to 359 (pc `0x1c24` to `0x1bc8`, 24 steps, 81 gas). -/
theorem wa14 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h336 : Sh W s [0x40, 0x40, 0x2, 0x44, 0x80, 0xac9650d8]
      mc5 G 1338)
    (hg : 1419 ≤ G)
    (k : ∀ s', Sh W s' [0x44, 0x2, 0x0, 0x1bcc, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80, 0xac9650d8]
      mc5 G 1419 → Reach ⟨0x1bc8, ctx, s'⟩ P) :
    Reach ⟨0x1c24, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h336.push hc (pc := 0x1c24) [0x1b, 0x9f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1b9f 1341 (by decide +kernel) rfl fun s337 h337 => ?_
  refine h337.jump hc (pc := 0x1c27) (jumpAt_trie (by decide +kernel)) jd1b9f (by omega) 0x1b9f
    1349 (by decide +kernel) rfl fun s338 h338 => ?_
  refine h338.jumpdest hc (pc := 0x1b9f) (jumpAt_trie (by decide +kernel)) (by omega) 1350 rfl fun
    s339 h339 => ?_
  refine h339.dup hc 1 (v := 0x40) rfl (pc := 0x1ba0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1353 rfl fun s340 h340 => ?_
  refine h340.dup hc 1 (v := 0x40) rfl (pc := 0x1ba1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1356 rfl fun s341 h341 => ?_
  refine h341.bin hc (op := .lt) rfl (pc := 0x1ba2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1359 rfl fun s342 h342 => ?_
  refine h342.push hc (pc := 0x1ba3) [0x1c, 0x17] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1c17 1362 (by decide +kernel) rfl fun s343 h343 => ?_
  refine h343.jumpi_fall hc (pc := 0x1ba6) (jumpAt_trie (by decide +kernel)) (by omega) 1372 rfl
    fun s344 h344 => ?_
  refine h344.pop hc (pc := 0x1ba7) (nextAt_trie (by decide +kernel)) (by omega) 1374 rfl fun s345
    h345 => ?_
  refine h345.pop hc (pc := 0x1ba8) (nextAt_trie (by decide +kernel)) (by omega) 1376 rfl fun s346
    h346 => ?_
  refine h346.push0 hc (pc := 0x1ba9) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 1378 rfl fun s347 h347 => ?_
  refine h347.jumpdest hc (pc := 0x1baa) (jumpAt_trie (by decide +kernel)) (by omega) 1379 rfl fun
    s348 h348 => ?_
  refine h348.dup hc 1 (v := 0x2) rfl (pc := 0x1bab) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1382 rfl fun s349 h349 => ?_
  refine h349.dup hc 1 (v := 0x0) rfl (pc := 0x1bac) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1385 rfl fun s350 h350 => ?_
  refine h350.bin hc (op := .lt) rfl (pc := 0x1bad) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 1388 rfl fun s351 h351 => ?_
  refine h351.push hc (pc := 0x1bae) [0x1b, 0xbf] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1bbf 1391 (by decide +kernel) rfl fun s352 h352 => ?_
  refine h352.jumpi_taken hc (pc := 0x1bb1) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd1bbf (by omega) 0x1bbf 1401
    (by decide +kernel) rfl fun s353 h353 => ?_
  refine h353.jumpdest hc (pc := 0x1bbf) (jumpAt_trie (by decide +kernel)) (by omega) 1402 rfl fun
    s354 h354 => ?_
  refine h354.push0 hc (pc := 0x1bc0) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 1404 rfl fun s355 h355 => ?_
  refine h355.dup hc 0 (v := 0x0) rfl (pc := 0x1bc1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1407 rfl fun s356 h356 => ?_
  refine h356.push hc (pc := 0x1bc2) [0x1b, 0xcc] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1bcc 1410 (by decide +kernel) rfl fun s357 h357 => ?_
  refine h357.dup hc 3 (v := 0x0) rfl (pc := 0x1bc5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1413 rfl fun s358 h358 => ?_
  refine h358.dup hc 5 (v := 0x2) rfl (pc := 0x1bc6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1416 rfl fun s359 h359 => ?_
  refine h359.dup hc 7 (v := 0x44) rfl (pc := 0x1bc7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1419 rfl fun s360 h360 => ?_
  exact k _ h360

/-- Steps 360 to 383 (pc `0x1bc8` to `0x27c5`, 24 steps, 81 gas). -/
theorem wa15 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h360 : Sh W s [0x44, 0x2, 0x0, 0x1bcc, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80, 0xac9650d8]
      mc5 G 1419)
    (hg : 1500 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0x44, 0x40, 0x1bcc, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80, 0xac9650d8]
      mc5 G 1500 → Reach ⟨0x27c5, ctx, s'⟩ P) :
    Reach ⟨0x1bc8, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h360.push hc (pc := 0x1bc8) [0x27, 0x8c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x278c 1422 (by decide +kernel) rfl fun s361 h361 => ?_
  refine h361.jump hc (pc := 0x1bcb) (jumpAt_trie (by decide +kernel)) jd278c (by omega) 0x278c
    1430 (by decide +kernel) rfl fun s362 h362 => ?_
  refine h362.jumpdest hc (pc := 0x278c) (jumpAt_trie (by decide +kernel)) (by omega) 1431 rfl fun
    s363 h363 => ?_
  refine h363.swap hc 1 (S' := [0x0, 0x2, 0x44, 0x1bcc, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80,
    0xac9650d8]) rfl (pc := 0x278d) (nextAt_trie (by decide +kernel))
    (by omega) 1434 rfl fun s364 h364 => ?_
  refine h364.swap hc 0 (S' := [0x2, 0x0, 0x44, 0x1bcc, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80,
    0xac9650d8]) rfl (pc := 0x278e) (nextAt_trie (by decide +kernel))
    (by omega) 1437 rfl fun s365 h365 => ?_
  refine h365.dup hc 1 (v := 0x0) rfl (pc := 0x278f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1440 rfl fun s366 h366 => ?_
  refine h366.bin hc (op := .lt) rfl (pc := 0x2790) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 1443 rfl fun s367 h367 => ?_
  refine h367.un hc (op := .iszero) rfl (pc := 0x2791) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1446 rfl fun s368 h368 => ?_
  refine h368.push hc (pc := 0x2792) [0x27, 0xec] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x27ec 1449 (by decide +kernel) rfl fun s369 h369 => ?_
  refine h369.jumpi_fall hc (pc := 0x2795) (jumpAt_trie (by decide +kernel)) (by omega) 1459 rfl
    fun s370 h370 => ?_
  refine h370.push hc (pc := 0x2796) [0x05] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x5 1462 (by decide +kernel) rfl fun s371 h371 => ?_
  refine h371.shl hc (pc := 0x2798) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1465 rfl fun s372 h372 => ?_
  refine h372.dup hc 1 (v := 0x44) rfl (pc := 0x2799) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1468 rfl fun s373 h373 => ?_
  refine h373.bin hc (op := .add) rfl (pc := 0x279a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x44 (by decide +kernel) 1471 rfl fun s374 h374 => ?_
  refine h374.calldataload hc (pc := 0x279b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1474 rfl fun s375 h375r => ?_
  have h375 := h375r.top_eq R.w44
  refine h375.swap hc 0 (S' := [0x44, 0x40, 0x1bcc, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80, 0xac9650d8])
    rfl (pc := 0x279c) (nextAt_trie (by decide +kernel))
    (by omega) 1477 rfl fun s376 h376 => ?_
  refine h376.push hc (pc := 0x279d) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xe1] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1 1480 (by decide +kernel) rfl
      fun s377 h377 => ?_
  refine h377.dup hc 1 (v := 0x44) rfl (pc := 0x27be) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1483 rfl fun s378 h378 => ?_
  refine h378.calldatasize hc (pc := 0x27bf) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1485 rfl fun s379 h379r => ?_
  have h379 := h379r.top_eq R.sizeWord
  refine h379.bin hc (op := .sub) rfl (pc := 0x27c0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x380 (by decide +kernel) 1488 rfl fun s380 h380 => ?_
  refine h380.bin hc (op := .add) rfl (pc := 0x27c1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x361 (by decide +kernel) 1491 rfl fun s381 h381 => ?_
  refine h381.dup hc 2 (v := 0x40) rfl (pc := 0x27c2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1494 rfl fun s382 h382 => ?_
  refine h382.bin hc (op := .slt) rfl (pc := 0x27c3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 1497 rfl fun s383 h383 => ?_
  refine h383.un hc (op := .iszero) rfl (pc := 0x27c4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1500 rfl fun s384 h384 => ?_
  exact k _ h384

/-- Steps 384 to 407 (pc `0x27c5` to `0x1bcc`, 24 steps, 97 gas). -/
theorem wa16 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h384 : Sh W s [0x0, 0x44, 0x40, 0x1bcc, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80, 0xac9650d8]
      mc5 G 1500)
    (hg : 1597 ≤ G)
    (k : ∀ s', Sh W s' [0x24, 0xa4, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80, 0xac9650d8]
      mc5 G 1597 → Reach ⟨0x1bcc, ctx, s'⟩ P) :
    Reach ⟨0x27c5, ctx, s⟩ P := by
  have hc := R.code
  refine h384.push hc (pc := 0x27c5) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 1503 (by decide +kernel) rfl fun s385 h385 => ?_
  refine h385.jumpi_fall hc (pc := 0x27c8) (jumpAt_trie (by decide +kernel)) (by omega) 1513 rfl
    fun s386 h386 => ?_
  refine h386.bin hc (op := .add) rfl (pc := 0x27c9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x84 (by decide +kernel) 1516 rfl fun s387 h387 => ?_
  refine h387.swap hc 0 (S' := [0x1bcc, 0x84, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80, 0xac9650d8]) rfl
    (pc := 0x27ca) (nextAt_trie (by decide +kernel))
    (by omega) 1519 rfl fun s388 h388 => ?_
  refine h388.dup hc 1 (v := 0x84) rfl (pc := 0x27cb) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1522 rfl fun s389 h389 => ?_
  refine h389.calldataload hc (pc := 0x27cc) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1525 rfl fun s390 h390r => ?_
  have h390 := h390r.top_eq R.w84
  refine h390.swap hc 1 (S' := [0x84, 0x1bcc, 0x24, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80, 0xac9650d8])
    rfl (pc := 0x27cd) (nextAt_trie (by decide +kernel))
    (by omega) 1528 rfl fun s391 h391 => ?_
  refine h391.push hc (pc := 0x27ce) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 1531 (by decide +kernel) rfl fun s392 h392 => ?_
  refine h392.dup hc 3 (v := 0x24) rfl (pc := 0x27d7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1534 rfl fun s393 h393 => ?_
  refine h393.bin hc (op := .gt) rfl (pc := 0x27d8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1537 rfl fun s394 h394 => ?_
  refine h394.push hc (pc := 0x27d9) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 1540 (by decide +kernel) rfl fun s395 h395 => ?_
  refine h395.jumpi_fall hc (pc := 0x27dc) (jumpAt_trie (by decide +kernel)) (by omega) 1550 rfl
    fun s396 h396 => ?_
  refine h396.push hc (pc := 0x27dd) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 1553 (by decide +kernel) rfl fun s397 h397 => ?_
  refine h397.bin hc (op := .add) rfl (pc := 0x27df) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa4 (by decide +kernel) 1556 rfl fun s398 h398 => ?_
  refine h398.dup hc 2 (v := 0x24) rfl (pc := 0x27e0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1559 rfl fun s399 h399 => ?_
  refine h399.calldatasize hc (pc := 0x27e1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1561 rfl fun s400 h400r => ?_
  have h400 := h400r.top_eq R.sizeWord
  refine h400.bin hc (op := .sub) rfl (pc := 0x27e2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x3a0 (by decide +kernel) 1564 rfl fun s401 h401 => ?_
  refine h401.dup hc 1 (v := 0xa4) rfl (pc := 0x27e3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1567 rfl fun s402 h402 => ?_
  refine h402.bin hc (op := .sgt) rfl (pc := 0x27e4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1570 rfl fun s403 h403 => ?_
  refine h403.push hc (pc := 0x27e5) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 1573 (by decide +kernel) rfl fun s404 h404 => ?_
  refine h404.jumpi_fall hc (pc := 0x27e8) (jumpAt_trie (by decide +kernel)) (by omega) 1583 rfl
    fun s405 h405 => ?_
  refine h405.swap hc 1 (S' := [0x24, 0x1bcc, 0xa4, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80, 0xac9650d8])
    rfl (pc := 0x27e9) (nextAt_trie (by decide +kernel))
    (by omega) 1586 rfl fun s406 h406 => ?_
  refine h406.swap hc 0 (S' := [0x1bcc, 0x24, 0xa4, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80, 0xac9650d8])
    rfl (pc := 0x27ea) (nextAt_trie (by decide +kernel))
    (by omega) 1589 rfl fun s407 h407 => ?_
  refine h407.jump hc (pc := 0x27eb) (jumpAt_trie (by decide +kernel)) jd1bcc (by omega) 0x1bcc
    1597 (by decide +kernel) rfl fun s408 h408 => ?_
  exact k _ h408

/-- Steps 408 to 431 (pc `0x1bcc` to `0x1bdc`, 24 steps, 92 gas). -/
theorem wa17 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h408 : Sh W s [0x24, 0xa4, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80, 0xac9650d8]
      mc5 G 1597)
    (hg : 1689 ≤ G)
    (k : ∀ s', Sh W s' [0x104, 0xe0, 0xe0, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc7 ctx.calldata) G 1689 → Reach ⟨0x1bdc, ctx, s'⟩ P) :
    Reach ⟨0x1bcc, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h408.jumpdest hc (pc := 0x1bcc) (jumpAt_trie (by decide +kernel)) (by omega) 1598 rfl fun
    s409 h409 => ?_
  refine h409.swap hc 0 (S' := [0xa4, 0x24, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80, 0xac9650d8]) rfl
    (pc := 0x1bcd) (nextAt_trie (by decide +kernel))
    (by omega) 1601 rfl fun s410 h410 => ?_
  refine h410.push hc (pc := 0x1bce) [0x1b, 0xdc] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1bdc 1604 (by decide +kernel) rfl fun s411 h411 => ?_
  refine h411.push hc (pc := 0x1bd1) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 1607 (by decide +kernel) rfl fun s412 h412 => ?_
  refine h412.mload hc (pc := 0x1bd3) (nextAt_trie (by decide +kernel))
    (by rw [mc5_size]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0xe0 mc5_w40 1610 rfl fun s413 h413 => ?_
  refine h413.dup hc 0 (v := 0xe0) rfl (pc := 0x1bd4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1613 rfl fun s414 h414 => ?_
  refine h414.swap hc 3 (S' := [0x24, 0xe0, 0x1bdc, 0xa4, 0xe0, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80,
    0xac9650d8]) rfl (pc := 0x1bd5) (nextAt_trie (by decide +kernel))
    (by omega) 1616 rfl fun s415 h415 => ?_
  refine h415.dup hc 1 (v := 0xe0) rfl (pc := 0x1bd6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1619 rfl fun s416 h416 => ?_
  refine h416.swap hc 3 (S' := [0xa4, 0x24, 0xe0, 0x1bdc, 0xe0, 0xe0, 0x0, 0x0, 0x0, 0x2, 0x44,
    0x80, 0xac9650d8]) rfl (pc := 0x1bd7) (nextAt_trie (by decide +kernel))
    (by omega) 1622 rfl fun s417 h417 => ?_
  refine h417.push hc (pc := 0x1bd8) [0x27, 0xf1] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x27f1 1625 (by decide +kernel) rfl fun s418 h418 => ?_
  refine h418.jump hc (pc := 0x1bdb) (jumpAt_trie (by decide +kernel)) jd27f1 (by omega) 0x27f1
    1633 (by decide +kernel) rfl fun s419 h419 => ?_
  refine h419.jumpdest hc (pc := 0x27f1) (jumpAt_trie (by decide +kernel)) (by omega) 1634 rfl fun
    s420 h420 => ?_
  refine h420.swap hc 0 (S' := [0x24, 0xa4, 0xe0, 0x1bdc, 0xe0, 0xe0, 0x0, 0x0, 0x0, 0x2, 0x44,
    0x80, 0xac9650d8]) rfl (pc := 0x27f2) (nextAt_trie (by decide +kernel))
    (by omega) 1637 rfl fun s421 h421 => ?_
  refine h421.dup hc 0 (v := 0x24) rfl (pc := 0x27f3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1640 rfl fun s422 h422 => ?_
  refine h422.swap hc 2 (S' := [0xe0, 0x24, 0xa4, 0x24, 0x1bdc, 0xe0, 0xe0, 0x0, 0x0, 0x0, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x27f4) (nextAt_trie (by decide +kernel))
    (by omega) 1643 rfl fun s423 h423 => ?_
  refine h423.swap hc 1 (S' := [0xa4, 0x24, 0xe0, 0x24, 0x1bdc, 0xe0, 0xe0, 0x0, 0x0, 0x0, 0x2,
    0x44, 0x80, 0xac9650d8]) rfl (pc := 0x27f5) (nextAt_trie (by decide +kernel))
    (by omega) 1646 rfl fun s424 h424 => ?_
  refine h424.dup hc 2 (v := 0xe0) rfl (pc := 0x27f6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1649 rfl fun s425 h425 => ?_
  refine h425.calldatacopy hc (pc := 0x27f7) (nextAt_trie (by decide +kernel)) (k := 15)
    (by rw [mc5_size]; decide +kernel) (by omega) 1664
    rfl fun s426 h426m => ?_
  have h426 := h426m.mem_eq (m' := (mc6 ctx.calldata)) rfl
  refine h426.bin hc (op := .add) rfl (pc := 0x27f8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x104 (by decide +kernel) 1667 rfl fun s427 h427 => ?_
  refine h427.push0 hc (pc := 0x27f9) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 1669 rfl fun s428 h428 => ?_
  refine h428.dup hc 1 (v := 0x104) rfl (pc := 0x27fa) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1672 rfl fun s429 h429 => ?_
  refine h429.mstore hc (pc := 0x27fb) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(mc6_size ctx.calldata)]; decide +kernel) (by omega) 1678
    rfl fun s430 h430m => ?_
  have h430 := h430m.mem_eq (m' := (mc7 ctx.calldata)) rfl
  refine h430.swap hc 0 (S' := [0x1bdc, 0x104, 0xe0, 0xe0, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80,
    0xac9650d8]) rfl (pc := 0x27fc) (nextAt_trie (by decide +kernel))
    (by omega) 1681 rfl fun s431 h431 => ?_
  refine h431.jump hc (pc := 0x27fd) (jumpAt_trie (by decide +kernel)) jd1bdc (by omega) 0x1bdc
    1689 (by decide +kernel) rfl fun s432 h432 => ?_
  exact k _ h432

/-- Steps 432 to 436 (pc `0x1bdc` to `0x1be1`, 5 steps, 11 gas). -/
theorem wa18 {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h432 : Sh W s [0x104, 0xe0, 0xe0, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc7 ctx.calldata) G 1689)
    (hg : 1700 ≤ G)
    (k : ∀ s', Sh W s' [(G - 1700).toU256, 0xbd216513d74c8cf14cf4747e6aaa6420ff64ee9e, 0xe0, 0x24,
      0x0, 0x0, 0x0, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc7 ctx.calldata) G 1700 → Reach ⟨0x1be1, ctx, s'⟩ P) :
    Reach ⟨0x1bdc, ctx, s⟩ P := by
  have hc := R.code
  refine h432.jumpdest hc (pc := 0x1bdc) (jumpAt_trie (by decide +kernel)) (by omega) 1690 rfl fun
    s433 h433 => ?_
  refine h433.bin hc (op := .sub) rfl (pc := 0x1bdd) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x24 (by decide +kernel) 1693 rfl fun s434 h434 => ?_
  refine h434.swap hc 0 (S' := [0xe0, 0x24, 0x0, 0x0, 0x0, 0x2, 0x44, 0x80, 0xac9650d8]) rfl
    (pc := 0x1bde) (nextAt_trie (by decide +kernel))
    (by omega) 1696 rfl fun s435 h435 => ?_
  refine h435.address hc (pc := 0x1bdf) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1698 rfl fun s436 h436r => ?_
  have h436 := h436r.top_eq R.selfWord
  refine h436.gasop hc (pc := 0x1be0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1700 rfl fun s437 h437 => ?_
  exact k _ h437

/-- From the frame's start to the first `DELEGATECALL` (steps 0 to 436, pc `0x0` to `0x1be1`, 1700
  gas). -/
theorem wa_walk {s : Frame.State} {G : Nat} (R : MReq ctx)
    (h : Sh W s []
      Memory.empty G 0)
    (hg : 1700 ≤ G)
    (k : ∀ s', Sh W s' [(G - 1700).toU256, 0xbd216513d74c8cf14cf4747e6aaa6420ff64ee9e, 0xe0, 0x24,
      0x0, 0x0, 0x0, 0x2, 0x44, 0x80, 0xac9650d8]
      (mc7 ctx.calldata) G 1700 → Reach ⟨0x1be1, ctx, s'⟩ P) :
    Reach ⟨0x0, ctx, s⟩ P := by
  refine wa0 R h (by omega) fun s1 h1 => ?_
  refine wa1 R h1 (by omega) fun s2 h2 => ?_
  refine wa2 R h2 (by omega) fun s3 h3 => ?_
  refine wa3 R h3 (by omega) fun s4 h4 => ?_
  refine wa4 R h4 (by omega) fun s5 h5 => ?_
  refine wa5 R h5 (by omega) fun s6 h6 => ?_
  refine wa6 R h6 (by omega) fun s7 h7 => ?_
  refine wa7 R h7 (by omega) fun s8 h8 => ?_
  refine wa8 R h8 (by omega) fun s9 h9 => ?_
  refine wa9 R h9 (by omega) fun s10 h10 => ?_
  refine wa10 R h10 (by omega) fun s11 h11 => ?_
  refine wa11 R h11 (by omega) fun s12 h12 => ?_
  refine wa12 R h12 (by omega) fun s13 h13 => ?_
  refine wa13 R h13 (by omega) fun s14 h14 => ?_
  refine wa14 R h14 (by omega) fun s15 h15 => ?_
  refine wa15 R h15 (by omega) fun s16 h16 => ?_
  refine wa16 R h16 (by omega) fun s17 h17 => ?_
  refine wa17 R h17 (by omega) fun s18 h18 => ?_
  refine wa18 R h18 (by omega) fun s19 h19 => ?_
  exact k _ h19

end Blanc.Lift.UniswapV4.PositionManager.GasMulticall
