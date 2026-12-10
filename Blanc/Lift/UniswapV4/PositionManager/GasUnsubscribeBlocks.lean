import Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribeKit

/-!
# The position manager's `unsubscribe(uint256)`: the straight-line blocks of its walk

Each block carries the walk's state `Sh` over a run of instructions with no call, no state
write and no unpinned branch, from the hit of the dispatcher (pc `0x17c`) to the `LOG3` at
`0x31f6`. The blocks were written by a script from an independent Python trace of the bytes; the
kernel checks each. The calls, the writes and the branches on outside state are in
`GasUnsubscribe.lean`.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie managerWord)
open Blanc.Lift.UniswapV4.PositionManager.GasCallback (scratch_hash)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World} {v : Vals}

/-- Steps 0 to 23 (pc `0x17c` to `0x2f9d`, 24 steps, 89 gas): `CALLDATASIZE`, `CALLDATALOAD`. -/
theorem hd0 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h0 : Sh W s [0xad0b27fb]
      GasEntry.mem0 G 736)
    (hg : 825 ≤ G)
    (k : ∀ s', Sh W s' [managerWord, 0x1c60, v.t, 0xad0b27fb]
      GasEntry.mem0 G 825 → Reach ⟨0x2f9d, ctx, s'⟩ P) :
    Reach ⟨0x17c, ctx, s⟩ P := by
  have hc := R.code
  refine h0.dup hc 0 (v := 0xad0b27fb) rfl (pc := 0x17c) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 739 rfl fun s1 h1 => ?_
  refine h1.push hc (pc := 0x17d) [0xad, 0x0b, 0x27, 0xfb] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xad0b27fb 742 (by decide +kernel) rfl fun s2 h2 => ?_
  refine h2.bin hc (op := .eq) rfl (pc := 0x182) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 745 rfl fun s3 h3 => ?_
  refine h3.push hc (pc := 0x183) [0x01, 0xf5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f5 748 (by decide +kernel) rfl fun s4 h4 => ?_
  refine h4.jumpi_taken hc (pc := 0x186) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd1f5 (by omega) 0x1f5 758
    (by decide +kernel) rfl fun s5 h5 => ?_
  refine h5.jumpdest hc (pc := 0x1f5) (jumpAt_trie (by decide +kernel)) (by omega) 759 rfl fun s6
    h6 => ?_
  refine h6.push hc (pc := 0x1f6) [0x1c, 0x28] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1c28 762 (by decide +kernel) rfl fun s7 h7 => ?_
  refine h7.jump hc (pc := 0x1f9) (jumpAt_trie (by decide +kernel)) jd1c28 (by omega) 0x1c28 770
    (by decide +kernel) rfl fun s8 h8 => ?_
  refine h8.jumpdest hc (pc := 0x1c28) (jumpAt_trie (by decide +kernel)) (by omega) 771 rfl fun s9
    h9 => ?_
  refine h9.push hc (pc := 0x1c29) [0x20] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x20 774 (by decide +kernel) rfl fun s10 h10 => ?_
  refine h10.push hc (pc := 0x1c2b) [0x03] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3 777 (by decide +kernel) rfl fun s11 h11 => ?_
  refine h11.un hc (op := .not) rfl (pc := 0x1c2d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc (by decide +kernel) 780 rfl
      fun s12 h12 => ?_
  refine h12.calldatasize hc (pc := 0x1c2e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 782 rfl fun s13 h13r => ?_
  have h13 := h13r.top_eq R.sizeWord
  refine h13.bin hc (op := .add) rfl (pc := 0x1c2f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x20 (by decide +kernel) 785 rfl fun s14 h14 => ?_
  refine h14.bin hc (op := .slt) rfl (pc := 0x1c30) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 788 rfl fun s15 h15 => ?_
  refine h15.push hc (pc := 0x1c31) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 791 (by decide +kernel) rfl fun s16 h16 => ?_
  refine h16.jumpi_fall hc (pc := 0x1c34) (jumpAt_trie (by decide +kernel)) (by omega) 801 rfl fun
    s17 h17 => ?_
  refine h17.push hc (pc := 0x1c35) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 804 (by decide +kernel) rfl fun s18 h18 => ?_
  refine h18.calldataload hc (pc := 0x1c37) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 807 rfl fun s19 h19r => ?_
  have h19 := h19r.top_eq R.w4
  refine h19.push hc (pc := 0x1c38) [0x1c, 0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1c60 810 (by decide +kernel) rfl fun s20 h20 => ?_
  refine h20.push hc (pc := 0x1c3b) [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x44, 0x4c, 0x5d, 0xc7, 0x5c, 0xb3, 0x58, 0x38,
    0x0d, 0x2e, 0x3d, 0xe0, 0x8a, 0x90] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    managerWord 813 (by decide +kernel) rfl fun s21 h21 => ?_
  refine h21.push hc (pc := 0x1c5c) [0x2f, 0x9c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2f9c 816 (by decide +kernel) rfl fun s22 h22 => ?_
  refine h22.jump hc (pc := 0x1c5f) (jumpAt_trie (by decide +kernel)) jd2f9c (by omega) 0x2f9c 824
    (by decide +kernel) rfl fun s23 h23 => ?_
  refine h23.jumpdest hc (pc := 0x2f9c) (jumpAt_trie (by decide +kernel)) (by omega) 825 rfl fun
    s24 h24 => ?_
  exact k _ h24

/-- Steps 24 to 47 (pc `0x2f9d` to `0x2ffc`, 24 steps, 80 gas): `MLOAD`, 2 `MSTORE`, `GAS`. -/
theorem hd1 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h24 : Sh W s [managerWord, 0x1c60, v.t, 0xad0b27fb]
      GasEntry.mem0 G 825)
    (hg : 905 ≤ G)
    (k : ∀ s', Sh W s' [(G - 905).toU256, managerWord, 0x80, 0x24, 0x80, 0x20, 0x80, 0x1c60, v.t,
      0xad0b27fb]
      um2 G 905 → Reach ⟨0x2ffc, ctx, s'⟩ P) :
    Reach ⟨0x2f9d, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h24.push hc (pc := 0x2f9d) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 828 (by decide +kernel) rfl fun s25 h25 => ?_
  refine h25.push hc (pc := 0x2f9f) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 831 (by decide +kernel) rfl fun s26 h26 => ?_
  refine h26.push hc (pc := 0x2fa1) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 834 (by decide +kernel) rfl fun s27 h27 => ?_
  refine h27.push hc (pc := 0x2fa3) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 837 (by decide +kernel) rfl fun s28 h28 => ?_
  refine h28.shl hc (pc := 0x2fa5) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 840 rfl fun s29 h29 => ?_
  refine h29.bin hc (op := .sub) rfl (pc := 0x2fa6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 843 rfl fun s30 h30 => ?_
  refine h30.swap hc 1 (S' := [managerWord, 0x20, 0xffffffffffffffffffffffffffffffffffffffff,
    0x1c60, v.t, 0xad0b27fb]) rfl (pc := 0x2fa7) (nextAt_trie (by decide +kernel))
    (by omega) 846 rfl fun s31 h31 => ?_
  refine h31.push hc (pc := 0x2fa8) [0x24] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x24 849 (by decide +kernel) rfl fun s32 h32 => ?_
  refine h32.push hc (pc := 0x2faa) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 852 (by decide +kernel) rfl fun s33 h33 => ?_
  refine h33.mload hc (pc := 0x2fac) (nextAt_trie (by decide +kernel))
    (by rw [mem0_size]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x80 mem0_w40 855 rfl fun s34 h34 => ?_
  refine h34.dup hc 0 (v := 0x80) rfl (pc := 0x2fad) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 858 rfl fun s35 h35 => ?_
  refine h35.swap hc 4 (S' := [0xffffffffffffffffffffffffffffffffffffffff, 0x80, 0x24, managerWord,
    0x20, 0x80, 0x1c60, v.t, 0xad0b27fb]) rfl (pc := 0x2fae) (nextAt_trie (by decide +kernel))
    (by omega) 861 rfl fun s36 h36 => ?_
  refine h36.dup hc 1 (v := 0x80) rfl (pc := 0x2faf) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 864 rfl fun s37 h37 => ?_
  refine h37.swap hc 3 (S' := [managerWord, 0xffffffffffffffffffffffffffffffffffffffff, 0x80, 0x24,
    0x80, 0x20, 0x80, 0x1c60, v.t, 0xad0b27fb]) rfl (pc := 0x2fb0) (nextAt_trie (by decide +kernel))
    (by omega) 867 rfl fun s38 h38 => ?_
  refine h38.push hc (pc := 0x2fb1) [0xf1, 0x35, 0xba, 0xaa, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xf135baaa00000000000000000000000000000000000000000000000000000000 870 (by decide +kernel) rfl
      fun s39 h39 => ?_
  refine h39.dup hc 3 (v := 0x80) rfl (pc := 0x2fd2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 873 rfl fun s40 h40 => ?_
  refine h40.mstore hc (pc := 0x2fd3) (nextAt_trie (by decide +kernel)) (k := 9)
    (by rw [mem0_size]; decide +kernel) (by omega) 882
    rfl fun s41 h41m => ?_
  have h41 := h41m.mem_eq (m' := um1) rfl
  refine h41.push hc (pc := 0x2fd4) [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38, 0x84,
    0xe9, 0xd8, 0xde, 0x5e, 0xca, 0x13, 0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7, 0x5d, 0x43, 0xc0,
    0x46, 0x5d, 0x5c, 0xee, 0xab, 0x23] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xc090fc4683624cfc3884e9d8de5eca132f2d0ec062aff75d43c0465d5ceeab23 885 (by decide +kernel) rfl
      fun s42 h42 => ?_
  refine h42.push hc (pc := 0x2ff5) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 888 (by decide +kernel) rfl fun s43 h43 => ?_
  refine h43.dup hc 4 (v := 0x80) rfl (pc := 0x2ff7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 891 rfl fun s44 h44 => ?_
  refine h44.bin hc (op := .add) rfl (pc := 0x2ff8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x84 (by decide +kernel) 894 rfl fun s45 h45 => ?_
  refine h45.mstore hc (pc := 0x2ff9) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [um1_size]; decide +kernel) (by omega) 900
    rfl fun s46 h46m => ?_
  have h46 := h46m.mem_eq (m' := um2) rfl
  refine h46.bin hc (op := .and) rfl (pc := 0x2ffa) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    managerWord (by decide +kernel) 903 rfl fun s47 h47 => ?_
  refine h47.gasop hc (pc := 0x2ffb) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 905 rfl fun s48 h48 => ?_
  exact k _ h48

/-- Steps 64 to 87 (pc `0x3019` to `0x6e6`, 24 steps, 82 gas). -/
theorem qr0 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v)
    (h64 : Sh W s [0x20, 0x20, 0x80, 0x3029, 0x1c60, v.t, 0xad0b27fb]
      m0 G 0)
    (hg : 82 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0x0, 0xa0, 0x2f7a, 0x20, 0x80, 0x3029, 0x1c60, v.t, 0xad0b27fb]
      m0 G 82 → Reach ⟨0x6e6, ctx, s'⟩ P) :
    Reach ⟨0x3019, ctx, s⟩ P := by
  have hc := R.code
  refine h64.push hc (pc := 0x3019) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 3 (by decide +kernel) rfl fun s65 h65 => ?_
  refine h65.bin hc (op := .gt) rfl (pc := 0x301b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 6 rfl fun s66 h66 => ?_
  refine h66.push hc (pc := 0x301c) [0x2f, 0x86] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2f86 9 (by decide +kernel) rfl fun s67 h67 => ?_
  refine h67.jumpi_fall hc (pc := 0x301f) (jumpAt_trie (by decide +kernel)) (by omega) 19 rfl fun
    s68 h68 => ?_
  refine h68.push hc (pc := 0x3020) [0x2f, 0x7a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2f7a 22 (by decide +kernel) rfl fun s69 h69 => ?_
  refine h69.dup hc 1 (v := 0x20) rfl (pc := 0x3023) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 25 rfl fun s70 h70 => ?_
  refine h70.dup hc 3 (v := 0x80) rfl (pc := 0x3024) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 28 rfl fun s71 h71 => ?_
  refine h71.push hc (pc := 0x3025) [0x06, 0xae] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x6ae 31 (by decide +kernel) rfl fun s72 h72 => ?_
  refine h72.jump hc (pc := 0x3028) (jumpAt_trie (by decide +kernel)) jd6ae (by omega) 0x6ae 39
    (by decide +kernel) rfl fun s73 h73 => ?_
  refine h73.jumpdest hc (pc := 0x6ae) (jumpAt_trie (by decide +kernel)) (by omega) 40 rfl fun s74
    h74 => ?_
  refine h74.swap hc 0 (S' := [0x20, 0x80, 0x2f7a, 0x20, 0x80, 0x3029, 0x1c60, v.t, 0xad0b27fb])
    rfl (pc := 0x6af) (nextAt_trie (by decide +kernel))
    (by omega) 43 rfl fun s75 h75 => ?_
  refine h75.push hc (pc := 0x6b0) [0x1f] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x1f 46 (by decide +kernel) rfl fun s76 h76 => ?_
  refine h76.push hc (pc := 0x6b2) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 49 (by decide +kernel) rfl
      fun s77 h77 => ?_
  refine h77.swap hc 1 (S' := [0x20, 0x1f,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x80, 0x2f7a, 0x20, 0x80,
    0x3029, 0x1c60, v.t, 0xad0b27fb]) rfl (pc := 0x6d3) (nextAt_trie (by decide +kernel))
    (by omega) 52 rfl fun s78 h78 => ?_
  refine h78.bin hc (op := .add) rfl (pc := 0x6d4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x3f (by decide +kernel) 55 rfl fun s79 h79 => ?_
  refine h79.bin hc (op := .and) rfl (pc := 0x6d5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x20 (by decide +kernel) 58 rfl fun s80 h80 => ?_
  refine h80.dup hc 1 (v := 0x80) rfl (pc := 0x6d6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 61 rfl fun s81 h81 => ?_
  refine h81.bin hc (op := .add) rfl (pc := 0x6d7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa0 (by decide +kernel) 64 rfl fun s82 h82 => ?_
  refine h82.swap hc 0 (S' := [0x80, 0xa0, 0x2f7a, 0x20, 0x80, 0x3029, 0x1c60, v.t, 0xad0b27fb])
    rfl (pc := 0x6d8) (nextAt_trie (by decide +kernel))
    (by omega) 67 rfl fun s83 h83 => ?_
  refine h83.dup hc 1 (v := 0xa0) rfl (pc := 0x6d9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 70 rfl fun s84 h84 => ?_
  refine h84.bin hc (op := .lt) rfl (pc := 0x6da) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 73 rfl fun s85 h85 => ?_
  refine h85.push hc (pc := 0x6db) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 76 (by decide +kernel) rfl fun s86 h86 => ?_
  refine h86.dup hc 2 (v := 0xa0) rfl (pc := 0x6e4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 79 rfl fun s87 h87 => ?_
  refine h87.bin hc (op := .gt) rfl (pc := 0x6e5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 82 rfl fun s88 h88 => ?_
  exact k _ h88

/-- Steps 88 to 111 (pc `0x6e6` to `0x3029`, 24 steps, 97 gas): `MSTORE`, `MLOAD`. -/
theorem qr1 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 192) (hret :
  m0.wordAt (U256.toNat 0x80) = v.unl)
    (h88 : Sh W s [0x0, 0x0, 0xa0, 0x2f7a, 0x20, 0x80, 0x3029, 0x1c60, v.t, 0xad0b27fb]
      m0 G 82)
    (hg : 179 ≤ G)
    (k : ∀ s', Sh W s' [v.unl, 0x1c60, v.t, 0xad0b27fb]
      (qm1 m0) G 179 → Reach ⟨0x3029, ctx, s'⟩ P) :
    Reach ⟨0x6e6, ctx, s⟩ P := by
  have hc := R.code
  refine h88.bin hc (op := .or) rfl (pc := 0x6e6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 85 rfl fun s89 h89 => ?_
  refine h89.push hc (pc := 0x6e7) [0x06, 0xa9] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x6a9 88 (by decide +kernel) rfl fun s90 h90 => ?_
  refine h90.jumpi_fall hc (pc := 0x6ea) (jumpAt_trie (by decide +kernel)) (by omega) 98 rfl fun
    s91 h91 => ?_
  refine h91.push hc (pc := 0x6eb) [0x40] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x40 101 (by decide +kernel) rfl fun s92 h92 => ?_
  refine h92.mstore hc (pc := 0x6ed) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [h0]; decide +kernel) (by omega) 104
    rfl fun s93 h93m => ?_
  have h93 := h93m.mem_eq (m' := (qm1 m0)) rfl
  refine h93.jump hc (pc := 0x6ee) (jumpAt_trie (by decide +kernel)) jd2f7a (by omega) 0x2f7a 112
    (by decide +kernel) rfl fun s94 h94 => ?_
  refine h94.jumpdest hc (pc := 0x2f7a) (jumpAt_trie (by decide +kernel)) (by omega) 113 rfl fun
    s95 h95 => ?_
  refine h95.dup hc 1 (v := 0x80) rfl (pc := 0x2f7b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 116 rfl fun s96 h96 => ?_
  refine h96.bin hc (op := .add) rfl (pc := 0x2f7c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa0 (by decide +kernel) 119 rfl fun s97 h97 => ?_
  refine h97.swap hc 0 (S' := [0x80, 0xa0, 0x3029, 0x1c60, v.t, 0xad0b27fb]) rfl (pc := 0x2f7d)
    (nextAt_trie (by decide +kernel))
    (by omega) 122 rfl fun s98 h98 => ?_
  refine h98.push hc (pc := 0x2f7e) [0x2f, 0x8d] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2f8d 125 (by decide +kernel) rfl fun s99 h99 => ?_
  refine h99.jump hc (pc := 0x2f81) (jumpAt_trie (by decide +kernel)) jd2f8d (by omega) 0x2f8d 133
    (by decide +kernel) rfl fun s100 h100 => ?_
  refine h100.jumpdest hc (pc := 0x2f8d) (jumpAt_trie (by decide +kernel)) (by omega) 134 rfl fun
    s101 h101 => ?_
  refine h101.swap hc 0 (S' := [0xa0, 0x80, 0x3029, 0x1c60, v.t, 0xad0b27fb]) rfl (pc := 0x2f8e)
    (nextAt_trie (by decide +kernel))
    (by omega) 137 rfl fun s102 h102 => ?_
  refine h102.dup hc 1 (v := 0x80) rfl (pc := 0x2f8f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 140 rfl fun s103 h103 => ?_
  refine h103.push hc (pc := 0x2f90) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 143 (by decide +kernel) rfl fun s104 h104 => ?_
  refine h104.swap hc 1 (S' := [0xa0, 0x80, 0x20, 0x80, 0x3029, 0x1c60, v.t, 0xad0b27fb]) rfl
    (pc := 0x2f92) (nextAt_trie (by decide +kernel))
    (by omega) 146 rfl fun s105 h105 => ?_
  refine h105.bin hc (op := .sub) rfl (pc := 0x2f93) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x20 (by decide +kernel) 149 rfl fun s106 h106 => ?_
  refine h106.bin hc (op := .slt) rfl (pc := 0x2f94) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 152 rfl fun s107 h107 => ?_
  refine h107.push hc (pc := 0x2f95) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 155 (by decide +kernel) rfl fun s108 h108 => ?_
  refine h108.jumpi_fall hc (pc := 0x2f98) (jumpAt_trie (by decide +kernel)) (by omega) 165 rfl fun
    s109 h109 => ?_
  refine h109.mload hc (pc := 0x2f99) (nextAt_trie (by decide +kernel))
    (by rw [(qm1_size m0 h0)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    v.unl (qm1_w80 m0 hret) 168 rfl fun s110 h110 => ?_
  refine h110.swap hc 0 (S' := [0x3029, v.unl, 0x1c60, v.t, 0xad0b27fb]) rfl (pc := 0x2f9a)
    (nextAt_trie (by decide +kernel))
    (by omega) 171 rfl fun s111 h111 => ?_
  refine h111.jump hc (pc := 0x2f9b) (jumpAt_trie (by decide +kernel)) jd3029 (by omega) 0x3029 179
    (by decide +kernel) rfl fun s112 h112 => ?_
  exact k _ h112

/-- Steps 112 to 135 (pc `0x3029` to `0x32bf`, 24 steps, 83 gas): `CALLER`. -/
theorem qr2 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (F : Facts v)
    (h112 : Sh W s [v.unl, 0x1c60, v.t, 0xad0b27fb]
      (qm1 m0) G 179)
    (hg : 262 ≤ G)
    (k : ∀ s', Sh W s' [0xffffffffffffffffffffffffffffffffffffffff, v.cw, v.t, 0x1c6e, v.t,
      0xad0b27fb]
      (qm1 m0) G 262 → Reach ⟨0x32bf, ctx, s'⟩ P) :
    Reach ⟨0x3029, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h112.jumpdest hc (pc := 0x3029) (jumpAt_trie (by decide +kernel)) (by omega) 180 rfl fun
    s113 h113 => ?_
  refine h113.push0 hc (pc := 0x302a) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 182 rfl fun s114 h114 => ?_
  refine h114.push hc (pc := 0x302b) [0x30, 0x0a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x300a 185 (by decide +kernel) rfl fun s115 h115 => ?_
  refine h115.jump hc (pc := 0x302e) (jumpAt_trie (by decide +kernel)) jd300a (by omega) 0x300a 193
    (by decide +kernel) rfl fun s116 h116 => ?_
  refine h116.jumpdest hc (pc := 0x300a) (jumpAt_trie (by decide +kernel)) (by omega) 194 rfl fun
    s117 h117 => ?_
  refine h117.pop hc (pc := 0x300b) (nextAt_trie (by decide +kernel)) (by omega) 196 rfl fun s118
    h118 => ?_
  refine h118.un hc (op := .iszero) rfl (pc := 0x300c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 F.locked 199 rfl fun s119 h119 => ?_
  refine h119.un hc (op := .iszero) rfl (pc := 0x300d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 202 rfl fun s120 h120 => ?_
  refine h120.swap hc 0 (S' := [0x1c60, 0x0, v.t, 0xad0b27fb]) rfl (pc := 0x300e)
    (nextAt_trie (by decide +kernel))
    (by omega) 205 rfl fun s121 h121 => ?_
  refine h121.jump hc (pc := 0x300f) (jumpAt_trie (by decide +kernel)) jd1c60 (by omega) 0x1c60 213
    (by decide +kernel) rfl fun s122 h122 => ?_
  refine h122.jumpdest hc (pc := 0x1c60) (jumpAt_trie (by decide +kernel)) (by omega) 214 rfl fun
    s123 h123 => ?_
  refine h123.push hc (pc := 0x1c61) [0x0d, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xd30 217 (by decide +kernel) rfl fun s124 h124 => ?_
  refine h124.jumpi_fall hc (pc := 0x1c64) (jumpAt_trie (by decide +kernel)) (by omega) 227 rfl fun
    s125 h125 => ?_
  refine h125.push hc (pc := 0x1c65) [0x1c, 0x6e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1c6e 230 (by decide +kernel) rfl fun s126 h126 => ?_
  refine h126.dup hc 1 (v := v.t) rfl (pc := 0x1c68) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 233 rfl fun s127 h127 => ?_
  refine h127.caller hc (pc := 0x1c69) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 235 rfl fun s128 h128r => ?_
  have h128 := h128r.top_eq R.callerWord
  refine h128.push hc (pc := 0x1c6a) [0x32, 0xb6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x32b6 238 (by decide +kernel) rfl fun s129 h129 => ?_
  refine h129.jump hc (pc := 0x1c6d) (jumpAt_trie (by decide +kernel)) jd32b6 (by omega) 0x32b6 246
    (by decide +kernel) rfl fun s130 h130 => ?_
  refine h130.jumpdest hc (pc := 0x32b6) (jumpAt_trie (by decide +kernel)) (by omega) 247 rfl fun
    s131 h131 => ?_
  refine h131.push hc (pc := 0x32b7) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 250 (by decide +kernel) rfl fun s132 h132 => ?_
  refine h132.push hc (pc := 0x32b9) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 253 (by decide +kernel) rfl fun s133 h133 => ?_
  refine h133.push hc (pc := 0x32bb) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 256 (by decide +kernel) rfl fun s134 h134 => ?_
  refine h134.shl hc (pc := 0x32bd) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 259 rfl fun s135 h135 => ?_
  refine h135.bin hc (op := .sub) rfl (pc := 0x32be) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 262 rfl fun s136 h136 => ?_
  exact k _ h136

/-- Steps 136 to 159 (pc `0x32bf` to `0x2664`, 24 steps, 2209 gas): 2 `MSTORE`, `KECCAK256`,
  `SLOAD`. -/
theorem qr3 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Rd : Reads W ctx v) (F :
  Facts v) (h0 : m0.size = 192)
    (h136 : Sh W s [0xffffffffffffffffffffffffffffffffffffffff, v.cw, v.t, 0x1c6e, v.t, 0xad0b27fb]
      (qm1 m0) G 262)
    (hg : 2471 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [0x0, 0x2b5, 0x32c7, (U256.and v.ow
      0xffffffffffffffffffffffffffffffffffffffff), 0xffffffffffffffffffffffffffffffffffffffff,
      v.cw, v.t, 0x1c6e, v.t, 0xad0b27fb]
      (qm3 m0 v) G' 2471 → Reach ⟨0x2664, ctx, s'⟩ P) :
    Reach ⟨0x32bf, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h136.push hc (pc := 0x32bf) [0x32, 0xc7] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x32c7 265 (by decide +kernel) rfl fun s137 h137 => ?_
  refine h137.dup hc 3 (v := v.t) rfl (pc := 0x32c2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 268 rfl fun s138 h138 => ?_
  refine h138.push hc (pc := 0x32c3) [0x26, 0x48] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2648 271 (by decide +kernel) rfl fun s139 h139 => ?_
  refine h139.jump hc (pc := 0x32c6) (jumpAt_trie (by decide +kernel)) jd2648 (by omega) 0x2648 279
    (by decide +kernel) rfl fun s140 h140 => ?_
  refine h140.jumpdest hc (pc := 0x2648) (jumpAt_trie (by decide +kernel)) (by omega) 280 rfl fun
    s141 h141 => ?_
  refine h141.push0 hc (pc := 0x2649) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 282 rfl fun s142 h142 => ?_
  refine h142.mstore hc (pc := 0x264a) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(qm1_size m0 h0)]; decide +kernel) (by omega) 285
    rfl fun s143 h143m => ?_
  have h143 := h143m.mem_eq (m' := (qm2 m0 v)) rfl
  refine h143.push hc (pc := 0x264b) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 288 (by decide +kernel) rfl fun s144 h144 => ?_
  refine h144.push hc (pc := 0x264d) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 291 (by decide +kernel) rfl fun s145 h145 => ?_
  refine h145.mstore hc (pc := 0x264f) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(qm2_size m0 v h0)]; decide +kernel) (by omega) 294
    rfl fun s146 h146m => ?_
  have h146 := h146m.mem_eq (m' := (qm3 m0 v)) rfl
  refine h146.push hc (pc := 0x2650) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 297 (by decide +kernel) rfl fun s147 h147 => ?_
  refine h147.push hc (pc := 0x2652) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 300 (by decide +kernel) rfl fun s148 h148 => ?_
  refine h148.push hc (pc := 0x2654) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 303 (by decide +kernel) rfl fun s149 h149 => ?_
  refine h149.shl hc (pc := 0x2656) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 306 rfl fun s150 h150 => ?_
  refine h150.bin hc (op := .sub) rfl (pc := 0x2657) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 309 rfl fun s151 h151 => ?_
  refine h151.push hc (pc := 0x2658) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 312 (by decide +kernel) rfl fun s152 h152 => ?_
  refine h152.push0 hc (pc := 0x265a) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 314 rfl fun s153 h153 => ?_
  refine h153.keccak hc (pc := 0x265b) (nextAt_trie (by decide +kernel))
    (by rw [(qm3_size m0 v h0)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (keccakTwoWords v.t 0x2) (scratch_hash _ _ _ (qm3_w0 m0 v) (qm3_w20 m0 v)) 356 rfl fun s154
      h154 => ?_
  refine h154.sload hc (pc := 0x265c) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 2456 rfl fun s155 G155 hG155 hG155' h155r => ?_
  have h155 := h155r.top_eq Rd.owner
  refine h155.bin hc (op := .and) rfl (pc := 0x265d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff) rfl 2459 rfl fun s156 h156 => ?_
  refine h156.swap hc 0 (S' := [0x32c7, (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff),
    0xffffffffffffffffffffffffffffffffffffffff, v.cw, v.t, 0x1c6e, v.t, 0xad0b27fb]) rfl
    (pc := 0x265e) (nextAt_trie (by decide +kernel))
    (by omega) 2462 rfl fun s157 h157 => ?_
  refine h157.push hc (pc := 0x265f) [0x02, 0xb5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2b5 2465 (by decide +kernel) rfl fun s158 h158 => ?_
  refine h158.dup hc 2 (v := (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff)) rfl
    (pc := 0x2662) (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 2468 rfl
    fun s159 h159 => ?_
  refine h159.un hc (op := .iszero) rfl (pc := 0x2663) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 F.ownerNZ 2471 rfl fun s160 h160 => ?_
  exact k _ _ hG155 hG155' h160

/-- Steps 160 to 181 (pc `0x2664` to `0x32d6`, 22 steps, 82 gas). -/
theorem qr4 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v)
    (h160 : Sh W s [0x0, 0x2b5, 0x32c7, (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff),
      0xffffffffffffffffffffffffffffffffffffffff, v.cw, v.t, 0x1c6e, v.t, 0xad0b27fb]
      (qm3 m0 v) G 2471)
    (hg : 2553 ≤ G)
    (k : ∀ s', Sh W s' [(U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), (U256.and
      (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffffffffffff), v.t, v.cw, (U256.and v.cw
      0xffffffffffffffffffffffffffffffffffffffff), 0x1c6e, v.t, 0xad0b27fb]
      (qm3 m0 v) G 2553 → Reach ⟨0x32d6, ctx, s'⟩ P) :
    Reach ⟨0x2664, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h160.un hc (op := .iszero) rfl (pc := 0x2664) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 2474 rfl fun s161 h161 => ?_
  refine h161.push hc (pc := 0x2665) [0x25, 0xe3] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x25e3 2477 (by decide +kernel) rfl fun s162 h162 => ?_
  refine h162.jump hc (pc := 0x2668) (jumpAt_trie (by decide +kernel)) jd25e3 (by omega) 0x25e3
    2485 (by decide +kernel) rfl fun s163 h163 => ?_
  refine h163.jumpdest hc (pc := 0x25e3) (jumpAt_trie (by decide +kernel)) (by omega) 2486 rfl fun
    s164 h164 => ?_
  refine h164.un hc (op := .iszero) rfl (pc := 0x25e4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 2489 rfl fun s165 h165 => ?_
  refine h165.push hc (pc := 0x25e5) [0x25, 0xea] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x25ea 2492 (by decide +kernel) rfl fun s166 h166 => ?_
  refine h166.jumpi_fall hc (pc := 0x25e8) (jumpAt_trie (by decide +kernel)) (by omega) 2502 rfl
    fun s167 h167 => ?_
  refine h167.jump hc (pc := 0x25e9) (jumpAt_trie (by decide +kernel)) jd2b5 (by omega) 0x2b5 2510
    (by decide +kernel) rfl fun s168 h168 => ?_
  refine h168.jumpdest hc (pc := 0x2b5) (jumpAt_trie (by decide +kernel)) (by omega) 2511 rfl fun
    s169 h169 => ?_
  refine h169.jump hc (pc := 0x2b6) (jumpAt_trie (by decide +kernel)) jd32c7 (by omega) 0x32c7 2519
    (by decide +kernel) rfl fun s170 h170 => ?_
  refine h170.jumpdest hc (pc := 0x32c7) (jumpAt_trie (by decide +kernel)) (by omega) 2520 rfl fun
    s171 h171 => ?_
  refine h171.bin hc (op := .and) rfl (pc := 0x32c8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffffffffffff) rfl 2523 rfl fun s172 h172 => ?_
  refine h172.swap hc 1 (S' := [v.t, v.cw, (U256.and (U256.and v.ow
    0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff),
    0x1c6e, v.t, 0xad0b27fb]) rfl (pc := 0x32c9) (nextAt_trie (by decide +kernel))
    (by omega) 2526 rfl fun s173 h173 => ?_
  refine h173.push hc (pc := 0x32ca) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 2529 (by decide +kernel) rfl fun s174 h174 => ?_
  refine h174.push hc (pc := 0x32cc) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 2532 (by decide +kernel) rfl fun s175 h175 => ?_
  refine h175.push hc (pc := 0x32ce) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 2535 (by decide +kernel) rfl fun s176 h176 => ?_
  refine h176.shl hc (pc := 0x32d0) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 2538 rfl fun s177 h177 => ?_
  refine h177.bin hc (op := .sub) rfl (pc := 0x32d1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 2541 rfl fun s178 h178 => ?_
  refine h178.dup hc 2 (v := v.cw) rfl (pc := 0x32d2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 2544 rfl fun s179 h179 => ?_
  refine h179.bin hc (op := .and) rfl (pc := 0x32d3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff) rfl 2547 rfl fun s180 h180 => ?_
  refine h180.swap hc 2 (S' := [(U256.and (U256.and v.ow
    0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff), v.t,
    v.cw, (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), 0x1c6e, v.t, 0xad0b27fb]) rfl
    (pc := 0x32d4) (nextAt_trie (by decide +kernel))
    (by omega) 2550 rfl fun s181 h181 => ?_
  refine h181.dup hc 3 (v := (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff)) rfl
    (pc := 0x32d5) (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 2553 rfl
    fun s182 h182 => ?_
  exact k _ h182

/-- Steps 182 to 199 (pc `0x32d6` to `0x1c70`, 18 steps, 66 gas). -/
theorem bh0 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (B : IsHolder v)
    (h182 : Sh W s [(U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), (U256.and (U256.and
      v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff),
      v.t, v.cw, (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), 0x1c6e, v.t,
      0xad0b27fb]
      (qm3 m0 v) G 0)
    (hg : 66 ≤ G)
    (k : ∀ s', Sh W s' [0x0, v.t, 0xad0b27fb]
      (qm3 m0 v) G 66 → Reach ⟨0x1c70, ctx, s'⟩ P) :
    Reach ⟨0x32d6, ctx, s⟩ P := by
  have hc := R.code
  refine h182.bin hc (op := .eq) rfl (pc := 0x32d6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 B.own 3 rfl fun s183 h183 => ?_
  refine h183.swap hc 2 (S' := [(U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), v.t,
    v.cw, 0x1, 0x1c6e, v.t, 0xad0b27fb]) rfl (pc := 0x32d7) (nextAt_trie (by decide +kernel))
    (by omega) 6 rfl fun s184 h184 => ?_
  refine h184.dup hc 3 (v := 0x1) rfl (pc := 0x32d8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9 rfl fun s185 h185 => ?_
  refine h185.un hc (op := .iszero) rfl (pc := 0x32d9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 12 rfl fun s186 h186 => ?_
  refine h186.push hc (pc := 0x32da) [0x33, 0x2a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x332a 15 (by decide +kernel) rfl fun s187 h187 => ?_
  refine h187.jumpi_fall hc (pc := 0x32dd) (jumpAt_trie (by decide +kernel)) (by omega) 25 rfl fun
    s188 h188 => ?_
  refine h188.jumpdest hc (pc := 0x32de) (jumpAt_trie (by decide +kernel)) (by omega) 26 rfl fun
    s189 h189 => ?_
  refine h189.pop hc (pc := 0x32df) (nextAt_trie (by decide +kernel)) (by omega) 28 rfl fun s190
    h190 => ?_
  refine h190.dup hc 2 (v := 0x1) rfl (pc := 0x32e0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 31 rfl fun s191 h191 => ?_
  refine h191.un hc (op := .iszero) rfl (pc := 0x32e1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 34 rfl fun s192 h192 => ?_
  refine h192.push hc (pc := 0x32e2) [0x32, 0xea] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x32ea 37 (by decide +kernel) rfl fun s193 h193 => ?_
  refine h193.jumpi_fall hc (pc := 0x32e5) (jumpAt_trie (by decide +kernel)) (by omega) 47 rfl fun
    s194 h194 => ?_
  refine h194.pop hc (pc := 0x32e6) (nextAt_trie (by decide +kernel)) (by omega) 49 rfl fun s195
    h195 => ?_
  refine h195.pop hc (pc := 0x32e7) (nextAt_trie (by decide +kernel)) (by omega) 51 rfl fun s196
    h196 => ?_
  refine h196.swap hc 0 (S' := [0x1c6e, 0x1, v.t, 0xad0b27fb]) rfl (pc := 0x32e8)
    (nextAt_trie (by decide +kernel))
    (by omega) 54 rfl fun s197 h197 => ?_
  refine h197.jump hc (pc := 0x32e9) (jumpAt_trie (by decide +kernel)) jd1c6e (by omega) 0x1c6e 62
    (by decide +kernel) rfl fun s198 h198 => ?_
  refine h198.jumpdest hc (pc := 0x1c6e) (jumpAt_trie (by decide +kernel)) (by omega) 63 rfl fun
    s199 h199 => ?_
  refine h199.un hc (op := .iszero) rfl (pc := 0x1c6f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 66 rfl fun s200 h200 => ?_
  exact k _ h200

/-- Steps 182 to 205 (pc `0x32d6` to `0x3342`, 24 steps, 113 gas): 2 `MSTORE`, `KECCAK256`. -/
theorem ba0 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (B : IsApproved v) (h0 :
  m0.size = 192)
    (h182 : Sh W s [(U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), (U256.and (U256.and
      v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff),
      v.t, v.cw, (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), 0x1c6e, v.t,
      0xad0b27fb]
      (qm3 m0 v) G 0)
    (hg : 113 ≤ G)
    (k : ∀ s', Sh W s' [(keccakTwoWords v.t 0x4), 0xffffffffffffffffffffffffffffffffffffffff,
      (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), v.cw, v.t, 0x1c6e, v.t,
      0xad0b27fb]
      (am5 m0 v) G 113 → Reach ⟨0x3342, ctx, s'⟩ P) :
    Reach ⟨0x32d6, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h182.bin hc (op := .eq) rfl (pc := 0x32d6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 B.own 3 rfl fun s183 h183 => ?_
  refine h183.swap hc 2 (S' := [(U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), v.t,
    v.cw, 0x0, 0x1c6e, v.t, 0xad0b27fb]) rfl (pc := 0x32d7) (nextAt_trie (by decide +kernel))
    (by omega) 6 rfl fun s184 h184 => ?_
  refine h184.dup hc 3 (v := 0x0) rfl (pc := 0x32d8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9 rfl fun s185 h185 => ?_
  refine h185.un hc (op := .iszero) rfl (pc := 0x32d9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 12 rfl fun s186 h186 => ?_
  refine h186.push hc (pc := 0x32da) [0x33, 0x2a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x332a 15 (by decide +kernel) rfl fun s187 h187 => ?_
  refine h187.jumpi_taken hc (pc := 0x32dd) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd332a (by omega) 0x332a 25
    (by decide +kernel) rfl fun s188 h188 => ?_
  refine h188.jumpdest hc (pc := 0x332a) (jumpAt_trie (by decide +kernel)) (by omega) 26 rfl fun
    s189 h189 => ?_
  refine h189.swap hc 0 (S' := [v.t, (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff),
    v.cw, 0x0, 0x1c6e, v.t, 0xad0b27fb]) rfl (pc := 0x332b) (nextAt_trie (by decide +kernel))
    (by omega) 29 rfl fun s190 h190 => ?_
  refine h190.dup hc 0 (v := v.t) rfl (pc := 0x332c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 32 rfl fun s191 h191 => ?_
  refine h191.swap hc 3 (S' := [0x0, v.t, (U256.and v.cw
    0xffffffffffffffffffffffffffffffffffffffff), v.cw, v.t, 0x1c6e, v.t, 0xad0b27fb]) rfl
    (pc := 0x332d) (nextAt_trie (by decide +kernel))
    (by omega) 35 rfl fun s192 h192 => ?_
  refine h192.pop hc (pc := 0x332e) (nextAt_trie (by decide +kernel)) (by omega) 37 rfl fun s193
    h193 => ?_
  refine h193.push0 hc (pc := 0x332f) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 39 rfl fun s194 h194 => ?_
  refine h194.mstore hc (pc := 0x3330) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(qm3_size m0 v h0)]; decide +kernel) (by omega) 42
    rfl fun s195 h195m => ?_
  have h195 := h195m.mem_eq (m' := (am4 m0 v)) rfl
  refine h195.push hc (pc := 0x3331) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 45 (by decide +kernel) rfl fun s196 h196 => ?_
  refine h196.push hc (pc := 0x3333) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 48 (by decide +kernel) rfl fun s197 h197 => ?_
  refine h197.mstore hc (pc := 0x3335) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(am4_size m0 v h0)]; decide +kernel) (by omega) 51
    rfl fun s198 h198m => ?_
  have h198 := h198m.mem_eq (m' := (am5 m0 v)) rfl
  refine h198.push hc (pc := 0x3336) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 54 (by decide +kernel) rfl fun s199 h199 => ?_
  refine h199.push hc (pc := 0x3338) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 57 (by decide +kernel) rfl fun s200 h200 => ?_
  refine h200.push hc (pc := 0x333a) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 60 (by decide +kernel) rfl fun s201 h201 => ?_
  refine h201.shl hc (pc := 0x333c) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 63 rfl fun s202 h202 => ?_
  refine h202.bin hc (op := .sub) rfl (pc := 0x333d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 66 rfl fun s203 h203 => ?_
  refine h203.push hc (pc := 0x333e) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 69 (by decide +kernel) rfl fun s204 h204 => ?_
  refine h204.push0 hc (pc := 0x3340) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 71 rfl fun s205 h205 => ?_
  refine h205.keccak hc (pc := 0x3341) (nextAt_trie (by decide +kernel))
    (by rw [(am5_size m0 v h0)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (keccakTwoWords v.t 0x4) (scratch_hash _ _ _ (am5_w0 m0 v) (am5_w20 m0 v)) 113 rfl fun s206
      h206 => ?_
  exact k _ h206

/-- Steps 206 to 224 (pc `0x3342` to `0x1c70`, 19 steps, 2163 gas): `SLOAD`. -/
theorem ba1 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Rd : Reads W ctx v) (B :
  IsApproved v)
    (h206 : Sh W s [(keccakTwoWords v.t 0x4), 0xffffffffffffffffffffffffffffffffffffffff, (U256.and
      v.cw 0xffffffffffffffffffffffffffffffffffffffff), v.cw, v.t, 0x1c6e, v.t, 0xad0b27fb]
      (am5 m0 v) G 113)
    (hg : 2276 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [0x0, v.t, 0xad0b27fb]
      (am5 m0 v) G' 2276 → Reach ⟨0x1c70, ctx, s'⟩ P) :
    Reach ⟨0x3342, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h206.sload hc (pc := 0x3342) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 2213 rfl fun s207 G207 hG207 hG207' h207r => ?_
  have h207 := h207r.top_eq Rd.approved
  refine h207.bin hc (op := .and) rfl (pc := 0x3343) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and v.apw 0xffffffffffffffffffffffffffffffffffffffff) rfl 2216 rfl fun s208 h208 => ?_
  refine h208.bin hc (op := .eq) rfl (pc := 0x3344) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 B.app 2219 rfl fun s209 h209 => ?_
  refine h209.swap hc 1 (S' := [v.t, v.cw, 0x1, 0x1c6e, v.t, 0xad0b27fb]) rfl (pc := 0x3345)
    (nextAt_trie (by decide +kernel))
    (by omega) 2222 rfl fun s210 h210 => ?_
  refine h210.push0 hc (pc := 0x3346) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 2224 rfl fun s211 h211 => ?_
  refine h211.push hc (pc := 0x3347) [0x32, 0xde] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x32de 2227 (by decide +kernel) rfl fun s212 h212 => ?_
  refine h212.jump hc (pc := 0x334a) (jumpAt_trie (by decide +kernel)) jd32de (by omega) 0x32de
    2235 (by decide +kernel) rfl fun s213 h213 => ?_
  refine h213.jumpdest hc (pc := 0x32de) (jumpAt_trie (by decide +kernel)) (by omega) 2236 rfl fun
    s214 h214 => ?_
  refine h214.pop hc (pc := 0x32df) (nextAt_trie (by decide +kernel)) (by omega) 2238 rfl fun s215
    h215 => ?_
  refine h215.dup hc 2 (v := 0x1) rfl (pc := 0x32e0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 2241 rfl fun s216 h216 => ?_
  refine h216.un hc (op := .iszero) rfl (pc := 0x32e1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 2244 rfl fun s217 h217 => ?_
  refine h217.push hc (pc := 0x32e2) [0x32, 0xea] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x32ea 2247 (by decide +kernel) rfl fun s218 h218 => ?_
  refine h218.jumpi_fall hc (pc := 0x32e5) (jumpAt_trie (by decide +kernel)) (by omega) 2257 rfl
    fun s219 h219 => ?_
  refine h219.pop hc (pc := 0x32e6) (nextAt_trie (by decide +kernel)) (by omega) 2259 rfl fun s220
    h220 => ?_
  refine h220.pop hc (pc := 0x32e7) (nextAt_trie (by decide +kernel)) (by omega) 2261 rfl fun s221
    h221 => ?_
  refine h221.swap hc 0 (S' := [0x1c6e, 0x1, v.t, 0xad0b27fb]) rfl (pc := 0x32e8)
    (nextAt_trie (by decide +kernel))
    (by omega) 2264 rfl fun s222 h222 => ?_
  refine h222.jump hc (pc := 0x32e9) (jumpAt_trie (by decide +kernel)) jd1c6e (by omega) 0x1c6e
    2272 (by decide +kernel) rfl fun s223 h223 => ?_
  refine h223.jumpdest hc (pc := 0x1c6e) (jumpAt_trie (by decide +kernel)) (by omega) 2273 rfl fun
    s224 h224 => ?_
  refine h224.un hc (op := .iszero) rfl (pc := 0x1c6f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 2276 rfl fun s225 h225 => ?_
  exact k _ _ hG207 hG207' h225

/-- Steps 182 to 205 (pc `0x32d6` to `0x3342`, 24 steps, 113 gas): 2 `MSTORE`, `KECCAK256`. -/
theorem bo0 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (B : IsOperator v) (h0 :
  m0.size = 192)
    (h182 : Sh W s [(U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), (U256.and (U256.and
      v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff),
      v.t, v.cw, (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), 0x1c6e, v.t,
      0xad0b27fb]
      (qm3 m0 v) G 0)
    (hg : 113 ≤ G)
    (k : ∀ s', Sh W s' [(keccakTwoWords v.t 0x4), 0xffffffffffffffffffffffffffffffffffffffff,
      (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), v.cw, v.t, 0x1c6e, v.t,
      0xad0b27fb]
      (om5 m0 v) G 113 → Reach ⟨0x3342, ctx, s'⟩ P) :
    Reach ⟨0x32d6, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h182.bin hc (op := .eq) rfl (pc := 0x32d6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 B.own 3 rfl fun s183 h183 => ?_
  refine h183.swap hc 2 (S' := [(U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), v.t,
    v.cw, 0x0, 0x1c6e, v.t, 0xad0b27fb]) rfl (pc := 0x32d7) (nextAt_trie (by decide +kernel))
    (by omega) 6 rfl fun s184 h184 => ?_
  refine h184.dup hc 3 (v := 0x0) rfl (pc := 0x32d8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9 rfl fun s185 h185 => ?_
  refine h185.un hc (op := .iszero) rfl (pc := 0x32d9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 12 rfl fun s186 h186 => ?_
  refine h186.push hc (pc := 0x32da) [0x33, 0x2a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x332a 15 (by decide +kernel) rfl fun s187 h187 => ?_
  refine h187.jumpi_taken hc (pc := 0x32dd) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd332a (by omega) 0x332a 25
    (by decide +kernel) rfl fun s188 h188 => ?_
  refine h188.jumpdest hc (pc := 0x332a) (jumpAt_trie (by decide +kernel)) (by omega) 26 rfl fun
    s189 h189 => ?_
  refine h189.swap hc 0 (S' := [v.t, (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff),
    v.cw, 0x0, 0x1c6e, v.t, 0xad0b27fb]) rfl (pc := 0x332b) (nextAt_trie (by decide +kernel))
    (by omega) 29 rfl fun s190 h190 => ?_
  refine h190.dup hc 0 (v := v.t) rfl (pc := 0x332c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 32 rfl fun s191 h191 => ?_
  refine h191.swap hc 3 (S' := [0x0, v.t, (U256.and v.cw
    0xffffffffffffffffffffffffffffffffffffffff), v.cw, v.t, 0x1c6e, v.t, 0xad0b27fb]) rfl
    (pc := 0x332d) (nextAt_trie (by decide +kernel))
    (by omega) 35 rfl fun s192 h192 => ?_
  refine h192.pop hc (pc := 0x332e) (nextAt_trie (by decide +kernel)) (by omega) 37 rfl fun s193
    h193 => ?_
  refine h193.push0 hc (pc := 0x332f) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 39 rfl fun s194 h194 => ?_
  refine h194.mstore hc (pc := 0x3330) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(qm3_size m0 v h0)]; decide +kernel) (by omega) 42
    rfl fun s195 h195m => ?_
  have h195 := h195m.mem_eq (m' := (om4 m0 v)) rfl
  refine h195.push hc (pc := 0x3331) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 45 (by decide +kernel) rfl fun s196 h196 => ?_
  refine h196.push hc (pc := 0x3333) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 48 (by decide +kernel) rfl fun s197 h197 => ?_
  refine h197.mstore hc (pc := 0x3335) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(om4_size m0 v h0)]; decide +kernel) (by omega) 51
    rfl fun s198 h198m => ?_
  have h198 := h198m.mem_eq (m' := (om5 m0 v)) rfl
  refine h198.push hc (pc := 0x3336) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 54 (by decide +kernel) rfl fun s199 h199 => ?_
  refine h199.push hc (pc := 0x3338) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 57 (by decide +kernel) rfl fun s200 h200 => ?_
  refine h200.push hc (pc := 0x333a) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 60 (by decide +kernel) rfl fun s201 h201 => ?_
  refine h201.shl hc (pc := 0x333c) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 63 rfl fun s202 h202 => ?_
  refine h202.bin hc (op := .sub) rfl (pc := 0x333d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 66 rfl fun s203 h203 => ?_
  refine h203.push hc (pc := 0x333e) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 69 (by decide +kernel) rfl fun s204 h204 => ?_
  refine h204.push0 hc (pc := 0x3340) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 71 rfl fun s205 h205 => ?_
  refine h205.keccak hc (pc := 0x3341) (nextAt_trie (by decide +kernel))
    (by rw [(om5_size m0 v h0)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (keccakTwoWords v.t 0x4) (scratch_hash _ _ _ (om5_w0 m0 v) (om5_w20 m0 v)) 113 rfl fun s206
      h206 => ?_
  exact k _ h206

/-- Steps 206 to 229 (pc `0x3342` to `0x32fb`, 24 steps, 2174 gas): `SLOAD`. -/
theorem bo1 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Rd : Reads W ctx v) (B :
  IsOperator v)
    (h206 : Sh W s [(keccakTwoWords v.t 0x4), 0xffffffffffffffffffffffffffffffffffffffff, (U256.and
      v.cw 0xffffffffffffffffffffffffffffffffffffffff), v.cw, v.t, 0x1c6e, v.t, 0xad0b27fb]
      (om5 m0 v) G 113)
    (hg : 2287 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [0x3303,
      0xffffffffffffffffffffffffffffffffffffffff, v.cw, v.t, 0xff, 0x1c6e, v.t, 0xad0b27fb]
      (om5 m0 v) G' 2287 → Reach ⟨0x32fb, ctx, s'⟩ P) :
    Reach ⟨0x3342, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h206.sload hc (pc := 0x3342) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 2213 rfl fun s207 G207 hG207 hG207' h207r => ?_
  have h207 := h207r.top_eq Rd.approved
  refine h207.bin hc (op := .and) rfl (pc := 0x3343) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and v.apw 0xffffffffffffffffffffffffffffffffffffffff) rfl 2216 rfl fun s208 h208 => ?_
  refine h208.bin hc (op := .eq) rfl (pc := 0x3344) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 B.app 2219 rfl fun s209 h209 => ?_
  refine h209.swap hc 1 (S' := [v.t, v.cw, 0x0, 0x1c6e, v.t, 0xad0b27fb]) rfl (pc := 0x3345)
    (nextAt_trie (by decide +kernel))
    (by omega) 2222 rfl fun s210 h210 => ?_
  refine h210.push0 hc (pc := 0x3346) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 2224 rfl fun s211 h211 => ?_
  refine h211.push hc (pc := 0x3347) [0x32, 0xde] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x32de 2227 (by decide +kernel) rfl fun s212 h212 => ?_
  refine h212.jump hc (pc := 0x334a) (jumpAt_trie (by decide +kernel)) jd32de (by omega) 0x32de
    2235 (by decide +kernel) rfl fun s213 h213 => ?_
  refine h213.jumpdest hc (pc := 0x32de) (jumpAt_trie (by decide +kernel)) (by omega) 2236 rfl fun
    s214 h214 => ?_
  refine h214.pop hc (pc := 0x32df) (nextAt_trie (by decide +kernel)) (by omega) 2238 rfl fun s215
    h215 => ?_
  refine h215.dup hc 2 (v := 0x0) rfl (pc := 0x32e0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 2241 rfl fun s216 h216 => ?_
  refine h216.un hc (op := .iszero) rfl (pc := 0x32e1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 2244 rfl fun s217 h217 => ?_
  refine h217.push hc (pc := 0x32e2) [0x32, 0xea] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x32ea 2247 (by decide +kernel) rfl fun s218 h218 => ?_
  refine h218.jumpi_taken hc (pc := 0x32e5) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd32ea (by omega) 0x32ea 2257
    (by decide +kernel) rfl fun s219 h219 => ?_
  refine h219.jumpdest hc (pc := 0x32ea) (jumpAt_trie (by decide +kernel)) (by omega) 2258 rfl fun
    s220 h220 => ?_
  refine h220.push hc (pc := 0x32eb) [0xff] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xff 2261 (by decide +kernel) rfl fun s221 h221 => ?_
  refine h221.swap hc 2 (S' := [0x0, v.t, v.cw, 0xff, 0x1c6e, v.t, 0xad0b27fb]) rfl (pc := 0x32ed)
    (nextAt_trie (by decide +kernel))
    (by omega) 2264 rfl fun s222 h222 => ?_
  refine h222.pop hc (pc := 0x32ee) (nextAt_trie (by decide +kernel)) (by omega) 2266 rfl fun s223
    h223 => ?_
  refine h223.swap hc 0 (S' := [v.cw, v.t, 0xff, 0x1c6e, v.t, 0xad0b27fb]) rfl (pc := 0x32ef)
    (nextAt_trie (by decide +kernel))
    (by omega) 2269 rfl fun s224 h224 => ?_
  refine h224.push hc (pc := 0x32f0) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 2272 (by decide +kernel) rfl fun s225 h225 => ?_
  refine h225.push hc (pc := 0x32f2) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 2275 (by decide +kernel) rfl fun s226 h226 => ?_
  refine h226.push hc (pc := 0x32f4) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 2278 (by decide +kernel) rfl fun s227 h227 => ?_
  refine h227.shl hc (pc := 0x32f6) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 2281 rfl fun s228 h228 => ?_
  refine h228.bin hc (op := .sub) rfl (pc := 0x32f7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 2284 rfl fun s229 h229 => ?_
  refine h229.push hc (pc := 0x32f8) [0x33, 0x03] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3303 2287 (by decide +kernel) rfl fun s230 h230 => ?_
  exact k _ _ hG207 hG207' h230

/-- Steps 230 to 253 (pc `0x32fb` to `0x2664`, 24 steps, 2209 gas): 2 `MSTORE`, `KECCAK256`,
  `SLOAD`. -/
theorem bo2 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Rd : Reads W ctx v) (F :
  Facts v) (h0 : m0.size = 192)
    (h230 : Sh W s [0x3303, 0xffffffffffffffffffffffffffffffffffffffff, v.cw, v.t, 0xff, 0x1c6e,
      v.t, 0xad0b27fb]
      (om5 m0 v) G 2287)
    (hg : 4496 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [0x0, 0x2b5, 0x3303, (U256.and v.ow
      0xffffffffffffffffffffffffffffffffffffffff), 0xffffffffffffffffffffffffffffffffffffffff,
      v.cw, 0x3325, 0xff, 0x1c6e, v.t, 0xad0b27fb]
      (om7 m0 v) G' 4496 → Reach ⟨0x2664, ctx, s'⟩ P) :
    Reach ⟨0x32fb, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h230.push hc (pc := 0x32fb) [0x33, 0x25] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3325 2290 (by decide +kernel) rfl fun s231 h231 => ?_
  refine h231.swap hc 3 (S' := [v.t, 0x3303, 0xffffffffffffffffffffffffffffffffffffffff, v.cw,
    0x3325, 0xff, 0x1c6e, v.t, 0xad0b27fb]) rfl (pc := 0x32fe) (nextAt_trie (by decide +kernel))
    (by omega) 2293 rfl fun s232 h232 => ?_
  refine h232.push hc (pc := 0x32ff) [0x26, 0x48] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2648 2296 (by decide +kernel) rfl fun s233 h233 => ?_
  refine h233.jump hc (pc := 0x3302) (jumpAt_trie (by decide +kernel)) jd2648 (by omega) 0x2648
    2304 (by decide +kernel) rfl fun s234 h234 => ?_
  refine h234.jumpdest hc (pc := 0x2648) (jumpAt_trie (by decide +kernel)) (by omega) 2305 rfl fun
    s235 h235 => ?_
  refine h235.push0 hc (pc := 0x2649) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 2307 rfl fun s236 h236 => ?_
  refine h236.mstore hc (pc := 0x264a) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(om5_size m0 v h0)]; decide +kernel) (by omega) 2310
    rfl fun s237 h237m => ?_
  have h237 := h237m.mem_eq (m' := (om6 m0 v)) rfl
  refine h237.push hc (pc := 0x264b) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 2313 (by decide +kernel) rfl fun s238 h238 => ?_
  refine h238.push hc (pc := 0x264d) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 2316 (by decide +kernel) rfl fun s239 h239 => ?_
  refine h239.mstore hc (pc := 0x264f) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(om6_size m0 v h0)]; decide +kernel) (by omega) 2319
    rfl fun s240 h240m => ?_
  have h240 := h240m.mem_eq (m' := (om7 m0 v)) rfl
  refine h240.push hc (pc := 0x2650) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 2322 (by decide +kernel) rfl fun s241 h241 => ?_
  refine h241.push hc (pc := 0x2652) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 2325 (by decide +kernel) rfl fun s242 h242 => ?_
  refine h242.push hc (pc := 0x2654) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 2328 (by decide +kernel) rfl fun s243 h243 => ?_
  refine h243.shl hc (pc := 0x2656) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 2331 rfl fun s244 h244 => ?_
  refine h244.bin hc (op := .sub) rfl (pc := 0x2657) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 2334 rfl fun s245 h245 => ?_
  refine h245.push hc (pc := 0x2658) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 2337 (by decide +kernel) rfl fun s246 h246 => ?_
  refine h246.push0 hc (pc := 0x265a) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 2339 rfl fun s247 h247 => ?_
  refine h247.keccak hc (pc := 0x265b) (nextAt_trie (by decide +kernel))
    (by rw [(om7_size m0 v h0)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (keccakTwoWords v.t 0x2) (scratch_hash _ _ _ (om7_w0 m0 v) (om7_w20 m0 v)) 2381 rfl fun s248
      h248 => ?_
  refine h248.sload hc (pc := 0x265c) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 4481 rfl fun s249 G249 hG249 hG249' h249r => ?_
  have h249 := h249r.top_eq Rd.owner
  refine h249.bin hc (op := .and) rfl (pc := 0x265d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff) rfl 4484 rfl fun s250 h250 => ?_
  refine h250.swap hc 0 (S' := [0x3303, (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff),
    0xffffffffffffffffffffffffffffffffffffffff, v.cw, 0x3325, 0xff, 0x1c6e, v.t, 0xad0b27fb]) rfl
    (pc := 0x265e) (nextAt_trie (by decide +kernel))
    (by omega) 4487 rfl fun s251 h251 => ?_
  refine h251.push hc (pc := 0x265f) [0x02, 0xb5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2b5 4490 (by decide +kernel) rfl fun s252 h252 => ?_
  refine h252.dup hc 2 (v := (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff)) rfl
    (pc := 0x2662) (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 4493 rfl
    fun s253 h253 => ?_
  refine h253.un hc (op := .iszero) rfl (pc := 0x2663) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 F.ownerNZ 4496 rfl fun s254 h254 => ?_
  exact k _ _ hG249 hG249' h254

/-- Steps 254 to 277 (pc `0x2664` to `0x3317`, 24 steps, 125 gas): 2 `MSTORE`, `KECCAK256`. -/
theorem bo3 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 192)
    (h254 : Sh W s [0x0, 0x2b5, 0x3303, (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff),
      0xffffffffffffffffffffffffffffffffffffffff, v.cw, 0x3325, 0xff, 0x1c6e, v.t, 0xad0b27fb]
      (om7 m0 v) G 4496)
    (hg : 4621 ≤ G)
    (k : ∀ s', Sh W s' [0xa0, 0x1, 0x1, v.cw, v.opInner, 0x3325, 0xff, 0x1c6e, v.t, 0xad0b27fb]
      (om9 m0 v) G 4621 → Reach ⟨0x3317, ctx, s'⟩ P) :
    Reach ⟨0x2664, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h254.un hc (op := .iszero) rfl (pc := 0x2664) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 4499 rfl fun s255 h255 => ?_
  refine h255.push hc (pc := 0x2665) [0x25, 0xe3] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x25e3 4502 (by decide +kernel) rfl fun s256 h256 => ?_
  refine h256.jump hc (pc := 0x2668) (jumpAt_trie (by decide +kernel)) jd25e3 (by omega) 0x25e3
    4510 (by decide +kernel) rfl fun s257 h257 => ?_
  refine h257.jumpdest hc (pc := 0x25e3) (jumpAt_trie (by decide +kernel)) (by omega) 4511 rfl fun
    s258 h258 => ?_
  refine h258.un hc (op := .iszero) rfl (pc := 0x25e4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 4514 rfl fun s259 h259 => ?_
  refine h259.push hc (pc := 0x25e5) [0x25, 0xea] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x25ea 4517 (by decide +kernel) rfl fun s260 h260 => ?_
  refine h260.jumpi_fall hc (pc := 0x25e8) (jumpAt_trie (by decide +kernel)) (by omega) 4527 rfl
    fun s261 h261 => ?_
  refine h261.jump hc (pc := 0x25e9) (jumpAt_trie (by decide +kernel)) jd2b5 (by omega) 0x2b5 4535
    (by decide +kernel) rfl fun s262 h262 => ?_
  refine h262.jumpdest hc (pc := 0x2b5) (jumpAt_trie (by decide +kernel)) (by omega) 4536 rfl fun
    s263 h263 => ?_
  refine h263.jump hc (pc := 0x2b6) (jumpAt_trie (by decide +kernel)) jd3303 (by omega) 0x3303 4544
    (by decide +kernel) rfl fun s264 h264 => ?_
  refine h264.jumpdest hc (pc := 0x3303) (jumpAt_trie (by decide +kernel)) (by omega) 4545 rfl fun
    s265 h265 => ?_
  refine h265.bin hc (op := .and) rfl (pc := 0x3304) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffffffffffff) rfl 4548 rfl fun s266 h266 => ?_
  refine h266.push0 hc (pc := 0x3305) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 4550 rfl fun s267 h267 => ?_
  refine h267.mstore hc (pc := 0x3306) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(om7_size m0 v h0)]; decide +kernel) (by omega) 4553
    rfl fun s268 h268m => ?_
  have h268 := h268m.mem_eq (m' := (om8 m0 v)) rfl
  refine h268.push hc (pc := 0x3307) [0x05] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x5 4556 (by decide +kernel) rfl fun s269 h269 => ?_
  refine h269.push hc (pc := 0x3309) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 4559 (by decide +kernel) rfl fun s270 h270 => ?_
  refine h270.mstore hc (pc := 0x330b) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(om8_size m0 v h0)]; decide +kernel) (by omega) 4562
    rfl fun s271 h271m => ?_
  have h271 := h271m.mem_eq (m' := (om9 m0 v)) rfl
  refine h271.push hc (pc := 0x330c) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 4565 (by decide +kernel) rfl fun s272 h272 => ?_
  refine h272.push0 hc (pc := 0x330e) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 4567 rfl fun s273 h273 => ?_
  refine h273.keccak hc (pc := 0x330f) (nextAt_trie (by decide +kernel))
    (by rw [(om9_size m0 v h0)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    v.opInner (scratch_hash _ _ _ (om9_w0 m0 v) (om9_w20 m0 v)) 4609 rfl fun s274 h274 => ?_
  refine h274.swap hc 0 (S' := [v.cw, v.opInner, 0x3325, 0xff, 0x1c6e, v.t, 0xad0b27fb]) rfl
    (pc := 0x3310) (nextAt_trie (by decide +kernel))
    (by omega) 4612 rfl fun s275 h275 => ?_
  refine h275.push hc (pc := 0x3311) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 4615 (by decide +kernel) rfl fun s276 h276 => ?_
  refine h276.push hc (pc := 0x3313) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 4618 (by decide +kernel) rfl fun s277 h277 => ?_
  refine h277.push hc (pc := 0x3315) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 4621 (by decide +kernel) rfl fun s278 h278 => ?_
  exact k _ h278

/-- Steps 278 to 296 (pc `0x3317` to `0x1c70`, 19 steps, 2197 gas): 2 `MSTORE`, `KECCAK256`,
  `SLOAD`. -/
theorem bo4 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Rd : Reads W ctx v) (B :
  IsOperator v) (h0 : m0.size = 192)
    (h278 : Sh W s [0xa0, 0x1, 0x1, v.cw, v.opInner, 0x3325, 0xff, 0x1c6e, v.t, 0xad0b27fb]
      (om9 m0 v) G 4621)
    (hg : 6818 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [0x0, v.t, 0xad0b27fb]
      (om11 m0 v) G' 6818 → Reach ⟨0x1c70, ctx, s'⟩ P) :
    Reach ⟨0x3317, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h278.shl hc (pc := 0x3317) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 4624 rfl fun s279 h279 => ?_
  refine h279.bin hc (op := .sub) rfl (pc := 0x3318) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 4627 rfl fun s280 h280 => ?_
  refine h280.bin hc (op := .and) rfl (pc := 0x3319) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.cw) rfl 4630 rfl fun s281 h281 => ?_
  refine h281.push0 hc (pc := 0x331a) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 4632 rfl fun s282 h282 => ?_
  refine h282.mstore hc (pc := 0x331b) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(om9_size m0 v h0)]; decide +kernel) (by omega) 4635
    rfl fun s283 h283m => ?_
  have h283 := h283m.mem_eq (m' := (om10 m0 v)) rfl
  refine h283.push hc (pc := 0x331c) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 4638 (by decide +kernel) rfl fun s284 h284 => ?_
  refine h284.mstore hc (pc := 0x331e) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(om10_size m0 v h0)]; decide +kernel) (by omega) 4641
    rfl fun s285 h285m => ?_
  have h285 := h285m.mem_eq (m' := (om11 m0 v)) rfl
  refine h285.push hc (pc := 0x331f) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 4644 (by decide +kernel) rfl fun s286 h286 => ?_
  refine h286.push0 hc (pc := 0x3321) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 4646 rfl fun s287 h287 => ?_
  refine h287.keccak hc (pc := 0x3322) (nextAt_trie (by decide +kernel))
    (by rw [(om11_size m0 v h0)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (keccakTwoWords (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.cw) v.opInner)
      (scratch_hash _ _ _ (om11_w0 m0 v) (om11_w20 m0 v)) 4688 rfl fun s288 h288 => ?_
  refine h288.swap hc 0 (S' := [0x3325, (keccakTwoWords (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.cw) v.opInner), 0xff, 0x1c6e, v.t, 0xad0b27fb])
    rfl (pc := 0x3323) (nextAt_trie (by decide +kernel))
    (by omega) 4691 rfl fun s289 h289 => ?_
  refine h289.jump hc (pc := 0x3324) (jumpAt_trie (by decide +kernel)) jd3325 (by omega) 0x3325
    4699 (by decide +kernel) rfl fun s290 h290 => ?_
  refine h290.jumpdest hc (pc := 0x3325) (jumpAt_trie (by decide +kernel)) (by omega) 4700 rfl fun
    s291 h291 => ?_
  refine h291.sload hc (pc := 0x3326) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 6800 rfl fun s292 G292 hG292 hG292' h292r => ?_
  have h292 := h292r.top_eq Rd.operator
  refine h292.bin hc (op := .and) rfl (pc := 0x3327) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and v.opw 0xff) rfl 6803 rfl fun s293 h293 => ?_
  refine h293.swap hc 0 (S' := [0x1c6e, (U256.and v.opw 0xff), v.t, 0xad0b27fb]) rfl (pc := 0x3328)
    (nextAt_trie (by decide +kernel))
    (by omega) 6806 rfl fun s294 h294 => ?_
  refine h294.jump hc (pc := 0x3329) (jumpAt_trie (by decide +kernel)) jd1c6e (by omega) 0x1c6e
    6814 (by decide +kernel) rfl fun s295 h295 => ?_
  refine h295.jumpdest hc (pc := 0x1c6e) (jumpAt_trie (by decide +kernel)) (by omega) 6815 rfl fun
    s296 h296 => ?_
  refine h296.un hc (op := .iszero) rfl (pc := 0x1c6f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 B.opr 6818 rfl fun s297 h297 => ?_
  exact k _ _ hG292 hG292' h297

/-- Steps 200 to 223 (pc `0x1c70` to `0x317a`, 24 steps, 119 gas): 2 `MSTORE`, `KECCAK256`. -/
theorem ta0 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 192)
    (h200 : Sh W s [0x0, v.t, 0xad0b27fb]
      m0 G 0)
    (hg : 119 ≤ G)
    (k : ∀ s', Sh W s' [0xb3b, (keccakTwoWords v.t 0x7), 0x317b,
      0xffffffffffffffffffffffffffffffffffffffff, v.t, 0x20, 0xad0b27fb]
      (tm2 m0 v) G 119 → Reach ⟨0x317a, ctx, s'⟩ P) :
    Reach ⟨0x1c70, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h200.push hc (pc := 0x1c70) [0x10, 0x2b] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x102b 3 (by decide +kernel) rfl fun s201 h201 => ?_
  refine h201.jumpi_fall hc (pc := 0x1c73) (jumpAt_trie (by decide +kernel)) (by omega) 13 rfl fun
    s202 h202 => ?_
  refine h202.push hc (pc := 0x1c74) [0x00, 0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 16 (by decide +kernel) rfl fun s203 h203 => ?_
  refine h203.swap hc 0 (S' := [v.t, 0x20, 0xad0b27fb]) rfl (pc := 0x1c77)
    (nextAt_trie (by decide +kernel))
    (by omega) 19 rfl fun s204 h204 => ?_
  refine h204.push hc (pc := 0x1c78) [0x31, 0x5e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x315e 22 (by decide +kernel) rfl fun s205 h205 => ?_
  refine h205.jump hc (pc := 0x1c7b) (jumpAt_trie (by decide +kernel)) jd315e (by omega) 0x315e 30
    (by decide +kernel) rfl fun s206 h206 => ?_
  refine h206.jumpdest hc (pc := 0x315e) (jumpAt_trie (by decide +kernel)) (by omega) 31 rfl fun
    s207 h207 => ?_
  refine h207.push hc (pc := 0x315f) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 34 (by decide +kernel) rfl fun s208 h208 => ?_
  refine h208.push hc (pc := 0x3161) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 37 (by decide +kernel) rfl fun s209 h209 => ?_
  refine h209.push hc (pc := 0x3163) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 40 (by decide +kernel) rfl fun s210 h210 => ?_
  refine h210.shl hc (pc := 0x3165) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 43 rfl fun s211 h211 => ?_
  refine h211.bin hc (op := .sub) rfl (pc := 0x3166) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 46 rfl fun s212 h212 => ?_
  refine h212.push hc (pc := 0x3167) [0x31, 0x7b] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x317b 49 (by decide +kernel) rfl fun s213 h213 => ?_
  refine h213.push hc (pc := 0x316a) [0x0b, 0x3b] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xb3b 52 (by decide +kernel) rfl fun s214 h214 => ?_
  refine h214.dup hc 3 (v := v.t) rfl (pc := 0x316d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 55 rfl fun s215 h215 => ?_
  refine h215.push0 hc (pc := 0x316e) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 57 rfl fun s216 h216 => ?_
  refine h216.mstore hc (pc := 0x316f) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [h0]; decide +kernel) (by omega) 60
    rfl fun s217 h217m => ?_
  have h217 := h217m.mem_eq (m' := (tm1 m0 v)) rfl
  refine h217.push hc (pc := 0x3170) [0x07] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x7 63 (by decide +kernel) rfl fun s218 h218 => ?_
  refine h218.push hc (pc := 0x3172) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 66 (by decide +kernel) rfl fun s219 h219 => ?_
  refine h219.mstore hc (pc := 0x3174) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(tm1_size m0 v h0)]; decide +kernel) (by omega) 69
    rfl fun s220 h220m => ?_
  have h220 := h220m.mem_eq (m' := (tm2 m0 v)) rfl
  refine h220.push hc (pc := 0x3175) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 72 (by decide +kernel) rfl fun s221 h221 => ?_
  refine h221.push0 hc (pc := 0x3177) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 74 rfl fun s222 h222 => ?_
  refine h222.keccak hc (pc := 0x3178) (nextAt_trie (by decide +kernel))
    (by rw [(tm2_size m0 v h0)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (keccakTwoWords v.t 0x7) (scratch_hash _ _ _ (tm2_w0 m0 v) (tm2_w20 m0 v)) 116 rfl fun s223
      h223 => ?_
  refine h223.swap hc 0 (S' := [0xb3b, (keccakTwoWords v.t 0x7), 0x317b,
    0xffffffffffffffffffffffffffffffffffffffff, v.t, 0x20, 0xad0b27fb]) rfl (pc := 0x3179)
    (nextAt_trie (by decide +kernel))
    (by omega) 119 rfl fun s224 h224 => ?_
  exact k _ h224

/-- Steps 224 to 247 (pc `0x317a` to `0x318c`, 24 steps, 2181 gas): `SLOAD`, `MSTORE`. -/
theorem ta1 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Rd : Reads W ctx v) (F :
  Facts v) (h0 : m0.size = 192)
    (h224 : Sh W s [0xb3b, (keccakTwoWords v.t 0x7), 0x317b,
      0xffffffffffffffffffffffffffffffffffffffff, v.t, 0x20, 0xad0b27fb]
      (tm2 m0 v) G 119)
    (hg : 2300 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [0x20, 0x9, 0x0, v.t, (U256.and (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
      0x20, 0xad0b27fb]
      (tm3 m0 v) G' 2300 → Reach ⟨0x318c, ctx, s'⟩ P) :
    Reach ⟨0x317a, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h224.jump hc (pc := 0x317a) (jumpAt_trie (by decide +kernel)) jdb3b (by omega) 0xb3b 127
    (by decide +kernel) rfl fun s225 h225 => ?_
  refine h225.jumpdest hc (pc := 0xb3b) (jumpAt_trie (by decide +kernel)) (by omega) 128 rfl fun
    s226 h226 => ?_
  refine h226.sload hc (pc := 0xb3c) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 2228 rfl fun s227 G227 hG227 hG227' h227r => ?_
  have h227 := h227r.top_eq Rd.sub
  refine h227.push hc (pc := 0xb3d) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 2231 (by decide +kernel) rfl fun s228 h228 => ?_
  refine h228.push hc (pc := 0xb3f) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 2234 (by decide +kernel) rfl fun s229 h229 => ?_
  refine h229.push hc (pc := 0xb41) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 2237 (by decide +kernel) rfl fun s230 h230 => ?_
  refine h230.shl hc (pc := 0xb43) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 2240 rfl fun s231 h231 => ?_
  refine h231.bin hc (op := .sub) rfl (pc := 0xb44) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 2243 rfl fun s232 h232 => ?_
  refine h232.bin hc (op := .and) rfl (pc := 0xb45) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw) rfl 2246 rfl fun s233 h233 => ?_
  refine h233.swap hc 0 (S' := [0x317b, (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw),
    0xffffffffffffffffffffffffffffffffffffffff, v.t, 0x20, 0xad0b27fb]) rfl (pc := 0xb46)
    (nextAt_trie (by decide +kernel))
    (by omega) 2249 rfl fun s234 h234 => ?_
  refine h234.jump hc (pc := 0xb47) (jumpAt_trie (by decide +kernel)) jd317b (by omega) 0x317b 2257
    (by decide +kernel) rfl fun s235 h235 => ?_
  refine h235.jumpdest hc (pc := 0x317b) (jumpAt_trie (by decide +kernel)) (by omega) 2258 rfl fun
    s236 h236 => ?_
  refine h236.bin hc (op := .and) rfl (pc := 0x317c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff) rfl 2261 rfl fun s237 h237 => ?_
  refine h237.swap hc 0 (S' := [v.t, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff
    v.sw) 0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]) rfl (pc := 0x317d)
    (nextAt_trie (by decide +kernel))
    (by omega) 2264 rfl fun s238 h238 => ?_
  refine h238.dup hc 1 (v := (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
    0xffffffffffffffffffffffffffffffffffffffff)) rfl (pc := 0x317e)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 2267 rfl fun s239 h239 =>
    ?_
  refine h239.un hc (op := .iszero) rfl (pc := 0x317f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 F.subNZ 2270 rfl fun s240 h240 => ?_
  refine h240.push hc (pc := 0x3180) [0x32, 0x8e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x328e 2273 (by decide +kernel) rfl fun s241 h241 => ?_
  refine h241.jumpi_fall hc (pc := 0x3183) (jumpAt_trie (by decide +kernel)) (by omega) 2283 rfl
    fun s242 h242 => ?_
  refine h242.push0 hc (pc := 0x3184) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 2285 rfl fun s243 h243 => ?_
  refine h243.dup hc 1 (v := v.t) rfl (pc := 0x3185) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 2288 rfl fun s244 h244 => ?_
  refine h244.dup hc 1 (v := 0x0) rfl (pc := 0x3186) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 2291 rfl fun s245 h245 => ?_
  refine h245.mstore hc (pc := 0x3187) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(tm2_size m0 v h0)]; decide +kernel) (by omega) 2294
    rfl fun s246 h246m => ?_
  have h246 := h246m.mem_eq (m' := (tm3 m0 v)) rfl
  refine h246.push hc (pc := 0x3188) [0x09] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x9 2297 (by decide +kernel) rfl fun s247 h247 => ?_
  refine h247.push hc (pc := 0x318a) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 2300 (by decide +kernel) rfl fun s248 h248 => ?_
  exact k _ _ hG227 hG227' h248

/-- Steps 248 to 256 (pc `0x318c` to `0x31b6`, 9 steps, 2163 gas): `MSTORE`, `KECCAK256`, `SLOAD`.
  -/
theorem ta2 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Rd : Reads W ctx v) (h0 :
  m0.size = 192)
    (h248 : Sh W s [0x20, 0x9, 0x0, v.t, (U256.and (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
      0x20, 0xad0b27fb]
      (tm3 m0 v) G 2300)
    (hg : 4463 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [(keccakTwoWords v.t 0x9), (U256.and
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00 v.info), v.t, (U256.and
      (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm4 m0 v) G' 4463 → Reach ⟨0x31b6, ctx, s'⟩ P) :
    Reach ⟨0x318c, ctx, s⟩ P := by
  have hc := R.code
  refine h248.mstore hc (pc := 0x318c) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(tm3_size m0 v h0)]; decide +kernel) (by omega) 2303
    rfl fun s249 h249m => ?_
  have h249 := h249m.mem_eq (m' := (tm4 m0 v)) rfl
  refine h249.push hc (pc := 0x318d) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 2306 (by decide +kernel) rfl fun s250 h250 => ?_
  refine h250.swap hc 0 (S' := [0x0, 0x40, v.t, (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
    0x20, 0xad0b27fb]) rfl (pc := 0x318f) (nextAt_trie (by decide +kernel))
    (by omega) 2309 rfl fun s251 h251 => ?_
  refine h251.keccak hc (pc := 0x3190) (nextAt_trie (by decide +kernel))
    (by rw [(tm4_size m0 v h0)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (keccakTwoWords v.t 0x9) (scratch_hash _ _ _ (tm4_w0 m0 v) (tm4_w20 m0 v)) 2351 rfl fun s252
      h252 => ?_
  refine h252.dup hc 0 (v := (keccakTwoWords v.t 0x9)) rfl (pc := 0x3191)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 2354 rfl fun s253 h253 =>
    ?_
  refine h253.sload hc (pc := 0x3192) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 4454 rfl fun s254 G254 hG254 hG254' h254r => ?_
  have h254 := h254r.top_eq Rd.info
  refine h254.push hc (pc := 0x3193) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0x00] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00 4457 (by decide +kernel) rfl
      fun s255 h255 => ?_
  refine h255.bin hc (op := .and) rfl (pc := 0x31b4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00 v.info) rfl 4460
      rfl fun s256 h256 => ?_
  refine h256.swap hc 0 (S' := [(keccakTwoWords v.t 0x9), (U256.and
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00 v.info), v.t, (U256.and
    (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
    0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]) rfl (pc := 0x31b5)
    (nextAt_trie (by decide +kernel))
    (by omega) 4463 rfl fun s257 h257 => ?_
  exact k _ _ hG254 hG254' h257

/-- Steps 258 to 276 (pc `0x31b7` to `0xc7c`, 19 steps, 2194 gas): 2 `MSTORE`, `KECCAK256`,
  `SLOAD`. -/
theorem tb0 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Re : Reads1 W ctx v) (h0 :
  m0.size = 192)
    (h258 : Sh W s [v.t, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm4 m0 v) G 0)
    (hg : 2194 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [(keccakTwoWords v.t 0x7), (U256.and
      0xffffffffffffffffffffffff0000000000000000000000000000000000000000 v.sw2), 0x31cb, v.t,
      (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm6 m0 v) G' 2194 → Reach ⟨0xc7c, ctx, s'⟩ P) :
    Reach ⟨0x31b7, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h258.push hc (pc := 0x31b7) [0x31, 0xcb] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x31cb 3 (by decide +kernel) rfl fun s259 h259 => ?_
  refine h259.push hc (pc := 0x31ba) [0x0c, 0x56] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xc56 6 (by decide +kernel) rfl fun s260 h260 => ?_
  refine h260.dup hc 2 (v := v.t) rfl (pc := 0x31bd) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9 rfl fun s261 h261 => ?_
  refine h261.push0 hc (pc := 0x31be) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 11 rfl fun s262 h262 => ?_
  refine h262.mstore hc (pc := 0x31bf) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(tm4_size m0 v h0)]; decide +kernel) (by omega) 14
    rfl fun s263 h263m => ?_
  have h263 := h263m.mem_eq (m' := (tm5 m0 v)) rfl
  refine h263.push hc (pc := 0x31c0) [0x07] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x7 17 (by decide +kernel) rfl fun s264 h264 => ?_
  refine h264.push hc (pc := 0x31c2) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 20 (by decide +kernel) rfl fun s265 h265 => ?_
  refine h265.mstore hc (pc := 0x31c4) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(tm5_size m0 v h0)]; decide +kernel) (by omega) 23
    rfl fun s266 h266m => ?_
  have h266 := h266m.mem_eq (m' := (tm6 m0 v)) rfl
  refine h266.push hc (pc := 0x31c5) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 26 (by decide +kernel) rfl fun s267 h267 => ?_
  refine h267.push0 hc (pc := 0x31c7) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 28 rfl fun s268 h268 => ?_
  refine h268.keccak hc (pc := 0x31c8) (nextAt_trie (by decide +kernel))
    (by rw [(tm6_size m0 v h0)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (keccakTwoWords v.t 0x7) (scratch_hash _ _ _ (tm6_w0 m0 v) (tm6_w20 m0 v)) 70 rfl fun s269 h269
      => ?_
  refine h269.swap hc 0 (S' := [0xc56, (keccakTwoWords v.t 0x7), 0x31cb, v.t, (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
    0x20, 0xad0b27fb]) rfl (pc := 0x31c9) (nextAt_trie (by decide +kernel))
    (by omega) 73 rfl fun s270 h270 => ?_
  refine h270.jump hc (pc := 0x31ca) (jumpAt_trie (by decide +kernel)) jdc56 (by omega) 0xc56 81
    (by decide +kernel) rfl fun s271 h271 => ?_
  refine h271.jumpdest hc (pc := 0xc56) (jumpAt_trie (by decide +kernel)) (by omega) 82 rfl fun
    s272 h272 => ?_
  refine h272.dup hc 0 (v := (keccakTwoWords v.t 0x7)) rfl (pc := 0xc57)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 85 rfl fun s273 h273 => ?_
  refine h273.sload hc (pc := 0xc58) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 2185 rfl fun s274 G274 hG274 hG274' h274r => ?_
  have h274 := h274r.top_eq Re.sub2
  refine h274.push hc (pc := 0xc59) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffff0000000000000000000000000000000000000000 2188 (by decide +kernel) rfl
      fun s275 h275 => ?_
  refine h275.bin hc (op := .and) rfl (pc := 0xc7a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and 0xffffffffffffffffffffffff0000000000000000000000000000000000000000 v.sw2) rfl 2191
      rfl fun s276 h276 => ?_
  refine h276.swap hc 0 (S' := [(keccakTwoWords v.t 0x7), (U256.and
    0xffffffffffffffffffffffff0000000000000000000000000000000000000000 v.sw2), 0x31cb, v.t,
    (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
    0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]) rfl (pc := 0xc7b)
    (nextAt_trie (by decide +kernel))
    (by omega) 2194 rfl fun s277 h277 => ?_
  exact k _ _ hG274 hG274' h277

/-- Steps 278 to 280 (pc `0xc7d` to `0x31cd`, 3 steps, 12 gas). -/
theorem tc0 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v)
    (h278 : Sh W s [0x31cb, v.t, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff
      v.sw) 0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm6 m0 v) G 0)
    (hg : 12 ≤ G)
    (k : ∀ s', Sh W s' [(U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), v.t, (U256.and (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
      0x20, 0xad0b27fb]
      (tm6 m0 v) G 12 → Reach ⟨0x31cd, ctx, s'⟩ P) :
    Reach ⟨0xc7d, ctx, s⟩ P := by
  have hc := R.code
  refine h278.jump hc (pc := 0xc7d) (jumpAt_trie (by decide +kernel)) jd31cb (by omega) 0x31cb 8
    (by decide +kernel) rfl fun s279 h279 => ?_
  refine h279.jumpdest hc (pc := 0x31cb) (jumpAt_trie (by decide +kernel)) (by omega) 9 rfl fun
    s280 h280 => ?_
  refine h280.dup hc 1 (v := (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
    0xffffffffffffffffffffffffffffffffffffffff)) rfl (pc := 0x31cc)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 12 rfl fun s281 h281 => ?_
  exact k _ h281

/-- Steps 284 to 292 (pc `0x31f8` to `0x3223`, 9 steps, 31 gas): `GAS`. -/
theorem td0 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (GASLT : U256.ltCheck (G -
  3).toU256 0x249f0 = 0x0)
    (h284 : Sh W s [v.t, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm6 m0 v) G 0)
    (hg : 31 ≤ G)
    (k : ∀ s', Sh W s' [(U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), 0x249f0, v.t, (U256.and (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
      0x20, 0xad0b27fb]
      (tm6 m0 v) G 31 → Reach ⟨0x3223, ctx, s'⟩ P) :
    Reach ⟨0x31f8, ctx, s⟩ P := by
  have hc := R.code
  refine h284.jumpdest hc (pc := 0x31f8) (jumpAt_trie (by decide +kernel)) (by omega) 1 rfl fun
    s285 h285 => ?_
  refine h285.gasop hc (pc := 0x31f9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 3 rfl fun s286 h286 => ?_
  refine h286.push hc (pc := 0x31fa) [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x02, 0x49, 0xf0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x249f0 6 (by decide +kernel) rfl fun s287 h287 => ?_
  refine h287.dup hc 0 (v := 0x249f0) rfl (pc := 0x321b) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9 rfl fun s288 h288 => ?_
  refine h288.swap hc 1 (S' := [(G - 3).toU256, 0x249f0, 0x249f0, v.t, (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
    0x20, 0xad0b27fb]) rfl (pc := 0x321c) (nextAt_trie (by decide +kernel))
    (by omega) 12 rfl fun s289 h289 => ?_
  refine h289.bin hc (op := .lt) rfl (pc := 0x321d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 GASLT 15 rfl fun s290 h290 => ?_
  refine h290.push hc (pc := 0x321e) [0x32, 0x89] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3289 18 (by decide +kernel) rfl fun s291 h291 => ?_
  refine h291.jumpi_fall hc (pc := 0x3221) (jumpAt_trie (by decide +kernel)) (by omega) 28 rfl fun
    s292 h292 => ?_
  refine h292.dup hc 2 (v := (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
    0xffffffffffffffffffffffffffffffffffffffff)) rfl (pc := 0x3222)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 31 rfl fun s293 h293 => ?_
  exact k _ h293

/-- Steps 297 to 320 (pc `0x3229` to `0x3266`, 24 steps, 74 gas): `MLOAD`, 2 `MSTORE`. -/
theorem te0 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 192) (hfp :
  m0.wordAt (U256.toNat 0x40) = 0xa0)
    (h297 : Sh W s [0x249f0, v.t, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff
      v.sw) 0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm6 m0 v) G 0)
    (hg : 74 ≤ G)
    (k : ∀ s', Sh W s' [0x3267, 0xc4, 0xa0, (U256.and (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
      0x0, 0xa0, 0x249f0, 0xa0, 0x0, 0xa0, v.t, (U256.and (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
      0x20, 0xad0b27fb]
      (tm8 m0 v) G 74 → Reach ⟨0x3266, ctx, s'⟩ P) :
    Reach ⟨0x3229, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h297.push0 hc (pc := 0x3229) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 2 rfl fun s298 h298 => ?_
  refine h298.push hc (pc := 0x322a) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 5 (by decide +kernel) rfl fun s299 h299 => ?_
  refine h299.mload hc (pc := 0x322c) (nextAt_trie (by decide +kernel))
    (by rw [(tm6_size m0 v h0)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0xa0 (tm6_w40 m0 v hfp) 8 rfl fun s300 h300 => ?_
  refine h300.dup hc 0 (v := 0xa0) rfl (pc := 0x322d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 11 rfl fun s301 h301 => ?_
  refine h301.swap hc 2 (S' := [0x249f0, 0xa0, 0x0, 0xa0, v.t, (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
    0x20, 0xad0b27fb]) rfl (pc := 0x322e) (nextAt_trie (by decide +kernel))
    (by omega) 14 rfl fun s302 h302 => ?_
  refine h302.push hc (pc := 0x322f) [0xaf, 0x45, 0xdd, 0x14, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xaf45dd1400000000000000000000000000000000000000000000000000000000 17 (by decide +kernel) rfl
      fun s303 h303 => ?_
  refine h303.dup hc 2 (v := 0xa0) rfl (pc := 0x3250) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 20 rfl fun s304 h304 => ?_
  refine h304.mstore hc (pc := 0x3251) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(tm6_size m0 v h0)]; decide +kernel) (by omega) 23
    rfl fun s305 h305m => ?_
  have h305 := h305m.mem_eq (m' := (tm7 m0 v)) rfl
  refine h305.dup hc 1 (v := 0xa0) rfl (pc := 0x3252) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 26 rfl fun s306 h306 => ?_
  refine h306.dup hc 3 (v := 0x0) rfl (pc := 0x3253) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 29 rfl fun s307 h307 => ?_
  refine h307.dup hc 7 (v := (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
    0xffffffffffffffffffffffffffffffffffffffff)) rfl (pc := 0x3254)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 32 rfl fun s308 h308 => ?_
  refine h308.dup hc 2 (v := 0xa0) rfl (pc := 0x3255) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 35 rfl fun s309 h309 => ?_
  refine h309.push hc (pc := 0x3256) [0x32, 0x67] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3267 38 (by decide +kernel) rfl fun s310 h310 => ?_
  refine h310.dup hc 9 (v := v.t) rfl (pc := 0x3259) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 41 rfl fun s311 h311 => ?_
  refine h311.push hc (pc := 0x325a) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 44 (by decide +kernel) rfl fun s312 h312 => ?_
  refine h312.dup hc 3 (v := 0xa0) rfl (pc := 0x325c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 47 rfl fun s313 h313 => ?_
  refine h313.bin hc (op := .add) rfl (pc := 0x325d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa4 (by decide +kernel) 50 rfl fun s314 h314 => ?_
  refine h314.swap hc 1 (S' := [0x3267, v.t, 0xa4, 0xa0, (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
    0x0, 0xa0, 0x249f0, 0xa0, 0x0, 0xa0, v.t, (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
    0x20, 0xad0b27fb]) rfl (pc := 0x325e) (nextAt_trie (by decide +kernel))
    (by omega) 53 rfl fun s315 h315 => ?_
  refine h315.swap hc 0 (S' := [v.t, 0x3267, 0xa4, 0xa0, (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
    0x0, 0xa0, 0x249f0, 0xa0, 0x0, 0xa0, v.t, (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
    0x20, 0xad0b27fb]) rfl (pc := 0x325f) (nextAt_trie (by decide +kernel))
    (by omega) 56 rfl fun s316 h316 => ?_
  refine h316.push hc (pc := 0x3260) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 59 (by decide +kernel) rfl fun s317 h317 => ?_
  refine h317.dup hc 3 (v := 0xa4) rfl (pc := 0x3262) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 62 rfl fun s318 h318 => ?_
  refine h318.bin hc (op := .add) rfl (pc := 0x3263) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xc4 (by decide +kernel) 65 rfl fun s319 h319 => ?_
  refine h319.swap hc 2 (S' := [0xa4, v.t, 0x3267, 0xc4, 0xa0, (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
    0x0, 0xa0, 0x249f0, 0xa0, 0x0, 0xa0, v.t, (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
    0x20, 0xad0b27fb]) rfl (pc := 0x3264) (nextAt_trie (by decide +kernel))
    (by omega) 68 rfl fun s320 h320 => ?_
  refine h320.mstore hc (pc := 0x3265) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm7_size m0 v h0)]; decide +kernel) (by omega) 74
    rfl fun s321 h321m => ?_
  have h321 := h321m.mem_eq (m' := (tm8 m0 v)) rfl
  exact k _ h321

/-- Steps 321 to 324 (pc `0x3266` to `0x326a`, 4 steps, 15 gas). -/
theorem te1 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v)
    (h321 : Sh W s [0x3267, 0xc4, 0xa0, (U256.and (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
      0x0, 0xa0, 0x249f0, 0xa0, 0x0, 0xa0, v.t, (U256.and (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
      0x20, 0xad0b27fb]
      (tm8 m0 v) G 74)
    (hg : 89 ≤ G)
    (k : ∀ s', Sh W s' [0x249f0, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff
      v.sw) 0xffffffffffffffffffffffffffffffffffffffff), 0x0, 0xa0, 0x24, 0xa0, 0x0, 0xa0, v.t,
      (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm8 m0 v) G 89 → Reach ⟨0x326a, ctx, s'⟩ P) :
    Reach ⟨0x3266, ctx, s⟩ P := by
  have hc := R.code
  refine h321.jump hc (pc := 0x3266) (jumpAt_trie (by decide +kernel)) jd3267 (by omega) 0x3267 82
    (by decide +kernel) rfl fun s322 h322 => ?_
  refine h322.jumpdest hc (pc := 0x3267) (jumpAt_trie (by decide +kernel)) (by omega) 83 rfl fun
    s323 h323 => ?_
  refine h323.bin hc (op := .sub) rfl (pc := 0x3268) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x24 (by decide +kernel) 86 rfl fun s324 h324 => ?_
  refine h324.swap hc 3 (S' := [0x249f0, (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
    0x0, 0xa0, 0x24, 0xa0, 0x0, 0xa0, v.t, (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
    0x20, 0xad0b27fb]) rfl (pc := 0x3269) (nextAt_trie (by decide +kernel))
    (by omega) 89 rfl fun s325 h325 => ?_
  exact k _ h325

/-- Steps 326 to 349 (pc `0x326b` to `0x6e5`, 24 steps, 79 gas). -/
theorem tf0 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v)
    (h326 : Sh W s [0x1, 0xa0, v.t, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff
      v.sw) 0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm8 m0 v) G 0)
    (hg : 79 ≤ G)
    (k : ∀ s', Sh W s' [0xa0, 0xffffffffffffffff, 0x0, 0xa0, 0x50e, 0xa0, 0x3283, v.t, (U256.and
      (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm8 m0 v) G 79 → Reach ⟨0x6e5, ctx, s'⟩ P) :
    Reach ⟨0x326b, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h326.push hc (pc := 0x326b) [0x32, 0x75] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3275 3 (by decide +kernel) rfl fun s327 h327 => ?_
  refine h327.jumpi_taken hc (pc := 0x326e) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd3275 (by omega) 0x3275 13
    (by decide +kernel) rfl fun s328 h328 => ?_
  refine h328.jumpdest hc (pc := 0x3275) (jumpAt_trie (by decide +kernel)) (by omega) 14 rfl fun
    s329 h329 => ?_
  refine h329.dup hc 0 (v := 0xa0) rfl (pc := 0x3276) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 17 rfl fun s330 h330 => ?_
  refine h330.push hc (pc := 0x3277) [0x05, 0x0e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x50e 20 (by decide +kernel) rfl fun s331 h331 => ?_
  refine h331.push0 hc (pc := 0x327a) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 22 rfl fun s332 h332 => ?_
  refine h332.push hc (pc := 0x327b) [0x32, 0x83] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3283 25 (by decide +kernel) rfl fun s333 h333 => ?_
  refine h333.swap hc 3 (S' := [0xa0, 0x0, 0x50e, 0xa0, 0x3283, v.t, (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
    0x20, 0xad0b27fb]) rfl (pc := 0x327e) (nextAt_trie (by decide +kernel))
    (by omega) 28 rfl fun s334 h334 => ?_
  refine h334.push hc (pc := 0x327f) [0x06, 0xae] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x6ae 31 (by decide +kernel) rfl fun s335 h335 => ?_
  refine h335.jump hc (pc := 0x3282) (jumpAt_trie (by decide +kernel)) jd6ae (by omega) 0x6ae 39
    (by decide +kernel) rfl fun s336 h336 => ?_
  refine h336.jumpdest hc (pc := 0x6ae) (jumpAt_trie (by decide +kernel)) (by omega) 40 rfl fun
    s337 h337 => ?_
  refine h337.swap hc 0 (S' := [0x0, 0xa0, 0x50e, 0xa0, 0x3283, v.t, (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
    0x20, 0xad0b27fb]) rfl (pc := 0x6af) (nextAt_trie (by decide +kernel))
    (by omega) 43 rfl fun s338 h338 => ?_
  refine h338.push hc (pc := 0x6b0) [0x1f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f 46 (by decide +kernel) rfl fun s339 h339 => ?_
  refine h339.push hc (pc := 0x6b2) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 49 (by decide +kernel) rfl
      fun s340 h340 => ?_
  refine h340.swap hc 1 (S' := [0x0, 0x1f,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0xa0, 0x50e, 0xa0, 0x3283,
    v.t, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
    0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]) rfl (pc := 0x6d3)
    (nextAt_trie (by decide +kernel))
    (by omega) 52 rfl fun s341 h341 => ?_
  refine h341.bin hc (op := .add) rfl (pc := 0x6d4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1f (by decide +kernel) 55 rfl fun s342 h342 => ?_
  refine h342.bin hc (op := .and) rfl (pc := 0x6d5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 58 rfl fun s343 h343 => ?_
  refine h343.dup hc 1 (v := 0xa0) rfl (pc := 0x6d6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 61 rfl fun s344 h344 => ?_
  refine h344.bin hc (op := .add) rfl (pc := 0x6d7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa0 (by decide +kernel) 64 rfl fun s345 h345 => ?_
  refine h345.swap hc 0 (S' := [0xa0, 0xa0, 0x50e, 0xa0, 0x3283, v.t, (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
    0x20, 0xad0b27fb]) rfl (pc := 0x6d8) (nextAt_trie (by decide +kernel))
    (by omega) 67 rfl fun s346 h346 => ?_
  refine h346.dup hc 1 (v := 0xa0) rfl (pc := 0x6d9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 70 rfl fun s347 h347 => ?_
  refine h347.bin hc (op := .lt) rfl (pc := 0x6da) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 73 rfl fun s348 h348 => ?_
  refine h348.push hc (pc := 0x6db) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 76 (by decide +kernel) rfl fun s349 h349 => ?_
  refine h349.dup hc 2 (v := 0xa0) rfl (pc := 0x6e4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 79 rfl fun s350 h350 => ?_
  exact k _ h350

/-- Steps 350 to 373 (pc `0x6e5` to `0x3270`, 24 steps, 96 gas): `MSTORE`. -/
theorem tf1 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 192)
    (h350 : Sh W s [0xa0, 0xffffffffffffffff, 0x0, 0xa0, 0x50e, 0xa0, 0x3283, v.t, (U256.and
      (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm8 m0 v) G 79)
    (hg : 175 ≤ G)
    (k : ∀ s', Sh W s' [0x0, v.t, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff
      v.sw) 0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm9 m0 v) G 175 → Reach ⟨0x3270, ctx, s'⟩ P) :
    Reach ⟨0x6e5, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h350.bin hc (op := .gt) rfl (pc := 0x6e5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 82 rfl fun s351 h351 => ?_
  refine h351.bin hc (op := .or) rfl (pc := 0x6e6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 85 rfl fun s352 h352 => ?_
  refine h352.push hc (pc := 0x6e7) [0x06, 0xa9] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x6a9 88 (by decide +kernel) rfl fun s353 h353 => ?_
  refine h353.jumpi_fall hc (pc := 0x6ea) (jumpAt_trie (by decide +kernel)) (by omega) 98 rfl fun
    s354 h354 => ?_
  refine h354.push hc (pc := 0x6eb) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 101 (by decide +kernel) rfl fun s355 h355 => ?_
  refine h355.mstore hc (pc := 0x6ed) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(tm8_size m0 v h0)]; decide +kernel) (by omega) 104
    rfl fun s356 h356m => ?_
  have h356 := h356m.mem_eq (m' := (tm9 m0 v)) rfl
  refine h356.jump hc (pc := 0x6ee) (jumpAt_trie (by decide +kernel)) jd50e (by omega) 0x50e 112
    (by decide +kernel) rfl fun s357 h357 => ?_
  refine h357.jumpdest hc (pc := 0x50e) (jumpAt_trie (by decide +kernel)) (by omega) 113 rfl fun
    s358 h358 => ?_
  refine h358.dup hc 0 (v := 0xa0) rfl (pc := 0x50f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 116 rfl fun s359 h359 => ?_
  refine h359.push hc (pc := 0x510) [0x06, 0x56] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x656 119 (by decide +kernel) rfl fun s360 h360 => ?_
  refine h360.jump hc (pc := 0x513) (jumpAt_trie (by decide +kernel)) jd656 (by omega) 0x656 127
    (by decide +kernel) rfl fun s361 h361 => ?_
  refine h361.jumpdest hc (pc := 0x656) (jumpAt_trie (by decide +kernel)) (by omega) 128 rfl fun
    s362 h362 => ?_
  refine h362.push0 hc (pc := 0x657) (by decide) (nextAt_trie (by decide +kernel)) hop.1 (by omega)
    (of_decide_eq_true rfl) 130 rfl fun s363 h363 => ?_
  refine h363.swap hc 1 (S' := [0xa0, 0xa0, 0x0, 0x3283, v.t, (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
    0x20, 0xad0b27fb]) rfl (pc := 0x658) (nextAt_trie (by decide +kernel))
    (by omega) 133 rfl fun s364 h364 => ?_
  refine h364.bin hc (op := .sub) rfl (pc := 0x659) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 136 rfl fun s365 h365 => ?_
  refine h365.bin hc (op := .slt) rfl (pc := 0x65a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 139 rfl fun s366 h366 => ?_
  refine h366.push hc (pc := 0x65b) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 142 (by decide +kernel) rfl fun s367 h367 => ?_
  refine h367.jumpi_fall hc (pc := 0x65e) (jumpAt_trie (by decide +kernel)) (by omega) 152 rfl fun
    s368 h368 => ?_
  refine h368.jump hc (pc := 0x65f) (jumpAt_trie (by decide +kernel)) jd3283 (by omega) 0x3283 160
    (by decide +kernel) rfl fun s369 h369 => ?_
  refine h369.jumpdest hc (pc := 0x3283) (jumpAt_trie (by decide +kernel)) (by omega) 161 rfl fun
    s370 h370 => ?_
  refine h370.push0 hc (pc := 0x3284) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 163 rfl fun s371 h371 => ?_
  refine h371.push hc (pc := 0x3285) [0x32, 0x6f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x326f 166 (by decide +kernel) rfl fun s372 h372 => ?_
  refine h372.jump hc (pc := 0x3288) (jumpAt_trie (by decide +kernel)) jd326f (by omega) 0x326f 174
    (by decide +kernel) rfl fun s373 h373 => ?_
  refine h373.jumpdest hc (pc := 0x326f) (jumpAt_trie (by decide +kernel)) (by omega) 175 rfl fun
    s374 h374 => ?_
  exact k _ h374

/-- Steps 374 to 380 (pc `0x3270` to `0x31f6`, 7 steps, 22 gas). -/
theorem tf2 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v)
    (h374 : Sh W s [0x0, v.t, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm9 m0 v) G 175)
    (hg : 197 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0x0,
      0xa0ebb1de82db929a9153472f37d3a66dbede4436258311ad0f52a35a2c91d150, v.t, (U256.and (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
      0x20, 0xad0b27fb]
      (tm9 m0 v) G 197 → Reach ⟨0x31f6, ctx, s'⟩ P) :
    Reach ⟨0x3270, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h374.pop hc (pc := 0x3270) (nextAt_trie (by decide +kernel)) (by omega) 177 rfl fun s375
    h375 => ?_
  refine h375.push hc (pc := 0x3271) [0x31, 0xd2] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x31d2 180 (by decide +kernel) rfl fun s376 h376 => ?_
  refine h376.jump hc (pc := 0x3274) (jumpAt_trie (by decide +kernel)) jd31d2 (by omega) 0x31d2 188
    (by decide +kernel) rfl fun s377 h377 => ?_
  refine h377.jumpdest hc (pc := 0x31d2) (jumpAt_trie (by decide +kernel)) (by omega) 189 rfl fun
    s378 h378 => ?_
  refine h378.push hc (pc := 0x31d3) [0xa0, 0xeb, 0xb1, 0xde, 0x82, 0xdb, 0x92, 0x9a, 0x91, 0x53,
    0x47, 0x2f, 0x37, 0xd3, 0xa6, 0x6d, 0xbe, 0xde, 0x44, 0x36, 0x25, 0x83, 0x11, 0xad, 0x0f, 0x52,
    0xa3, 0x5a, 0x2c, 0x91, 0xd1, 0x50] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xa0ebb1de82db929a9153472f37d3a66dbede4436258311ad0f52a35a2c91d150 192 (by decide +kernel) rfl
      fun s379 h379 => ?_
  refine h379.push0 hc (pc := 0x31f4) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 194 rfl fun s380 h380 => ?_
  refine h380.dup hc 0 (v := 0x0) rfl (pc := 0x31f5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 197 rfl fun s381 h381 => ?_
  exact k _ h381

/-- Steps 326 to 335 (pc `0x326b` to `0x31f6`, 10 steps, 36 gas). -/
theorem tg0 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v)
    (h326 : Sh W s [0x0, 0xa0, v.t, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff
      v.sw) 0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm8 m0 v) G 0)
    (hg : 36 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0x0,
      0xa0ebb1de82db929a9153472f37d3a66dbede4436258311ad0f52a35a2c91d150, v.t, (U256.and (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
      0x20, 0xad0b27fb]
      (tm8 m0 v) G 36 → Reach ⟨0x31f6, ctx, s'⟩ P) :
    Reach ⟨0x326b, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h326.push hc (pc := 0x326b) [0x32, 0x75] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3275 3 (by decide +kernel) rfl fun s327 h327 => ?_
  refine h327.jumpi_fall hc (pc := 0x326e) (jumpAt_trie (by decide +kernel)) (by omega) 13 rfl fun
    s328 h328 => ?_
  refine h328.jumpdest hc (pc := 0x326f) (jumpAt_trie (by decide +kernel)) (by omega) 14 rfl fun
    s329 h329 => ?_
  refine h329.pop hc (pc := 0x3270) (nextAt_trie (by decide +kernel)) (by omega) 16 rfl fun s330
    h330 => ?_
  refine h330.push hc (pc := 0x3271) [0x31, 0xd2] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x31d2 19 (by decide +kernel) rfl fun s331 h331 => ?_
  refine h331.jump hc (pc := 0x3274) (jumpAt_trie (by decide +kernel)) jd31d2 (by omega) 0x31d2 27
    (by decide +kernel) rfl fun s332 h332 => ?_
  refine h332.jumpdest hc (pc := 0x31d2) (jumpAt_trie (by decide +kernel)) (by omega) 28 rfl fun
    s333 h333 => ?_
  refine h333.push hc (pc := 0x31d3) [0xa0, 0xeb, 0xb1, 0xde, 0x82, 0xdb, 0x92, 0x9a, 0x91, 0x53,
    0x47, 0x2f, 0x37, 0xd3, 0xa6, 0x6d, 0xbe, 0xde, 0x44, 0x36, 0x25, 0x83, 0x11, 0xad, 0x0f, 0x52,
    0xa3, 0x5a, 0x2c, 0x91, 0xd1, 0x50] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xa0ebb1de82db929a9153472f37d3a66dbede4436258311ad0f52a35a2c91d150 31 (by decide +kernel) rfl
      fun s334 h334 => ?_
  refine h334.push0 hc (pc := 0x31f4) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 33 rfl fun s335 h335 => ?_
  refine h335.dup hc 0 (v := 0x0) rfl (pc := 0x31f5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 36 rfl fun s336 h336 => ?_
  exact k _ h336

/-- Steps 284 to 287 (pc `0x31d2` to `0x31f6`, 4 steps, 9 gas). -/
theorem tz0 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v)
    (h284 : Sh W s [v.t, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm6 m0 v) G 0)
    (hg : 9 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0x0,
      0xa0ebb1de82db929a9153472f37d3a66dbede4436258311ad0f52a35a2c91d150, v.t, (U256.and (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
      0x20, 0xad0b27fb]
      (tm6 m0 v) G 9 → Reach ⟨0x31f6, ctx, s'⟩ P) :
    Reach ⟨0x31d2, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h284.jumpdest hc (pc := 0x31d2) (jumpAt_trie (by decide +kernel)) (by omega) 1 rfl fun
    s285 h285 => ?_
  refine h285.push hc (pc := 0x31d3) [0xa0, 0xeb, 0xb1, 0xde, 0x82, 0xdb, 0x92, 0x9a, 0x91, 0x53,
    0x47, 0x2f, 0x37, 0xd3, 0xa6, 0x6d, 0xbe, 0xde, 0x44, 0x36, 0x25, 0x83, 0x11, 0xad, 0x0f, 0x52,
    0xa3, 0x5a, 0x2c, 0x91, 0xd1, 0x50] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xa0ebb1de82db929a9153472f37d3a66dbede4436258311ad0f52a35a2c91d150 4 (by decide +kernel) rfl
      fun s286 h286 => ?_
  refine h286.push0 hc (pc := 0x31f4) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 6 rfl fun s287 h287 => ?_
  refine h287.dup hc 0 (v := 0x0) rfl (pc := 0x31f5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9 rfl fun s288 h288 => ?_
  exact k _ h288

/-! ### The segments, composed -/

/-- From the dispatcher's hit to the PoolManager query (pc `0x17c` to `0x2ffc`): the length check,
  the token read, and the query's packet `exttload(slot)` built at `0x80`. -/
theorem head_walk {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h : Sh W s [0xad0b27fb]
      GasEntry.mem0 G 736)
    (hg : 905 ≤ G)
    (k : ∀ s', Sh W s' [(G - 905).toU256, managerWord, 0x80, 0x24, 0x80, 0x20, 0x80, 0x1c60, v.t,
      0xad0b27fb]
      um2 G 905 → Reach ⟨0x2ffc, ctx, s'⟩ P) :
    Reach ⟨0x17c, ctx, s⟩ P := by
  refine hd0 R h (by omega) fun s1 h1 => ?_
  refine hd1 R h1 (by omega) fun s2 h2 => ?_
  exact k _ h2

/-- From the query's reply to the owner comparison (pc `0x3019` to `0x32d6`): the reply's length
  check and decode, the lock test, and the owner read (one `SLOAD`, priced cold). -/
theorem query_walk {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Rd : Reads W ctx v)
  (F : Facts v) (h0 : m0.size = 192) (hret : m0.wordAt (U256.toNat 0x80) = v.unl)
    (h : Sh W s [0x20, 0x20, 0x80, 0x3029, 0x1c60, v.t, 0xad0b27fb]
      m0 G 0)
    (hg : 2553 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [(U256.and v.cw
      0xffffffffffffffffffffffffffffffffffffffff), (U256.and (U256.and v.ow
      0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff), v.t,
      v.cw, (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), 0x1c6e, v.t, 0xad0b27fb]
      (qm3 m0 v) G' 2553 → Reach ⟨0x32d6, ctx, s'⟩ P) :
    Reach ⟨0x3019, ctx, s⟩ P := by
  refine qr0 R h (by omega) fun s1 h1 => ?_
  refine qr1 R h0 hret h1 (by omega) fun s2 h2 => ?_
  refine qr2 R F h2 (by omega) fun s3 h3 => ?_
  refine qr3 R Rd F h0 h3 (by omega) fun s4 G4 hG4 hG4' h4 => ?_
  refine qr4 R h4 (by omega) fun s5 h5 => ?_
  exact k _ _ (by omega) (by omega) h5

/-- The approval check when the caller is the owner (pc `0x32d6` to `0x1c70`). -/
theorem holder_walk {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (B : IsHolder v)
    (h : Sh W s [(U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), (U256.and (U256.and
      v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff),
      v.t, v.cw, (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), 0x1c6e, v.t,
      0xad0b27fb]
      (qm3 m0 v) G 0)
    (hg : 66 ≤ G)
    (k : ∀ s', Sh W s' [0x0, v.t, 0xad0b27fb]
      (qm3 m0 v) G 66 → Reach ⟨0x1c70, ctx, s'⟩ P) :
    Reach ⟨0x32d6, ctx, s⟩ P := by
  refine bh0 R B h (by omega) fun s1 h1 => ?_
  exact k _ h1

/-- The approval check when the caller is the approved address (pc `0x32d6` to `0x1c70`): one more
  `SLOAD`, priced cold. -/
theorem approved_walk {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Rd : Reads W ctx
  v) (B : IsApproved v) (h0 : m0.size = 192)
    (h : Sh W s [(U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), (U256.and (U256.and
      v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff),
      v.t, v.cw, (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), 0x1c6e, v.t,
      0xad0b27fb]
      (qm3 m0 v) G 0)
    (hg : 2276 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [0x0, v.t, 0xad0b27fb]
      (am5 m0 v) G' 2276 → Reach ⟨0x1c70, ctx, s'⟩ P) :
    Reach ⟨0x32d6, ctx, s⟩ P := by
  refine ba0 R B h0 h (by omega) fun s1 h1 => ?_
  refine ba1 R Rd B h1 (by omega) fun s2 G2 hG2 hG2' h2 => ?_
  exact k _ _ (by omega) (by omega) h2

/-- The approval check when the caller is an operator of the owner (pc `0x32d6` to `0x1c70`): three
  more `SLOAD`s, each priced cold. -/
theorem operator_walk {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Rd : Reads W ctx
  v) (F : Facts v) (B : IsOperator v) (h0 : m0.size = 192)
    (h : Sh W s [(U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), (U256.and (U256.and
      v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff),
      v.t, v.cw, (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff), 0x1c6e, v.t,
      0xad0b27fb]
      (qm3 m0 v) G 0)
    (hg : 6818 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 6000 → Sh W s' [0x0, v.t, 0xad0b27fb]
      (om11 m0 v) G' 6818 → Reach ⟨0x1c70, ctx, s'⟩ P) :
    Reach ⟨0x32d6, ctx, s⟩ P := by
  refine bo0 R B h0 h (by omega) fun s1 h1 => ?_
  refine bo1 R Rd B h1 (by omega) fun s2 G2 hG2 hG2' h2 => ?_
  refine bo2 R Rd F h0 h2 (by omega) fun s3 G3 hG3 hG3' h3 => ?_
  refine bo3 R h0 h3 (by omega) fun s4 h4 => ?_
  refine bo4 R Rd B h0 h4 (by omega) fun s5 G5 hG5 hG5' h5 => ?_
  exact k _ _ (by omega) (by omega) h5

/-- From the approval check to the first `SSTORE` (pc `0x1c70` to `0x31b6`): the subscriber read
  and its test, and the record read with its subscriber flag cleared (two `SLOAD`s, each priced
  cold). -/
theorem clear_walk {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Rd : Reads W ctx v)
  (F : Facts v) (h0 : m0.size = 192)
    (h : Sh W s [0x0, v.t, 0xad0b27fb]
      m0 G 0)
    (hg : 4463 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 4000 → Sh W s' [(keccakTwoWords v.t 0x9), (U256.and
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00 v.info), v.t, (U256.and
      (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm4 m0 v) G' 4463 → Reach ⟨0x31b6, ctx, s'⟩ P) :
    Reach ⟨0x1c70, ctx, s⟩ P := by
  refine ta0 R h0 h (by omega) fun s1 h1 => ?_
  refine ta1 R Rd F h0 h1 (by omega) fun s2 G2 hG2 hG2' h2 => ?_
  refine ta2 R Rd h0 h2 (by omega) fun s3 G3 hG3 hG3' h3 => ?_
  exact k _ _ (by omega) (by omega) h3

/-- From the first `SSTORE` to the second (pc `0x31b7` to `0xc7c`): the subscriber slot read again
  and its address cleared (one `SLOAD`, priced cold). -/
theorem unset_walk {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Re : Reads1 W ctx v)
  (h0 : m0.size = 192)
    (h : Sh W s [v.t, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm4 m0 v) G 0)
    (hg : 2194 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [(keccakTwoWords v.t 0x7), (U256.and
      0xffffffffffffffffffffffff0000000000000000000000000000000000000000 v.sw2), 0x31cb, v.t,
      (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm6 m0 v) G' 2194 → Reach ⟨0xc7c, ctx, s'⟩ P) :
    Reach ⟨0x31b7, ctx, s⟩ P := by
  refine tb0 R Re h0 h (by omega) fun s1 G1 hG1 hG1' h1 => ?_
  exact k _ _ (by omega) (by omega) h1

/-- From the second `SSTORE` to the first code-size read (pc `0xc7d` to `0x31cd`). -/
theorem codecheck_walk {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v)
    (h : Sh W s [0x31cb, v.t, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm6 m0 v) G 0)
    (hg : 12 ≤ G)
    (k : ∀ s', Sh W s' [(U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), v.t, (U256.and (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
      0x20, 0xad0b27fb]
      (tm6 m0 v) G 12 → Reach ⟨0x31cd, ctx, s'⟩ P) :
    Reach ⟨0xc7d, ctx, s⟩ P := by
  refine tc0 R h (by omega) fun s1 h1 => ?_
  exact k _ h1

/-- From the second code-size read to the `CALL` (pc `0x3229` to `0x326a`): `notifyUnsubscribe(t)`
  built at `0xa0`. -/
theorem notifyArgs_walk {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size =
  192) (hfp : m0.wordAt (U256.toNat 0x40) = 0xa0)
    (h : Sh W s [0x249f0, v.t, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm6 m0 v) G 0)
    (hg : 89 ≤ G)
    (k : ∀ s', Sh W s' [0x249f0, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff
      v.sw) 0xffffffffffffffffffffffffffffffffffffffff), 0x0, 0xa0, 0x24, 0xa0, 0x0, 0xa0, v.t,
      (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm8 m0 v) G 89 → Reach ⟨0x326a, ctx, s'⟩ P) :
    Reach ⟨0x3229, ctx, s⟩ P := by
  refine te0 R h0 hfp h (by omega) fun s1 h1 => ?_
  refine te1 R h1 (by omega) fun s2 h2 => ?_
  exact k _ h2

/-- After a successful notification, to the `LOG3` (pc `0x326b` to `0x31f6`): the empty reply
  decoded. -/
theorem notifyOk_walk {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 192)
    (h : Sh W s [0x1, 0xa0, v.t, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff
      v.sw) 0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm8 m0 v) G 0)
    (hg : 197 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0x0,
      0xa0ebb1de82db929a9153472f37d3a66dbede4436258311ad0f52a35a2c91d150, v.t, (U256.and (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
      0x20, 0xad0b27fb]
      (tm9 m0 v) G 197 → Reach ⟨0x31f6, ctx, s'⟩ P) :
    Reach ⟨0x326b, ctx, s⟩ P := by
  refine tf0 R h (by omega) fun s1 h1 => ?_
  refine tf1 R h0 h1 (by omega) fun s2 h2 => ?_
  refine tf2 R h2 (by omega) fun s3 h3 => ?_
  exact k _ h3

/-- After a failed notification, to the `LOG3` (pc `0x326b` to `0x31f6`). -/
theorem notifyFail_walk {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v)
    (h : Sh W s [0x0, 0xa0, v.t, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff
      v.sw) 0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm8 m0 v) G 0)
    (hg : 36 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0x0,
      0xa0ebb1de82db929a9153472f37d3a66dbede4436258311ad0f52a35a2c91d150, v.t, (U256.and (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
      0x20, 0xad0b27fb]
      (tm8 m0 v) G 36 → Reach ⟨0x31f6, ctx, s'⟩ P) :
    Reach ⟨0x326b, ctx, s⟩ P := by
  refine tg0 R h (by omega) fun s1 h1 => ?_
  exact k _ h1

/-- Without code at the subscriber, to the `LOG3` (pc `0x31d2` to `0x31f6`). -/
theorem noCode_walk {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v)
    (h : Sh W s [v.t, (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw)
      0xffffffffffffffffffffffffffffffffffffffff), 0x20, 0xad0b27fb]
      (tm6 m0 v) G 0)
    (hg : 9 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0x0,
      0xa0ebb1de82db929a9153472f37d3a66dbede4436258311ad0f52a35a2c91d150, v.t, (U256.and (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff),
      0x20, 0xad0b27fb]
      (tm6 m0 v) G 9 → Reach ⟨0x31f6, ctx, s'⟩ P) :
    Reach ⟨0x31d2, ctx, s⟩ P := by
  refine tz0 R h (by omega) fun s1 h1 => ?_
  exact k _ h1

end Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe
