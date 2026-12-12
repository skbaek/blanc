import Blanc.Lift.AlmProxy.CopyLoop
import Jaune.WordBits
import Jaune.SignedWord

/-!
# `ALMProxy.doCall`: the dispatcher and the ABI decode, for a request of any length

The deployed `ALMProxy` runtime from pc `0`, entered with the call data of
`doCall(address target, bytes data)` (selector `0x3aada4d2`) whose `data` is `L` bytes long,
carried forward through Jaune's frame steps with its gas tracked exactly.

* `DoCallReq ctx L`: what the walk reads of the frame's context: the code, a covered fork, no
  value, and the call data's length, selector word, target word and the two words of the ABI head
  (the offset `0x40` and the length `L`), with `L < 2 ^ 32`.
* `toDecode`: from pc `0` to the ABI decoder at pc `0x7d7` (`231` gas): the prologue, the length
  guard, the selector read, the comparison above `doDelegateCall`'s selector, the four that miss,
  the one that hits, and the `CALLVALUE` check.
-/

namespace Blanc.Lift.AlmProxy.Walk

open Jaune Blanc.Lift

/-- The call data's length, as the word `CALLDATASIZE` pushes, for a request of `L` bytes. -/
def cdw (L : Nat) : U256 := (0x64 + 32 * rounds L).toU256

/-- **What the walk reads of the frame's context.** The code is `ALMProxy`'s, the fork is covered,
the call carries no value, and the call data is `doCall`'s with an `L`-byte request: its length is
the selector, three words and the request padded to words; its selector word, its target word
(an address), the offset `0x40` of the request and the request's length `L`. -/
structure DoCallReq (ctx : CallContext) (L : Nat) : Prop where
  code : ctx.code = code
  fork : WalkRules ctx.block.fork
  size : ctx.calldata.length = 0x64 + 32 * rounds L
  sel : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x0) 32 0) >>> (U256.toNat 0xe0) = 0x3aada4d2
  target : (Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x4) 32 0)).toNat < 2 ^ 160
  w24 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x24) 32 0) = 0x40
  w44 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x44) 32 0) = L.toU256
  len : L < 2 ^ 32
  value : ctx.value = 0

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World} {L : Nat}

theorem rounds_le (hL : L < 2 ^ 32) : rounds L ≤ 2 ^ 27 := by
  unfold rounds
  omega

theorem cdw_toNat (hL : L < 2 ^ 32) : (cdw L).toNat = 0x64 + 32 * rounds L :=
  U256.toNat_toU256_of_lt (by have := rounds_le hL; omega)

theorem DoCallReq.sizeW (R : DoCallReq ctx L) : ctx.calldata.length.toU256 = cdw L := by
  rw [R.size]
  rfl

theorem DoCallReq.lt_cdw4 (R : DoCallReq ctx L) : U256.ltCheck (cdw L) 4 = 0 :=
  U256.ltCheck_eq_zero_of_toNat_le (by
    rw [cdw_toNat R.len, show (4 : U256).toNat = 4 from by decide]
    omega)

theorem mcE_size : Memory.empty.size = 0 := rfl

/-- The free-memory pointer's word written into empty memory. -/
abbrev memA : Memory := Memory.empty.write (U256.toNat 0x40) (U256.toBytes 0x80)

/-- **To the ABI decoder** (pc `0` to `0x7d7`, `231` gas). -/
theorem toDecode {s : Frame.State} {G : Nat} (R : DoCallReq ctx L)
    (h0 : Sh W s [] Memory.empty G 0) (hg : 231 ≤ G)
    (k : ∀ s', Sh W s' [0x4, cdw L, 0x17c, 0x181, 0x3aada4d2] memA G 231 →
      Reach ⟨0x7d7, ctx, s'⟩ P) :
    Reach ⟨0, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h0.push hc [0x80] (by decide) (nextAt_trie (pc := 0x0) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_nil]; omega) 0x80 _ (by decide +kernel) rfl fun s1 h1 => ?_
  refine h1.push hc [0x40] (by decide) (nextAt_trie (pc := 0x2) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 _ (by decide +kernel) rfl fun s2 h2 => ?_
  refine h2.mstore hc (nextAt_trie (pc := 0x4) (by decide +kernel)) (k := 12) (by rw [mcE_size]; decide +kernel) (by omega) _ rfl fun s3 h3 => ?_
  refine h3.push hc [0x04] (by decide) (nextAt_trie (pc := 0x5) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_nil]; omega) 0x4 _ (by decide +kernel) rfl fun s4 h4 => ?_
  refine h4.calldatasize hc (nextAt_trie (pc := 0x7) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s5 h5r => ?_
  have h5 := h5r.top_eq R.sizeW
  refine h5.bin hc (op := .lt) rfl (nextAt_trie (pc := 0x8) (by decide +kernel)) (by omega) (by simp only [List.length_nil]; omega) 0x0 (R.lt_cdw4) _ rfl fun s6 h6 => ?_
  refine h6.push hc [0x00, 0xa0] (by decide) (nextAt_trie (pc := 0x9) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xa0 _ (by decide +kernel) rfl fun s7 h7 => ?_
  refine h7.jumpi_fall hc (jumpAt_trie (pc := 0xc) (by decide +kernel)) (by omega) _ rfl fun s8 h8 => ?_
  refine h8.push hc [0x00] (by decide) (nextAt_trie (pc := 0xd) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s9 h9 => ?_
  refine h9.calldataload hc (nextAt_trie (pc := 0xf) (by decide +kernel)) (by omega) (by simp only [List.length_nil]; omega) _ rfl fun s10 h10 => ?_
  refine h10.push hc [0xe0] (by decide) (nextAt_trie (pc := 0x10) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xe0 _ (by decide +kernel) rfl fun s11 h11 => ?_
  refine h11.shrv hc (nextAt_trie (pc := 0x12) (by decide +kernel)) hop.2 (by omega) (by simp only [List.length_nil]; omega) 0x3aada4d2 R.sel _ rfl fun s12 h12 => ?_
  refine h12.dup hc 0 (v := 0x3aada4d2) rfl (nextAt_trie (pc := 0x13) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s13 h13 => ?_
  refine h13.push hc [0x8c, 0xe4, 0xa1, 0xf2] (by decide) (nextAt_trie (pc := 0x14) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x8ce4a1f2 _ (by decide +kernel) rfl fun s14 h14 => ?_
  refine h14.bin hc (op := .gt) rfl (nextAt_trie (pc := 0x19) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 (by decide +kernel) _ rfl fun s15 h15 => ?_
  refine h15.push hc [0x00, 0x64] (by decide) (nextAt_trie (pc := 0x1a) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x64 _ (by decide +kernel) rfl fun s16 h16 => ?_
  refine h16.jumpi_taken hc (jumpAt_trie (pc := 0x1d) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x64 _ (by decide +kernel) rfl fun s17 h17 => ?_
  refine h17.jumpdest hc (jumpAt_trie (pc := 0x64) (by decide +kernel)) (by omega) _ rfl fun s18 h18 => ?_
  refine h18.dup hc 0 (v := 0x3aada4d2) rfl (nextAt_trie (pc := 0x65) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s19 h19 => ?_
  refine h19.push hc [0x01, 0xff, 0xc9, 0xa7] (by decide) (nextAt_trie (pc := 0x66) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1ffc9a7 _ (by decide +kernel) rfl fun s20 h20 => ?_
  refine h20.bin hc (op := .eq) rfl (nextAt_trie (pc := 0x6b) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (by decide +kernel) _ rfl fun s21 h21 => ?_
  refine h21.push hc [0x00, 0xac] (by decide) (nextAt_trie (pc := 0x6c) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xac _ (by decide +kernel) rfl fun s22 h22 => ?_
  refine h22.jumpi_fall hc (jumpAt_trie (pc := 0x6f) (by decide +kernel)) (by omega) _ rfl fun s23 h23 => ?_
  refine h23.dup hc 0 (v := 0x3aada4d2) rfl (nextAt_trie (pc := 0x70) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s24 h24 => ?_
  refine h24.push hc [0x24, 0x8a, 0x9c, 0xa3] (by decide) (nextAt_trie (pc := 0x71) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x248a9ca3 _ (by decide +kernel) rfl fun s25 h25 => ?_
  refine h25.bin hc (op := .eq) rfl (nextAt_trie (pc := 0x76) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (by decide +kernel) _ rfl fun s26 h26 => ?_
  refine h26.push hc [0x00, 0xe1] (by decide) (nextAt_trie (pc := 0x77) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xe1 _ (by decide +kernel) rfl fun s27 h27 => ?_
  refine h27.jumpi_fall hc (jumpAt_trie (pc := 0x7a) (by decide +kernel)) (by omega) _ rfl fun s28 h28 => ?_
  refine h28.dup hc 0 (v := 0x3aada4d2) rfl (nextAt_trie (pc := 0x7b) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s29 h29 => ?_
  refine h29.push hc [0x2f, 0x2f, 0xf1, 0x5d] (by decide) (nextAt_trie (pc := 0x7c) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x2f2ff15d _ (by decide +kernel) rfl fun s30 h30 => ?_
  refine h30.bin hc (op := .eq) rfl (nextAt_trie (pc := 0x81) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (by decide +kernel) _ rfl fun s31 h31 => ?_
  refine h31.push hc [0x01, 0x1f] (by decide) (nextAt_trie (pc := 0x82) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x11f _ (by decide +kernel) rfl fun s32 h32 => ?_
  refine h32.jumpi_fall hc (jumpAt_trie (pc := 0x85) (by decide +kernel)) (by omega) _ rfl fun s33 h33 => ?_
  refine h33.dup hc 0 (v := 0x3aada4d2) rfl (nextAt_trie (pc := 0x86) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s34 h34 => ?_
  refine h34.push hc [0x36, 0x56, 0x8a, 0xbe] (by decide) (nextAt_trie (pc := 0x87) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x36568abe _ (by decide +kernel) rfl fun s35 h35 => ?_
  refine h35.bin hc (op := .eq) rfl (nextAt_trie (pc := 0x8c) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (by decide +kernel) _ rfl fun s36 h36 => ?_
  refine h36.push hc [0x01, 0x41] (by decide) (nextAt_trie (pc := 0x8d) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x141 _ (by decide +kernel) rfl fun s37 h37 => ?_
  refine h37.jumpi_fall hc (jumpAt_trie (pc := 0x90) (by decide +kernel)) (by omega) _ rfl fun s38 h38 => ?_
  refine h38.dup hc 0 (v := 0x3aada4d2) rfl (nextAt_trie (pc := 0x91) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s39 h39 => ?_
  refine h39.push hc [0x3a, 0xad, 0xa4, 0xd2] (by decide) (nextAt_trie (pc := 0x92) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x3aada4d2 _ (by decide +kernel) rfl fun s40 h40 => ?_
  refine h40.bin hc (op := .eq) rfl (nextAt_trie (pc := 0x97) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 (by decide +kernel) _ rfl fun s41 h41 => ?_
  refine h41.push hc [0x01, 0x61] (by decide) (nextAt_trie (pc := 0x98) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x161 _ (by decide +kernel) rfl fun s42 h42 => ?_
  refine h42.jumpi_taken hc (jumpAt_trie (pc := 0x9b) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x161 _ (by decide +kernel) rfl fun s43 h43 => ?_
  refine h43.jumpdest hc (jumpAt_trie (pc := 0x161) (by decide +kernel)) (by omega) _ rfl fun s44 h44 => ?_
  refine h44.callvalue hc (nextAt_trie (pc := 0x162) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s45 h45r => ?_
  have h45 := h45r.top_eq R.value
  refine h45.dup hc 0 (v := 0x0) rfl (nextAt_trie (pc := 0x163) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s46 h46 => ?_
  refine h46.un hc (op := .iszero) rfl (nextAt_trie (pc := 0x164) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 (by decide +kernel) _ rfl fun s47 h47 => ?_
  refine h47.push hc [0x01, 0x6d] (by decide) (nextAt_trie (pc := 0x165) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x16d _ (by decide +kernel) rfl fun s48 h48 => ?_
  refine h48.jumpi_taken hc (jumpAt_trie (pc := 0x168) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x16d _ (by decide +kernel) rfl fun s49 h49 => ?_
  refine h49.jumpdest hc (jumpAt_trie (pc := 0x16d) (by decide +kernel)) (by omega) _ rfl fun s50 h50 => ?_
  refine h50.pop hc (nextAt_trie (pc := 0x16e) (by decide +kernel)) (by omega) _ rfl fun s51 h51 => ?_
  refine h51.push hc [0x01, 0x81] (by decide) (nextAt_trie (pc := 0x16f) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x181 _ (by decide +kernel) rfl fun s52 h52 => ?_
  refine h52.push hc [0x01, 0x7c] (by decide) (nextAt_trie (pc := 0x172) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x17c _ (by decide +kernel) rfl fun s53 h53 => ?_
  refine h53.calldatasize hc (nextAt_trie (pc := 0x175) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s54 h54r => ?_
  have h54 := h54r.top_eq R.sizeW
  refine h54.push hc [0x04] (by decide) (nextAt_trie (pc := 0x176) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x4 _ (by decide +kernel) rfl fun s55 h55 => ?_
  refine h55.push hc [0x07, 0xd7] (by decide) (nextAt_trie (pc := 0x178) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x7d7 _ (by decide +kernel) rfl fun s56 h56 => ?_
  refine h56.jump hc (jumpAt_trie (pc := 0x17b) (by decide +kernel)) (by decide +kernel) (by omega) 0x7d7 _ (by decide +kernel) rfl fun s57 h57 => ?_
  exact k s57 (h57.regas (by omega) (by omega))

/-! ### Words the decoder computes from the request's length -/

/-- The free-memory pointer after the decoder allocates the request: `0xa0 + 32 ⌈L / 32⌉`. -/
def fmpW (L : Nat) : U256 := (0xa0 + 32 * rounds L).toU256

/-- The 256-bit mask with the low five bits clear, as `NOT 0x1f` leaves it. -/
abbrev lowClear : U256 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0

theorem nat_and_lowClear (a : Nat) (ha : a < 2 ^ 256) : (2 ^ 256 - 32) &&& a = 32 * (a / 32) := by
  have e1 : 32 * (a / 32) = (a >>> 5) <<< 5 := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  have e2 : (2 ^ 256 - 32 : Nat) = (2 ^ 256 - 1) ^^^ (2 ^ 5 - 1) := by decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [e1, e2, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_sub_one, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h5 : 5 ≤ i
  · by_cases h256 : i < 256
    · rw [show 5 + (i - 5) = i by omega]
      simp only [h256, decide_true, h5, Bool.true_and, show ¬ i < 5 by omega, decide_false,
        Bool.bne_false]
    · rw [show 5 + (i - 5) = i by omega,
        Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))]
      simp only [h256, decide_false, Bool.false_bne, Bool.and_false]
  · simp only [h5, decide_false, Bool.false_and, show i < 5 by omega, show i < 256 by omega,
      decide_true, bne_self_eq_false, Bool.false_and]

theorem lowClear_toNat : lowClear.toNat = 2 ^ 256 - 32 := by decide +kernel

theorem and_lowClear (a : Nat) (ha : a < 2 ^ 256) :
    U256.and lowClear a.toU256 = (32 * (a / 32)).toU256 := by
  apply U256.toNat_inj
  rw [U256.toNat_and, lowClear_toNat, U256.toNat_toU256_of_lt ha, nat_and_lowClear a ha,
    U256.toNat_toU256_of_lt (by omega)]

theorem and_lowClear' (a : Nat) (ha : a < 2 ^ 256) :
    U256.and a.toU256 lowClear = (32 * (a / 32)).toU256 := by
  apply U256.toNat_inj
  rw [U256.toNat_and, lowClear_toNat, U256.toNat_toU256_of_lt ha, Nat.and_comm,
    nat_and_lowClear a ha, U256.toNat_toU256_of_lt (by omega)]

/-- The 160-bit address mask, as the decoder computes it. -/
abbrev mask160 : U256 := 0xffffffffffffffffffffffffffffffffffffffff

theorem and_mask160_small {x : U256} (h : x.toNat < 2 ^ 160) : U256.and x mask160 = x := by
  apply U256.toNat_inj
  rw [U256.toNat_and, show mask160.toNat = 2 ^ 160 - 1 by decide +kernel,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

theorem and_mask160_small' {x : U256} (h : x.toNat < 2 ^ 160) : U256.and mask160 x = x := by
  apply U256.toNat_inj
  rw [U256.toNat_and, show mask160.toNat = 2 ^ 160 - 1 by decide +kernel, Nat.and_comm,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h]

theorem eqCheck_self (x : U256) : U256.eqCheck x x = 1 := ite_eq_left rfl

theorem toInt_small {x : U256} (h : x.toNat < 2 ^ 255) : x.toInt = x.toNat := by
  unfold U256.toInt
  rw [ite_eq_left h]

theorem sltCheck_small_lt {x y : U256} (hy : y.toNat < 2 ^ 255) (h : x.toNat < y.toNat) :
    U256.sltCheck x y = 1 := by
  unfold U256.sltCheck
  rw [ite_eq_left (U256.signedLt_iff_toInt_lt.mpr (by rw [toInt_small (by omega), toInt_small hy]; omega))]

theorem sltCheck_small_ge {x y : U256} (hx : x.toNat < 2 ^ 255) (h : y.toNat ≤ x.toNat) :
    U256.sltCheck x y = 0 := by
  unfold U256.sltCheck
  rw [ite_eq_right (fun h' => by
    have := U256.signedLt_iff_toInt_lt.mp h'
    rw [toInt_small hx, toInt_small (x := y) (by omega)] at this
    omega)]

theorem toNat_lit {n : Nat} (h : n < 2 ^ 256) : (Nat.toU256 n).toNat = n := U256.toNat_toU256_of_lt h

variable {L : Nat}

theorem sub4 (hL : L < 2 ^ 32) : cdw L - 4 = (0x60 + 32 * rounds L).toU256 := by
  have := rounds_le hL
  unfold cdw
  rw [show (4 : U256) = (4 : Nat).toU256 from rfl, Nat.toU256_sub_toU256 (by omega) (by omega)]
  congr 1
  omega

theorem slt_head (hL : L < 2 ^ 32) : U256.sltCheck (0x60 + 32 * rounds L).toU256 0x40 = 0 := by
  have := rounds_le hL
  exact sltCheck_small_ge (by rw [toNat_lit (by omega)]; omega)
    (by rw [toNat_lit (by omega), show (0x40 : U256).toNat = 0x40 by decide]; omega)

theorem slt_tail (hL : L < 2 ^ 32) : U256.sltCheck 0x63 (cdw L) = 1 := by
  have := rounds_le hL
  exact sltCheck_small_lt (by rw [cdw_toNat hL]; omega)
    (by rw [cdw_toNat hL, show (0x63 : U256).toNat = 0x63 by decide]; omega)

theorem gt_len (hL : L < 2 ^ 32) : U256.gtCheck L.toU256 0xffffffffffffffff = 0 :=
  U256.gtCheck_eq_zero_of_toNat_le (by
    rw [toNat_lit (by omega), show (0xffffffffffffffff : U256).toNat = 2 ^ 64 - 1 by decide]
    omega)

theorem len_add31 : L.toU256 + 0x1f = (L + 0x1f).toU256 := by
  rw [show (0x1f : U256) = (0x1f : Nat).toU256 from rfl, Nat.toU256_add_toU256]

theorem and_len (hL : L < 2 ^ 32) : U256.and lowClear (L + 0x1f).toU256 = (32 * rounds L).toU256 :=
  and_lowClear _ (by omega)

theorem add3f :
    (0x3f : U256) + (32 * rounds L).toU256 = (32 * rounds L + 0x3f).toU256 := by
  rw [show (0x3f : U256) = (0x3f : Nat).toU256 from rfl, Nat.toU256_add_toU256, Nat.add_comm]

theorem and_alloc (hL : L < 2 ^ 32) :
    U256.and (32 * rounds L + 0x3f).toU256 lowClear = (32 * (rounds L + 1)).toU256 := by
  have := rounds_le hL
  rw [and_lowClear' _ (by omega)]
  congr 2
  omega

theorem add_fmp :
    (0x80 : U256) + (32 * (rounds L + 1)).toU256 = fmpW L := by
  rw [show (0x80 : U256) = (0x80 : Nat).toU256 from rfl, Nat.toU256_add_toU256]
  unfold fmpW
  congr 1
  omega

theorem fmp_toNat (hL : L < 2 ^ 32) : (fmpW L).toNat = 0xa0 + 32 * rounds L := by
  have := rounds_le hL
  exact toNat_lit (by omega)

theorem gt_fmp (hL : L < 2 ^ 32) : U256.gtCheck (fmpW L) 0xffffffffffffffff = 0 :=
  U256.gtCheck_eq_zero_of_toNat_le (by
    have := rounds_le hL
    rw [fmp_toNat hL, show (0xffffffffffffffff : U256).toNat = 2 ^ 64 - 1 by decide]
    unfold rounds at *
    omega)

theorem lt_fmp (hL : L < 2 ^ 32) : U256.ltCheck (fmpW L) 0x80 = 0 :=
  U256.ltCheck_eq_zero_of_toNat_le (by
    rw [fmp_toNat hL, show (0x80 : U256).toNat = 0x80 by decide]
    omega)

theorem add44 : (0x44 : U256) + L.toU256 = (0x44 + L).toU256 := by
  rw [show (0x44 : U256) = (0x44 : Nat).toU256 from rfl, Nat.toU256_add_toU256]

theorem add64 : (0x44 + L).toU256 + 0x20 = (0x64 + L).toU256 := by
  rw [show (0x20 : U256) = (0x20 : Nat).toU256 from rfl, Nat.toU256_add_toU256]
  congr 1
  omega

theorem gt_end (hL : L < 2 ^ 32) : U256.gtCheck (0x64 + L).toU256 (cdw L) = 0 :=
  U256.gtCheck_eq_zero_of_toNat_le (by
    have := rounds_le hL
    rw [cdw_toNat hL, toNat_lit (by omega)]
    unfold rounds
    omega)

theorem add80 : (0x80 : U256) + L.toU256 = (0x80 + L).toU256 := by
  rw [show (0x80 : U256) = (0x80 : Nat).toU256 from rfl, Nat.toU256_add_toU256]

theorem adda0 : (0x80 + L).toU256 + 0x20 = (0xa0 + L).toU256 := by
  rw [show (0x20 : U256) = (0x20 : Nat).toU256 from rfl, Nat.toU256_add_toU256]
  congr 1
  omega

/-- The target word of the call data. -/
def tgtW (ctx : CallContext) : U256 := Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x4) 32 0)

/-! ### The memory the decoder leaves -/

theorem ceilDiv32 (x : Nat) : ceilDiv x 32 = (x + 31) / 32 := by
  unfold ceilDiv
  split <;> omega

theorem msa_val (sz i n : Nat) (hn : n ≠ 0) :
    memorySizeAfterAccess sz i n = 32 * max ((sz + 31) / 32) ((i + n + 31) / 32) := by
  unfold memorySizeAfterAccess
  rw [ite_eq_right hn, ceilDiv32, ceilDiv32]

/-- The decoder's copy of the request into memory at `0xa0` extends it to `0xa0 + 32 ⌈L / 32⌉`. -/
theorem msa_b3 : memorySizeAfterAccess 0xa0 0xa0 L = 0xa0 + 32 * rounds L := by
  by_cases h : L = 0
  · subst h
    rfl
  · rw [msa_val _ _ _ h, Nat.max_def]
    unfold rounds
    split <;> omega

/-- The zero word after the request extends the memory by one word. -/
theorem msa_b4 : memorySizeAfterAccess (0xa0 + 32 * rounds L) (0xa0 + L) 32 =
    0xc0 + 32 * rounds L := by
  rw [msa_val _ _ _ (by omega), Nat.max_def]
  unfold rounds
  split <;> omega

def memB1 (L : Nat) : Memory := memA.write (U256.toNat 0x40) (fmpW L).toBytes

def memB2 (L : Nat) : Memory := (memB1 L).write (U256.toNat 0x80) L.toU256.toBytes

def memB3 (cd : Bytes) (L : Nat) : Memory :=
  (memB2 L).write (U256.toNat 0xa0) (cd.sliceD (U256.toNat 0x64) L.toU256.toNat 0)

/-- **The memory after the decode**: the free-memory pointer `fmpW L` at `0x40`, the request's
length at `0x80`, the request at `0xa0`, and a zero word after it. -/
def memB (cd : Bytes) (L : Nat) : Memory :=
  (memB3 cd L).write (0xa0 + L).toU256.toNat (U256.toBytes 0)

theorem memA_size : memA.size = 0x60 := by decide +kernel

theorem memB1_size : (memB1 L).size = 0x60 :=
  size_write_of_inside memA_size (by decide) _ _ (by rw [U256.length_toBytes]; decide +kernel)

theorem memB2_size : (memB2 L).size = 0xa0 := by
  rw [memB2, size_mstore memB1_size (by decide)]
  decide +kernel

theorem memB3_size (cd : Bytes) (hL : L < 2 ^ 32) : (memB3 cd L).size = 0xa0 + 32 * rounds L := by
  rw [memB3, MemoryEffect.write_size (by rw [memB2_size]; decide), memB2_size, sliceD_length,
    toNat_lit (by omega), show U256.toNat 0xa0 = 0xa0 by decide]
  exact msa_b3

theorem memB_size (cd : Bytes) (hL : L < 2 ^ 32) : (memB cd L).size = 0xc0 + 32 * rounds L := by
  rw [memB, size_mstore (memB3_size cd hL) (Nat.dvd_add (by decide) (Nat.dvd_mul_right _ _)),
    toNat_lit (by omega)]
  exact msa_b4

theorem mstore80_cost :
    Gas.veryLow + (calculateMemoryGasCost (memorySizeAfterAccesses (memB1 L).size
      [((0x80 : U256).toNat, 32)]) - calculateMemoryGasCost (memB1 L).size) = 9 := by
  rw [memB1_size]
  decide +kernel

theorem cdc_cost (hL : L < 2 ^ 32) :
    Gas.veryLow + Gas.copy * ceilDiv (L.toU256).toNat 32 +
      (calculateMemoryGasCost (memorySizeAfterAccesses (memB2 L).size
        [((0xa0 : U256).toNat, (L.toU256).toNat)]) - calculateMemoryGasCost (memB2 L).size) =
      3 + 3 * rounds L + (calculateMemoryGasCost (0xa0 + 32 * rounds L) - calculateMemoryGasCost 0xa0) := by
  simp only [memorySizeAfterAccesses]
  rw [memB2_size, toNat_lit (by omega), show (0xa0 : U256).toNat = 0xa0 by decide, msa_b3,
    ceilDiv32]
  rfl

theorem mstoreB_cost (cd : Bytes) (hL : L < 2 ^ 32) :
    Gas.veryLow + (calculateMemoryGasCost (memorySizeAfterAccesses (memB3 cd L).size
        [((0xa0 + L).toU256.toNat, 32)]) - calculateMemoryGasCost (memB3 cd L).size) =
      3 + (calculateMemoryGasCost (0xc0 + 32 * rounds L) -
        calculateMemoryGasCost (0xa0 + 32 * rounds L)) := by
  simp only [memorySizeAfterAccesses]
  rw [memB3_size cd hL, toNat_lit (by omega), msa_b4]
  rfl


/-- The decode of the head: the range check, the target read as an address and the offset word checked (pc `0x7d7` to `0x74a`). -/
theorem decodeHead {s : Frame.State} {G c : Nat} (R : DoCallReq ctx L)
    (h0 : Sh W s [0x4, (cdw L), 0x17c, 0x181, 0x3aada4d2] memA G c) (hg : c + 190 ≤ G)
    (k : ∀ s', Sh W s' [0x44, (cdw L), 0x81b, 0x40, 0x0, (tgtW ctx), 0x4, (cdw L), 0x17c, 0x181, 0x3aada4d2] memA G (c + 190) → Reach ⟨0x74a, ctx, s'⟩ P) :
    Reach ⟨0x7d7, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h0.jumpdest hc (jumpAt_trie (pc := 0x7d7) (by decide +kernel)) (by omega) _ rfl fun s1 h1 => ?_
  refine h1.push hc [0x00] (by decide) (nextAt_trie (pc := 0x7d8) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s2 h2 => ?_
  refine h2.dup hc 0 (v := 0x0) rfl (nextAt_trie (pc := 0x7da) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s3 h3 => ?_
  refine h3.push hc [0x40] (by decide) (nextAt_trie (pc := 0x7db) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 _ (by decide +kernel) rfl fun s4 h4 => ?_
  refine h4.dup hc 3 (v := 0x4) rfl (nextAt_trie (pc := 0x7dd) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s5 h5 => ?_
  refine h5.dup hc 5 (v := (cdw L)) rfl (nextAt_trie (pc := 0x7de) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s6 h6 => ?_
  refine h6.bin hc (op := .sub) rfl (nextAt_trie (pc := 0x7df) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (0x60 + 32 * rounds L).toU256 (sub4 R.len) _ rfl fun s7 h7 => ?_
  refine h7.bin hc (op := .slt) rfl (nextAt_trie (pc := 0x7e0) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (slt_head R.len) _ rfl fun s8 h8 => ?_
  refine h8.un hc (op := .iszero) rfl (nextAt_trie (pc := 0x7e1) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 (by decide +kernel) _ rfl fun s9 h9 => ?_
  refine h9.push hc [0x07, 0xea] (by decide) (nextAt_trie (pc := 0x7e2) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x7ea _ (by decide +kernel) rfl fun s10 h10 => ?_
  refine h10.jumpi_taken hc (jumpAt_trie (pc := 0x7e5) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x7ea _ (by decide +kernel) rfl fun s11 h11 => ?_
  refine h11.jumpdest hc (jumpAt_trie (pc := 0x7ea) (by decide +kernel)) (by omega) _ rfl fun s12 h12 => ?_
  refine h12.push hc [0x07, 0xf3] (by decide) (nextAt_trie (pc := 0x7eb) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x7f3 _ (by decide +kernel) rfl fun s13 h13 => ?_
  refine h13.dup hc 3 (v := 0x4) rfl (nextAt_trie (pc := 0x7ee) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s14 h14 => ?_
  refine h14.push hc [0x06, 0xec] (by decide) (nextAt_trie (pc := 0x7ef) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x6ec _ (by decide +kernel) rfl fun s15 h15 => ?_
  refine h15.jump hc (jumpAt_trie (pc := 0x7f2) (by decide +kernel)) (by decide +kernel) (by omega) 0x6ec _ (by decide +kernel) rfl fun s16 h16 => ?_
  refine h16.jumpdest hc (jumpAt_trie (pc := 0x6ec) (by decide +kernel)) (by omega) _ rfl fun s17 h17 => ?_
  refine h17.dup hc 0 (v := 0x4) rfl (nextAt_trie (pc := 0x6ed) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s18 h18 => ?_
  refine h18.calldataload hc (nextAt_trie (pc := 0x6ee) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s19 h19r => ?_
  have h19 := h19r.top_eq (b := tgtW ctx) rfl
  refine h19.push hc [0x01] (by decide) (nextAt_trie (pc := 0x6ef) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 _ (by decide +kernel) rfl fun s20 h20 => ?_
  refine h20.push hc [0x01] (by decide) (nextAt_trie (pc := 0x6f1) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 _ (by decide +kernel) rfl fun s21 h21 => ?_
  refine h21.push hc [0xa0] (by decide) (nextAt_trie (pc := 0x6f3) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xa0 _ (by decide +kernel) rfl fun s22 h22 => ?_
  refine h22.shl hc (nextAt_trie (pc := 0x6f5) (by decide +kernel)) hop.2 (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x10000000000000000000000000000000000000000 (by decide +kernel) _ rfl fun s23 h23 => ?_
  refine h23.bin hc (op := .sub) rfl (nextAt_trie (pc := 0x6f6) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) _ rfl fun s24 h24 => ?_
  refine h24.dup hc 1 (v := (tgtW ctx)) rfl (nextAt_trie (pc := 0x6f7) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s25 h25 => ?_
  refine h25.bin hc (op := .and) rfl (nextAt_trie (pc := 0x6f8) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (tgtW ctx) (and_mask160_small R.target) _ rfl fun s26 h26 => ?_
  refine h26.dup hc 1 (v := (tgtW ctx)) rfl (nextAt_trie (pc := 0x6f9) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s27 h27 => ?_
  refine h27.bin hc (op := .eq) rfl (nextAt_trie (pc := 0x6fa) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 (eqCheck_self _) _ rfl fun s28 h28 => ?_
  refine h28.push hc [0x07, 0x03] (by decide) (nextAt_trie (pc := 0x6fb) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x703 _ (by decide +kernel) rfl fun s29 h29 => ?_
  refine h29.jumpi_taken hc (jumpAt_trie (pc := 0x6fe) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x703 _ (by decide +kernel) rfl fun s30 h30 => ?_
  refine h30.jumpdest hc (jumpAt_trie (pc := 0x703) (by decide +kernel)) (by omega) _ rfl fun s31 h31 => ?_
  refine h31.swap hc 1 (S' := [0x7f3, 0x4, (tgtW ctx), 0x0, 0x0, 0x4, (cdw L), 0x17c, 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x704) (by decide +kernel)) (by omega) _ rfl fun s32 h32 => ?_
  refine h32.swap hc 0 (S' := [0x4, 0x7f3, (tgtW ctx), 0x0, 0x0, 0x4, (cdw L), 0x17c, 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x705) (by decide +kernel)) (by omega) _ rfl fun s33 h33 => ?_
  refine h33.pop hc (nextAt_trie (pc := 0x706) (by decide +kernel)) (by omega) _ rfl fun s34 h34 => ?_
  refine h34.jump hc (jumpAt_trie (pc := 0x707) (by decide +kernel)) (by decide +kernel) (by omega) 0x7f3 _ (by decide +kernel) rfl fun s35 h35 => ?_
  refine h35.jumpdest hc (jumpAt_trie (pc := 0x7f3) (by decide +kernel)) (by omega) _ rfl fun s36 h36 => ?_
  refine h36.swap hc 1 (S' := [0x0, 0x0, (tgtW ctx), 0x4, (cdw L), 0x17c, 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x7f4) (by decide +kernel)) (by omega) _ rfl fun s37 h37 => ?_
  refine h37.pop hc (nextAt_trie (pc := 0x7f5) (by decide +kernel)) (by omega) _ rfl fun s38 h38 => ?_
  refine h38.push hc [0x20] (by decide) (nextAt_trie (pc := 0x7f6) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x20 _ (by decide +kernel) rfl fun s39 h39 => ?_
  refine h39.dup hc 3 (v := 0x4) rfl (nextAt_trie (pc := 0x7f8) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s40 h40 => ?_
  refine h40.bin hc (op := .add) rfl (nextAt_trie (pc := 0x7f9) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x24 (by decide +kernel) _ rfl fun s41 h41 => ?_
  refine h41.calldataload hc (nextAt_trie (pc := 0x7fa) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s42 h42r => ?_
  have h42 := h42r.top_eq R.w24
  refine h42.push hc [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (pc := 0x7fb) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xffffffffffffffff _ (by decide +kernel) rfl fun s43 h43 => ?_
  refine h43.dup hc 1 (v := 0x40) rfl (nextAt_trie (pc := 0x804) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s44 h44 => ?_
  refine h44.bin hc (op := .gt) rfl (nextAt_trie (pc := 0x805) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (by decide +kernel) _ rfl fun s45 h45 => ?_
  refine h45.un hc (op := .iszero) rfl (nextAt_trie (pc := 0x806) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 (by decide +kernel) _ rfl fun s46 h46 => ?_
  refine h46.push hc [0x08, 0x0f] (by decide) (nextAt_trie (pc := 0x807) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x80f _ (by decide +kernel) rfl fun s47 h47 => ?_
  refine h47.jumpi_taken hc (jumpAt_trie (pc := 0x80a) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x80f _ (by decide +kernel) rfl fun s48 h48 => ?_
  refine h48.jumpdest hc (jumpAt_trie (pc := 0x80f) (by decide +kernel)) (by omega) _ rfl fun s49 h49 => ?_
  refine h49.push hc [0x08, 0x1b] (by decide) (nextAt_trie (pc := 0x810) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x81b _ (by decide +kernel) rfl fun s50 h50 => ?_
  refine h50.dup hc 5 (v := (cdw L)) rfl (nextAt_trie (pc := 0x813) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s51 h51 => ?_
  refine h51.dup hc 2 (v := 0x40) rfl (nextAt_trie (pc := 0x814) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s52 h52 => ?_
  refine h52.dup hc 6 (v := 0x4) rfl (nextAt_trie (pc := 0x815) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s53 h53 => ?_
  refine h53.bin hc (op := .add) rfl (nextAt_trie (pc := 0x816) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x44 (by decide +kernel) _ rfl fun s54 h54 => ?_
  refine h54.push hc [0x07, 0x4a] (by decide) (nextAt_trie (pc := 0x817) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x74a _ (by decide +kernel) rfl fun s55 h55 => ?_
  refine h55.jump hc (jumpAt_trie (pc := 0x81a) (by decide +kernel)) (by decide +kernel) (by omega) 0x74a _ (by decide +kernel) rfl fun s56 h56 => ?_
  exact k s56 (h56.regas (by omega) (by omega))


/-- The request's length read and checked, and its memory allocated (pc `0x74a` to `0x79e`). -/
theorem decodeAlloc {s : Frame.State} {G c : Nat} (R : DoCallReq ctx L)
    (h0 : Sh W s [0x44, (cdw L), 0x81b, 0x40, 0x0, (tgtW ctx), 0x4, (cdw L), 0x17c, 0x181, 0x3aada4d2] memA G c) (hg : c + 153 ≤ G)
    (k : ∀ s', Sh W s' [0x80, (fmpW L), 0xffffffffffffffff, (L.toU256), 0x0, 0x44, (cdw L), 0x81b, 0x40, 0x0, (tgtW ctx), 0x4, (cdw L), 0x17c, 0x181, 0x3aada4d2] memA G (c + 153) → Reach ⟨0x79e, ctx, s'⟩ P) :
    Reach ⟨0x74a, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h0.jumpdest hc (jumpAt_trie (pc := 0x74a) (by decide +kernel)) (by omega) _ rfl fun s1 h1 => ?_
  refine h1.push hc [0x00] (by decide) (nextAt_trie (pc := 0x74b) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s2 h2 => ?_
  refine h2.dup hc 2 (v := (cdw L)) rfl (nextAt_trie (pc := 0x74d) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s3 h3 => ?_
  refine h3.push hc [0x1f] (by decide) (nextAt_trie (pc := 0x74e) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1f _ (by decide +kernel) rfl fun s4 h4 => ?_
  refine h4.dup hc 3 (v := 0x44) rfl (nextAt_trie (pc := 0x750) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s5 h5 => ?_
  refine h5.bin hc (op := .add) rfl (nextAt_trie (pc := 0x751) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x63 (by decide +kernel) _ rfl fun s6 h6 => ?_
  refine h6.bin hc (op := .slt) rfl (nextAt_trie (pc := 0x752) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 (slt_tail R.len) _ rfl fun s7 h7 => ?_
  refine h7.push hc [0x07, 0x5b] (by decide) (nextAt_trie (pc := 0x753) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x75b _ (by decide +kernel) rfl fun s8 h8 => ?_
  refine h8.jumpi_taken hc (jumpAt_trie (pc := 0x756) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x75b _ (by decide +kernel) rfl fun s9 h9 => ?_
  refine h9.jumpdest hc (jumpAt_trie (pc := 0x75b) (by decide +kernel)) (by omega) _ rfl fun s10 h10 => ?_
  refine h10.dup hc 1 (v := 0x44) rfl (nextAt_trie (pc := 0x75c) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s11 h11 => ?_
  refine h11.calldataload hc (nextAt_trie (pc := 0x75d) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s12 h12r => ?_
  have h12 := h12r.top_eq R.w44
  refine h12.push hc [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (pc := 0x75e) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xffffffffffffffff _ (by decide +kernel) rfl fun s13 h13 => ?_
  refine h13.dup hc 0 (v := 0xffffffffffffffff) rfl (nextAt_trie (pc := 0x767) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s14 h14 => ?_
  refine h14.dup hc 2 (v := (L.toU256)) rfl (nextAt_trie (pc := 0x768) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s15 h15 => ?_
  refine h15.bin hc (op := .gt) rfl (nextAt_trie (pc := 0x769) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (gt_len R.len) _ rfl fun s16 h16 => ?_
  refine h16.un hc (op := .iszero) rfl (nextAt_trie (pc := 0x76a) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 (by decide +kernel) _ rfl fun s17 h17 => ?_
  refine h17.push hc [0x07, 0x76] (by decide) (nextAt_trie (pc := 0x76b) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x776 _ (by decide +kernel) rfl fun s18 h18 => ?_
  refine h18.jumpi_taken hc (jumpAt_trie (pc := 0x76e) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x776 _ (by decide +kernel) rfl fun s19 h19 => ?_
  refine h19.jumpdest hc (jumpAt_trie (pc := 0x776) (by decide +kernel)) (by omega) _ rfl fun s20 h20 => ?_
  refine h20.push hc [0x40] (by decide) (nextAt_trie (pc := 0x777) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 _ (by decide +kernel) rfl fun s21 h21 => ?_
  refine h21.mload hc (nextAt_trie (pc := 0x779) (by decide +kernel)) (by decide +kernel) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x80 (by decide +kernel) _ rfl fun s22 h22 => ?_
  refine h22.push hc [0x1f] (by decide) (nextAt_trie (pc := 0x77a) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1f _ (by decide +kernel) rfl fun s23 h23 => ?_
  refine h23.dup hc 3 (v := (L.toU256)) rfl (nextAt_trie (pc := 0x77c) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s24 h24 => ?_
  refine h24.bin hc (op := .add) rfl (nextAt_trie (pc := 0x77d) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (L + 0x1f).toU256 len_add31 _ rfl fun s25 h25 => ?_
  refine h25.push hc [0x1f] (by decide) (nextAt_trie (pc := 0x77e) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1f _ (by decide +kernel) rfl fun s26 h26 => ?_
  refine h26.un hc (op := .not) rfl (nextAt_trie (pc := 0x780) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 (by decide +kernel) _ rfl fun s27 h27 => ?_
  refine h27.swap hc 0 (S' := [(L + 0x1f).toU256, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x80, 0xffffffffffffffff, (L.toU256), 0x0, 0x44, (cdw L), 0x81b, 0x40, 0x0, (tgtW ctx), 0x4, (cdw L), 0x17c, 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x781) (by decide +kernel)) (by omega) _ rfl fun s28 h28 => ?_
  refine h28.dup hc 1 (v := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0) rfl (nextAt_trie (pc := 0x782) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s29 h29 => ?_
  refine h29.bin hc (op := .and) rfl (nextAt_trie (pc := 0x783) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (32 * rounds L).toU256 (and_len R.len) _ rfl fun s30 h30 => ?_
  refine h30.push hc [0x3f] (by decide) (nextAt_trie (pc := 0x784) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x3f _ (by decide +kernel) rfl fun s31 h31 => ?_
  refine h31.bin hc (op := .add) rfl (nextAt_trie (pc := 0x786) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (32 * rounds L + 0x3f).toU256 add3f _ rfl fun s32 h32 => ?_
  refine h32.bin hc (op := .and) rfl (nextAt_trie (pc := 0x787) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (32 * (rounds L + 1)).toU256 (and_alloc R.len) _ rfl fun s33 h33 => ?_
  refine h33.dup hc 1 (v := 0x80) rfl (nextAt_trie (pc := 0x788) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s34 h34 => ?_
  refine h34.bin hc (op := .add) rfl (nextAt_trie (pc := 0x789) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (fmpW L) add_fmp _ rfl fun s35 h35 => ?_
  refine h35.swap hc 0 (S' := [0x80, (fmpW L), 0xffffffffffffffff, (L.toU256), 0x0, 0x44, (cdw L), 0x81b, 0x40, 0x0, (tgtW ctx), 0x4, (cdw L), 0x17c, 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x78a) (by decide +kernel)) (by omega) _ rfl fun s36 h36 => ?_
  refine h36.dup hc 2 (v := 0xffffffffffffffff) rfl (nextAt_trie (pc := 0x78b) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s37 h37 => ?_
  refine h37.dup hc 2 (v := (fmpW L)) rfl (nextAt_trie (pc := 0x78c) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s38 h38 => ?_
  refine h38.bin hc (op := .gt) rfl (nextAt_trie (pc := 0x78d) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (gt_fmp R.len) _ rfl fun s39 h39 => ?_
  refine h39.dup hc 1 (v := 0x80) rfl (nextAt_trie (pc := 0x78e) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s40 h40 => ?_
  refine h40.dup hc 3 (v := (fmpW L)) rfl (nextAt_trie (pc := 0x78f) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s41 h41 => ?_
  refine h41.bin hc (op := .lt) rfl (nextAt_trie (pc := 0x790) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (lt_fmp R.len) _ rfl fun s42 h42 => ?_
  refine h42.bin hc (op := .or) rfl (nextAt_trie (pc := 0x791) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (by decide +kernel) _ rfl fun s43 h43 => ?_
  refine h43.un hc (op := .iszero) rfl (nextAt_trie (pc := 0x792) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 (by decide +kernel) _ rfl fun s44 h44 => ?_
  refine h44.push hc [0x07, 0x9e] (by decide) (nextAt_trie (pc := 0x793) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x79e _ (by decide +kernel) rfl fun s45 h45 => ?_
  refine h45.jumpi_taken hc (jumpAt_trie (pc := 0x796) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x79e _ (by decide +kernel) rfl fun s46 h46 => ?_
  exact k s46 (h46.regas (by omega) (by omega))


/-- The request's length and bytes written into the allocated memory, and the return into the body (pc `0x79e` to `0x2d2`). -/
theorem decodeCopy {s : Frame.State} {G c : Nat} (R : DoCallReq ctx L)
    (h0 : Sh W s [0x80, (fmpW L), 0xffffffffffffffff, (L.toU256), 0x0, 0x44, (cdw L), 0x81b, 0x40, 0x0, (tgtW ctx), 0x4, (cdw L), 0x17c, 0x181, 0x3aada4d2] memA G c) (hg : c + 183 + 3 * rounds L + (calculateMemoryGasCost (0xc0 + 32 * rounds L) - calculateMemoryGasCost 0xa0) ≤ G)
    (k : ∀ s', Sh W s' [0x80, (tgtW ctx), 0x181, 0x3aada4d2] (memB ctx.calldata L) G (c + 183 + 3 * rounds L + (calculateMemoryGasCost (0xc0 + 32 * rounds L) - calculateMemoryGasCost 0xa0)) → Reach ⟨0x2d2, ctx, s'⟩ P) :
    Reach ⟨0x79e, ctx, s⟩ P := by
  have hc := R.code
  have m2 : calculateMemoryGasCost 0xa0 ≤ calculateMemoryGasCost (0xa0 + 32 * rounds L) :=
    calculateMemoryGasCost_mono (by omega)
  have m3 : calculateMemoryGasCost (0xa0 + 32 * rounds L) ≤
      calculateMemoryGasCost (0xc0 + 32 * rounds L) := calculateMemoryGasCost_mono (by omega)
  refine h0.jumpdest hc (jumpAt_trie (pc := 0x79e) (by decide +kernel)) (by omega) _ rfl fun s1 h1 => ?_
  refine h1.dup hc 1 (v := (fmpW L)) rfl (nextAt_trie (pc := 0x79f) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s2 h2 => ?_
  refine h2.push hc [0x40] (by decide) (nextAt_trie (pc := 0x7a0) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x40 _ (by decide +kernel) rfl fun s3 h3 => ?_
  refine h3.mstore hc (nextAt_trie (pc := 0x7a2) (by decide +kernel)) (k := 3) (by decide +kernel) (by omega) _ rfl fun s4 h4 => ?_
  refine h4.dup hc 3 (v := (L.toU256)) rfl (nextAt_trie (pc := 0x7a3) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s5 h5 => ?_
  refine h5.dup hc 1 (v := 0x80) rfl (nextAt_trie (pc := 0x7a4) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s6 h6 => ?_
  refine h6.mstore hc (nextAt_trie (pc := 0x7a5) (by decide +kernel)) (k := 9) mstore80_cost (by omega) _ rfl fun s7 h7 => ?_
  refine h7.dup hc 6 (v := (cdw L)) rfl (nextAt_trie (pc := 0x7a6) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s8 h8 => ?_
  refine h8.push hc [0x20] (by decide) (nextAt_trie (pc := 0x7a7) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x20 _ (by decide +kernel) rfl fun s9 h9 => ?_
  refine h9.dup hc 5 (v := (L.toU256)) rfl (nextAt_trie (pc := 0x7a9) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s10 h10 => ?_
  refine h10.dup hc 8 (v := 0x44) rfl (nextAt_trie (pc := 0x7aa) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s11 h11 => ?_
  refine h11.bin hc (op := .add) rfl (nextAt_trie (pc := 0x7ab) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (0x44 + L).toU256 add44 _ rfl fun s12 h12 => ?_
  refine h12.bin hc (op := .add) rfl (nextAt_trie (pc := 0x7ac) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (0x64 + L).toU256 add64 _ rfl fun s13 h13 => ?_
  refine h13.bin hc (op := .gt) rfl (nextAt_trie (pc := 0x7ad) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 (gt_end R.len) _ rfl fun s14 h14 => ?_
  refine h14.un hc (op := .iszero) rfl (nextAt_trie (pc := 0x7ae) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1 (by decide +kernel) _ rfl fun s15 h15 => ?_
  refine h15.push hc [0x07, 0xb7] (by decide) (nextAt_trie (pc := 0x7af) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x7b7 _ (by decide +kernel) rfl fun s16 h16 => ?_
  refine h16.jumpi_taken hc (jumpAt_trie (pc := 0x7b2) (by decide +kernel)) (by decide) (by decide +kernel) (by omega) 0x7b7 _ (by decide +kernel) rfl fun s17 h17 => ?_
  refine h17.jumpdest hc (jumpAt_trie (pc := 0x7b7) (by decide +kernel)) (by omega) _ rfl fun s18 h18 => ?_
  refine h18.dup hc 3 (v := (L.toU256)) rfl (nextAt_trie (pc := 0x7b8) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s19 h19 => ?_
  refine h19.push hc [0x20] (by decide) (nextAt_trie (pc := 0x7b9) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x20 _ (by decide +kernel) rfl fun s20 h20 => ?_
  refine h20.dup hc 7 (v := 0x44) rfl (nextAt_trie (pc := 0x7bb) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s21 h21 => ?_
  refine h21.bin hc (op := .add) rfl (nextAt_trie (pc := 0x7bc) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x64 (by decide +kernel) _ rfl fun s22 h22 => ?_
  refine h22.push hc [0x20] (by decide) (nextAt_trie (pc := 0x7bd) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x20 _ (by decide +kernel) rfl fun s23 h23 => ?_
  refine h23.dup hc 3 (v := 0x80) rfl (nextAt_trie (pc := 0x7bf) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s24 h24 => ?_
  refine h24.bin hc (op := .add) rfl (nextAt_trie (pc := 0x7c0) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0xa0 (by decide +kernel) _ rfl fun s25 h25 => ?_
  refine h25.calldatacopy hc (nextAt_trie (pc := 0x7c1) (by decide +kernel)) (k := 3 + 3 * rounds L + (calculateMemoryGasCost (0xa0 + 32 * rounds L) - calculateMemoryGasCost 0xa0)) (cdc_cost R.len) (by omega) _ rfl fun s26 h26 => ?_
  refine h26.push hc [0x00] (by decide) (nextAt_trie (pc := 0x7c2) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x0 _ (by decide +kernel) rfl fun s27 h27 => ?_
  refine h27.push hc [0x20] (by decide) (nextAt_trie (pc := 0x7c4) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x20 _ (by decide +kernel) rfl fun s28 h28 => ?_
  refine h28.dup hc 5 (v := (L.toU256)) rfl (nextAt_trie (pc := 0x7c6) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s29 h29 => ?_
  refine h29.dup hc 3 (v := 0x80) rfl (nextAt_trie (pc := 0x7c7) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s30 h30 => ?_
  refine h30.bin hc (op := .add) rfl (nextAt_trie (pc := 0x7c8) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (0x80 + L).toU256 add80 _ rfl fun s31 h31 => ?_
  refine h31.bin hc (op := .add) rfl (nextAt_trie (pc := 0x7c9) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (0xa0 + L).toU256 adda0 _ rfl fun s32 h32 => ?_
  refine h32.mstore hc (nextAt_trie (pc := 0x7ca) (by decide +kernel)) (k := 3 + (calculateMemoryGasCost (0xc0 + 32 * rounds L) - calculateMemoryGasCost (0xa0 + 32 * rounds L))) (mstoreB_cost ctx.calldata R.len) (by omega) _ rfl fun s33 h33 => ?_
  refine h33.dup hc 0 (v := 0x80) rfl (nextAt_trie (pc := 0x7cb) (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) _ rfl fun s34 h34 => ?_
  refine h34.swap hc 4 (S' := [0x0, 0x80, (fmpW L), 0xffffffffffffffff, (L.toU256), 0x80, 0x44, (cdw L), 0x81b, 0x40, 0x0, (tgtW ctx), 0x4, (cdw L), 0x17c, 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x7cc) (by decide +kernel)) (by omega) _ rfl fun s35 h35 => ?_
  refine h35.pop hc (nextAt_trie (pc := 0x7cd) (by decide +kernel)) (by omega) _ rfl fun s36 h36 => ?_
  refine h36.pop hc (nextAt_trie (pc := 0x7ce) (by decide +kernel)) (by omega) _ rfl fun s37 h37 => ?_
  refine h37.pop hc (nextAt_trie (pc := 0x7cf) (by decide +kernel)) (by omega) _ rfl fun s38 h38 => ?_
  refine h38.pop hc (nextAt_trie (pc := 0x7d0) (by decide +kernel)) (by omega) _ rfl fun s39 h39 => ?_
  refine h39.pop hc (nextAt_trie (pc := 0x7d1) (by decide +kernel)) (by omega) _ rfl fun s40 h40 => ?_
  refine h40.swap hc 2 (S' := [0x81b, 0x44, (cdw L), 0x80, 0x40, 0x0, (tgtW ctx), 0x4, (cdw L), 0x17c, 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x7d2) (by decide +kernel)) (by omega) _ rfl fun s41 h41 => ?_
  refine h41.swap hc 1 (S' := [(cdw L), 0x44, 0x81b, 0x80, 0x40, 0x0, (tgtW ctx), 0x4, (cdw L), 0x17c, 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x7d3) (by decide +kernel)) (by omega) _ rfl fun s42 h42 => ?_
  refine h42.pop hc (nextAt_trie (pc := 0x7d4) (by decide +kernel)) (by omega) _ rfl fun s43 h43 => ?_
  refine h43.pop hc (nextAt_trie (pc := 0x7d5) (by decide +kernel)) (by omega) _ rfl fun s44 h44 => ?_
  refine h44.jump hc (jumpAt_trie (pc := 0x7d6) (by decide +kernel)) (by decide +kernel) (by omega) 0x81b _ (by decide +kernel) rfl fun s45 h45 => ?_
  refine h45.jumpdest hc (jumpAt_trie (pc := 0x81b) (by decide +kernel)) (by omega) _ rfl fun s46 h46 => ?_
  refine h46.swap hc 1 (S' := [0x0, 0x40, 0x80, (tgtW ctx), 0x4, (cdw L), 0x17c, 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x81c) (by decide +kernel)) (by omega) _ rfl fun s47 h47 => ?_
  refine h47.pop hc (nextAt_trie (pc := 0x81d) (by decide +kernel)) (by omega) _ rfl fun s48 h48 => ?_
  refine h48.pop hc (nextAt_trie (pc := 0x81e) (by decide +kernel)) (by omega) _ rfl fun s49 h49 => ?_
  refine h49.swap hc 2 (S' := [(cdw L), (tgtW ctx), 0x4, 0x80, 0x17c, 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x81f) (by decide +kernel)) (by omega) _ rfl fun s50 h50 => ?_
  refine h50.pop hc (nextAt_trie (pc := 0x820) (by decide +kernel)) (by omega) _ rfl fun s51 h51 => ?_
  refine h51.swap hc 2 (S' := [0x17c, 0x4, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x821) (by decide +kernel)) (by omega) _ rfl fun s52 h52 => ?_
  refine h52.swap hc 0 (S' := [0x4, 0x17c, 0x80, (tgtW ctx), 0x181, 0x3aada4d2]) rfl (nextAt_trie (pc := 0x822) (by decide +kernel)) (by omega) _ rfl fun s53 h53 => ?_
  refine h53.pop hc (nextAt_trie (pc := 0x823) (by decide +kernel)) (by omega) _ rfl fun s54 h54 => ?_
  refine h54.jump hc (jumpAt_trie (pc := 0x824) (by decide +kernel)) (by decide +kernel) (by omega) 0x17c _ (by decide +kernel) rfl fun s55 h55 => ?_
  refine h55.jumpdest hc (jumpAt_trie (pc := 0x17c) (by decide +kernel)) (by omega) _ rfl fun s56 h56 => ?_
  refine h56.push hc [0x02, 0xd2] (by decide) (nextAt_trie (pc := 0x17d) (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x2d2 _ (by decide +kernel) rfl fun s57 h57 => ?_
  refine h57.jump hc (jumpAt_trie (pc := 0x180) (by decide +kernel)) (by decide +kernel) (by omega) 0x2d2 _ (by decide +kernel) rfl fun s58 h58 => ?_
  exact k s58 (h58.regas (by omega) (by omega))

/-- **The ABI decode** (pc `0x7d7` to the body at `0x2d2`): the head's range checks, the target
read as an address, the request's length read and checked, `fmpW L` allocated, and the request
copied to `0xa0` with its length at `0x80` and a zero word after it (`memB`); `526` gas, `3` a word
copied, and the memory from `0xa0` to `0xc0 + 32 ⌈L / 32⌉`. -/
theorem decode {s : Frame.State} {G c : Nat} (R : DoCallReq ctx L)
    (h0 : Sh W s [0x4, cdw L, 0x17c, 0x181, 0x3aada4d2] memA G c)
    (hg : c + 526 + 3 * rounds L + (calculateMemoryGasCost (0xc0 + 32 * rounds L) -
      calculateMemoryGasCost 0xa0) ≤ G)
    (k : ∀ s', Sh W s' [0x80, tgtW ctx, 0x181, 0x3aada4d2] (memB ctx.calldata L) G
      (c + 526 + 3 * rounds L + (calculateMemoryGasCost (0xc0 + 32 * rounds L) -
        calculateMemoryGasCost 0xa0)) → Reach ⟨0x2d2, ctx, s'⟩ P) :
    Reach ⟨0x7d7, ctx, s⟩ P :=
  decodeHead R h0 (by omega) fun _ h1 => decodeAlloc R h1 (by omega) fun _ h2 =>
    decodeCopy R h2 (by omega) fun s3 h3 => k s3 (h3.regas (by omega) (by omega))

end Blanc.Lift.AlmProxy.Walk
