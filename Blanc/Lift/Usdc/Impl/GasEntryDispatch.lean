import Blanc.Lift.GasDispatch
import Blanc.Lift.Usdc.Impl.GasRequest
import Blanc.Lift.MemFacts

/-! # USDC V2.2 transfer dispatcher and ABI decoding -/

namespace Blanc.Lift.Usdc.Impl.Payment

open Jaune Blanc.Lift

private abbrev mem0 : Memory := Memory.empty.write 64 (U256.toBytes 128)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}
variable {y : Address} {x : U256}

local macro "stack_room" : tactic =>
  `(tactic| (simp only [List.length_cons, List.length_nil]; decide))

private theorem prologue {s : Frame.State} {G : Nat} (R : Request ctx W y x)
    (h : Sh W s [] Memory.empty G 0) (hg : 75 ≤ G)
    (k : ∀ t, Sh W t [0xa9059cbb] mem0 G 75 → Reach ⟨0x20, ctx, t⟩ P) :
    Reach ⟨0, ctx, s⟩ P := by
  have hc := R.runtime
  refine h.push hc [0x80] (by decide) (pc := 0) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 128 3 (by decide) rfl fun _ h => ?_
  refine h.push hc [0x40] (by decide) (pc := 2) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 64 6 (by decide) rfl fun _ h => ?_
  refine h.mstore hc (pc := 4) (nextAt_trie (by decide +kernel)) (k := 12)
    (by decide) (by omega) 18 rfl fun _ h => ?_
  refine h.callvalue hc (pc := 5) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 20 rfl fun _ h => ?_
  rw [R.value] at h
  refine h.dup hc 0 (v := 0) rfl (pc := 6) (nextAt_trie (by decide +kernel))
    (by omega) (by stack_room) 23 rfl fun _ h => ?_
  refine h.unary hc (op := .iszero) rfl (pc := 7) (nextAt_trie (by decide +kernel))
    (by omega) (by stack_room) 26 rfl fun _ h => ?_
  refine h.push hc [0, 0x10] (by decide) (pc := 8) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x10 29 (by decide) rfl fun _ h => ?_
  refine h.jumpi_taken hc (pc := 0xb) (jumpAt_trie (by decide +kernel)) (by decide)
    (by decide +kernel) (by omega) 0x10 39 rfl rfl fun _ h => ?_
  refine h.jumpdest hc (pc := 0x10) (jumpAt_trie (by decide +kernel)) (by omega)
    40 rfl fun _ h => ?_
  refine h.pop hc (pc := 0x11) (nextAt_trie (by decide +kernel)) (by omega) 42 rfl fun _ h => ?_
  refine h.push hc [4] (by decide) (pc := 0x12) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 4 45 (by decide) rfl fun _ h => ?_
  refine h.calldatasize hc (pc := 0x14) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 47 rfl fun _ h => ?_
  rw [R.size] at h
  refine h.bin hc (op := .lt) rfl (pc := 0x15) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 0 (by decide) 50 rfl fun _ h => ?_
  refine h.push hc [0x03, 0x6d] (by decide) (pc := 0x16) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x36d 53 (by decide) rfl fun _ h => ?_
  refine h.jumpi_fall hc (pc := 0x19) (jumpAt_trie (by decide +kernel)) (by omega)
    63 rfl fun _ h => ?_
  refine h.push hc [0] (by decide) (pc := 0x1a) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0 66 (by decide) rfl fun _ h => ?_
  refine h.calldataload hc (pc := 0x1c) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 69 rfl fun _ h => ?_
  refine h.push hc [0xe0] (by decide) (pc := 0x1d) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 224 72 (by decide) rfl fun _ h => ?_
  exact h.shrv hc (pc := 0x1f) (nextAt_trie (by decide +kernel)) (forks_opcodes _ R.fork).2
    (by omega) (by stack_room) 0xa9059cbb R.selector 75 rfl k

private theorem selectorTree {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (h : Sh W s [0xa9059cbb] mem0 G 75) (hg : 165 ≤ G)
    (k : ∀ t, Sh W t [0xa9059cbb] mem0 G 165 → Reach ⟨0x14c, ctx, t⟩ P) :
    Reach ⟨0x20, ctx, s⟩ P := by
  refine h.dup hc 0 (v := 0xa9059cbb) rfl (pc := 0x20) (nextAt_trie (by decide +kernel))
    (by omega) (by stack_room) 78 rfl fun _ h => ?_
  refine h.push hc [0x84, 0x56, 0xcb, 0x59] (by decide) (pc := 0x21)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by stack_room)
    0x8456cb59 81 (by decide) rfl fun _ h => ?_
  refine h.bin hc (op := .gt) rfl (pc := 0x26) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 0 (by decide) 84 rfl fun _ h => ?_
  refine h.push hc [0x01, 0xd3] (by decide) (pc := 0x27) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x01d3 87 (by decide) rfl fun _ h => ?_
  refine h.jumpi_fall hc (pc := 0x2a) (jumpAt_trie (by decide +kernel)) (by omega)
    97 rfl fun _ h => ?_
  refine h.dup hc 0 (v := 0xa9059cbb) rfl (pc := 0x2b) (nextAt_trie (by decide +kernel))
    (by omega) (by stack_room) 100 rfl fun _ h => ?_
  refine h.push hc [0xb7, 0xb7, 0x28, 0x99] (by decide) (pc := 0x2c)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by stack_room)
    0xb7b72899 103 (by decide) rfl fun _ h => ?_
  refine h.bin hc (op := .gt) rfl (pc := 0x31) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 1 (by decide) 106 rfl fun _ h => ?_
  refine h.push hc [0x01, 0x04] (by decide) (pc := 0x32) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x0104 109 (by decide) rfl fun _ h => ?_
  refine h.jumpi_taken hc (pc := 0x35) (jumpAt_trie (by decide +kernel)) (by decide)
    (by decide +kernel) (by omega) 0x0104 119 rfl rfl fun _ h => ?_
  refine h.jumpdest hc (pc := 0x0104) (jumpAt_trie (by decide +kernel)) (by omega)
    120 rfl fun _ h => ?_
  refine h.dup hc 0 (v := 0xa9059cbb) rfl (pc := 0x0105) (nextAt_trie (by decide +kernel))
    (by omega) (by stack_room) 123 rfl fun _ h => ?_
  refine h.push hc [0xa0, 0xcc, 0x6a, 0x68] (by decide) (pc := 0x0106)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by stack_room)
    0xa0cc6a68 126 (by decide) rfl fun _ h => ?_
  refine h.bin hc (op := .gt) rfl (pc := 0x010b) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 0 (by decide) 129 rfl fun _ h => ?_
  refine h.push hc [0x01, 0x71] (by decide) (pc := 0x010c) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x0171 132 (by decide) rfl fun _ h => ?_
  refine h.jumpi_fall hc (pc := 0x010f) (jumpAt_trie (by decide +kernel)) (by omega)
    142 rfl fun _ h => ?_
  refine h.dup hc 0 (v := 0xa9059cbb) rfl (pc := 0x0110) (nextAt_trie (by decide +kernel))
    (by omega) (by stack_room) 145 rfl fun _ h => ?_
  refine h.push hc [0xaa, 0x20, 0xe1, 0xe4] (by decide) (pc := 0x0111)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by stack_room)
    0xaa20e1e4 148 (by decide) rfl fun _ h => ?_
  refine h.bin hc (op := .gt) rfl (pc := 0x0116) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 1 (by decide) 151 rfl fun _ h => ?_
  refine h.push hc [0x01, 0x4b] (by decide) (pc := 0x0117) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x014b 154 (by decide) rfl fun _ h => ?_
  refine h.jumpi_taken hc (pc := 0x011a) (jumpAt_trie (by decide +kernel)) (by decide)
    (by decide +kernel) (by omega) 0x014b 164 rfl rfl fun _ h => ?_
  exact h.jumpdest hc (pc := 0x014b) (jumpAt_trie (by decide +kernel)) (by omega) 165 rfl k

private def missed : List (Bytes × Bytes) :=
  [([0xa0, 0xcc, 0x6a, 0x68], [0x0c, 0x5a]), ([0xa4, 0x57, 0xc2, 0xd7], [0x0c, 0x62])]

private theorem missed_ok : GasDispatch.chainOk code 0xa9059cbb 0x14c missed = true := by
  decide +kernel

private theorem selectorHit {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (h : Sh W s [0xa9059cbb] mem0 G 165) (hg : 231 ≤ G)
    (k : ∀ t, Sh W t [0xa9059cbb] mem0 G 231 → Reach ⟨0x0c9b, ctx, t⟩ P) :
    Reach ⟨0x14c, ctx, s⟩ P := by
  refine GasDispatch.chain_miss (S := []) hc (by decide) missed 0x14c 165 s missed_ok h
    (show 209 ≤ G by omega) fun _ h => ?_
  refine h.dup hc 0 (v := 0xa9059cbb) rfl (pc := 0x0162) (nextAt_trie (by decide +kernel))
    (show 212 ≤ G by omega) (by stack_room) 212 rfl fun _ h => ?_
  refine h.push hc [0xa9, 0x05, 0x9c, 0xbb] (by decide) (pc := 0x0163)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by stack_room)
    0xa9059cbb 215 (by decide) rfl fun _ h => ?_
  refine h.bin hc (op := .eq) rfl (pc := 0x0168) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 1 (by decide) 218 rfl fun _ h => ?_
  refine h.push hc [0x0c, 0x9b] (by decide) (pc := 0x0169) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x0c9b 221 (by decide) rfl fun _ h => ?_
  exact h.jumpi_taken hc (pc := 0x016c) (jumpAt_trie (by decide +kernel)) (by decide)
    (by decide +kernel) (by omega) 0x0c9b 231 rfl rfl k

private abbrev addressMask : U256 := 0xffffffffffffffffffffffffffffffffffffffff

private theorem calldataTarget (R : Request ctx W y x) :
    Bytes.toU256 (ctx.calldata.sliceD 4 32 0) &&& addressMask = y.toU256 := by
  rw [← R.target]
  generalize Bytes.toU256 (ctx.calldata.sliceD 4 32 0) = arg
  rcases arg with ⟨⟨a, b⟩, ⟨c, d⟩⟩
  change (⟨⟨a &&& 0, b &&& 0xffffffff⟩, ⟨c &&& 0xffffffffffffffff, d &&& 0xffffffffffffffff⟩⟩ : U256) =
    ⟨⟨0, b.toUInt32.toUInt64⟩, ⟨c, d⟩⟩
  have full (v : UInt64) : v &&& 0xffffffffffffffff = v := by
    rw [← UInt64.toNat_inj, UInt64.toNat_and,
      show (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt v.toBitVec.isLt
  have low : b &&& 0xffffffff = b.toUInt32.toUInt64 := by
    rw [← UInt64.toNat_inj, toUInt64_toUInt32, UInt64.toNat_and, UInt64.toNat_mod,
      show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rfl
  rw [UInt64.and_zero, low, full c, full d]

private theorem argumentGuard {s : Frame.State} {G : Nat} (R : Request ctx W y x)
    (h : Sh W s [0xa9059cbb] mem0 G 231) (hg : 271 ≤ G)
    (k : ∀ t, Sh W t [64, 4, 0x0428, 0xa9059cbb] mem0 G 271 → Reach ⟨0x0cb1, ctx, t⟩ P) :
    Reach ⟨0x0c9b, ctx, s⟩ P := by
  have hc := R.runtime
  refine h.jumpdest hc (pc := 0x0c9b) (jumpAt_trie (by decide +kernel)) (by omega)
    232 rfl fun _ h => ?_
  refine h.push hc [0x04, 0x28] (by decide) (pc := 0x0c9c) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x0428 235 (by decide) rfl fun _ h => ?_
  refine h.push hc [4] (by decide) (pc := 0x0c9f) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 4 238 (by decide) rfl fun _ h => ?_
  refine h.dup hc 0 (v := 4) rfl (pc := 0x0ca1) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 241 rfl fun _ h => ?_
  refine h.calldatasize hc (pc := 0x0ca2) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 243 rfl fun _ h => ?_
  rw [R.size] at h
  refine h.bin hc (op := .sub) rfl (pc := 0x0ca3) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 64 (by decide) 246 rfl fun _ h => ?_
  refine h.push hc [64] (by decide) (pc := 0x0ca4) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 64 249 (by decide) rfl fun _ h => ?_
  refine h.dup hc 1 (v := 64) rfl (pc := 0x0ca6) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 252 rfl fun _ h => ?_
  refine h.bin hc (op := .lt) rfl (pc := 0x0ca7) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 0 (by decide) 255 rfl fun _ h => ?_
  refine h.unary hc (op := .iszero) rfl (pc := 0x0ca8) (nextAt_trie (by decide +kernel))
    (by omega) (by stack_room) 258 rfl fun _ h => ?_
  refine h.push hc [0x0c, 0xb1] (by decide) (pc := 0x0ca9) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x0cb1 261 (by decide) rfl fun _ h => ?_
  exact h.jumpi_taken hc (pc := 0x0cac) (jumpAt_trie (by decide +kernel)) (by decide)
    (by decide +kernel) (by omega) 0x0cb1 271 rfl rfl k

private def maskBytes : Bytes :=
  [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
   0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]

private theorem abiArguments {s : Frame.State} {G : Nat} (R : Request ctx W y x)
    (h : Sh W s [64, 4, 0x0428, 0xa9059cbb] mem0 G 271) (hg : 309 ≤ G)
    (k : ∀ t, Sh W t [x, y.toU256, 0x0428, 0xa9059cbb] mem0 G 309 → Reach ⟨0x2fa6, ctx, t⟩ P) :
    Reach ⟨0x0cb1, ctx, s⟩ P := by
  have hc := R.runtime
  refine h.jumpdest hc (pc := 0x0cb1) (jumpAt_trie (by decide +kernel)) (by omega)
    272 rfl fun _ h => ?_
  refine h.pop hc (pc := 0x0cb2) (nextAt_trie (by decide +kernel)) (by omega)
    274 rfl fun _ h => ?_
  refine h.push hc maskBytes (by decide) (pc := 0x0cb3) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) addressMask 277 (by decide) rfl fun _ h => ?_
  refine h.dup hc 1 (v := 4) rfl (pc := 0x0cc8) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 280 rfl fun _ h => ?_
  refine h.calldataload hc (pc := 0x0cc9) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 283 rfl fun _ h => ?_
  refine h.bin hc (op := .and) rfl (pc := 0x0cca) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) y.toU256 (calldataTarget R) 286 rfl fun _ h => ?_
  refine h.swap hc 0 (S' := [4, y.toU256, 0x0428, 0xa9059cbb]) rfl
    (pc := 0x0ccb) (nextAt_trie (by decide +kernel)) (by omega)
    289 rfl fun _ h => ?_
  refine h.push hc [32] (by decide) (pc := 0x0ccc) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 32 292 (by decide) rfl fun _ h => ?_
  refine h.bin hc (op := .add) rfl (pc := 0x0cce) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 36 (by decide) 295 rfl fun _ h => ?_
  refine h.calldataload hc (pc := 0x0ccf) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 298 rfl fun _ h => ?_
  have h := h.top_eq R.amount
  refine h.push hc [0x2f, 0xa6] (by decide) (pc := 0x0cd0) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x2fa6 301 (by decide) rfl fun _ h => ?_
  exact h.jump hc (pc := 0x0cd3) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x2fa6 309 rfl rfl k

/-- The transfer selector and its two arguments reach the modifier wrapper after 309 gas.
Only the initial free-memory-pointer store has touched memory. -/
theorem dispatchTransfer {s : Frame.State} {G : Nat} (R : Request ctx W y x)
    (h : Sh W s [] Memory.empty G 0) (hg : 309 ≤ G)
    (k : ∀ t m, Sh W t [x, y.toU256, 0x0428, 0xa9059cbb] m G 309 →
      m.size = 96 → m.wordAt 64 = 128 → Reach ⟨0x2fa6, ctx, t⟩ P) :
    Reach ⟨0, ctx, s⟩ P := by
  refine prologue R h (by omega) fun _ h => ?_
  refine selectorTree R.runtime h (by omega) fun _ h => ?_
  refine selectorHit R.runtime h (by omega) fun _ h => ?_
  refine argumentGuard R h (by omega) fun _ h => ?_
  exact abiArguments R h hg fun t h => k t mem0 h (by decide) (Memory.wordAt_write_self _ _ _)

end Blanc.Lift.Usdc.Impl.Payment
