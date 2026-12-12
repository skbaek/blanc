import Blanc.Lift.Usdc.Impl.GasEntryDispatch
import Blanc.Lift.Usdc.Impl.GasPackedRead
import Blanc.Lift.Usdc.Impl.GasReturn
import Blanc.Lift.WordBits

/-! # USDC V2.2 transfer entry

The public wrapper checks the pause flag and both blacklist flags before jumping
into the transfer body. Counting each of those reads cold prices the prefix at
6948 gas and leaves both packed balance keys warm for the body.
-/

namespace Blanc.Lift.Usdc.Impl.Payment

open Jaune Blanc.Lift

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}
variable {y : Address} {x : U256}

private abbrev args (y : Address) (x : U256) : List U256 :=
  [x, y.toU256, 0x0428, 0xa9059cbb]

private abbrev senderStack (ctx : CallContext) (y : Address) (x : U256) : List U256 :=
  ctx.caller.toU256 :: 0 :: args y x

local macro "stack_room" : tactic =>
  `(tactic| (simp only [senderStack, args, returnStack, List.length_cons, List.length_nil]; decide))

private def pauseDivisor : Bytes :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem pauseGuard {s : Frame.State} {G : Nat} {m : Memory}
    (R : Request ctx W y x) (h : Sh W s (args y x) m G 309) (hg : 2452 ≤ G)
    (k : ∀ t G', G ≤ G' → Sh W t (0 :: args y x) m G' 2452 → Reach ⟨0x3033, ctx, t⟩ P) :
    Reach ⟨0x2fa6, ctx, s⟩ P := by
  have hc := R.runtime
  refine h.jumpdest hc (pc := 0x2fa6) (jumpAt_trie (by decide +kernel)) (by omega)
    310 rfl fun _ h => ?_
  refine h.push hc [1] (by decide) (pc := 0x2fa7) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 1 313 (by decide) rfl fun _ h => ?_
  refine h.sload hc (pc := 0x2fa9) (nextAt_trie (by decide +kernel)) R.fork
    (by omega) (by stack_room) 2413 rfl fun _ G' lo _ h => ?_
  refine h.push hc [0] (by decide) (pc := 0x2faa) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0 2416 (by decide) rfl fun _ h => ?_
  refine h.swap hc 0 (S' := word ctx W 1 :: 0 :: args y x) rfl
    (pc := 0x2fac) (nextAt_trie (by decide +kernel)) (by omega) 2419 rfl fun _ h => ?_
  refine h.push hc pauseDivisor (by decide) (pc := 0x2fad) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) (Nat.toU256 (2 ^ 160)) 2422 (by decide) rfl fun _ h => ?_
  refine h.swap hc 0 (S' := word ctx W 1 :: Nat.toU256 (2 ^ 160) :: 0 :: args y x) rfl
    (pc := 0x2fc3) (nextAt_trie (by decide +kernel)) (by omega) 2425 rfl fun _ h => ?_
  refine h.binLow hc (op := .div) rfl (pc := 0x2fc4) (nextAt_trie (by decide +kernel))
    (by omega) (by stack_room) _ rfl 2430 rfl fun _ h => ?_
  refine h.push hc [0xff] (by decide) (pc := 0x2fc5) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0xff 2433 (by decide) rfl fun _ h => ?_
  refine h.bin hc (op := .and) rfl (pc := 0x2fc7) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 0 ((WordBits.U256.and_comm _ _).trans R.unpaused) 2436 rfl fun _ h => ?_
  refine h.unary hc (op := .iszero) rfl (pc := 0x2fc8) (nextAt_trie (by decide +kernel))
    (by omega) (by stack_room) 2439 rfl fun _ h => ?_
  refine h.push hc [0x30, 0x33] (by decide) (pc := 0x2fc9) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x3033 2442 (by decide) rfl fun _ h => ?_
  exact h.jumpi_taken hc (pc := 0x2fcc) (jumpAt_trie (by decide +kernel)) (by decide)
    (by decide +kernel) (by omega) 0x3033 2452 rfl rfl fun t h => k t G' lo h

private theorem jd3f6a : jumpdestOk code (0x3f6a : U256).toNat = true := by
  decide +kernel

private theorem checkSender {s : Frame.State} {G : Nat} {m : Memory}
    (R : Request ctx W y x) (h : Sh W s (0 :: args y x) m G 2452)
    (size : m.size = 96) (hg : 4671 ≤ G)
    (k : ∀ t G', G ≤ G' →
      Sh W t (0 :: senderStack ctx y x) (hashMem m ctx.caller) G' 4671 →
      (ctx.recipient, balanceKey ctx.caller) ∈ t.accessedStorageKeys →
      Reach ⟨0x303d, ctx, t⟩ P) :
    Reach ⟨0x3033, ctx, s⟩ P := by
  have hc := R.runtime
  refine h.jumpdest hc (pc := 0x3033) (jumpAt_trie (by decide +kernel)) (by omega)
    2453 rfl fun _ h => ?_
  refine h.caller hc (pc := 0x3034) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 2455 rfl fun _ h => ?_
  refine h.push hc [0x30, 0x3d] (by decide) (pc := 0x3035) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x303d 2458 (by decide) rfl fun _ h => ?_
  refine h.dup hc 1 (v := ctx.caller.toU256) rfl (pc := 0x3038) (nextAt_trie (by decide +kernel))
    (by omega) (by stack_room) 2461 rfl fun _ h => ?_
  refine h.push hc [0x3f, 0x6a] (by decide) (pc := 0x3039) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x3f6a 2464 (by decide) rfl fun _ h => ?_
  refine h.jump hc (pc := 0x303c) (jumpAt_trie (by decide +kernel)) jd3f6a (by omega)
    0x3f6a 2472 rfl rfl fun _ h => ?_
  exact readBlacklist (ret := 0x303d) hc R.fork (by decide +kernel) h size
    (by stack_room) R.sourceBound (by omega) k

private theorem checkReceiver {s : Frame.State} {G : Nat} {m : Memory}
    (R : Request ctx W y x) (h : Sh W s (0 :: senderStack ctx y x) m G 4671)
    (size : m.size = 96) (hg : 6908 ≤ G)
    (k : ∀ t G', G ≤ G' →
      Sh W t (0 :: returnStack ctx y x) (hashMem m y) G' 6908 →
      (ctx.recipient, balanceKey y) ∈ t.accessedStorageKeys → Reach ⟨0x309d, ctx, t⟩ P) :
    Reach ⟨0x303d, ctx, s⟩ P := by
  have hc := R.runtime
  refine h.jumpdest hc (pc := 0x303d) (jumpAt_trie (by decide +kernel)) (by omega)
    4672 rfl fun _ h => ?_
  refine h.unary hc (op := .iszero) rfl (pc := 0x303e) (nextAt_trie (by decide +kernel))
    (by omega) (by stack_room) 4675 rfl fun _ h => ?_
  refine h.push hc [0x30, 0x93] (by decide) (pc := 0x303f) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x3093 4678 (by decide) rfl fun _ h => ?_
  refine h.jumpi_taken hc (pc := 0x3042) (jumpAt_trie (by decide +kernel)) (by decide)
    (by decide +kernel) (by omega) 0x3093 4688 rfl rfl fun _ h => ?_
  refine h.jumpdest hc (pc := 0x3093) (jumpAt_trie (by decide +kernel)) (by omega)
    4689 rfl fun _ h => ?_
  refine h.dup hc 3 (v := y.toU256) rfl (pc := 0x3094) (nextAt_trie (by decide +kernel))
    (by omega) (by stack_room) 4692 rfl fun _ h => ?_
  refine h.push hc [0x30, 0x9d] (by decide) (pc := 0x3095) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x309d 4695 (by decide) rfl fun _ h => ?_
  refine h.dup hc 1 (v := y.toU256) rfl (pc := 0x3098) (nextAt_trie (by decide +kernel))
    (by omega) (by stack_room) 4698 rfl fun _ h => ?_
  refine h.push hc [0x3f, 0x6a] (by decide) (pc := 0x3099) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x3f6a 4701 (by decide) rfl fun _ h => ?_
  refine h.jump hc (pc := 0x309c) (jumpAt_trie (by decide +kernel)) jd3f6a (by omega)
    0x3f6a 4709 rfl rfl fun _ h => ?_
  have bound : (balanceWord ctx W y).toNat < 2 ^ 255 := by have := R.creditBound; omega
  exact readBlacklist (ret := 0x309d) hc R.fork (by decide +kernel) h size
    (by stack_room) bound (by omega) k

/-- The three transfer operands and the return destination at the body's entry. -/
abbrev bodyStack (ctx : CallContext) (y : Address) (x : U256) : List U256 :=
  x :: y.toU256 :: ctx.caller.toU256 :: 0x30fe :: returnStack ctx y x

private theorem jumpToBody {s : Frame.State} {G : Nat} {m : Memory}
    (hc : ctx.code = code) (h : Sh W s (0 :: returnStack ctx y x) m G 6908) (hg : 6948 ≤ G)
    (k : ∀ t, Sh W t (bodyStack ctx y x) m G 6948 → Reach ⟨0x3f98, ctx, t⟩ P) :
    Reach ⟨0x309d, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x309d) (jumpAt_trie (by decide +kernel)) (by omega)
    6909 rfl fun _ h => ?_
  refine h.unary hc (op := .iszero) rfl (pc := 0x309e) (nextAt_trie (by decide +kernel))
    (by omega) (by stack_room) 6912 rfl fun _ h => ?_
  refine h.push hc [0x30, 0xf3] (by decide) (pc := 0x309f) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x30f3 6915 (by decide) rfl fun _ h => ?_
  refine h.jumpi_taken hc (pc := 0x30a2) (jumpAt_trie (by decide +kernel)) (by decide)
    (by decide +kernel) (by omega) 0x30f3 6925 rfl rfl fun _ h => ?_
  refine h.jumpdest hc (pc := 0x30f3) (jumpAt_trie (by decide +kernel)) (by omega)
    6926 rfl fun _ h => ?_
  refine h.push hc [0x30, 0xfe] (by decide) (pc := 0x30f4) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x30fe 6929 (by decide) rfl fun _ h => ?_
  refine h.caller hc (pc := 0x30f7) (nextAt_trie (by decide +kernel)) (by omega)
    (by stack_room) 6931 rfl fun _ h => ?_
  refine h.dup hc 6 (v := y.toU256) rfl (pc := 0x30f8) (nextAt_trie (by decide +kernel))
    (by omega) (by stack_room) 6934 rfl fun _ h => ?_
  refine h.dup hc 6 (v := x) rfl (pc := 0x30f9) (nextAt_trie (by decide +kernel))
    (by omega) (by stack_room) 6937 rfl fun _ h => ?_
  refine h.push hc [0x3f, 0x98] (by decide) (pc := 0x30fa) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by stack_room) 0x3f98 6940 (by decide) rfl fun _ h => ?_
  exact h.jump hc (pc := 0x30fd) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x3f98 6948 rfl rfl k

/-- A fresh USDC V2.2 transfer frame reaches the transfer body with its arguments,
both balance keys warm, and at least `G - 6948` gas left. -/
theorem entryTransfer {s : Frame.State} {G : Nat} (R : Request ctx W y x)
    (h : Sh W s [] Memory.empty G 0) (hg : 6948 ≤ G)
    (k : ∀ t G' m, G ≤ G' → Sh W t (bodyStack ctx y x) m G' 6948 →
      m.size = 96 → m.wordAt 64 = 128 →
      (ctx.recipient, balanceKey ctx.caller) ∈ t.accessedStorageKeys →
      (ctx.recipient, balanceKey y) ∈ t.accessedStorageKeys → Reach ⟨0x3f98, ctx, t⟩ P) :
    Reach ⟨0, ctx, s⟩ P := by
  refine dispatchTransfer R h (by omega) fun _ m h size free => ?_
  refine pauseGuard R h (by omega) fun _ G₁ lo₁ h => ?_
  refine checkSender R h size (by omega) fun _ G₂ lo₂ h hotSender => ?_
  refine Sh.warm (pc' := 0x309d) (R := fun t => ∃ G₃, G₂ ≤ G₃ ∧
    Sh W t (0 :: returnStack ctx y x) (hashMem (hashMem m ctx.caller) y) G₃ 6908 ∧
    (ctx.recipient, balanceKey y) ∈ t.accessedStorageKeys) hotSender
    (fun back => checkReceiver R h (hashMem_size size) (by omega) fun t G₃ lo₃ h hotReceiver =>
      back t ⟨G₃, lo₃, h, hotReceiver⟩) ?_
  rintro _ ⟨G₃, lo₃, h, hotReceiver⟩ hotSender
  refine Sh.warm (pc' := 0x3f98) (R := fun t =>
    Sh W t (bodyStack ctx y x) (hashMem (hashMem m ctx.caller) y) G₃ 6948 ∧
    (ctx.recipient, balanceKey y) ∈ t.accessedStorageKeys) hotSender
    (fun back => Sh.warm hotReceiver (fun next => jumpToBody R.runtime h (by omega) next)
      fun t h hotReceiver => back t ⟨h, hotReceiver⟩) ?_
  rintro t ⟨h, hotReceiver⟩ hotSender
  exact k t G₃ _ (by omega) h (hashMem_size (hashMem_size size))
    ((hashMem_free _ _).trans ((hashMem_free _ _).trans free)) hotSender hotReceiver

end Blanc.Lift.Usdc.Impl.Payment
