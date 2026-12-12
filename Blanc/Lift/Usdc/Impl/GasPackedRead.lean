import Blanc.Lift.Usdc.Impl.GasSteps

/-! # The packed balance and blacklist readers in USDC V2.2 -/

namespace Blanc.Lift.Usdc.Impl.Payment

open Jaune Blanc.Lift

variable {ctx : CallContext} {W : World} {P : Frame.Running → Prop}

/-- The scratch words written when the V2.2 routines hash a balance key. -/
def hashMem (m : Memory) (a : Address) : Memory :=
  (m.write 0 a.toU256.toBytes).write 32 (9 : U256).toBytes

private theorem scratchSize {m : Memory} (a : Address) (size : m.size = 96) :
    (m.write 0 a.toU256.toBytes).size = 96 :=
  (size_mstore size (by decide) 0 a.toU256).trans (by decide)

theorem hashMem_size {m : Memory} {a : Address} (size : m.size = 96) :
    (hashMem m a).size = 96 :=
  (size_mstore (scratchSize a size) (by decide) 32 9).trans (by decide)

theorem hashMem_free (m : Memory) (a : Address) : (hashMem m a).wordAt 64 = m.wordAt 64 := by
  unfold hashMem
  rw [wordAt_mstore_ne _ _ _ _ (by decide), wordAt_mstore_ne _ _ _ _ (by decide)]

private theorem hashMem_hash (m : Memory) (a : Address) :
    keccakBytes (Array.sliceD (hashMem m a).data 0 64 0) = balanceKey a := by
  refine twoWords_window (hashMem m a) 0 a.toU256 9 ?_ ?_
  · unfold hashMem
    rw [wordAt_mstore_ne _ _ _ _ (by decide)]
    exact wordAt_mstore _ _ _
  · exact wordAt_mstore _ _ _

/-- The hash body has identical bytes in the two readers and the setter. -/
def hashSteps (pc : Nat) : Bool :=
  let dec := getOpT 15 codeTrie.bytes
  nextAtD dec pc (.push [0] (by decide)) &&
  nextAtD dec (pc + 2) (.plain (.swap 0)) &&
  nextAtD dec (pc + 3) (.plain (.dup 1)) &&
  nextAtD dec (pc + 4) (.plain .mstore) &&
  nextAtD dec (pc + 5) (.push [9] (by decide)) &&
  nextAtD dec (pc + 7) (.push [32] (by decide)) &&
  nextAtD dec (pc + 9) (.plain .mstore) &&
  nextAtD dec (pc + 10) (.push [64] (by decide)) &&
  nextAtD dec (pc + 12) (.plain (.swap 0)) &&
  nextAtD dec (pc + 13) (.plain .keccak256)

/-- Store the address and mapping seed at offsets 0 and 32 and hash their 64-byte window. -/
theorem hashSlot {pc : Nat} {s : Frame.State} {a : Address} {S : List U256}
    {m : Memory} {G c : Nat} (hc : ctx.code = code) (steps : hashSteps pc = true)
    (h : Sh W s (a.toU256 :: S) m G c) (size : m.size = 96) (room : S.length < 1010)
    (gas : c + 69 ≤ G)
    (k : ∀ t, Sh W t (balanceKey a :: S) (hashMem m a) G (c + 69) →
      Reach ⟨pc + 14, ctx, t⟩ P) : Reach ⟨pc, ctx, s⟩ P := by
  simp only [hashSteps, Bool.and_eq_true] at steps
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨d0, d2⟩, d3⟩, d4⟩, d5⟩, d7⟩, d9⟩, d10⟩, d12⟩, d13⟩ := steps
  refine h.push hc [0] (by decide) (nextAt_trie d0) (by decide) (by omega)
    (by simp only [List.length_cons]; omega) 0 _ (by decide) rfl fun _ h => ?_
  refine h.swap hc 0 (S' := a.toU256 :: 0 :: S) rfl (nextAt_trie d2) (by omega) _ rfl fun _ h => ?_
  refine h.dup hc 1 rfl (nextAt_trie d3) (by omega) (by simp only [List.length_cons]; omega)
    _ rfl fun _ h => ?_
  refine h.mstore hc (nextAt_trie d4) (k := 3) (by rw [size]; decide) (by omega)
    _ rfl fun _ h => ?_
  refine h.push hc [9] (by decide) (nextAt_trie d5) (by decide) (by omega)
    (by simp only [List.length_cons]; omega) 9 _ (by decide) rfl fun _ h => ?_
  refine h.push hc [32] (by decide) (nextAt_trie d7) (by decide) (by omega)
    (by simp only [List.length_cons]; omega) 32 _ (by decide) rfl fun _ h => ?_
  refine h.mstore hc (nextAt_trie d9) (k := 3) (by
    change Gas.veryLow + (calculateMemoryGasCost (memorySizeAfterAccesses
      (m.write 0 a.toU256.toBytes).size [(32, 32)]) -
      calculateMemoryGasCost (m.write 0 a.toU256.toBytes).size) = 3
    rw [scratchSize a size]
    decide) (by omega)
    _ rfl fun _ h => ?_
  refine h.push hc [64] (by decide) (nextAt_trie d10) (by decide) (by omega)
    (by simp only [List.length_cons]; omega) 64 _ (by decide) rfl fun _ h => ?_
  refine h.swap hc 0 (S' := 0 :: 64 :: S) rfl (nextAt_trie d12) (by omega) _ rfl fun _ h => ?_
  exact h.keccak hc (nextAt_trie d13) (by
    change memorySizeAfterAccess (hashMem m a).size 0 64 = (hashMem m a).size
    rw [hashMem_size size]
    decide) (k := 42)
    (by decide) (by omega) (by omega) (balanceKey a) (hashMem_hash m a) _ rfl k

private theorem blacklistHash {s : Frame.State} {a : Address} {S : List U256}
    {m : Memory} {G c : Nat} (hc : ctx.code = code) (h : Sh W s (a.toU256 :: S) m G c)
    (size : m.size = 96) (room : S.length < 1010) (gas : c + 76 ≤ G)
    (k : ∀ t, Sh W t (balanceKey a :: S) (hashMem m a) G (c + 76) →
      Reach ⟨0x3f8f, ctx, t⟩ P) : Reach ⟨0x3f6a, ctx, s⟩ P := by
  usdc_dest
  usdc_push [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]
    addressMask
  usdc_bin .and (a.toU256) (maskAddress a)
  exact hashSlot hc (by decide +kernel) h size room (by omega) k

private theorem blacklistReturn {s : Frame.State} {a : Address} {ret : U256} {S : List U256}
    {m : Memory} {G c : Nat} (hc : ctx.code = code) (hf : WalkRules ctx.block.fork)
    (hd : jumpdestOk code ret.toNat = true) (h : Sh W s (balanceWord ctx W a :: ret :: S) m G c)
    (room : S.length < 1000) (bound : (balanceWord ctx W a).toNat < 2 ^ 255) (gas : c + 23 ≤ G)
    (k : ∀ t, Sh W t (0 :: S) m G (c + 23) → Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x3f90, ctx, s⟩ P := by
  have flagClear : balanceWord ctx W a >>> 255 = 0 := by
    apply U256.toNat_inj
    rw [U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt bound]
    rfl
  usdc_push [255] 255
  refine h.shrv hc (nextAt_trie (by decide +kernel)) hf.shifts (by omega)
    (by simp only [List.length_cons]; omega) 0 flagClear _ rfl fun _ h => ?_
  usdc_push [1] 1
  usdc_bin .eq 0 (by decide +kernel)
  usdc_swap 0
  usdc_jump (ret.toNat) hd
  exact k _ h

/-- The blacklist reader sees a clear flag and warms the account's packed word. -/
theorem readBlacklist {s : Frame.State} {m : Memory} {G c : Nat} {a : Address} {ret : U256}
    {S : List U256} (hc : ctx.code = code) (hf : WalkRules ctx.block.fork)
    (hd : jumpdestOk code ret.toNat = true) (h : Sh W s (a.toU256 :: ret :: S) m G c)
    (size : m.size = 96) (room : S.length < 1000) (bound : (balanceWord ctx W a).toNat < 2 ^ 255)
    (gas : c + 2199 ≤ G)
    (k : ∀ t G', G ≤ G' → Sh W t (0 :: S) (hashMem m a) G' (c + 2199) →
      (ctx.recipient, balanceKey a) ∈ t.accessedStorageKeys → Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x3f6a, ctx, s⟩ P := by
  refine blacklistHash hc h size (by simp only [List.length_cons]; omega) (by omega) fun _ h => ?_
  refine h.sload_mark hc (nextAt_trie (by decide +kernel)) hf (by omega)
    (by simp only [List.length_cons]; omega) _ rfl fun _ G' lo _ h hot => ?_
  refine Sh.warm hot (fun back => blacklistReturn hc hf hd h room bound (by omega) back) ?_
  exact fun t h warm => k t G' lo h warm

/-- The same blacklist reader when its storage word is already warm. -/
theorem readBlacklistWarm {s : Frame.State} {m : Memory} {G c : Nat} {a : Address} {ret : U256}
    {S : List U256} (hc : ctx.code = code) (hf : WalkRules ctx.block.fork)
    (hd : jumpdestOk code ret.toNat = true) (h : Sh W s (a.toU256 :: ret :: S) m G c)
    (size : m.size = 96) (room : S.length < 1000) (bound : (balanceWord ctx W a).toNat < 2 ^ 255)
    (hot : (ctx.recipient, balanceKey a) ∈ s.accessedStorageKeys) (gas : c + 199 ≤ G)
    (k : ∀ t, Sh W t (0 :: S) (hashMem m a) G (c + 199) →
      Reach ⟨ret.toNat, ctx, t⟩ P) : Reach ⟨0x3f6a, ctx, s⟩ P := by
  refine Sh.warm hot (fun back => blacklistHash hc h size
    (by simp only [List.length_cons]; omega) (by omega) back) fun _ h hot => ?_
  refine h.sload_warm hc (nextAt_trie (by decide +kernel)) hf hot (by omega)
    (by simp only [List.length_cons]; omega) _ rfl fun _ h => ?_
  exact blacklistReturn hc hf hd h room bound (by omega) k

private theorem balanceHash {s : Frame.State} {a : Address} {S : List U256}
    {m : Memory} {G c : Nat} (hc : ctx.code = code) (h : Sh W s (a.toU256 :: S) m G c)
    (size : m.size = 96) (room : S.length < 1010) (gas : c + 76 ≤ G)
    (k : ∀ t, Sh W t (balanceKey a :: S) (hashMem m a) G (c + 76) →
      Reach ⟨0x41ff, ctx, t⟩ P) : Reach ⟨0x41da, ctx, s⟩ P := by
  usdc_dest
  usdc_push [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]
    addressMask
  usdc_bin .and (a.toU256) (maskAddress a)
  exact hashSlot hc (by decide +kernel) h size room (by omega) k

/-- The balance reader keeps all low bits of an unblacklisted account's warm word. -/
theorem readBalance {s : Frame.State} {m : Memory} {G c : Nat} {a : Address} {ret : U256}
    {S : List U256} (hc : ctx.code = code) (hf : WalkRules ctx.block.fork)
    (hd : jumpdestOk code ret.toNat = true) (h : Sh W s (a.toU256 :: ret :: S) m G c)
    (size : m.size = 96) (room : S.length < 1000) (bound : (balanceWord ctx W a).toNat < 2 ^ 255)
    (hot : (ctx.recipient, balanceKey a) ∈ s.accessedStorageKeys) (gas : c + 193 ≤ G)
    (k : ∀ t, Sh W t (balanceWord ctx W a :: S) (hashMem m a) G (c + 193) →
      Reach ⟨ret.toNat, ctx, t⟩ P) : Reach ⟨0x41da, ctx, s⟩ P := by
  refine Sh.warm hot (fun back => balanceHash hc h size
    (by simp only [List.length_cons]; omega) (by omega) back) fun _ h hot => ?_
  refine h.sload_warm hc (nextAt_trie (by decide +kernel)) hf hot (by omega)
    (by simp only [List.length_cons]; omega) _ rfl fun _ h => ?_
  usdc_push [127, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] balanceMask
  usdc_bin .and (balanceWord ctx W a) (maskBalance bound)
  usdc_swap 0
  usdc_jump (ret.toNat) hd
  exact k _ h

end Blanc.Lift.Usdc.Impl.Payment
