import Blanc.Lift.Usdc.Impl.GasPackedRead

/-! # Writing the packed balance after checking its bounds and blacklist flag -/

namespace Blanc.Lift.Usdc.Impl.Payment

open Jaune Blanc.Lift

variable {ctx : CallContext} {W : World} {P : Frame.Running → Prop}

private theorem jd44a9 : jumpdestOk code (0x44a9 : U256).toNat = true := by decide +kernel
private theorem jd3f6a : jumpdestOk code (0x3f6a : U256).toNat = true := by decide +kernel
private theorem jd44b2 : jumpdestOk code (0x44b2 : U256).toNat = true := by decide +kernel
private theorem jd4508 : jumpdestOk code (0x4508 : U256).toNat = true := by decide +kernel

private theorem toBlacklist {s : Frame.State} {m : Memory} {G c : Nat}
    {a : Address} {v ret : U256} {S : List U256} (hc : ctx.code = code)
    (h : Sh W s (v :: a.toU256 :: ret :: S) m G c) (room : S.length < 980)
    (bound : v.toNat < 2 ^ 255) (gas : c + 44 ≤ G)
    (k : ∀ t, Sh W t (a.toU256 :: 0x44b2 :: v :: a.toU256 :: ret :: S) m G (c + 44) →
      Reach ⟨0x3f6a, ctx, t⟩ P) : Reach ⟨0x4430, ctx, s⟩ P := by
  usdc_dest
  usdc_push [127, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] balanceMask
  usdc_dup 1
  usdc_bin .gt 0 (U256.gtCheck_eq_zero_of_toNat_le (by
    rw [show balanceMask.toNat = 2 ^ 255 - 1 by decide +kernel]
    omega))
  usdc_un .iszero 1 (by decide +kernel)
  usdc_push [0x44, 0xa9] 0x44a9
  usdc_taken 0x44a9 jd44a9 (by decide)
  usdc_dest
  usdc_push [0x44, 0xb2] 0x44b2
  usdc_dup 2
  usdc_push [0x3f, 0x6a] 0x3f6a
  usdc_jump 0x3f6a jd3f6a
  exact k _ h

private theorem toStore {s : Frame.State} {m : Memory} {G c : Nat}
    {a : Address} {v ret : U256} {S : List U256} (hc : ctx.code = code)
    (h : Sh W s (0 :: v :: a.toU256 :: ret :: S) m G c) (size : m.size = 96)
    (room : S.length < 980) (gas : c + 99 ≤ G)
    (k : ∀ t, Sh W t (balanceKey a :: v :: ret :: S) (hashMem m a) G (c + 99) →
      Reach ⟨0x452f, ctx, t⟩ P) : Reach ⟨0x44b2, ctx, s⟩ P := by
  usdc_dest
  usdc_un .iszero 1 (by decide +kernel)
  usdc_push [0x45, 0x08] 0x4508
  usdc_taken 0x4508 jd4508 (by decide)
  usdc_dest
  usdc_push [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]
    addressMask
  usdc_swap 0
  usdc_swap 1
  usdc_bin .and (a.toU256) (addressMaskRight a)
  exact hashSlot hc (by decide +kernel) h size (by simp only [List.length_set, List.length_cons]; omega) (by omega) k

private theorem storeReturn {s : Frame.State} {m : Memory} {G c charge : Nat}
    {a : Address} {v ret : U256} {S : List U256}
    (hc : ctx.code = code) (hf : WalkRules ctx.block.fork) (hs : ctx.isStatic = false)
    (hd : jumpdestOk code ret.toNat = true)
    (h : Sh W s (balanceKey a :: v :: ret :: S) m G c)
    (hot : (ctx.recipient, balanceKey a) ∈ s.accessedStorageKeys)
    (price : charge = 20000 ∨ charge = 2900 ∧ ¬ (balanceWord ctx W a = 0 ∧ v ≠ 0))
    (gas : c + charge + 8 ≤ G)
    (k : ∀ t G', G ≤ G' → Sh (sstoreWorld W ctx.recipient (balanceKey a) v) t S m G' (c + charge + 8) →
      Reach ⟨ret.toNat, ctx, t⟩ P) : Reach ⟨0x452f, ctx, s⟩ P := by
  suffices priced :
      ∀ (resume : ∀ t G', G ≤ G' →
          Sh (sstoreWorld W ctx.recipient (balanceKey a) v) t (ret :: S) m G' (c + charge) →
          Reach ⟨0x4530, ctx, t⟩ P), Reach ⟨0x452f, ctx, s⟩ P by
    refine priced fun t G' lo h => ?_
    usdc_jump (ret.toNat) hd
    exact k _ G' lo h
  intro resume
  rcases price with rfl | ⟨rfl, nz⟩
  · exact h.sstore_warm hc (nextAt_trie (by decide +kernel)) hf hs hot (by omega) _ rfl
      fun t G' lo _ h => resume t G' lo h
  · exact h.sstore_warm_nz hc (nextAt_trie (by decide +kernel)) hf hs hot nz (by omega) _ rfl
      fun t G' lo _ h => resume t G' lo h

/-- The V2.2 setter's packed write to a warm slot. The ordinary reset bound applies whenever
the write does not set a clear word. -/
theorem writeBalance {s : Frame.State} {m : Memory} {G c charge : Nat} {a : Address}
    {v ret : U256} {S : List U256} (hc : ctx.code = code) (hf : WalkRules ctx.block.fork)
    (hs : ctx.isStatic = false) (hd : jumpdestOk code ret.toNat = true)
    (h : Sh W s (v :: a.toU256 :: ret :: S) m G c) (size : m.size = 96)
    (room : S.length < 980) (bound : (balanceWord ctx W a).toNat < 2 ^ 255)
    (newBound : v.toNat < 2 ^ 255) (hot : (ctx.recipient, balanceKey a) ∈ s.accessedStorageKeys)
    (price : charge = 20000 ∨ charge = 2900 ∧ ¬ (balanceWord ctx W a = 0 ∧ v ≠ 0))
    (gas : c + 350 + charge ≤ G)
    (k : ∀ t m' G', G ≤ G' → m'.size = 96 → m'.wordAt 64 = m.wordAt 64 →
      Sh (sstoreWorld W ctx.recipient (balanceKey a) v) t S m' G' (c + 350 + charge) →
      Reach ⟨ret.toNat, ctx, t⟩ P) : Reach ⟨0x4430, ctx, s⟩ P := by
  refine Sh.warm hot (fun back => toBlacklist hc h room newBound (by omega) back) fun _ h hot => ?_
  refine Sh.warm hot (fun back => readBlacklistWarm hc hf jd44b2 h size
    (by simp only [List.length_cons]; omega) bound hot (by omega) fun _ h =>
      toStore hc h (hashMem_size size) room (by omega) back) fun _ h hot => ?_
  refine storeReturn hc hf hs hd h hot price (by omega) fun t G' lo h => ?_
  have hcost : (c + 44 + 199 + 99) + charge + 8 = c + 350 + charge := by omega
  rw [hcost] at h
  exact k t _ G' lo (hashMem_size (hashMem_size size)) (by rw [hashMem_free, hashMem_free]) h

end Blanc.Lift.Usdc.Impl.Payment
