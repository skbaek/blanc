import Blanc.Lift.Usdc.Impl.GasMoveDebit

/-! # The V2.2 movement credits its destination and emits Transfer -/

namespace Blanc.Lift.Usdc.Impl.Payment

open Jaune Blanc.Lift

variable {ctx : CallContext} {W : World} {P : Frame.Running → Prop}

private theorem jd21c9 : jumpdestOk code (0x21c9 : U256).toNat = true := by decide +kernel
private theorem jd43b5 : jumpdestOk code (0x43b5 : U256).toNat = true := by decide +kernel
private theorem jd40f9 : jumpdestOk code (0x40f9 : U256).toNat = true := by decide +kernel
private theorem jd30fe : jumpdestOk code (0x30fe : U256).toNat = true := by decide +kernel

private theorem toCreditRead {s : Frame.State} {m : Memory} {G c : Nat} {x : U256}
    {y z : Address} {S : List U256} (hc : ctx.code = code)
    (h : Sh W s (x :: y.toU256 :: z.toU256 :: 0x30fe :: S) m G c)
    (room : S.length < 960) (gas : c + 30 ≤ G)
    (k : ∀ t, Sh W t (y.toU256 :: 0x21c9 :: x :: 0x21cf :: y.toU256 ::
      0x40f9 :: x :: y.toU256 :: z.toU256 :: 0x30fe :: S) m G (c + 30) →
      Reach ⟨0x41da, ctx, t⟩ P) : Reach ⟨0x40e8, ctx, s⟩ P := by
  usdc_dest
  usdc_push [0x40, 0xf9] 0x40f9
  usdc_dup 2
  usdc_push [0x21, 0xcf] 0x21cf
  usdc_dup 3
  usdc_push [0x21, 0xc9] 0x21c9
  usdc_dup 6
  usdc_push [0x41, 0xda] 0x41da
  usdc_jump 0x41da jd41da
  exact k _ h

private theorem toCreditWrite {s : Frame.State} {m : Memory} {G c : Nat} {x old : U256}
    {y z : Address} {S : List U256} (hc : ctx.code = code)
    (h : Sh W s (old :: x :: 0x21cf :: y.toU256 :: 0x40f9 :: x :: y.toU256 :: z.toU256 :: 0x30fe :: S) m G c)
    (fits : x.toNat + old.toNat < 2 ^ 256) (room : S.length < 960) (gas : c + 86 ≤ G)
    (k : ∀ t, Sh W t ((x + old) :: y.toU256 :: 0x40f9 :: x :: y.toU256 :: z.toU256 :: 0x30fe :: S)
      m G (c + 86) → Reach ⟨0x4430, ctx, t⟩ P) : Reach ⟨0x21c9, ctx, s⟩ P := by
  usdc_dest
  usdc_swap 0
  usdc_push [0x43, 0xb5] 0x43b5
  usdc_jump 0x43b5 jd43b5
  refine safeAdd hc jd21cf h fits (by simp only [List.length_cons]; omega) (by omega) fun _ h => ?_
  exact callWrite hc h (by simp only [List.length_cons]; omega) (by omega) k

/-- The destination read sees the word in the world after the debit. -/
theorem moveCredit {s : Frame.State} {m : Memory} {G c charge : Nat} {x : U256}
    {y z : Address} {S : List U256} (hc : ctx.code = code) (hf : WalkRules ctx.block.fork)
    (hs : ctx.isStatic = false)
    (h : Sh W s (x :: y.toU256 :: z.toU256 :: 0x30fe :: S) m G c)
    (size : m.size = 96) (room : S.length < 960)
    (fits : (balanceWord ctx W y).toNat + x.toNat < 2 ^ 255)
    (hot : (ctx.recipient, balanceKey y) ∈ s.accessedStorageKeys)
    (price : charge = 20000 ∨ charge = 2900 ∧
      ¬ (balanceWord ctx W y = 0 ∧ x + balanceWord ctx W y ≠ 0))
    (gas : c + 659 + charge ≤ G)
    (k : ∀ t m' G', G ≤ G' → m'.size = 96 → m'.wordAt 64 = m.wordAt 64 →
      Sh (sstoreWorld W ctx.recipient (balanceKey y) (x + balanceWord ctx W y)) t
        (x :: y.toU256 :: z.toU256 :: 0x30fe :: S) m' G' (c + 659 + charge) →
      Reach ⟨0x40f9, ctx, t⟩ P) : Reach ⟨0x40e8, ctx, s⟩ P := by
  have bound : (balanceWord ctx W y).toNat < 2 ^ 255 := by omega
  have fitsWord : x.toNat + (balanceWord ctx W y).toNat < 2 ^ 256 := by omega
  have newBound : (x + balanceWord ctx W y).toNat < 2 ^ 255 := by
    rw [U256.toNat_add_eq_of_add_no_overflow _ _ fitsWord]
    omega
  refine Sh.warm hot (fun back => toCreditRead hc h room (by omega) back) fun _ h hot => ?_
  refine Sh.warm hot (fun back => readBalance hc hf jd21c9 h size
    (by simp only [List.length_cons]; omega) bound hot (by omega) fun _ h =>
      toCreditWrite hc h fitsWord room (by omega) back) fun _ h hot => ?_
  refine writeBalance hc hf hs jd40f9 h (hashMem_size size)
    (by simp only [List.length_cons]; omega) bound newBound hot price (by omega) fun t m' G' lo size' free h => ?_
  exact k t m' G' lo size' (free.trans (hashMem_free m y)) h

/-- Stage the amount in memory, emit the Transfer log and jump back to the ABI wrapper. -/
theorem moveReturn {s : Frame.State} {m : Memory} {G c : Nat} {x : U256}
    {y z : Address} {S : List U256} (hc : ctx.code = code) (hs : ctx.isStatic = false)
    (h : Sh W s (x :: y.toU256 :: z.toU256 :: 0x30fe :: S) m G c)
    (size : m.size = 96) (free : m.wordAt 64 = 128) (room : S.length < 960) (gas : c + 1850 ≤ G)
    (k : ∀ t m', m'.size = 160 → m'.wordAt 64 = 128 →
      Sh W t S m' G (c + 1850) → Reach ⟨0x30fe, ctx, t⟩ P) :
    Reach ⟨0x40f9, ctx, s⟩ P := by
  let m' := m.write 128 x.toBytes
  have size' : m'.size = 160 := (size_mstore size (by decide) 128 x).trans (by decide)
  have free' : m'.wordAt 64 = 128 := (wordAt_mstore_ne m 64 128 x (by decide)).trans free
  let topic : U256 := 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef
  usdc_dest
  usdc_dup 1
  usdc_push [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]
    addressMask
  usdc_bin .and (y.toU256) (maskAddress y)
  usdc_dup 3
  usdc_push [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]
    addressMask
  usdc_bin .and (z.toU256) (maskAddress z)
  usdc_push [0xdd, 0xf2, 0x52, 0xad, 0x1b, 0xe2, 0xc8, 0x9b, 0x69, 0xc2, 0xb0, 0x68, 0xfc, 0x37, 0x8d, 0xaa,
    0x95, 0x2b, 0xa7, 0xf1, 0x63, 0xc4, 0xa1, 0x16, 0x28, 0xf5, 0x5a, 0x4d, 0xf5, 0x23, 0xb3, 0xef] topic
  usdc_dup 3
  usdc_push [64] 64
  refine h.mload hc (nextAt_trie (by decide +kernel)) (by rw [size]; decide) (by omega)
    (by simp only [List.length_cons]; omega) 128 free _ rfl fun _ h => ?_
  usdc_dup 0
  usdc_dup 2
  usdc_dup 1
  refine h.mstore hc (nextAt_trie (by decide +kernel)) (k := 9) (by rw [size]; decide)
    (by omega) _ rfl fun _ h => ?_
  have h := h.mem_eq (m' := m') rfl
  usdc_push [32] 32
  usdc_bin .add 160 (by decide +kernel)
  usdc_swap 1
  usdc_pop
  usdc_pop
  usdc_push [64] 64
  refine h.mload hc (nextAt_trie (by decide +kernel)) (by rw [size']; decide) (by omega)
    (by simp only [List.length_cons, List.length_set]; omega) 128 free' _ rfl fun _ h => ?_
  usdc_dup 0
  usdc_swap 1
  usdc_bin .sub 32 (by decide +kernel)
  usdc_swap 0
  refine h.log_paid hc (count := 3) (topics := [topic, z.toU256, y.toU256]) (cost := 1756)
    (nextAt_trie (by decide +kernel)) hs rfl (by rw [size']; decide) (by decide) (by omega) _ rfl fun _ h => ?_
  usdc_pop
  usdc_pop
  usdc_pop
  usdc_jump 0x30fe jd30fe
  exact k _ m' size' free' h

end Blanc.Lift.Usdc.Impl.Payment
