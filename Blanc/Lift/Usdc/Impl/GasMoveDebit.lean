import Blanc.Lift.Usdc.Impl.GasArithmetic
import Blanc.Lift.Usdc.Impl.GasPackedWrite

/-! # The V2.2 movement checks the source and debits its packed word -/

namespace Blanc.Lift.Usdc.Impl.Payment

open Jaune Blanc.Lift

variable {ctx : CallContext} {W : World} {P : Frame.Running → Prop}

private theorem jd4004 : jumpdestOk code (0x4004 : U256).toNat = true := by decide +kernel
private theorem jd4070 : jumpdestOk code (0x4070 : U256).toNat = true := by decide +kernel
theorem jd41da : jumpdestOk code (0x41da : U256).toNat = true := by decide +kernel
private theorem jd4079 : jumpdestOk code (0x4079 : U256).toNat = true := by decide +kernel
private theorem jd40d1 : jumpdestOk code (0x40d1 : U256).toNat = true := by decide +kernel
private theorem jd40e2 : jumpdestOk code (0x40e2 : U256).toNat = true := by decide +kernel
private theorem jd4163 : jumpdestOk code (0x4163 : U256).toNat = true := by decide +kernel
theorem jd21cf : jumpdestOk code (0x21cf : U256).toNat = true := by decide +kernel
private theorem jd4430 : jumpdestOk code (0x4430 : U256).toNat = true := by decide +kernel
private theorem jd40e8 : jumpdestOk code (0x40e8 : U256).toNat = true := by decide +kernel

private theorem addressWord_ne {a : Address} (h : a ≠ 0) : a.toU256 ≠ 0 :=
  fun e => h (Address.toU256_inj (y := 0) e)

private theorem toCheck {s : Frame.State} {m : Memory} {G c : Nat} {x : U256}
    {y z : Address} {S : List U256} (hc : ctx.code = code)
    (h : Sh W s (x :: y.toU256 :: z.toU256 :: 0x30fe :: S) m G c)
    (sender : z ≠ 0) (receiver : y ≠ 0) (room : S.length < 960) (gas : c + 64 ≤ G)
    (k : ∀ t, Sh W t (z.toU256 :: 0x4079 :: x :: y.toU256 :: z.toU256 :: 0x30fe :: S)
      m G (c + 64) → Reach ⟨0x41da, ctx, t⟩ P) : Reach ⟨0x3f98, ctx, s⟩ P := by
  usdc_dest
  usdc_push [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]
    addressMask
  usdc_dup 3
  usdc_bin .and (z.toU256) (addressMaskRight z)
  usdc_push [0x40, 4] 0x4004
  usdc_taken 0x4004 jd4004 (addressWord_ne sender)
  usdc_dest
  usdc_push [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]
    addressMask
  usdc_dup 2
  usdc_bin .and (y.toU256) (addressMaskRight y)
  usdc_push [0x40, 0x70] 0x4070
  usdc_taken 0x4070 jd4070 (addressWord_ne receiver)
  usdc_dest
  usdc_push [0x40, 0x79] 0x4079
  usdc_dup 3
  usdc_push [0x41, 0xda] 0x41da
  usdc_jump 0x41da jd41da
  exact k _ h

private theorem toDebitRead {s : Frame.State} {m : Memory} {G c : Nat} {x old : U256}
    {y z : Address} {S : List U256} (hc : ctx.code = code)
    (h : Sh W s (old :: x :: y.toU256 :: z.toU256 :: 0x30fe :: S) m G c)
    (fits : x.toNat ≤ old.toNat) (room : S.length < 960) (gas : c + 53 ≤ G)
    (k : ∀ t, Sh W t (z.toU256 :: 0x40e2 :: x :: 0x21cf :: z.toU256 ::
      0x40e8 :: x :: y.toU256 :: z.toU256 :: 0x30fe :: S) m G (c + 53) →
      Reach ⟨0x41da, ctx, t⟩ P) : Reach ⟨0x4079, ctx, s⟩ P := by
  usdc_dest
  usdc_dup 1
  usdc_bin .gt 0 (U256.gtCheck_eq_zero_of_toNat_le fits)
  usdc_un .iszero 1 (by decide +kernel)
  usdc_push [0x40, 0xd1] 0x40d1
  usdc_taken 0x40d1 jd40d1 (by decide)
  usdc_dest
  usdc_push [0x40, 0xe8] 0x40e8
  usdc_dup 3
  usdc_push [0x21, 0xcf] 0x21cf
  usdc_dup 3
  usdc_push [0x40, 0xe2] 0x40e2
  usdc_dup 7
  usdc_push [0x41, 0xda] 0x41da
  usdc_jump 0x41da jd41da
  exact k _ h

/-- The shared call site of the setter. -/
theorem callWrite {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    (hc : ctx.code = code) (h : Sh W s S m G c) (room : S.length < 980)
    (gas : c + 12 ≤ G) (k : ∀ t, Sh W t S m G (c + 12) → Reach ⟨0x4430, ctx, t⟩ P) :
    Reach ⟨0x21cf, ctx, s⟩ P := by
  usdc_dest
  usdc_push [0x44, 0x30] 0x4430
  usdc_jump 0x4430 jd4430
  exact k _ h

private theorem toDebitWrite {s : Frame.State} {m : Memory} {G c : Nat} {x old : U256}
    {y z : Address} {S : List U256} (hc : ctx.code = code)
    (h : Sh W s (old :: x :: 0x21cf :: z.toU256 :: 0x40e8 :: x :: y.toU256 :: z.toU256 :: 0x30fe :: S) m G c)
    (fits : x.toNat ≤ old.toNat) (room : S.length < 960) (gas : c + 76 ≤ G)
    (k : ∀ t, Sh W t ((old - x) :: z.toU256 :: 0x40e8 :: x :: y.toU256 :: z.toU256 :: 0x30fe :: S)
      m G (c + 76) → Reach ⟨0x4430, ctx, t⟩ P) : Reach ⟨0x40e2, ctx, s⟩ P := by
  usdc_dest
  usdc_swap 0
  usdc_push [0x41, 0x63] 0x4163
  usdc_jump 0x4163 jd4163
  refine safeSub hc jd21cf h fits (by simp only [List.length_cons]; omega) (by omega) fun _ h => ?_
  exact callWrite hc h (by simp only [List.length_cons]; omega) (by omega) k

/-- Both source reads find the warm slot. The debit itself costs at most the warm reset
price, since a clear source with sufficient balance can only be debited by zero. -/
theorem moveDebit {s : Frame.State} {m : Memory} {G c : Nat} {x : U256}
    {y z : Address} {S : List U256} (hc : ctx.code = code) (hf : WalkRules ctx.block.fork)
    (hs : ctx.isStatic = false)
    (h : Sh W s (x :: y.toU256 :: z.toU256 :: 0x30fe :: S) m G c)
    (sender : z ≠ 0) (receiver : y ≠ 0) (size : m.size = 96) (room : S.length < 960)
    (bound : (balanceWord ctx W z).toNat < 2 ^ 255) (fits : x.toNat ≤ (balanceWord ctx W z).toNat)
    (hot : (ctx.recipient, balanceKey z) ∈ s.accessedStorageKeys) (gas : c + 3829 ≤ G)
    (k : ∀ t m' G', G ≤ G' → m'.size = 96 → m'.wordAt 64 = m.wordAt 64 →
      Sh (sstoreWorld W ctx.recipient (balanceKey z) (balanceWord ctx W z - x)) t
        (x :: y.toU256 :: z.toU256 :: 0x30fe :: S) m' G' (c + 3829) →
      Reach ⟨0x40e8, ctx, t⟩ P) : Reach ⟨0x3f98, ctx, s⟩ P := by
  refine Sh.warm hot (fun back => toCheck hc h sender receiver room (by omega) back) fun _ h hot => ?_
  refine Sh.warm hot (fun back => readBalance hc hf jd4079 h size
    (by simp only [List.length_cons]; omega) bound hot (by omega) fun _ h =>
      toDebitRead hc h fits room (by omega) back) fun _ h hot => ?_
  refine Sh.warm hot (fun back => readBalance hc hf jd40e2 h (hashMem_size size)
    (by simp only [List.length_cons]; omega) bound hot (by omega) fun _ h =>
      toDebitWrite hc h fits room (by omega) back) fun _ h hot => ?_
  have debitNat : (balanceWord ctx W z - x).toNat = (balanceWord ctx W z).toNat - x.toNat :=
    U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr fits)
  have newBound : (balanceWord ctx W z - x).toNat < 2 ^ 255 := by
    rw [debitNat]
    omega
  have price : ¬ (balanceWord ctx W z = 0 ∧ balanceWord ctx W z - x ≠ 0) := by
    rintro ⟨zero, ne⟩
    apply ne
    apply U256.toNat_inj
    rw [debitNat, zero, U256.toNat_zero, Nat.zero_sub]
  refine writeBalance hc hf hs jd40e8 h (hashMem_size (hashMem_size size))
    (by simp only [List.length_cons]; omega) bound newBound hot (charge := 2900)
    (Or.inr ⟨rfl, price⟩) (by omega) fun t m' G' lo size' free h => ?_
  rw [hashMem_free, hashMem_free] at free
  exact k t m' G' lo size' free h

end Blanc.Lift.Usdc.Impl.Payment
