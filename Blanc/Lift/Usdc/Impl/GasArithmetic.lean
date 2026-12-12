import Blanc.Lift.Usdc.Impl.GasSteps

/-! # Successful SafeMath calls inside the V2.2 transfer -/

namespace Blanc.Lift.Usdc.Impl.Payment

open Jaune Blanc.Lift

variable {ctx : CallContext} {W : World} {P : Frame.Running → Prop}

private theorem jd41d4 : jumpdestOk code (0x41d4 : U256).toNat = true := by decide +kernel
private theorem jd4429 : jumpdestOk code (0x4429 : U256).toNat = true := by decide +kernel

theorem debit_toNat {x old : U256} (fits : x.toNat ≤ old.toNat) :
    (old - x).toNat = old.toNat - x.toNat :=
  U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr fits)

theorem credit_toNat {x old : U256} (fits : x.toNat + old.toNat < 2 ^ 256) :
    (x + old).toNat = x.toNat + old.toNat := by
  rw [U256.toNat_add, Nat.lowBits_eq_of_lt fits]

/-- SafeMath subtraction with a debit no greater than the loaded balance. -/
theorem safeSub {s : Frame.State} {m : Memory} {G c : Nat} {x old ret : U256}
    {S : List U256} (hc : ctx.code = code) (hd : jumpdestOk code ret.toNat = true)
    (h : Sh W s (x :: old :: ret :: S) m G c) (fits : x.toNat ≤ old.toNat)
    (room : S.length < 980) (gas : c + 49 ≤ G)
    (k : ∀ t, Sh W t ((old - x) :: S) m G (c + 49) → Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x4163, ctx, s⟩ P := by
  usdc_dest
  usdc_push [0] 0
  usdc_dup 2
  usdc_dup 2
  usdc_bin .gt 0 (U256.gtCheck_eq_zero_of_toNat_le fits)
  usdc_un .iszero 1 (by decide +kernel)
  usdc_push [0x41, 0xd4] 0x41d4
  usdc_taken 0x41d4 jd41d4 (by decide)
  usdc_dest
  usdc_pop
  usdc_swap 0
  usdc_bin .sub (old - x) rfl
  usdc_swap 0
  usdc_jump (ret.toNat) hd
  exact k _ h

/-- SafeMath addition when the credited balance fits in a word. -/
theorem safeAdd {s : Frame.State} {m : Memory} {G c : Nat} {x old ret : U256}
    {S : List U256} (hc : ctx.code = code) (hd : jumpdestOk code ret.toNat = true)
    (h : Sh W s (x :: old :: ret :: S) m G c) (fits : x.toNat + old.toNat < 2 ^ 256)
    (room : S.length < 980) (gas : c + 59 ≤ G)
    (k : ∀ t, Sh W t ((x + old) :: S) m G (c + 59) → Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x43b5, ctx, s⟩ P := by
  usdc_dest
  usdc_push [0] 0
  usdc_dup 2
  usdc_dup 2
  usdc_bin .add (x + old) rfl
  usdc_dup 3
  usdc_dup 1
  usdc_bin .lt 0 (U256.ltCheck_eq_zero_of_toNat_le (by rw [credit_toNat fits]; omega))
  usdc_un .iszero 1 (by decide +kernel)
  usdc_push [0x44, 0x29] 0x4429
  usdc_taken 0x4429 jd4429 (by decide)
  usdc_dest
  usdc_swap 3
  usdc_swap 2
  usdc_pop
  usdc_pop
  usdc_pop
  usdc_jump (ret.toNat) hd
  exact k _ h

end Blanc.Lift.Usdc.Impl.Payment
