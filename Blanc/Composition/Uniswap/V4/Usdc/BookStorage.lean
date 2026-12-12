import Blanc.Composition.Uniswap.V4.Usdc.BookKeys
import Blanc.Composition.Uniswap.V4.Proof.UsdcCutover

/-! # USDC book predicates on account storage -/

namespace Blanc.V4.Usdc.Books

open Jaune Blanc.Chain Blanc.V4.Headline

def NoAllowance (s : Storage) : Prop :=
  ∀ b, (s.get (hashSlot (usdcAllowancePre manager b) 0).toU256).toNat = 0

def balance (packed : Bool) (s : Storage) (a : Address) : Nat :=
  let n := (s.get (hashSlot (mapPre (addrWord a) 9) 0).toU256).toNat
  if packed then n % 2 ^ 255 else n

def Covered (packed : Bool) (s : Storage) : Prop :=
  ∃ holders : Finset Address, (∀ a, a ∉ holders → balance packed s a = 0) ∧
    holders.sum (balance packed s) ≤ (s.get (11 : Nat).toU256).toNat

theorem noAllowance_keys : RespectsKeys BookKey NoAllowance := by
  intro s t same prior b
  unfold NoAllowance at prior
  rw [same _ (.allowance b)]
  exact prior b

theorem covered_keys (packed : Bool) : RespectsKeys BookKey (Covered packed) := by
  intro s t same
  have eq : balance packed t = balance packed s := by
    funext a
    unfold balance
    rw [same _ (.balance a)]
  unfold Covered
  rw [eq, same _ .supply]
  exact id

theorem covered_iff (v : UsdcVersion) (w : World) :
    Covered (decide (v = .v22)) (w.state.get usdc).storage ↔
      BalancesWithin (usdcTokenOf v) w (sload usdc w 11) := by
  cases v <;> rfl

theorem seed {hist : History} {j : Nat} (initial : UsdcSeedAt hist j)
    (apart : UsdcListedApart usdcSeedPres) (inside : j < hist.runs.length) :
    NoAllowance (hist.runs[j].post.state.get usdc).storage ∧
    Covered false (hist.runs[j].post.state.get usdc).storage :=
  ⟨usdc_seed_no_allowance hist j initial apart inside,
    usdc_seed_balances_within hist j initial apart inside⟩

theorem packed_of_raw (w : World) (raw : Covered false (w.state.get usdc).storage) :
    Covered true (w.state.get usdc).storage :=
  Blanc.V4.Proof.usdc_cutover w (sload usdc w 11) raw

theorem headline {hist : History} {j : Nat} (inside : j < hist.runs.length)
    (none : NoAllowance (hist.runs[j].post.state.get usdc).storage)
    (bound : Covered true (hist.runs[j].post.state.get usdc).storage) :
    UsdcFromCreation hist j :=
  ⟨fun _ => none, fun _ => bound⟩

end Blanc.V4.Usdc.Books
