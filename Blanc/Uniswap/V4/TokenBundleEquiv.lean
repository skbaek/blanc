import Blanc.Uniswap.V4.TokenBundleRef

/-!
# The bundled token statements mean what the frozen ones meant (temporary, not delivered)

Episode `mac-uni-token-bundle-20261128`. `v4_solvent` and `v4_ledger_token` with the bundled
`Token` (an address, and how its balances are laid out in storage) are equivalent to their forms
at Blanc `7be536ea` (`Blanc.TokenRef`, the verbatim copy), which quantify over a pair of a token
and a reader of its address.

The bijection is the obvious one (`tokenEquiv`): a bundled token is its address part and its
reader part, and back; both round trips are the identity by structure eta. Every definition that
reads a token reads only `addr` and the reader's fields, so the token premise, the backing
inequality and both statements agree with their reference copies definitionally
(`honestOn_ofRef`, `backedToken_ofRef`: `Iff.rfl`).
-/

namespace Blanc.TokenBundleEquiv

open Jaune Blanc.Chain Blanc.V4

/-- The bundled token of a reference token and a reader of its address. -/
def ofRef (c : TokenRef.Token) (R : TokenRef.Token.Reader c.addr) : Token :=
  ⟨c.addr, c.addr_ne_zero, R.reads, R.bal, R.lt, R.loc⟩

/-- A bundled token's reference token. -/
def toRefToken (c : Token) : TokenRef.Token := ⟨c.addr, c.addr_ne_zero⟩

/-- A bundled token's reference reader, of its address. -/
def toRefReader (c : Token) : TokenRef.Token.Reader (toRefToken c).addr :=
  ⟨c.reads, c.balance, c.balance_lt, c.balance_local⟩

/-- **The bijection** between bundled tokens and pairs of a token and a reader of its address. -/
def tokenEquiv : Token ≃ (Σ c : TokenRef.Token, TokenRef.Token.Reader c.addr) where
  toFun c := ⟨toRefToken c, toRefReader c⟩
  invFun x := ofRef x.1 x.2
  left_inv _ := rfl
  right_inv _ := rfl

theorem ofRef_addr (c : TokenRef.Token) (R : TokenRef.Token.Reader c.addr) : (ofRef c R).addr = c.addr :=
  rfl

theorem ofRef_balance (c : TokenRef.Token) (R : TokenRef.Token.Reader c.addr) :
    (ofRef c R).balance = R.bal :=
  rfl

/-- The token premise on the bundled token is the reference premise on its reader. -/
theorem honestOn_ofRef (m : Address) (c : TokenRef.Token) (R : TokenRef.Token.Reader c.addr)
    (hist : History) (p q : hist.Place) :
    Token.HonestOn m (ofRef c R) hist p q ↔ TokenRef.Token.HonestOn m R hist p q :=
  Iff.rfl

/-- The backing inequality on the bundled token is the reference one on its reader. -/
theorem backedToken_ofRef (hist : History) (c : TokenRef.Token) (R : TokenRef.Token.Reader c.addr)
    (p q : hist.Place) (holders : Finset Address) (positions : Finset Pos) :
    BackedToken hist (ofRef c R) p q holders positions ↔ TokenRef.BackedToken hist R p q holders positions :=
  Iff.rfl

/-- **`v4_solvent` is its frozen form.** -/
theorem v4_solvent_iff : Blanc.V4.v4_solvent ↔ TokenRef.v4_solvent := by
  constructor
  · intro h hist c R p q
    exact h hist (ofRef c R) p q
  · intro h hist c p q
    exact h hist (toRefToken c) (toRefReader c) p q

/-- **`v4_ledger_token` is its form at `7be536ea`.** -/
theorem v4_ledger_token_iff : Blanc.V4.v4_ledger_token ↔ TokenRef.v4_ledger_token := by
  constructor
  · intro h hist c R p q
    exact h hist (ofRef c R) p q
  · intro h hist c p q
    exact h hist (toRefToken c) (toRefReader c) p q

end Blanc.TokenBundleEquiv
