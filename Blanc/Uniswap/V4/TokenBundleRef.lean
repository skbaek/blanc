import Blanc.Uniswap.V4.Solvency

/-!
# Reference copy for the token bundling (temporary, not delivered; episode mac-uni-token-bundle-20261128)

The token-side statements (`v4_solvent`, `v4_ledger_token`, `BackedToken`, and the token premise
`Token.HonestOn` with its `HonestArrival`) and the two structures the bundling replaces (`Token`,
`Token.Reader`), with bodies verbatim from Blanc `claude/blanc-uniswap-line-v1` at `7be536ea`
(docstrings dropped). Unchanged definitions are used from `Blanc.V4` and `Blanc.Chain`. Not
imported by `Blanc.lean`; deleted at the end of the unit, its text kept in the evidence.
-/

namespace Blanc.TokenRef

open Jaune Blanc.Chain
open Blanc.V4 (manager Pos ManagerRooted Locked Named HashesApart listedPre obligations postedDeltas
  unposted inProgress syncedCurrency syncedReserve)

/-! ### `Blanc/Chain/TokenPremise.lean` -/

structure Token where
  addr : Address
  addr_ne_zero : addr ≠ 0

structure Token.Reader (tok : Address) where
  reads : List Address
  bal : World → Address → Nat
  lt : ∀ w a, bal w a < 2 ^ 256
  loc : ∀ w w', (∀ a ∈ reads, ∀ k, (w.state.get a).storage.get k = (w'.state.get a).storage.get k) →
    bal w = bal w'

def HonestArrival (m : Address) {tok : Address} (R : Token.Reader tok) (start : Nat) (s : Scan) (pt : Point) :
    Prop :=
  let bal := fun w => R.bal w m
  (∀ w, s.prev = some w → pt.restored = false → bal pt.world < bal w →
      ∃ a, innermostAllow s.stack = some a ∧ bal w - bal pt.world ≤ a) ∧
  (∀ e ∈ (arrive m tok bal start s pt).closed, start ≤ e.site → IsBalanceQuery m tok e.siteCtx e.sp →
      ∀ x, decodedWord? e.sp.result = some x → x = bal e.sp.child.enteredWorld)

def Token.HonestOn (m : Address) {tok : Address} (R : Token.Reader tok) (hist : History) (p q : hist.Place) :
    Prop :=
  ∀ j : hist.Place, p < j → j ≤ q →
    HonestArrival m R p.val (scanBefore m tok (fun w => R.bal w m) p.val hist.points j.val) (hist.pt j)

/-! ### `Blanc/Uniswap/V4/Solvency.lean` -/

def BackedToken (hist : History) {c : Address} (R : Token.Reader c) (p q : hist.Place)
    (holders : Finset Address) (positions : Finset Pos) : Prop :=
  let w := hist.world q
  let bal : World → Nat := fun w => R.bal w manager
  let lhs : ℚ := (obligations w c holders positions : ℚ) + (postedDeltas hist p q c : ℚ) +
    (unposted hist c bal p q c : ℚ) + (inProgress hist c bal p q : ℚ)
  lhs ≤ (bal w : ℚ) ∧ (syncedCurrency w = c → lhs ≤ (syncedReserve w : ℚ))

def v4_ledger_token : Prop :=
  ∀ (hist : History) (c : Token) (R : Token.Reader c.addr) (p q : hist.Place),
    ManagerRooted hist p → p ≤ q → Named hist q →
    Token.HonestOn manager R hist p q →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      HashesApart hist p q (listedPre c.addr holders positions) →
      BackedToken hist R p q holders positions

def v4_solvent : Prop :=
  ∀ (hist : History) (c : Token) (R : Token.Reader c.addr) (p q : hist.Place),
    ManagerRooted hist p → p ≤ q → hist.Observed q → Locked (hist.world q) →
    Token.HonestOn manager R hist p q →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      HashesApart hist p q (listedPre c.addr holders positions) →
      obligations (hist.world q) c.addr holders positions ≤ R.bal (hist.world q) manager

end Blanc.TokenRef
