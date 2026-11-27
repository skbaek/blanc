import Blanc.Uniswap.V4.Ledger

/-!
# The accounting lemma (F3) and solvency (F4), as statements

Each is a `def … : Prop`, for the user to review and freeze; nothing here is proved.

**F3, the accounting lemma** (a lemma of F4, never a headline). It concludes at a place `q` of a
history, from premises over the stretch from a rooted place `p` up to `q` only, starting from the
ledger of `p`'s world (the balance as read; no transfer in progress, nothing posted or pending,
since at a rooted place the manager's transient storage is empty). At every named point `q`, for
the currency `c`:

  obligations + posted deltas + unposted amounts + what transfers in progress may still take
    ≤ the manager's balance,

in `ℚ`, and, while `c` is the synced currency, the same sum ≤ the saved reserve. For native ether
the transfer term is the value of the manager's paying call at its call step, and there is no
reserve bound (the reserve is not used for ether).

The obligations here are those of listed distinct holders and positions, read from storage
(claim tokens, the accrued protocol fees as stored, each position's floored claim). The inductive
invariant behind the lemma carries more (the claim total over all holders, the unwrapped fees,
the rational pool potential: `model-join.md`); those are ghosts of the proof and of C2's
relation, and are not in this statement (departure 1 on the sheet).

**F4, solvency** (`v4_solvent`, and `v4_solvent_ether` for native ether). At every observed place
at which the manager is locked, its balance of the currency is at least the claim tokens of any
distinct holders, plus the accrued protocol fees, plus the claims of any distinct positions.
-/

namespace Blanc.V4

open Jaune Blanc.Chain

/-- The manager's ether balance, as a natural number. -/
def etherBalance (w : World) : Nat := (w.state.balance manager).toNat

/-- **The backing inequality for a token** `c` at `q`, the ledger started at `p`. -/
def BackedToken (tr : History) {c : Address} (R : Token.Reader c) (p q : tr.Place)
    (holders : List Address) (positions : List Pos) : Prop :=
  let w := tr.world q
  let bal : World → Nat := fun w => R.bal w manager
  let lhs : ℚ := (obligations w c holders positions : ℚ) + (postedDeltas tr p q c : ℚ) +
    (unposted tr c bal p q c : ℚ) + (inProgress tr c bal p q : ℚ)
  lhs ≤ (bal w : ℚ) ∧ (syncedCurrency w = c → lhs ≤ (syncedReserve w : ℚ))

/-- **The backing inequality for native ether** at `q`, the ledger started at `p`: the transfer
term is the value of the manager's paying call at `q`, if `q` is its call step. -/
def BackedEther (tr : History) (p q : tr.Place) (holders : List Address) (positions : List Pos) : Prop :=
  let w := tr.world q
  ((obligations w 0 holders positions : ℚ) + (postedDeltas tr p q 0 : ℚ) +
      (unposted tr 0 etherBalance p q 0 : ℚ) + (etherInFlight tr q : ℚ)) ≤ (etherBalance w : ℚ)

/-- **F3 for a token** (`v4_ledger_token`). For every history, token currency `c ≠ 0` with reader
`R`, rooted place `p`, and named place `q` at or after `p`: if the token premise holds from `p` to
`q`, then for any distinct holders and distinct positions in the contract's widths whose words are
hash-separated from what the manager hashed from `p` to `q`, the backing inequality holds at `q`. -/
def v4_ledger_token : Prop :=
  ∀ (tr : History) (c : Address) (R : Token.Reader c), c ≠ 0 →
    ∀ p q : tr.Place, Rooted tr p → p ≤ q → Named tr q → Token.HonestOn R tr p q →
      ∀ holders : List Address, holders.Nodup →
      ∀ positions : List Pos, (∀ x ∈ positions, x.InRange) → positions.Nodup →
        SlotsApart tr p q (listedPre c holders positions) →
        BackedToken tr R p q holders positions

/-- **F3 for native ether** (`v4_ledger_ether`): the same, for currency `0`, with the ether premise
in place of the token premise. -/
def v4_ledger_ether : Prop :=
  ∀ (tr : History) (p q : tr.Place), Rooted tr p → p ≤ q → Named tr q → tr.EtherBelowFrom p →
    ∀ holders : List Address, holders.Nodup →
    ∀ positions : List Pos, (∀ x ∈ positions, x.InRange) → positions.Nodup →
      SlotsApart tr p q (listedPre 0 holders positions) →
      BackedEther tr p q holders positions

/-- **F4, v4 solvency under arbitrary hooks** (`v4_solvent`). For every history (Cancun through
BPO2), every token currency `c ≠ 0` and reader `R` of its storage, every place `p` at which the
manager is rooted ("the manager has just been deployed and nothing has used it yet": the deployed
runtime, a storage holding the owner alone, empty transient storage, at a point never undone, with
no manager frame open and the manager not scheduled for deletion), and every observed place `q` at
or after `p` at which the manager is locked: if the token premise holds from `p` to `q`, then for
any distinct holders and any distinct positions, in any pools, with every field in the contract's
widths, whose words are hash-separated from what the manager hashed from `p` to `q`,

  their claim tokens of `c` + the accrued protocol fees of `c` + their claims in `c`
    ≤ the manager's balance of `c` under `R`.

No premise is made about any hook, any caller, any other token, or the order of anything. -/
def v4_solvent : Prop :=
  ∀ (tr : History) (c : Address) (R : Token.Reader c), c ≠ 0 →
    ∀ p q : tr.Place, Rooted tr p → p ≤ q → tr.Observed q → Locked (tr.world q) →
      Token.HonestOn R tr p q →
      ∀ holders : List Address, holders.Nodup →
      ∀ positions : List Pos, (∀ x ∈ positions, x.InRange) → positions.Nodup →
        SlotsApart tr p q (listedPre c holders positions) →
        obligations (tr.world q) c holders positions ≤ R.bal (tr.world q) manager

/-- **F4 for native ether** (`v4_solvent_ether`, the corollary): the same for currency `0`, the
balance the manager's ether, with the per-block ether premise from `p`'s block on in place of the
token premise. No token reader. -/
def v4_solvent_ether : Prop :=
  ∀ (tr : History) (p q : tr.Place), Rooted tr p → p ≤ q → tr.Observed q → Locked (tr.world q) →
    tr.EtherBelowFrom p →
    ∀ holders : List Address, holders.Nodup →
    ∀ positions : List Pos, (∀ x ∈ positions, x.InRange) → positions.Nodup →
      SlotsApart tr p q (listedPre 0 holders positions) →
      obligations (tr.world q) 0 holders positions ≤ etherBalance (tr.world q)

end Blanc.V4
