import Blanc.Uniswap.V4.History
import Blanc.Chain.Ether
import Blanc.Chain.TokenPremise
import Blanc.Chain.HashPremise
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# The ledger: the manager's named points and the terms of the accounting

The token premise and the hash premise are `Blanc.Chain`'s, for a holder or contract address
(`Blanc/Chain/TokenPremise.lean`, `Blanc/Chain/HashPremise.lean`); the statements apply them to
`manager` (`Token.HonestOn manager c`, and `HashesApart`: `SlotsApart manager constantPres plainSlots`). What is here is
the manager's own: the points the accounting names, the accounts whose deltas it posted, the
after-hook amounts computed and not yet posted, what its transfers in progress may still take, its
paying calls, and the obligations its storage records.
-/
namespace Blanc.V4

open Jaune Blanc.Chain

/-! ### Named points -/

/-- A visit's step halts its frame and the frame finished (`RETURN`, `STOP`). -/
def FinishedHalt (v : Frame.Run.Visit) : Prop :=
  match v.node.head with
  | .halt (.ok (.finished ..)) => True
  | _ => False

/-- **A named point** of the accounting: a point outside every frame run (tips, a transaction's
preparation and settlement, withdrawals); a point in a frame that is not the manager's (outside
code, the manager's callers and callees, hooks, tokens); and, in a manager frame, its entry (an
operation's start), a step that calls out (each call the manager makes), a return boundary (each
resumption after one), and a step that finishes the frame (an operation's end). Excluded: the
manager's steps between two writes of one operation, and the halting step of a manager frame that
fails. -/
def Named (hist : History) (q : hist.Place) : Prop :=
  match (hist.pt q).frame with
  | none => True
  | some ctx =>
    RunsAs manager ctx = false ∨ (hist.pt q).closes = true ∨
      ∃ v, (hist.pt q).visit = some v ∧ (v.frameStart = true ∨ (spawnOf v).isSome = true ∨ FinishedHalt v)

/-! ### The ledger at a place -/

/-- The accounts whose delta in `c` the manager's frames addressed from `p` to `q`: the targets of
the 64-byte preimages hashed there whose second word is `c` (`CurrencyDelta._computeSlot`). Every
nonzero delta at `q` is among them, since transient storage is empty at a rooted place and at
every transaction's start. -/
def deltaAccounts (hist : History) (p q : hist.Place) (c : Address) : List Address :=
  ((spanPre manager hist p q).filterMap fun x =>
    if x.length = 64 ∧ x.drop 32 = addrWord c then some (wordAddr (Bytes.toU256 (x.take 32)).toNat) else none).dedup

/-- **The posted deltas** of `c` at `q`, summed over all accounts, signed (positive: the manager
owes). -/
def postedDeltas (hist : History) (p q : hist.Place) (c : Address) : Int :=
  ((deltaAccounts hist p q c).map fun a => delta (hist.world q) a c).sum

/-- An open or just-closed site is a manager **after-hook** that receives an amount computed and
not yet posted (`afterSwap`, `afterAddLiquidity`, `afterRemoveLiquidity`; `donate` posts before its
after-hook): its amount in currency `c`, read from the call's `BalanceDelta` argument, as the
manager will post it in total (hook's share plus caller's). -/
def pendingAmount (c : Address) (e : Open) : Int :=
  let cd := e.sp.child.message.context.calldata
  let key := calldataKey cd 1
  if RunsAs manager e.siteCtx = false then 0
  else
    let part (k : Nat) : Int := match key.side c with
      | some i => balanceDeltaPart (calldataWord cd k) i
      | none => 0
    if calldataSelector cd = selAfterSwap then part 9
    else if calldataSelector cd = selAfterAdd ∨ calldataSelector cd = selAfterRemove then part 10
    else 0

/-- The scan at a place, for the balance `bal` and the start `p`. -/
def scan (hist : History) (tok : Address) (bal : World → Nat) (p q : hist.Place) : Scan :=
  scanAt manager tok bal p.val hist.points q.val

/-- **The unposted amounts** of `c` at `q`: summed over the after-hooks open at `q` and those
whose return boundary `q` is (the manager posts after it resumes). -/
def unposted (hist : History) (tok : Address) (bal : World → Nat) (p q : hist.Place) (c : Address) : Int :=
  let s := scan hist tok bal p q
  ((s.stack ++ s.closed).map (pendingAmount c)).sum

/-- **What manager transfers in progress at `q` may still take**: the sum of the open
allowances. -/
def inProgress (hist : History) (tok : Address) (bal : World → Nat) (p q : hist.Place) : Nat :=
  ((scan hist tok bal p q).stack.map fun e => e.allow.getD 0).sum

/-- **The ether term at a paying call**: the value of the call the manager's step at `q` makes,
when it carries value (it moves at the child's entry, after the debit is posted). An unfunded
value call is no call (the opcode pushes 0), so it is not here. -/
def etherInFlight (hist : History) (q : hist.Place) : Nat :=
  match (hist.pt q).visit with
  | some v =>
    if RunsAs manager v.node.start.context = true then
      match spawnOf v with
      | some sp => if sp.child.message.transfersValue then sp.child.message.context.value.toNat else 0
      | none => 0
    else 0
  | none => 0

/-- **What the manager owes** in currency `c` at a world, to a set of holders and a set of
positions: the holders' claim tokens (its ERC-6909 balances), the accrued protocol fees as
stored, and what the positions are owed. -/
def obligations (w : World) (c : Address) (holders : Finset Address) (positions : Finset Pos) : Nat :=
  (∑ h ∈ holders, claimBalance w c h) + protocolFeesAccrued w c + (∑ x ∈ positions, owedToPosition w c x)

/-- The preimages of the words the obligations read. -/
def listedPre (c : Address) (holders : Finset Address) (positions : Finset Pos) : Finset Bytes :=
  insert (feesPre c) ((holders.biUnion fun h => {claimInnerPre h, claimOuterPre h c}) ∪
    positions.biUnion fun x => x.readPre.toFinset)

/-- **The hash premise for the manager** from `p` to `q`, over the preimages `listed` of the words
a statement reads: `Blanc.Chain.SlotsApart` for the manager's frames, its four transient constants
(`constantPres`) and its seven plain slots (`plainSlots`). -/
def HashesApart (hist : History) (p q : hist.Place) (listed : Finset Bytes) : Prop :=
  SlotsApart manager constantPres plainSlots hist p q listed.toList

end Blanc.V4
