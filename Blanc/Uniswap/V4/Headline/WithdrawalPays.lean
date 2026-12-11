import Blanc.Uniswap.V4.Headline.Conduct
import Blanc.Uniswap.V4.Headline.WithdrawalTx

/-!
# Uniswap v4: what a withdrawal pays, from a reading at a block's end

`v4_withdrawal_pays_headline`, in section 3, was drafted on 2026-12-10 after the second review of
that day (point 8): a new headline, the provider's corollary, which awaits the user's approval. It
is proved at the walks' gas figure (`v4_withdrawal_pays`, `Proof/WithdrawalPaysHeadline.lean`). By
the user's decision of 2026-12-11 it is the only transaction-level withdrawal headline: the
withdrawal statement it was aligned with on 2026-12-11 (`v4_withdraws_headline`, then in
`Headline/WithdrawalTx.lean`) was deleted on 2026-12-12, and its `Withdrawn` is concluded here.
That alignment gave it the same determined transaction
(`Lp.withdrawalTx`, `Lp.SendsWith`), the same reads (with the subscriber word), and the same
virtually certain premises (with the callers' hash premise). Its premises are that statement's,
with the conduct premise `KeptAsReadThroughout` replaced by the one conduct premise
`OwnersSideQuietThroughout`, and with the world at the reading named, which the payment figure
reads.

## What it says

A provider reads a position at the end of a block: its pool, its liquidity, and the growth it has
accrued. From then on the provider's side sends the position manager nothing about the position
(`OwnersSideSendsNothing`, the one conduct premise). Then the owner's withdrawal of an amount,
wherever it lands in a later block, runs, and on each side on which something is owed the
recipient is paid exactly

* the principal for that amount, at the pool's price when the removal starts, rounded down; plus
* the fees on the whole position: the growth read, plus what the swaps and donations since the
  reading credited in the position's range, times the liquidity read, over `2^128`, rounded down.

The liquidity at the removal is the liquidity read: the conduct premise allows no top-up.

## Why it is needed

The withdrawal statement pays "what the position is owed where the removal starts", which a
provider cannot read ahead of time. The summed fee statement (`v4_fees_accrue_undisturbed`) says
how the growth moves, over completed blocks, under a conduct premise of its own. The removal is in
a block in progress. Nothing stated took a provider from a reading at a block's end to what the
withdrawal pays. This statement does, under one conduct premise.

## Choices to judge

* **The moments run on through the block in progress and the withdrawal** (`momentsThrough`). The
  proved fee statements read completed blocks. Here the pool's operations in the block so far, and
  in the withdrawal's own transaction before the removal (a subscriber that trades when it is
  told), are counted as moments too. Proving this asks the fee statement's argument for those
  moments.
* **A partial withdrawal is paid all the fees then owed on the position**, not a share of them.
  That is the contract's rule (`Lp.owed`).
* **The fee figure is the contract's own arithmetic**: the growth is a 256-bit counter and the
  addition wraps. That the growth is never so large as to wrap is not said (goal section 2.3,
  item 17).
* **No hash premise of its own.** The fee statement asks that the manager's hashes in the history
  keep clear of the position's words (`NoSlotCollision`). The withdrawal statement's hash premise
  (`SlotsApartAsRead`, inside `CertainThroughout`) already asks that of the manager's hashes in the
  history, in the block so far and in what the transaction tried, for the same words, so it is not
  asked twice.
* **The one conduct premise must give the withdrawal's.** The proof needs
  `OwnersSideQuietThroughout` to give integrity's conduct premise over the withdrawal's span
  (`KeptThroughout` for `read`). That is the lemma of `Headline/Conduct.lean`, section 4
  (`keptThroughout_of_conduct`); the same premise also gives `Undisturbed` up to the removal
  (`undisturbed_before_removal`). Each of its premises is a premise here, or follows from one
  (`Lp.SendsWith` gives `Sends`, by `Lp.sends_of_sendsWith`, `Proof/WithdrawalTxAdmitted.lean`;
  `CertainThroughout` and `CallersApartThroughout` give
  `SpanSlotsApart` for `read`).
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 1. The pool's moments, through the block in progress -/

/-- **The operations on a pool among what code did**, in the order they took effect. `opsIn` is
this for what a block did. -/
def opsAmong (items : List Item) (key : PoolKey) : List PoolOp :=
  (inEffectOrder items).filterMap fun
    | .call made inside after => if isOpOn key made then some ⟨made, inside, after⟩ else none
    | .step _ => none

theorem opsIn_eq_opsAmong {cfg : ChainConfig} (block : Block.Run cfg) (key : PoolKey) :
    opsIn block key = opsAmong (blockDid block) key :=
  rfl

/-- **The moments of a pool from the end of block `k`, through the block in progress and the
transaction**: the moments of the history (`momentsOnPool`), then the operations on the pool in
what the block in progress did before the transaction and in what the transaction's call did and
kept, in the order they took effect. -/
def momentsThrough (hist : History) (key : PoolKey) (k : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) : List Moment :=
  momentsOnPool hist key k ++
    (opsAmong (didSoFar landing ++ [executionDid execution]) key).map .op

/-! ## 2. What is paid, from the reading -/

/-- **The withdrawal pays what the reading and the moments since say**, for the position as read
in world `read`, the pool's `moments` with the reading at `place` among them, and the
withdrawal's call with what it did and kept (`kept`). There are a number `count` and an operation
`removal` such that:

1. `removal` is the moment `count` moments after the reading, and it is the withdrawal's removal:
   the position manager's one call of the manager's `modifyLiquidity` in `kept`;
2. no liquidity call on the position is among the moments in between (`Undisturbed`);
3. where the removal starts, the position's liquidity is the liquidity read;
4. on each side, the moments in between credit the position an outcome `ok credited`, and what
   the position is owed for the amount where the removal starts (which is what the recipient is
   paid, `WithdrawnIn`) is the principal for the amount at the pool's price and tick there,
   rounded down, plus the growth read and `credited` together (the addition wraps), times the
   liquidity read, over `2^128`, rounded down. -/
def PaidFromReading (held : Holding) (ask : Ask) (read : World) (moments : List Moment)
    (place : Nat) (kept : Item) : Prop :=
  let x := Lp.position read held.t
  ∃ (count : Nat) (removal : PoolOp),
    (moments[place + count]? = some (.op removal) ∧
      liquidityCallsIn kept = [⟨removal.call, removal.inside, removal.after⟩]) ∧
    Undisturbed moments x place count ∧
    Lp.liquidity removal.call.start held.t = held.liquidity ∧
    ∀ side : Side, ∃ credited, creditedFrom moments x side place count = .ok credited ∧
      Lp.owed removal.call.start held.t ask.amount side.idx =
        Blanc.CL.principalDown side.idx ask.amount x.lo x.hi
            (sqrtPrice removal.call.start x.key) (tick removal.call.start x.key) +
          (accruedGrowth read x side + credited).toNat * held.liquidity / 2 ^ 128

/-- **What is virtually certain over the withdrawal's span**: the withdrawal statement's two
premises of that kind, as it asks them.

1. `CertainThroughout`: no call reaches the position manager from the zero address from the
   reading through the withdrawal (`NoCallFromZeroThroughout`), and the hash premise for the
   position as read (`SlotsApartAsRead`).
2. `CallersApartThroughout`: the hash premise for whoever calls the position manager over the
   span. -/
def SpanVirtuallyCertain (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (held : Holding) : Prop :=
  CertainThroughout hist readAt landing execution held ∧
    CallersApartThroughout hist readAt landing execution held

/-- **What is read, and the world it is read in.** How each part is settled: read, except part 3,
which asks nothing.

1. `ReadAtBlockEnds`: the two contracts fresh, each at a block no later than the reading, and the
   position at the end of block `readAt`, holding liquidity, in a pool the statement covers.
2. `SubscriberSetAtBlockEnd`: if the position has a subscriber, its subscriber's address is
   recorded at the end of block `readAt`.
3. `read` is the world at the end of block `readAt` (`AtBlockEnd`: it names the world, where the
   growth accrued is read and the owner's side is fixed). -/
def ReadAndWorld (hist : History) (freshAt posmFreshAt readAt : Nat) (held : Holding) (read : World) :
    Prop :=
  ReadAtBlockEnds hist freshAt posmFreshAt readAt held ∧ SubscriberSetAtBlockEnd hist readAt held ∧
    AtBlockEnd hist readAt read

/-! ## 3. The statement -/

/-- **Uniswap v4: what a withdrawal pays.** The owner of a position reads it at the end of a
block: its pool, its liquidity, whether it has a subscriber, and the growth it has accrued. If the
owner's side sends nothing about the position from then on, then the transaction from the owner
that carries the withdrawal request for the position, an amount up to that liquidity and a
recipient, wherever it lands in a later block, runs; the withdrawal is made as the withdrawal
statement says; and the recipient is paid, in each currency in which something is owed, the
principal for the amount at the pool's price when the removal starts, plus the fees on the whole
position: the growth read and what the swaps and donations since credited in its range, times the
liquidity read.

The transaction is determined (`Lp.withdrawalTx`), as in the withdrawal statement: by the block it
lands in, the position as read, the ask, the fees and gas limit she picks, and her signature.

The statement, part by part, with how a reader standing at the end of a block settles each:

1. `UnderManagerForks`: every block of the history ran under one of the manager's forks. Read, for
   the blocks so far; for the blocks still to come it bounds when the withdrawal lands.
2. `ReadAndWorld`: the two contracts fresh, the position at the end of block `readAt`
   (`ReadAtBlockEnds`), and its subscriber's address if it has one (`SubscriberSetAtBlockEnd`).
   Read. And `read` is the world at the end of block `readAt`, where the growth accrued is read
   (`AtBlockEnd`; it names the world, nothing is asked).
3. `Lp.SendsWith`: what she picks and signs is in order for a block in progress `landing`, as in
   the withdrawal statement. Chosen, read and conduct (she signs as the owner).
4. Then there is an `execution` of the transaction's top-level call (`IsRun`). The four parts that
   follow are read from what it tried (`attempt`).
5. `OwnersSideQuietThroughout`: from the reading to the withdrawal and inside it, the owner's side
   sends nothing about the position. Conduct. It takes the place of the withdrawal statement's
   `KeptAsReadThroughout` and of the fee statement's `Undisturbed`.
6. `CurrenciesBehave`: each currency of the pool behaves. As in the withdrawal statement: the
   token, for a token; for ether, virtually certain and, for a plain recipient, read and conduct.
7. `MinimaMet`: where the removal starts, the principal meets the request's minima. Chosen,
   against the market.
8. `SpanVirtuallyCertain`: the withdrawal statement's two virtually certain premises
   (`CertainThroughout`, `CallersApartThroughout`). Virtually certain.
9. Then the withdrawal is made (`Withdrawn`), and it pays what the reading and the moments since
   say (`PaidFromReading`).

What it does not say: what the principal will be, which moves with the pool's price until the
removal starts; that the growth credited is what the swaps "should" have paid, beyond the
contract's own arithmetic.

**Statement only**: `gasFigure` is a parameter, as in the withdrawal statement. -/
def v4_withdrawal_pays_headline (gasFigure : Lp.GasFigure) : Prop :=
  ∀ -- The chain so far, and three blocks of it, as in the withdrawal statement: the two at whose
    -- ends the manager and the position manager are read fresh, and the one at whose end the
    -- provider reads the position.
    (hist : History) (freshAt posmFreshAt readAt : Nat)
    -- What she read of the position, and what she asks for.
    (held : Holding) (ask : Ask)
    -- The block the withdrawal lands in, as far as it has run when the withdrawal's turn comes.
    (landing : BlockInProgress hist)
    -- The fees and gas limit she picks for her transaction, and her signature of it.
    (choice : Lp.TxChoice) (sig : Lp.Signature)
    -- The world at the end of block `readAt`.
    (read : World),
    -- Every block so far ran under a fork the manager has run under since it was deployed.
    UnderManagerForks hist →
    -- What she read at block ends (the contracts fresh, the position, its subscriber word), and
    -- the world she read it in.
    ReadAndWorld hist freshAt posmFreshAt readAt held read →
    -- What she picks and signs is in order for `landing`, and its gas covers `gasFigure`.
    Lp.SendsWith gasFigure landing held ask choice sig →
    -- The execution of the transaction's call: everything it did, from start to finish.
    ∃ execution, IsRun landing (Lp.withdrawalTx landing held ask choice sig) execution ∧
      -- For any rule books for the pool's two currencies:
      ∀ books : RuleBooks,
        -- The owner's side sends nothing about the position, before the withdrawal or inside it.
        OwnersSideQuietThroughout hist readAt landing execution read held.t →
        -- Each of the pool's currencies behaves in the transaction's own call, by the books.
        CurrenciesBehave books hist freshAt landing (ownCall execution) held ask payDepth
          (PlainRecipient hist readAt landing ask.recipient) →
        -- Where the removal starts, the principal meets the request's minima.
        MinimaMet held ask (attempt execution) →
        -- No call from the zero address, and the hash premises.
        SpanVirtuallyCertain hist readAt landing execution held →
        -- Then the withdrawal is made, and it pays what the reading and the moments since say.
        Withdrawn books held ask landing (Lp.withdrawalTx landing held ask choice sig) execution ∧
          PaidFromReading held ask read
            (momentsThrough hist held.pool freshAt landing execution)
            (blockEndPlace hist held.pool freshAt readAt) (executionDid execution)

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_withdrawal_pays_headline
#assurance_surface Blanc.V4.Headline.v4_withdrawal_pays_headline
