import Blanc.Uniswap.V4.Headline.Conduct

/-!
# Uniswap v4: what a withdrawal pays, from a reading at a block's end

`v4_withdrawal_pays_headline`, in section 3, is a **statement only**, drafted on 2026-12-10 after
the second review of that day (point 8). It is a new headline, the provider's corollary: it awaits
the user's approval, and it is not proved.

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
* **The fee statement's hash premise is taken as it stands** (`NoSlotCollision`, over the history).
  Whether the block in progress needs its own form is to be settled when the proof is planned.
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

/-- **What is virtually certain over the withdrawal's span.**

1. No call reaches the position manager from the zero address (`NoCallFromZeroThroughout`).
2. The hash premises of the withdrawal and of whoever calls the position manager in the span
   (`SpanSlotsApart`).
3. The fee statement's hash premise for the position (`NoSlotCollision`). -/
def SpanVirtuallyCertain (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (held : Holding) (read : World) : Prop :=
  NoCallFromZeroThroughout hist readAt landing execution ∧
    SpanSlotsApart hist readAt landing execution held read ∧
    NoSlotCollision hist (Lp.position read held.t).readPre.toFinset

/-- **What is read, and the world it is read in.** 1. `ReadAtBlockEnds`. Read. 2. `read` is the
world at the end of block `readAt` (it names the world; nothing is asked). -/
def ReadAndWorld (hist : History) (freshAt posmFreshAt readAt : Nat) (held : Holding) (read : World) :
    Prop :=
  ReadAtBlockEnds hist freshAt posmFreshAt readAt held ∧ AtBlockEnd hist readAt read

/-! ## 3. The statement -/

/-- **Uniswap v4: what a withdrawal pays.** The owner of a position reads it at the end of a
block. If the owner's side sends nothing about the position from then on, a transaction from the
owner that carries the withdrawal request for an amount, wherever it lands in a later block, runs,
and the recipient is paid, in each currency in which something is owed, the principal for the
amount at the pool's price when the removal starts, plus the fees on the whole position: the
growth read and what the swaps and donations since credited in its range, times the liquidity
read.

The statement, part by part, with how a reader standing at the end of a block settles each:

1. `UnderManagerForks`. Read, for the blocks so far.
2. `ReadAndWorld`: the two contracts fresh, and the position at the end of block `readAt`
   (`ReadAtBlockEnds`; read); and `read` is the world at the end of block `readAt`, where the
   growth accrued is read (`AtBlockEnd`; it names the world, nothing is asked).
3. `Sends`: the owner sends the withdrawal as the next transaction of a block in progress. Chosen.
4. Then there is an `execution` of the transaction's top-level call (`IsRun`).
5. `OwnersSideQuietThroughout`: from the reading to the withdrawal and inside it, the owner's side
   sends nothing about the position. Conduct. It takes the place of the withdrawal statement's
   `LeftAloneThroughout` and of the fee statement's `Undisturbed`.
6. `CurrenciesBehave`: each currency of the pool behaves. As in the withdrawal statement.
7. `MinimaMet`: where the removal starts, the principal meets the request's minima. Chosen,
   against the market.
8. `SpanVirtuallyCertain`: no call from the zero address, and the hash premises. Virtually
   certain.
9. Then the withdrawal is made (`Withdrawn`), and it pays what the reading and the moments since
   say (`PaidFromReading`).

What it does not say: what the principal will be, which moves with the pool's price until the
removal starts; that the growth credited is what the swaps "should" have paid, beyond the
contract's own arithmetic.

**Statement only**: `gasFigure` is a parameter, as in the withdrawal statement. -/
def v4_withdrawal_pays_headline (gasFigure : Lp.GasFigure) : Prop :=
  ∀ -- The chain so far, and three blocks of it, as in the withdrawal statement.
    (hist : History) (freshAt posmFreshAt readAt : Nat)
    -- What she read of the position, and what she asks for.
    (held : Holding) (ask : Ask)
    -- The block the withdrawal lands in, her transaction, and what its admission records.
    (landing : BlockInProgress hist) (tx : Jaune.Transaction) (admitted : Transaction.Admitted)
    -- The world at the end of block `readAt`.
    (read : World),
    UnderManagerForks hist → ReadAndWorld hist freshAt posmFreshAt readAt held read →
    Sends gasFigure landing tx admitted held ask →
    -- The execution of the transaction's call: everything it did, from start to finish.
    ∃ execution, IsRun landing tx admitted execution ∧
      -- For any rule books for the pool's two currencies:
      ∀ books : RuleBooks,
        OwnersSideQuietThroughout hist readAt landing execution read held.t →
        CurrenciesBehave books hist freshAt landing (ownCall execution) held ask payDepth
          (PlainRecipient hist readAt landing ask.recipient) →
        MinimaMet held ask (attempt execution) →
        SpanVirtuallyCertain hist readAt landing execution held read →
        Withdrawn books held ask landing tx execution ∧
          PaidFromReading held ask read
            (momentsThrough hist held.pool freshAt landing execution)
            (blockEndPlace hist held.pool freshAt readAt) (executionDid execution)

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_withdrawal_pays_headline
#assurance_surface Blanc.V4.Headline.v4_withdrawal_pays_headline
