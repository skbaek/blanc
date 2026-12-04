import Blanc.Uniswap.V4.Review.FeeAccrualProposed

/-!
# Uniswap v4: the fees owed to a position (a draft for the user's review)

A follow-up to the fee accrual headline (`FeeAccrualProposed.lean`), drafted on 2026-12-04 after
an independent review of that statement, and rewritten on 2026-12-05 at the user's request so that
it reads from moment to moment. Nothing here is frozen, and the statement in section 4 is a
**statement only**.

## How Uniswap v4 keeps a position's fees

The manager does not store a fee amount for a position. It stores, for each side, a snapshot of
the fee growth inside the position's range, taken when the position was last updated. Two
quantities follow from storage at any moment:

* **the growth the position has accrued** since its last update: the fee growth inside its range
  now, less that snapshot (`accruedGrowth`);
* **the fees owed to it**: that growth times its liquidity, over `2^128`, rounded down
  (`feesOwed`). This is what the manager pays the position when it is next updated, by the
  formula of `Position.update`.

## What it says

The fees owed to a position change only when an operation on its pool takes effect: a swap, a
donation, or a liquidity call. So the moments that matter are the moments at which those
operations read the pool, one after another (`opsOnPool`, `Consecutive`). From one such moment to
the next:

* a swap or a donation adds to the position's accrued growth exactly the growth it credits in the
  position's range, as the pool's arithmetic specification computes it from the pool as the
  operation read it and from the operation's own arguments;
* a liquidity call on the position reports, as the position's fees, exactly the fees owed to it
  at that moment, and its accrued growth starts again from zero;
* anything else leaves the accrued growth as it was.

The law is stated for the accrued growth, not for the fees owed, because the fees owed are
rounded down from it: a credit can raise them by its own share or by one more, depending on
what the earlier credits left over. The accrued growth moves exactly. It is a `uint256`, and its
additions wrap, as the contract's do.

The accrued growth is a fact about the position only while the position holds liquidity: with
none, the manager may clear its two ticks, and the growth inside its range is then not kept. So
the second law is stated at the moments at which the position holds liquidity. The fees owed to a
position with no liquidity are zero.

## What it does not say

* What the caller ends up with. A liquidity call adds the fees it reports to what it credits its
  caller, but a hook with the right permissions may take part of that credit. What a provider is
  finally paid is the withdrawal statement's subject.
* Who can make a liquidity call on the position. That is integrity.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 1. A position's fees, read from the manager's storage -/

/-- **The growth a position has accrued since it was last updated**, on a side: the fee growth
inside its range now, less the snapshot of it the position took at its last update
(`feeGrowthInside − feeGrowthInsideLast`, a `uint256`; the subtraction wraps). It is fee growth
per unit of liquidity, scaled by `2^128`. -/
def accruedGrowth (w : World) (x : Pos) (side : Side) : U256 :=
  (feeGrowthInsideAt w x.key side.idx x.lo x.hi).toU256 - (positionLast w x side.idx).toU256

/-- **The fees owed to a position** on a side: what the manager pays it when it is next updated,
by `Position.update`'s formula: its accrued growth times its liquidity, over `2^128`, rounded
down. -/
def feesOwed (w : World) (x : Pos) (side : Side) : Nat :=
  (accruedGrowth w x side).toNat * positionLiquidity w x / 2 ^ 128

/-! ## 2. The operations on a pool, one after another -/

/-- `modifyLiquidity`'s selector. -/
def selModifyLiquidity : Nat :=
  selector ("modifyLiquidity(" ++ keySig ++ ",(int24,int24,int256,bytes32),bytes)")

/-- The hook's `beforeAddLiquidity` selector. -/
def selBeforeAdd : Nat :=
  selector ("beforeAddLiquidity(address," ++ keySig ++ ",(int24,int24,int256,bytes32),bytes)")

/-- The hook's `beforeRemoveLiquidity` selector. -/
def selBeforeRemove : Nat :=
  selector ("beforeRemoveLiquidity(address," ++ keySig ++ ",(int24,int24,int256,bytes32),bytes)")

/-- **The before-callback a call makes first**, by its selector, if it is one of the manager's
three calls that make one: a swap, a donation, or a liquidity call (which calls
`beforeAddLiquidity` for a positive change and `beforeRemoveLiquidity` otherwise). -/
def beforeSelOf (made : Call) : Option Nat :=
  let cd := made.message.context.calldata
  if calldataSelector cd = selSwap then some selBeforeSwap
  else if calldataSelector cd = selDonate then some selBeforeDonate
  else if calldataSelector cd = selModifyLiquidity then
    some (if 0 < Blanc.CL.wrapI 256 (calldataWord cd 7) then selBeforeAdd else selBeforeRemove)
  else none

/-- **Whether a call takes effect late**: it is one of the manager's three calls that make a
before-callback, and its code made that callback first. Such a call reads and updates the pool
only when the callback has returned. -/
def takesEffectLate (made : Call) (inside : List Item) : Bool :=
  match beforeSelOf made with
  | some sel => (beforeCallback inside sel).isSome
  | none => false

/-- **Everything the calls did, in the order it took effect**: the call view's walk
(`everywhereBy`), with a call that takes effect late listed after its before-callback and what that
callback did. With no call late, the same walk is `everywhere`, the order things started in. -/
def inEffectOrder (items : List Item) : List Item := everywhereBy takesEffectLate items

/-- **The position a liquidity call names**: the calldata's pool key, the caller as owner, the
two ticks and the salt. -/
def positionNamed (made : Call) : Pos :=
  let cd := made.message.context.calldata
  ⟨calldataKey cd 0, made.message.context.caller, TickIndex.ofInt (bits (calldataWord cd 5) 0 24),
    TickIndex.ofInt (bits (calldataWord cd 6) 0 24), Nat.toU256 (calldataWord cd 8)⟩

/-- **An operation on a pool**: a swap, a donation or a liquidity call to the manager, with what
its code did and the world its caller resumed in. -/
structure PoolOp where
  call : Call
  inside : List Item
  after : World

/-- **A call is an operation on the pool with key `key`**: a call to the manager that ran its
code and succeeded, selecting `swap`, `donate` or `modifyLiquidity`, on a key with the pool's id. -/
def isOpOn (key : PoolKey) (made : Call) : Bool :=
  let cd := made.message.context.calldata
  decide (RunsAs manager made.message.context = true ∧ made.ranCode = true ∧
    succeeded made.result = true ∧
    (calldataSelector cd = selSwap ∨ calldataSelector cd = selDonate ∨
      calldataSelector cd = selModifyLiquidity) ∧
    (calldataKey cd 0).id = key.id)

/-- **The moment an operation reads the pool**: the world in which its before-callback has
returned, if its code made that callback first, and otherwise the world it starts in. The manager
reads and updates the pool there and nowhere earlier in the call. -/
def PoolOp.reads (op : PoolOp) : World :=
  match beforeSelOf op.call with
  | some sel => poolReadIn op.call op.inside sel
  | none => op.call.start

/-- **The operations on a pool after block `k`**, in the order they took effect, to the end of the
history. -/
def opsOnPool (hist : History) (key : PoolKey) (k : Nat) : List PoolOp :=
  -- The blocks after block `k`, in order.
  let blocksAfter := hist.runs.drop (k + 1)
  -- What they did, every call included, in the order it took effect.
  let happened := inEffectOrder (blocksAfter.flatMap fun block => blockDid block)
  -- Of that, the operations on the pool.
  happened.filterMap fun
    | .call made inside after => if isOpOn key made then some ⟨made, inside, after⟩ else none
    | .step _ => none

/-- **`op` and `next` are consecutive operations on the pool after block `k`**: `next` is the
first operation on the pool to take effect after `op`. -/
def Consecutive (hist : History) (key : PoolKey) (k : Nat) (op next : PoolOp) : Prop :=
  ∃ i, (opsOnPool hist key k)[i]? = some op ∧ (opsOnPool hist key k)[i + 1]? = some next

/-! ## 3. What an operation does to a position's fees -/

/-- **The operation is a liquidity call on the position**: a `modifyLiquidity` naming it. -/
def PoolOp.IsLiquidityCallOn (op : PoolOp) (x : Pos) : Prop :=
  calldataSelector op.call.message.context.calldata = selModifyLiquidity ∧ positionNamed op.call = x

instance (op : PoolOp) (x : Pos) : Decidable (op.IsLiquidityCallOn x) := by
  unfold PoolOp.IsLiquidityCallOn; infer_instance

/-- **The fees a liquidity call reports** on a side: the side's part of the second value
`modifyLiquidity` returns (`feesAccrued`). -/
def PoolOp.feesReported (op : PoolOp) (side : Side) : Int :=
  match replyBytes? op.call.result with
  | some out => balanceDeltaPart (replyWord out 1) side.idx
  | none => 0

/-- **What an operation does to a position's accrued growth** on a side, from the moment it reads
the pool to the moment the next operation does:

* a liquidity call on the position starts it again from zero (the call pays out the fees owed);
* a swap or a donation adds the growth it credits in the position's range;
* any other operation on the pool leaves it as it was.

An outcome, since working out a swap's credits can fail. -/
def accruedGrowthAfter (x : Pos) (side : Side) (op : PoolOp) (before : U256) :
    Blanc.CL.Outcome U256 :=
  if calldataSelector op.call.message.context.calldata = selModifyLiquidity then
    if positionNamed op.call = x then .ok 0 else .ok before
  else
    (itemCredits x.key side (.call op.call op.inside op.after)).map fun credits =>
      before + totalGrowth (credits.filter (isInRange x))

/-! ## 4. The statement -/

/-- **Uniswap v4: the fees owed to a position.** In every history under the manager's forks at
the end of whose block `k` the manager is fresh, for every position and side whose storage slots
do not collide, over the operations on its pool after block `k`:

1. each liquidity call on the position reports, as its fees, exactly the fees owed to the
   position when the call read the pool;
2. from each operation to the next, while the position holds liquidity, its accrued growth
   changes exactly as the operation says (`accruedGrowthAfter`).

No premise is made about any token, any hook, any caller, or the position itself.

How each premise is accepted:

* `UnderManagerForks hist`: anyone can check it (a block's fork follows from its timestamp).
* `FreshAtBlockEnd hist k`: anyone can check it (an account proof against the block's header).
* `NoSlotCollision`: virtually certain (it fails only if two of the hashes land within 8 slots
  of each other or of an end of the slot space).

**Statement only**: see the file header. -/
def v4_fees_owed_headline : Prop :=
  ∀ (hist : History), UnderManagerForks hist →
    ∀ (x : Pos) (side : Side) (k : Nat),
      FreshAtBlockEnd hist k →
      NoSlotCollision hist x.readPre.toFinset →
      (∀ op ∈ opsOnPool hist x.key k, op.IsLiquidityCallOn x →
          op.feesReported side = feesOwed op.reads x side) ∧
      (∀ op next, Consecutive hist x.key k op next →
          0 < positionLiquidity next.reads x →
          accruedGrowthAfter x side op (accruedGrowth op.reads x side) =
            .ok (accruedGrowth next.reads x side))

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_fees_owed_headline
#assurance_surface Blanc.V4.Headline.v4_fees_owed_headline
