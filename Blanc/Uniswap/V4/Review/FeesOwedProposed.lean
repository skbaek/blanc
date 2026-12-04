import Blanc.Uniswap.V4.Review.FeeAccrualProposed

/-!
# Uniswap v4: the fees owed to a position (a draft for the user's review)

Drafted on 2026-12-04 after an independent review of the fee accrual statement; restated on
2026-12-05 from moment to moment; strengthened the same day after a second independent review,
with the user's approval of five changes. Nothing here is frozen, and the statement in section 5
is a **statement only**.

## How Uniswap v4 keeps a position's fees

The manager does not store a fee amount for a position. It stores, for each side, a snapshot of
the fee growth inside the position's range, taken when the position was last updated. Two
quantities follow from storage at any moment:

* **the growth the position has accrued** since its last update: the fee growth inside its range
  now, less that snapshot (`accruedGrowth`);
* **the fees owed to it**: that growth times its liquidity, over `2^128`, rounded down
  (`feesOwed`). These are the gross fees that a successful liquidity update of the position
  reports, by the formula of `Position.update`. What the position's owner ends up with can
  differ: a hook may take part of the caller's credit.

## The moments

The fees owed to a position change only when an operation on its pool takes effect: a swap, a
donation or a liquidity call. The statement looks at the pool at every moment that matters: the
end of the block at which the history is taken up, each moment at which an operation reads the
pool, and the end of every later block (`momentsOnPool`). A block's end is where the chain
commits to its state, so the fees owed to a position at the chain's tip are among them.

## What it says

1. **The position's liquidity** at every moment is what its own liquidity calls before that moment
   asked for, added up from their arguments (`replayedLiquidity`).
2. **Each liquidity call on the position** reports, as the position's fees, exactly the fees owed
   to it at the moment the call reads the pool. The report is the second word of the call's
   reply, which must be there.
3. **From each moment to the next**, while the position holds liquidity, its accrued growth
   changes exactly as the moment says (`accruedGrowthAfter`): a liquidity call on the position
   starts it again from zero; a swap or a donation adds the growth it credits in the position's
   range; nothing else changes it.

## The share is worked out from the positions

A swap step or a donation credits each unit of the pool's active liquidity with its fee divided
by the active liquidity. For that to be a fair share, the active liquidity must be the liquidity
of the positions that are in range, and a position's liquidity must be what its owner put in. The
statement does not take either from the manager's books. It computes each credit on the pool as
its positions make it (`positionsView`): the pool's price, tick and fees as stored, but its active
liquidity, each tick's net liquidity and which ticks are initialised summed from the positions on
the pool, each holding what its own liquidity calls asked for. If the manager's books disagreed
with the positions in a way that changed a position's liquidity, its accrued growth or a fee
report, the statement would be false. (A wrong figure that no swap or donation reads, such as an
aggregate at a tick no swap reaches, changes none of them and is not caught.)

The price, the tick and the fee settings, a hook's permitted fee override included, are taken as
the pool holds them. That the pool charges the fee it was configured with is a separate claim.

## Read in token amounts

The accrued growth is a `uint256`, and its additions wrap, as the contract's do; the law is exact
in that arithmetic. While less than `2^256` of growth accrues between two updates of the
position, the accrued growth is the plain sum of the credits since its last update, so the fees
owed are its liquidity times that sum, over `2^128`, rounded down (`Blanc.CL.feesOwed_eq_floor`).
A full `2^256` of growth per unit of liquidity between two updates would be lost, as it is in the
contract. A call whose fees reach `2^127` on a side cannot report them and fails, so it is not
among the operations.

Rounding happens at each update: the fees owed are rounded down when the position is updated, and
the remainder is dropped. So what a position collects depends on when it is updated, as it does in
Uniswap.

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

/-- **The fees owed to a position** on a side: the gross fees a successful liquidity update of the
position reports, by `Position.update`'s formula: its accrued growth times its liquidity, over
`2^128`, rounded down. -/
def feesOwed (w : World) (x : Pos) (side : Side) : Nat :=
  (accruedGrowth w x side).toNat * positionLiquidity w x / 2 ^ 128

/-! ## 2. The operations on a pool, and the moments -/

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

/-- **The operations on a pool in one block**, in the order they took effect. -/
def opsIn {cfg : ChainConfig} (block : Block.Run cfg) (key : PoolKey) : List PoolOp :=
  (inEffectOrder (blockDid block)).filterMap fun
    | .call made inside after => if isOpOn key made then some ⟨made, inside, after⟩ else none
    | .step _ => none

/-- **A moment at which the pool is looked at**: an operation on it, at the moment it reads the
pool; or the end of a block. -/
inductive Moment where
  | op (op : PoolOp)
  | blockEnd (world : World)

/-- The world at a moment. -/
def Moment.world : Moment → World
  | .op operation => operation.reads
  | .blockEnd world => world

/-- **The moments of a pool from the end of block `k`**, in order: the end of block `k`, then,
block by block, the operations on the pool in the order they took effect and the block's end. -/
def momentsOnPool (hist : History) (key : PoolKey) (k : Nat) : List Moment :=
  let start := hist.runs[k]?.toList.map fun block => Moment.blockEnd (stateWorld block.post.state)
  start ++ (hist.runs.drop (k + 1)).flatMap fun block =>
    (opsIn block key).map .op ++ [.blockEnd (stateWorld block.post.state)]

/-! ## 3. Liquidity calls, and the pool as its positions make it -/

/-- **The operation is a liquidity call on the position**: a `modifyLiquidity` naming it. -/
def PoolOp.IsLiquidityCallOn (op : PoolOp) (x : Pos) : Prop :=
  calldataSelector op.call.message.context.calldata = selModifyLiquidity ∧ positionNamed op.call = x

instance (op : PoolOp) (x : Pos) : Decidable (op.IsLiquidityCallOn x) := by
  unfold PoolOp.IsLiquidityCallOn; infer_instance

/-- **The change of liquidity a liquidity call asks for**: its signed `liquidityDelta`. -/
def PoolOp.liquidityAsked (op : PoolOp) : Int :=
  Blanc.CL.wrapI 256 (calldataWord op.call.message.context.calldata 7)

/-- **The fees a liquidity call reports** on a side: the side's part of the second word of its
reply (`feesAccrued`); none if the reply has no second word. -/
def PoolOp.feesReported (op : PoolOp) (side : Side) : Option Int :=
  match replyBytes? op.call.result with
  | some out => if 64 ≤ out.length then some (balanceDeltaPart (replyWord out 1) side.idx) else none
  | none => none

/-- **The liquidity a position holds at the `i`-th moment**, replayed from the moments before it:
the sum of the changes its own liquidity calls asked for. -/
def replayedLiquidity (moments : List Moment) (y : Pos) (i : Nat) : Int :=
  ((moments.take i).map fun
    | .op op => if op.IsLiquidityCallOn y then op.liquidityAsked else 0
    | .blockEnd _ => 0).sum

/-- **The positions on the pool**: every position named by a liquidity call among the moments. -/
def positionsOn (moments : List Moment) : Finset Pos :=
  (moments.filterMap fun
    | .op op =>
      if calldataSelector op.call.message.context.calldata = selModifyLiquidity then
        some (positionNamed op.call)
      else none
    | .blockEnd _ => none).toFinset

/-- **The pool at the `i`-th moment as its positions make it**: the pool as stored in world `w`
(its price, tick, fee settings and fee counters), except that its active liquidity, each tick's
gross and net liquidity, and which ticks are initialised are summed from the liquidity the
positions on the pool hold at that moment, as replayed from their liquidity calls. -/
def positionsView (moments : List Moment) (i : Nat) (w : World) (key : PoolKey) :
    Blanc.CL.PoolView :=
  let stored := poolView w key
  -- What each position on the pool holds at this moment.
  let held := fun y => (replayedLiquidity moments y i).toNat
  let positions := positionsOn moments
  -- The liquidity of the positions whose range contains tick `t`.
  let activeAt := fun (t : Int) =>
    ∑ y ∈ positions, if (y.lo : Int) ≤ t ∧ t < (y.hi : Int) then held y else 0
  -- The liquidity of the positions that start or end at tick `t`.
  let usedAt := fun (t : Int) =>
    ∑ y ∈ positions, if (y.lo : Int) = t ∨ (y.hi : Int) = t then held y else 0
  -- Added where a position starts, removed where it ends.
  let netAt := fun (t : Int) =>
    ∑ y ∈ positions, ((if (y.lo : Int) = t then (held y : Int) else 0) -
      (if (y.hi : Int) = t then (held y : Int) else 0))
  { stored with
    liquidity := activeAt stored.tick
    ticks := fun t => { stored.ticks t with liquidityGross := usedAt t, liquidityNet := netAt t }
    -- A tick is initialised when some position starts or ends there with liquidity; bit `b` of
    -- word `word` is the tick `(256 · word + b) · spacing`.
    bitmap := fun word => (List.range 256).foldl
      (fun (acc b : Nat) =>
        if 0 < usedAt ((word * 256 + (b : Int)) * stored.tickSpacing) then acc + 2 ^ b else acc) 0 }

/-! ## 4. What a moment does to a position's accrued growth -/

/-- **The credits an operation makes** on a side, as the pool's arithmetic specification computes
them on the pool view `v` from the operation's own arguments: a swap's step credits, on the side
it pays in; a donation's credit; nothing for a liquidity call. An outcome, since the computation
can fail. -/
def opCredits (v : Blanc.CL.PoolView) (key : PoolKey) (side : Side) (op : PoolOp) :
    Blanc.CL.Outcome (List Blanc.CL.StepCredit) :=
  let cd := op.call.message.context.calldata
  if calldataSelector cd = selSwap then
    let paid : Fin 2 := if calldataWord cd 5 ≠ 0 then 0 else 1
    if paid ≠ side.idx then .ok []
    else
      match swapParams cd key ((beforeCallback op.inside selBeforeSwap).map (·.1.result)) with
      | none => .revert
      | some q => Blanc.CL.swapCredits v q
  else if calldataSelector cd = selDonate then
    match Blanc.CL.donateCredit v (calldataWord cd 5) (calldataWord cd 6) side.idx with
    | some c => .ok [c]
    | none => .revert
  else .ok []

/-- **What the `i`-th moment does to a position's accrued growth** on a side, up to the next
moment:

* a liquidity call on the position starts it again from zero (the call reports the fees owed);
* a swap or a donation adds the growth it credits in the position's range, computed on the pool
  as its positions make it at this moment;
* anything else, the end of a block included, leaves it as it was. -/
def accruedGrowthAfter (moments : List Moment) (i : Nat) (x : Pos) (side : Side) :
    Moment → U256 → Blanc.CL.Outcome U256
  | .blockEnd _, before => .ok before
  | .op op, before =>
    if calldataSelector op.call.message.context.calldata = selModifyLiquidity then
      if positionNamed op.call = x then .ok 0 else .ok before
    else
      (opCredits (positionsView moments i op.reads x.key) x.key side op).map fun credits =>
        before + totalGrowth (credits.filter (isInRange x))

/-! ## 5. The statement -/

/-- **Uniswap v4: the fees owed to a position.** In every history under the manager's forks at
the end of whose block `k` the manager is fresh, for every position and side whose storage slots
do not collide, at the moments of its pool from the end of block `k` on:

1. the position's liquidity is what its own liquidity calls before that moment asked for;
2. each liquidity call on the position reports, as its fees, exactly the fees owed to the position
   when the call read the pool;
3. from each moment to the next, while the position holds liquidity, its accrued growth changes
   exactly as the moment says, with every credit worked out on the pool as its positions make it.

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
      let moments := momentsOnPool hist x.key k
      -- 1. At every moment, the liquidity the manager records for the position is exactly the
      --    sum of the changes its own successful liquidity calls before that moment asked for.
      (∀ (i : Nat) (m : Moment), moments[i]? = some m →
          (positionLiquidity m.world x : Int) = replayedLiquidity moments x i) ∧
      -- 2. Every successful liquidity call on the position reports, as the position's gross fees
      --    on this side, exactly the fees owed to it at the moment the call reads the pool: the
      --    growth accrued since its last update times its liquidity before the call, over 2^128,
      --    rounded down.
      (∀ (i : Nat) (op : PoolOp), moments[i]? = some (Moment.op op) → op.IsLiquidityCallOn x →
          op.feesReported side = some (feesOwed op.reads x side : Int)) ∧
      -- 3. From each moment to the next, while the position holds liquidity, the growth it has
      --    accrued since its last update changes exactly as that moment says: a liquidity call on
      --    the position restarts it from zero; a swap or a donation adds what it credits in the
      --    position's range, each credit being the fee divided by the liquidity of the positions
      --    in range; a block end, or any other operation, leaves it unchanged.
      (∀ (i : Nat) (m next : Moment), moments[i]? = some m → moments[i + 1]? = some next →
          0 < positionLiquidity next.world x →
          accruedGrowthAfter moments i x side m (accruedGrowth m.world x side) =
            .ok (accruedGrowth next.world x side))

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_fees_owed_headline
#assurance_surface Blanc.V4.Headline.v4_fees_owed_headline
