import Blanc.Uniswap.V4.Headline.FeeAccrual

/-!
# Uniswap v4: the fees owed to a position (a draft for the user's review)

Two statements. `v4_fees_owed_headline` (section 5) goes from each moment of a pool to the next,
and is proved natively (`v4_fees_owed_headline_native`, `Proof/FeesOwedProof.lean`).
`v4_fees_accrue_undisturbed` (section 6) goes from a block's end to any later moment, and is
proved from the first in `Proof/FeesAccrueUndisturbed.lean`. Nothing here is frozen.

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
in that arithmetic. By the statement from a block's end (section 6), the growth accrued at a later
moment is what was accrued at the reading plus the credits in between, added up in that
arithmetic. While less than `2^256` of growth accrues between two updates of the position, that
is their plain sum, so the fees owed are its liquidity times that sum, over `2^128`, rounded down
(`Blanc.CL.feesOwed_eq_floor`).
A full `2^256` of growth per unit of liquidity between two updates would be lost, as it is in the
contract. A call whose fees reach `2^127` on a side cannot report them and fails, so it is not
among the operations.

Rounding happens at each update: the fees owed are rounded down when the position is updated, and
the remainder is dropped. So what a position collects depends on when it is updated, as it does in
Uniswap.

## For a position held through the position manager

The position manager holds the liquidity of each of its tokens in the manager under its own
address, with the token's number as the salt. For token `t` read in world `w` the position is
`Lp.position w t` (`Blanc/Uniswap/V4/Withdrawal.lean`): the pool and the two ticks from the
position manager's record of the token, the position manager as the owner, and `t` as the salt. A
provider reads that record at the end of a block and uses the statements here for that position.

## From a block's end to any later moment

The first statement goes from each moment to the next. A provider standing at the end of a block
cannot add its steps up without an induction, and cannot find her block's end among moments that
are counted from the block where the manager is fresh. `v4_fees_accrue_undisturbed` (section 6) is
what she uses: at any later moment before which no liquidity call on the position has taken
effect, the position has accrued what it had at the reading plus what was credited in its range
in between. It is proved from the first statement by induction on the number of moments in
between (`fees_accrue_undisturbed_of_fees_owed`), so it is owed exactly as far as the first is.
The derivation is in the goal store, `reports/v4-fees-owed-situated-test-20261210.md`.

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

/-- The position's accrued growth on a side, read from persistent state. -/
def accruedGrowthInState (s : State) (x : Pos) (side : Side) : U256 :=
  (feeGrowthInsideInState s x.key side.idx x.lo x.hi).toU256 - (positionLastAt s x side.idx).toU256

/-- **The fees owed to a position** on a side: the gross fees a successful liquidity update of the
position reports, by `Position.update`'s formula: its accrued growth times its liquidity, over
`2^128`, rounded down. -/
def feesOwed (w : World) (x : Pos) (side : Side) : Nat :=
  (accruedGrowth w x side).toNat * positionLiquidity w x / 2 ^ 128

/-- The gross fees owed on a side, read from persistent state. -/
def feesOwedInState (s : State) (x : Pos) (side : Side) : Nat :=
  (accruedGrowthInState s x side).toNat * positionLiquidityAt s x / 2 ^ 128

/-! ## 2. The operations on a pool, and the moments -/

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
abbrev PoolOp := CallMade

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
returned, if its code made that callback first, and otherwise the world it starts in
(`readsPoolIn`). -/
def PoolOp.reads (op : PoolOp) : World := readsPoolIn op.call op.inside

/-- **The operations on a pool among what code did**, in the order they took effect. `opsIn` is
this for what a block did. -/
def opsAmong (items : List Item) (key : PoolKey) : List PoolOp :=
  (inEffectOrder items).filterMap fun
    | .call made inside after => if isOpOn key made then some ⟨made, inside, after⟩ else none
    | .step _ => none

/-- **The operations on a pool in one block**, in the order they took effect. -/
def opsIn {cfg : ChainConfig} (block : Block.Run cfg) (key : PoolKey) : List PoolOp :=
  opsAmong (blockDid block) key

/-- **A moment at which the pool is looked at**: an operation on it, at the moment it reads the
pool; or the end of a block. -/
inductive Moment where
  | op (op : PoolOp)
  | blockEnd (state : State)

/-- The persistent state at a moment. -/
def Moment.state : Moment → State
  | .op operation => operation.reads.state
  | .blockEnd state => state

/-- **The moments of a pool from the end of block `k`**, in order: the end of block `k`, then,
block by block, the operations on the pool in the order they took effect and the block's end. -/
def momentsOnPool (hist : History) (key : PoolKey) (k : Nat) : List Moment :=
  let start := hist.runs[k]?.toList.map fun block => Moment.blockEnd block.post.state
  start ++ (hist.runs.drop (k + 1)).flatMap fun block =>
    (opsIn block key).map .op ++ [.blockEnd block.post.state]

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

/-- **What a position on the pool holds at the `i`-th moment**: the liquidity its own liquidity
calls before that moment asked for, added up (nothing, if the sum is negative). -/
def heldAt (moments : List Moment) (i : Nat) (y : Pos) : Nat := (replayedLiquidity moments y i).toNat

/-- **The liquidity in range at tick `t`** at the `i`-th moment: what the positions on the pool
whose range contains the tick hold. -/
def liquidityInRange (moments : List Moment) (i : Nat) (t : Int) : Nat :=
  ∑ y ∈ positionsOn moments, if (y.lo : Int) ≤ t ∧ t < (y.hi : Int) then heldAt moments i y else 0

/-- **The liquidity that uses tick `t`** at the `i`-th moment: what the positions that start or
end at the tick hold (the tick's gross liquidity). -/
def liquidityUsing (moments : List Moment) (i : Nat) (t : Int) : Nat :=
  ∑ y ∈ positionsOn moments, if (y.lo : Int) = t ∨ (y.hi : Int) = t then heldAt moments i y else 0

/-- **The liquidity that comes into range at tick `t`**, going up, at the `i`-th moment: added
where a position starts, removed where it ends (the tick's net liquidity). -/
def liquidityNet (moments : List Moment) (i : Nat) (t : Int) : Int :=
  ∑ y ∈ positionsOn moments,
    ((if (y.lo : Int) = t then (heldAt moments i y : Int) else 0) -
      (if (y.hi : Int) = t then (heldAt moments i y : Int) else 0))

/-- **A word of the tick bitmap**, from the liquidity that uses each tick (`used`): bit `b` of word
`word` is set when some liquidity uses the tick `(256 · word + b) · spacing`. -/
def usedTicksWord (used : Int → Nat) (spacing : Int) (word : Int) : Nat :=
  (List.range 256).foldl
    (fun (acc b : Nat) => if 0 < used ((word * 256 + (b : Int)) * spacing) then acc + 2 ^ b else acc)
    0

/-- **The pool at the `i`-th moment as its positions make it**: the pool as stored in world `w`
(its price, tick, fee settings and fee counters), except that its active liquidity, each tick's
gross and net liquidity, and which ticks are initialised are summed from the liquidity the
positions on the pool hold at that moment, as replayed from their liquidity calls. -/
def positionsView (moments : List Moment) (i : Nat) (w : World) (key : PoolKey) :
    Blanc.CL.PoolView :=
  let stored := poolView w key
  { stored with
    liquidity := liquidityInRange moments i stored.tick
    ticks := fun t =>
      { stored.ticks t with
        liquidityGross := liquidityUsing moments i t, liquidityNet := liquidityNet moments i t }
    bitmap := usedTicksWord (liquidityUsing moments i) stored.tickSpacing }

/-! ## 4. What a moment does to a position's accrued growth -/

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
      (callCredits (positionsView moments i op.reads x.key) x.key side op.call op.inside).map
        fun credits => before + totalGrowth (credits.filter (isInRange x))

/-! ## 5. The statement -/

/-- **Uniswap v4: the fees owed to a position.** In every history under the manager's forks at
the end of whose block `freshAt` the manager is fresh, for every position and side whose storage
slots do not collide, at the moments of its pool from the end of block `freshAt` on:

1. the position's liquidity is what its own liquidity calls before that moment asked for;
2. each liquidity call on the position reports, as its fees, exactly the fees owed to the position
   when the call read the pool;
3. from each moment to the next, while the position holds liquidity, its accrued growth changes
   exactly as the moment says, with every credit worked out on the pool as its positions make it.

No premise is made about any token, any hook, any caller, or the position itself.

How each premise is accepted:

* `UnderManagerForks hist`: anyone can check it (a block's fork follows from its timestamp).
* `FreshAtBlockEnd hist freshAt`: anyone can check it (an account proof against the block's
  header).
* `NoSlotCollision`: virtually certain (it fails only if two of the hashes land within 8 slots
  of each other or of an end of the slot space).

**Proved** by `v4_fees_owed_headline_native` in `Proof/FeesOwedProof.lean`: see the file header. -/
def v4_fees_owed_headline : Prop :=
  ∀ -- The chain so far.
    (hist : History),
    UnderManagerForks hist →
    ∀ -- The position (its pool, its owner in the manager's books, its range and its salt), and
      -- one of the pool's two sides.
      (position : Pos) (side : Side)
      -- The block at whose end the manager is read fresh.
      (freshAt : Nat),
      FreshAtBlockEnd hist freshAt →
      NoSlotCollision hist position.readPre.toFinset →
      -- The moments of the position's pool from the end of that block; `place` below counts them.
      let moments := momentsOnPool hist position.key freshAt
      -- 1. At every moment, the liquidity the manager records for the position is exactly the
      --    sum of the changes its own successful liquidity calls before that moment asked for.
      (∀ (place : Nat) (moment : Moment), moments[place]? = some moment →
          (positionLiquidityAt moment.state position : Int) =
            replayedLiquidity moments position place) ∧
      -- 2. Every successful liquidity call on the position reports, as the position's gross fees
      --    on this side, exactly the fees owed to it at the moment the call reads the pool: the
      --    growth accrued since its last update times its liquidity before the call, over 2^128,
      --    rounded down.
      (∀ (place : Nat) (call : PoolOp), moments[place]? = some (Moment.op call) →
          call.IsLiquidityCallOn position →
          call.feesReported side = some (feesOwedInState call.reads.state position side : Int)) ∧
      -- 3. From each moment to the next, while the position holds liquidity, the growth it has
      --    accrued since its last update changes exactly as that moment says: a liquidity call on
      --    the position restarts it from zero; a swap or a donation adds what it credits in the
      --    position's range, each credit being the fee divided by the liquidity of the positions
      --    in range; a block end, or any other operation, leaves it unchanged.
      (∀ (place : Nat) (moment next : Moment), moments[place]? = some moment →
          moments[place + 1]? = some next →
          0 < positionLiquidityAt next.state position →
          accruedGrowthAfter moments place position side moment
              (accruedGrowthInState moment.state position side) =
            .ok (accruedGrowthInState next.state position side))

/-! ## 6. From a block's end to any later moment

The statement above goes from each moment to the next. A provider who reads a position at the end
of a block wants what it will have accrued at a later moment, however many operations lie in
between. That follows from the statement by induction on their number. It is stated here, and
proved in `Proof/FeesAccrueUndisturbed.lean`, so that a reader need not do the induction. -/

/-- **The growth the `place`-th moment credits a position** on a side: for a swap or a donation,
what it credits in the position's range, worked out on the pool as its positions make it at that
moment; for a liquidity call or the end of a block, nothing. -/
def growthCredited (moments : List Moment) (place : Nat) (x : Pos) (side : Side) :
    Moment → Blanc.CL.Outcome U256
  | .blockEnd _ => .ok 0
  | .op op =>
    if calldataSelector op.call.message.context.calldata = selModifyLiquidity then .ok 0
    else
      (callCredits (positionsView moments place op.reads x.key) x.key side op.call op.inside).map
        fun credits => totalGrowth (credits.filter (isInRange x))

/-- **What `count` moments from the `place`-th credit a position** on a side: what each credits
(`growthCredited`), added up. The additions wrap, as the contract's counter does. An outcome,
since each credit is one. -/
def creditedFrom (moments : List Moment) (x : Pos) (side : Side) (place : Nat) :
    (count : Nat) → Blanc.CL.Outcome U256
  | 0 => .ok 0
  | count + 1 =>
    match creditedFrom moments x side place count, moments[place + count]? with
    | .ok total, some moment =>
      (growthCredited moments (place + count) x side moment).map (total + ·)
    | .ok total, none => .ok total
    | failed, _ => failed

/-- **No liquidity call on the position is among the `count` moments from the `place`-th.** -/
def Undisturbed (moments : List Moment) (x : Pos) (place count : Nat) : Prop :=
  ∀ (between : Nat) (op : PoolOp), place ≤ between → between < place + count →
    moments[between]? = some (.op op) → ¬ op.IsLiquidityCallOn x

/-- **The place of the end of block `m` among the moments of a pool from the end of block
`freshAt`**: the number of moments before it. Each block after `freshAt` up to `m` has its
operations on the pool and its end before it. -/
def blockEndPlace (hist : History) (key : PoolKey) (freshAt m : Nat) : Nat :=
  (((hist.runs.drop (freshAt + 1)).take (m - freshAt)).map fun block =>
    (opsIn block key).length + 1).sum

/-- **Uniswap v4: what an undisturbed position accrues.** A provider reads a position with
liquidity at the end of a block. At any later moment of its pool before which no liquidity call
on the position has taken effect, the position holds the same liquidity, and the growth it has
accrued is what it had accrued at the reading plus what the swaps and donations in between
credited in its range, each credit worked out on the pool as its positions make it. The fees owed
to it are that growth times its liquidity, over `2^128`, rounded down (`feesOwed`).

The statement, part by part, with how a reader standing at the end of block `readAt` settles each:

1. `UnderManagerForks`: every block of the history ran under one of the manager's forks. Read, for
   the blocks so far.
2. `FreshAtBlockEnd`, and `freshAt ≤ readAt`: the manager is fresh at the end of a block no later
   than the reading. Read.
3. `NoSlotCollision`: the hash premise. Virtually certain.
4. The position holds liquidity at the end of block `readAt`. Read.
5. `later` is the moment `count` moments after that block's end. It names the moment; nothing is
   asked.
6. `Undisturbed`: no liquidity call on the position takes effect before `later`. Conduct, of
   whoever can make such a call; for a position held through the position manager, who that is
   is integrity's subject.
7. Then the position holds the same liquidity at `later`,
8. the credits in between are an outcome `ok credited`, and
9. its accrued growth at `later` is the growth read plus `credited` (the addition wraps).

**Proved from `v4_fees_owed_headline`**, itself proved in `Proof/FeesOwedProof.lean`, by
induction on `count` (`fees_accrue_undisturbed_of_fees_owed` in
`Proof/FeesAccrueUndisturbed.lean`), with one fact about lists: the end of block `readAt` is the
moment at `blockEndPlace`. -/
def v4_fees_accrue_undisturbed : Prop :=
  ∀ -- The chain so far.
    (hist : History),
    UnderManagerForks hist →
    ∀ -- The position, and one of the pool's two sides.
      (position : Pos) (side : Side)
      -- Two blocks: the one at whose end the manager is read fresh, and the one at whose end the
      -- provider reads the position.
      (freshAt readAt : Nat) (inHist : readAt < hist.runs.length),
      FreshAtBlockEnd hist freshAt → freshAt ≤ readAt →
      NoSlotCollision hist position.readPre.toFinset →
      -- The moments of the pool from the end of block `freshAt`, the place among them of the end
      -- of block `readAt`, and the state there.
      let moments := momentsOnPool hist position.key freshAt
      let place := blockEndPlace hist position.key freshAt readAt
      let read := hist.runs[readAt].post.state
      0 < positionLiquidityAt read position →
      ∀ -- A later moment: the one `count` moments after the end of block `readAt`.
        (count : Nat) (later : Moment),
        moments[place + count]? = some later →
        Undisturbed moments position place count →
        positionLiquidityAt later.state position = positionLiquidityAt read position ∧
          ∃ credited, creditedFrom moments position side place count = .ok credited ∧
            accruedGrowthInState later.state position side =
              accruedGrowthInState read position side + credited

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_fees_owed_headline
#assurance_surface Blanc.V4.Headline.v4_fees_owed_headline
#assert_surface_clean Blanc.V4.Headline.v4_fees_accrue_undisturbed
