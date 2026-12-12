import Blanc.Composition.Uniswap.V4.Headline.Integrity
import Blanc.Uniswap.V4.Headline.FeeAccrual
import Blanc.Composition.Uniswap.V4.Headline.ManagerEmptyForPosm

/-!
# Uniswap v4 integrity for a liquidity provider: an addition does what it asks

`v4_adds_as_asked_headline`, in section 7, is a **statement only**, drafted on 2026-12-10. On
2026-12-11 the user added two premises: the state premise `ManagerEmptyForPosmAt`, read at the end
of the block that creates the position manager, and "no call reaches the position manager from the
zero address in any block after it", in place of the call's own sender being nonzero
(`AdditionCertain`). It is not proved.

## What it says

A provider names an addition of liquidity through the position manager: a minting of a new
position (pool, range, owner) or an increase of an existing one, with the liquidity figure, the
most of each currency the pool may charge, and the hook data. Then every call that carries that
request to the position manager, in any block after the reading, and succeeds, made the addition
as asked:

* the position manager's own code asked the manager once, and for exactly the position and the
  figure named;
* the pool's charge, net of the fees it reports and with the hook's share included, is within the
  maxima named, and, when the hook can take no share on the path the call takes, it is exactly the
  specification's amount, rounded up;
* the fees the position was owed are reported to the request in full, and the fees owed count
  afresh from the addition;
* afterwards the position is in the pool and range named, its liquidity is higher by exactly the
  figure, and it is held by the owner named (for an increase, by the owner it had); a minted
  position is a new one.

It is the goal's first integrity clause for additions, in the user's words of 2026-11-27: "when I
make a legitimate liquidity-changing move, my liquidity changes in the expected and correct
manner". For a removal the withdrawal statements conclude it.

## Choices to judge

* **The payment is outside it** (the user, 2026-12-10; goal section 2.3, item 14). The request
  carries settling actions before and after the addition, any whose codes lie from `SETTLE`
  (`0x0b`) to `UNWRAP` (`0x16`), with any parameters. None of them changes a position. What they
  take, from whom, and through Permit2 or not, is not looked at.
* **It speaks of a call that succeeded.** Success depends on the payment, which is outside. So the
  statement is a safety statement and reads what was kept (goal rule 4.1.10): it asks nothing of
  the conduct of anyone, and nothing of the tokens.
* **Any call that carries the request**, by anyone, anywhere: a transaction's own call, a call from
  a contract, or a call inside the position manager's `multicall` (which runs the same code with
  the same input). Both entry points are covered: `modifyLiquidities` with any deadline, and
  `modifyLiquiditiesWithoutUnlock`.
* **The charge is read from the manager's reply**, as the position manager reads it:
  `callerDelta - feesAccrued` (for a minting the fees are zero, and the position manager checks
  `callerDelta`, which is the same). That is the user's content of 2026-11-27 (`validateMaxIn`, the
  hook's share included).
* **The formula part goes beyond that content.** When the hook can take no share on the path the
  call takes, the charge is the specification's `principalUp`. It is the manager's own exactness at
  the provider's level, believed true, and is for the user to keep or cut. The path depends on the
  figure: the manager (`Hooks.afterModifyLiquidity`) sends a positive change through the
  after-add callback, whose share counts only with `AFTER_ADD_LIQUIDITY_RETURNS_DELTA` (bit 1), and
  a zero change through the after-remove callback, whose share counts only with
  `AFTER_REMOVE_LIQUIDITY_RETURNS_DELTA` (bit 0) (`HookTakesNoShare`).
* **An increase with figure zero is inside the statement.** It is the position manager's
  fee-collection path ("Calling increase with 0 liquidity will credit the caller with any
  underlying fees of the position"): the position's liquidity is unchanged and its fees owed are
  reported to the request. The alternative is to restrict the statement to a positive figure. The
  user decides.
* **The fees count afresh** from the addition: the position's fee snapshot afterwards is the growth
  inside its range where the manager took it, which is the world its after-callback starts in, or
  the world it returns to when it makes none (`snapshotWorld`). The manager updates the range's
  ticks before it takes the growth, so this holds for a minting too.
* **Hook data shorter than `2^32` bytes**, by `AddAsk`'s type: the position manager reads a hook
  data's length through a 32-bit mask (`CalldataDecoder.toBytes`), so longer data would reach the
  manager cut short.
* **The `_FROM_DELTAS` forms are not covered** (`INCREASE_LIQUIDITY_FROM_DELTAS`,
  `MINT_POSITION_FROM_DELTAS`): they name no liquidity figure.
* **The manager holds nothing under the position manager where it is created** (the user,
  2026-12-11): a state premise, read at the end of block `posmFreshAt` by an account proof of the
  manager (`ManagerEmptyForPosmAt`). In Jaune's model a creation's code runs as the address it
  creates, so a creation code other than the position manager's could add liquidity under its
  address before the position manager's code is installed there; nothing read of the position
  manager's own account rules that out, and a minting would then add to a position that was not
  empty.
* **Three premises are virtually certain** (`AdditionCertain`): that no call reaches the position
  manager from the zero address in a block after its creation (the user, 2026-12-11; it gives that
  the call itself was not sent from the zero address, and it is what the position manager's
  history from its creation needs); the hash premise of the position, as it stands when the call
  returns; and, for a minting, that the pool key filed under the first 25 bytes of the named key's
  id is that key or none (a different key there would need a second preimage on 200 bits). A reader at a block's end reads the second for the key she names
  (`poolKeys(bytes25)`), and the position manager's code keeps a filed key. The alternative is a
  premise read at the end of block `readAt`, with "a filed key stays filed" (from the position
  manager's fresh storage) proved as a step; it is not taken here because that step is not stated
  anywhere yet.
* **The request is exact bytes**: the canonical encoding below. Another encoding of the same
  addition, which the position manager may accept, is not covered.

The derivation is in the goal store, `reports/v4-additions-situated-test-20261210.md`.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 1. What the provider names -/

/-- **An addition of liquidity**, as the provider names it. -/
inductive Addition where
  /-- Mint a new position in the pool with key `key`, over the range from `lo` to `hi`, to
  `owner`. The position manager reads the owner `1` as the request's sender and `2` as itself. -/
  | mint (key : PoolKey) (lo hi : TickIndex) (owner : Address)
  /-- Add to the existing position numbered `t`. -/
  | increase (t : U256)

/-- **What the provider asks of an addition.** The figure and the maxima are `uint128`s
(`Word128`). The figure is encoded as a word, and a figure the manager can take is below `2^127`
(the position manager refuses one at or above it), so the type leaves out only requests that fail.
The maxima are `uint128`s in the position manager, which loads them without masking; a value at or
above `2^128` is left out. -/
structure AddAsk where
  /-- The liquidity to add. -/
  liquidity : Word128
  /-- The most of currency 0 the pool may charge for it. -/
  max0 : Word128
  /-- The most of currency 1 the pool may charge for it. -/
  max1 : Word128
  /-- The data passed to the pool's hook. -/
  hookData : Bytes
  /-- It is shorter than `2^32` bytes: the position manager reads its length through a 32-bit mask
  (`CalldataDecoder.toBytes`). How it is settled: chosen. -/
  hookDataFits : hookData.length < 2 ^ 32

/-- The most the pool may charge on a side. -/
def AddAsk.maxOn (ask : AddAsk) : Side → Nat
  | .token0 => ask.max0.val
  | .token1 => ask.max1.val

/-- **How the addition is paid for**: settling actions in the same request, before and after it.
What they do is outside the statement. -/
structure Payment where
  /-- The settling actions before the addition. -/
  before : List PosmAction
  /-- The settling actions after it. -/
  after : List PosmAction

/-- **The payment only settles.** How it is settled: chosen. -/
def Payment.Settles (pay : Payment) : Prop :=
  (∀ a ∈ pay.before, a.Settles) ∧ ∀ a ∈ pay.after, a.Settles

/-- **The position manager's entry point that carries the request.** -/
inductive Entry where
  /-- `modifyLiquidities(bytes,uint256)`, with a deadline: the position manager opens a session
  with the manager and runs the actions in it. -/
  | unlocking (deadline : Nat)
  /-- `modifyLiquiditiesWithoutUnlock(bytes,bytes[])`: the actions run in a session the caller
  already opened. -/
  | withoutUnlock

/-! ## 2. The request, as call data -/

/-- `modifyLiquiditiesWithoutUnlock(bytes,bytes[])`. -/
def selModifyLiquiditiesWithoutUnlock : Nat := selector "modifyLiquiditiesWithoutUnlock(bytes,bytes[])"

/-- The parameters of a minting: the pool key, the range, the figure, the two maxima, the owner and
the hook data. -/
def mintParams (key : PoolKey) (lo hi : TickIndex) (owner : Address) (ask : AddAsk) : Bytes :=
  key.idPre ++ intWord lo ++ intWord hi ++ wordOf ask.liquidity.val ++ wordOf ask.max0.val ++
    wordOf ask.max1.val ++ addrWord owner ++ wordOf 384 ++ Lp.abiBytes ask.hookData

/-- The parameters of an increase: the position, the figure, the two maxima and the hook data. -/
def increaseParams (t : U256) (ask : AddAsk) : Bytes :=
  t.toBytes ++ wordOf ask.liquidity.val ++ wordOf ask.max0.val ++ wordOf ask.max1.val ++
    wordOf 160 ++ Lp.abiBytes ask.hookData

/-- **The addition as an action**: `MINT_POSITION` (`0x02`) or `INCREASE_LIQUIDITY` (`0x00`), with
its parameters. -/
def Addition.action (move : Addition) (ask : AddAsk) : PosmAction :=
  match move with
  | .mint key lo hi owner => ⟨0x02, mintParams key lo hi owner ask⟩
  | .increase t => ⟨0x00, increaseParams t ask⟩

/-- **A request that runs a list of actions**, as the input of the entry point named:
`modifyLiquidities` with a deadline, or `modifyLiquiditiesWithoutUnlock`. -/
def actionsRequest (entry : Entry) (acts : List PosmAction) : Bytes :=
  match entry with
  | .unlocking deadline =>
    (wordOf selModifyLiquidities).drop 28 ++ wordOf 64 ++ wordOf deadline ++
      Lp.abiBytes (encodeActions acts)
  | .withoutUnlock => (wordOf selModifyLiquiditiesWithoutUnlock).drop 28 ++ encodeActions acts

/-- **The addition request**: the settling actions before, the addition, the settling actions
after, as the input of the entry point named. -/
def additionRequest (entry : Entry) (move : Addition) (ask : AddAsk) (pay : Payment) : Bytes :=
  actionsRequest entry (pay.before ++ move.action ask :: pay.after)

/-- **The call carries the addition request**: (1) it runs the position manager's code as the
position manager, (2) its input is the request, and (3) it succeeded. -/
def CarriesAddition (entry : Entry) (move : Addition) (ask : AddAsk) (pay : Payment) (made : Call) :
    Prop :=
  Lp.RunsPosm made.message.context ∧
    made.message.context.calldata = additionRequest entry move ask pay ∧ succeeded made.result = true

/-! ## 3. The position an addition is about -/

/-- **The number the position manager gives its next position** (`nextTokenId`). -/
def nextPositionNumber (w : World) : U256 :=
  (w.state.getStorage Posm.addr).get Posm.nextTokenIdSlot.toU256

/-- **The number of the position an addition is about**, where its call starts: for a minting, the
next number; for an increase, the one named. -/
def Addition.tokenId (move : Addition) (start : World) : U256 :=
  match move with
  | .mint .. => nextPositionNumber start
  | .increase t => t

/-- **The position in the manager's books that the addition asks for**, where its call starts: for
a minting, in the pool and range named, owned by the position manager, with the next number as
salt; for an increase, the one the position's record names. -/
def Addition.pos (move : Addition) (start : World) : Pos :=
  match move with
  | .mint key lo hi _ => ⟨key, Posm.addr, lo, hi, nextPositionNumber start⟩
  | .increase t => Lp.position start t

/-- **The position's liquidity before the addition**: none for a minting; for an increase, its
liquidity where the call starts. -/
def Addition.liquidityBefore (move : Addition) (start : World) : Nat :=
  match move with
  | .mint .. => 0
  | .increase t => Lp.liquidity start t

/-- **Who holds the position after the addition**: for a minting, the owner named, the
position manager reading `1` as the request's sender and `2` as itself; for an increase, the owner
where the call starts. -/
def Addition.holder (move : Addition) (made : Call) : Address :=
  match move with
  | .mint _ _ _ owner => if owner = 1 then sentBy made else if owner = 2 then Posm.addr else owner
  | .increase t => Lp.owner made.start t

/-- **What the position was where the call starts**: for a minting, nonexistent (no owner); for an
increase, existing. -/
def Addition.Before (move : Addition) (start : World) : Prop :=
  match move with
  | .mint .. => Lp.owner start (nextPositionNumber start) = 0
  | .increase t => Lp.owner start t ≠ 0

/-- **For a minting, the key the position manager has filed under the named key's id prefix is
that key, or none is filed**, in world `w`. Nothing for an increase.

How it is settled: virtually certain, for the world a call starts in. A reader at a block's end
reads `poolKeys(bytes25(id))` for the key she names. If it is her key, the position manager's code
keeps it (it files a key only where the tick spacing filed reads zero). If none is filed, another
key could be filed there only by a key whose id shares her key's first 200 bits: a second
preimage on 200 bits. -/
def Addition.KeyFiledAsNamed (move : Addition) (w : World) : Prop :=
  match move with
  | .mint key .. =>
    let filed := filedUnder w (bits key.id 56 200)
    (filed.tickSpacing : Int) = 0 ∨ filed = key
  | .increase _ => True

/-! ## 4. What the position manager asked of the manager -/

/-- **The manager's liquidity call for an addition**: `modifyLiquidity` with position `p`'s key,
its range, the figure as a positive change, its salt, and the hook data. -/
def addCalldata (p : Pos) (ask : AddAsk) : Bytes :=
  (wordOf selModifyLiquidity).drop 28 ++ p.key.idPre ++ intWord p.lo ++ intWord p.hi ++
    wordOf ask.liquidity.val ++ p.salt.toBytes ++ wordOf 0x140 ++ Lp.abiBytes ask.hookData

/-- **What the manager's reply says the caller owes on a side, net of fees**:
`callerDelta - feesAccrued`, the reply's first word less its second, each read on the side. A
charge is negative. The hook's share is in `callerDelta`. -/
def netOfFees (out : Bytes) (side : Side) : Int :=
  balanceDeltaPart (replyWord out 0) side.idx - balanceDeltaPart (replyWord out 1) side.idx

/-- **The fees the manager's reply reports on a side** (`feesAccrued`, its second word). -/
def feesReported (out : Bytes) (side : Side) : Int := balanceDeltaPart (replyWord out 1) side.idx

/-- **The position manager asked the manager once, as named**, in the call with what its code did
(`run`):

1. among the calls the two contracts' own code made in `run`, its only call of the manager's
   `modifyLiquidity` is `liq`;
2. `liq` asks for position `p` and the figure named (`addCalldata`), with the hook data named;
3. `liq` succeeded with reply `out`. -/
def AsksOnce (p : Pos) (ask : AddAsk) (run : Item) (liq : CallMade) (out : Bytes) : Prop :=
  liquidityCallsIn run = [liq] ∧ liq.call.message.context.calldata = addCalldata p ask ∧
    ∃ gl sg w' sub tr, liq.call.result = .ok (.success out gl sg w' sub tr)

/-- **The pool's hook can take no share of a liquidity call of figure `figure`.** The manager
(`Hooks.afterModifyLiquidity`) sends a positive change through the hook's after-add callback and a
change of zero through its after-remove callback, and adds the hook's reply to the caller's delta
only if the path's returns-delta permission is set: `AFTER_ADD_LIQUIDITY_RETURNS_DELTA` (bit 1)
for a positive figure, `AFTER_REMOVE_LIQUIDITY_RETURNS_DELTA` (bit 0) for zero. -/
def HookTakesNoShare (key : PoolKey) (figure : Nat) : Prop :=
  if 0 < figure then hookHas key.hooks 1 = false else hookHas key.hooks 0 = false

/-- **What the pool charged for the addition**, by the manager's reply `out`, for position `p`, the
pool read in world `poolRead`:

1. on each side, the charge net of fees, the hook's share included, is at most the maximum named;
2. if the hook can take no share on the path the call takes (`HookTakesNoShare`), it is exactly
   the specification's amount for the figure over the range, rounded up, at the pool's price and
   tick. -/
def Charged (ask : AddAsk) (p : Pos) (poolRead : World) (out : Bytes) : Prop :=
  (∀ side, -netOfFees out side ≤ ask.maxOn side) ∧
    (HookTakesNoShare p.key ask.liquidity.val → ∀ side,
      netOfFees out side = -(Blanc.CL.principalUp side.idx ask.liquidity.val p.lo p.hi
        (sqrtPrice poolRead p.key) (tick poolRead p.key) : Int))

/-- The last call made directly in this frame. -/
def lastCall? (items : List Item) : Option Call :=
  items.findSomeRev? fun
    | .call made _ _ => some made
    | .step _ => none

/-- **Where the manager took the position's fee snapshot**, in its liquidity call `liq`: the world
the hook's after-callback (`afterAddLiquidity` or `afterRemoveLiquidity`) starts in, when the
manager's code made one as its last call; otherwise the world `liq` returns to. The manager updates
the range's ticks, takes the growth inside the range and writes the snapshot, and then calls
nothing but that callback. -/
def snapshotWorld (liq : CallMade) : World :=
  match lastCall? liq.inside with
  | some last =>
    if calldataSelector last.message.context.calldata = selAfterAdd ∨
        calldataSelector last.message.context.calldata = selAfterRemove then last.start
    else liq.after
  | none => liq.after

/-- **The fees owed are settled by the addition**, for position number `t`, the position `p` in the
manager's books, the manager's liquidity call `liq` and its reply `out`, and the world `after` the
request returns to:

1. on each side, the fees the reply reports are what the position was owed where `liq` reads the
   pool;
2. on each side, the position's fee snapshot after the request is the growth inside its range where
   the manager took it (`snapshotWorld`): the fees owed count afresh. -/
def FeesSettled (t : U256) (p : Pos) (liq : CallMade) (out : Bytes) (after : World) : Prop :=
  (∀ side : Side, feesReported out side = Lp.feesOwed (readsPoolIn liq.call liq.inside) t side.idx) ∧
    ∀ side : Side, positionLast after p side.idx =
      feeGrowthInsideAt (snapshotWorld liq) p.key side.idx p.lo p.hi

/-! ## 5. The addition is made as asked -/

/-- **The addition is made as asked**, by a call to the position manager that succeeded, with what
its code did (`inside`) and the world its caller resumed in (`after`). With `t` the position it is
about and `p` the position in the manager's books it asks for, both where the call starts, there
are the position manager's liquidity call `liq` and the manager's reply `out` such that:

1. the position manager's own code asked the manager once, for `p` and the figure named
   (`AsksOnce`);
2. the pool's charge is within the maxima named, and, when the hook can take no share on the path
   taken, exactly the specification's amount (`Charged`), the pool read where `liq` reads it
   (`readsPoolIn`);
3. the fees owed are reported in full, and count afresh (`FeesSettled`);
4. afterwards the position is `p`: in the pool and range named, for a minting;
5. its liquidity is higher by exactly the figure (unchanged, for an increase of figure zero);
6. it is held by the owner named, for a minting, or by the owner it had, for an increase;
7. where the call starts it did not exist, for a minting, or existed, for an increase. -/
def AddedAsAsked (move : Addition) (ask : AddAsk) (made : Call) (inside : List Item)
    (after : World) : Prop :=
  let t := move.tokenId made.start
  let p := move.pos made.start
  ∃ liq out, AsksOnce p ask (.call made inside after) liq out ∧
    Charged ask p (readsPoolIn liq.call liq.inside) out ∧
    FeesSettled t p liq out after ∧
    Lp.position after t = p ∧
    Lp.liquidity after t = move.liquidityBefore made.start + ask.liquidity.val ∧
    Lp.owner after t = move.holder made ∧
    move.Before made.start

/-! ## 6. What is virtually certain about the call -/

/-- **What is virtually certain about an addition's call**, for the position manager created in
block `posmFreshAt`, the addition `move`, its call `made`, and the world `after` its caller resumed
in:

1. no call reaches the position manager from the zero address in any block after `posmFreshAt`
   (`NoCallFromZero`). Nobody is known to hold the zero address's key. The position manager's lock
   is the sender's address, with zero meaning "not locked", so a request from the zero address
   would leave the position manager open to a second request from the outside code the first one
   calls;
2. for a minting, the key filed under the named key's id prefix, where the call starts, is that key
   or none (`Addition.KeyFiledAsNamed`);
3. the hash premise of the position, as it stands when the call returns (`PositionSlotsApart`). -/
def AdditionCertain (hist : History) (posmFreshAt : Nat) (move : Addition) (made : Call)
    (after : World) : Prop :=
  (∀ blk ∈ hist.runs.drop (posmFreshAt + 1), NoCallFromZero (blockDid blk)) ∧
    move.KeyFiledAsNamed made.start ∧
    PositionSlotsApart hist after (move.tokenId made.start) (Lp.owner after (move.tokenId made.start))

/-! ## 7. The statement -/

/-- **Uniswap v4: an addition of liquidity does what it asks.** A provider names a minting or an
increase, with the liquidity figure, the most of each currency the pool may charge, and the hook
data. Every call that carries that request to the position manager in a later block, and
succeeds, made the addition as asked: the manager was asked once for exactly the position and the
figure named; the charge is within the maxima named; the fees owed are reported in full and count
afresh; and the position is in the pool and range named, higher by exactly the figure, held by the
owner named. An increase of figure zero, the fee-collection path, is included.

The statement, part by part, with how a reader standing at the end of a block settles each:

1. `UnderManagerForks`. Read, for the blocks so far; for those to come it bounds how far ahead the
   statement speaks.
2. `ContractsInPlaceBy`: the two contracts are in place by the end of block `readAt`. Read. Taking
   `readAt` at the position manager's own deployment covers every addition since.
3. `ManagerEmptyForPosmAt`: at the end of block `posmFreshAt`, where the position manager is
   created, the manager holds no liquidity under its address. Read, by an account proof of the
   manager at that block's end (the user, 2026-12-11).
4. `Payment.Settles`: the payment named only settles. Chosen.
5. The request is shorter than `2^32` bytes. Chosen. The position manager reads every offset and
   length in a request through a 32-bit mask, so in a longer one an offset past `2^32` would be
   read as pointing somewhere else. No request that fits in a block comes near that length.
6. A call among what a block after `readAt` did and kept.
7. `CarriesAddition`: it runs the position manager's code with the request as its input, and
   succeeded. The case the statement is about.
8. `AdditionCertain`: no call reaches the position manager from the zero address in any block
   after `posmFreshAt` (the user, 2026-12-11); for a minting, the key filed under the named key's
   id prefix is that key or none; and the hash premise of the position, as it stands when the call
   returns. Virtually certain.
9. Then the addition is made as asked (`AddedAsAsked`).

So a successful addition, carried by these exact bytes, does anything but what it asks only if
two hashes land within 8 slots of each other, a different pool key is filed under the named key's
id prefix, the zero address sent a call to the position manager after its creation, or the chain
has moved to a fork not on the list. The charge is the specification's amount only when the hook
can take no share on the path the call takes.

What it does not say: that the addition succeeds; who paid for it, or how much left the holder's
side; anything about another encoding of the same addition. The `_FROM_DELTAS` forms are not
covered.

**Statement only.** -/
def v4_adds_as_asked_headline : Prop :=
  ∀ -- The chain, with whatever blocks come after the reading.
    (hist : History)
    -- Three blocks of it: the two at whose ends the manager and the position manager are read
    -- fresh, and the one at whose end the provider stands.
    (freshAt posmFreshAt readAt : Nat)
    -- The addition, what is asked of it, the entry point that carries it, and the settling
    -- actions that pay for it.
    (move : Addition) (ask : AddAsk) (entry : Entry) (pay : Payment),
    UnderManagerForks hist → ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    ManagerEmptyForPosmAt hist posmFreshAt → pay.Settles →
    (additionRequest entry move ask pay).length < 2 ^ 32 →
    -- A later block, and a call among what it did and kept: what its callee's code did, and the
    -- world its caller resumed in.
    ∀ blk ∈ hist.runs.drop (readAt + 1), ∀ (made : Call) (inside : List Item) (after : World),
      Item.call made inside after ∈ everywhere (blockDid blk) →
      CarriesAddition entry move ask pay made → AdditionCertain hist posmFreshAt move made after →
      AddedAsAsked move ask made inside after

end Blanc.V4.Headline

/-! ## Checks of the constants the bytes fix -/

namespace Blanc.V4.Headline

open Blanc.Chain Blanc.V4

-- `modifyLiquiditiesWithoutUnlock`'s selector, against its ABI derivation (`scripts/keccak.py`'s
-- `selector` gives the same word), and in the certified runtime's dispatcher (`PUSH4` at byte 238).
#guard selModifyLiquiditiesWithoutUnlock = 0x4afe393c
#guard (Posm.code.toList.drop 238).take 5 = 0x63 :: (wordOf selModifyLiquiditiesWithoutUnlock).drop 28

-- The action dispatch: `PUSH1 0x0b DUP2 LT ISZERO PUSH2 _ JUMPI` sends every code from `0x0b` up
-- to the settling actions (byte `0x3800`); `DUP1 PUSH2 _ JUMPI` lets code `0x00`, the increase,
-- fall through to its handler (byte `0x3809`); `PUSH1 0x02 DUP2 SUB PUSH2 _ JUMPI` tests for the
-- minting (byte `0x3869`). Which handler each selects, and the parameters' layout, are from the
-- verified source.
#guard (Posm.code.toList.drop 0x3800).take 5 = [0x60, 0x0b, 0x81, 0x10, 0x15]
#guard (Posm.code.toList.drop 0x3809).take 5 = [0x80, 0x61, 0x38, 0x27, 0x57]
#guard (Posm.code.toList.drop 0x3869).take 4 = [0x60, 0x02, 0x81, 0x03]

-- `nextTokenId()` is in the dispatcher (byte 293), and its slot is the one the vocabulary names.
#guard (Posm.code.toList.drop 293).take 5 = 0x63 :: (wordOf (selector "nextTokenId()")).drop 28
#guard Posm.nextTokenIdSlot = 8

-- The encoder of a list of actions gives the withdrawal's own request data for its two actions.
#guard encodeActions [⟨0x01, Lp.decreaseParams 7 1000⟩, ⟨0x11, Lp.takePairParams 0 0x7070 0xabc⟩] =
  Lp.unlockData 7 1000 0 0x7070 0xabc

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_adds_as_asked_headline
#assurance_surface Blanc.V4.Headline.v4_adds_as_asked_headline
