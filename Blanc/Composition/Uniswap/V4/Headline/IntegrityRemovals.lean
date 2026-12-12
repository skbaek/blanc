import Blanc.Composition.Uniswap.V4.Headline.Conduct

/-!
# Uniswap v4 integrity for a liquidity provider: a removal does what it asks

`v4_removes_as_asked_headline`, in section 5, is a **statement only**, drafted on 2026-12-10 after
the second review of that day (point 4). It is a new headline: it awaits the user's approval, and
it is not proved.

## What it says

A provider names a removal of liquidity through the position manager: a decrease of a position,
with the amount of liquidity, the least of each currency the pool must credit for it, and the hook
data. Every call that carries that request to the position manager in a later block, and succeeds,
made the removal as asked:

* the position manager asked the manager once, for exactly this position's pool, range and salt
  and for exactly the amount, as a removal;
* the pool credited, net of fees and with the hook's share included, at least the minima named;
  when the hook can take no share on the path taken, exactly the specification's amount for that
  liquidity over the position's range, rounded down, at the pool's price and tick;
* the fees owed to the position were reported in full and, if liquidity remains, count afresh;
* the position is in the same pool and range, held by the same owner, with liquidity lower by
  exactly the amount.

It is the removal half of integrity's first clause, "a move does what it asks", and the twin of
`v4_adds_as_asked_headline` (`Headline/IntegrityAdditions.lean`), whose vocabulary it uses.

## Why it is needed beside the withdrawal statements

The withdrawal statement (`v4_withdrawal_pays_headline`, `Headline/WithdrawalPays.lean`, which
concludes the deleted `v4_withdraws_headline`'s `Withdrawn`) says that one
request succeeds and pays: the withdrawal request (`requestOf`), sent by the owner as a
transaction's own call. Since 2026-12-10 that request carries any minima the principal meets
(`MinimaMet`), any deadline not past where it lands, and a recipient named plainly or by the
sender's alias; it decreases with empty hook data, takes the pool's pair to the recipient, and,
for a position with a subscriber, unsubscribes first. The withdrawal statement takes a pool the
statement covers (`PoolCovered`: in particular, its hook has no callback at removal time).

This statement asks nothing of the pool or the hook, and does not say the removal succeeds: it
says what a removal that succeeded did. Over the withdrawal statement it adds:

* pools whose hook has a callback at removal time, and any hook data;
* any settling actions around the decrease, not only a take of the pair, and the entry point
  that runs actions without unlocking (`modifyLiquiditiesWithoutUnlock`);
* any call that carries the request, by whoever sends it and at any depth of a transaction, not
  only the owner's transaction;
* a decrease of zero, the fee-collection path;
* no premise about conduct, the tokens or the gas: the call's success is what it rests on.

It speaks only of calls in completed blocks after the reading, and it says what the manager
credited the position manager, not who is paid.

## What it does not say

* **That the removal succeeds.** A hook can refuse it, and so can the minima.
* **Who is paid.** The decrease credits the position manager's account with the manager. The
  settling actions of the same request (`TAKE_PAIR` and the like) pay it out, and what they do is
  outside the statement, as the payment for an addition is. For the withdrawal request the withdrawal
  statement says who is paid, and how much.
* **Anything about a burn** (`BURN_POSITION`), which also ends the position, or about another
  encoding of the same decrease.

## Choices to judge

* **The minima are compared with the credit net of fees**, as the position manager does
  (`validateMinOut` on `liquidityDelta - feesAccrued`). The hook's share is inside that figure.
* **The fees count afresh only if liquidity remains.** A removal of everything can clear the
  position's two ticks, and the growth inside its range, read afterwards, is then not what the
  position's snapshot holds. The withdrawal statement has the same guard (`FeesCountAfresh`).
* **The liquidity before is read where the call starts**, as the addition's is.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 1. What is asked -/

/-- **What the provider asks of a removal.** The amount and the minima are `uint128`s
(`Word128`). The amount is encoded as a word; one the manager can take is below `2^127`, so the
type leaves out only requests that fail. The minima are `uint128`s in the position manager, which
loads them without masking; a value at or above `2^128` is left out. -/
structure RemoveAsk where
  /-- The liquidity to remove. -/
  liquidity : Word128
  /-- The least of currency 0 the pool must credit for it, net of fees. -/
  min0 : Word128
  /-- The least of currency 1 the pool must credit for it, net of fees. -/
  min1 : Word128
  /-- The data passed to the pool's hook. -/
  hookData : Bytes
  /-- It is shorter than `2^32` bytes: the position manager reads its length through a 32-bit mask
  (`CalldataDecoder.toBytes`). How it is settled: chosen. -/
  hookDataFits : hookData.length < 2 ^ 32

/-- The least the pool must credit on a side. -/
def RemoveAsk.minOn (ask : RemoveAsk) : Side → Nat
  | .token0 => ask.min0.val
  | .token1 => ask.min1.val

/-! ## 2. The request, as call data -/

/-- The parameters of a decrease: the position, the amount, the two minima and the hook data. -/
def decreaseParamsFor (t : U256) (ask : RemoveAsk) : Bytes :=
  t.toBytes ++ wordOf ask.liquidity.val ++ wordOf ask.min0.val ++ wordOf ask.min1.val ++
    wordOf 160 ++ Lp.abiBytes ask.hookData

/-- **The removal request**: the settling actions before, the decrease (`DECREASE_LIQUIDITY`,
`0x01`), the settling actions after, as the input of the entry point named. -/
def removalRequest (entry : Entry) (t : U256) (ask : RemoveAsk) (pay : Payment) : Bytes :=
  actionsRequest entry (pay.before ++ ⟨0x01, decreaseParamsFor t ask⟩ :: pay.after)

/-- **The call carries the removal request**: (1) it runs the position manager's code as the
position manager, (2) its input is the request, and (3) it succeeded. -/
def CarriesRemoval (entry : Entry) (t : U256) (ask : RemoveAsk) (pay : Payment) (made : Call) :
    Prop :=
  Lp.RunsPosm made.message.context ∧
    made.message.context.calldata = removalRequest entry t ask pay ∧ succeeded made.result = true

/-! ## 3. What the position manager asked of the manager -/

/-- **The manager's liquidity call for a removal**: `modifyLiquidity` with position `p`'s key, its
range, the amount as a negative change, its salt, and the hook data. -/
def removeCalldata (p : Pos) (ask : RemoveAsk) : Bytes :=
  (wordOf selModifyLiquidity).drop 28 ++ p.key.idPre ++ intWord p.lo ++ intWord p.hi ++
    intWord (-(ask.liquidity.val : Int)) ++ p.salt.toBytes ++ wordOf 0x140 ++
    Lp.abiBytes ask.hookData

/-- **The position manager asked the manager once, for the removal named**, in the call with what
its code did (`run`):

1. among the calls the two contracts' own code made in `run`, its only call of the manager's
   `modifyLiquidity` is `liq`;
2. `liq` asks for position `p` and the amount named, as a removal (`removeCalldata`), with the
   hook data named;
3. `liq` succeeded with reply `out`. -/
def AsksOnceToRemove (p : Pos) (ask : RemoveAsk) (run : Item) (liq : CallMade) (out : Bytes) :
    Prop :=
  liquidityCallsIn run = [liq] ∧ liq.call.message.context.calldata = removeCalldata p ask ∧
    ∃ gl sg w' sub tr, liq.call.result = .ok (.success out gl sg w' sub tr)

/-- **What the pool credited for the removal**, by the manager's reply `out`, for position `p`,
the pool read in world `poolRead`:

1. on each side, the credit net of fees, the hook's share included, is at least the minimum named;
2. if the hook can take no share of a removal (its `AFTER_REMOVE_LIQUIDITY_RETURNS_DELTA`
   permission, bit 0, is clear), it is exactly the specification's amount for the liquidity over
   the range, rounded down, at the pool's price and tick. -/
def Credited (ask : RemoveAsk) (p : Pos) (poolRead : World) (out : Bytes) : Prop :=
  (∀ side, (ask.minOn side : Int) ≤ netOfFees out side) ∧
    (hookHas p.key.hooks 0 = false → ∀ side,
      netOfFees out side = (Blanc.CL.principalDown side.idx ask.liquidity.val p.lo p.hi
        (sqrtPrice poolRead p.key) (tick poolRead p.key) : Int))

/-- **The fees owed are settled by the removal**, for position number `t`, the position `p` in the
manager's books, the manager's liquidity call `liq` and its reply `out`, the world `start` the
request starts in and the world `after` it returns to:

1. on each side, the fees the reply reports are what the position was owed where `liq` reads the
   pool;
2. if liquidity remains, then on each side the position's fee snapshot after the request is the
   growth inside its range where the manager took it (`snapshotWorld`): the fees owed count
   afresh. -/
def FeesSettledOnRemoval (t : U256) (p : Pos) (ask : RemoveAsk) (liq : CallMade) (out : Bytes)
    (start after : World) : Prop :=
  (∀ side : Side, feesReported out side = Lp.feesOwed (readsPoolIn liq.call liq.inside) t side.idx) ∧
    (ask.liquidity.val < Lp.liquidity start t → ∀ side : Side,
      positionLast after p side.idx = feeGrowthInsideAt (snapshotWorld liq) p.key side.idx p.lo p.hi)

/-! ## 4. The removal is made as asked -/

/-- **The removal is made as asked**, by a call to the position manager that succeeded, with what
its code did (`inside`) and the world its caller resumed in (`after`). With `p` the position in
the manager's books that position `t` names where the call starts, there are the position
manager's liquidity call `liq` and the manager's reply `out` such that:

1. the position manager's own code asked the manager once, for `p` and the amount named, as a
   removal (`AsksOnceToRemove`);
2. the pool's credit, net of fees, is at least the minima named, and, when the hook can take no
   share, exactly the specification's amount (`Credited`), the pool read where `liq` reads it
   (`readsPoolIn`);
3. the fees owed are reported in full, and count afresh if liquidity remains
   (`FeesSettledOnRemoval`);
4. afterwards the position is still `p`: in the same pool and range;
5. its liquidity is lower by exactly the amount (unchanged, for an amount of zero);
6. it is held by the owner it had;
7. where the call starts it existed. -/
def RemovedAsAsked (t : U256) (ask : RemoveAsk) (made : Call) (inside : List Item)
    (after : World) : Prop :=
  let p := Lp.position made.start t
  ∃ liq out, AsksOnceToRemove p ask (.call made inside after) liq out ∧
    Credited ask p (readsPoolIn liq.call liq.inside) out ∧
    FeesSettledOnRemoval t p ask liq out made.start after ∧
    Lp.position after t = p ∧
    Lp.liquidity made.start t = Lp.liquidity after t + ask.liquidity.val ∧
    Lp.owner after t = Lp.owner made.start t ∧
    Lp.owner made.start t ≠ 0

/-! ## 5. The statement -/

/-- **Uniswap v4: a removal of liquidity does what it asks.** A provider names a decrease of a
position, with the amount of liquidity, the least of each currency the pool must credit, and the
hook data. Every call that carries that request to the position manager in a later block, and
succeeds, made the removal as asked: the manager was asked once for exactly this position's pool,
range and salt and the amount named; the credit, net of fees, is at least the minima named; the
fees owed are reported in full and, if liquidity remains, count afresh; and the position is in
the same pool and range, lower by exactly the amount, held by the same owner. A decrease of amount
zero, the fee-collection path, is included.

The statement, part by part, with how a reader standing at the end of a block settles each:

1. `UnderManagerForks`. Read, for the blocks so far; for those to come it bounds how far ahead the
   statement speaks.
2. `ContractsInPlaceBy`: the two contracts are in place by the end of block `readAt`. Read. Taking
   `readAt` at the position manager's own deployment covers every removal since.
3. `Payment.Settles`: the settling actions named only settle. Chosen.
4. The request is shorter than `2^32` bytes. Chosen. The position manager reads every offset and
   length in a request through a 32-bit mask, so in a longer one an offset past `2^32` would be
   read as pointing somewhere else. No request that fits in a block comes near that length.
5. A call among what a block after `readAt` did and kept.
6. `CarriesRemoval`: it runs the position manager's code with the request as its input, and
   succeeded. The case the statement is about.
7. The call was not sent from the zero address. Virtually certain: nobody is known to hold its
   key. The position manager's lock is the sender's address, with zero meaning "not locked", so a
   request from the zero address would leave the position manager open to a second request from
   the outside code the first one calls.
8. `PositionSlotsApart`: the hash premise of the position, as it stands when the call returns.
   Virtually certain.
9. Then the removal is made as asked (`RemovedAsAsked`).

So a successful removal, carried by these exact bytes, does anything but what it asks only if two
hashes land within 8 slots of each other, the zero address sent it, or the chain has moved to a
fork not on the list. The credit is the specification's amount only when the hook can take no share
of a removal.

What it does not say: that the removal succeeds; who is paid, which the settling actions decide;
anything about a burn or about another encoding of the same decrease.

**Statement only.** -/
def v4_removes_as_asked_headline : Prop :=
  ∀ -- The chain, with whatever blocks come after the reading.
    (hist : History)
    -- Three blocks of it: the two at whose ends the manager and the position manager are read
    -- fresh, and the one at whose end the provider stands.
    (freshAt posmFreshAt readAt : Nat)
    -- The position, what is asked of the removal, the entry point that carries it, and the
    -- settling actions around it.
    (t : U256) (ask : RemoveAsk) (entry : Entry) (pay : Payment),
    UnderManagerForks hist → ContractsInPlaceBy hist freshAt posmFreshAt readAt → pay.Settles →
    (removalRequest entry t ask pay).length < 2 ^ 32 →
    -- A later block, and a call among what it did and kept: what its callee's code did, and the
    -- world its caller resumed in.
    ∀ blk ∈ hist.runs.drop (readAt + 1), ∀ (made : Call) (inside : List Item) (after : World),
      Item.call made inside after ∈ everywhere (blockDid blk) →
      CarriesRemoval entry t ask pay made → sentBy made ≠ 0 →
      PositionSlotsApart hist after t (Lp.owner after t) →
      RemovedAsAsked t ask made inside after

end Blanc.V4.Headline

/-! ## Checks of the constants the bytes fix -/

namespace Blanc.V4.Headline

open Blanc.Chain Blanc.V4

-- With minima of zero and no hook data, the decrease's parameters are the withdrawal's own, and
-- the removal request with a take of the pair after it is the withdrawal's removal call.
#guard decreaseParamsFor 7 ⟨⟨1000, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, [], by decide⟩ =
  Lp.decreaseParams 7 1000
#guard removalRequest (.unlocking noDeadline) 7
    ⟨⟨1000, by decide⟩, ⟨0, by decide⟩, ⟨0, by decide⟩, [], by decide⟩
    ⟨[], [⟨0x11, Lp.takePairParams 0 0x7070 0xabc⟩]⟩ =
  removalCall ⟨0, 0x7070, 0, TickIndex.ofInt 0, 0⟩ 7 1000 0xabc noDeadline

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_removes_as_asked_headline
#assurance_surface Blanc.V4.Headline.v4_removes_as_asked_headline
