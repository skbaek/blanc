import Blanc.Uniswap.V4.Withdrawal
import Blanc.Uniswap.V4.Headline.SolvencyByRules

/-!
# Uniswap v4 withdrawal by a liquidity provider (a draft for the user's review)

`v4_withdraws_headline`, in section 11, is a **statement only**: it is not proved, and nothing here
is frozen. `Headline/README.md` says where it stands and what changed last.

## What it says

The owner of a position reads it at the end of a block: its pool, its liquidity, and whether it
has a subscriber. If nobody who may act on the position touches it from then on, a transaction
from the owner that carries the withdrawal request for the position, an amount up to that
liquidity and a recipient, wherever it lands in a later block, runs: the recipient is paid exactly
what the position is owed for that amount when the removal starts, in each currency in which
something is owed, the position's liquidity is lower by exactly the amount, and the fees owed to
it count afresh. The request is fixed by the pool, the position, the amount, the recipient and
whether there is a subscriber: `modifyLiquidities` with a decrease and a take of the pair, bundled
after an `unsubscribe` when there is a subscriber (`requestFor`).

A position is a token of the position manager, numbered `t`; whoever owns that token controls the
position. Below, "position" is that token and "token" is a currency of the pool.

## How it is laid out (the situated-reasoner test)

The statement is laid out for a reader who stands at the end of a block and asks what will happen
to a withdrawal sent now (Plans `reports/situated-reasoner-test-20261206.md`). Each premise's
comment says how such a reader settles it:

* **read**: from the chain as it stands, at a past block's end;
* **chosen**: fixed by the provider's own choice of inputs;
* **conduct**: what named parties do in the blocks after the reading, up to the withdrawal and
  inside it;
* **the token**: how a currency's code behaves, to be settled by a theorem about that token;
* **virtually certain**, with the argument.

## How the statement is cut into units

The statement has nine parts, and every definition it reaches in this file has at most nine
parts, each a unit with a one-sentence meaning (the public statement form of
`goals/curve-3pool-flagship-v1.md` §2a in Plans). The units follow who settles them:

* `ReadAtBlockEnds`: what is read (the two contracts fresh, the position as held, its pool);
* `Sends`: what the provider chooses and sends (the ask, the transaction, its gas);
* `LeftAloneThroughout`, `NoCallFromZeroThroughout`: the conduct asked, before the withdrawal and
  inside it;
* `CurrenciesBehave`: per currency, `TokenBehaves` or `EtherBehaves`;
* `SlotsApartAsRead`: the hash premise;
* `Withdrawn`: the outcome.

`Holding` is what the owner reads of the position and `Ask` what the provider chooses. Each
unit's comment numbers its parts and says how each is settled.

## What the definitions here are shared with

A withdrawal can also be made by a call inside a transaction (`Headline/WithdrawalCall.lean`).
What is asked of a currency, of the conduct inside the call, and what "the withdrawal is made"
says are the same for both, so each is defined once, here, over three things a statement supplies:
the call with what the transaction did before it (`CallTried`), the call depth left to each
payment, and how the statement says the recipient of ether is a plain account. This statement
supplies the transaction's own call (`ownCall`), the depth a transaction always leaves
(`payDepth`), and a recipient read at a block's end (`PlainRecipient`). A theorem about a token
(`Headline/TokenTheorems.lean`) concludes `TokenBehaves` for any call, and so serves both.

## Choices to judge

* **Both contracts are read fresh, at or before the block the position is read at.** A history may
  start from any state, and a creation clears the storage of the account it lands on. So a position
  read at an address before its contract exists says nothing about the position after: the manager
  and the position manager are each read as their creation leaves them (`FreshAtBlockEnd`,
  `PosmFreshAtBlockEnd`), at blocks no later than `readAt`. The position manager's freshness also
  gives what its own code keeps true from there: a position flagged as subscribed has a subscriber,
  and a pool key once filed is not rewritten.
* **The sender is the position's owner** (accepted by the user, 2026-12-07). A sender who is only
  approved can lose that approval to a permit the owner signed earlier and anyone carries; covering
  it takes a further conduct premise.
* **A position with a subscriber is covered by a bundled request**: `multicall` of `unsubscribe`
  and the removal call, in one transaction. The subscriber is told of its removal with a fixed
  allowance of gas and its failure is ignored, so nothing is asked of its code. Because that code
  runs before the removal, the recipient is paid what the position is owed **where the removal
  starts**, the conduct premise covers what outside code does inside the transaction, and the bound
  on the manager's holding of each token is stated where the removal starts.
* **A recipient of ether that is a plain account is settled by a read and conduct**
  (`PlainRecipient`; the user's decision, 2026-12-07): at the end of the block read it has no code
  and has sent a transaction, it is not a precompile, and no delegation signed by it is included
  before the withdrawal. A recipient with code is covered by a premise about that code
  (`EtherPaysOut`). A recipient that has never sent a transaction is covered by neither.
* **What is asked inside the transaction is read from what it tried** (`attempt`), kept or not. A
  withdrawal that fails keeps nothing, so a premise read from what was kept would hold of it with
  nothing to be about.
* **What is asked of a token's payment is conditional** on the call being the manager's
  `transfer(recipient, amount)` (`TransferAnswers`), and likewise for ether, so that a theorem
  about the token's code alone can deliver it.
* **The `2^127` limit is not a premise on what is owed.** It is replaced by bounds on how much of
  each currency there is; that what is owed is then below the limit is owed by the proof, from the
  solvency headlines.
* **The conclusion is one existential** (the user's decision, 2026-12-09): there is an execution
  of the transaction's call such that, if the premises about it hold, the withdrawal is made.
* **The block in progress has a valid gas limit** (`BlockInProgress.gasLimit_lt`), as every block
  of a history has by the validation of its header. Jaune's facts about a transaction's execution
  are stated for such blocks.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 0. The block the withdrawal lands in -/

/-- **A block in progress on the history**: a block under one of the manager's forks, whose system
calls before its transactions, and its first transactions, have run from the state the history
ends in. A transaction starts at such a point wherever it lands in its block. -/
structure BlockInProgress (hist : History) where
  /-- The block: its number, time, fork and the rest of its context. -/
  block : BlockContext
  /-- It is under one of the manager's forks. -/
  fork_mem : block.fork ∈ managerForks
  /-- Its gas limit is below `2^63`, the most the validation of a block's header allows (Jaune's
  `gasLimitMaximum`). -/
  gasLimit_lt : block.gasLimit < 2 ^ 63
  /-- What the system calls the block makes before its transactions recorded. -/
  pre : Body.RecordedResult
  /-- They ran from the state the history ends in. -/
  preRan : Body.runRecorded block (.init hist.now.state) (Body.preExecutionOperations block) = .ok pre
  /-- The transactions already in the block. -/
  earlier : List Jaune.Transaction
  /-- What those transactions recorded. -/
  txs : Body.RecordedResult
  /-- They ran in order, after the system calls. -/
  txsRan : Body.runRecorded block pre.final (Jaune.Body.transactionOperations earlier) = .ok txs

/-- **The state where the block's next transaction starts.** -/
def BlockInProgress.state {hist : History}
    (landing : BlockInProgress hist) : State := landing.txs.final.state

/-- **The world where the block's next transaction starts.** -/
def BlockInProgress.world {hist : History}
    (landing : BlockInProgress hist) : World := stateWorld landing.state

/-- **What a block in progress has done so far**: the top-level calls of its pre-execution calls
and its earlier transactions, in order. -/
def didSoFar {hist : History} (landing : BlockInProgress hist) : List Item :=
  (landing.pre.executions ++ landing.txs.executions).map executionDid

/-! ## 1. The token rules

The seven rules, each as its own definition, and their form over any stretch of execution
(`RulesOver`) are the approved by-rules statement's own: see section 3 of
`Headline/SolvencyByRules.lean`. A block is one such stretch (`RulesInBlock`). -/

/-! ## 2. The withdrawal's call, and the calls the two contracts made in it -/

/-- A call, with what its callee's code did and the world its caller resumed in. -/
structure CallMade where
  call : Call
  inside : List Item
  after : World

/-- The calls among a list of items (its own, not those inside them), in order. -/
def callsAmong (items : List Item) : List CallMade :=
  items.filterMap fun
    | .call made inside after => some ⟨made, inside, after⟩
    | .step _ => none

open Classical in
/-- **The calls the two contracts made**, in the order they were made: every call in the list,
and, inside a call whose callee is the manager or the position manager (running its own code),
the calls that code made, and so on. What outside code did inside a call is not looked at. -/
noncomputable def ownCalls : List Item → List Item
  | [] => []
  | .step _ :: rest => ownCalls rest
  | .call made inside after :: rest =>
    .call made inside after ::
      ((if Lp.Ours made.message.context then ownCalls inside else []) ++ ownCalls rest)

/-- **A call tried in a transaction, with what had been done before it.** -/
structure CallTried where
  /-- What code had done in the transaction when the call was made, in order, as far as it stood
  then: everything the frames still running had done, and, of each call that had returned, what
  it did if it succeeded and nothing if it failed. Empty for the transaction's own call. -/
  before : List Item
  /-- The call, with everything its callee's code tried, kept or not, and the world its caller
  resumed in. -/
  made : CallMade

/-- **What a call tried**, as the withdrawal's premises read it: what the manager's and the
position manager's code did inside it, kept or not; what outside code did inside a call, when that
call succeeded.

A withdrawal that fails keeps nothing. What is asked of outside code inside a withdrawal is asked
of the calls listed here, so it is asked also of a withdrawal that would fail: a token that refuses
the payment breaks `TokenPaysOut`. -/
noncomputable def CallMade.attempt (c : CallMade) : Item :=
  .call c.call (keeping Lp.Ours c.inside) c.after

/-- **The transaction's own call**: its top-level call, with everything its code tried, kept or
not. Nothing was done before it in the transaction. -/
def ownCall (execution : TopLevel.Execution) : CallTried where
  before := []
  made :=
    { call := ⟨none, execution.frame.message, true, execution.running.state.world, execution.settled⟩
      inside := tried execution.run
      after := settledWorld execution }

/-- **What the transaction's call tried** (`CallMade.attempt` of its own call). What the
withdrawal did, in the conclusion, is read from `executionDid`, which lists what was kept. -/
noncomputable def attempt (execution : TopLevel.Execution) : Item := (ownCall execution).made.attempt

/-- **A call the position manager made to the manager**, selecting `sel`. -/
def ByPosmToManager (sel : Nat) (made : Call) : Prop :=
  (∃ ctx, made.caller = some ctx ∧ Lp.RunsPosm ctx) ∧ made.message.context.recipient = manager ∧
    calldataSelector made.message.context.calldata = sel

open Classical in
/-- **The withdrawal's takes**: the position manager's calls of the manager's `take`. -/
noncomputable def takesIn (run : Item) : List CallMade :=
  (callsAmong (ownCalls [run])).filter fun c => decide (ByPosmToManager selTake c.call)

/-- **The withdrawal's payments**: the calls the manager's takes made, in order. -/
noncomputable def paymentsIn (run : Item) : List CallMade :=
  (takesIn run).flatMap fun take => callsAmong take.inside

open Classical in
/-- **The position manager's calls of the manager's `modifyLiquidity`** in a call, in order, among
the calls the two contracts' own code made (`ownCalls`: what outside code did inside a call is not
looked at, so a position-manager frame entered from a token, a hook or a subscriber is not
counted). In a withdrawal they are its removals; in an addition, its additions. -/
noncomputable def liquidityCallsIn (run : Item) : List CallMade :=
  (callsAmong (ownCalls [run])).filter fun c => decide (ByPosmToManager selModifyLiquidity c.call)

/-! ## 3. The payments -/

/-- **The currency of pool `K` on a side**: `currency0` or `currency1`. -/
def currencyOf (K : PoolKey) : Side → Address
  | .token0 => K.currency0
  | .token1 => K.currency1

/-- A position's currency on a side is that of its pool. -/
theorem currency_eq_currencyOf (w : World) (t : U256) (side : Side) :
    Lp.currency w t side.idx = currencyOf (Lp.poolKey w t) side := by
  cases side <;> rfl

/-- **A payment of `x` wei to `r`**: the manager's call to `r` carrying the value, which
succeeded. -/
def PaysEther (c : CallMade) (r : Address) (x : Nat) : Prop :=
  c.call.message.kind = .call ∧ c.call.message.context.caller = manager ∧
    c.call.message.context.recipient = r ∧ c.call.message.transfersValue = true ∧
    c.call.message.context.value.toNat = x ∧ succeeded c.call.result = true

/-- **A payment of `x` of token `B` to `r`**: the manager's `transfer(r, x)` to the token, which
succeeded with a reply the manager accepts, and across which `r`'s balance rose by `x`. -/
def PaysToken (B : RuleBook) (c : CallMade) (r : Address) (x : Nat) : Prop :=
  c.call.message.kind = .call ∧ c.call.message.context.caller = manager ∧
    c.call.message.context.recipient = B.token.addr ∧ c.call.message.context.value = 0 ∧
    c.call.message.context.calldata = Lp.transferCalldata r x ∧
    ∃ out gl sg w' sub tr, c.call.result = .ok (.success out gl sg w' sub tr) ∧ Lp.Accepted out ∧
      B.token.balance w' r = B.token.balance c.call.start r + x

/-- **The rule books for a pool's two currencies**: how the balances and allowances of the token
on each side are read. The book for a side whose currency is ether is not used. -/
structure RuleBooks where
  /-- For currency 0, when it is a token. -/
  forCurrency0 : RuleBook
  /-- For currency 1, when it is a token. -/
  forCurrency1 : RuleBook

/-- The rule book for a side. -/
def RuleBooks.forSide (books : RuleBooks) : Side → RuleBook
  | .token0 => books.forCurrency0
  | .token1 => books.forCurrency1

/-- **The payment on a side** of a position of pool `K`: of what the position is owed there at
world `w`, in the pool's currency on that side. -/
def Pays (books : RuleBooks) (K : PoolKey) (w : World) (t : U256) (x : Nat) (r : Address)
    (side : Side) (c : CallMade) : Prop :=
  if currencyOf K side = 0 then PaysEther c r (Lp.owed w t x side.idx)
  else PaysToken (books.forSide side) c r (Lp.owed w t x side.idx)

/-! ## 4. What is asked of outside code

Each is asked on condition that the call is the manager's payment to the recipient, so it is a
statement about the token's (or the recipient's) code alone, whatever the two contracts do. -/

/-- **A call returns within `gas`, the manager's books untouched**: it succeeded, with output
`out` in world `w'`, having used at most `gas`, and every delta in the manager is as it was. -/
def ReturnsWithin (c : CallMade) (gas : Nat) (out : Bytes) (w' : World) : Prop :=
  (∃ gl sg sub tr, c.call.result = .ok (.success out gl sg w' sub tr) ∧
      c.call.message.gas ≤ gl + gas) ∧
    ∀ a cur, delta w' a cur = delta c.call.start a cur

/-- **The call depth a transaction leaves a payment**: where the manager pays, at least 1019 of a
transaction's 1024 call levels are left. The position manager, the manager's `unlock`, the
callback and the manager's `take` use four, and the bundle one more. That a paying call has this
much is for the proof; what is asked of a token or a recipient is asked on condition of it. -/
def payDepth : Nat := 1019

/-- **A token's `transfer` to `r` answers as asked** (on condition): if the call is the manager's
`transfer(r, amount)` to the token, is given at least `gas` gas and `depth` call levels, and finds
the manager holding at least the amount, then it returns within `gas`, the manager's books
untouched, with a reply the manager accepts, and the recipient is credited exactly the amount
across it. -/
def TransferAnswers (B : RuleBook) (r : Address) (gas depth : Nat) (c : CallMade) : Prop :=
  ∀ amount, IsManagerCall (.transfer B.token.addr r amount) c.call →
    gas ≤ c.call.message.gas → depth ≤ c.call.message.context.depthLeft →
    amount.toNat ≤ B.token.balance c.call.start manager →
    ∃ out w', ReturnsWithin c gas out w' ∧ Lp.Accepted out ∧
      B.token.balance w' r = B.token.balance c.call.start r + amount.toNat

/-- **A payment of ether to `r` answers as asked** (on condition): if the call is the manager's
plain payment of ether to `r`, is given at least `gas` gas and `depth` call levels, and is not
static, then it returns within `gas`, the manager's books untouched. -/
def EtherPaymentAnswers (r : Address) (gas depth : Nat) (c : CallMade) : Prop :=
  ∀ amount, IsManagerCall (.payEther r amount) c.call →
    gas ≤ c.call.message.gas → depth ≤ c.call.message.context.depthLeft →
    c.call.message.context.isStatic = false →
    ∃ out w', ReturnsWithin c gas out w'

/-- **The token pays out in what a call tried**: every `transfer` to the recipient among the
calls the two contracts made answers as asked (`TransferAnswers`). Nothing is asked of any other
call. The calls are read from what was tried, so a `transfer` that reverts breaks this. -/
def TokenPaysOut (B : RuleBook) (r : Address) (gas depth : Nat) (run : Item) : Prop :=
  ∀ c ∈ callsAmong (ownCalls [run]), TransferAnswers B r gas depth c

/-- **The recipient's code takes ether in what a call tried**: every payment of ether to the
recipient among the calls the two contracts made answers as asked (`EtherPaymentAnswers`). Nothing
is asked of any other call. -/
def EtherPaysOut (r : Address) (gas depth : Nat) (run : Item) : Prop :=
  ∀ c ∈ callsAmong (ownCalls [run]), EtherPaymentAnswers r gas depth c

/-! ## 5. The hash premise of a withdrawal -/

/-- **What an account's code hashed**, among what code did: the input of each `KECCAK256` it
executed. -/
def hashedBy (acct : Address) (items : List Item) : List Bytes :=
  (everywhere items).filterMap fun
    | .step before => if RunsAs acct before.context = true then hashInput? before else none
    | .call .. => none

/-- What the manager hashed in a history is what the approved headlines' hash premise lists. -/
theorem managerHashed_eq (hist : History) :
    managerHashed hist = hist.runs.flatMap fun r => hashedBy manager (blockDid r) :=
  rfl

/-- **An account's storage slots are kept apart**: what the code that runs as the account hashed
in the history and in `run`, with the storage words a statement watches (`watched`, by the bytes
hashed for their slots), are more than 8 slots apart, clear of the account's `plain` first slots,
and clear of the top of the slot space (`SlotsApart`, in `Headline/Solvency.lean`). A contract
keeps each entry of a mapping at a slot it computes by hashing; if two such slots met, a change to
one entry would change another. -/
def AccountSlotsApart (acct : Address) (plain : Nat) (hist : History) (run : List Item)
    (watched : List Bytes) : Prop :=
  SlotsApart plain
    ((hist.runs.flatMap fun r => hashedBy acct (blockDid r)) ++ hashedBy acct run ++ watched)

/-- **The manager's storage slots for a position are kept apart**: what the manager hashed in the
history and in `run`, with the storage words that hold position `t` of world `w` in the manager
(its liquidity and fee snapshots, and what its pool's two currencies record), the position
manager's two delta words in the pool's currencies, the two tick-bitmap words of the position's
range, and the manager's constants. -/
def ManagerSlotsApart (hist : History) (w : World) (t : U256) (run : List Item) : Prop :=
  let position := Lp.position w t
  let key := Lp.poolKey w t
  -- The bitmap word holding a tick's bit: `TickBitmap.position` of the compressed tick.
  let bitmapWord (tick : Int) : Bytes :=
    bitmapPre key (Blanc.CL.TickBitmap.position
      (Blanc.CL.TickBitmap.compress tick key.tickSpacing.val)).1
  let managerWords := (listedPre (Lp.currency w t 0) ∅ {position} ∪
    listedPre (Lp.currency w t 1) ∅ {position}).toList
  let withdrawalWords := [deltaPre Posm.addr key.currency0, deltaPre Posm.addr key.currency1,
    bitmapWord position.lo.val, bitmapWord position.hi.val]
  AccountSlotsApart manager plainSlots hist run (managerWords ++ withdrawalWords ++ constantPres)

/-- **The position manager's storage slots for a position are kept apart**: what the position
manager hashed in the history and in `run`, with the storage words that hold position `t` in world
`w` (its owner, its approved address, its subscriber, its record, its pool's key, and the operator
word of its owner for account `a`) and the position manager's lock constant. -/
def PosmSlotsApart (hist : History) (w : World) (t : U256) (a : Address) (run : List Item) : Prop :=
  AccountSlotsApart Posm.addr Posm.plainSlots hist run
    (Posm.listedPre w t a ++ [asciiBytes "LockedBy"])

/-- **The hash premise of a withdrawal**: for the manager and for the position manager, what it
hashed in the history and in `run`, the storage words that hold position `t` in world `w` (with
the operator word of account `a`), and its constants are kept apart. -/
def WithdrawalSlotsApart (hist : History) (w : World) (t : U256) (a : Address) (run : List Item) :
    Prop :=
  ManagerSlotsApart hist w t run ∧ PosmSlotsApart hist w t a run

/-! ## 6. What is read at past blocks' ends -/

/-- **The position manager as its creation leaves it**: its code is the certified runtime, and
every storage slot other than the three its constructor writes (its name, its symbol, and the
number of the next position) is zero. So no position exists, nobody is approved, no pool key is
filed, and nothing is subscribed. -/
def FreshPosm (s : State) : Prop :=
  s.getCode Posm.addr = Posm.code ∧
    ∀ slot : U256, slot.toNat = Posm.nameSlot ∨ slot.toNat = Posm.symbolSlot ∨
      slot.toNat = Posm.nextTokenIdSlot ∨ (s.getStorage Posm.addr).get slot = 0

/-- **At the end of block `j` the position manager is fresh.** An account proof against the
block's state root shows it: the code hash is the certified runtime's, and the storage root is
that of the constructor's three words alone. -/
def PosmFreshAtBlockEnd (hist : History) (j : Nat) : Prop :=
  ∃ inHist : j < hist.runs.length, FreshPosm hist.runs[j].post.state

/-- **The two contracts are in place.** How it is settled: read, once each, by an account proof at
the end of the block the contract was deployed in (done for blocks 21,688,329 and 21,689,089;
Plans `evidence/blanc-uniswap-line-v1/account-proof-20261203/`).

1. At the end of block `freshAt` the manager is fresh: its code is the certified runtime and every
   storage slot but its owner's is zero.
2. At the end of block `posmFreshAt` the position manager is fresh: its code is the certified
   runtime and every storage slot but its constructor's three is zero. -/
def ContractsInPlace (hist : History) (freshAt posmFreshAt : Nat) : Prop :=
  FreshAtBlockEnd hist freshAt ∧ PosmFreshAtBlockEnd hist posmFreshAt

/-- **The two contracts are in place by the end of block `readAt`**, so what is read of them there
is read of the contracts themselves. How it is settled: read.

1. The two contracts are in place.
2. The manager is fresh no later than block `readAt`.
3. So is the position manager.

Without parts 2 and 3 a position could be read from storage that sits at an address before its
contract is created there; the creation clears that storage. -/
def ContractsInPlaceBy (hist : History) (freshAt posmFreshAt readAt : Nat) : Prop :=
  ContractsInPlace hist freshAt posmFreshAt ∧ freshAt ≤ readAt ∧ posmFreshAt ≤ readAt

/-- **What the owner reads of a position.** -/
structure Holding where
  /-- The position: its number in the position manager. -/
  t : U256
  /-- Its owner. -/
  owner : Address
  /-- Its pool. -/
  pool : PoolKey
  /-- Its liquidity. -/
  liquidity : Nat
  /-- Whether it has a subscriber. -/
  subscribed : Bool

/-- **In world `w` the position is held as `held` says**: it exists, and its owner, pool, liquidity
and subscriber flag are `held`'s (`ownerOf(t)`, `getPoolAndPositionInfo(t)`,
`getPositionLiquidity(t)`; the flag is the low byte of the position's info, which
`getPoolAndPositionInfo(t)` returns with the pool). -/
def HeldAs (w : World) (held : Holding) : Prop :=
  held.owner ≠ 0 ∧ Lp.owner w held.t = held.owner ∧ Lp.poolKey w held.t = held.pool ∧
    Lp.liquidity w held.t = held.liquidity ∧ Lp.hasSubscriber w held.t = held.subscribed

/-- **At the end of block `readAt` the position is held as `held` says.** Anyone can read it there
and check the reading by account proofs of the two contracts' storage against the block's state
root. -/
def HeldAtBlockEnd (hist : History) (readAt : Nat) (held : Holding) : Prop :=
  ∃ inHist : readAt < hist.runs.length, HeldAs (stateWorld hist.runs[readAt].post.state) held

/-- **At the end of block `readAt`, a position with a subscriber has its subscriber's address
recorded**: if the flag `held` reads is set, the position manager's subscriber word for the
position (`subscriber(t)`) is not zero. Read, like the holding. The deployed `unsubscribe` reverts
when that word is zero, and the flag alone does not give it. (Added on 2026-12-11 by the user's
decision; a history invariant tying the flag to the word may replace it later.) -/
def SubscriberSetAtBlockEnd (hist : History) (readAt : Nat) (held : Holding) : Prop :=
  held.subscribed = true → ∀ inHist : readAt < hist.runs.length,
    Lp.subscriber (stateWorld hist.runs[readAt].post.state) held.t ≠ 0

/-- **A pool the statement covers**: its hook has no callback at removal time (bits 8 and 9 of
its address are clear; a hook with one can refuse a removal), neither of its currencies is one of
the two contracts, and its tick spacing is not zero. Every pool the manager can initialize has a
tick spacing of at least 1, so a real reading always meets the last part. It tells the reading
apart from a token that was given an owner without being minted, whose filed key reads zero.
(Added on 2026-12-11 by the user's decision.) -/
def PoolCovered (K : PoolKey) : Prop :=
  Lp.NoRemovalHook K ∧ (∀ side, currencyOf K side ≠ manager ∧ currencyOf K side ≠ Posm.addr) ∧
    K.tickSpacing.val ≠ 0

/-- **What is read at past blocks' ends.** How each part is settled: read.

1. The two contracts are in place by the end of block `readAt`: each is read fresh, once, at the
   end of the block it was deployed in, and neither of those blocks is later than `readAt`.
2. At the end of block `readAt`, the latest block the provider has seen, the position is held as
   `held` says.
3. It holds liquidity.
4. Its pool is one the statement covers. -/
def ReadAtBlockEnds (hist : History) (freshAt posmFreshAt readAt : Nat) (held : Holding) : Prop :=
  ContractsInPlaceBy hist freshAt posmFreshAt readAt ∧ HeldAtBlockEnd hist readAt held ∧
    0 < held.liquidity ∧ PoolCovered held.pool

/-! ## 7. The request and the transaction -/

/-- **The largest deadline there is**: no block's timestamp is past it. It is what a provider
chooses who cannot know which block the withdrawal lands in. -/
def noDeadline : Nat := 2 ^ 256 - 1

/-- **What the provider chooses.** The request is fixed by these words, the position and the pool. -/
structure Ask where
  /-- The amount of liquidity to withdraw. -/
  amount : Nat
  /-- Who is paid. When the request names the recipient by the sender's alias (`toSender`), the
  sender, who is the position's owner. -/
  recipient : Address
  /-- The gas the provider undertakes to give the paying call for each of the pool's currencies. -/
  gas : Lp.PayGas
  /-- The request's deadline: the position manager refuses it in a block whose timestamp is past
  it. By default the largest there is. -/
  deadline : Nat := noDeadline
  /-- The least principal of currency 0 she accepts; the position manager refuses a removal whose
  principal is below it. -/
  min0 : Word128 := ⟨0, by decide⟩
  /-- The least principal of currency 1 she accepts. -/
  min1 : Word128 := ⟨0, by decide⟩
  /-- Whether the request names the recipient by the position manager's alias for the sender
  (`1`, `ActionConstants.MSG_SENDER`), as Uniswap's interface does when she is paid herself. -/
  toSender : Bool := false

/-- **The gas figure**: the gas the withdrawal's run needs beyond its intrinsic cost, as a
function of the situation it lands in: the fork, the world before the transaction, the holding and
the ask. `held.subscribed` picks the bundled request; `ask.gas` gives the paying calls' budgets. -/
abbrev _root_.Blanc.V4.Lp.GasFigure : Type := Fork → World → Holding → Ask → Nat

/-- The word the request names the recipient by: `1` (the sender's alias), or the recipient. -/
def Ask.recipientWord (ask : Ask) : Address :=
  match ask.toSender with
  | true => 1
  | false => ask.recipient

/-- The ask of the earlier statements: no deadline, no minima, the recipient named plainly. -/
def Ask.canonical (amount : Nat) (recipient : Address) (gas : Lp.PayGas) : Ask :=
  { amount, recipient, gas }

/-- **The removal call** for a position of pool `K`, an amount, a recipient and a deadline:
`modifyLiquidities` with a decrease of `x` (minima zero) and a take of the pool's pair to `r`. The
position manager refuses it in a block whose timestamp is past the deadline. -/
def removalCall (K : PoolKey) (t : U256) (x : Nat) (r : Address) (deadline : Nat) : Bytes :=
  (wordOf selModifyLiquidities).drop 28 ++ wordOf 64 ++ wordOf deadline ++
    Lp.abiBytes (Lp.unlockData t x K.currency0 K.currency1 r)

/-- With no deadline it is the request of `Withdrawal.lean`, read at any world in which the
position is in `K`. -/
theorem withdrawal_eq_removalCall (w : World) (t : U256) (x : Nat) (r : Address) :
    Lp.withdrawal w t x r = removalCall (Lp.poolKey w t) t x r noDeadline :=
  rfl

/-- `unsubscribe(uint256)`. -/
def selUnsubscribe : Nat := selector "unsubscribe(uint256)"

/-- `multicall(bytes[])`. -/
def selMulticall : Nat := selector "multicall(bytes[])"

/-- **The unsubscribe call** for position `t`: it removes the position's subscriber. The
subscriber is told, with a fixed allowance of gas, and cannot stop it: its failure is ignored. -/
def unsubscribeCall (t : U256) : Bytes := (wordOf selUnsubscribe).drop 28 ++ wordOf t.toNat

/-- **Two calls bundled into one**: `multicall` with the two calls' data. The position manager
runs them in order, as the sender, and all or nothing. -/
def bundle (first second : Bytes) : Bytes :=
  let e0 := Lp.abiBytes first
  let e1 := Lp.abiBytes second
  (wordOf selMulticall).drop 28 ++ wordOf 32 ++
    (wordOf 2 ++ wordOf 64 ++ wordOf (64 + e0.length) ++ e0 ++ e1)

/-- **The withdrawal request** for a position, an amount, a recipient and a deadline: the removal
call; for a position with a subscriber, the unsubscribe call and then the removal call, bundled. -/
def requestFor (held : Holding) (x : Nat) (r : Address) (deadline : Nat) : Bytes :=
  let removal := removalCall held.pool held.t x r deadline
  if held.subscribed then bundle (unsubscribeCall held.t) removal else removal

/-- **The removal call for an ask**: `modifyLiquidities` with a decrease of the amount (with the
ask's minima) and a take of pool `K`'s pair to the ask's recipient word, with its deadline. -/
def removalCallWith (K : PoolKey) (t : U256) (ask : Ask) : Bytes :=
  (wordOf selModifyLiquidities).drop 28 ++ wordOf 64 ++ wordOf ask.deadline ++
    Lp.abiBytes (Lp.unlockDataWith t ask.amount ask.min0.val ask.min1.val K.currency0 K.currency1
      ask.recipientWord)

/-- **The withdrawal request for a position and an ask**: the removal call; for a position with a
subscriber, the unsubscribe call and then the removal call, bundled. -/
def requestOf (held : Holding) (ask : Ask) : Bytes :=
  let removal := removalCallWith held.pool held.t ask
  if held.subscribed then bundle (unsubscribeCall held.t) removal else removal

/-- The canonical ask's request is the earlier statements' request. -/
theorem requestOf_canonical (held : Holding) (x : Nat) (r : Address) (gas : Lp.PayGas) :
    requestOf held (Ask.canonical x r gas) = requestFor held x r noDeadline := rfl

/-- An unsubscribed position's request is `Lp.withdrawalWith`, read where it is in `held.pool`. -/
theorem requestOf_eq_withdrawalWith (w : World) (held : Holding) (ask : Ask)
    (pool : Lp.poolKey w held.t = held.pool) (sub : held.subscribed = false) :
    requestOf held ask = Lp.withdrawalWith w held.t ask.amount ask.deadline ask.min0.val ask.min1.val
      ask.recipientWord := by
  simp only [requestOf, sub, Bool.false_eq_true, if_false, removalCallWith, Lp.withdrawalWith, ← pool]
  rfl

/-- **The recipient fits.** Chosen. 1. It is neither contract, nor `1` or `2`. 2. If the request
names it by the sender's alias, it is the position's owner, whom the statements fix as the sender. -/
def RecipientFits (held : Holding) (ask : Ask) : Prop :=
  Lp.Admits ask.recipient ∧ (ask.toSender = true → ask.recipient = held.owner)

/-- **The deadline has not passed in the block**, and it is a word. Read from the block's header;
for a block still to come it bounds when the withdrawal lands. -/
def NotPastIn (deadline : Nat) (block : BlockContext) : Prop :=
  block.timestamp.toNat ≤ deadline ∧ deadline < 2 ^ 256

/-- **The block in progress admits `tx` as its next transaction**, as `adm`: its signature, nonce,
fee and gas are good there. -/
def AdmittedNext {hist : History} (landing : BlockInProgress hist) (tx : Jaune.Transaction)
    (admitted : Transaction.Admitted) : Prop :=
  Transaction.admit landing.block landing.state landing.txs.final.toBlockOutput tx
    landing.earlier.length = .ok admitted

/-- **The transaction's gas, less its intrinsic cost, covers the gas figure** for the world where
it lands, the position and the ask. -/
def CoversGas (gasFigure : Lp.GasFigure) {hist : History} (landing : BlockInProgress hist)
    (tx : Jaune.Transaction)
    (admitted : Transaction.Admitted) (held : Holding) (ask : Ask) : Prop :=
  gasFigure landing.block.fork landing.world held ask ≤
    (allocateEvmGas landing.block.rules tx.gasLimit admitted.intrinsicGas).executionGas

/-- **The owner sends the withdrawal as the block's next transaction, which the block admits with record `admitted`.** How each part is settled:
chosen, except part 3.

1. The amount is at most the liquidity read.
2. The recipient fits (`RecipientFits`): it is neither contract, nor `1` or `2` (which the
   position manager reads as "the caller" and "the position manager itself"), and if the request
   names it by the sender's alias, it is the owner.
3. The block admits the transaction. Conduct, of the provider, who signs and sends it, and of
   whoever builds the block. (Whether builders include it at all is outside the EVM; the headline
   speaks of it once it is included.)
4. Its sender is the owner.
5. The landing block's timestamp is at most the deadline (`NotPastIn`). Read from its header;
   chosen.
6. It is a fee-market (EIP-1559) transaction, what wallets send by default.
7. It is sent to the position manager, with no value; its data is the withdrawal request for the
   ask (`requestOf`).
8. Its gas covers the gas figure for the world where it lands, the position and the ask. -/
def SendsAs (gasFigure : Lp.GasFigure) {hist : History} (landing : BlockInProgress hist)
    (tx : Jaune.Transaction)
    (admitted : Transaction.Admitted) (held : Holding) (ask : Ask) : Prop :=
  ask.amount ≤ held.liquidity ∧ RecipientFits held ask ∧ AdmittedNext landing tx admitted ∧
    admitted.sender = held.owner ∧ NotPastIn ask.deadline landing.block ∧
    Lp.FeeMarket tx ∧ Lp.Carries tx (requestOf held ask) ∧
    CoversGas gasFigure landing tx admitted held ask

/-- **The owner sends the withdrawal as the block's next transaction**: the eight parts of
`SendsAs`, for what the block's admission of the transaction records (its sender, its gas). That
record is not chosen: `landing` and `tx` determine it (`admittedNext_unique`). -/
def Sends (gasFigure : Lp.GasFigure) {hist : History} (landing : BlockInProgress hist)
    (tx : Jaune.Transaction) (held : Holding) (ask : Ask) : Prop :=
  ∃ admitted, SendsAs gasFigure landing tx admitted held ask

/-- **`execution` is the run of the transaction's top-level call**: the transaction is prepared (its
nonce and fee taken), and its call enters code and runs as `execution`. -/
def IsRunAs {hist : History} (landing : BlockInProgress hist) (tx : Jaune.Transaction)
    (admitted : Transaction.Admitted)
    (execution : TopLevel.Execution) : Prop :=
  ∃ prep f, Lp.Prepares landing.block landing.state tx admitted prep f ∧
    f.topLevelExecution? = some execution

/-- **`execution` is the run of the transaction's top-level call in `landing`**: the block admits
the transaction as its next one, and `execution` is its run for that admission (`IsRunAs`). -/
def IsRun {hist : History} (landing : BlockInProgress hist) (tx : Jaune.Transaction)
    (execution : TopLevel.Execution) : Prop :=
  ∃ admitted, AdmittedNext landing tx admitted ∧ IsRunAs landing tx admitted execution

/-- The block's admission of a transaction is determined by the block in progress and the
transaction. -/
theorem admittedNext_unique {hist : History} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {a b : Transaction.Admitted} (ha : AdmittedNext landing tx a) (hb : AdmittedNext landing tx b) :
    a = b := by
  unfold AdmittedNext at ha hb
  rw [ha] at hb
  exact Except.ok.inj hb

/-- `Sends` and `IsRun` speak of the same admission. -/
theorem Sends.isRunAs {gasFigure : Lp.GasFigure} {hist : History} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {held : Holding} {ask : Ask} {execution : TopLevel.Execution}
    (sends : Sends gasFigure landing tx held ask) (run : IsRun landing tx execution) :
    ∃ admitted, SendsAs gasFigure landing tx admitted held ask ∧
      IsRunAs landing tx admitted execution := by
  obtain ⟨admitted, sendsAs⟩ := sends
  obtain ⟨admitted', next, runAs⟩ := run
  obtain rfl := admittedNext_unique sendsAs.2.2.1 next
  exact ⟨admitted, sendsAs, runAs⟩

/-- `SendsAs` and `IsRunAs` give `Sends` and `IsRun`. -/
theorem sends_isRun_of_as {gasFigure : Lp.GasFigure} {hist : History} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {held : Holding} {ask : Ask}
    {execution : TopLevel.Execution} (sendsAs : SendsAs gasFigure landing tx admitted held ask)
    (runAs : IsRunAs landing tx admitted execution) :
    Sends gasFigure landing tx held ask ∧ IsRun landing tx execution :=
  ⟨⟨admitted, sendsAs⟩, ⟨admitted, sendsAs.2.2.1, runAs⟩⟩

/-! ## 8. The conduct asked -/

/-- **A change of world leaves position `t` as its owner had it**: the same owner, liquidity no
lower, and a subscriber exactly if there was one. -/
def Keeps (t : U256) (before after : World) : Prop :=
  Lp.owner after t = Lp.owner before t ∧ Lp.liquidity before t ≤ Lp.liquidity after t ∧
    Lp.hasSubscriber after t = Lp.hasSubscriber before t

/-- **Nobody who may act on position `t` touches it**, in what code did: every call to the
position manager sent by an account that may act on `t` when the call starts (its owner, the
address approved for it, an operator of its owner) leaves `t` as its owner had it (`Keeps`), from
the world the call starts in to the world its caller resumes in.

Calls by anyone else are not mentioned: that they cannot change the position's owner, lower its
liquidity, or give or take its subscriber is for the proof. A call that fails changes nothing, so
an attempt that reverts does not break this. -/
def LeftAlone (t : U256) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    Lp.RunsPosm made.message.context → Lp.ApprovedOrOwner made.start (sentBy made) t →
    Keeps t made.start after

/-- **Inside what a call tried, nobody who may act on position `t` touches it**: in whatever
outside code called by the two contracts does (the subscriber being told of its removal, a token,
the recipient). -/
def LeftAloneInside (t : U256) (run : Item) : Prop :=
  ∀ c ∈ callsAmong (ownCalls [run]), ¬ Lp.Ours c.call.message.context → LeftAlone t c.inside

/-- **No call reaches the position manager from the zero address**, in what code did. The position
manager's own check lets a caller at the zero address act on any position with no approved
address, because "no approved address" is stored as zero. -/
def NoCallFromZero (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    Lp.RunsPosm made.message.context → sentBy made ≠ 0

/-- **Nobody who may act on position `t` touches it, from the reading up to the block's next
transaction.**

1. In every block after `readAt`.
2. In the block in progress, before the transaction. -/
def LeftAloneBefore (hist : History) (readAt : Nat) (landing : BlockInProgress hist) (t : U256) :
    Prop :=
  (∀ blk ∈ hist.runs.drop (readAt + 1), LeftAlone t (blockDid blk)) ∧ LeftAlone t (didSoFar landing)

/-- **Nobody who may act on position `t` touches it, from the reading to the withdrawal and
inside it.** How it is settled: conduct, of whoever may act on the position when its call starts:
the owner, the accounts the owner approved, and any account approved through a permit the owner
signed. That nobody else comes to be among them is integrity's statement: for the blocks after
the reading, `v4_position_kept_headline`, and over the withdrawal's own span (the block in
progress up to the landing and the calls tried inside the withdrawal), its companion
`v4_position_kept_throughout` (`Headline/Integrity.lean`); neither is proved.
`Headline/Conduct.lean` joins them to this premise: `v4_kept_gives_left_alone` concludes this
premise's two parts exactly from the companion's conclusion alone, and
`v4_conduct_gives_left_alone` gives this premise from what the owner's side sends and signs
(`OwnersSideSendsNothing`). With them, an owner who has approved no one and signed no permit makes
this true alone, by sending nothing else that names the position.

It is phrased by what the calls do, and stays as the premise the theorem is proved from.

1. From the reading up to the withdrawal: in every block after `readAt`, and in the withdrawal's
   own block before it.
2. Inside the withdrawal, in whatever outside code called by the two contracts does. -/
def LeftAloneThroughout (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (t : U256) :
    Prop :=
  LeftAloneBefore hist readAt landing t ∧ LeftAloneInside t (attempt execution)

/-- **No call reaches the position manager from the zero address, from the reading up to the
block's next transaction.**

1. In every block after `readAt`.
2. In the block in progress, before the transaction. -/
def NoCallFromZeroBefore (hist : History) (readAt : Nat) (landing : BlockInProgress hist) : Prop :=
  (∀ blk ∈ hist.runs.drop (readAt + 1), NoCallFromZero (blockDid blk)) ∧
    NoCallFromZero (didSoFar landing)

/-- **No call reaches the position manager from the zero address, from the reading to the
withdrawal and inside it.** How it is settled: virtually certain. Nobody holds a key for the zero
address (a chance of `2^-160` per key), and no code is there to call from it.

1. From the reading up to the withdrawal.
2. In what the withdrawal tried. -/
def NoCallFromZeroThroughout (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) : Prop :=
  NoCallFromZeroBefore hist readAt landing ∧ NoCallFromZero [attempt execution]

/-! ## 9. What is asked of the pool's currencies -/

/-- **A token keeps the seven rules up to a call of the block's next transaction.**

1. Over the history: none of the manager's allowances is set at the end of block `freshAt`, and
   every later block keeps rules 2 to 7.
2. Over what the block in progress has done so far.
3. Over what the transaction did before the call, up to the world the call starts in. For the
   transaction's own call that is its preparation alone (the fee and the nonce), which touches no
   token's storage. -/
def KeepsRulesToCall (B : RuleBook) (hist : History) (freshAt : Nat)
    (landing : BlockInProgress hist) (c : CallTried) : Prop :=
  ObeysRules B hist freshAt (hist.runs.length - 1) ∧
    RulesOver B (stateWorld hist.now.state) (didSoFar landing) landing.world ∧
    RulesOver B landing.world c.before c.made.call.start

/-- **A token keeps rules 2 to 7 inside what a call tried**: over each call the two contracts make
to outside code in it, from the world that call starts in to the world its caller resumes in.

It is asked call by call, not over the whole call, because a call that fails is undone as a whole:
the balances go back, which no rule about a token's code speaks of. -/
def KeepsRulesInside (B : RuleBook) (run : Item) : Prop :=
  ∀ c ∈ callsAmong (ownCalls [run]), ¬ Lp.Ours c.call.message.context →
    RulesOver B c.call.start [.call c.call c.inside c.after] c.after

/-- **The token's accounts are where it says, and hold code.** How it is settled: read, at the end
of the latest block, and about the rule book (for USDC, decided). The token's address and each
account its balances and allowances are read from hold code there that is not an EIP-7702
delegation, and none is the manager or the position manager. Code once installed stays after
Cancun, so it holds where the withdrawal runs. -/
def BookReadsApart (B : RuleBook) (hist : History) : Prop :=
  ∀ a ∈ B.token.addr :: (B.token.reads ++ B.allowanceReads),
    a ≠ manager ∧ a ≠ Posm.addr ∧ (hist.now.state.getCode a).size ≠ 0 ∧
      ¬ isValidDelegation (hist.now.state.getCode a)

/-- **Where the removal starts, the manager holds less than `2^127` base units of the token.**
`2^127` is the limit of the manager's signed 128-bit amounts: a removal owed more than that
reverts. The manager owes no more than it holds, by the solvency headlines, so below the limit
nothing owed reaches it; the proof shows this. -/
def BelowLimit (B : RuleBook) (run : Item) : Prop :=
  ∀ c ∈ liquidityCallsIn run, B.token.balance c.call.start manager < 2 ^ 127

/-- **The removal meets the request's minima**: where each removal in what was tried starts, the
principal for the amount (what the position is owed, less the fees owed) is at least the ask's
minimum on each side. How it is settled: chosen, against the market. The principal moves with the
pool's price until the removal starts; it is read off the removal (the manager's reply net of fees).
A minimum of zero makes its side true outright. -/
def MinimaMet (held : Holding) (ask : Ask) (run : Item) : Prop :=
  ∀ c ∈ liquidityCallsIn run,
    ask.min0.val ≤ Lp.principal c.call.start held.t ask.amount 0 ∧
      ask.min1.val ≤ Lp.principal c.call.start held.t ask.amount 1

/-- **A token behaves**, for a withdrawal's call, a recipient, the gas allowed its payment and the
call depth left to it. How it is settled: the token, by a theorem about its bytecode: outright for
a token whose code no one can change or stop (WETH); for USDC, given what its controller does
(keeps the installed code, does not pause the token or blacklist the manager or the recipient,
keeps the supply below `2^127`). A token that takes a fee on transfer fails part 5 and is outside
the statement.

1. Its accounts hold code and are apart from the two contracts (`BookReadsApart`). Read.
2. It keeps the seven rules up to the call.
3. It keeps rules 2 to 7 inside what the call tried.
4. Where the removal starts, the manager holds less than `2^127` of it.
5. It pays out: given the gas and the depth, and the manager holding enough, each `transfer` the
   manager sends it for the recipient succeeds with a reply the manager accepts, credits the
   recipient exactly the amount, and leaves the manager's books as it found them.

Parts 2 to 5 are about the token's code alone: none mentions the position, the pool's state, or
what the two contracts do. -/
def TokenBehaves (B : RuleBook) (hist : History) (freshAt : Nat) (landing : BlockInProgress hist)
    (c : CallTried) (r : Address) (gas depth : Nat) : Prop :=
  BookReadsApart B hist ∧ KeepsRulesToCall B hist freshAt landing c ∧
    KeepsRulesInside B c.made.attempt ∧ BelowLimit B c.made.attempt ∧
    TokenPaysOut B r gas depth c.made.attempt

/-- **The ether in existence fits in the manager's numbers.** How it is settled: virtually
certain; about `2^87` wei exist.

1. In each block from `freshAt + 1` on, the ether in existence plus the withdrawals the block pays
   is below `2^256`.
2. So is the ether in existence at the end of the history.
3. Where the transaction starts it is below `2^127`. -/
def EtherFits (hist : History) (freshAt : Nat) (landing : BlockInProgress hist) : Prop :=
  EtherFitsFrom hist (freshAt + 1) ∧ totalEther hist.now.state < 2 ^ 256 ∧
    totalEther landing.state < 2 ^ 127

/-- **No transaction in the list carries a delegation signed by `a`**: none of its EIP-7702
authorizations recovers to `a`. A delegation is the one way an account that has sent a
transaction can come to run code. -/
def NoDelegationBy (a : Address) (txs : List Jaune.Transaction) : Prop :=
  ∀ tx ∈ txs, ∀ auth ∈ tx.authorizationList, recoverAuthority auth ≠ .ok a

/-- **At the end of block `j` the account is a plain account that has sent a transaction**: it
has no code, and its nonce is not zero. An account proof against the block's state root shows
both. -/
def PlainAtBlockEnd (hist : History) (j : Nat) (a : Address) : Prop :=
  ∃ inHist : j < hist.runs.length, (hist.runs[j].post.state.getCode a).size = 0 ∧
    (hist.runs[j].post.state.get a).nonce ≠ 0

/-- **The recipient is a plain account and stays one**, so a payment of ether to it runs no code
and cannot fail.

1. At the end of block `readAt` it has no code and has sent a transaction. Read.
2. It is not a precompile under any of the manager's forks. Read off the address.
3. No delegation signed by it is included in a block after `readAt`. Conduct, of whoever holds its
   key.
4. Nor ahead of the withdrawal in its block. Conduct, the same.

That nothing else can give it code is for the proof: no creation lands on an account whose nonce
is not zero. A recipient that has never sent a transaction is not covered by this route. -/
def PlainRecipient (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (r : Address) : Prop :=
  PlainAtBlockEnd hist readAt r ∧ (∀ f ∈ managerForks, r ∉ f.ruleSet.precompiles) ∧
    (∀ blk ∈ hist.runs.drop (readAt + 1), NoDelegationBy r blk.body.transactions) ∧
    NoDelegationBy r landing.earlier

/-- **Ether behaves**, for a withdrawal's call, a recipient, the gas allowed its payment and the
call depth left to it.

1. The ether in existence fits in the manager's numbers. Virtually certain.
2. The recipient takes ether: it is a plain account, as the statement that uses this says it
   (`plainRecipient`: nothing is then asked of any code); or it has code, and that code takes each
   payment of ether the manager sends it, given the gas and the depth (`EtherPaysOut`: to be
   settled by a theorem about that code). -/
def EtherBehaves (hist : History) (freshAt : Nat) (landing : BlockInProgress hist)
    (c : CallTried) (r : Address) (gas depth : Nat) (plainRecipient : Prop) : Prop :=
  EtherFits hist freshAt landing ∧ (plainRecipient ∨ EtherPaysOut r gas depth c.made.attempt)

/-- **Each currency of the pool behaves**, for a withdrawal's call: ether as ether
(`EtherBehaves`); a token as a token, under the rule book given for its side (`TokenBehaves`).

`depth` is the call depth left to each payment, and `plainRecipient` how the statement that uses
this says the recipient of ether is a plain account: read at a block's end (`PlainRecipient`) for
a withdrawal sent as a transaction. -/
def CurrenciesBehave (books : RuleBooks) (hist : History) (freshAt : Nat)
    (landing : BlockInProgress hist) (c : CallTried) (held : Holding) (ask : Ask) (depth : Nat)
    (plainRecipient : Prop) : Prop :=
  ∀ side, if currencyOf held.pool side = 0 then
      EtherBehaves hist freshAt landing c ask.recipient (ask.gas.forSide side) depth plainRecipient
    else (books.forSide side).token.addr = currencyOf held.pool side ∧
      TokenBehaves (books.forSide side) hist freshAt landing c ask.recipient (ask.gas.forSide side)
        depth

/-- **The hash premise of the withdrawal, for the position as read.** For each of the two
contracts: what it hashed in the history, in the block so far and in what the transaction tried
(`attempted`, which the statement supplies), the storage words that hold the position at the end of
block `readAt`, and its constants are more than 8 slots apart, clear of its plain slots, and clear
of the top of the slot space (`WithdrawalSlotsApart`). How it is settled: virtually certain. Taking
Keccak-256 as random, with even `2^60` hashes the chance is below `2^-132`; making it happen on
purpose is a near-collision, about `2^126` hash computations. -/
def SlotsApartAsRead (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (held : Holding) (attempted : Item) : Prop :=
  ∀ inHist : readAt < hist.runs.length,
    WithdrawalSlotsApart hist (stateWorld hist.runs[readAt].post.state) held.t held.owner
      (didSoFar landing ++ [attempted])

/-- **What is virtually certain from the reading to the withdrawal and inside it.** 1. No call
reaches the position manager from the zero address. 2. The hash premise, for the position as read. -/
def CertainThroughout (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (held : Holding) : Prop :=
  NoCallFromZeroThroughout hist readAt landing execution ∧
    SlotsApartAsRead hist readAt landing held (attempt execution)

/-! ## 10. The outcome -/

/-- **The transaction runs, and `execution` is its top-level call's run.** -/
def Ran {hist : History} (landing : BlockInProgress hist) (tx : Jaune.Transaction)
    (execution : TopLevel.Execution) : Prop :=
  ∃ run bout,
    Transaction.run landing.block landing.state landing.txs.final.toBlockOutput tx
      landing.earlier.length = .ok (run, bout) ∧
      run.messageResult.execution? = some execution

/-- **A call's result is a success in world `w'`, with both contracts at rest there**: the manager
is locked again, and no request of the position manager is in progress. -/
def ReturnsTo (result : Except Fault Frame.Result) (w' : World) : Prop :=
  (∃ out gl sg sub tr, result = .ok (.success out gl sg w' sub tr)) ∧ Locked w' ∧ Lp.NoRequest w'

/-- **The recipient is paid exactly what the position is owed for the amount at world `w`**, once
on each side on which something is owed, side 0 first, in the currencies of the pool as read: in
ether by a call carrying the value; in a token by a `transfer` that succeeded with a reply the
manager accepts and across which the recipient's balance rose by exactly the amount. `kept` is the
withdrawal's call with what it did, as far as it was kept. -/
def PaidAsOwedAt (books : RuleBooks) (held : Holding) (ask : Ask) (w : World) (kept : Item) : Prop :=
  List.Forall₂ (Pays books held.pool w held.t ask.amount ask.recipient)
    (Lp.owedSides w held.t ask.amount)
    (paymentsIn kept)

/-- **The fees owed to the position count afresh from the removal**: it left the position's fee
snapshot at the growth inside its range on each side. -/
def FeesCountAfresh (removal : CallMade) (t : U256) : Prop :=
  let p := Lp.position removal.call.start t
  ∀ side : Side,
    positionLast removal.after p side.idx = feeGrowthInsideAt removal.after p.key side.idx p.lo p.hi

/-- **The withdrawal is made in a call**, given the call's result and the call with what it did,
as far as it was kept (`kept`).

1. The call returns successfully, with both contracts at rest.
2. The position manager called the manager's `modifyLiquidity` exactly once in it: the removal. The
   world that call starts in is where the removal starts.
3. The recipient is paid exactly what the position is owed for the amount where the removal
   starts.
4. If liquidity remains, the fees owed to the position count afresh from the removal (those
   before were paid in 3).
5. When the call returns, the position's liquidity is lower by exactly the amount than where the
   removal starts.
6. And it has no subscriber. -/
def WithdrawnIn (books : RuleBooks) (held : Holding) (ask : Ask)
    (result : Except Fault Frame.Result) (kept : Item) : Prop :=
  ∃ w' removal, ReturnsTo result w' ∧ liquidityCallsIn kept = [removal] ∧
    PaidAsOwedAt books held ask removal.call.start kept ∧
    (ask.amount < Lp.liquidity removal.call.start held.t → FeesCountAfresh removal held.t) ∧
    Lp.liquidity w' held.t = Lp.liquidity removal.call.start held.t - ask.amount ∧
    Lp.hasSubscriber w' held.t = false

/-- **The withdrawal is made.**

1. The transaction runs, and `execution` is its top-level call's run.
2. The withdrawal is made in that call (`WithdrawnIn`), read from what the call did and kept
   (`executionDid`): it returns successfully with both contracts at rest; the recipient is paid exactly
   what the position is owed where the removal starts; the position's liquidity is lower by
   exactly the amount; the fees owed count afresh; and it has no subscriber. -/
def Withdrawn (books : RuleBooks) (held : Holding) (ask : Ask) {hist : History}
    (landing : BlockInProgress hist)
    (tx : Jaune.Transaction) (execution : TopLevel.Execution) : Prop :=
  Ran landing tx execution ∧ WithdrawnIn books held ask execution.settled (executionDid execution)

/-! ## 11. The statement -/

/-- **Uniswap v4: a liquidity provider can withdraw.** The owner of a position reads it at the end
of a block: its pool, its liquidity, and whether it has a subscriber. If nobody who may act on the
position touches it from then on, then a transaction from the owner that carries the withdrawal
request for the position, an amount up to that liquidity and a recipient, wherever it lands in a
later block, runs; the recipient is paid exactly what the position is owed for that amount when
the removal starts, in each currency in which something is owed; the position's liquidity is lower
by exactly the amount; and the fees owed to it count afresh.

For a position with a subscriber the request first removes the subscriber, in the same
transaction. The subscriber is told and its code runs, with a fixed allowance of gas, but nothing
is asked of that code: whatever it does, short of the conduct below, the withdrawal goes through.

The statement, part by part, with how a reader standing at the end of a block settles each:

1. `UnderManagerForks`: every block of the history ran under one of the forks the manager has
   run under since it was deployed (Cancun, Prague, Osaka, BPO1, BPO2). Read, for the blocks so
   far; for the blocks still to come it bounds when the withdrawal lands: before the next fork
   not on the list activates, and forks are announced months ahead.
2. `ReadAtBlockEnds`: what is read: the two contracts fresh, each at a block no later than the
   reading, and the position at the end of block `readAt`. Read.
3. `Sends`: the owner sends the withdrawal as the next transaction of a block in progress `landing`,
   with the deadline, minima and recipient word she chose; the alias `1` pays herself. Chosen;
   that it is included is conduct, of the provider and of whoever builds the block.
4. Then there is an `execution` of the transaction's top-level call (`IsRun`): everything that
   call did, from start to finish. The four parts that follow are about what happens in it, read
   from what it tried (`attempt`), so they are asked also of a withdrawal that would fail.
5. `LeftAloneThroughout`: nobody who may act on the position touches it. Conduct.
6. `CurrenciesBehave`: each currency of the pool behaves, in the transaction's own call
   (`ownCall`), at the call depth a transaction leaves a payment (`payDepth`). The token, for a
   token; for ether, virtually certain and, for a recipient that is a plain account as read at the
   block's end (`PlainRecipient`), read and conduct.
7. `MinimaMet`: where the removal starts, the principal meets the request's minima. Chosen,
   against the market.
8. `CertainThroughout`: no call reaches the position manager from the zero address
   (`NoCallFromZeroThroughout`), and the hash premise, for the position as read
   (`SlotsApartAsRead`). Virtually certain.
9. `Withdrawn`: the withdrawal is made.

So it succeeds unless: a call reaches the position manager from the zero address; an account that
may act on the position touches it first or inside the withdrawal; a token breaks the rules, does
not pay out, or exists in such quantity that the manager holds `2^127` of it; the recipient of
ether has code that refuses it, or delegates to code before the withdrawal lands; the transaction
carries less gas than the figure `gasFigure`; the principal where the removal starts is below a
minimum; two hashes land within 8 slots of each other; or the
chain has moved to a fork not on the list.

Left out from the start: pools whose hook can refuse a removal; senders who are approved for the
position but do not own it.

What is owed is computed at the pool's price when the removal starts. Trades that land before the
withdrawal change how the payment is split; minima bound only the principal, which the position
manager checks net of fees.

**Statement only**: `gasFigure` is a parameter until the walk of the position manager delivers the
gas figure. -/
def v4_withdraws_headline (gasFigure : Lp.GasFigure) : Prop :=
  ∀ -- The chain so far, with whatever blocks come before the one the withdrawal lands in.
    (hist : History)
    -- Three blocks of it: the two at whose ends the manager and the position manager are read
    -- fresh, and the one at whose end the provider reads the position (the latest she has seen).
    (freshAt posmFreshAt readAt : Nat)
    -- What she read of the position there, and what she asks for.
    (held : Holding) (ask : Ask)
    -- The block the withdrawal lands in, as far as it has run when the withdrawal's turn comes.
    (landing : BlockInProgress hist)
    -- Her transaction.
    (tx : Jaune.Transaction),
    -- Every block so far ran under a fork the manager has run under since it was deployed
    -- (Cancun through BPO2).
    UnderManagerForks hist →
    -- What she read at block ends: each contract fresh at the end of a block (`freshAt`,
    -- `posmFreshAt`, neither later than `readAt`), and, at the end of block `readAt`, the position
    -- as `held` says, holding liquidity, in a pool the statement covers.
    ReadAtBlockEnds hist freshAt posmFreshAt readAt held →
    -- And, if the position has a subscriber, its subscriber's address as recorded there.
    SubscriberSetAtBlockEnd hist readAt held →
    -- Her transaction: from the owner, a fee-market transaction to the position manager carrying
    -- the request for `ask` (its deadline not past in `landing`), admitted as the next transaction
    -- of `landing`, with gas covering `gasFigure`.
    Sends gasFigure landing tx held ask →
    -- The execution of the transaction's call: everything it did, from start to finish.
    ∃ execution, IsRun landing tx execution ∧
      -- For any rule books for the pool's two currencies:
      ∀ books : RuleBooks,
        -- Nobody who may act on the position touches it, before the withdrawal or inside it.
        LeftAloneThroughout hist readAt landing execution held.t →
        -- Each of the pool's currencies behaves in the transaction's own call, by the books.
        CurrenciesBehave books hist freshAt landing (ownCall execution) held ask payDepth
          (PlainRecipient hist readAt landing ask.recipient) →
        -- Where the removal starts, the principal meets the request's minima.
        MinimaMet held ask (attempt execution) →
        -- No call from the zero address, and the hash premise for the position as read.
        CertainThroughout hist readAt landing execution held →
        -- Then the withdrawal is made: she is paid what she is owed, and the position is reduced.
        Withdrawn books held ask landing tx execution

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_withdraws_headline
#assurance_surface Blanc.V4.Headline.v4_withdraws_headline
