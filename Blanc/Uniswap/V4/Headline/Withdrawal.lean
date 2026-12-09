import Blanc.Uniswap.V4.Withdrawal
import Blanc.Uniswap.V4.Headline.SolvencyByRules

/-!
# Uniswap v4 withdrawal by a liquidity provider: restated (a draft for the user's review)

The statement this restates is the withdrawal draft `Blanc.V4.v4_withdraws_tx`
(`Blanc/Uniswap/V4/Withdrawal.lean`), which was never frozen and is not proved. Nothing here is
frozen, and the statement in section 7 is a **statement only**.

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
to a withdrawal sent now (Plans `reports/situated-reasoner-test-20261206.md`, which replaces
principle 14). Each premise's comment says how such a reader settles it:

* **read**: from the chain as it stands, at a past block's end;
* **chosen**: fixed by the provider's own choice of inputs;
* **conduct**: what named parties do in the blocks after the reading, up to the withdrawal and
  inside it;
* **the token**: how a currency's code behaves, to be settled by a theorem about that token;
* **virtually certain**, with the argument.

## How the statement is cut into units (2026-12-07)

The statement has eight parts, and every definition it reaches in this file has at most nine
parts, each a unit with a one-sentence meaning (the public statement form of
`goals/curve-3pool-flagship-v1.md` §2a in Plans). The units follow who settles them:

* `ReadAtBlockEnds`: what is read (the contracts in place, the position as held, its pool);
* `Sends`: what the provider chooses and sends (the ask, the transaction, its gas);
* `LeftAloneThroughout`: the conduct asked, before the withdrawal and inside it;
* `CurrenciesBehave`: per currency, `TokenBehaves` or `EtherBehaves` (the ether in existence,
  and `RecipientTakesEther`);
* `WithdrawalSlotsApart`: the hash premise;
* `Withdrawn`: the outcome.

`Holding` is what the owner reads of the position and `Ask` what the provider chooses. Each
unit's comment numbers its parts and says how each is settled. The regrouping changes no content,
with one exception that can only strengthen it: the run of the transaction's top-level call is
named by `IsRun`, and the statement speaks of every such run.

## The ether payment, for a recipient without code (2026-12-07, user's decision)

The payment of ether to the recipient was the one premise a reader at a block's end could not
settle. For a recipient that is a plain account it is now settled by a read and conduct
(`PlainRecipient`): at the end of the block read it has no code and has sent a transaction; it is
not a precompile; and no delegation signed by it is included before the withdrawal. The proof
owes that such an account still has no code when the payment reaches it, and that a payment to an
account without code succeeds. A recipient with code stays covered as before, by a premise about
that code (`EtherPaysOut`), as the second case of `RecipientTakesEther`.

`TokenBehaves` is now about one rule book, a recipient and a gas, so that a token's
theorem can conclude it as it stands (`Headline/TokenTheorems.lean`); which rule book
serves which side is said in `CurrenciesBehave`.

## What is asked inside the transaction is read from what it tried (2026-12-10)

Two defects found while the integrity statements were drafted, both fixed here on the user's word
of the same day.

* **The premises about the transaction were read from what it kept.** `rootDid` lists what a
  call's code did only when the call succeeded. For a token that reverts on the manager's
  `transfer` the withdrawal fails, nothing is listed, every premise about the transaction held
  with nothing to be about, and the conclusion was false. The premises now read what the
  transaction tried (`attempt`): what the two contracts' code did, kept or not. Nothing new is
  asked of a token: `TokenPaysOut` already said each `transfer` succeeds. The token's rules inside
  the transaction are now asked call by call (`KeepsRules`, part 3).
* **A caller at the zero address was not covered.** The position manager lets it act on any
  position with no approved address. `NoCallFromZeroThroughout` is the new premise.

## Names, types and the shape of the conclusion (2026-12-09, user's decisions)

* **The conclusion is one existential**: there is an execution of the transaction's call such
  that, if the premises about it hold, the withdrawal is made. Before, it said "there is a
  run" and "for every run"; the two agree, since a transaction's call has one execution.
* **Each argument of the statement has a comment** saying what it stands for.
* **The arguments have names that say what they are**: `freshAt` and `readAt` for the two blocks
  (were `k`, `m`), `held` and `ask` (were `P`, `A`), `landing` for the block in progress (was `h`),
  `admitted` (was `adm`), `execution` (was `root`), `books` (was `R`), `gasFigure` (was `G`). The
  units use the same names.
* **Two types are named for what they are**: `RuleBooks`, a rule book for each of the pool's two
  currencies (was a function from `Fin 2`), and `BlockInProgress` (was `Ahead`).

## The call depth is no longer chosen (2026-12-09, user's decision)

`Ask` had a field for the call depth the provider undertakes to give each paying call, and `Sends`
asked that it fit in a transaction's 1024 levels. That came from the call form, where a
withdrawal could be made at any depth. A transaction always leaves a paying call 1019 levels or
more, so the field decided nothing. It is gone; what is asked of a token or a recipient is asked
on condition of that fixed depth (`payDepth`).

## What changed when the derivation was written out (2026-12-07)

Writing the reasoner's derivation line by line (Plans
`reports/v4-withdrawal-situated-test-20261207.md`) showed three places where the statement still
read the world at the moment, or asked of a token what only a proof about the two contracts could
show. All three are fixed here:

* **What is asked of a token's payment is conditional on the call being the manager's
  `transfer(recipient, amount)`** (`TransferAnswers`), and likewise for ether
  (`EtherPaymentAnswers`). Before, it was asked of every call a take made to the currency,
  whatever its calldata, with the amount read from the calldata's second word. That is true of
  the calls the manager makes, but a theorem about a token cannot know what the manager sends, so
  it could not deliver the premise.
* **Which currency is on each side is taken from the pool as read** (`currencyOf P.pool i`), in
  what is asked of the payments and in the conclusion's "paid as owed". Before, both read the
  position's currency in the world where the transaction starts, which the reader cannot see. The
  amounts owed are still computed where the removal starts.
* The premise is asked of every such payment among the calls the two contracts made, not only
  those inside a take. In a withdrawal there are no others, and a token's theorem gives it for
  all alike.

## What changed for the test (2026-12-07)

The previous version (`179092033`) asked, in the world where the transaction starts, that the
sender may act on the token, that the token holds liquidity, that the amount is within it, that a
subscriber is callable, and that what is owed is below `2^127`. A reader cannot see that world,
and the step from what they can read to it was argued in comments only. Now:

* **The owner's side is read at a past block's end** (`HeldAtBlockEnd`), as the position's pool
  already was, and **one conduct premise** (`LeftAlone`) covers the blocks from there to the
  withdrawal: no call to the position manager by an account that may act on the position changes
  its owner, lowers its liquidity, or gives or takes its subscriber. That nobody else can do those
  things is owed by the proof. An account that gains approval in between, through the owner or
  through a permit the owner signed, is an account that may act on the position from then on, so
  its calls are covered.
* **The sender is the position's owner.** A sender who is only approved can lose that approval to
  a permit the owner signed earlier and anyone carries; covering it takes a further premise (the
  sender's approval is not changed), which is left for later.
* **A position with a subscriber is covered by a bundled request**: `multicall` of `unsubscribe`
  and the removal call, in one transaction. The subscriber is told of its removal with a fixed
  allowance of gas and its failure is ignored, so nothing is asked of its code; the premises on
  the subscriber's code and its notice are gone. Because that code runs before the removal:
  * the recipient is paid what the position is owed **where the removal starts** (the start of
    the position manager's one call of the manager's `modifyLiquidity`), not where the
    transaction starts;
  * the conduct premise also covers what outside code does inside the transaction;
  * the bound on the manager's holding of each token is stated where the removal starts.
* **The request is written from the pool's key** (`requestFor`), not read at the moment.
* **The `2^127` limit is no longer a premise on what is owed.** It is replaced by bounds on how
  much of each currency there is; that what is owed is then below the limit is owed by the proof,
  from the solvency headlines.

## What changed in the version before (`179092033`), in that version's names

* **The transaction form is the headline, and the call form is gone.** The call form's moments
  were worlds observed in the history: a block's end, or the start of a call that succeeded. A
  provider's own withdrawal is sent in a world that is observed only through that withdrawal, so
  for it the premise contained "the withdrawal succeeded". Those moments also leave out the world
  where a transaction in a block in progress starts, so the call form was not the step the
  transaction form needs; the proof chooses its own call-level step. A withdrawal sent by a
  contract (a Safe, a vault) is not covered; a form for calls made by the provider's own code
  could be added later.
* **The token's pool is read at a past block's end** (`InPoolAtBlockEnd`), and the hook and
  currency premises are about that pool's key (`currencyOf K`), so they are settled before the
  moment. That a token's pool never changes afterwards is owed by the proof.
* **What is asked of outside code is split by who answers it**: the tokens' payments, the ether
  payments to the recipient, and the subscriber's notice (`PaymentsAnswer`, `NoticeAnswered`).
* **A parsing error is fixed.** The previous versions read `∃ root, Lp.root f = some root ∧ P → Q`
  (and `∃ prep f root, … ∧ f.topLevelExecution? = some root ∧ P → Q`), which Lean parses as
  `∃ root, (Lp.root f = some root ∧ P) → Q`: any other `root` makes it true, so those versions
  were trivially true. The statement now reads
  `(f.topLevelExecution?).isSome ∧ ∀ root, f.topLevelExecution? = some root → P → Q`.
* Kept from the previous version: the position manager's code at a block's end
  (`PosmPlacedAtBlockEnd`); the rules as the token premise (`ObeysRules`, `RulesOver`); the
  slot-distance hash premise for both contracts; the run read as the calls the two contracts made
  (`ownCalls`); the seven conjuncts of the conclusion; Uniswap's names for the token's owner
  (`Lp.owner`, `Lp.ApprovedOrOwner`).

## What is kept from `Withdrawal.lean`

The position manager's vocabulary and the request (`Lp.position`, `Lp.owed`, `Lp.withdrawal`, ...,
read from storage at the moment, with no points); the block in progress and the transaction's
preparation (`BlockInProgress`, `Lp.Prepares`, `Frame.topLevelExecution?`); the gas figure `gasFigure`, a parameter until
the walk of the position manager delivers it. -/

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

/-! ## 1. The token rules

The seven rules, each as its own definition, and their form over any stretch of execution
(`RulesOver`) are the approved by-rules statement's own: see section 3 of
`Headline/SolvencyByRules.lean`. A block is one such stretch (`RulesInBlock`). -/

/-! ## 2. The calls the two contracts made -/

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

/-- **What the transaction's call tried**: everything its code did, with what the manager's and
the position manager's code did listed whether or not it was kept. What outside code did inside a
call is listed when that call succeeded.

A withdrawal that fails keeps nothing, so `rootDid` lists nothing inside it. What is asked of
outside code inside the transaction is asked of the calls listed here, so it is asked also of a
withdrawal that would fail: a token that refuses the payment breaks `TokenPaysOut`. What the
withdrawal did, in the conclusion, is still read from `rootDid`. -/
noncomputable def attempt (execution : TopLevel.Execution) : Item := rootTried Lp.Ours execution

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
/-- **The withdrawal's removals**: the position manager's calls of the manager's `modifyLiquidity`.
-/
noncomputable def removalsIn (run : Item) : List CallMade :=
  (callsAmong (ownCalls [run])).filter fun c => decide (ByPosmToManager selModifyLiquidity c.call)

/-! ## 3. The outcome -/

/-- **Currency `i` of pool `K`**: `currency0` on side 0, `currency1` on side 1. -/
def currencyOf (K : PoolKey) (i : Fin 2) : Address :=
  if i = 0 then K.currency0 else K.currency1

/-- A position's currency on side `i` is that of its pool. -/
theorem currency_eq_currencyOf (w : World) (t : U256) (i : Fin 2) :
    Lp.currency w t i = currencyOf (Lp.poolKey w t) i :=
  rfl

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

/-- The rule book for side `i`. -/
def RuleBooks.forSide (books : RuleBooks) (i : Fin 2) : RuleBook :=
  if i = 0 then books.forCurrency0 else books.forCurrency1

/-- **The payment on side `i`** of a position of pool `K`: of what the position is owed there at
world `w`, in the pool's currency on that side. -/
def Pays (books : RuleBooks) (K : PoolKey) (w : World) (t : U256) (x : Nat) (r : Address)
    (i : Fin 2) (c : CallMade) : Prop :=
  if currencyOf K i = 0 then PaysEther c r (Lp.owed w t x i)
  else PaysToken (books.forSide i) c r (Lp.owed w t x i)

/-! ## 4. What is asked of outside code

Each is asked on condition that the call is the manager's payment to the recipient, so it is a
statement about the token's (or the recipient's) code alone, whatever the two contracts do. -/

/-- **A call returns within `gas`, the manager's books untouched**: it succeeded, with output
`out` in world `w'`, having used at most `gas`, and every delta in the manager is as it was. -/
def ReturnsWithin (c : CallMade) (gas : Nat) (out : Bytes) (w' : World) : Prop :=
  (∃ gl sg sub tr, c.call.result = .ok (.success out gl sg w' sub tr) ∧
      c.call.message.gas ≤ gl + gas) ∧
    ∀ a cur, delta w' a cur = delta c.call.start a cur

/-- **The call depth a payment is given**: where the manager pays, at least 1019 of a
transaction's 1024 call levels are left. The position manager, the manager's `unlock`, the
callback and the manager's `take` use four, and the bundle one more. That a paying call has this
much is for the proof; what is asked of a token or a recipient is asked on condition of it. -/
def payDepth : Nat := 1019

/-- **A token's `transfer` to `r` answers as asked** (on condition): if the call is the manager's
`transfer(r, amount)` to the token, is given at least `gas` gas and the depth a payment is given,
and finds the manager holding at least the amount, then it returns within `gas`, the manager's
books untouched, with a reply the manager accepts, and the recipient is credited exactly the
amount across it. -/
def TransferAnswers (B : RuleBook) (r : Address) (gas : Nat) (c : CallMade) : Prop :=
  ∀ amount, IsManagerCall (.transfer B.token.addr r amount) c.call →
    gas ≤ c.call.message.gas → payDepth ≤ c.call.message.context.depthLeft →
    amount.toNat ≤ B.token.balance c.call.start manager →
    ∃ out w', ReturnsWithin c gas out w' ∧ Lp.Accepted out ∧
      B.token.balance w' r = B.token.balance c.call.start r + amount.toNat

/-- **A payment of ether to `r` answers as asked** (on condition): if the call is the manager's
plain payment of ether to `r`, is given at least `gas` gas and the depth a payment is given, and
is not static, then it returns within `gas`, the manager's books untouched. -/
def EtherPaymentAnswers (r : Address) (gas : Nat) (c : CallMade) : Prop :=
  ∀ amount, IsManagerCall (.payEther r amount) c.call →
    gas ≤ c.call.message.gas → payDepth ≤ c.call.message.context.depthLeft →
    c.call.message.context.isStatic = false →
    ∃ out w', ReturnsWithin c gas out w'

/-- **The token pays out in the run**: every `transfer` to the recipient among the calls the two
contracts made answers as asked (`TransferAnswers`). Nothing is asked of any other call. The
statement reads the calls from what the transaction tried (`attempt`), so a `transfer` that
reverts breaks this. -/
def TokenPaysOut (B : RuleBook) (r : Address) (gas : Nat) (run : Item) : Prop :=
  ∀ c ∈ callsAmong (ownCalls [run]), TransferAnswers B r gas c

/-- **The recipient takes ether in the run**: every payment of ether to the recipient among the
calls the two contracts made answers as asked (`EtherPaymentAnswers`). Nothing is asked of any
other call. The statement reads the calls from what the transaction tried (`attempt`). -/
def EtherPaysOut (r : Address) (gas : Nat) (run : Item) : Prop :=
  ∀ c ∈ callsAmong (ownCalls [run]), EtherPaymentAnswers r gas c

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

/-- **Storage slots kept apart**, for an account with `plain` plain slots: any two different
preimages hash more than 8 slots apart, and every hash is clear of the plain slots and at least 8
slots from the end of the slot space. -/
def SlotsApart (plain : Nat) (preimages : List Bytes) : Prop :=
  (∀ x ∈ preimages, ∀ y ∈ preimages, x ≠ y → 8 < slotDistance (keccakN x) (keccakN y)) ∧
    ∀ x ∈ preimages, plain + 1 ≤ keccakN x ∧ keccakN x + 8 ≤ 2 ^ 256

/-- **The hash premise of a withdrawal**: for the manager and for the position manager, what it
hashed in the history and in `run`, the words the withdrawal reads in it, and its constants are
kept apart. -/
def WithdrawalSlotsApart (hist : History) (w : World) (t : U256) (a : Address) (run : List Item) :
    Prop :=
  let position := Lp.position w t
  let managerWords := (listedPre (Lp.currency w t 0) ∅ {position} ∪
    listedPre (Lp.currency w t 1) ∅ {position}).toList
  SlotsApart plainSlots
      ((hist.runs.flatMap fun r => hashedBy manager (blockDid r)) ++ hashedBy manager run ++
        managerWords ++ constantPres) ∧
    SlotsApart Posm.plainSlots
      ((hist.runs.flatMap fun r => hashedBy Posm.addr (blockDid r)) ++ hashedBy Posm.addr run ++
        Posm.listedPre w t a ++ [asciiBytes "LockedBy"])

/-! ## 6. What is read at past blocks' ends -/

/-- **The position manager is in place at the end of block `j`**: its code there is the certified
runtime. An account proof of it against the block's state root shows it (its code hash). -/
def PosmPlacedAtBlockEnd (hist : History) (j : Nat) : Prop :=
  ∃ inHist : j < hist.runs.length, hist.runs[j].post.state.getCode Posm.addr = Posm.code

/-- **The two contracts are in place.** How it is settled: read, once each, by an account proof at
a block's end (done for blocks 21,688,329 and 21,689,089; Plans
`evidence/blanc-uniswap-line-v1/account-proof-20261203/`).

1. At the end of block `freshAt` the manager is fresh: its code is the certified runtime and every
   storage slot but its owner's is zero.
2. At the end of some block the position manager's code is the certified runtime. -/
def ContractsInPlace (hist : History) (freshAt : Nat) : Prop :=
  FreshAtBlockEnd hist freshAt ∧ ∃ j, PosmPlacedAtBlockEnd hist j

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
`getPositionLiquidity(t)`, `subscriber(t)`). -/
def HeldAs (w : World) (held : Holding) : Prop :=
  held.owner ≠ 0 ∧ Lp.owner w held.t = held.owner ∧ Lp.poolKey w held.t = held.pool ∧
    Lp.liquidity w held.t = held.liquidity ∧ Lp.hasSubscriber w held.t = held.subscribed

/-- **At the end of block `readAt` the position is held as `held` says.** Anyone can read it there
and check the reading by account proofs of the two contracts' storage against the block's state
root. -/
def HeldAtBlockEnd (hist : History) (readAt : Nat) (held : Holding) : Prop :=
  ∃ inHist : readAt < hist.runs.length, HeldAs (stateWorld hist.runs[readAt].post.state) held

/-- **A pool the statement covers**: its hook has no callback at removal time (bits 8 and 9 of
its address are clear; a hook with one can refuse a removal), and neither of its currencies is
one of the two contracts. -/
def PoolCovered (K : PoolKey) : Prop :=
  Lp.NoRemovalHook K ∧ ∀ i, currencyOf K i ≠ manager ∧ currencyOf K i ≠ Posm.addr

/-- **What is read at past blocks' ends.** How each part is settled: read.

1. At the end of block `freshAt` the manager is fresh: its code is the certified runtime and every
   storage slot but its owner's is zero. Read once, by an account proof at the end of the block
   it was deployed in; done for block 21,688,329 (Plans
   `evidence/blanc-uniswap-line-v1/account-proof-20261203/`).
2. At the end of some block the position manager's code is the certified runtime. Read once, by
   an account proof of its code hash; done for block 21,689,089 (same evidence).
3. At the end of block `readAt`, the latest block the provider has seen, the position is held as
   `held` says.
4. It holds liquidity.
5. Its pool is one the statement covers. -/
def ReadAtBlockEnds (hist : History) (freshAt readAt : Nat) (held : Holding) : Prop :=
  FreshAtBlockEnd hist freshAt ∧ (∃ j, PosmPlacedAtBlockEnd hist j) ∧
    HeldAtBlockEnd hist readAt held ∧
    0 < held.liquidity ∧ PoolCovered held.pool

/-! ## 7. The request and the transaction -/

/-- **What the provider chooses.** -/
structure Ask where
  /-- The amount of liquidity to withdraw. -/
  amount : Nat
  /-- Who is paid. -/
  recipient : Address
  /-- The gas the provider undertakes to give the paying call on each side. -/
  gas : Fin 2 → Nat

/-- **The removal call** for a position of pool `K`, an amount and a recipient: `modifyLiquidities`
with a decrease of `x` (minima zero) and a take of the pool's pair to `r`, with the largest
deadline there is. -/
def removalCall (K : PoolKey) (t : U256) (x : Nat) (r : Address) : Bytes :=
  (wordOf selModifyLiquidities).drop 28 ++ wordOf 64 ++ wordOf (2 ^ 256 - 1) ++
    Lp.abiBytes (Lp.unlockData t x K.currency0 K.currency1 r)

/-- It is the request of `Withdrawal.lean`, read at any world in which the position is in `K`. -/
theorem withdrawal_eq_removalCall (w : World) (t : U256) (x : Nat) (r : Address) :
    Lp.withdrawal w t x r = removalCall (Lp.poolKey w t) t x r :=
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

/-- **The withdrawal request** for a position, an amount and a recipient: the removal call; for a
position with a subscriber, the unsubscribe call and then the removal call, bundled. -/
def requestFor (held : Holding) (x : Nat) (r : Address) : Bytes :=
  if held.subscribed then bundle (unsubscribeCall held.t) (removalCall held.pool held.t x r)
  else removalCall held.pool held.t x r

/-- **The block in progress admits `tx` as its next transaction**, as `adm`: its signature, nonce,
fee and gas are good there. -/
def AdmittedNext {hist : History} (landing : BlockInProgress hist) (tx : Jaune.Transaction)
    (admitted : Transaction.Admitted) : Prop :=
  Transaction.admit landing.block landing.state landing.txs.final.toBlockOutput tx
    landing.earlier.length = .ok admitted

/-- **The transaction's gas, less its intrinsic cost, covers the gas figure**: the figure for a
position with a subscriber, which includes the subscriber's allowance, or for one without. -/
def CoversGas (gasFigure : Lp.GasFigure) {hist : History} (landing : BlockInProgress hist)
    (tx : Jaune.Transaction)
    (admitted : Transaction.Admitted) (subscribed : Bool) (g : Fin 2 → Nat) : Prop :=
  gasFigure landing.block.fork subscribed g 0 ≤
    (allocateEvmGas landing.block.rules tx.gasLimit admitted.intrinsicGas).executionGas

/-- **The owner sends the withdrawal as the block's next transaction.** How each part is settled:
chosen, except part 3.

1. The amount is at most the liquidity read.
2. The recipient is neither contract, nor `1` or `2` (which the position manager reads as "the
   caller" and "the position manager itself").
3. The block admits the transaction. Conduct, of the provider, who signs and sends it, and of
   whoever builds the block. (Whether builders include it at all is outside the EVM; the headline
   speaks of it once it is included.)
4. Its sender is the owner.
5. It is a fee-market (EIP-1559) transaction, what wallets send by default.
6. It is sent to the position manager, with no value and the withdrawal request as its data.
7. Its gas covers the gas figure (the figure for the costliest listed fork covers whichever fork
   the block is under). -/
def Sends (gasFigure : Lp.GasFigure) {hist : History} (landing : BlockInProgress hist)
    (tx : Jaune.Transaction)
    (admitted : Transaction.Admitted) (held : Holding) (ask : Ask) : Prop :=
  ask.amount ≤ held.liquidity ∧ Lp.Admits ask.recipient ∧ AdmittedNext landing tx admitted ∧
    admitted.sender = held.owner ∧
    Lp.FeeMarket tx ∧ Lp.Carries tx (requestFor held ask.amount ask.recipient) ∧
    CoversGas gasFigure landing tx admitted held.subscribed ask.gas

/-- **`execution` is the run of the transaction's top-level call**: the transaction is prepared (its
nonce and fee taken), and its call enters code and runs as `execution`. -/
def IsRun {hist : History} (landing : BlockInProgress hist) (tx : Jaune.Transaction)
    (admitted : Transaction.Admitted)
    (execution : TopLevel.Execution) : Prop :=
  ∃ prep f, Lp.Prepares landing.block landing.state tx admitted prep f ∧
    f.topLevelExecution? = some execution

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

/-- **No call reaches the position manager from the zero address**, in what code did. The position
manager's own check lets a caller at the zero address act on any position with no approved
address, because "no approved address" is stored as zero. -/
def NoCallFromZero (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    Lp.RunsPosm made.message.context → sentBy made ≠ 0

/-- **What a block in progress has done so far**: the top-level calls of its pre-execution calls
and its earlier transactions, in order. -/
def didSoFar {hist : History} (landing : BlockInProgress hist) : List Item :=
  (landing.pre.executions ++ landing.txs.executions).map rootDid

/-- **Nobody who may act on position `t` touches it, from the reading to the withdrawal and
inside it.** How it is settled: conduct, of the owner, the accounts the owner approved, and any
account approved through a permit the owner signed. An owner who has approved no one and signed
no permit makes it true alone, by sending nothing else that touches the position.

1. In every block after `readAt`.
2. In the withdrawal's own block, before it.
3. Inside the withdrawal, in whatever outside code called by the two contracts does (the
   subscriber being told of its removal, a token, the recipient). -/
def LeftAloneThroughout (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (t : U256) :
    Prop :=
  (∀ blk ∈ hist.runs.drop (readAt + 1), LeftAlone t (blockDid blk)) ∧
    LeftAlone t (didSoFar landing) ∧
    ∀ c ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c.call.message.context →
      LeftAlone t c.inside

/-- **No call reaches the position manager from the zero address, from the reading to the
withdrawal and inside it.** How it is settled: virtually certain. Nobody holds a key for the zero
address (a chance of `2^-160` per key), and no code is there to call from it.

1. In every block after `readAt`.
2. In the withdrawal's own block, before it, and in what the withdrawal tried. -/
def NoCallFromZeroThroughout (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) : Prop :=
  (∀ blk ∈ hist.runs.drop (readAt + 1), NoCallFromZero (blockDid blk)) ∧
    NoCallFromZero (didSoFar landing ++ [attempt execution])

/-! ## 9. What is asked of the pool's currencies -/

/-- **A token keeps the seven rules up to and through the withdrawal.**

1. Over the history: none of the manager's allowances is set at the end of block `freshAt`, and
   every later block keeps rules 2 to 7.
2. Over what the block in progress has done so far.
3. In the withdrawal: over each call the two contracts make to outside code in what it tried, from
   the world the call starts in to the world its caller resumes in.

Part 3 is call by call, not over the whole transaction, because a transaction that fails is undone
as a whole: the balances go back, which no rule about a token's code speaks of. -/
def KeepsRules (B : RuleBook) (hist : History) (freshAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) : Prop :=
  ObeysRules B hist freshAt (hist.runs.length - 1) ∧
    RulesOver B (stateWorld hist.now.state) (didSoFar landing) landing.world ∧
    ∀ c ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c.call.message.context →
      RulesOver B c.call.start [.call c.call c.inside c.after] c.after

/-- **Where the removal starts, the manager holds less than `2^127` base units of the token.**
`2^127` is the limit of the manager's signed 128-bit amounts: a removal owed more than that
reverts. The manager owes no more than it holds, by the solvency headlines, so below the limit
nothing owed reaches it; the proof shows this. -/
def BelowLimit (B : RuleBook) (execution : TopLevel.Execution) : Prop :=
  ∀ c ∈ removalsIn (attempt execution), B.token.balance c.call.start manager < 2 ^ 127

/-- **A token behaves**, for a recipient and the gas allowed its payment. How it is
settled: the token, by a theorem about its bytecode: outright for a token whose code no one can
change or stop (WETH); for USDC, given what its controller does (keeps the installed code, does
not pause the token or blacklist the manager or the recipient, keeps the supply below `2^127`). A
token that takes a fee on transfer fails part 3 and is outside the statement.

1. It keeps the seven rules up to and through the withdrawal.
2. Where the removal starts, the manager holds less than `2^127` of it.
3. It pays out: given the gas, and the manager holding enough, each `transfer` the
   manager sends it for the recipient succeeds with a reply the manager accepts, credits the
   recipient exactly the amount, and leaves the manager's books as it found them.

All three are about the token's code alone: none mentions the position, the pool's state, or what
the two contracts do. -/
def TokenBehaves (B : RuleBook) (hist : History) (freshAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution)
    (r : Address) (gas : Nat) : Prop :=
  KeepsRules B hist freshAt landing execution ∧ BelowLimit B execution ∧
    TokenPaysOut B r gas (attempt execution)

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

/-- **The recipient takes ether** on side `i`: it is a plain account and stays one
(`PlainRecipient`: read and conduct, nothing asked of any code); or it has code, and that code
takes each payment of ether the manager sends it, given the gas of the ask
(`EtherPaysOut`: to be settled by a theorem about that code). -/
def RecipientTakesEther (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (ask : Ask)
    (i : Fin 2) : Prop :=
  PlainRecipient hist readAt landing ask.recipient ∨
    EtherPaysOut ask.recipient (ask.gas i) (attempt execution)

/-- **Ether, as the currency on side `i`, behaves**: the ether in existence fits (virtually
certain), and the recipient takes ether (read and conduct for a plain account). -/
def EtherBehaves (hist : History) (freshAt readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (ask : Ask)
    (i : Fin 2) : Prop :=
  EtherFits hist freshAt landing ∧ RecipientTakesEther hist readAt landing execution ask i

/-- **Each currency of the pool behaves**: ether as ether (`EtherBehaves`); a token as a token,
under the rule book given for its side (`TokenBehaves`). -/
def CurrenciesBehave (books : RuleBooks) (hist : History) (freshAt readAt : Nat)
    (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (held : Holding) (ask : Ask) : Prop :=
  ∀ i, if currencyOf held.pool i = 0 then EtherBehaves hist freshAt readAt landing execution ask i
    else (books.forSide i).token.addr = currencyOf held.pool i ∧
      TokenBehaves (books.forSide i) hist freshAt landing execution ask.recipient (ask.gas i)

/-! ## 10. The outcome -/

/-- **The transaction runs, and `execution` is its top-level call's run.** -/
def Ran {hist : History} (landing : BlockInProgress hist) (tx : Jaune.Transaction)
    (execution : TopLevel.Execution) : Prop :=
  ∃ run bout,
    Transaction.run landing.block landing.state landing.txs.final.toBlockOutput tx
      landing.earlier.length = .ok (run, bout) ∧
      run.messageResult.execution? = some execution

/-- **The call returns successfully to world `w'`, with both contracts at rest**: the manager is
locked again, and no request of the position manager is in progress. -/
def ReturnsTo (execution : TopLevel.Execution) (w' : World) : Prop :=
  Lp.returned? execution = some w' ∧ Locked w' ∧ Lp.NoRequest w'

/-- **The recipient is paid exactly what the position is owed for the amount at world `w`**, once
on each side on which something is owed, side 0 first, in the currencies of the pool as read: in
ether by a call carrying the value; in a token by a `transfer` that succeeded with a reply the
manager accepts and across which the recipient's balance rose by exactly the amount. -/
def PaidAsOwedAt (books : RuleBooks) (held : Holding) (ask : Ask) (w : World)
    (execution : TopLevel.Execution) : Prop :=
  List.Forall₂ (Pays books held.pool w held.t ask.amount ask.recipient)
    (Lp.owedSides w held.t ask.amount)
    (paymentsIn (rootDid execution))

/-- **The fees owed to the position count afresh from the removal**: it left the position's fee
snapshot at the growth inside its range on each side. -/
def FeesCountAfresh (removal : CallMade) (t : U256) : Prop :=
  let p := Lp.position removal.call.start t
  ∀ i, positionLast removal.after p i = feeGrowthInsideAt removal.after p.key i p.lo p.hi

/-- **The withdrawal is made.**

1. The transaction runs, and `execution` is its top-level call's run.
2. The call returns successfully, with both contracts at rest.
3. The position manager called the manager's `modifyLiquidity` exactly once: the removal. The
   world that call starts in is where the removal starts.
4. The recipient is paid exactly what the position is owed for the amount where the removal
   starts.
5. If liquidity remains, the fees owed to the position count afresh from the removal (those
   before were paid in 4).
6. When the call returns, the position's liquidity is lower by exactly the amount than where the
   removal starts.
7. And it has no subscriber. -/
def Withdrawn (books : RuleBooks) (held : Holding) (ask : Ask) {hist : History}
    (landing : BlockInProgress hist)
    (tx : Jaune.Transaction) (execution : TopLevel.Execution) : Prop :=
  Ran landing tx execution ∧ ∃ w' removal, ReturnsTo execution w' ∧
    removalsIn (rootDid execution) = [removal] ∧
    PaidAsOwedAt books held ask removal.call.start execution ∧
    (ask.amount < Lp.liquidity removal.call.start held.t → FeesCountAfresh removal held.t) ∧
    Lp.liquidity w' held.t = Lp.liquidity removal.call.start held.t - ask.amount ∧
    Lp.hasSubscriber w' held.t = false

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
2. `ReadAtBlockEnds`: what is read. Read.
3. `Sends`: the owner sends the withdrawal as the next transaction of a block in progress `landing`.
   Chosen; that it is included is conduct, of the provider and of whoever builds the block.
4. Then there is an `execution` of the transaction's top-level call (`IsRun`): everything that
   call did, from start to finish. The four parts that follow are about what happens in it, read
   from what it tried (`attempt`), so they are asked also of a withdrawal that would fail.
5. `LeftAloneThroughout`: nobody who may act on the position touches it. Conduct.
6. `NoCallFromZeroThroughout`: no call reaches the position manager from the zero address.
   Virtually certain.
7. `CurrenciesBehave`: each currency of the pool behaves. The token, for a token; for ether,
   virtually certain and, for a recipient that is a plain account, read and conduct.
8. `WithdrawalSlotsApart`: for each of the two contracts, what it hashed in the history, in the
   block so far and in the transaction, the storage words the withdrawal reads, and its constants
   are more than 8 slots apart, clear of its plain slots, and clear of the top of the slot space.
   Virtually certain: taking Keccak-256 as random, with even `2^60` hashes the chance is below
   `2^-132`; making it happen on purpose is a near-collision, about `2^126` hash computations.
9. `Withdrawn`: the withdrawal is made.

So it succeeds unless: a call reaches the position manager from the zero address; an account that may act on the position touches it first or inside the
withdrawal; a token breaks the rules, does not pay out, or exists in such quantity that the
manager holds `2^127` of it; the recipient of ether has code that refuses it, or delegates to
code before the withdrawal lands; the transaction
carries less gas than the figure `gasFigure`; two hashes land within 8 slots of each other; or the
chain has moved to a fork not on the list.

Left out from the start: pools whose hook can refuse a removal; senders who are approved for the
position but do not own it.

What is owed is computed at the pool's price when the removal starts, and the request sets no
minimum amounts: trades that land before the withdrawal, and any the subscriber makes when it is
told, change how the payment is split between the two currencies.

**Statement only**: `gasFigure` is a parameter until the walk of the position manager delivers the
gas figure. -/
def v4_withdraws_headline (gasFigure : Lp.GasFigure) : Prop :=
  ∀ -- The chain so far, with whatever blocks come before the one the withdrawal lands in.
    (hist : History)
    -- Two blocks of it: the one at whose end the manager is read fresh, and the one at whose end
    -- the provider reads the position (the latest she has seen).
    (freshAt readAt : Nat)
    -- What she read of the position there, and what she asks for.
    (held : Holding) (ask : Ask)
    -- The block the withdrawal lands in, as far as it has run when the withdrawal's turn comes.
    (landing : BlockInProgress hist)
    -- Her transaction, and what the block's admission of it records (its sender, its gas).
    (tx : Jaune.Transaction) (admitted : Transaction.Admitted),
    UnderManagerForks hist → ReadAtBlockEnds hist freshAt readAt held →
    Sends gasFigure landing tx admitted held ask →
    -- The execution of the transaction's call: everything it did, from start to finish.
    ∃ execution, IsRun landing tx admitted execution ∧
      -- For any rule books for the pool's two currencies:
      ∀ books : RuleBooks,
        LeftAloneThroughout hist readAt landing execution held.t →
        NoCallFromZeroThroughout hist readAt landing execution →
        CurrenciesBehave books hist freshAt readAt landing execution held ask →
        WithdrawalSlotsApart hist landing.world held.t held.owner
          (didSoFar landing ++ [attempt execution]) →
        Withdrawn books held ask landing tx execution

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_withdraws_headline
#assurance_surface Blanc.V4.Headline.v4_withdraws_headline

