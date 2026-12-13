import Blanc.Composition.Uniswap.V4.Headline.Withdrawal
import Blanc.Composition.Uniswap.V4.Headline.Integrity

/-!
# Uniswap v4 withdrawal, for a call (a first draft)

`v4_withdraws_in_call_headline`, **statement only**, drafted on 2026-12-10 for the user's review.
It is not approved and not proved. The second review of that day changed it in two places
("What the second review changed", below).

## What it says

Take any call to the position manager that carries the withdrawal request for a position, made by
the position's owner inside a transaction of a block in progress, at a place where no frame of the
manager is in progress. If the position is as read where the call starts, both contracts are at
rest there, and the call is given the gas and the call depth, then the call succeeds: the
recipient is paid exactly what the position is owed, the position's liquidity is lower by exactly
the amount, and the fees owed count afresh.

## Who relies on it

It is an enabling result, shown because one result of the goal would use it: the withdrawal
through `ALMProxy` (`Headline/WithdrawalVia.lean`), whose premises inside the proxy's call are this
statement's, read for each call the proxy makes to the position manager. The transaction statement
(`v4_withdraws_headline`, `Headline/WithdrawalTx.lean`) is proved without it
(`Proof/WithdrawalHeadline.lean` does not import this file); for the transaction's own call the
two read the same hash list (`callHashed_ownCall`), but no stated lemma derives this statement's
premises from the transaction statement's. A withdrawal through a Safe is parked by the user's
decision of 2026-12-11 (goal `blanc-uniswap-v4-safe-holder-v1`). A reader at the end of a block cannot settle its premises
about the world where the call starts. They are for a theorem about the caller, and each is
labelled so.

## What it shares with the transaction statement, and how it differs

What is asked of each currency (`CurrenciesBehave`), the minima (`MinimaMet`) and the outcome
(`WithdrawnIn`) are the transaction statement's own definitions, in `Headline/Withdrawal.lean`.
The rest is the transaction statement's premises read over the call, built from the same parts:

* the conduct inside the call (`KeptAsReadInside`) is its `KeptAsReadThroughout` read over what
  outside code does inside the call, from `KeptBy` and `NoPermitAccepted`
  (`Headline/Integrity.lean`), for the world the call starts in;
* no call from the zero address (`NoCallFromZero`) is the part of its `CertainThroughout` that
  falls inside the call;
* the hash premises (in `CertainInside`) are `WithdrawalSlotsApart` for the position, and its
  `CallersApartThroughout` read over the call's inside (`CallersApartInside`, from
  `CallersSlotsApartIn`), both over the history and the call's hash list (`callHashed`): the block
  so far, what the transaction did before the call, and what the call tried. For the transaction's
  own call that list is the transaction statement's (`callHashed_ownCall`); for a nested call it
  also holds what the frames around the call had done before it;
* for a subscribed position the deployment order and the zero-address conditions extend
  the history argument for the subscriber word up to the start of the call.

This statement supplies them with other things:

* **The call is found in what the transaction tried** (`callsTried`), kept or not, together with
  what code had done before it (`CallTried.before`). The transaction statement supplies the
  transaction's own call.
* **The position is read where the call starts** (`ReadyAt`), not at a past block's end. How the
  reading at a block's end reaches that world is the caller's part: for a transaction's own call,
  the conduct premise of the transaction statement.
* **The call depth is chosen** (`depth`). A call made by a contract has fewer levels left than a
  transaction's own, so what is asked of a token or a recipient is asked at the depth the caller
  undertakes to leave.
* **A recipient of ether that is a plain account is one where the call starts** (`PlainAt`), not at
  a past block's end.
* **The request's deadline is chosen** (`deadline`, `NotPast`). A provider who sends a transaction
  names the largest deadline there is; a contract that calls names its own, often the timestamp of
  the block it runs in, as the controller of `ALMProxy` does.

## What it does not say

That the transaction keeps the withdrawal. A caller that reverts after the call undoes it.

## What the second review changed (2026-12-10)

* **The caller is the position's owner** (`ReadyAt`, part 3). The draft took any account that may
  act on the position, and was false for one that is approved but does not own it. For a position
  with a subscriber the request first removes the subscriber, and the position manager tells the
  subscriber. While it is told, the owner's side can call `approve(0, t)`: that keeps the owner,
  the liquidity and the subscriber flag, so every premise held, and the decrease that follows then
  refused the caller. An owner cannot lose its standing that way, since the conduct asked keeps
  the owner. The two results that use this statement are about owners (a third, through a Safe,
  is parked).
* **No frame of the manager is in progress where the call is made** (`ReadyAt`, part 6). The
  manager is locked in places reached from inside its own code: in a hook that `initialize`
  calls, in a token that `collectProtocolFees` calls or that `sync` reads. A call made from such a
  place is outside the statement. Neither of the two results calls from one.

## What changed on 2026-12-11

* **The subscriber's word.** The deployed `unsubscribe` reverts on a zero word. The earlier
  statement asked for a nonzero word in `ReadyAt`. For subscribed positions the proof now
  derives `SubscriberSetAt` from the history and the steps before the call.

* **The conduct inside the call** (`KeptAsReadInside`; in `TriedAsAsked`, part 1, until the
  unbundling below). The call asked
  `LeftAloneInside`, phrased by what the calls of whoever may act on the position do where each
  starts. It now asks the transaction statement's conduct (`KeptAsReadThroughout`, built from
  `KeptBy` and `NoPermitAccepted`), read over what outside code does inside the call, for the world
  the call starts in. The premise of the owner's side about what it sends gives it by
  `v4_conduct_gives_kept_inside` (`Headline/Conduct.lean`; proved,
  `v4_conduct_gives_kept_inside_proved`, `Proof/ConductGivesKeptInside.lean`), the call-rooted
  form of `v4_conduct_gives_kept_throughout` (goal rule 4.1.17). No call from the zero address
  stays a separate part, as the transaction statement keeps it in `CertainThroughout`.

* **The callers' hash premise** (`CallersApartInside`, now in `CertainInside`). The call
  statement had the position's hash premise only. It now also asks the transaction statement's
  `CallersApartThroughout` over the call's inside: whoever calls the position manager there has its
  operator word for the owner kept apart, so no write lands on the word that would make it an
  operator.

* **One kind per premise** (WSL's review of the holder pass, goal rule 4.1). `TriedAsAsked` held a
  conduct part, a chosen part and a virtually certain part; it is gone. The statement now asks the
  conduct alone (`KeptAsReadInside`, part 5), the minima alone (`MinimaMet`, part 7), and one
  virtually certain premise (`CertainInside`, part 8) that holds the zero-address part with the two
  hash premises, as the transaction statement's `CertainThroughout` holds its zero-address part
  with its hash part. What is read of the chain is one part (`ReadForCall`). The statement has nine
  parts including the conclusion.

* **The hash list** (WSL's review, M2; the master's decision). The hash premises read
  `didSoFar landing ++ [allTried execution]`: everything the transaction tried, also after the call
  and in frames that failed, which a theorem about the caller cannot settle, and which is not the
  transaction statement's list for its own call. They now read `callHashed`
  (`didSoFar landing ++ c.before ++ [c.made.attempt]`), which is that list for the own call.

## A limit

`CallTried.before` lists what the frames still running did one after the other. A call made from
inside a use of one of the pool's own tokens (the token calls out, and that code calls the position
manager) is therefore read as outside any use, and rule 2 may fail of it. Such a call is outside
the statement.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 1. A call tried in a transaction -/

/-- **Everything the transaction's call tried**, kept or not: the call itself, with what its code
did and what the code of every call in it did, whether or not the call succeeded. -/
def allTried (execution : TopLevel.Execution) : Item :=
  let c := topCall execution
  .call c.call c.inside c.after

/-- **The calls tried in a list of items**, each with what had been done before it, given what had
been done before the list (`done`). -/
noncomputable def callsTried : List Item → List Item → List CallTried
  | _, [] => []
  | done, .step before :: rest => callsTried (done ++ [.step before]) rest
  | done, .call made inside after :: rest =>
    ⟨done, ⟨made, inside, after⟩⟩ :: (callsTried done inside ++
      callsTried (done ++ [.call made
        (if succeeded made.result then keeping (fun _ => False) inside else []) after]) rest)

/-- **`c` is a call tried in the block's next transaction.**

1. The block admits `tx` as its next transaction.
2. `execution` is the run of the transaction's top-level call.
3. `c` is one of the calls it tried: the top-level call itself (`ownCall`), or any call made inside
   it. -/
def TriedInNext {hist : History} (landing : BlockInProgress hist) (tx : Jaune.Transaction)
    (admitted : Transaction.Admitted) (execution : TopLevel.Execution) (c : CallTried) : Prop :=
  AdmittedNext landing tx admitted ∧ IsRunAs landing tx admitted execution ∧
    c ∈ ownCall execution :: callsTried [] (tried execution.run)

/-- **No frame of account `a` is in progress where the call is made**: every instruction that a
call still running had executed when the call was made ran as another account.

`c.before` lists, one after the other, what the calls still running had done. Its own items that
are instructions are theirs: what a call that had returned did is listed inside that call's item.
Each call still running had executed at least the instruction that made the next one. So this
says that none of them runs as `a`. It holds of a transaction's own call, before which nothing was
done. -/
def NoFrameInProgress (a : Address) (c : CallTried) : Prop :=
  ∀ b, Item.step b ∈ c.before → RunsAs a b.context = false

/-- The transaction's own call is one of the calls tried in it. So what holds of every call tried in
a transaction holds of the call a withdrawal sent as a transaction is made by. -/
theorem ownCall_tried (execution : TopLevel.Execution) :
    ownCall execution ∈ ownCall execution :: callsTried [] (tried execution.run) :=
  List.mem_cons_self

/-- Enumerating the full trace gives the top-level call followed by its nested attempts. -/
theorem callsTried_allTried (execution : TopLevel.Execution) :
    callsTried [] [allTried execution] = ownCall execution :: callsTried [] (tried execution.run) := by
  rw [allTried, callsTried, callsTried, List.append_nil]
  rfl

/-- **What a call did**, as far as it was kept when the call returned. -/
noncomputable def CallMade.kept (c : CallMade) : Item :=
  .call c.call (keeping (fun _ => False) c.inside) c.after

/-! ## 2. The request -/

/-- **A plain call to account `a`**: (1) it goes to `a`, (2) it is not a delegate call, (3) it
carries no value, (4) it is not static, and (5) it is a call, not a creation.

Part 2 holds of a `CALL` and of a `CALLCODE` alike (Jaune sets `transfersValue` for both). A
`CALLCODE` goes to the account that makes it, so this holds of one only when `a` itself makes it; the
statements here ask besides which code runs (`Lp.RunsPosm`, or the code's hash), which a
`CALLCODE` into other code fails. Part 5 is asked as `PaysEther`, `PaysToken` and
`SentByManagerCode` ask it. -/
def IsPlainCallTo (made : Call) (a : Address) : Prop :=
  GoesTo made a ∧ made.message.transfersValue = true ∧ made.message.context.value = 0 ∧
    made.message.context.isStatic = false ∧ made.message.kind = .call

/-- **The ask fits the position as read.** Chosen, and read off the pool's key.

1. The amount is at most the liquidity read.
2. The position holds liquidity.
3. The recipient fits (`RecipientFits`): it is neither contract, nor `1` or `2`, and if the
   request names it by the sender's alias, it is the owner.
4. The pool is one the statement covers. -/
def AskFits (held : Holding) (ask : Ask) : Prop :=
  ask.amount ≤ held.liquidity ∧ 0 < held.liquidity ∧ RecipientFits held ask ∧
    PoolCovered held.pool

/-- **The deadline has not passed in the block the call runs in**, and it is a word: the block's
timestamp is at most `deadline`. Chosen, by the caller: a contract that names the block's own
timestamp makes it true, and so does the largest deadline there is (`noDeadline`). -/
def NotPast (deadline : Nat) (made : Call) : Prop :=
  made.message.context.block.timestamp.toNat ≤ deadline ∧ deadline < 2 ^ 256

/-- **The call carries the withdrawal request to the position manager.** Chosen, by the caller.

1. It is a plain call to the position manager.
2. The position manager's code is what runs.
3. Its data is the withdrawal request for the position and the ask (`requestOf`): the amount, the
   deadline, the minima and the recipient word.
4. The ask's deadline has not passed.
5. It is given at least the gas figure.
6. It leaves each paying call at least `depth` call levels: the position manager, the manager's
   `unlock`, the callback and the manager's `take` use four, and the bundle one more.
7. The ask fits the position as read. -/
def Asks (gasFigure : Lp.GasFigure) (held : Holding) (ask : Ask) (depth : Nat)
    (made : Call) : Prop :=
  IsPlainCallTo made Posm.addr ∧ Lp.RunsPosm made.message.context ∧
    made.message.context.calldata = requestOf held ask ∧
    NotPast ask.deadline made ∧
    gasFigure made.message.context.block.fork made.start held ask ≤ made.message.gas ∧
    depth + 5 ≤ made.message.context.depthLeft ∧ AskFits held ask

/-! ## 3. Where the call starts -/

/-- **In world `w`, a position with a subscriber has its subscriber's address recorded**: if the
flag `held` reads is set, the position manager's subscriber word for the position
(`subscriber(t)`) is not zero. The deployed `unsubscribe` reverts when that word is zero, and the
flag alone does not give it.

This is the call-entry counterpart of `SubscriberSetAtBlockEnd`. The history proof
`subscriber_set_at_call` supplies it. -/
def SubscriberSetAt (s : State) (held : Holding) : Prop :=
  held.subscribed = true → Lp.subscriberAt s held.t ≠ 0

/-- **Where call `c` starts the position is as read, `caller` owns it, both contracts are at
rest, and no frame of the manager is in progress.** How it is settled: the caller, by a theorem
about the code that makes the call. For a transaction's own call the transaction statement reads
the same facts at a block's end and asks conduct over the span; no stated lemma carries them to
where the call starts. (`SubscriberSetAt` is proved from history and open-ancestor analysis by
`subscriber_set_at_call`, so it is no longer a premise here.)

1. The position is held as `held` says.
2. `caller` is its owner. An account that is only approved for the position, or is an operator of
   its owner, is not covered: the owner's side can withdraw that standing while a subscriber is
   being told of its removal.
3. The manager is locked: the call is not made inside a session of the manager.
4. No request of the position manager is in progress.
5. No frame of the manager is in progress where the call is made (`NoFrameInProgress`): the call
   is not made from a hook that `initialize` calls, or from a token that `collectProtocolFees`
   calls or that `sync` reads, where the manager is locked too. -/
def ReadyAt (c : CallTried) (held : Holding) (caller : Address) : Prop :=
  HeldAs c.made.call.start.state held ∧ caller = held.owner ∧
    Locked c.made.call.start ∧ Lp.NoRequest c.made.call.start ∧ NoFrameInProgress manager c

/-- **In state `s` account `r` is a plain account that has sent a transaction**: it has no code,
its nonce is not zero, and it is not a precompile under any of the manager's forks. Nothing can
give such an account code before the transaction ends. -/
def PlainAt (s : State) (r : Address) : Prop :=
  (s.getCode r).size = 0 ∧ s.getNonce r ≠ 0 ∧
    ∀ f ∈ managerForks, r ∉ f.ruleSet.precompiles

/-! ## 4. The conduct asked inside the call -/

/-- **Inside the call nobody who may act on position `t` touches it, and no call reaches the
position manager from the zero address.**

1. In whatever outside code called by the two contracts does (the subscriber being told of its
   removal, a token, the recipient), nobody who may act on the position touches it. Conduct.
2. No call in what the call tried reaches the position manager from the zero address. Virtually
   certain.

The Safe statement asks this (`BehavesInsideAsRead`). Since 2026-12-11 the call statement and the
`ALMProxy` statement ask `KeptAsReadInside` instead, the transaction statement's conduct read over
the call. -/
def UntouchedInside (t : U256) (run : Item) : Prop :=
  LeftAloneInside t run ∧ NoCallFromZero [run]

/-- **`P` holds of what outside code did inside a call**: of what code did inside each call the two
contracts made to outside code in what the call tried (the subscriber being told of its removal, a
token, the recipient). The call's own calls to the two contracts are not among them.

It is the third stretch of `OverWithdrawalSpan`, for a call in place of the transaction's own. -/
def InsideOutsideCode (run : Item) (P : List Item → Prop) : Prop :=
  ∀ c ∈ contractCalls [run], ¬ Lp.Ours c.call.message.context → P c.inside

/-- **Inside the call, the position is kept as read where the call starts**: the transaction
statement's `KeptAsReadThroughout`, read over the call's inside, for the world `read` the call
starts in (`KeptThroughout`'s two parts), with the call's hash list `hashed` for the accounts
`KeptBy` speaks of. How it is settled: conduct.

1. In what outside code did inside the call, the accounts that may act on `t` in `read` (its owner
   there, the address approved for it there, an operator of its owner there) leave it the same and
   let nobody in, at the ends of their calls and inside them (`KeptBy`). Conduct, of the owner and
   of the accounts the owner's side had let in by then.
2. In what outside code did inside the call, the position manager accepts no permit for `t` and no
   permit-for-all that names an operator for its owner (`NoPermitAccepted`). Conduct, of whoever
   holds the owner's key: sign neither.

The withdrawal's own calls to the position manager are not in the span, so making them does not
break part 1.

Which stated lemma gives it from what the owner's side sends (goal rule 4.1.17):
`v4_conduct_gives_kept_inside` (`Headline/Conduct.lean`), the call-rooted form of
`v4_conduct_gives_kept_throughout`: from `OwnersSideSendsNothing` over what outside code did inside
the call, with this statement's other premises. Proved: `v4_conduct_gives_kept_inside_proved`
(`Proof/ConductGivesKeptInside.lean`). -/
def KeptAsReadInside (hist : History) (read : World) (t : U256) (hashed : List Item) (run : Item) :
    Prop :=
  InsideOutsideCode run (KeptBy hist read t hashed) ∧
    InsideOutsideCode run (NoPermitAccepted (Lp.owner read t) t)

/-! ## 5. The hash premises -/

/-- **The hash premise for whoever calls the position manager inside the call**: the transaction
statement's `CallersApartThroughout`, read over the call's inside. In what outside code did inside
the call, each account that sends the position manager a call has its operator word for the owner
in world `read` kept apart from what the position manager hashed in `hashed`
(`CallersSlotsApartIn`). How it is settled: virtually certain, for the accounts that do call. -/
def CallersApartInside (hist : History) (read : World) (t : U256) (hashed : List Item)
    (run : Item) : Prop :=
  InsideOutsideCode run (CallersSlotsApartIn hist read t hashed)

/-- **The hash list of a call**: what the block in progress did before the transaction, what the
transaction had done before the call (`CallTried.before`), and what the call tried
(`CallMade.attempt`). For the transaction's own call it is the transaction statement's list
(`callHashed_ownCall`). -/
noncomputable def callHashed {hist : History} (landing : BlockInProgress hist) (c : CallTried) :
    List Item :=
  didSoFar landing ++ c.before ++ [c.made.attempt]

/-- For the transaction's own call, the hash list is the transaction statement's,
`didSoFar landing ++ [attempt execution]` (read by `SlotsApartAsRead` and
`CallersApartThroughout`). -/
theorem callHashed_ownCall {hist : History} (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) :
    callHashed landing (ownCall execution) = didSoFar landing ++ [attempt execution] := by
  unfold callHashed
  rw [show (ownCall execution).before = [] from rfl, List.append_nil]
  rfl

/-- **What is virtually certain about the call**, as the transaction statement's
`CertainThroughout` holds its zero-address part and its hash part together. Each part reads what
the call tried, and the hash parts read the history and the call's hash list (`callHashed`).

1. No call in what the call tried reaches the position manager from the zero address
   (`NoCallFromZero`): the part of `CertainThroughout` that falls inside the call.
2. For the manager and the position manager, the storage words that hold the position where the
   call starts are kept apart (`WithdrawalSlotsApart`).
3. For whoever calls the position manager inside the call, its operator word for the owner is kept
   apart (`CallersApartInside`).
4. When the position has a subscriber, address zero holds no code at any position-manager step from
   the position manager's deployment up to the call (`ZeroCodelessToCall`), and no position-manager
   instruction in `everywhere c.before` has caller address zero. This covers every such
   step in the prefix, including steps in unfinished ancestor frames (`NoStepFromZero`). -/
def CertainInside (hist : History) (posmFreshAt : Nat) (landing : BlockInProgress hist)
    (held : Holding) (c : CallTried) : Prop :=
  NoCallFromZero [c.made.attempt] ∧
    WithdrawalSlotsApart hist c.made.call.start held.t (sentBy c.made.call) (callHashed landing c) ∧
    CallersApartInside hist c.made.call.start held.t (callHashed landing c) c.made.attempt ∧
    (held.subscribed = true → ZeroCodelessToCall hist posmFreshAt landing c ∧ NoStepFromZero c.before)

/-! ## 6. The statement -/

/-- **What is read of the chain**: every block of the history ran under one of the manager's forks
(`UnderManagerForks`), the two contracts are in place, each read fresh at a block's end
(`ContractsInPlace`). Only a subscribed holding requires the manager to have been deployed
no later than the position manager (`freshAt ≤ posmFreshAt`, on mainnet
`21,688,329 ≤ 21,689,089`). -/
def ReadForCall (hist : History) (freshAt posmFreshAt : Nat) (held : Holding) : Prop :=
  UnderManagerForks hist ∧ ContractsInPlace hist freshAt posmFreshAt ∧
    (held.subscribed = true → freshAt ≤ posmFreshAt)

/-! ### The situated-reasoner derivation

By the rules of Plans `reports/situated-reasoner-test-20261206.md`, lines `H; Ts ⊢ P`.

**Reasoner and situation.** The author of a theorem about a contract that holds a position and
calls the position manager; the one planned user is the `ALMProxy` statement
(`v4_withdraws_through_alm_proxy`). `H` is mainnet through a block `B` at whose end the manager and
the position manager are deployed and the holder owns position `t` in a covered pool, as
`ALMProxy` does (it held 46.3% of the position manager's liquidity by the goal's estimate). The
reasoner stands at the end of `B`; the call is made in a later transaction, so `landing`, `tx`,
`admitted`, `execution` and `c` are free parameters for the unseen future. `Ts` = [this statement
(owed), `v4_conduct_gives_kept_inside` (proved, `v4_conduct_gives_kept_inside_proved`), the token
theorem of each currency (`Headline/TokenTheorems.lean`)]. The derivation goes through at the end of every block after both
deployments.

**Lines, premise by premise** (`T` instantiated with `hist` a continuation of `H`, `freshAt`,
`posmFreshAt` read from `H`, and `held`, `ask`, `depth` as the caller's code fixes them):

1. `ReadForCall hist freshAt posmFreshAt held`. Read: both runtimes fresh at blocks of `H`, and `H`'s
   blocks under Cancun to BPO2; for the continuation, an antecedent: the call lands before the next
   unlisted fork, which is announced months ahead.
2. `TriedInNext …`. Names the call; it stays the binder of the winning line ("for the call the
   holder makes in the next transaction").
3. `Asks gasFigure held ask depth c.made.call`. Chosen, by the caller's code (its calldata, gas
   and depth): an antecedent the caller's theorem discharges.
4. `ReadyAt c held (sentBy c.made.call)`. About the world where the call starts, which is not in
   `H`: the reasoner cannot Read it. It stays an antecedent, for the caller's theorem to prove from
   a Read at `B` and the conduct after it.
5. `KeptAsReadInside hist c.made.call.start held.t (callHashed landing c) c.made.attempt`. Conduct. With
   `v4_conduct_gives_kept_inside` (Theorem, proved: `v4_conduct_gives_kept_inside_proved`,
   `Proof/ConductGivesKeptInside.lean`) and Detach it comes from
   `InsideOutsideCode c.made.attempt (OwnersSideSendsNothing c.made.call.start held.t)`, an
   antecedent about what the owner's side sends, and from parts 1 to 4 and 8.
6. `CurrenciesBehave books …`. The token: Theorem on the token's member of `Ts`, whose own
   antecedents (code read at a block's end, its controller's conduct) reach the winning line; for
   ether, virtually certain, and `PlainAt` the caller's antecedent.
7. `MinimaMet held ask c.made.attempt`. Chosen, against the market: an antecedent (minima of zero
   make it hold).
8. `CertainInside hist landing held c`. Virtually certain about the continuation, labelled: no
   transaction is sent from the zero address, and the watched words do not land within 8 slots of
   what the two contracts hash in the history and the call's hash list (256-bit Keccak).

**Winning line.** `H; Ts ⊢ ∀ landing tx admitted execution c, TriedInNext … → Asks … →
ReadyAt … → InsideOutsideCode … (OwnersSideSendsNothing …) → [token antecedents] → MinimaMet … →
CertainInside … → WithdrawnIn books held ask c.made.call.result c.made.kept`: for the call the
holder makes, given what the caller's code asks and where it calls from, what the owner's side
sends, the minima and what is virtually certain, the recipient is paid what the position is owed
and the position is reduced. `T` is essential (nothing in `H` says what a later call does), and
`WithdrawnIn` is news.

**What it does not win alone.** Parts 3 and 4 are about the call's start, not readable from `H`
and not behaviour of a named actor at `B`; the line is for a theorem about the caller. So the call
statement wins as a stepping stone, for the `ALMProxy` statement, not for a reader at a block's end
by itself.
-/

/-- **Uniswap v4: a withdrawal call succeeds.** Any call to the position manager that carries the
withdrawal request for a position, made in a transaction by the position's owner where no frame of
the manager is in progress, with the position as read where the call starts and both contracts at
rest there, succeeds: the recipient is paid exactly what the position is owed, the position's liquidity is
lower by exactly the amount, and the fees owed count afresh.

The statement, part by part, with how each is settled:

1. `ReadForCall`: every block of the history ran under one of the manager's forks, and the two
   contracts are in place, each read fresh at a block's end. For a subscribed holding, the
   manager was deployed no later than the position manager. Read.
2. `TriedInNext`: `c` is a call tried in the next transaction of a block in progress. It names the
   call; nothing is asked.
3. `Asks`: the call carries the withdrawal request for the ask, whose deadline has not passed,
   with the gas and the depth. Chosen, by the caller.
4. `ReadyAt`: where the call starts the position is as read, the caller owns it, both
   contracts are at rest, and no frame of the manager is in progress. The caller.
5. `KeptAsReadInside`: inside the call the position is kept as read where the call starts, and no
   permit for it is accepted. Conduct.
6. `CurrenciesBehave`: each currency of the pool behaves, in this call, at the depth the caller
   leaves each payment. The token; for ether, virtually certain and, for a recipient that is a
   plain account where the call starts (`PlainAt`), the caller; otherwise the recipient's code.
7. `MinimaMet`: where the removal starts, the principal meets the request's minima. Chosen,
   against the market.
8. `CertainInside`: no call comes from the zero address (`NoCallFromZero`), and the hash premises,
   over the history and the call's hash list (the block so far, what the transaction did before
   the call, and what the call tried): for the position where the call starts
   (`WithdrawalSlotsApart`), and for whoever calls the position manager inside the call
   (`CallersApartInside`). Subscribed positions also require `ZeroCodelessToCall` and
   `NoStepFromZero c.before`. Virtually certain.
9. `WithdrawnIn`: the withdrawal is made in the call, read from what the call did and kept.

**Statement only**: `gasFigure` is a parameter until the walk of the position manager delivers the
gas figure. -/
def v4_withdraws_in_call_headline (gasFigure : Lp.GasFigure) : Prop :=
  ∀ -- The chain so far, and the two blocks at whose ends the manager and the position manager
    -- are read fresh.
    (hist : History) (freshAt posmFreshAt : Nat)
    -- The position as read where the call starts, what is asked for (with the request's deadline,
    -- minima and recipient word), and the call depth the caller leaves each paying call.
    (held : Holding) (ask : Ask) (depth : Nat)
    -- The block in progress, its next transaction, and the run of that transaction's call.
    (landing : BlockInProgress hist) (tx : Jaune.Transaction) (admitted : Transaction.Admitted)
    (execution : TopLevel.Execution)
    -- The call, with what the transaction had done before it.
    (c : CallTried),
    -- The forks of the history, and both contracts in place. Read.
    ReadForCall hist freshAt posmFreshAt held →
    -- `c` is a call tried in the next transaction of `landing`.
    TriedInNext landing tx admitted execution c →
    -- It carries the request for the ask, with the gas and the depth. Chosen, by the caller.
    Asks gasFigure held ask depth c.made.call →
    -- Where it starts, the position is as read, its sender owns it, and both contracts are at
    -- rest. The caller.
    ReadyAt c held (sentBy c.made.call) →
    -- For any rule books for the pool's two currencies:
    ∀ books : RuleBooks,
      -- Inside the call the position is kept as read where it starts, and no permit for it is
      -- accepted. Conduct.
      KeptAsReadInside hist c.made.call.start held.t (callHashed landing c) c.made.attempt →
      -- Each of the pool's currencies behaves in this call, at the depth the caller leaves.
      CurrenciesBehave books hist freshAt landing c held ask depth
        (PlainAt c.made.call.start.state ask.recipient) →
      -- Where the removal starts, the principal meets the request's minima. Chosen.
      MinimaMet held ask c.made.attempt →
      -- No call from the zero address, the hash premises, and address zero codeless. Virtually certain.
      CertainInside hist posmFreshAt landing held c →
      WithdrawnIn books held ask c.made.call.result c.made.kept

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_withdraws_in_call_headline
