import Blanc.Uniswap.V4.Headline.Withdrawal
import Blanc.Uniswap.V4.Headline.Integrity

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

It is an enabling result, shown because two results of the goal would use it as stated: the
transaction statement (`v4_withdraws_headline`, `Headline/WithdrawalTx.lean`, where the call is
the transaction's own) and a withdrawal through `ALMProxy` (`Headline/WithdrawalVia.lean`). A
third, a withdrawal through a Safe, is parked by the user's decision of 2026-12-11 (goal
`blanc-uniswap-v4-safe-holder-v1`). A reader at the end of a block cannot settle its premises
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
* the hash premises (`CallSlotsApart`) are `WithdrawalSlotsApart` for the position, and its
  `CallersApartThroughout` read over the call's inside (`CallersApartInside`, from
  `CallersSlotsApartIn`);
* the subscriber's word (`SubscriberSetAt`) is its `SubscriberSetAtBlockEnd` read where the call
  starts.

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
  the owner. The three results that use this statement are about owners.
* **No frame of the manager is in progress where the call is made** (`ReadyAt`, part 6). The
  manager is locked in places reached from inside its own code: in a hook that `initialize`
  calls, in a token that `collectProtocolFees` calls or that `sync` reads. A call made from such a
  place is outside the statement. None of the three results calls from one.

## What changed on 2026-12-11

* **The subscriber's word** (`ReadyAt`, part 2; `SubscriberSetAt`). A position with a subscriber
  has its subscriber's address recorded where the call starts. It is the transaction statement's
  `SubscriberSetAtBlockEnd`, read where the call starts: the deployed `unsubscribe` reverts on a
  zero word, and the flag alone does not give it.

* **The conduct inside the call** (`TriedAsAsked`, part 1; `KeptAsReadInside`). The call asked
  `LeftAloneInside`, phrased by what the calls of whoever may act on the position do where each
  starts. It now asks the transaction statement's conduct (`KeptAsReadThroughout`, built from
  `KeptBy` and `NoPermitAccepted`), read over what outside code does inside the call, for the world
  the call starts in. One conduct premise of the same party along the chain (goal rule 4.1.17). No
  call from the zero address stays a separate part, as the transaction statement keeps it in
  `CertainThroughout`.

* **The callers' hash premise** (`CallSlotsApart`, part 2; `CallersApartInside`). The call
  statement had the position's hash premise only. It now also asks the transaction statement's
  `CallersApartThroughout` over the call's inside: whoever calls the position manager there has its
  operator word for the owner kept apart, so no write lands on the word that would make it an
  operator.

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
  .call (ownCall execution).made.call (ownCall execution).made.inside (ownCall execution).made.after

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
    c ∈ callsTried [] [allTried execution]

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
    ownCall execution ∈ callsTried [] [allTried execution] := by
  unfold allTried
  rw [callsTried]
  exact List.mem_cons_self

/-- **What a call did**, as far as it was kept when the call returned. -/
noncomputable def CallMade.kept (c : CallMade) : Item :=
  .call c.call (keeping (fun _ => False) c.inside) c.after

/-! ## 2. The request -/

/-- **A plain call to account `a`**: (1) it goes to `a`, (2) it is not a delegate call, (3) it
carries no value, and (4) it is not static.

Part 2 holds of a `CALL` and of a `CALLCODE` alike (Jaune sets `transfersValue` for both). A
`CALLCODE` goes to the account that makes it, so this holds of one only when `a` itself makes it; the
statements here ask besides which code runs (`Lp.RunsPosm`, or the code's hash), which a
`CALLCODE` into other code fails. -/
def IsPlainCallTo (made : Call) (a : Address) : Prop :=
  GoesTo made a ∧ made.message.transfersValue = true ∧ made.message.context.value = 0 ∧
    made.message.context.isStatic = false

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

It is `SubscriberSetAtBlockEnd` read where a call starts, in the same form: a read, phrased as the
conclusion a history invariant tying the flag to the word would give, so that such an invariant
can discharge it. -/
def SubscriberSetAt (w : World) (held : Holding) : Prop :=
  held.subscribed = true → Lp.subscriber w held.t ≠ 0

/-- **Where call `c` starts the position is as read, `caller` owns it, both contracts are at
rest, and no frame of the manager is in progress.** How it is settled: the caller, by a theorem
about the code that makes the call. For a transaction's own call it follows from the transaction
statement's premises.

1. The position is held as `held` says.
2. If it has a subscriber, its subscriber's address is recorded (`SubscriberSetAt`). Read, as the
   transaction statement reads `SubscriberSetAtBlockEnd`.
3. `caller` is its owner. An account that is only approved for the position, or is an operator of
   its owner, is not covered: the owner's side can withdraw that standing while a subscriber is
   being told of its removal.
4. The manager is locked: the call is not made inside a session of the manager.
5. No request of the position manager is in progress.
6. No frame of the manager is in progress where the call is made (`NoFrameInProgress`): the call
   is not made from a hook that `initialize` calls, or from a token that `collectProtocolFees`
   calls or that `sync` reads, where the manager is locked too. -/
def ReadyAt (c : CallTried) (held : Holding) (caller : Address) : Prop :=
  HeldAs c.made.call.start held ∧ SubscriberSetAt c.made.call.start held ∧ caller = held.owner ∧
    Locked c.made.call.start ∧ Lp.NoRequest c.made.call.start ∧ NoFrameInProgress manager c

/-- **In world `w` account `r` is a plain account that has sent a transaction**: it has no code,
its nonce is not zero, and it is not a precompile under any of the manager's forks. Nothing can
give such an account code before the transaction ends. -/
def PlainAt (w : World) (r : Address) : Prop :=
  (w.state.getCode r).size = 0 ∧ (w.state.get r).nonce ≠ 0 ∧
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
  ∀ c ∈ callsAmong (ownCalls [run]), ¬ Lp.Ours c.call.message.context → P c.inside

/-- **Inside the call, the position is kept as read where the call starts**: the transaction
statement's `KeptAsReadThroughout`, read over the call's inside, for the world `read` the call
starts in (`KeptThroughout`'s two parts). How it is settled: conduct.

1. In what outside code did inside the call, the accounts that may act on `t` in `read` (its owner
   there, the address approved for it there, an operator of its owner there) leave it the same and
   let nobody in, at the ends of their calls and inside them (`KeptBy`). Conduct, of the owner and
   of the accounts the owner's side had let in by then.
2. In what outside code did inside the call, the position manager accepts no permit for `t` and no
   permit-for-all that names an operator for its owner (`NoPermitAccepted`). Conduct, of whoever
   holds the owner's key: sign neither.

The withdrawal's own calls to the position manager are not in the span, so making them does not
break part 1. -/
def KeptAsReadInside (read : World) (t : U256) (run : Item) : Prop :=
  InsideOutsideCode run (KeptBy read t) ∧
    InsideOutsideCode run (NoPermitAccepted (Lp.owner read t) t)

/-- **What the call tried, as asked.**

1. Inside it the position is kept as read where the call starts (`KeptAsReadInside`). Conduct.
2. No call in what it tried reaches the position manager from the zero address
   (`NoCallFromZero`). Virtually certain, as in the transaction statement's `CertainThroughout`.
3. Where the removal starts, the principal meets the request's minima (`MinimaMet`). Chosen,
   against the market. -/
def TriedAsAsked (held : Holding) (ask : Ask) (c : CallMade) : Prop :=
  KeptAsReadInside c.call.start held.t c.attempt ∧ NoCallFromZero [c.attempt] ∧
    MinimaMet held ask c.attempt

/-! ## 5. The hash premises -/

/-- **The hash premise for whoever calls the position manager inside the call**: the transaction
statement's `CallersApartThroughout`, read over the call's inside. In what outside code did inside
the call, each account that sends the position manager a call has its operator word for the owner
in world `read` kept apart from what the position manager hashed in `hashed`
(`CallersSlotsApartIn`). How it is settled: virtually certain, for the accounts that do call. -/
def CallersApartInside (hist : History) (read : World) (t : U256) (hashed : List Item)
    (run : Item) : Prop :=
  InsideOutsideCode run (CallersSlotsApartIn hist read t hashed)

/-- **The hash premises of a withdrawal call.** How it is settled: virtually certain. Both are read
over the history, the block so far and everything the transaction tried.

1. For the manager and the position manager, the storage words that hold the position where the
   call starts (`WithdrawalSlotsApart`).
2. For whoever calls the position manager inside the call, its operator word for the owner
   (`CallersApartInside`). -/
def CallSlotsApart (hist : History) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (held : Holding) (c : CallMade) : Prop :=
  WithdrawalSlotsApart hist c.call.start held.t (sentBy c.call)
      (didSoFar landing ++ [allTried execution]) ∧
    CallersApartInside hist c.call.start held.t (didSoFar landing ++ [allTried execution])
      c.attempt

/-! ## 6. The statement -/

/-- **Uniswap v4: a withdrawal call succeeds.** Any call to the position manager that carries the
withdrawal request for a position, made in a transaction by the position's owner where no frame of
the manager is in progress, with the position as read where the call starts and both contracts at
rest there, succeeds: the recipient is paid exactly what the position is owed, the position's liquidity is
lower by exactly the amount, and the fees owed count afresh.

The statement, part by part, with how each is settled:

1. `UnderManagerForks`: every block of the history ran under one of the manager's forks. Read.
2. `ContractsInPlace`: the two contracts are in place, each read fresh at a block's end. Read.
3. `TriedInNext`: `c` is a call tried in the next transaction of a block in progress. It names the
   call; nothing is asked.
4. `Asks`: the call carries the withdrawal request for the ask, whose deadline has not passed,
   with the gas and the depth. Chosen, by the caller.
5. `ReadyAt`: where the call starts the position is as read, with its subscriber's address
   recorded if it has one, the caller owns it, both contracts are at rest, and no frame of the
   manager is in progress. The caller.
6. `TriedAsAsked`: inside the call the position is kept as read where the call starts, and no
   permit for it is accepted (`KeptAsReadInside`; conduct); no call comes from the zero address
   (`NoCallFromZero`; virtually certain); and where the removal starts, the principal meets the
   request's minima (`MinimaMet`; chosen, against the market).
7. `CurrenciesBehave`: each currency of the pool behaves, in this call, at the depth the caller
   leaves each payment. The token; for ether, virtually certain and, for a recipient that is a
   plain account where the call starts (`PlainAt`), the caller; otherwise the recipient's code.
8. `CallSlotsApart`: the hash premises, over the history, the block so far and everything the
   transaction tried: for the position where the call starts (`WithdrawalSlotsApart`), and for
   whoever calls the position manager inside the call (`CallersApartInside`). Virtually certain.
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
    UnderManagerForks hist → ContractsInPlace hist freshAt posmFreshAt →
    TriedInNext landing tx admitted execution c →
    Asks gasFigure held ask depth c.made.call →
    ReadyAt c held (sentBy c.made.call) →
    -- For any rule books for the pool's two currencies:
    ∀ books : RuleBooks,
      TriedAsAsked held ask c.made →
      CurrenciesBehave books hist freshAt landing c held ask depth
        (PlainAt c.made.call.start ask.recipient) →
      CallSlotsApart hist landing execution held c.made →
      WithdrawnIn books held ask c.made.call.result c.made.kept

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_withdraws_in_call_headline
