import Blanc.Uniswap.V4.Headline.Withdrawal

/-!
# Uniswap v4 withdrawal, for a call (a first draft)

`v4_withdraws_in_call_headline`, **statement only**, drafted on 2026-12-10 for the user's review.
It is not approved and not proved.

## What it says

Take any call to the position manager that carries the withdrawal request for a position, made
anywhere inside a transaction of a block in progress, by an account that may act on the position.
If the position is as read where the call starts, both contracts are at rest there, and the call
is given the gas and the call depth, then the call succeeds: the recipient is paid exactly what
the position is owed, the position's liquidity is lower by exactly the amount, and the fees owed
count afresh.

## Who relies on it

It is an enabling result, shown because three results would use it as stated: the transaction
statement (`v4_withdraws_headline`, where the call is the transaction's own); a withdrawal through
`ALMProxy`; and a withdrawal through a Safe (`Headline/WithdrawalVia.lean`). A reader at the end
of a block cannot settle its premises about the world where the call starts. They are for a
theorem about the caller, and each is labelled so.

## How it differs from the transaction statement

* **The call is found in what the transaction tried** (`callsTried`), kept or not, together with
  what code had done before it (`CallTried.before`).
* **The position is read where the call starts** (`ReadyAt`), not at a past block's end. How the
  reading at a block's end reaches that world is the caller's part: for a transaction's own call,
  the conduct premise of the transaction statement.
* **The call depth is chosen** (`depth`). A call made by a contract has fewer levels left than a
  transaction's own, so what is asked of a token or a recipient is asked at the depth the caller
  undertakes to leave.
* **The token's rules reach to the call**: over the history, over the block so far, and over what
  the transaction did before the call (`KeepsRulesToCall`).

## What it does not say

That the transaction keeps the withdrawal. A caller that reverts after the call undoes it.

## A limit

`CallTried.before` lists what the frames still running did one after the other. A call made from
inside a use of one of the pool's own tokens (the token calls out, and that code calls the position
manager) is therefore read as outside any use, and rule 2 may fail of it. Such a call is outside
the statement.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 1. A call tried in a transaction -/

/-- **Everything the transaction's call tried**, kept or not: what its code did, and what the code
of every call in it did, whether or not the call succeeded. -/
noncomputable def allTried (execution : TopLevel.Execution) : Item :=
  rootTried (fun _ => True) execution

/-- **A call tried, with what had been done before it.** -/
structure CallTried where
  /-- What code had done when the call was made, in order, as far as it stood then: everything the
  frames still running had done, and, of each call that had returned, what it did if it succeeded
  and nothing if it failed. -/
  before : List Item
  /-- The call, with everything its callee's code tried and the world its caller resumed in. -/
  made : CallMade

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
3. `c` is one of the calls it tried: the top-level call itself, or any call made inside it. -/
def TriedInNext {hist : History} (landing : BlockInProgress hist) (tx : Jaune.Transaction)
    (admitted : Transaction.Admitted) (execution : TopLevel.Execution) (c : CallTried) : Prop :=
  AdmittedNext landing tx admitted ∧ IsRun landing tx admitted execution ∧
    c ∈ callsTried [] [allTried execution]

/-- **What a call tried**, as the withdrawal's premises read it: what the manager's and the
position manager's code did inside it, kept or not; what outside code did inside a call, when that
call succeeded. -/
noncomputable def CallMade.attempt (c : CallMade) : Item :=
  .call c.call (keeping Lp.Ours c.inside) c.after

/-- **What a call did**, as far as it was kept when the call returned. -/
noncomputable def CallMade.kept (c : CallMade) : Item :=
  .call c.call (keeping (fun _ => False) c.inside) c.after

/-! ## 2. The request -/

/-- **A plain call to account `a`**: (1) it goes to `a`, (2) it is a call, not a delegate call,
(3) it carries no value, and (4) it is not static. -/
def IsPlainCallTo (made : Call) (a : Address) : Prop :=
  GoesTo made a ∧ made.message.transfersValue = true ∧ made.message.context.value = 0 ∧
    made.message.context.isStatic = false

/-- **The ask fits the position as read.** Chosen, and read off the pool's key.

1. The amount is at most the liquidity read.
2. The position holds liquidity.
3. The recipient is neither contract, nor `1` or `2`.
4. The pool is one the statement covers. -/
def AskFits (held : Holding) (ask : Ask) : Prop :=
  ask.amount ≤ held.liquidity ∧ 0 < held.liquidity ∧ Lp.Admits ask.recipient ∧
    PoolCovered held.pool

/-- **The call carries the withdrawal request to the position manager.** Chosen, by the caller.

1. It is a plain call to the position manager.
2. The position manager's code is what runs.
3. Its data is the withdrawal request for the position, the amount and the recipient.
4. It is given at least the gas figure.
5. It leaves each paying call at least `depth` call levels: the position manager, the manager's
   `unlock`, the callback and the manager's `take` use four, and the bundle one more.
6. The ask fits the position as read. -/
def Asks (gasFigure : Lp.GasFigure) (held : Holding) (ask : Ask) (depth : Nat) (made : Call) :
    Prop :=
  IsPlainCallTo made Posm.addr ∧ Lp.RunsPosm made.message.context ∧
    made.message.context.calldata = requestFor held ask.amount ask.recipient ∧
    gasFigure made.message.context.block.fork held.subscribed ask.gas 0 ≤ made.message.gas ∧
    depth + 5 ≤ made.message.context.depthLeft ∧ AskFits held ask

/-! ## 3. Where the call starts -/

/-- **In world `w` the position is as read, `caller` may act on it, and both contracts are at
rest.** How it is settled: the caller, by a theorem about the code that makes the call. For a
transaction's own call it follows from the transaction statement's premises.

1. The position is held as `held` says.
2. `caller` may act on it: it is its owner, the address approved for it, or an operator of its
   owner.
3. The manager is locked: the call is not made inside a session of the manager.
4. No request of the position manager is in progress. -/
def ReadyAt (w : World) (held : Holding) (caller : Address) : Prop :=
  HeldAs w held ∧ Lp.ApprovedOrOwner w caller held.t ∧ Locked w ∧ Lp.NoRequest w

/-! ## 4. The conduct asked inside the call -/

/-- **Inside the call nobody who may act on position `t` touches it, and no call reaches the
position manager from the zero address.**

1. In whatever outside code called by the two contracts does (the subscriber being told of its
   removal, a token, the recipient), nobody who may act on the position touches it. Conduct.
2. No call in what the call tried reaches the position manager from the zero address. Virtually
   certain. -/
def UntouchedInside (t : U256) (run : Item) : Prop :=
  (∀ x ∈ callsAmong (ownCalls [run]), ¬ Lp.Ours x.call.message.context → LeftAlone t x.inside) ∧
    NoCallFromZero [run]

/-! ## 5. What is asked of the pool's currencies -/

/-- **A token keeps the seven rules up to the call.**

1. Over the history: none of the manager's allowances is set at the end of block `freshAt`, and
   every later block keeps rules 2 to 7.
2. Over what the block in progress has done so far.
3. Over what the transaction had done before the call, up to the world the call starts in. -/
def KeepsRulesToCall (B : RuleBook) (hist : History) (freshAt : Nat)
    (landing : BlockInProgress hist) (c : CallTried) : Prop :=
  ObeysRules B hist freshAt (hist.runs.length - 1) ∧
    RulesOver B (stateWorld hist.now.state) (didSoFar landing) landing.world ∧
    RulesOver B landing.world c.before c.made.call.start

/-- **A token keeps rules 2 to 7 inside the call**: over each call the two contracts make to
outside code in what the call tried, from the world that call starts in to the world its caller
resumes in. -/
def KeepsRulesInside (B : RuleBook) (run : Item) : Prop :=
  ∀ x ∈ callsAmong (ownCalls [run]), ¬ Lp.Ours x.call.message.context →
    RulesOver B x.call.start [.call x.call x.inside x.after] x.after

/-- **A token's `transfer` to `r` answers as asked, given `depth` call levels** (on condition): it
is `TransferAnswers` with the depth chosen. -/
def TransferAnswersAt (depth : Nat) (B : RuleBook) (r : Address) (gas : Nat) (x : CallMade) :
    Prop :=
  ∀ amount, IsManagerCall (.transfer B.token.addr r amount) x.call →
    gas ≤ x.call.message.gas → depth ≤ x.call.message.context.depthLeft →
    amount.toNat ≤ B.token.balance x.call.start manager →
    ∃ out w', ReturnsWithin x gas out w' ∧ Lp.Accepted out ∧
      B.token.balance w' r = B.token.balance x.call.start r + amount.toNat

/-- **A payment of ether to `r` answers as asked, given `depth` call levels** (on condition): it is
`EtherPaymentAnswers` with the depth chosen. -/
def EtherPaymentAnswersAt (depth : Nat) (r : Address) (gas : Nat) (x : CallMade) : Prop :=
  ∀ amount, IsManagerCall (.payEther r amount) x.call →
    gas ≤ x.call.message.gas → depth ≤ x.call.message.context.depthLeft →
    x.call.message.context.isStatic = false →
    ∃ out w', ReturnsWithin x gas out w'

/-- **A token behaves, for a call.** How it is settled: the token, by a theorem about its
bytecode, as in the transaction statement.

1. It keeps the seven rules up to the call.
2. It keeps rules 2 to 7 inside the call.
3. Where the removal starts, the manager holds less than `2^127` of it.
4. It pays out: each `transfer` the manager sends it for the recipient in what the call tried
   answers as asked, given the gas and the depth. -/
def TokenBehavesInCall (B : RuleBook) (hist : History) (freshAt : Nat)
    (landing : BlockInProgress hist) (c : CallTried) (r : Address) (gas depth : Nat) : Prop :=
  KeepsRulesToCall B hist freshAt landing c ∧ KeepsRulesInside B c.made.attempt ∧
    (∀ x ∈ removalsIn c.made.attempt, B.token.balance x.call.start manager < 2 ^ 127) ∧
    ∀ x ∈ callsAmong (ownCalls [c.made.attempt]), TransferAnswersAt depth B r gas x

/-- **In world `w` account `r` is a plain account that has sent a transaction**: it has no code,
its nonce is not zero, and it is not a precompile under any of the manager's forks. Nothing can
give such an account code before the transaction ends. -/
def PlainAt (w : World) (r : Address) : Prop :=
  (w.state.getCode r).size = 0 ∧ (w.state.get r).nonce ≠ 0 ∧
    ∀ f ∈ managerForks, r ∉ f.ruleSet.precompiles

/-- **Ether behaves, for a call.**

1. The ether in existence fits in the manager's numbers. Virtually certain.
2. The recipient takes ether: where the call starts it is a plain account (the caller); or it has
   code that takes each payment of ether the manager sends it, given the gas and the depth (a
   theorem about that code). -/
def EtherBehavesInCall (hist : History) (freshAt : Nat) (landing : BlockInProgress hist)
    (c : CallTried) (r : Address) (gas depth : Nat) : Prop :=
  EtherFits hist freshAt landing ∧
    (PlainAt c.made.call.start r ∨
      ∀ x ∈ callsAmong (ownCalls [c.made.attempt]), EtherPaymentAnswersAt depth r gas x)

/-- **Each currency of the pool behaves, for a call**: ether as ether, a token as a token under
the rule book given for its side. -/
def CurrenciesBehaveInCall (books : RuleBooks) (hist : History) (freshAt : Nat)
    (landing : BlockInProgress hist) (c : CallTried) (held : Holding) (ask : Ask) (depth : Nat) :
    Prop :=
  ∀ i, if currencyOf held.pool i = 0 then
      EtherBehavesInCall hist freshAt landing c ask.recipient (ask.gas i) depth
    else (books.forSide i).token.addr = currencyOf held.pool i ∧
      TokenBehavesInCall (books.forSide i) hist freshAt landing c ask.recipient (ask.gas i) depth

/-! ## 6. The outcome -/

/-- **The call returns successfully to world `w'`, with both contracts at rest.** -/
def CallReturnsTo (made : Call) (w' : World) : Prop :=
  (∃ out gl sg sub tr, made.result = .ok (.success out gl sg w' sub tr)) ∧ Locked w' ∧
    Lp.NoRequest w'

/-- **The withdrawal is made in the call.**

1. The call returns successfully, with both contracts at rest.
2. The position manager called the manager's `modifyLiquidity` exactly once in it: the removal.
3. The recipient is paid exactly what the position is owed for the amount where the removal
   starts, once on each side on which something is owed.
4. If liquidity remains, the fees owed to the position count afresh from the removal.
5. When the call returns, the position's liquidity is lower by exactly the amount than where the
   removal starts.
6. And it has no subscriber. -/
def WithdrawnInCall (books : RuleBooks) (held : Holding) (ask : Ask) (c : CallMade) : Prop :=
  ∃ w' removal, CallReturnsTo c.call w' ∧ removalsIn c.kept = [removal] ∧
    List.Forall₂ (Pays books held.pool removal.call.start held.t ask.amount ask.recipient)
      (Lp.owedSides removal.call.start held.t ask.amount) (paymentsIn c.kept) ∧
    (ask.amount < Lp.liquidity removal.call.start held.t → FeesCountAfresh removal held.t) ∧
    Lp.liquidity w' held.t = Lp.liquidity removal.call.start held.t - ask.amount ∧
    Lp.hasSubscriber w' held.t = false

/-! ## 7. The statement -/

/-- **Uniswap v4: a withdrawal call succeeds.** Any call to the position manager that carries the
withdrawal request for a position, made anywhere in a transaction by an account that may act on the
position, with the position as read where the call starts and both contracts at rest there,
succeeds: the recipient is paid exactly what the position is owed, the position's liquidity is
lower by exactly the amount, and the fees owed count afresh.

The statement, part by part, with how each is settled:

1. `UnderManagerForks`: every block of the history ran under one of the manager's forks. Read.
2. `ContractsInPlace`: the two contracts are in place. Read.
3. `TriedInNext`: `c` is a call tried in the next transaction of a block in progress. It names the
   call; nothing is asked.
4. `Asks`: the call carries the withdrawal request, with the gas and the depth. Chosen, by the
   caller.
5. `ReadyAt`: where the call starts the position is as read, the caller may act on it, and both
   contracts are at rest. The caller.
6. `UntouchedInside`: inside the call nobody who may act on the position touches it, and no call
   comes from the zero address. Conduct, and virtually certain.
7. `CurrenciesBehaveInCall`: each currency of the pool behaves. The token; for ether, virtually
   certain and the caller or the recipient's code.
8. `WithdrawalSlotsApart`: the hash premise, over the history, the block so far and everything the
   transaction tried. Virtually certain.
9. `WithdrawnInCall`: the withdrawal is made in the call.

**Statement only**: `gasFigure` is a parameter until the walk of the position manager delivers the
gas figure. -/
def v4_withdraws_in_call_headline (gasFigure : Lp.GasFigure) : Prop :=
  ∀ -- The chain so far, and the block at whose end the manager is read fresh.
    (hist : History) (freshAt : Nat)
    -- The position as read where the call starts, what is asked for, and the call depth the
    -- caller leaves each paying call.
    (held : Holding) (ask : Ask) (depth : Nat)
    -- The block in progress, its next transaction, and the run of that transaction's call.
    (landing : BlockInProgress hist) (tx : Jaune.Transaction) (admitted : Transaction.Admitted)
    (execution : TopLevel.Execution)
    -- The call, with what the transaction had done before it.
    (c : CallTried),
    UnderManagerForks hist → ContractsInPlace hist freshAt →
    TriedInNext landing tx admitted execution c →
    Asks gasFigure held ask depth c.made.call →
    ReadyAt c.made.call.start held (sentBy c.made.call) →
    -- For any rule books for the pool's two currencies:
    ∀ books : RuleBooks,
      UntouchedInside held.t c.made.attempt →
      CurrenciesBehaveInCall books hist freshAt landing c held ask depth →
      WithdrawalSlotsApart hist c.made.call.start held.t (sentBy c.made.call)
        (didSoFar landing ++ [allTried execution]) →
      WithdrawnInCall books held ask c.made

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_withdraws_in_call_headline
