import Blanc.Uniswap.V4.RuleBook
import Blanc.Uniswap.V4.Headline.Solvency
import Blanc.Uniswap.V4.Headline.SurfaceCheck

/-!
# Uniswap v4 solvency for a token that plays by the rules

`v4_solvent_by_rules_headline`, in section 4, was approved by the user on 2026-12-04. It is
**proved**: `v4_solvent_by_rules_headline_native` is in `Proof/SolvencyByRulesCallProof.lean`, and
`Headline/README.md` says what builds. Nothing here is frozen.

## What it is for

The solvency statement for a token (`v4_solvent_given_honesty`, an internal step) assumes that the token was honest
towards the manager over the history: the manager's balance fell only inside the manager's own
transfers, by no more than their amounts, and its balance queries were answered truly. That
premise fits none of the four kinds a reader can accept directly. This statement replaces it by
seven rules about how the token's code treats the manager's account, each of which can be checked
against the token's code:

1. when the history is taken up, the manager has given no spender an allowance;
2. the manager's balance falls only while the token is being used by the manager or by a spender
   the manager has given an allowance;
3. an allowance from the manager grows only while the token is being used by the manager;
4. during a `transfer` sent by the manager, its balance falls by no more than the amount (a
   transfer nested in it has its own amount);
5. during any other call the manager makes to the token, its balance does not fall;
6. during any call the manager makes to the token, no allowance from the manager grows;
7. each `balanceOf` the manager asks about itself is answered truly.

"The token is being used by A" means: the innermost call that entered the token was sent by A.
The calls the manager makes (rules 5 and 6) are the five kinds its code can send: a `transfer`,
a `balanceOf`, a hook callback, an unlock callback and a plain payment of ether. The last three
reach the token only when the token's address is also a hook, an opener or a recipient.

## Choices to judge

* **The same vocabulary as the other headlines**: the manager's forks, the manager fresh at a
  block's end, the observation, the hash premise, and the calls of what a block did.
* **The rules are read over what stands of the execution**, as the token premise of the solvency
  statement is. Nothing is asked of what the code of a failed call did.
* **Rule 4 is the solvency statement's own budget rule** (`within`), applied to each of the
  manager's transfers with that transfer's amount.
* **A call is told from a delegate call by its target, recipient, and `transfersValue`** (with
  `caller = none` admitting top-level calls), not by the opcode at the call site: in Jaune a
  `DELEGATECALL` keeps `target = some recipient` with `transfersValue = false`, whereas `CALL`,
  `CALLCODE`, and `STATICCALL` set `transfersValue = true`. A call the token makes to itself by
  `CALLCODE` therefore counts as a new use of the token by the token. (A choice made in drafting.)

The statement this one replaced is `Blanc.V4.v4_solvent_by_rules`
(`Blanc/Uniswap/V4/RuleBook.lean`), frozen on 2026-11-30 and rescinded on 2026-12-04. Its rules
range over every executed transition, rolled back or not, and it does not count a `CALLCODE` the
token makes to itself as a new use.

## How it is cut into units

Every definition the statement reaches in this file has at most nine parts and about nine lines.
The statement was cut this way on 2026-12-07, without change of content.

* **Each rule is its own definition** (section 3), about one change of world or one call.
  `RulesOver` says the six hold along a stretch of execution, and `RulesInBlock` is the stretch
  that is one block.
* **Each kind of call the manager makes is its own definition** (section 2). `IsManagerCall` is
  "the manager's code sent it" and "it is of the kind named".

## How it relates to the solvency statement

It is a corollary: the seven rules, with what the manager's code is known to do, give the
solvency statement's token premise (`RulesGiveHonesty`, owed, stated in section 5), and the
conclusion is the solvency statement's. `by_rules_of_solvency` proves that step.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 0. The token and its allowances

A token with its allowances is a `RuleBook` (`Blanc.V4.RuleBook`, in
`Blanc/Uniswap/V4/RuleBook.lean`): the token, with its balances as read from storage; the accounts
whose storage holds its allowance table; the allowance an owner has given a spender, read from
that storage; and the fact that the allowances depend on that storage alone. Each field is
explained where it is declared. -/

/-! ## 1. Who is using the token -/

/-- **A call enters the token**: it is a call, not a creation, whose target and recipient are
the token, and either it is a top-level call (`made.caller.isNone`) or it is not a `DELEGATECALL`
(`made.message.transfersValue = true`, which holds for `CALL`, `CALLCODE`, and `STATICCALL`). A
delegate call made by the token's own code keeps the token as `target` and `recipient` with
`transfersValue = false`, so it is not a new entry: the token is still being used by whoever
entered it. -/
def entersToken (tok : Address) (made : Call) : Bool :=
  match made.message.kind with
  | .call =>
    decide (made.message.target = some tok ∧ made.message.context.recipient = tok ∧
      (made.caller.isNone || made.message.transfersValue))
  | _ => false

/-- **Who a call was sent by** (`msg.sender` in the callee). -/
def sentBy (made : Call) : Address := made.message.context.caller

/-- **One change of world** in what code did, with the call that last entered the token if
execution is inside one. -/
structure Move where
  before : World
  after : World
  /-- The innermost call that entered the token and is still running; none outside the token. -/
  use : Option Call

/-- **The changes of world along what code did**, from world `w`, with the last world. Each
instruction is a change from the world before it; a call is a change to the world it starts in,
then the changes inside it, then a change to the world its caller finds. Inside a call that
enters the token, that call is the use. -/
def movesFrom (tok : Address) (use : Option Call) : World → List Item → List Move × World
  | w, [] => ([], w)
  | w, .step before :: rest =>
    let (later, last) := movesFrom tok use before.state.world rest
    (⟨w, before.state.world, use⟩ :: later, last)
  | w, .call made inside after :: rest =>
    let (inner, innerLast) :=
      movesFrom tok (if entersToken tok made then some made else use) made.start inside
    let (later, last) := movesFrom tok use after rest
    (⟨w, made.start, use⟩ :: inner ++ ⟨innerLast, after, use⟩ :: later, last)

/-- **The changes of world from `start`, along what code did, to `finish`.** -/
def movesOver (tok : Address) (start : World) (items : List Item) (finish : World) : List Move :=
  let (moves, last) := movesFrom tok none start items
  moves ++ [⟨last, finish, none⟩]

/-! ## 2. The calls the manager makes

The manager's code sends five kinds of call. Each kind is one definition below; `IsOfKind` picks
the one a `Sent` names, and `IsManagerCall` adds that the manager's code sent it. -/

/-- **A call goes to account `a`**: `a` is its target and the account its code runs as. -/
def GoesTo (made : Call) (a : Address) : Prop :=
  made.message.target = some a ∧ made.message.context.recipient = a

/-- **A call is sent by the manager's own code**: (1) code made it, (2) that code runs as the
manager, (3) the callee sees the manager as its sender, and (4) it is a call, not a creation.

Part 4 does not tell a call from a delegate call: Jaune records both with `kind = .call`. A
delegate call made by code that runs as the manager has the manager as its target and as the
account it runs as, so of the five kinds in `IsOfKind`, each of which asks where the call goes
(`GoesTo`), it can only be one whose callee is the manager's own address. -/
def SentByManagerCode (made : Call) : Prop :=
  ∃ ctx, made.caller = some ctx ∧ ctx.recipient = manager ∧
    made.message.context.caller = manager ∧ made.message.kind = .call

/-- **A token `transfer`** of `amount` to `recipient`: (1) it goes to the token, (2) which is not
ether, (3) it is not static, (4) it carries no value, and (5) its calldata is
`transfer(recipient, amount)`. -/
def IsTransferCall (made : Call) (currency recipient : Address) (amount : U256) : Prop :=
  GoesTo made currency ∧ currency ≠ 0 ∧ made.message.context.isStatic = false ∧
    made.message.context.value = 0 ∧
    made.message.context.calldata =
      (wordOf selTransfer).drop 28 ++ addrWord recipient ++ amount.toBytes

/-- **A token `balanceOf` of the manager**: (1) it goes to the token, (2) which is not ether,
(3) it is static, (4) it carries no value, and (5) its calldata is `balanceOf(manager)`. -/
def IsBalanceCall (made : Call) (currency : Address) : Prop :=
  GoesTo made currency ∧ currency ≠ 0 ∧ made.message.context.isStatic = true ∧
    made.message.context.value = 0 ∧
    made.message.context.calldata = (wordOf selBalanceOf).drop 28 ++ addrWord manager

/-- **A hook callback** `callback` for the pool `key`: (1) it goes to the pool's hook, (2) it
carries no value, (3) its calldata starts with the callback's selector, and (4) names the pool. -/
def IsHookCall (made : Call) (key : PoolKey) (callback : HookCallback) : Prop :=
  GoesTo made key.hooks ∧ made.message.context.value = 0 ∧
    calldataSelector made.message.context.calldata = callback.selector ∧
    calldataKey made.message.context.calldata 1 = key

/-- **An unlock callback to `opener`**: (1) it goes to `opener`, (2) `opener` is the account that
called the code which sent it (so it opened the session), (3) it carries no value, and (4) its
calldata starts with the selector of `unlockCallback(bytes)`. -/
def IsUnlockCallback (made : Call) (opener : Address) : Prop :=
  GoesTo made opener ∧ (∃ ctx, made.caller = some ctx ∧ ctx.caller = opener) ∧
    made.message.context.value = 0 ∧
    calldataSelector made.message.context.calldata = selector "unlockCallback(bytes)"

/-- **A plain payment of ether** of `amount` to `recipient`: (1) it goes to `recipient`, (2) it
carries `amount`, and (3) it has no calldata. -/
def IsEtherPayment (made : Call) (recipient : Address) (amount : U256) : Prop :=
  GoesTo made recipient ∧ made.message.context.value = amount ∧
    made.message.context.calldata = []

/-- **A call is of the kind `role` names**, one of the five the manager's code sends. -/
def IsOfKind (role : Sent) (made : Call) : Prop :=
  match role with
  | .transfer currency recipient amount => IsTransferCall made currency recipient amount
  | .balanceOf currency => IsBalanceCall made currency
  | .hook key callback => IsHookCall made key callback
  | .unlockCallback opener => IsUnlockCallback made opener
  | .payEther recipient amount => IsEtherPayment made recipient amount

/-- **A call is one of the manager's**, of the kind `role` names: the manager's own code sent it,
and it is of that kind. -/
def IsManagerCall (role : Sent) (made : Call) : Prop :=
  SentByManagerCode made ∧ IsOfKind role made

/-! ## 3. The rules

Rules 2, 3, 5 and 6 are each about one change of world; rules 4 and 7 are each about one call.
`RulesOver` says they hold along a stretch of execution, and `RulesInBlock` is the stretch that
is one block. -/

/-- **Rule 2, for one change of world**: the manager's balance falls only while the token is being
used by the manager or by a spender the manager has given an allowance. -/
def FallsOnlyInUse (B : RuleBook) (move : Move) : Prop :=
  B.token.balance move.after manager < B.token.balance move.before manager →
    ∃ made, move.use = some made ∧
      (sentBy made = manager ∨ 0 < B.allowance move.before manager (sentBy made))

/-- **Rule 3, for one change of world**: an allowance from the manager grows only while the token
is being used by the manager. -/
def AllowanceGrowsOnlyByManager (B : RuleBook) (move : Move) : Prop :=
  ∀ spender, B.allowance move.before manager spender < B.allowance move.after manager spender →
    ∃ made, move.use = some made ∧ sentBy made = manager

/-- **Rule 4, for one call**: during a `transfer` sent by the manager, its balance falls by no
more than the amount; what falls during a transfer nested in it counts against the nested one. -/
def TransferTakesAtMost (B : RuleBook) (made : Call) (inside : List Item) (after : World) : Prop :=
  ∀ amount, transferBy? manager B.token.addr made = some amount →
    ∃ left last,
      within manager B.token.addr (fun w => B.token.balance w manager) amount made.start inside
          = some (left, last) ∧
        (fallTo (fun w => B.token.balance w manager) left last after).isSome

/-- **Rule 5, for one change of world**: while the token is being used through one of the
manager's calls other than a transfer, the manager's balance does not fall. -/
def OtherCallsKeepBalance (B : RuleBook) (move : Move) : Prop :=
  ∀ made role, move.use = some made → IsManagerCall role made → role.isTransfer = false →
    B.token.balance move.before manager ≤ B.token.balance move.after manager

/-- **Rule 6, for one change of world**: while the token is being used through one of the
manager's calls, no allowance from the manager grows. -/
def ManagerCallsRaiseNoAllowance (B : RuleBook) (move : Move) : Prop :=
  ∀ made role spender, move.use = some made → IsManagerCall role made →
    B.allowance move.after manager spender ≤ B.allowance move.before manager spender

/-- **Rule 7, for one call**: a `balanceOf` the manager asks about itself is answered with its
balance in the world that call started in. -/
def BalanceAnsweredTruly (B : RuleBook) (made : Call) : Prop :=
  IsBalanceQueryBy manager B.token.addr made →
    ∀ x, decodedWord? made.result = some x → x = B.token.balance made.start manager

/-- **Rules 2 to 7 on the manager's account**, over what code did from world `start` to world
`finish` (for a block: from the world it starts in to the world it ends in; for a call: from the
world it is sent in to the world it returns to). Rules 2, 3, 5 and 6 are about every change of
world along the way; rules 4 and 7 about every call. -/
structure RulesOver (B : RuleBook) (start : World) (items : List Item) (finish : World) : Prop where
  /-- Rule 2: the manager's balance falls only in the manager's or an allowed spender's use. -/
  debitBy : ∀ move ∈ movesOver B.token.addr start items finish, FallsOnlyInUse B move
  /-- Rule 3: an allowance from the manager grows only in the manager's use. -/
  approveBy : ∀ move ∈ movesOver B.token.addr start items finish, AllowanceGrowsOnlyByManager B move
  /-- Rule 4: a `transfer` sent by the manager takes at most its amount. -/
  transferMost : ∀ made inside after, Item.call made inside after ∈ everywhere items →
    TransferTakesAtMost B made inside after
  /-- Rule 5: the manager's other calls do not lower its balance. -/
  othersSafe : ∀ move ∈ movesOver B.token.addr start items finish, OtherCallsKeepBalance B move
  /-- Rule 6: the manager's calls raise none of its allowances. -/
  noAllowRaise : ∀ move ∈ movesOver B.token.addr start items finish,
    ManagerCallsRaiseNoAllowance B move
  /-- Rule 7: the manager's balance queries are answered truly. -/
  balanceTrue : ∀ made inside after, Item.call made inside after ∈ everywhere items →
    BalanceAnsweredTruly B made

/-- **Rules 2 to 7 in one block**, on the manager's account: over what the block did, from the
world it starts in to the world it ends in. -/
def RulesInBlock (B : RuleBook) {cfg : ChainConfig} (r : Block.Run cfg) : Prop :=
  RulesOver B (stateWorld r.parent.state) (blockDid r) (stateWorld r.post.state)

/-- **At the end of block `freshAt` the token records no allowance from the manager** to any spender
(rule 1 of the seven). -/
def NoAllowanceAt (B : RuleBook) (hist : History) (freshAt : Nat) : Prop :=
  ∀ (kIn : freshAt < hist.runs.length) (spender : Address),
    B.allowance (stateWorld hist.runs[freshAt].post.state) manager spender = 0

/-- **The token obeys the seven rules on the manager's account from the end of block `k`
through block `n`**: at the end of block `k` the manager has given no spender an allowance
(rule 1), and rules 2 to 7 hold in every block after `k` through `n`. -/
def ObeysRules (B : RuleBook) (hist : History) (k n : Nat) : Prop :=
  NoAllowanceAt B hist k ∧
    ∀ (i : Nat) (_ : i < hist.runs.length), k < i → i ≤ n → RulesInBlock B hist.runs[i]

/-! ## 4. The statement -/

/-- **Uniswap v4 solvency for a token that plays by the rules.** In every history under the
manager's forks at the end of whose block `freshAt` the manager is fresh, for every token with its
allowances (`RuleBook`), at every world seen in a later block `later` at which the manager is
locked: if the token obeys the seven rules on the manager's account from the end of block `freshAt`
through block `later`, then for any holders and any positions whose storage slots do not collide,
the manager is solvent in the token.

No premise is made about any hook, any caller, any other token, or the order of anything.

For a token with signed approvals or transfers (EIP-2612 `permit`, EIP-3009), whether it obeys
rules 2 and 3 on the manager's account also depends on nobody being able to sign as the manager.
The rules are stated without signature semantics, so that is part of "the token obeys the
rules", not a separate premise.

How each premise is accepted:

* `UnderManagerForks hist`: anyone can check it (a block's fork follows from its timestamp).
* `FreshAtBlockEnd hist freshAt`: anyone can check it (an account proof against the block's header).
* `Locked w` says where the conclusion is read; it holds at every block's end and at the start
  of every transaction.
* `ObeysRules`: anyone can check it, against the token's code: each rule is about how that code
  treats the manager's account whatever calls it. For a token whose code can be replaced, it is a
  claim about every version in force over the history.
* `NoSlotCollision`: virtually certain (it fails only if two of the hashes land within 8 slots
  of each other or of an end of the slot space).

**Proved** as `v4_solvent_by_rules_headline_native` in `Proof/SolvencyByRulesCallProof.lean`. -/
def v4_solvent_by_rules_headline : Prop :=
  ∀ -- The chain so far.
    (hist : History),
    UnderManagerForks hist →
    ∀ -- The token, with its allowances.
      (book : RuleBook)
      -- Two blocks of the history: the one at whose end the manager is read fresh, and a later one.
      (freshAt later : Nat)
      -- A world seen in the later block: its end, or the start of a call in it that succeeded.
      (seen : World),
      FreshAtBlockEnd hist freshAt → freshAt < later → ObservedIn hist later seen → Locked seen →
      ObeysRules book hist freshAt later →
      ∀ -- Any holders of claim tokens and any positions.
        (holders : Finset Address) (positions : Finset Pos),
        NoSlotCollision hist (listedPre book.token.addr holders positions) →
        Solvent book.token seen holders positions

/-! ## 5. How it follows from the solvency statement -/

/-- **Owed by the headline's proof: the rules give the solvency statement's token premise.** From
the rules and what the manager's code is known to do (every call it makes is one of the five kinds
or is static; no transaction is sent from its address): no allowance from the manager ever
grows (rules 1, 3, 6), so its balance falls only while it is itself using the token (rule 2),
which is only inside its transfers (rule 5), by no more than their amounts (rule 4).
Proved as `rulesGiveHonesty_native` in `Proof/SolvencyByRulesCallProof.lean`. -/
def RulesGiveHonesty : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (book : RuleBook) (freshAt later : Nat),
    FreshAtBlockEnd hist freshAt → ObeysRules book hist freshAt later →
    TokenHonest book.token hist (freshAt + 1) later

/-- **The statement follows from the solvency statement and the owed fact.** -/
theorem by_rules_of_solvency (solvency : v4_solvent_given_honesty) (gives : RulesGiveHonesty) :
    v4_solvent_by_rules_headline :=
  fun hist forks book freshAt later seen fresh after observed locked rules holders positions apart =>
    solvency hist forks book.token freshAt later seen fresh after observed locked
      (gives hist forks book freshAt later fresh rules) holders positions apart

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_solvent_by_rules_headline
#assurance_surface Blanc.V4.Headline.v4_solvent_by_rules_headline

-- For comparison: the rescinded frozen statement.
#assurance_surface Blanc.V4.v4_solvent_by_rules
