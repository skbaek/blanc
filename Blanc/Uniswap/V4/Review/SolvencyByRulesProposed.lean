import Blanc.Uniswap.V4.RuleBook
import Blanc.Uniswap.V4.Review.SolvencyProposed
import Blanc.Uniswap.V4.Review.SurfaceCheck

/-!
# Uniswap v4 solvency for a token that plays by the rules: restated (a draft for the user's review)

The statement this restates is `Blanc.V4.v4_solvent_by_rules` (`Blanc/Uniswap/V4/RuleBook.lean`),
frozen on 2026-11-30 and rescinded with the other frozen statements on 2026-12-04. Nothing here
is frozen, and the statement in section 4 is a **statement only**.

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

## What changed against the frozen statement

* **The same vocabulary as the other restated headlines**: the manager's forks, the manager fresh
  at a block's end, the observation, the hash premise, and the calls of what a block did. No
  place, point, visit or scan is on the surface.
* **The rules are read over what stands of the execution**, as the token premise of the solvency
  statement is. The frozen rules ranged over every executed transition, rolled back or not, with
  an exemption where a rollback restores a world.
* **Rule 4 is the solvency statement's own budget rule** (`within`), applied to each of the
  manager's transfers with that transfer's amount.
* **A call is told from a delegate call by its target, recipient, and `transfersValue`** (with
  `caller = none` admitting top-level calls), not by the opcode at the call site: in Jaune a
  `DELEGATECALL` keeps `target = some recipient` with `transfersValue = false`, whereas `CALL`,
  `CALLCODE`, and `STATICCALL` set `transfersValue = true`. A call the token makes to itself by
  `CALLCODE` therefore counts as a new use of the token by the token; the frozen statement did not
  count it. (My choice, to be reviewed.)

## How it relates to the solvency statement

It is a corollary: the seven rules, with what the manager's code is known to do, give the
solvency statement's token premise (`RulesGiveHonesty`, owed, stated in section 5), and the
conclusion is the solvency statement's. `by_rules_of_solvency` proves that step.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 0. The token and its allowances -/

/-- **A token with its allowances.** The same fields as the frozen tree's `Blanc.V4.RuleBook`,
copied here so that each is explained where a reader opens it. -/
structure RuleBook where
  /-- The token: its address, and its balances as read from storage. -/
  token : Token
  /-- **Where the token keeps its allowance table**: the accounts whose storage the allowances
  are read from. For an ordinary token this is the token's own address and nothing else, and the
  same goes for a token behind a proxy, whose storage is at the token's address. It is a list
  only because some tokens keep their tables in a separate storage contract; that contract is
  then what is listed. Holders and spenders are never listed here. -/
  allowanceReads : List Address
  /-- **The allowance `owner` has given `spender`** in a world: the token's ERC-20 allowance,
  read from the storage of the accounts in `allowanceReads`. The statement does not tie this to
  what the token's `allowance` function answers; it is whatever storage-recorded quantity the
  seven rules hold of. -/
  allowance : World → Address → Address → Nat
  /-- The allowances depend on the storage of the accounts in `allowanceReads` and on nothing
  else: two worlds that agree on that storage give the same allowances. -/
  allowance_local : ∀ w w', (∀ a ∈ allowanceReads, ∀ k,
      (w.state.get a).storage.get k = (w'.state.get a).storage.get k) →
    allowance w = allowance w'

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

/-- **The changes of world in a block**, from the world it starts in to the world it ends in. -/
def blockMoves (tok : Address) {cfg : ChainConfig} (r : Block.Run cfg) : List Move :=
  let (moves, last) := movesFrom tok none (stateWorld r.parent.state) (blockDid r)
  moves ++ [⟨last, stateWorld r.post.state, none⟩]

/-! ## 2. The calls the manager makes -/

/-- **A call is one of the manager's**, of the kind `role` says: sent by the manager's own code,
a call to the role's target, with the role's value and calldata. The five kinds are a token
`transfer`, a token `balanceOf` of the manager, a hook callback, an unlock callback to the
account that opened the session, and a plain payment of ether. -/
def IsManagerCall (role : Sent) (made : Call) : Prop :=
  let msg := made.message
  let cd := msg.context.calldata
  let target := fun a => msg.target = some a ∧ msg.context.recipient = a
  ∃ ctx, made.caller = some ctx ∧ ctx.recipient = manager ∧ msg.context.caller = manager ∧
    msg.kind = .call ∧
    match role with
    | .transfer currency recipient amount =>
      target currency ∧ currency ≠ 0 ∧ msg.context.isStatic = false ∧ msg.context.value = 0 ∧
        cd = (wordOf selTransfer).drop 28 ++ addrWord recipient ++ amount.toBytes
    | .balanceOf currency =>
      target currency ∧ currency ≠ 0 ∧ msg.context.isStatic = true ∧ msg.context.value = 0 ∧
        cd = (wordOf selBalanceOf).drop 28 ++ addrWord manager
    | .hook key callback =>
      target key.hooks ∧ msg.context.value = 0 ∧ calldataSelector cd = callback.selector ∧
        calldataKey cd 1 = key
    | .unlockCallback opener =>
      target opener ∧ opener = ctx.caller ∧ msg.context.value = 0 ∧
        calldataSelector cd = selector "unlockCallback(bytes)"
    | .payEther recipient amount => target recipient ∧ msg.context.value = amount ∧ cd = []

/-! ## 3. The rules -/

/-- **Rules 2 to 7 in one block**, on the manager's account. -/
structure RulesInBlock (B : RuleBook) {cfg : ChainConfig} (r : Block.Run cfg) : Prop where
  /-- Rule 2: the manager's balance falls only while the token is being used by the manager or
  by a spender the manager has given an allowance. -/
  debitBy : ∀ move ∈ blockMoves B.token.addr r,
    B.token.balance move.after manager < B.token.balance move.before manager →
    ∃ made, move.use = some made ∧
      (sentBy made = manager ∨ 0 < B.allowance move.before manager (sentBy made))
  /-- Rule 3: an allowance from the manager grows only while the token is being used by the
  manager. -/
  approveBy : ∀ move ∈ blockMoves B.token.addr r, ∀ spender,
    B.allowance move.before manager spender < B.allowance move.after manager spender →
    ∃ made, move.use = some made ∧ sentBy made = manager
  /-- Rule 4: during a `transfer` sent by the manager, its balance falls by no more than the
  amount; what falls during a transfer nested in it counts against the nested one. -/
  transferMost : ∀ made inside after, Item.call made inside after ∈ everywhere (blockDid r) →
    ∀ amount, transferBy? manager B.token.addr made = some amount →
      ∃ left last,
        within manager B.token.addr (fun w => B.token.balance w manager) amount made.start inside
            = some (left, last) ∧
          (fallTo (fun w => B.token.balance w manager) left last after).isSome
  /-- Rule 5: while the token is being used through one of the manager's calls other than a
  transfer, the manager's balance does not fall. -/
  othersSafe : ∀ move ∈ blockMoves B.token.addr r, ∀ made role, move.use = some made →
    IsManagerCall role made → role.isTransfer = false →
    B.token.balance move.before manager ≤ B.token.balance move.after manager
  /-- Rule 6: while the token is being used through one of the manager's calls, no allowance
  from the manager grows. -/
  noAllowRaise : ∀ move ∈ blockMoves B.token.addr r, ∀ made role spender, move.use = some made →
    IsManagerCall role made →
    B.allowance move.after manager spender ≤ B.allowance move.before manager spender
  /-- Rule 7: each `balanceOf` the manager asks about itself is answered with its balance in the
  world that call started in. -/
  balanceTrue : ∀ made inside after, Item.call made inside after ∈ everywhere (blockDid r) →
    IsBalanceQueryBy manager B.token.addr made →
      ∀ x, decodedWord? made.result = some x → x = B.token.balance made.start manager

/-- **The token obeys the seven rules on the manager's account from the end of block `k`
through block `n`**: at the end of block `k` the manager has given no spender an allowance
(rule 1), and rules 2 to 7 hold in every block after `k` through `n`. -/
def ObeysRules (B : RuleBook) (hist : History) (k n : Nat) : Prop :=
  (∀ (kIn : k < hist.runs.length) (spender : Address),
      B.allowance (stateWorld hist.runs[k].post.state) manager spender = 0) ∧
    ∀ (i : Nat) (_ : i < hist.runs.length), k < i → i ≤ n → RulesInBlock B hist.runs[i]

/-! ## 4. The statement -/

/-- **Uniswap v4 solvency for a token that plays by the rules.** In every history under the
manager's forks at the end of whose block `k` the manager is fresh, for every token with its
allowances (`RuleBook`), at every world observed in a later block `n` at which the manager is
locked: if the token obeys the seven rules on the manager's account from the end of block `k`
through block `n`, then for any holders and any positions whose storage slots do not collide,
the manager is solvent in the token.

No premise is made about any hook, any caller, any other token, or the order of anything.

For a token with signed approvals or transfers (EIP-2612 `permit`, EIP-3009), whether it obeys
rules 2 and 3 on the manager's account also depends on nobody being able to sign as the manager.
The rules are stated without signature semantics, so that is part of "the token obeys the
rules", not a separate premise.

How each premise is accepted:

* `UnderManagerForks hist`: anyone can check it (a block's fork follows from its timestamp).
* `FreshAtBlockEnd hist k`: anyone can check it (an account proof against the block's header).
* `Locked w` says where the conclusion is read; it holds at every block's end and at the start
  of every transaction.
* `ObeysRules`: anyone can check it, against the token's code: each rule is about how that code
  treats the manager's account whatever calls it. For a token whose code can be replaced, it is a
  claim about every version in force over the history.
* `NoSlotCollision`: virtually certain (it fails only if two of the hashes land within 8 slots
  of each other or of an end of the slot space).

**Statement only**: see the file header. -/
def v4_solvent_by_rules_headline : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (B : RuleBook) (k n : Nat) (w : World),
    FreshAtBlockEnd hist k → k < n → ObservedIn hist n w → Locked w →
    ObeysRules B hist k n →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      NoSlotCollision hist (listedPre B.token.addr holders positions) →
      Solvent B.token w holders positions

/-! ## 5. How it follows from the solvency statement -/

/-- **Owed, statement only: the rules give the solvency statement's token premise.** From the
rules and what the manager's code is known to do (every call it makes is one of the five kinds
or is static; no transaction is sent from its address): no allowance from the manager ever
grows (rules 1, 3, 6), so its balance falls only while it is itself using the token (rule 2),
which is only inside its transfers (rule 5), by no more than their amounts (rule 4). -/
def RulesGiveHonesty : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (B : RuleBook) (k n : Nat),
    FreshAtBlockEnd hist k → ObeysRules B hist k n → TokenHonest B.token hist (k + 1) n

/-- **The statement follows from the solvency statement and the owed fact.** -/
theorem by_rules_of_solvency (solvency : v4_solvent_given_honesty) (gives : RulesGiveHonesty) :
    v4_solvent_by_rules_headline :=
  fun hist forks B k n w fresh later observed locked rules holders positions apart =>
    solvency hist forks B.token k n w fresh later observed locked
      (gives hist forks B k n fresh rules) holders positions apart

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_solvent_by_rules_headline
#assurance_surface Blanc.V4.Headline.v4_solvent_by_rules_headline

-- For comparison: the rescinded frozen statement.
#assurance_surface Blanc.V4.v4_solvent_by_rules
