import Blanc.Uniswap.V4.Withdrawal
import Blanc.Uniswap.V4.Review.SolvencyByRulesProposed
import Blanc.Uniswap.V4.Review.Edited.Owner

/-!
# Uniswap v4 withdrawal by a liquidity provider: restated (a draft for the user's review)

The statement this restates is the withdrawal draft `Blanc.V4.v4_withdraws` /
`Blanc.V4.v4_withdraws_tx` (`Blanc/Uniswap/V4/Withdrawal.lean`), which was never frozen and is not
proved. Nothing here is frozen, and the statements in section 7 are **statements only**.

## What it says (unchanged in substance)

Take a position token of Uniswap's position manager whose position holds liquidity, an amount
from nothing up to all of its liquidity, and a recipient. There is a withdrawal request for them,
fixed by the token, the amount and the recipient: `modifyLiquidities` with a decrease and a take of
the pair (`Lp.withdrawal`). At any moment of the history at which the manager is locked and no
request is in progress, an account that may act on the token can send it, and the call succeeds. The
recipient is paid, in each currency in which something is owed, exactly what the token is owed
for that part. When the call returns, the token's liquidity is lower by exactly the amount, and
the fees owed to the token are counted afresh from the removal. The transaction form says the
same of a transaction that carries the request.

## What changed against the earlier draft

* **The same vocabulary as the approved headlines.** The history is taken up at a block's end at
  which the manager is fresh (`FreshAtBlockEnd`), under the manager's forks; the moment is a world
  observed in a later block (`ObservedIn`); the run of the withdrawal is read through the call view
  (`Call`, `Item`, `rootDid`). No place, point or visit is on the surface.
* **The position manager's code is taken at a block's end** (`PosmPlacedAtBlockEnd`), shown by an
  account proof as the manager's freshness is, instead of being read at the moment
  (`Lp.Eligible.placed`, the old fallback). That it is still there at the moment is a fact to
  prove.
* **Each item of the statement is on its own line, with a comment** saying what it is and, for a
  premise that could fail, how it is met in practice. The other fields of `Lp.Eligible` are listed
  as premises of their own, and the conclusion is listed conjunct by conjunct.
* **The token premise is the rules** (`ObeysRules`, approved with `v4_solvent_by_rules_headline`),
  not the token's honesty over the history. The rules are checked against a token's code, which is
  also how the statement will be applied to a real token. They are asked over the history after
  the fresh block's end and over the withdrawal call itself (`RulesOver`: rules 2 to 7 over any
  stretch of execution; `rulesInBlock_iff` shows that over a block they are `RulesInBlock`).
* **The hash premise** is in the slot-distance form of the approved headlines, for each of the two
  contracts: everything it hashed in the history and in the call, the words the withdrawal reads,
  and its constants are more than 8 slots apart and clear of its plain slots (`SlotsApart`; for the
  manager's history part, `managerHashed_eq` shows it is the approved premise's list).
* **The run is read as the calls the two contracts made** (`ownCalls`): each call made by the
  manager's or the position manager's code, and what was inside it when its callee is one of the
  two contracts. The payments are the calls the manager's takes made; the removal is the position
  manager's call of `modifyLiquidity`. What a failed call's code did is not in the call view, so
  every call listed inside a run that succeeded stands.
* **One conclusion**: the earlier draft's `Lp.Paid` and its liquidity at the return, together; the
  weaker lemma targets are left out. Two conjuncts of the old `Lp.Removed` are dropped: that the
  removal succeeded (the run would not return otherwise) and the liquidity just after it (the
  liquidity when the call returns is what the provider is left with).

## What is kept

The position manager's vocabulary and the request (`Lp.position`, `Lp.owed`,
`Lp.withdrawal`, `Lp.Sends`, ... in `Withdrawal.lean`, read from storage at the moment, with no
points); the gas figure `G`, a parameter until the walk of the position manager delivers it; the
stated depth; and what is asked of outside code (a paying call cooperates; the subscriber, if any,
answers).
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 1. The same seven rules, over any stretch of execution -/

/-- **The changes of world from `start`, along what code did, to `finish`.** -/
def movesOver (tok : Address) (start : World) (items : List Item) (finish : World) : List Move :=
  let (moves, last) := movesFrom tok none start items
  moves ++ [⟨last, finish, none⟩]

/-- **Rules 2 to 7 on the manager's account**, over what code did from world `start` to world
`finish` (for a block: from the world it starts in to the world it ends in; for a call: from the
world it is sent in to the world it returns to). -/
structure RulesOver (B : RuleBook) (start : World) (items : List Item) (finish : World) : Prop where
  debitBy : ∀ move ∈ movesOver B.token.addr start items finish,
    B.token.balance move.after manager < B.token.balance move.before manager →
    ∃ made, move.use = some made ∧
      (sentBy made = manager ∨ 0 < B.allowance move.before manager (sentBy made))
  approveBy : ∀ move ∈ movesOver B.token.addr start items finish, ∀ spender,
    B.allowance move.before manager spender < B.allowance move.after manager spender →
    ∃ made, move.use = some made ∧ sentBy made = manager
  transferMost : ∀ made inside after, Item.call made inside after ∈ everywhere items →
    ∀ amount, transferBy? manager B.token.addr made = some amount →
      ∃ left last,
        within manager B.token.addr (fun w => B.token.balance w manager) amount made.start inside
            = some (left, last) ∧
          (fallTo (fun w => B.token.balance w manager) left last after).isSome
  othersSafe : ∀ move ∈ movesOver B.token.addr start items finish, ∀ made role,
    move.use = some made → IsManagerCall role made → role.isTransfer = false →
    B.token.balance move.before manager ≤ B.token.balance move.after manager
  noAllowRaise : ∀ move ∈ movesOver B.token.addr start items finish, ∀ made role spender,
    move.use = some made → IsManagerCall role made →
    B.allowance move.after manager spender ≤ B.allowance move.before manager spender
  balanceTrue : ∀ made inside after, Item.call made inside after ∈ everywhere items →
    IsBalanceQueryBy manager B.token.addr made →
      ∀ x, decodedWord? made.result = some x → x = B.token.balance made.start manager

/-- The rules over a block are the rules of the approved statement (`RulesInBlock`). -/
theorem rulesInBlock_iff (B : RuleBook) {cfg : ChainConfig} (r : Block.Run cfg) :
    RulesInBlock B r ↔
      RulesOver B (stateWorld r.parent.state) (blockDid r) (stateWorld r.post.state) :=
  ⟨fun h => ⟨h.debitBy, h.approveBy, h.transferMost, h.othersSafe, h.noAllowRaise, h.balanceTrue⟩,
    fun h => ⟨h.debitBy, h.approveBy, h.transferMost, h.othersSafe, h.noAllowRaise, h.balanceTrue⟩⟩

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
/-- **The withdrawal's removals**: the position manager's calls of the manager's `modifyLiquidity`. -/
noncomputable def removalsIn (run : Item) : List CallMade :=
  (callsAmong (ownCalls [run])).filter fun c => decide (ByPosmToManager selModifyLiquidity c.call)

/-! ## 3. The outcome -/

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

/-- The payment on side `i`: of what the token is owed there, in its currency. -/
def Pays (R : Fin 2 → RuleBook) (w : World) (t : U256) (x : Nat) (r : Address) (i : Fin 2)
    (c : CallMade) : Prop :=
  if Lp.currency w t i = 0 then PaysEther c r (Lp.owed w t x i)
  else PaysToken (R i) c r (Lp.owed w t x i)

/-! ## 4. What is asked of outside code -/

/-- **A paying call on side `i`**: a call made by a take of side `i`'s currency, to code other
than the two contracts: to the recipient for ether, to the currency for a token. -/
def PaymentOn (run : Item) (w : World) (t : U256) (r : Address) (i : Fin 2) (c : CallMade) : Prop :=
  (∃ take ∈ takesIn run,
    calldataWord take.call.message.context.calldata 0 = (Lp.currency w t i).toU256.toNat ∧
    c ∈ callsAmong take.inside) ∧
  ¬ Lp.Ours c.call.message.context ∧
  c.call.message.context.recipient = (if Lp.currency w t i = 0 then r else Lp.currency w t i)

/-- **What is asked of a paying call** (on condition): if it is given at least `g i` gas and `d i`
depth, is not static and, for a token, finds the manager holding at least the amount, then it
succeeds within `g i` gas; for a token its reply is accepted and the recipient is credited exactly
the amount across it; and every delta in the manager is as it was. -/
def Cooperates (R : Fin 2 → RuleBook) (w : World) (t : U256) (r : Address) (g d : Fin 2 → Nat)
    (i : Fin 2) (c : CallMade) : Prop :=
  let m := c.call.message
  let amount := if Lp.currency w t i = 0 then m.context.value.toNat
    else calldataWord m.context.calldata 1
  g i ≤ m.gas → d i ≤ m.context.depthLeft → m.context.isStatic = false →
    (Lp.currency w t i ≠ 0 → amount ≤ (R i).token.balance c.call.start manager) →
    ∃ out gl sg w' sub tr, c.call.result = .ok (.success out gl sg w' sub tr) ∧ m.gas ≤ gl + g i ∧
      (Lp.currency w t i ≠ 0 →
        Lp.Accepted out ∧ (R i).token.balance w' r = (R i).token.balance c.call.start r + amount) ∧
      ∀ a cur, delta w' a cur = delta c.call.start a cur

/-- **The notice to the token's subscriber**: the position manager's call to the subscriber,
which is neither contract. -/
def Notice (w : World) (t : U256) (c : CallMade) : Prop :=
  (∃ ctx, c.call.caller = some ctx ∧ Lp.RunsPosm ctx) ∧ ¬ Lp.Ours c.call.message.context ∧
    c.call.message.context.recipient = Lp.subscriber w t

/-- **What is asked of the subscriber**: given at least `gs` gas and `ds` depth, not static, it
returns successfully within `gs` and leaves every delta in the manager as found. -/
def SubscriberAnswers (gs ds : Nat) (c : CallMade) : Prop :=
  let m := c.call.message
  gs ≤ m.gas → ds ≤ m.context.depthLeft → m.context.isStatic = false →
    ∃ out gl sg w' sub tr, c.call.result = .ok (.success out gl sg w' sub tr) ∧ m.gas ≤ gl + gs ∧
      ∀ a cur, delta w' a cur = delta c.call.start a cur

/-- **What is asked of outside code in a run**: every paying call cooperates and the notice is
answered; nothing is asked of any other call. -/
def OutsideCooperates (R : Fin 2 → RuleBook) (w : World) (t : U256) (r : Address)
    (g d : Fin 2 → Nat) (gs ds : Nat) (run : Item) : Prop :=
  ∀ c ∈ callsAmong (ownCalls [run]),
    (∀ i, PaymentOn run w t r i c → Cooperates R w t r g d i c) ∧
      (Notice w t c → SubscriberAnswers gs ds c)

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

/-! ## 6. The position manager in place -/

/-- **The position manager is in place at the end of block `j`**: its code there is the certified
runtime. An account proof of it against the block's state root shows it (its code hash). -/
def PosmPlacedAtBlockEnd (hist : History) (j : Nat) : Prop :=
  ∃ inHist : j < hist.runs.length, hist.runs[j].post.state.getCode Posm.addr = Posm.code

/-! ## 7. The statements -/

/-- **Uniswap v4: a liquidity provider can withdraw** (the call form). In every history under the
manager's forks, at the end of whose block `k` the manager is fresh and at the end of whose block
`j` the position manager is in place, at every world `w` observed in a block `n` after both at
which neither contract is in the middle of a session: for every position token, sender that may
act on it, amount up to the token's liquidity and recipient that meet the premises below; for every
rule book of each currency that is a token; for every gas and depth the outside code is to be
given; and for every call that sends the withdrawal request for them from that sender in `w` with
at least the stated gas and depth: the call enters code, and if the tokens obey the rules over the
call, the hashes are apart, and the outside code the call reaches answers as asked, then the call
returns, the recipient is paid exactly what the token is owed, and the token's liquidity is lower by
exactly the amount.

Each item is on its own line, with a comment above it saying what it is and, for a premise that
could fail, how it is met in practice.

**Statement only**: `G` is a parameter until the walk of the position manager delivers the gas
figure. -/
def v4_withdraws_headline (G : Lp.GasFigure) : Prop :=
  -- The history: blocks as Jaune runs them.
  ∀ (hist : History),
    -- Every block of the history ran under one of the forks the manager has run under since it
    -- was deployed: Cancun, Prague, Osaka, BPO1, BPO2.
    -- How it is met: by reading; a block's fork follows from its timestamp. (A history that runs
    -- into a later fork is outside the statement until the list grows.)
    UnderManagerForks hist →
  ∀ (k j n : Nat) (w : World),
    -- At the end of block `k` the manager is fresh: its code is the certified runtime, and every
    -- storage slot but its owner's is zero.
    -- How it is met: once, by an account proof (`eth_getProof`) for the manager at the end of the
    -- block it was deployed in, checked against the state root in that block's header. Done for
    -- block 21,688,329 (Plans `evidence/blanc-uniswap-line-v1/account-proof-20261203/`).
    FreshAtBlockEnd hist k →
    -- At the end of block `j` the position manager's code is the certified runtime.
    -- How it is met: once, by an account proof of its code hash, the same way. Done for block
    -- 21,689,089 (same evidence).
    PosmPlacedAtBlockEnd hist j →
    -- The moment is in a block after both.
    k < n →
    j < n →
    -- `w` is a world observed in block `n`: the world at its end, or the world a call of the block
    -- that ran code and succeeded started in. The withdrawal call is sent in `w`.
    ObservedIn hist n w →
    -- At `w` the manager is locked: no session of the manager is in progress.
    -- How it is met: at a block's end it holds by definition (transient storage is empty there).
    -- Inside a block, by where the call is sent from: not from inside a session of the manager
    -- (an `unlock` in progress), where the manager would refuse it.
    Locked w →
    -- At `w` no request of the position manager is in progress.
    -- How it is met: at a block's end, by definition, as the lock. Inside a block, by not sending
    -- from inside a request of the position manager (such as its subscriber's notice), where the
    -- position manager would refuse it.
    Lp.NoRequest w →
  ∀ (t : U256) (a r : Address) (x : Nat),
    -- The sender `a` may act on position token `t`, by the position manager's own check
    -- (`_isApprovedOrOwner`): `t` exists (it has an owner), `a` is not the zero address, and `a` is
    -- the owner of `t`, the address approved for `t`, or an operator the owner approved for all
    -- its tokens.
    -- How it is met: by the provider's action: send from the owner's account, or approve the sending
    -- account first (`ownerOf`, `getApproved` and `isApprovedForAll` show who may).
    Lp.ApprovedOrOwner w a t →
    -- The token's position holds liquidity.
    -- How it is met: by reading (`getPositionLiquidity(t)` on the position manager).
    0 < Lp.liquidity w t →
    -- The amount `x` is at most the token's liquidity.
    -- How it is met: by the provider's choice of `x`.
    x ≤ Lp.liquidity w t →
    -- The recipient `r` is neither contract, nor `1` or `2` (which the position manager reads as
    -- "the caller" and "the position manager itself").
    -- How it is met: by the provider's choice of `r`.
    Lp.Admits r →
    -- The pool's hook has no callback at removal time: bits 8 and 9 of the hook's address are
    -- clear. (A hook with such a callback can refuse a removal, so its pools are left out.)
    -- How it is met: by reading the pool's key, which is fixed when the pool is created.
    Lp.NoRemovalHook (Lp.poolKey w t) →
    -- Neither currency of the pool is one of the two contracts.
    -- How it is met: by reading the pool's key.
    (∀ i, Lp.currency w t i ≠ manager ∧ Lp.currency w t i ≠ Posm.addr) →
    -- If the token has a subscriber, the position manager can call it: it is neither contract,
    -- and it has code.
    -- How it is met: by reading (`subscriber(t)`, and the code at that address). The owner can
    -- also unsubscribe before withdrawing.
    (Lp.hasSubscriber w t = true → Lp.SubscriberCallable w t) →
    -- What the token is owed on each side for `x` (the principal for removing `x` at the pool's
    -- current price, rounded down, plus all its fees owed) fits the manager's signed 128-bit
    -- amounts.
    -- How it is met: by reading, or by this argument: by the solvency headlines the manager holds
    -- at least what it owes the token, so this holds whenever the manager holds less than `2^127`
    -- of the currency: for ether always (about `2^87` wei exist), and for a token whenever its
    -- supply is below `2^127` base units.
    (∀ i, Lp.owed w t x i < 2 ^ 127) →
  ∀ (R : Fin 2 → RuleBook),
    -- For each currency that is a token, `R i` is a rule book for it: the token, and how its
    -- allowances are read.
    (∀ i, Lp.currency w t i ≠ 0 → (R i).token.addr = Lp.currency w t i) →
    -- Each token obeys the rules over the history: none of the manager's allowances is set at the
    -- end of block `k`, and each later block up to `n` keeps rules 2 to 7 (the manager's balance
    -- falls only through its own use, its transfers move at most their amounts, its balance
    -- queries answer truly, ...).
    -- How it is met: once per token, by a proof about the token's bytecode that every execution of
    -- it keeps the rules, and that its allowances start at zero and are raised only by an approval
    -- the owner sends (the manager sent none by the end of block `k`).
    (∀ i, Lp.currency w t i ≠ 0 → ObeysRules (R i) hist k n) →
    -- If a currency is ether: in each block from `k + 1` on, the ether in existence plus the
    -- withdrawals the block pays is below `2^256`.
    -- How it is met: virtually certain. About `2^87` wei exist; reaching `2^256` would take more
    -- than `2^160` times all the ether there is.
    ((∃ i, Lp.currency w t i = 0) → EtherFitsFrom hist (k + 1)) →
  -- The gas and depth the provider undertakes to give outside code: `g i` and `d i` to the paying
  -- call on side `i`, `gs` and `ds` to the subscriber's notice.
  ∀ (g d : Fin 2 → Nat) (gs ds : Nat) (f : Frame),
    -- `f` sends the withdrawal request for `t`, `x` and `r` from `a` in `w`: a plain call to the
    -- position manager running its code, with the request as its data, no value, not static, under
    -- one of the manager's forks.
    -- How it is met: by the provider's action: the request is fixed by `t`, `x` and `r`
    -- (`modifyLiquidities` with a decrease of `x` and a take of the pair to `r`).
    Lp.Sends f a (Lp.withdrawal w t x r) w →
    -- The call carries at least the gas figure.
    -- How it is met: by the provider's action, setting the gas.
    G f.message.context.block.fork (Lp.hasSubscriber w t) g gs ≤ f.message.gas →
    -- The call has at least the stated depth left.
    -- How it is met: a transaction's call has 1024 frames of depth, which is enough whenever each
    -- `d i` is at most 1020 and `ds` at most 1021.
    Lp.withdrawDepth d ds ≤ f.message.context.depthLeft →
  -- The call enters code; its run is `root`.
  ∃ root, Lp.root f = some root ∧
    -- Each token obeys rules 2 to 7 over the call too.
    -- How it is met: by the same proof about the token's bytecode.
    (∀ i, Lp.currency w t i ≠ 0 → RulesOver (R i) w [rootDid root] (settledWorld root)) →
    -- For each of the two contracts, what it hashed in the history and in the call, the storage
    -- words the withdrawal reads, and its constants are more than 8 slots apart, clear of its
    -- plain slots, and clear of the top of the slot space.
    -- How it is met: virtually certain. It fails only if two of the contracts' hashes land within
    -- 8 of each other. Taking Keccak-256 as random, with even `2^60` hashes (far more than were
    -- ever computed) the chance is below `2^-132`; making it happen on purpose is a near-collision
    -- of Keccak-256, about `2^126` hash computations.
    WithdrawalSlotsApart hist w t a [rootDid root] →
    -- The outside code the call reaches answers as asked, when it is given the stated gas and
    -- depth: each paying call (the token's `transfer` to `r`, or the ether sent to `r`) succeeds
    -- within `g i` when the manager holds enough, for a token with a reply the manager accepts
    -- and crediting `r` exactly the amount, and leaves the manager's books as it found them; and
    -- the subscriber's notice, if any, returns within `gs` and leaves the manager's books as it
    -- found them.
    -- How it is met: for a token, from its code (a plain ERC-20 `transfer` does this; a token that
    -- takes a fee on transfer does not, and is outside the statement); for ether, by the
    -- provider's choice of recipient (an account without code always accepts; a contract must
    -- accept within `g i`); for the subscriber, by the owner, who set it and can unsubscribe.
    OutsideCooperates R w t r g d gs ds (rootDid root) →
  -- The token's position.
  let p := Lp.position w t
  ∃ (w' : World) (removal : CallMade),
    -- 1. The call returns successfully, to the world `w'`.
    Lp.returned? root = some w' ∧
    -- 2. The manager is locked again.
    Locked w' ∧
    -- 3. No request of the position manager is in progress.
    Lp.NoRequest w' ∧
    -- 4. The recipient is paid exactly what the token is owed for `x`, once on each side on which
    --    something is owed, side 0 first: in ether by a call carrying the value; in a token by a
    --    `transfer` that succeeded with a reply the manager accepts and across which the
    --    recipient's balance rose by exactly the amount.
    List.Forall₂ (Pays R w t x r) (Lp.owedSides w t x) (paymentsIn (rootDid root)) ∧
    -- 5. The position manager called the manager's `modifyLiquidity` exactly once.
    removalsIn (rootDid root) = [removal] ∧
    -- 6. If liquidity remains, that call left the position's fee snapshot at the growth inside its
    --    range on each side: the fees owed to it count afresh from there (those before were paid
    --    in 4).
    (x < Lp.liquidity w t →
      ∀ i, positionLast removal.after p i = feeGrowthInsideAt removal.after p.key i p.lo p.hi) ∧
    -- 7. When the call returns, the token's liquidity is lower by exactly `x`.
    Lp.liquidity w' t = Lp.liquidity w t - x

/-- **What a block in progress has done so far**: the top-level calls of its pre-execution calls
and its earlier transactions, in order. -/
def didSoFar {hist : History} (h : Lp.Ahead hist) : List Item :=
  (h.pre.roots ++ h.txs.roots).map rootDid

/-- **Uniswap v4: a liquidity provider can withdraw** (the transaction form). The call form's
claim, for a transaction: in every history under the manager's forks, at the end of whose block `k`
the manager is fresh and at the end of whose block `j` the position manager is in place, and every
block in progress on it, for every token, sender, amount and recipient that meet the premises where
the next transaction starts, and every fee-market transaction from that sender carrying the
withdrawal request that the block admits, with gas enough after its intrinsic cost: the transaction
is prepared and its top-level call enters code; and if the tokens obey the rules over the block so
far and the transaction, the hashes are apart, and the outside code it reaches answers as asked,
then the transaction runs and the withdrawal is made. Neither lock is asked about: both are clear
when a transaction starts.

Items that are also in the call form are met as there.

**Statement only**: as the call form. -/
def v4_withdraws_tx_headline (G : Lp.GasFigure) : Prop :=
  -- The history, its forks, the manager fresh at the end of block `k`, the position manager in
  -- place at the end of block `j`: as in the call form.
  ∀ (hist : History),
    UnderManagerForks hist →
  ∀ (k j : Nat),
    FreshAtBlockEnd hist k →
    PosmPlacedAtBlockEnd hist j →
  -- A block in progress on the history: any block under one of the manager's forks, whose system
  -- calls before its transactions, and its first transactions, have run from the state the history
  -- ends in.
  ∀ (h : Lp.Ahead hist),
  -- The world where the block's next transaction starts.
  let w := stateWorld h.state
  ∀ (t : U256) (a r : Address) (x : Nat),
    -- The token, the sender, the amount and the recipient, at `w`: as in the call form.
    Lp.ApprovedOrOwner w a t →
    0 < Lp.liquidity w t →
    x ≤ Lp.liquidity w t →
    Lp.Admits r →
    Lp.NoRemovalHook (Lp.poolKey w t) →
    (∀ i, Lp.currency w t i ≠ manager ∧ Lp.currency w t i ≠ Posm.addr) →
    (Lp.hasSubscriber w t = true → Lp.SubscriberCallable w t) →
    (∀ i, Lp.owed w t x i < 2 ^ 127) →
  ∀ (R : Fin 2 → RuleBook),
    -- The rule books: as in the call form.
    (∀ i, Lp.currency w t i ≠ 0 → (R i).token.addr = Lp.currency w t i) →
    -- Each token obeys the rules over the whole history after block `k`, and over what the block in
    -- progress has done so far.
    -- How it is met: by the same proof about the token's bytecode.
    (∀ i, Lp.currency w t i ≠ 0 →
      ObeysRules (R i) hist k (hist.runs.length - 1) ∧
        RulesOver (R i) (stateWorld hist.now.state) (didSoFar h) w) →
    -- If a currency is ether: the ether in existence fits, as in the call form, and also at the end
    -- of the history.
    -- How it is met: virtually certain, as in the call form.
    ((∃ i, Lp.currency w t i = 0) →
      EtherFitsFrom hist (k + 1) ∧ totalEther hist.now.state < 2 ^ 256) →
  -- The gas and depth for outside code, as in the call form; the transaction, and what the block
  -- makes of it.
  ∀ (g d : Fin 2 → Nat) (gs ds : Nat) (tx : Jaune.Transaction) (adm : Transaction.Admitted),
    -- The block admits the transaction as its next one (its signature, nonce, fee and gas are good
    -- there).
    -- How it is met: by the provider, who signs and sends it; a transaction in a block was
    -- admitted.
    Transaction.admit h.block h.state h.txs.final.toBlockOutput tx h.earlier.length = .ok adm →
    -- Its sender is `a`.
    adm.sender = a →
    -- It is a fee-market (EIP-1559) transaction.
    -- How it is met: by the provider's choice (what wallets send by default).
    Lp.FeeMarket tx →
    -- It is sent to the position manager, with no value, and the withdrawal request as its data.
    -- How it is met: by the provider's action.
    Lp.Carries tx (Lp.withdrawal w t x r) →
    -- Its gas, less its intrinsic cost, covers the gas figure.
    -- How it is met: by the provider's action, setting the gas limit.
    G h.block.fork (Lp.hasSubscriber w t) g gs ≤
      (allocateEvmGas h.block.rules tx.gasLimit adm.intrinsicGas).executionGas →
    -- The stated depth fits in a transaction's 1024 frames.
    -- How it is met: whenever each `d i` is at most 1020 and `ds` at most 1021.
    Lp.withdrawDepth d ds ≤ 1024 →
  -- The transaction is prepared (its nonce and fee taken), and its top-level call `f` enters code;
  -- its run is `root`.
  ∃ (prep : Transaction.Prepared) (f : Frame) (root : Root),
    Lp.Prepares h.block h.state tx adm prep f ∧ Lp.topRoot f = some root ∧
    -- Over the transaction, too, each token obeys rules 2 to 7: as in the call form.
    (∀ i, Lp.currency w t i ≠ 0 → RulesOver (R i) w [rootDid root] (settledWorld root)) →
    -- The hashes are apart, over the history, the block so far and the transaction: as in the call
    -- form.
    WithdrawalSlotsApart hist w t a (didSoFar h ++ [rootDid root]) →
    -- The outside code the transaction reaches answers as asked: as in the call form.
    OutsideCooperates R w t r g d gs ds (rootDid root) →
  -- The token's position.
  let p := Lp.position w t
  ∃ (run : _) (bout : _) (w' : World) (removal : CallMade),
    -- The transaction runs, and its top-level call's run is `root`.
    Transaction.run h.block h.state h.txs.final.toBlockOutput tx h.earlier.length = .ok (run, bout) ∧
    run.message.enteredRoot = some root ∧
    -- 1 to 7, as in the call form.
    Lp.returned? root = some w' ∧
    Locked w' ∧
    Lp.NoRequest w' ∧
    List.Forall₂ (Pays R w t x r) (Lp.owedSides w t x) (paymentsIn (rootDid root)) ∧
    removalsIn (rootDid root) = [removal] ∧
    (x < Lp.liquidity w t →
      ∀ i, positionLast removal.after p i = feeGrowthInsideAt removal.after p.key i p.lo p.hi) ∧
    Lp.liquidity w' t = Lp.liquidity w t - x

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_withdraws_headline
#assert_surface_clean Blanc.V4.Headline.v4_withdraws_tx_headline
#assurance_surface Blanc.V4.Headline.v4_withdraws_headline
#assurance_surface Blanc.V4.Headline.v4_withdraws_tx_headline

-- For comparison: the earlier draft.
#assurance_surface Blanc.V4.v4_withdraws
