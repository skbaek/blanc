import Blanc.Uniswap.V4.Withdrawal
import Blanc.Uniswap.V4.Review.SolvencyByRulesProposed
import Blanc.Uniswap.V4.Review.Edited.Owner

/-!
# Uniswap v4 withdrawal by a liquidity provider: restated (a draft for the user's review)

The statement this restates is the withdrawal draft `Blanc.V4.v4_withdraws_tx`
(`Blanc/Uniswap/V4/Withdrawal.lean`), which was never frozen and is not proved. Nothing here is
frozen, and the statement in section 7 is a **statement only**.

## What it says

At the start of any transaction, wherever it lands in a block, a transaction that carries the
withdrawal request for a position token, an amount up to the token's liquidity and a recipient,
sent by an account that may act on the token, runs: the recipient is paid exactly what the token is
owed for that amount in each currency in which something is owed, the token's liquidity is lower by
exactly the amount, and the fees owed to it count afresh. The request is fixed by the token, the
amount and the recipient: `modifyLiquidities` with a decrease and a take of the pair
(`Lp.withdrawal`).

## How it is laid out (principle 14)

The premises come in the order a reader can settle them:

1. **Before the moment**: the history's forks; the two contracts at past block ends; the token's
   pool, read at a past block's end, and that pool's key; the tokens' rules over the history; the
   ether in existence; the recipient.
2. **The moment**: the start of a transaction in a block in progress, and what holds there, each
   premise either controlled by named actors or a named failure mode checked at the moment; then
   the transaction itself.
3. **The transaction's run**: what is asked of the tokens, the recipient and the subscriber in it,
   and the hash premise.

Each premise's comment says what it is and how it is met.

## What changed against the previous version of this draft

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
  (and `∃ prep f root, … ∧ Lp.topRoot f = some root ∧ P → Q`), which Lean parses as
  `∃ root, (Lp.root f = some root ∧ P) → Q`: any other `root` makes it true, so those versions
  were trivially true. The statement now reads
  `(Lp.topRoot f).isSome ∧ ∀ root, Lp.topRoot f = some root → P → Q`.
* Kept from the previous version: the position manager's code at a block's end
  (`PosmPlacedAtBlockEnd`); the rules as the token premise (`ObeysRules`, `RulesOver`); the
  slot-distance hash premise for both contracts; the run read as the calls the two contracts made
  (`ownCalls`); the seven conjuncts of the conclusion; Uniswap's names for the token's owner
  (`Lp.owner`, `Lp.ApprovedOrOwner`).

## What is kept from `Withdrawal.lean`

The position manager's vocabulary and the request (`Lp.position`, `Lp.owed`, `Lp.withdrawal`, ...,
read from storage at the moment, with no points); the block in progress and the transaction's
preparation (`Lp.Ahead`, `Lp.Prepares`, `Lp.topRoot`); the gas figure `G`, a parameter until the
walk of the position manager delivers it; the stated depth.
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

/-- **The paying calls on side `i` answer as asked**: every paying call on side `i` in the run
cooperates (`Cooperates`). Nothing is asked of any other call. -/
def PaymentsAnswer (R : Fin 2 → RuleBook) (w : World) (t : U256) (r : Address) (g d : Fin 2 → Nat)
    (i : Fin 2) (run : Item) : Prop :=
  ∀ c ∈ callsAmong (ownCalls [run]), PaymentOn run w t r i c → Cooperates R w t r g d i c

/-- **The notice to the token's subscriber is answered as asked**: every notice in the run is
answered (`SubscriberAnswers`). -/
def NoticeAnswered (w : World) (t : U256) (gs ds : Nat) (run : Item) : Prop :=
  ∀ c ∈ callsAmong (ownCalls [run]), Notice w t c → SubscriberAnswers gs ds c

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

/-! ## 6. What is read at a past block's end -/

/-- **The position manager is in place at the end of block `j`**: its code there is the certified
runtime. An account proof of it against the block's state root shows it (its code hash). -/
def PosmPlacedAtBlockEnd (hist : History) (j : Nat) : Prop :=
  ∃ inHist : j < hist.runs.length, hist.runs[j].post.state.getCode Posm.addr = Posm.code

/-- **Currency `i` of pool `K`**: `currency0` on side 0, `currency1` on side 1. -/
def currencyOf (K : PoolKey) (i : Fin 2) : Address :=
  if i = 0 then K.currency0 else K.currency1

/-- A token's currency on side `i` is that of its pool. -/
theorem currency_eq_currencyOf (w : World) (t : U256) (i : Fin 2) :
    Lp.currency w t i = currencyOf (Lp.poolKey w t) i :=
  rfl

/-- **Position token `t` is in pool `K` at the end of block `m`**: it exists there (it has an
owner), and the position manager files it under the pool key `K`. Anyone can read both there
(`ownerOf(t)`, `getPoolAndPositionInfo(t)`) and check the reading by an account proof of the
position manager's storage against the block's state root. -/
def InPoolAtBlockEnd (hist : History) (m : Nat) (t : U256) (K : PoolKey) : Prop :=
  ∃ inHist : m < hist.runs.length,
    Lp.owner (stateWorld hist.runs[m].post.state) t ≠ 0 ∧
      Lp.poolKey (stateWorld hist.runs[m].post.state) t = K

/-! ## 7. The statement -/

/-- **What a block in progress has done so far**: the top-level calls of its pre-execution calls
and its earlier transactions, in order. -/
def didSoFar {hist : History} (h : Lp.Ahead hist) : List Item :=
  (h.pre.roots ++ h.txs.roots).map rootDid

/-- **Uniswap v4: a liquidity provider can withdraw.** At the start of any transaction, wherever it
lands in a block: a transaction that carries the withdrawal request for a position token, an amount
up to the token's liquidity and a recipient, sent by an account that may act on the token, runs;
the recipient is paid exactly what the token is owed for that amount, in each currency in which
something is owed; the token's liquidity is lower by exactly the amount; and the fees owed to it
count afresh.

It succeeds unless:

* the sender may no longer act on the token, or the token's liquidity has gone below the amount
  (only the token's owner and the accounts it approved can bring that about);
* a token among the pool's currencies breaks the rules or does not pay out as asked: for a token
  whose code no one can change or stop (WETH, DAI), a proof about its bytecode rules this out; for
  USDC or USDT it also rests on their admin not freezing it;
* what the token is owed in a currency reaches `2^127` base units (impossible for ether and for
  every real token);
* the recipient is a contract that refuses ether, or the token's subscriber does not answer (the
  provider and the owner choose these, and the owner can unsubscribe);
* the transaction carries less gas than the figure `G`;
* two of the contracts' hashes land within 8 slots of each other (negligible);
* the chain has moved to a fork not on the manager's list (forks are announced months ahead).

Pools whose hook can refuse a removal are left out from the start.

The premises are in the order a reader can settle them: before the moment, at the moment, and over
the transaction's run. Each says what it is and how it is met: checked now (at a past block's end,
or from the pool's key); the choice of moments; by named actors; virtually certain (with the
argument); or checked at the moment (a named failure mode).

**Statement only**: `G` is a parameter until the walk of the position manager delivers the gas
figure. -/
def v4_withdraws_headline (G : Lp.GasFigure) : Prop :=
  -- I. BEFORE THE MOMENT
  -- The history: blocks as Jaune runs them, up to the block in which the withdrawal is sent.
  ∀ (hist : History),
    -- Every block of the history ran under one of the forks the manager has run under since it
    -- was deployed: Cancun, Prague, Osaka, BPO1, BPO2.
    -- How it is met: a bound on the moments the headline is for. It covers withdrawals until the
    -- next fork not on the list activates, and forks are announced months ahead.
    UnderManagerForks hist →
  ∀ (k j m : Nat),
    -- At the end of block `k` the manager is fresh: its code is the certified runtime, and every
    -- storage slot but its owner's is zero.
    -- How it is met: checked now, once, by an account proof for the manager at the end of the
    -- block it was deployed in, against the state root in that block's header. Done for block
    -- 21,688,329 (Plans `evidence/blanc-uniswap-line-v1/account-proof-20261203/`).
    FreshAtBlockEnd hist k →
    -- At the end of block `j` the position manager's code is the certified runtime.
    -- How it is met: checked now, once, by an account proof of its code hash. Done for block
    -- 21,689,089 (same evidence).
    PosmPlacedAtBlockEnd hist j →
  ∀ (t : U256) (K : PoolKey),
    -- At the end of block `m`, position token `t` exists and is in pool `K`. (It stays in `K`: a
    -- token's pool never changes, which the proof shows.)
    -- How it is met: checked now, by reading `ownerOf(t)` and `getPoolAndPositionInfo(t)` at a
    -- past block's end.
    InPoolAtBlockEnd hist m t K →
    -- The pool's hook has no callback at removal time: bits 8 and 9 of its address are clear. (A
    -- hook with such a callback can refuse a removal, so its pools are left out.)
    -- How it is met: checked now, from the pool's key.
    Lp.NoRemovalHook K →
    -- Neither currency of the pool is one of the two contracts.
    -- How it is met: checked now, from the pool's key.
    (∀ i, currencyOf K i ≠ manager ∧ currencyOf K i ≠ Posm.addr) →
  ∀ (R : Fin 2 → RuleBook),
    -- For each currency that is a token, `R i` is a rule book for it: the token, and how its
    -- balances and allowances are read.
    (∀ i, currencyOf K i ≠ 0 → (R i).token.addr = currencyOf K i) →
    -- Each token keeps the rules over the history: none of the manager's allowances is set at the
    -- end of block `k`, and every later block keeps rules 2 to 7 (the manager's balance falls only
    -- through its own use, its transfers move at most their amounts, its balance queries answer
    -- truly, ...).
    -- How it is met: by a named actor, the token. For a token whose code no one can change (WETH,
    -- DAI), a proof about its bytecode settles it in advance; for a token whose admin can replace
    -- its code (USDC, USDT), it also rests on the admin installing only code the proof covers.
    (∀ i, currencyOf K i ≠ 0 → ObeysRules (R i) hist k (hist.runs.length - 1)) →
    -- If a currency is ether: in each block from `k + 1` on, the ether in existence plus the
    -- withdrawals the block pays is below `2^256`, and so is the ether in existence at the end of
    -- the history.
    -- How it is met: virtually certain. About `2^87` wei exist; reaching `2^256` would take more
    -- than `2^160` times all the ether there is.
    ((∃ i, currencyOf K i = 0) →
      EtherFitsFrom hist (k + 1) ∧ totalEther hist.now.state < 2 ^ 256) →
  ∀ (a r : Address) (x : Nat),
    -- The recipient `r` is neither contract, nor `1` or `2` (which the position manager reads as
    -- "the caller" and "the position manager itself").
    -- How it is met: by the provider's choice of `r`.
    Lp.Admits r →
  -- II. THE MOMENT
  -- A block in progress on the history: any block under one of the manager's forks, whose system
  -- calls before its transactions, and its first transactions, have run from the state the
  -- history ends in. The withdrawal is the block's next transaction.
  -- How it is met: the choice of moments. A transaction starts at such a moment wherever it lands
  -- in its block.
  ∀ (h : Lp.Ahead hist),
  -- The world where the block's next transaction starts.
  let w := stateWorld h.state;
    -- The sender `a` may act on token `t`, by the position manager's own check
    -- (`_isApprovedOrOwner`): `t` has an owner, `a` is not the zero address, and `a` is the owner,
    -- the address approved for `t`, or an operator the owner approved for all its tokens.
    -- How it is met: by named actors, the token's owner and the accounts it approved. Only they
    -- can transfer the token or change who is approved, so what holds now holds then unless they
    -- change it.
    Lp.ApprovedOrOwner w a t →
    -- The token's position holds liquidity.
    -- How it is met: by the same actors; only they can lower it.
    0 < Lp.liquidity w t →
    -- The amount `x` is at most the token's liquidity.
    -- How it is met: by the provider's choice of `x`, and by the same actors.
    x ≤ Lp.liquidity w t →
    -- If the token has a subscriber, the position manager can call it: it is neither contract,
    -- and it has code.
    -- How it is met: by the owner, who sets the subscriber and can always unsubscribe.
    (Lp.hasSubscriber w t = true → Lp.SubscriberCallable w t) →
    -- Each token keeps rules 2 to 7 over what the block in progress has done so far.
    -- How it is met: by the token, as over the history.
    (∀ i, currencyOf K i ≠ 0 → RulesOver (R i) (stateWorld hist.now.state) (didSoFar h) w) →
    -- What the token is owed on each side for `x` (the principal for removing `x` at the pool's
    -- current price, rounded down, plus all its fees owed) is below `2^127` base units, the limit
    -- of the manager's signed 128-bit amounts: past it, every removal reverts.
    -- How it is met: checked at the moment; a named failure mode. It cannot happen for a currency
    -- of which fewer than `2^127` base units exist, since the manager owes no more than it holds
    -- (the solvency headlines): ether (about `2^87` wei exist) and every real token.
    (∀ i, Lp.owed w t x i < 2 ^ 127) →
  -- The gas and depth the provider undertakes to give outside code: `g i` and `d i` to the paying
  -- call on side `i`, `gs` and `ds` to the subscriber's notice; and the transaction.
  ∀ (g d : Fin 2 → Nat) (gs ds : Nat) (tx : Jaune.Transaction) (adm : Transaction.Admitted),
    -- The block admits the transaction as its next one: its signature, nonce, fee and gas are
    -- good there.
    -- How it is met: by the provider, who signs and sends it. (Whether builders include it at all
    -- is outside the EVM; the headline speaks of it once it is included.)
    Transaction.admit h.block h.state h.txs.final.toBlockOutput tx h.earlier.length = .ok adm →
    -- Its sender is `a`.
    adm.sender = a →
    -- It is a fee-market (EIP-1559) transaction.
    -- How it is met: by the provider's choice (what wallets send by default).
    Lp.FeeMarket tx →
    -- It is sent to the position manager, with no value, and the withdrawal request as its data.
    -- How it is met: by the provider's choice. The request is fixed by `t`, `x` and `r`.
    Lp.Carries tx (Lp.withdrawal w t x r) →
    -- Its gas, less its intrinsic cost, covers the gas figure.
    -- How it is met: by the provider's choice of gas limit.
    G h.block.fork (Lp.hasSubscriber w t) g gs ≤
      (allocateEvmGas h.block.rules tx.gasLimit adm.intrinsicGas).executionGas →
    -- The stated depth fits in a transaction's 1024 frames.
    -- How it is met: whenever each `d i` is at most 1020 and `ds` at most 1021.
    Lp.withdrawDepth d ds ≤ 1024 →
  -- The transaction is prepared (its nonce and fee taken), and its top-level call `f` enters code.
  ∃ (prep : Transaction.Prepared) (f : Frame),
    Lp.Prepares h.block h.state tx adm prep f ∧ (Lp.topRoot f).isSome ∧
  -- III. OVER THE TRANSACTION'S RUN, `root`
  ∀ root, Lp.topRoot f = some root →
    -- Each token keeps rules 2 to 7 over the transaction too.
    -- How it is met: by the token, as over the history.
    (∀ i, currencyOf K i ≠ 0 → RulesOver (R i) w [rootDid root] (settledWorld root)) →
    -- For each of the two contracts, what it hashed in the history, in the block so far and in
    -- the transaction, the storage words the withdrawal reads, and its constants are more than 8
    -- slots apart, clear of its plain slots, and clear of the top of the slot space.
    -- How it is met: virtually certain. It fails only if two of the contracts' hashes land within
    -- 8 of each other. Taking Keccak-256 as random, with even `2^60` hashes (far more than were
    -- ever computed) the chance is below `2^-132`; making it happen on purpose is a near-collision
    -- of Keccak-256, about `2^126` hash computations.
    WithdrawalSlotsApart hist w t a (didSoFar h ++ [rootDid root]) →
    -- Each token's payment answers as asked when given `g i` gas and `d i` depth: when the manager
    -- holds enough, its `transfer` to `r` succeeds with a reply the manager accepts, credits `r`
    -- exactly the amount, and leaves the manager's books as it found them.
    -- How it is met: by the token. For a token no one can stop (WETH, DAI), a proof about its
    -- bytecode settles it; a token that takes a fee on transfer fails it and is outside the
    -- statement; for USDC or USDT it also rests on their admin not pausing the token or blocking
    -- the manager or `r`.
    (∀ i, currencyOf K i ≠ 0 → PaymentsAnswer R w t r g d i (rootDid root)) →
    -- Each payment of ether to `r` answers as asked when given `g i` gas and `d i` depth: it
    -- succeeds and leaves the manager's books as it found them.
    -- How it is met: by the provider's choice of `r`: an account without code always accepts; a
    -- contract must accept within `g i`.
    (∀ i, currencyOf K i = 0 → PaymentsAnswer R w t r g d i (rootDid root)) →
    -- The subscriber's notice, if any, answers as asked when given `gs` gas and `ds` depth: it
    -- returns within `gs` and leaves the manager's books as it found them.
    -- How it is met: by the owner, who chose the subscriber and can unsubscribe before
    -- withdrawing.
    NoticeAnswered w t gs ds (rootDid root) →
  -- IV. THE CONCLUSION
  -- The token's position.
  let p := Lp.position w t
  ∃ (run : _) (bout : _) (w' : World) (removal : CallMade),
    -- 0. The transaction runs, and its top-level call's run is `root`.
    Transaction.run h.block h.state h.txs.final.toBlockOutput tx h.earlier.length = .ok (run, bout) ∧
    run.message.enteredRoot = some root ∧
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

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_withdraws_headline
#assurance_surface Blanc.V4.Headline.v4_withdraws_headline

-- For comparison: the earlier draft's transaction form.
#assurance_surface Blanc.V4.v4_withdraws_tx
