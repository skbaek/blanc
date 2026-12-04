import Blanc.Uniswap.V4.Withdrawal
import Blanc.Uniswap.V4.Review.SolvencyByRulesProposed
import Blanc.Uniswap.V4.Review.Edited.Eligible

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
request is in progress, an account on the holder's side can send it, and the call succeeds. The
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
  prove. `Eligible` is the old `Lp.Eligible` without `placed` (an edited copy,
  `Edited/Eligible.lean`).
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
* **One outcome** (`Withdrawn`): the earlier draft's `Lp.Paid` and its liquidity at the return,
  together; the weaker lemma targets are left out.

## What is kept

The position manager's vocabulary and the request (`Lp.holder`, `Lp.position`, `Lp.owed`,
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

/-- **The removal left the position as it should**: there is exactly one removal; at the world
it hands back, the recorded liquidity is lower by exactly `x`, and, if liquidity remains, the fee
snapshot on each side is the growth inside the range there (the fees are counted afresh). -/
def Removed (run : Item) (w : World) (t : U256) (x : Nat) : Prop :=
  let p := Lp.position w t
  ∃ c, removalsIn run = [c] ∧ succeeded c.call.result = true ∧
    positionLiquidity c.after p = Lp.liquidity w t - x ∧
    (x < Lp.liquidity w t → ∀ i, positionLast c.after p i = feeGrowthInsideAt c.after p.key i p.lo p.hi)

/-- **The withdrawal is made**: the call returns, with the manager locked again and no request in
progress; the recipient is paid, once for each side owed something and in order, exactly what the
token is owed there; the removal left the position as it should; and when the call returns the
token's liquidity is lower by exactly `x`. -/
def Withdrawn (R : Fin 2 → RuleBook) (w : World) (t : U256) (x : Nat) (r : Address) (root : Root) :
    Prop :=
  ∃ w', Lp.returned? root = some w' ∧ Locked w' ∧ Lp.NoRequest w' ∧
    List.Forall₂ (Pays R w t x r) (Lp.owedSides w t x) (paymentsIn (rootDid root)) ∧
    Removed (rootDid root) w t x ∧ Lp.liquidity w' t = Lp.liquidity w t - x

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
which the manager is locked and no request is in progress: for every position token, account on
its holder's side, amount from nothing up to the token's liquidity and admitted recipient that are
eligible at `w`; for every rule book of each currency that is a token; for every gas and depth the
outside code is to be given; and for every call that sends the withdrawal request for them from
that account in `w` with at least the stated gas and depth: the call enters code, and if the tokens
obey the rules over the history and over the call, the hashes are apart, and the outside code the
call reaches answers as asked, then the withdrawal is made.

How each premise is accepted:

* `UnderManagerForks hist`, `FreshAtBlockEnd hist k`, `PosmPlacedAtBlockEnd hist j`: anyone can
  check them (the last two by an account proof each).
* `ObservedIn hist n w`, `Locked w`, `Lp.NoRequest w`: where the call is sent.
* `Eligible`: its fields `side`, `part` and `admits` the provider makes true, by the account it
  sends from, the amount and the recipient it picks; `holds`, `quiet`, `sub`, `cur` and `fits`
  anyone can check, from the two contracts' storage at the moment and the pool's key.
* `ObeysRules`, `RulesOver`: anyone can check them, against the token's code.
* The ether premise and `WithdrawalSlotsApart`: virtually certain.
* `Lp.Sends`, the gas and the depth: the sender makes them true by sending the call so.
* `OutsideCooperates`: the provider makes it true, or checks it: it asks only of code the provider
  picks or can read (the recipient, the subscriber the holder set, the token's `transfer`), and
  only when the call gives that code the stated gas and depth.

**Statement only**: `G` is a parameter until the walk delivers the gas figure. -/
def v4_withdraws_headline (G : Lp.GasFigure) : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (k j n : Nat) (w : World),
    FreshAtBlockEnd hist k → PosmPlacedAtBlockEnd hist j → k < n → j < n →
    ObservedIn hist n w → Locked w → Lp.NoRequest w →
    ∀ (t : U256) (a r : Address) (x : Nat), Eligible w t a x r →
    ∀ (R : Fin 2 → RuleBook), (∀ i, Lp.currency w t i ≠ 0 → (R i).token.addr = Lp.currency w t i) →
    (∀ i, Lp.currency w t i ≠ 0 → ObeysRules (R i) hist k n) →
    ((∃ i, Lp.currency w t i = 0) → EtherFitsFrom hist (k + 1)) →
    ∀ (g d : Fin 2 → Nat) (gs ds : Nat) (f : Frame),
      Lp.Sends f a (Lp.withdrawal w t x r) w →
      G f.message.context.block.fork (Lp.hasSubscriber w t) g gs ≤ f.message.gas →
      Lp.withdrawDepth d ds ≤ f.message.context.depthLeft →
      ∃ root, Lp.root f = some root ∧
        (∀ i, Lp.currency w t i ≠ 0 → RulesOver (R i) w [rootDid root] (settledWorld root)) →
        WithdrawalSlotsApart hist w t a [rootDid root] →
        OutsideCooperates R w t r g d gs ds (rootDid root) →
        Withdrawn R w t x r root

/-- **What a block in progress has done so far**: the top-level calls of its pre-execution calls
and its earlier transactions, in order. -/
def didSoFar {hist : History} (h : Lp.Ahead hist) : List Item :=
  (h.pre.roots ++ h.txs.roots).map rootDid

/-- **Uniswap v4: a liquidity provider can withdraw** (the transaction form). In every history
under the manager's forks, at the end of whose block `k` the manager is fresh and at the end of
whose block `j` the position manager is in place, and every block in progress on it: for every
position token, account, amount and recipient eligible where the next transaction starts, and every
fee-market transaction from that account carrying the withdrawal request that the block admits,
with gas enough after its intrinsic cost: the transaction is prepared and its top-level call enters
code; and if the tokens obey the rules over the history, the block so far and the transaction, the
hashes are apart, and the outside code it reaches answers as asked, then the transaction runs and
the withdrawal is made. Neither lock is asked about: both are clear when a transaction starts.

The premises are accepted as in the call form; the transaction's sender, data, fee type and gas
the provider makes true by sending it so.

**Statement only**: as the call form. -/
def v4_withdraws_tx_headline (G : Lp.GasFigure) : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (k j : Nat),
    FreshAtBlockEnd hist k → PosmPlacedAtBlockEnd hist j →
    ∀ (h : Lp.Ahead hist) (t : U256) (a r : Address) (x : Nat),
      Eligible (stateWorld h.state) t a x r →
    ∀ (R : Fin 2 → RuleBook),
      (∀ i, Lp.currency (stateWorld h.state) t i ≠ 0 →
        (R i).token.addr = Lp.currency (stateWorld h.state) t i) →
      (∀ i, Lp.currency (stateWorld h.state) t i ≠ 0 →
        ObeysRules (R i) hist k (hist.runs.length - 1) ∧
          RulesOver (R i) (stateWorld hist.now.state) (didSoFar h) (stateWorld h.state)) →
      ((∃ i, Lp.currency (stateWorld h.state) t i = 0) →
        EtherFitsFrom hist (k + 1) ∧ totalEther hist.now.state < 2 ^ 256) →
    ∀ (g d : Fin 2 → Nat) (gs ds : Nat) (tx : Jaune.Transaction) (adm : Transaction.Admitted),
      Transaction.admit h.block h.state h.txs.final.toBlockOutput tx h.earlier.length = .ok adm →
      adm.sender = a → Lp.FeeMarket tx →
      Lp.Carries tx (Lp.withdrawal (stateWorld h.state) t x r) →
      G h.block.fork (Lp.hasSubscriber (stateWorld h.state) t) g gs ≤
        (allocateEvmGas h.block.rules tx.gasLimit adm.intrinsicGas).executionGas →
      Lp.withdrawDepth d ds ≤ 1024 →
      ∃ (prep : Transaction.Prepared) (f : Frame) (root : Root),
        Lp.Prepares h.block h.state tx adm prep f ∧ Lp.topRoot f = some root ∧
        (∀ i, Lp.currency (stateWorld h.state) t i ≠ 0 →
          RulesOver (R i) (stateWorld h.state) [rootDid root] (settledWorld root)) →
        WithdrawalSlotsApart hist (stateWorld h.state) t a (didSoFar h ++ [rootDid root]) →
        OutsideCooperates R (stateWorld h.state) t r g d gs ds (rootDid root) →
        ∃ run bout,
          Transaction.run h.block h.state h.txs.final.toBlockOutput tx h.earlier.length = .ok (run, bout) ∧
          run.message.enteredRoot = some root ∧ Withdrawn R (stateWorld h.state) t x r root

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_withdraws_headline
#assert_surface_clean Blanc.V4.Headline.v4_withdraws_tx_headline
#assurance_surface Blanc.V4.Headline.v4_withdraws_headline
#assurance_surface Blanc.V4.Headline.v4_withdraws_tx_headline

-- For comparison: the earlier draft.
#assurance_surface Blanc.V4.v4_withdraws
