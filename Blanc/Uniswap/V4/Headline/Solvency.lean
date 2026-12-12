import Blanc.Uniswap.V4.Solvency
import Blanc.Chain.HistoryFrames

/-!
# Uniswap v4 solvency: the headline, over calls and what their code did

`v4_solvent_ether_headline`, approved by the user on 2026-12-04, and `v4_solvent_given_honesty`,
an internal step, are in section 6. Nothing here is frozen. This file also holds what the other
statements share: where a conclusion is read, the manager fresh at a block's end, and the hash
premise (`SlotsApart`).

## The rule this file follows

Start at a statement in section 6 and open every name you do not know, then every name in what
you opened, and so on. Everything you can reach that way is the statement's **assurance surface**.
The surface is to hold as few project-local ideas as it can, and none that expose detail the
property does not need. The rule is applied to every definition, Jaune's as well as Blanc's.

## How this form reads execution

Through the shared call view in `Blanc/Chain/HistoryFrames.lean`. What code did is a list of
items, and an item is either an instruction about to execute or a call the code made, which holds
what the callee's code did in turn. So calls nest in the type itself.

**A call that did not succeed holds nothing.** Whatever its code did was rolled back, so the
caller resumes after the failed result. Nothing in this file says anything about the
inside of such a call: no premise ranges over it, and the conclusion is never read in it.

Under the call view the reader meets Jaune's record of one call's execution (`Frame.Run`: its seven
constructors are one instruction, a call that completes at once, a call that runs code, and the
ways a frame ends), a transaction's top-level call (`TopLevel.Execution`), a block's execution (`Block.Run`),
and a history (`History`).

## What is proved and what is not

Both statements in section 6 are **proved**: `v4_solvent_given_honesty_native` is in
`Proof/SolvencyTokenProof.lean` and `v4_solvent_ether_headline_native` in
`Proof/SolvencyEtherProof.lean`. `Headline/README.md` says what builds.

`Headline/SolvencyChecks.lean` checks this file's surface by machine.

## Choices to judge

* The history is taken up at the end of a block at which the manager's account is as its
  deployment leaves it. A block's end is where the chain commits to its state, so there the
  premise is checked by one account proof against the block's header.
* Observations start in the block after that one.
* The hash premise covers what the manager hashed in the whole history, not a stretch of it.

The statements these replaced are `Blanc.V4.v4_solvent` and `Blanc.V4.v4_solvent_ether`
(`Blanc/Uniswap/V4/Solvency.lean`), frozen and then rescinded on 2026-12-04. They take up the
history at any quiet place at which the manager is fresh, the return of the creating call for one.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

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

/-! ## 1. Calls, and what their code did

The call view is defined in `Blanc.Chain.CallView`. -/

/-! ## 2. Where the conclusion is read -/

/-- **A world observed in block `n` of a history**: the world when the block ends, or the world
that a call of the block starts in, for a call that ran code and succeeded. (Only calls whose
callers all succeeded are in what the block did, so such a call is never rolled back.) -/
inductive ObservedIn (hist : History) (n : Nat) : World → Prop
  | blockEnd (inHist : n < hist.runs.length) : ObservedIn hist n (stateWorld hist.runs[n].post.state)
  | callStart (inHist : n < hist.runs.length) (call : Call) (inside : List Item) (after : World)
      (inBlock : .call call inside after ∈ everywhere (blockDid hist.runs[n]))
      (ranCode : call.ranCode = true) (succeeded : succeeded call.result = true) :
      ObservedIn hist n call.start

/-- **Solvent in a token**, for chosen holders and positions: the holders' claim tokens of it,
the accrued protocol fees in it, and what the positions are owed in it are covered by the
manager's balance of it. -/
def Solvent (c : Token) (w : World) (holders : Finset Address) (positions : Finset Pos) : Prop :=
  obligations w c.addr holders positions ≤ c.balance w manager

/-- **Solvent in native ether** (currency `0`): the same, against the manager's ether balance. -/
def SolventInEther (w : World) (holders : Finset Address) (positions : Finset Pos) : Prop :=
  obligations w 0 holders positions ≤ etherBalance w

/-! ## 3. Where the history is taken up: the manager fresh -/

/-- **The manager's account as its deployment leaves it**, in a state: it holds the manager's
runtime code, and every storage slot other than the owner's holds zero. -/
def FreshManager (s : State) : Prop :=
  s.getCode manager = managerCode ∧
    ∀ slot : U256, slot.toNat = ownerSlot ∨ (s.getStorage manager).get slot = 0

/-- **The manager is fresh at the end of block `k`** of the history. This holds of the block
that deploys the manager, if nothing uses it later in that block, and of every later block up to
the first write to the manager's storage outside the owner's slot.

A block's end is where the chain commits to its state: the block's header carries the state's
root. So this is checked of the real chain by an account proof against that header, which shows
the account's code hash and the root of its whole storage. For mainnet's block 21,688,329, the
block that deployed the manager, that proof is 8 trie nodes. -/
def FreshAtBlockEnd (hist : History) (k : Nat) : Prop :=
  ∃ inHist : k < hist.runs.length, FreshManager hist.runs[k].post.state

/-! ## 4. The token premise -/

/-- The amount, if the call is a `transfer(to, amount)` of the token sent by the holder's own
code, and the token's code ran: a plain call to the token, not static and not a delegate call. -/
def transferBy? (holder tok : Address) (call : Call) : Option Nat :=
  match call.caller, call.message.kind with
  | some ctx, .call =>
    if RunsAs holder ctx = true ∧ call.ranCode = true ∧ call.message.context.isStatic = false ∧
        call.message.context.recipient = tok ∧ tok ≠ holder ∧
        calldataSelector call.message.context.calldata = selTransfer then
      some (calldataWord call.message.context.calldata 1)
    else none
  | _, _ => none

/-- The call is the holder's own code asking the token `balanceOf(holder)`. -/
def IsBalanceQueryBy (holder tok : Address) (call : Call) : Prop :=
  ∃ ctx, call.caller = some ctx ∧ RunsAs holder ctx = true ∧ call.message.kind = .call ∧
    call.message.context.recipient = tok ∧
    calldataSelector call.message.context.calldata = selBalanceOf ∧
    calldataWord call.message.context.calldata 0 = holder.toNat

/-- Going from world `w` to world `w'` while the balance may still fall by `left`: what is left
after, or nothing if the balance falls by more than `left`. -/
def fallTo (bal : World → Nat) (left : Nat) (w w' : World) : Option Nat :=
  if bal w - bal w' ≤ left then some (left - (bal w - bal w')) else none

/-- **Following what code did, from world `w`, while the holder's balance may still fall by
`left`.** Every fall of the balance from one world to the next is taken from `left`. A call that
is a `transfer` of `amount` by the holder is followed inside with `amount` of its own, and what
falls inside it is not taken from `left`; any other call is followed inside with `left` itself.
The result is what is left and the last world, or nothing if some fall was more than allowed. -/
def within (holder tok : Address) (bal : World → Nat) :
    Nat → World → List Item → Option (Nat × World)
  | left, w, [] => some (left, w)
  | left, w, .step before :: rest => do
    let left ← fallTo bal left w before.state.world
    within holder tok bal left before.state.world rest
  | left, w, .call call inside after :: rest => do
    let left ← fallTo bal left w call.start
    match transferBy? holder tok call with
    | some amount =>
      let (inner, last) ← within holder tok bal amount call.start inside
      let _ ← fallTo bal inner last after
      within holder tok bal left after rest
    | none =>
      let (left, last) ← within holder tok bal left call.start inside
      let left ← fallTo bal left last after
      within holder tok bal left after rest


/-- **The token is honest towards the holder in a block.** Following what the block did, from the
world the block starts in and with nothing allowed outside the holder's transfers: the holder's
balance never falls by more than allowed, down to the world the block ends in. And each
`balanceOf(holder)` the holder asks is answered with its balance in the world that call started
in. -/
def HonestInBlock (holder : Address) (c : Token) {cfg : ChainConfig} (r : Block.Run cfg) : Prop :=
  let bal := fun w => c.balance w holder
  (∃ left last, within holder c.addr bal 0 (stateWorld r.parent.state) (blockDid r) = some (left, last) ∧
      bal last ≤ bal (stateWorld r.post.state)) ∧
    ∀ call inside after, Item.call call inside after ∈ everywhere (blockDid r) →
      IsBalanceQueryBy holder c.addr call →
        ∀ x, decodedWord? call.result = some x → x = bal call.start

/-- **The token is honest towards the manager in blocks `k` through `n`**: in what stands of
their execution, the manager's balance goes down only while a `transfer` sent by the manager is
in progress, by no more in total than that transfer's amount (what falls during a transfer nested
in it counts against the nested one), and each `balanceOf` the manager asks about itself is
answered truly. -/
def TokenHonest (c : Token) (hist : History) (k n : Nat) : Prop :=
  ∀ (i : Nat) (_ : i < hist.runs.length), k ≤ i → i ≤ n → HonestInBlock manager c hist.runs[i]

/-! ## 5. The hash premise, the ether premise and the forks -/

/-- The input of a `KECCAK256` instruction about to execute, read from memory; none for any
other instruction. -/
def hashInput? (before : Frame.Running) : Option Bytes :=
  match before.getOp, before.state.machine.stack with
  | some (.next (.plain .keccak256)), off :: size :: _ =>
    some (before.state.machine.memory.data.sliceD off.toNat size.toNat 0)
  | _, _ => none

/-- What the manager's code hashes at an item: the input, if the item is a `KECCAK256`
instruction in code running as the manager. -/
def managerHash? : Item → Option Bytes
  | .step before => if RunsAs manager before.context = true then hashInput? before else none
  | .call .. => none

/-- **Everything the manager hashed in a history**, in what stands of its execution. -/
def managerHashed (hist : History) : List Bytes :=
  hist.runs.flatMap fun r => (everywhere (blockDid r)).filterMap managerHash?

/-- **How far apart two storage slots are**: the difference of their numbers. -/
def slotDistance (a b : Nat) : Nat := max (a - b) (b - a)

/-- **Storage slots kept apart**, for a contract whose plain slots are `0` to `plain - 1`. Any two
different preimages have hashes more than 8 slots apart, and every hash is above the plain slots
and at least 8 slots from the end of the `2^256` slots.

A record in such a contract's storage starts at a hash and takes up to 8 consecutive slots from
it, and a transient constant sits one slot below a hash. So two records share a slot exactly when
their hashes are 8 or fewer apart: the first part says the records do not overlap, which is more
than that `keccak256` gives different inputs different hashes. The second part keeps every record
clear of the plain slots and means that no record wraps round the end of the slots. -/
def SlotsApart (plain : Nat) (preimages : List Bytes) : Prop :=
  (∀ x ∈ preimages, ∀ y ∈ preimages, x ≠ y → 8 < slotDistance (keccakN x) (keccakN y)) ∧
    ∀ x ∈ preimages, plain + 1 ≤ keccakN x ∧ keccakN x + 8 ≤ 2 ^ 256

/-- **No storage slot of the manager collides.** What the manager hashed in the history, the listed
preimages of the slots the conclusion reads, and the manager's four constant preimages are kept
apart (`SlotsApart`), clear of the manager's seven plain slots, `0` to `6`. -/
def ManagerHashesApart (hist : History) (listed : List Bytes) : Prop :=
  SlotsApart plainSlots (managerHashed hist ++ listed ++ constantPres)

/-- The same condition for the set of words read by a solvency claim. -/
def NoSlotCollision (hist : History) (listed : Finset Bytes) : Prop :=
  ManagerHashesApart hist listed.toList

/-- Slot separation carries to any list of the same preimages or fewer. -/
theorem SlotsApart.mono {plain : Nat} {P Q : List Bytes} (apart : SlotsApart plain P)
    (sub : ∀ x ∈ Q, x ∈ P) : SlotsApart plain Q :=
  ⟨fun x hx y hy ne => apart.1 x (sub x hx) y (sub y hy) ne, fun x hx => apart.2 x (sub x hx)⟩

/-- Changing the order or multiplicity of a manager read has no effect. -/
theorem managerHashesApart_iff {hist : History} {listed : List Bytes} :
    ManagerHashesApart hist listed ↔ NoSlotCollision hist listed.toFinset := by
  constructor <;> intro apart <;> refine SlotsApart.mono apart (fun x hx => ?_) <;>
    simp only [List.mem_append, Finset.mem_toList, List.mem_toFinset] at hx ⊢ <;> exact hx

/-- **The ether in existence fits in a word**, from block `k` on: in every such block, the ether
in existence when the block starts, plus the validator withdrawals it pays, is below `2^256`
wei. -/
def EtherFitsFrom (hist : History) (k : Nat) : Prop :=
  ∀ (i : Nat) (_ : i < hist.runs.length), k ≤ i →
    totalEther hist.runs[i].parent.state + withdrawalTotal hist.runs[i].block.withdrawals < 2 ^ 256

/-! ## 6. The statements -/

/-- **Solvency for a token, given that the token was honest: an internal step, not a headline**
(the user, 2026-12-04). It is what the by-rules headline (`v4_solvent_by_rules_headline`) and
withdrawal are proved from. Its token premise fits none of the four kinds a reader can accept,
so it is not offered to readers; the by-rules headline is, with rules that are checked against
the token's code.

In every history under the manager's forks at the end of whose block `freshAt` the manager is
fresh, at every world seen in a later block `later` at which the manager is locked: if the token is
honest towards the manager in the blocks after `freshAt` through `later`, then for any holders and
any positions whose storage slots do not collide, the manager is solvent in the token.

No premise is made about any hook, any caller, any other token, the order of anything, or what
happened inside a call that failed.

How each premise is accepted:

* `UnderManagerForks hist`: anyone can check it (a block's fork follows from its timestamp).
* `FreshAtBlockEnd hist freshAt`: anyone can check it (an account proof against the block's header).
* `Locked w` says where the conclusion is read; it holds at every block's end and at the start
  of every transaction.
* `TokenHonest`: none of the four kinds as it stands. It is about how the token's code behaved
  over the history; the rule-abiding form (`v4_solvent_by_rules_headline`) replaces it by rules
  that are checked against the token's code.
* `NoSlotCollision`: virtually certain (it fails only if two of the hashes land within 8 slots
  of each other or of an end of the slot space).

**Proved** as `v4_solvent_given_honesty_native` in `Proof/SolvencyTokenProof.lean`. -/
def v4_solvent_given_honesty : Prop :=
  ∀ -- The chain so far.
    (hist : History),
    UnderManagerForks hist →
    ∀ -- The token.
      (token : Token)
      -- Two blocks of the history: the one at whose end the manager is read fresh, and a later one.
      (freshAt later : Nat)
      -- A world seen in the later block: its end, or the start of a call in it that succeeded.
      (seen : World),
      FreshAtBlockEnd hist freshAt → freshAt < later → ObservedIn hist later seen → Locked seen →
      TokenHonest token hist (freshAt + 1) later →
      ∀ -- Any holders of claim tokens and any positions.
        (holders : Finset Address) (positions : Finset Pos),
        NoSlotCollision hist (listedPre token.addr holders positions) →
        Solvent token seen holders positions

/-- **Uniswap v4 solvency in native ether** (a headline; promoted by the user on 2026-12-04).
In every history under the manager's forks at the end of whose block `freshAt` the manager is
fresh, at every world seen in a later block `later` at which the manager is locked: if the ether in
existence fits in a word in the blocks after `freshAt`, then for any holders and any positions whose
storage slots do not collide, the manager's ether balance covers the holders' claim tokens of
ether, the accrued protocol fees in ether, and what the positions are owed in ether.

No premise is made about any hook, any caller, any token, the order of anything, or what happened
inside a call that failed.

How each premise is accepted:

* `UnderManagerForks hist`: anyone can check it (a block's fork follows from its timestamp).
* `FreshAtBlockEnd hist freshAt`: anyone can check it (an account proof against the block's header).
* `Locked w` says where the conclusion is read; it holds at every block's end and at the start
  of every transaction.
* `EtherFitsFrom`: virtually certain (the ether in existence is far below `2^256` wei).
* `NoSlotCollision`: virtually certain (it fails only if two of the hashes land within 8 slots
  of each other or of an end of the slot space).

**Proved** as `v4_solvent_ether_headline_native` in `Proof/SolvencyEtherProof.lean`. -/
def v4_solvent_ether_headline : Prop :=
  ∀ -- The chain so far.
    (hist : History),
    UnderManagerForks hist →
    ∀ -- Two blocks of the history: the one at whose end the manager is read fresh, and a later one.
      (freshAt later : Nat)
      -- A world seen in the later block: its end, or the start of a call in it that succeeded.
      (seen : World),
      FreshAtBlockEnd hist freshAt → freshAt < later → ObservedIn hist later seen → Locked seen →
      EtherFitsFrom hist (freshAt + 1) →
      ∀ -- Any holders of claim tokens and any positions.
        (holders : Finset Address) (positions : Finset Pos),
        NoSlotCollision hist (listedPre 0 holders positions) →
        SolventInEther seen holders positions

end Blanc.V4.Headline
