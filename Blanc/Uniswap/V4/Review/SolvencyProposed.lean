import Blanc.Uniswap.V4.Solvency
import Blanc.Uniswap.V4.Review.Edited.Ledger

/-!
# Uniswap v4 solvency: the headline, over calls and what their code did

A draft for the user's review (fifth form; the earlier ones are `SolvencyProposedV1.lean` to
`SolvencyProposedV4.lean`). Nothing here is frozen. Written against Blanc `9e21dc644` (Jaune
`eadc6fcf1`).

## The rule this file follows

Start at a statement in section 6 and open every name you do not know, then every name in what
you opened, and so on. Everything you can reach that way is the statement's **assurance surface**.
The surface is to hold as few project-local ideas as it can, and none that expose detail the
property does not need. The rule is applied to every definition, Jaune's as well as Blanc's.

## How this form reads execution

Through one definition, section 1: **a call, and what its code did**. What code did is a list of
items, and an item is either an instruction about to execute or a call the code made, which holds
what the callee's code did in turn. So calls nest in the type itself.

**A call that did not succeed holds nothing.** Whatever its code did was rolled back, so the
caller finds its own world from before the call. Nothing in this file says anything about the
inside of such a call: no premise ranges over it, and the conclusion is never read in it. The
fourth form listed those instructions and asked the token and hash premises to hold of them too.

Under section 1 the reader meets Jaune's record of one call's execution (`Frame.Run`: its seven
constructors are one instruction, a call that completes at once, a call that runs code, and the
ways a frame ends), a transaction's top-level call (`Root`), a block's execution (`Block.Run`),
and a history (`History`).

## What is proved and what is not

Both statements in section 6 are **statements only**. The fourth form's ether statement was
proved by wrapping the frozen theorem; that proof does not carry over, because these premises
assume less than the frozen ones (nothing about failed calls), so the frozen theorem no longer
applies.

`TreePrototype.lean` proves the part of a direct proof that does not depend on the manager: an
invariant is carried along what code did, by induction on `Frame.Run`, with the manager's own
frames handled one segment at a time in the vocabulary of the existing bytecode half, and with a
failed call crossed without opening it. What a direct proof still needs is listed there.
`SolvencyProposedProofs.lean` checks this file's surface by machine.

## What this form gives up, against the frozen statements

* The history is taken up at the end of a block at which the manager's account is as its
  deployment leaves it. The frozen statements take any quiet place at which it is, the return of
  the creating call for one. A block's end is where the chain commits to its state, so there the
  premise is checked by one account proof against the block's header.
* Observations start in the block after that one.
* The hash premise covers what the manager hashed in the whole history, not a stretch of it.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4

/-! ## 1. Calls, and what their code did -/

/-- **A call**, as a call tracer shows it. -/
structure Call where
  /-- The call context of the code that made the call; none for a transaction's own top-level
  call and for a system call. -/
  caller : Option CallContext
  /-- What was sent: a call or a creation, and the context the callee runs in (sender, recipient,
  value, input, whether static). -/
  message : Message
  /-- Whether the callee's code ran. A precompile, an account with no code, and a creation with
  empty code complete at once, and so does a call refused on entry. -/
  ranCode : Bool
  /-- The world the call starts in: the caller's, with the call's value moved. -/
  start : World
  /-- How the call ended: success with its output and world, a revert, or a failure. -/
  result : Except Fault Frame.Result

/-- A result is a success. -/
def succeeded : Except Fault Frame.Result → Bool
  | .ok (.success ..) => true
  | _ => false

/-- **One thing a call's code did.** -/
inductive Item where
  /-- It was about to execute an instruction: the program counter, call context and machine
  state. -/
  | step (before : Frame.Running)
  /-- It made a call. `inside` is what the callee's code did, in order; it is empty when the
  callee's code did not run, and when the call did not succeed, since nothing it did is left.
  `after` is the world the caller resumes in once the call's result is settled. If the call
  succeeded, that is the callee's last world with the settlement's own effects (a creation's
  code deposit, for one). If it did not, the callee's effects are rolled back to the checkpoint
  saved when the call was made, which can already hold what making the call did on the caller's
  side (a creation's nonce increment). -/
  | call (call : Call) (inside : List Item) (after : World)

/-- **What a frame's code did**, in order, for a frame that succeeds. Each instruction is an item,
and an instruction that makes a call is followed by that call. -/
def did {r e} (t : Frame.Run r e) : List Item :=
  match t with
  | .stop _ => []
  | .halt _ => [.step r]
  | .next _ rest => .step r :: did rest
  | .callDone (child := f) (result := res) (state := s) _ _ _ rest =>
    .step r :: .call ⟨some r.context, f.message, false, f.enteredWorld, res⟩ [] s.world :: did rest
  | .callRan (child := f) (cr := cr) (raw := raw) (state := s) _ _ child _ rest =>
    let res := raw >>= settle f
    .step r :: .call ⟨some r.context, f.message, true, cr.state.world, res⟩
        (if succeeded res then did child else []) s.world :: did rest
  -- The caller fails taking the call's reply. This ends a frame that fails, which is in no trace.
  | .callDoneEnd .. | .callRanEnd .. => [.step r]
termination_by sizeOf t

/-- **A top-level call**: a transaction's own call, or a system call. -/
def rootDid (root : Root) : Item :=
  .call ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩
    (if succeeded root.settled then did root.run else []) (settledWorld root)

/-- **What a block did**: its top-level calls that ran code, in order. -/
def blockDid {cfg : ChainConfig} (r : Block.Run cfg) : List Item :=
  r.body.roots.map rootDid

/-- Every item of a list, with the items inside its calls, and inside those. -/
def everywhere : List Item → List Item
  | [] => []
  | .step before :: rest => .step before :: everywhere rest
  | .call call inside after :: rest => .call call inside after :: (everywhere inside ++ everywhere rest)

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
def Call.transferBy? (holder tok : Address) (call : Call) : Option Nat :=
  match call.caller, call.message.kind with
  | some ctx, .call =>
    if RunsAs holder ctx = true ∧ call.ranCode = true ∧ call.message.context.isStatic = false ∧
        call.message.context.recipient = tok ∧ tok ≠ holder ∧
        calldataSelector call.message.context.calldata = selTransfer then
      some (calldataWord call.message.context.calldata 1)
    else none
  | _, _ => none

/-- The call is the holder's own code asking the token `balanceOf(holder)`. -/
def Call.IsBalanceQueryBy (holder tok : Address) (call : Call) : Prop :=
  ∃ ctx, call.caller = some ctx ∧ RunsAs holder ctx = true ∧ call.message.kind = .call ∧
    call.message.context.recipient = tok ∧
    calldataSelector call.message.context.calldata = selBalanceOf ∧
    calldataWord call.message.context.calldata 0 = holder.toU256.toNat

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
    match call.transferBy? holder tok with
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
      call.IsBalanceQueryBy holder c.addr →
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
    some (before.state.machine.memory.read off.toNat size.toNat).1
  | _, _ => none

/-- What the manager's code hashes at an item: the input, if the item is a `KECCAK256`
instruction in code running as the manager. -/
def Item.managerHash? : Item → Option Bytes
  | .step before => if RunsAs manager before.context = true then hashInput? before else none
  | .call .. => none

/-- **Everything the manager hashed in a history**, in what stands of its execution. -/
def managerHashed (hist : History) : List Bytes :=
  hist.runs.flatMap fun r => (everywhere (blockDid r)).filterMap Item.managerHash?

/-- **How far apart two storage slots are**: the difference of their numbers. -/
def slotDistance (a b : Nat) : Nat := max (a - b) (b - a)

/-- **No storage slot collides.** Take what the manager hashed in the history, the listed
preimages of the slots the conclusion reads, and the manager's four constant preimages. Any two
different ones have hashes more than 8 slots apart, and every one's hash is at least 8 slots from
both ends of the `2^256` slots.

A record in the manager's storage starts at a hash and takes up to 8 consecutive slots from it,
and the manager's transient constants sit one slot below a hash. So two records share a slot
exactly when their hashes are 8 or fewer apart: the first part says the records do not overlap,
which is more than that `keccak256` gives different inputs different hashes. The second part
keeps every record clear of the manager's seven plain slots, `0` to `6`, and means that no record
wraps round the end of the slots. -/
def NoSlotCollision (hist : History) (listed : Finset Bytes) : Prop :=
  let all := managerHashed hist ++ listed.toList ++ constantPres
  (∀ x ∈ all, ∀ y ∈ all, x ≠ y → 8 < slotDistance (keccakN x) (keccakN y)) ∧
    ∀ x ∈ all, 8 ≤ keccakN x ∧ keccakN x + 8 ≤ 2 ^ 256

/-- **The ether in existence fits in a word**, from block `k` on: in every such block, the ether
in existence when the block starts, plus the validator withdrawals it pays, is below `2^256`
wei. -/
def EtherFitsFrom (hist : History) (k : Nat) : Prop :=
  ∀ (i : Nat) (_ : i < hist.runs.length), k ≤ i →
    totalEther hist.runs[i].parent.state + withdrawalTotal hist.runs[i].block.withdrawals < 2 ^ 256

/-- **The forks the manager has lived under**: mainnet's forks from the one the manager was
deployed in, Cancun, through BPO2. This list belongs to the manager; another contract has its
own. -/
def managerForks : List Fork := [.cancun, .prague, .osaka, .bpo1, .bpo2]

/-- **Every block of the history ran under one of the manager's forks.** -/
def UnderManagerForks (hist : History) : Prop :=
  ∀ r ∈ hist.runs, r.fork ∈ managerForks

/-! ## 6. The statements -/

/-- **Uniswap v4 solvency** (token). In every history under the manager's forks at the end of
whose block `k` the manager is fresh, at every world observed in a later block `n` at which the
manager is locked: if the token is honest towards the manager in the blocks after `k` through `n`, then for any holders and
any positions whose storage slots do not collide, the manager is solvent in the token.

No premise is made about any hook, any caller, any other token, the order of anything, or what
happened inside a call that failed.

How each premise is accepted:

* `UnderManagerForks hist`: anyone can check it (a block's fork follows from its timestamp).
* `FreshAtBlockEnd hist k`: anyone can check it (an account proof against the block's header).
* `Locked w` says where the conclusion is read; it holds at every block's end and at the start
  of every transaction.
* `TokenHonest`: none of the four kinds as it stands. It is about how the token's code behaved
  over the history; the rule-abiding form (`v4_solvent_by_rules`) replaces it by rules that are
  checked against the token's code.
* `NoSlotCollision`: virtually certain (it fails only if two of the hashes land within 8 slots
  of each other or of an end of the slot space).

**Statement only**: see the file header. -/
def v4_solvent_headline : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (c : Token) (k n : Nat) (w : World),
    FreshAtBlockEnd hist k → k < n → ObservedIn hist n w → Locked w →
    TokenHonest c hist (k + 1) n →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      NoSlotCollision hist (listedPre c.addr holders positions) →
      Solvent c w holders positions

/-- **Uniswap v4 solvency** (native ether): the same, with the ether premise in place of the token
premise.

How each premise is accepted: as for the token statement, with `EtherFitsFrom` in place of
`TokenHonest`. `EtherFitsFrom` is virtually certain (the ether in existence is far below `2^256`
wei).

**Statement only**: see the file header. -/
def v4_solvent_ether_headline : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (k n : Nat) (w : World),
    FreshAtBlockEnd hist k → k < n → ObservedIn hist n w → Locked w →
    EtherFitsFrom hist (k + 1) →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      NoSlotCollision hist (listedPre 0 holders positions) →
      SolventInEther w holders positions

end Blanc.V4.Headline
