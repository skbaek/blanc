import Blanc.Chain.HashPremiseFacts
import Blanc.Chain.SpineBridgeFacts
import Blanc.Uniswap.V4.Headline.Conduct
import Blanc.Uniswap.V4.Proof.Interface
import Blanc.Lift.Sound
import Blanc.Lift.Store

/-!
# The interface between the position manager's code walks and the integrity carry (D14, I0)

Goal `blanc-uniswap-line-v1`, D14. The two integrity statements, `v4_position_kept_headline` and
its companion `v4_position_kept_throughout` (`Headline/Integrity.lean`), are to be proved by two
machines, as the solvency statements were (`Proof/Interface.lean`):

* the **walk side** proves, from the deployed position manager's bytecode, the hypotheses
  `PosmDelegatesToSelf`, `PosmFrameRules`, `PosmPastRules` and `PosmRequestSpares` below;
* the **carry side** proves the statements from them, by induction over what the blocks of a
  history did.

This module fixes the hypotheses in Lean before either side starts, states the carry side's
pieces (`PosmCodeHeldStatement`, `CodeStaysStatement`, `ManagerCallbackStatement`,
`KeyFiledStatement`, `BlockCarryStatement`, and for the companion their span forms and
`SpanCarryStatement`), none of them proved here, and proves that they meet:
`v4_position_kept_of_pieces` and `v4_position_kept_throughout_of_pieces`. Nothing here is an
axiom: every stated piece is a hypothesis of those theorems.

Revised on 2026-12-11 after the Neon review of I0 (REJECT, twelve findings) and the user's decision
of 2026-12-10 on the zero address; each revised clause says which finding it answers.

## The form, and why

**Stores, not world differences.** Each clause is about one step of the frame's own spine: an
`SSTORE` whose key is one of position `t`'s words (`StoreTo`), or a call the frame makes. This is
F2's form (`Proof/F2Integrity.lean`), and the lift delivers it. The carry turns steps into
changes of world; that is its side.

**A check at a node of the same frame.** Every clause that licenses a store by a check names a
node `g` of the same frame's spine, at or before the store, and says the check holds *in the world
at `g`* (`CheckedBefore`). The check is the position manager's own, for the same token id `t`, and
for the right party: the frame's sender for the ERC-721 entries (`SenderPasses`), the holder of the
lock for the action handlers (`LockerPasses`). That is the price's "dominance with identity"
(`d14-integrity-price-20261210.md`, section 6, layer 1). The world is the one at `g` and not the
one at the store, because a transfer writes the owner before it clears the approval: at the
second store the check would no longer hold.

**No outside call between the check and the store** is part of `CheckedBefore`: every call of the
frame's own steps from `g` up to the store is a static call (`QuietUpto`). One store does not have
it and is stated without it (`CheckedEarlier`): a burn removes the subscriber after the manager's
liquidity call. The carry as sketched does not need the quiet part (its invariant holds at every
node of a frame it examines, so the check at any earlier node of the frame is refuted there); it
is asked because it is what the code does, it costs the walks nothing they do not already know,
and it lets a carry move the check to the store's world if it wants to.

**Re-entrancy is the carry's.** Nothing is said of what a call the frame makes does. The one
place a clause depends on the frame's children is the lock (`LockKept`): what a handler reads as
`msgSender()` is the transient lock word, which a child could have changed. The clause is
therefore conditional on the frame's calls returning the lock as they found it, which the carry
proves of every call by induction (`lockRestored` is the step).

**Which entry, and which value.** A check that passes does not say what the store did. Where the
companion needs to exclude a store inside the owner's own request (whose sender and locker pass
every check), the clause also names the entry by the frame's selector (sender-guarded stores), or
the value stored (a handler's store to the owner or approval word clears it: a burn).

**Every frame, in prefix form** (revised 2026-12-11, Neon finding 6): the rules are asked of
every frame of the position manager, whatever its exit: one that finishes, reverts, or ends in an
exceptional halt (out of gas). Each clause is about one step of the frame's spine and what came
before it in the same frame, so it holds at every node the frame has run so far, finished or not;
the walks prove it by prefix soundness (`Lift/SpinePrefix.lean`). Outside code can call the
position manager with little gas, so that a frame makes a call and then halts; the old antecedent
`FrameStops` left such a frame, and the calls it made, unconstrained. `PosmFrameRulesStopsAt` is
the old form, and `PosmFrameRulesAt.stops` recovers it. Only `PosmPastRules` keeps `FrameStops`:
the past induction reads only what blocks kept, and a halted frame keeps nothing.

**The words watched** are those `PosmSlotsApart` lists (`Posm.listedPre`): the token's owner,
approval, subscriber and record words, the operator word of its owner for one account `a`, and the
three words of its filed pool key. The balance words (`_balanceOf`, slot 3) are not watched: no
statement reads them (`SamePosition` and `Lp.ApprovedOrOwner` do not), and a clause nobody
consumes would be walked for nothing.

Each clause carries one of the marks of `Proof/Interface.lean`: `[value identity]` (the walk shows
the store's key is the named word, under `PosmPreApart`), `[no preimage]`, `[antecedent]`.

## Not covered here

* **The manager's side.** That a `modifyLiquidity` that succeeds is for a pool whose key has a
  tick spacing that is not zero is a fact of the manager's code, owed by the carry side (C3, inside
  `BlockCarryStatement`). That the manager calls `unlockCallback` only on the sender of the
  `unlock` it is serving is stated as a piece (`ManagerCallbackStatement`, C3a).
* **The code at the position manager's address.** That the account keeps `Posm.code`, not
  delegated (EIP-7702) and not destroyed, is C1's (`PosmCodeHeldStatement`, C1a). The walks give
  only that the code's own delegate calls target the frame's own address (`PosmDelegatesToSelf`).

The owner's own request, inside the companion's span, is no longer uncovered: the clauses let a
handler clear the owner word when the locker passes (a burn), and that a request with no burn and
no minting stores none of the token's words is the walk hypothesis `PosmRequestSpares` (H-req),
owned by rows B2e and B2f.

**The past (C4)** needs more of a minting and a burn than their checks. That part is
`PosmPastRules` (section 6), kept apart from `PosmFrameRules` because only the past induction
reads it, and marked a candidate: its form is fixed here by what that induction is expected to
need, before the induction is written.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## 1. A frame of the position manager, and what the history passes the walk -/

/-- **A frame of the position manager**: it runs as the position manager, with its deployed code,
entered fresh, under a fork without state gas (`ManagerFrame`, for the position manager).
`[antecedent]`: the carry supplies it (the code part from `CodeStaysStatement`). -/
structure PosmFrame (F : Frame.Run.Node) : Prop where
  runsAs : RunsAs Posm.addr F.start.context = true
  code : F.start.context.code = Posm.code
  entered : F.start.Entered
  noStateGas : F.start.context.block.rules.stateGas = none

/-- **The frame stops by its own instruction**: it finishes or reverts; it does not end in an
exceptional halt or a fault. It is what the lift theorem asks (`Blanc.Lift.Stops`). No longer an
antecedent of the frame rules (prefix form); kept for `PosmPastRules` and the old form
`PosmFrameRulesStopsAt`. -/
def FrameStops (F : Frame.Run.Node) : Prop := ∃ ex, F.exit = .ok ex ∧ Blanc.Lift.Stops ex

/-- A finished frame stops. The headline's carry meets only finished frames. -/
theorem frameStops_of_finished {F : Frame.Run.Node} (finished : Frame.rawFinished F.exit = true) :
    FrameStops F := by
  rcases F with ⟨r, out, t⟩
  rcases out with _ | ⟨o, s⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at finished
  exact ⟨.finished o s, rfl, trivial⟩

/-- The byte strings the frame's own steps hash. (The same list as F2's `frameHashes`, which sits
behind the manager's lift; this module does not import that.) -/
def ownHashes (F : Frame.Run.Node) : List Bytes :=
  (Frame.Run.spine F.run).filterMap fun y => hashedAt? (bare y)

/-- **Hash separation over a list of preimages, for the position manager**: `PreApart`
(`Proof/Interface.lean`) with the position manager's eleven plain slots. `[antecedent]`: the carry
gives it from `PosmSlotsApart`, of which any sublist inherits it. -/
def PosmPreApart (P : List Bytes) : Prop :=
  (∀ x ∈ P, ∀ y ∈ P, ∀ i ∈ slotOffsets, ∀ j ∈ slotOffsets, hashSlot x i = hashSlot y j → x = y ∧ i = j) ∧
    ∀ x ∈ P, ∀ i ∈ slotOffsets, ∀ n < Posm.plainSlots, hashSlot x i ≠ n

/-- **The preimages of the words watched**: those of position `t` as world `ref` names them, with
the operator word of its owner for account `a`, and the lock's constant. It is the list
`PosmSlotsApart hist ref t a` watches, so the statements' hash premises give `PosmPreApart` of it
with what a frame hashed. -/
def watchedPre (ref : World) (t : U256) (a : Address) : List Bytes :=
  Posm.listedPre ref t a ++ [asciiBytes "LockedBy"]

/-- **The call view lists the frame's hashing steps**: every node of the frame's own spine that
hashes is among the steps of `items`. Only the hashing steps are asked (Neon finding 8): a call
view lists a call node as a call, not as a step. -/
def HashStepsSeen (F : Frame.Run.Node) (items : List Item) : Prop :=
  ∀ n ∈ Frame.Run.spine F.run, (hashedAt? (bare n)).isSome = true → Item.step n.start ∈ everywhere items

/-- A frame's own hash inputs appear in the call view whenever that view contains its
hashing steps. The account is the one whose code executes those steps. -/
theorem ownHashes_mem_hashedBy {F : Frame.Run.Node} {acct : Address} {items : List Item}
    (runs : RunsAs acct F.start.context = true) (seen : HashStepsSeen F items) :
    ∀ x ∈ ownHashes F, x ∈ hashedBy acct items := by
  intro x member
  obtain ⟨n, inSpine, hashed⟩ := List.mem_filterMap.mp member
  apply List.mem_filterMap.mpr
  refine ⟨Item.step n.start, seen n inSpine (by rw [hashed]; rfl), ?_⟩
  have atStep : RunsAs acct n.start.context = true := by
    rw [spine_context F.run n inSpine]
    exact runs
  change (if RunsAs acct n.start.context = true then hashInput? n.start else none) = some x
  rw [ite_eq_left atStep]
  exact hashed

/-- Specialize the withdrawal's position-manager hash premise to one frame's own
hashes and the words watched for this position and observer. -/
theorem preApart_of_posmSlotsApart {hist : History} {ref : World} {t : U256} {a : Address}
    {run : List Item} {F : Frame.Run.Node} (apart : PosmSlotsApart hist ref t a run)
    (included : ∀ x ∈ ownHashes F, x ∈
      (hist.runs.flatMap fun r => hashedBy Posm.addr (blockDid r)) ++ hashedBy Posm.addr run) :
    PosmPreApart (ownHashes F ++ watchedPre ref t a) := by
  apply hashSlotsApart_of_spacing apart.1 apart.2
  intro x member
  rcases List.mem_append.mp member with own | watched
  · exact List.mem_append_left _ (included x own)
  · exact List.mem_append_right _ watched

/-- A position-manager frame whose hashing steps are observed either in a completed block or in
the specified call view inherits slot separation for its own hashes and the observer's words. -/
theorem PosmFrame.preApart_of_seen {hist : History} {ref : World} {t : U256} {a : Address}
    {run : List Item} {F : Frame.Run.Node} (frame : PosmFrame F)
    (apart : PosmSlotsApart hist ref t a run)
    (seen : (∃ r ∈ hist.runs, HashStepsSeen F (blockDid r)) ∨ HashStepsSeen F run) :
    PosmPreApart (ownHashes F ++ watchedPre ref t a) := by
  apply preApart_of_posmSlotsApart apart
  intro x member
  rcases seen with ⟨r, inHist, inBlock⟩ | inRun
  · exact List.mem_append_left _ (List.mem_flatMap.mpr
      ⟨r, inHist, ownHashes_mem_hashedBy frame.runsAs inBlock x member⟩)
  · exact List.mem_append_right _ (ownHashes_mem_hashedBy frame.runsAs inRun x member)

/-! ## 2. The words of a position, and the position manager's own check -/

/-- The slot of a token-keyed word of the position manager (`_ownerOf`, `getApproved`,
`subscriber`, `positionInfo`, by the mapping's base). -/
def tokenSlot (t : U256) (base : Nat) : Nat := hashSlot (Posm.tokenPre t base) 0

/-- The slot of `isApprovedForAll[h][a]`. -/
def operatorSlot (h a : Address) : Nat := hashSlot (Posm.operatorPre h a) 0

/-- The slot of word `j` (of three) of the pool key filed for position `t` as `ref` names it. -/
def filedSlot (ref : World) (t : U256) (j : Nat) : Nat := hashSlot (Posm.poolKeyPre ref t) j

/-- **The tick spacing the bytecode reads of the filed key**, in world `w`: the 24 bits at offset
184 of the key's second word. The position manager rewrites a filed key only while this reads
zero. It is the field `filedUnder` reads as `tickSpacing`. -/
def spacingBits (w ref : World) (t : U256) : Nat := bits (sload Posm.addr w (filedSlot ref t 1)) 184 24

/-- **The holder of the position manager's lock** in a world (`Locker.get()`, which
`msgSender()` returns): the address in the transient lock word. Zero when no request is in
progress (`Lp.NoRequest`). -/
def locker (w : World) : Address := wordAddr (tload Posm.addr w Posm.lockSlot)

/-- The frame's sender (`msg.sender`). -/
def senderOf (F : Frame.Run.Node) : Address := F.start.context.caller

/-- The selector of the frame's call data: the entry the dispatcher takes. -/
def entrySelector (F : Frame.Run.Node) : Nat := calldataSelector F.start.context.calldata

/-- **The position manager's own check passes for `a` on `t`**: `a` is the token's owner, its
approved address, or an operator of its owner. It is what the bytecode compares, and no more:
`Lp.ApprovedOrOwner` also asks that the token exists and that `a` is not zero, which the code does
not check on every path (solmate's `transferFrom` does not ask the token to exist; no path asks
`a ≠ 0`). The carry adds the two from its invariant and `NoCallFromZero`
(`approvedOrOwner_iff_passes`). -/
def Passes (w : World) (a : Address) (t : U256) : Prop :=
  a = Lp.owner w t ∨ a = Lp.approved w t ∨ Lp.IsOperator w (Lp.owner w t) a

/-- `Lp.ApprovedOrOwner` is the code's check with the two conditions the code leaves out. -/
theorem approvedOrOwner_iff_passes (w : World) (a : Address) (t : U256) :
    Lp.ApprovedOrOwner w a t ↔ Lp.owner w t ≠ 0 ∧ a ≠ 0 ∧ Passes w a t := Iff.rfl

/-! ## 3. A check that precedes a step, in the same frame -/

/-- `revokeNonce(uint256)`. -/
def selRevokeNonce : Nat := selector "revokeNonce(uint256)"

/-- `unlock(bytes)`, which the position manager sends the manager. -/
def selUnlockSent : Nat := selector "unlock(bytes)"

/-- `unlockCallback(bytes)`, the entry the manager calls back. -/
def selCallbackEntry : Nat := selector "unlockCallback(bytes)"

/-- **`g` is a node of `F`'s own steps, at or before `w`.** (The spine of a node of a frame's
spine is the rest of that spine.) -/
def Upto (F g w : Frame.Run.Node) : Prop :=
  g ∈ Frame.Run.spine F.run ∧ w ∈ Frame.Run.spine g.run

/-- **No outside call that can change state from `g` up to `w`**: every call the frame's own steps
make from `g` on, before `w`, is a static call. -/
def QuietUpto (g w : Frame.Run.Node) : Prop :=
  ∀ x ∈ Frame.Run.spine g.run, w ∈ Frame.Run.spine x.run → x ≠ w →
    ∀ s, nodeSpawn x = some s → s.child.message.context.isStatic = true

/-- **`G` is checked before the step `w`**: it holds in the world at a node `g` of the same
frame, at or before `w`, with no outside call that can change state between the two. -/
def CheckedBefore (F w : Frame.Run.Node) (G : World → Prop) : Prop :=
  ∃ g, Upto F g w ∧ QuietUpto g w ∧ G (nodeWorldN g)

/-- **`G` is checked earlier in the frame than the step `w`**, with outside calls possibly between
the two. Used for one store only (`PosmFrameStores.subscriber`). -/
def CheckedEarlier (F w : Frame.Run.Node) (G : World → Prop) : Prop :=
  ∃ g, Upto F g w ∧ G (nodeWorldN g)

/-- A check with no call between is a check earlier. -/
theorem CheckedBefore.earlier {F w : Frame.Run.Node} {G : World → Prop} (h : CheckedBefore F w G) :
    CheckedEarlier F w G := by
  obtain ⟨g, upto, -, holds⟩ := h
  exact ⟨g, upto, holds⟩

/-- **The frame's calls return the lock as they found it**: for every call of the frame's own
steps, the lock's holder where the frame resumes is the holder where it called. `[antecedent]`:
the carry proves it of every call, kept or failed, by induction on the calls nested in it
(`PosmFrameShape.lockRestored` is the step for a frame of the position manager; no other
account's code writes the position manager's transient storage). -/
def LockKept (F : Frame.Run.Node) : Prop :=
  ∀ c ∈ Frame.Run.spine F.run, IsCallNode c = true → ∀ n, c.parentNext = some n →
    locker (nodeWorldN n) = locker (nodeWorldN c)

/-- **Who holds the lock where a handler checks it**, in world `w` of frame `F`, by the entry the
frame took (revised 2026-12-11, Neon finding 2):

1. entered by `modifyLiquiditiesWithoutUnlock`, which takes the lock for its sender before it runs
   the actions: the frame's own sender;
2. entered by `unlockCallback`, which only the manager may call, and sent by the manager: whoever
   held the lock where the frame was entered. The carry finds the holder from the frame that
   called the manager's `unlock` (`PosmFrameShape.unlockCalls`, with `ManagerCallbackStatement`).

The entry is part of each case. Without it, the frame of the position manager's `receive()` that
the manager's `take` of ether runs (sender the manager, the lock clear) met case 2 with holder
zero, and `Passes w 0 t` holds of a token with no approval. -/
def LockerIs (F : Frame.Run.Node) (w : World) : Prop :=
  (entrySelector F = selModifyLiquiditiesWithoutUnlock ∧ locker w = senderOf F) ∨
    (entrySelector F = selCallbackEntry ∧ senderOf F = manager ∧ locker w = locker (nodeWorldN F))

/-- **The check of an ERC-721 entry** (`approve`, the transfers, `subscribe`, `unsubscribe`): the
frame's sender passes for `t`. -/
def SenderPasses (F : Frame.Run.Node) (t : U256) (w : World) : Prop := Passes w (senderOf F) t

/-- **The check of an action handler** (`onlyIfApproved(msgSender(), tokenId)`: increase,
decrease, burn, and increase from deltas; minting from deltas checks `Unminted` instead): the
holder of the lock passes for `t`; and, if the
frame's calls return the lock as they found it, the holder is who `LockerIs` says. -/
def LockerPasses (F : Frame.Run.Node) (t : U256) (w : World) : Prop :=
  Passes w (locker w) t ∧ (LockKept F → LockerIs F w)

/-- **The check of a minting** (solmate's `_mint`: `ALREADY_MINTED`): token `t` has no owner. -/
def Unminted (t : U256) (w : World) : Prop := Lp.owner w t = 0

/-- **The check before a pool key is filed**: the tick spacing filed there reads zero. -/
def Unfiled (ref : World) (t : U256) (w : World) : Prop := spacingBits w ref t = 0

/-- **`w` is a store of `F`'s own steps to `slot`**: a node of the frame's own spine (not of a call
nested in it) that executes an `SSTORE` with that key, whether or not the word changes (F2's
notion of a store). -/
def StoreTo (F w : Frame.Run.Node) (slot : Nat) : Prop :=
  w ∈ Frame.Run.spine F.run ∧ Blanc.Lift.IsSStoreNode w ∧ (Blanc.Lift.SStoreKey w).toNat = slot

/-- The word an `SSTORE` node stores. -/
def storedWord (w : Frame.Run.Node) : Nat := (Blanc.Lift.SStoreVal w).toNat

/-- **The frame makes no call from `w` on**: no node of its own spine, at or after `w`, makes a
call (static or not). -/
def NoCallAfter (w : Frame.Run.Node) : Prop :=
  ∀ x ∈ Frame.Run.spine w.run, ∀ s, nodeSpawn x ≠ some s

/-- **A store whose frame finishes, or after which the frame makes no call.** Asked of the two
permit stores (Neon finding 4). A frame that finishes is a call that succeeded, so its store is
`PermitAccepted`'s, which the conduct premise refutes; a frame that does not finish keeps none of
its stores, and with no call after the store nobody sees the word before it is undone.

The disjunct is needed in the prefix form: the deployed `permit` and `permitForAll` emit their
event after the store, and a caller who gives the frame too little gas makes it halt there, so
"the frame finishes" alone is false of that frame (shown by execution,
`Exec/IntegrityInterfaceCheck.lean`). -/
def FinishesOrQuietAfter (F w : Frame.Run.Node) : Prop :=
  Frame.rawFinished F.exit = true ∨ NoCallAfter w

/-- **The pool-id bits of a record word**: its top 200 bits, `bytes25(poolId)`. -/
def idBits (word : Nat) : Nat := word / 2 ^ 56

/-- **A minting's record names the key it hashed**: a node of the frame at or before `w` hashed a
key (`PoolId.toId`: 160 bytes, the five words of a `PoolKey`), and the word `w` stores has as its
pool-id bits the top 200 bits of that hash. -/
def RecordOfHashedKey (F w : Frame.Run.Node) : Prop :=
  ∃ g pre, Upto F g w ∧ hashedAt? (bare g) = some pre ∧ pre.length = 160 ∧
    idBits (storedWord w) = keccakN pre / 2 ^ 56

/-! ## 4. The entries, by selector -/

/-- The three transfers. -/
def transferSelectors : List Nat := [selTransferFrom, selSafeTransferFrom, selSafeTransferFromData]

/-- The entries that write an approval on the sender's check: `approve`, and the transfers (which
clear it). -/
def approvalSelectors : List Nat := selApprove :: transferSelectors

/-- The entries that write a subscriber or the record's subscriber flag on the sender's check:
`subscribe`, `unsubscribe`, and the transfers (which unsubscribe). -/
def subscriptionSelectors : List Nat := selSubscribe :: selUnsubscribe :: transferSelectors

/-! ## 5. The per-frame obligation (the walks' deliverable) -/

/-- **What a frame of the position manager may store to the words of position `t`**, as world
`ref` names them (its owner `Lp.owner ref t` for the operator word, its record's id prefix for the
filed key), with the operator word of account `a`. One clause per word. Each says: a store of the
frame's own steps to that word is licensed in one of the ways listed. -/
structure PosmFrameStores (F : Frame.Run.Node) (ref : World) (t : U256) (a : Address) : Prop where
  /-- **The owner word** (`_ownerOf[t]`) is stored by a transfer after the sender's check; by a
  handler after the locker's check, and then it is cleared (a burn); or by a minting, after the
  token is found to have no owner. `[value identity]` -/
  owner : ∀ w, StoreTo F w (tokenSlot t Posm.ownerOfBase) →
    (entrySelector F ∈ transferSelectors ∧ CheckedBefore F w (SenderPasses F t)) ∨
      (wordAddr (storedWord w) = 0 ∧ CheckedBefore F w (LockerPasses F t)) ∨
      CheckedBefore F w (Unminted t)
  /-- **The approval word** (`getApproved[t]`) is stored by `approve` or a transfer after the
  sender's check; by a handler after the locker's check, and then it is cleared (a burn); or by
  `permit` for `t`, which is `PermitAccepted`'s first form once the frame's call succeeds. The
  permit's store follows a check that the token has an owner (the signature is verified against
  the owner, and `verify`'s ecrecover route refuses the zero signer), and its frame finishes or
  makes no call after it (`FinishesOrQuietAfter`). (Revised 2026-12-11, Neon findings 3a and 4.)

  The check is that the token has an owner *or that address zero has code* (agreed with WSL
  2026-12-11): `SignatureVerification.verify` takes the ERC-1271 route when the signer has code and
  does not check that the signer is nonzero, so for a token with no owner a codeful address zero
  could approve it. The consumer after `readAt` refutes `permit` by its selector (U3); the past
  (C4) will need address zero codeless. `[value identity]` -/
  approved : ∀ w, StoreTo F w (tokenSlot t Posm.approvedBase) →
    (entrySelector F ∈ approvalSelectors ∧ CheckedBefore F w (SenderPasses F t)) ∨
      (wordAddr (storedWord w) = 0 ∧ CheckedBefore F w (LockerPasses F t)) ∨
      (entrySelector F = selPermit ∧ calldataWord F.start.context.calldata 1 = t.toNat ∧
        CheckedBefore F w (fun x => Lp.owner x t ≠ 0 ∨ (x.state.get 0).code.size ≠ 0) ∧
        FinishesOrQuietAfter F w)
  /-- **The operator word of the owner for `a`** (`isApprovedForAll[owner][a]`) is stored by
  `setApprovalForAll` sent by that owner; or by `permitForAll` naming that owner, and then either
  its flag is set (`PermitAccepted`'s second form) or the word stored makes `a` no operator; the
  owner named is not zero, and the frame finishes or makes no call after the store (revised
  2026-12-11, Neon findings 3 and 4). The owner is hashed into the key, so the identity is by data
  flow, as F2's was.

  The owner named is not zero *or address zero has code* where the frame checks it (agreed with WSL
  2026-12-11): `permitForAll` never checks that the named owner is nonzero, and
  `SignatureVerification.verify` takes the ERC-1271 route for a signer with code, so a codeful
  address zero could make itself an operator's grantor. The consumer after `readAt` refutes
  `permitForAll` by its selector (U3); the past (C4) carries address zero codeless over
  `(posmFreshAt, readAt]` for both pre-approval routes. `[value identity]` -/
  operator : ∀ w, StoreTo F w (operatorSlot (Lp.owner ref t) a) →
    (entrySelector F = selSetApprovalForAll ∧ senderOf F = Lp.owner ref t) ∨
      (entrySelector F = selPermitForAll ∧
        wordAddr (calldataWord F.start.context.calldata 0) = Lp.owner ref t ∧
        (wordAddr (calldataWord F.start.context.calldata 0) ≠ 0 ∨
          CheckedBefore F w (fun x => (x.state.get 0).code.size ≠ 0)) ∧
        (calldataWord F.start.context.calldata 2 ≠ 0 ∨ bits (storedWord w) 0 8 = 0) ∧
        FinishesOrQuietAfter F w)
  /-- **The subscriber word** (`subscriber[t]`) is stored by `subscribe`, `unsubscribe` or a
  transfer after the sender's check; or by a handler that checked the locker earlier in the frame
  (a burn removes the subscriber after the manager's liquidity call, so here, and only here, an
  outside call lies between the check and the store). `[value identity]` -/
  subscriber : ∀ w, StoreTo F w (tokenSlot t Posm.subscriberBase) →
    (entrySelector F ∈ subscriptionSelectors ∧ CheckedBefore F w (SenderPasses F t)) ∨
      CheckedEarlier F w (LockerPasses F t)
  /-- **The record word** (`positionInfo[t]`) is stored by `subscribe`, `unsubscribe` or a transfer
  after the sender's check, and then only its low byte (the subscriber flag) can differ from the
  word in place; by a handler after the locker's check, and then it is cleared (a burn); or by a
  minting, after the token is found to have no owner, and then its pool-id bits are
  `bytes25(poolKey.toId())` of the key the minting hashed (`RecordOfHashedKey`). (Revised
  2026-12-11, Neon finding 5, design F1.)

  How the carry keeps `RecordKept` across a call of an account that may act at the reading, which
  `KeptBy` jumps with `SamePosition` only: inside the call the record's id bits can change only by
  a burn (the word cleared, then the owner) followed by a minting of the same token; the minting's
  id bits are those of the key it hashed, and the key filed under them is that key or one filed
  before it under the same rule (`filed`). `SamePosition` at the call's end says the key filed
  under the new id bits decodes to the reading's key; equal keys hash alike, so the new id bits
  are the reading's. The step from "a key filed under id bits `p` hashes to `p`" is the
  carry's invariant over the history, from the fresh position manager (no key filed) and these two
  clauses; the hash premise keeps the filed words of distinct id bits apart. `[value identity]` -/
  info : ∀ w, StoreTo F w (tokenSlot t Posm.infoBase) →
    (entrySelector F ∈ subscriptionSelectors ∧ CheckedBefore F w (SenderPasses F t) ∧
        storedWord w / 2 ^ 8 = sload Posm.addr (nodeWorldN w) (tokenSlot t Posm.infoBase) / 2 ^ 8) ∨
      (storedWord w = 0 ∧ CheckedBefore F w (LockerPasses F t)) ∨
      (CheckedBefore F w (Unminted t) ∧ RecordOfHashedKey F w)
  /-- **The three words of the filed pool key** are stored only after its tick spacing is read as
  zero (a minting files a key only where none is filed). `[value identity]` -/
  filed : ∀ w, ∀ j < 3, StoreTo F w (filedSlot ref t j) → CheckedBefore F w (Unfiled ref t)

/-- **What a frame of the position manager does that needs no hash premise**: the calls it makes
to the manager that matter, and the lock. -/
structure PosmFrameShape (F : Frame.Run.Node) : Prop where
  /-- **A call to the manager's `modifyLiquidity` whose salt is `t`** (the call names position
  `t`'s record: the position manager is the owner and the token id the salt) is made by a handler
  after the locker's check for `t`, or by a minting of `t`. The identity is by data flow: the salt
  sent is the token id checked. With F2 (`positionStoresOwned`) this is all that can change the
  liquidity and the fee snapshots of `t`'s position. `[no preimage]` -/
  liquidityCalls : ∀ (t : U256) (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run →
    nodeSpawn c = some s → s.child.message.context.recipient = manager →
    calldataSelector s.child.message.context.calldata = selModifyLiquidity →
    calldataWord s.child.message.context.calldata 8 = t.toNat →
    CheckedBefore F c (LockerPasses F t) ∨ CheckedBefore F c (Unminted t)
  /-- **A call to the manager's `unlock`** is made while the frame's own sender holds the lock
  (`modifyLiquidities` takes the lock for its sender, then calls). So the lock a callback finds is
  the sender of the request it serves. `[no preimage]` -/
  unlockCalls : ∀ (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run →
    nodeSpawn c = some s → s.child.message.context.recipient = manager →
    calldataSelector s.child.message.context.calldata = selUnlockSent →
    locker (nodeWorldN c) = senderOf F
  /-- **A frame that finishes leaves the lock as it found it**, if its calls do: where it executes
  its last instruction the holder is the one at its entry (`isNotLocked` takes the lock only when
  it is clear, and clears it before returning). `[no preimage]` -/
  lockRestored : LockKept F → ∀ m ∈ Frame.Run.spine F.run, IsFinishNode m = true →
    locker (nodeWorldN m) = locker (nodeWorldN F)

/-- **The frame rules at one frame.** If `F` is a frame of the position manager, whose static
calls keep the protected accounts and whose sizes fit, then, whatever its exit (prefix form; Neon
finding 6):

1. `PosmFrameShape F`; and
2. for every position `t` as a world `ref` names it and every account `a`, if what the frame
   hashed and the preimages of the words watched are hash-separated, `PosmFrameStores F ref t a`.

Nothing about what the frame's calls do is assumed or promised, but for `LockKept` where a clause
names it. -/
def PosmFrameRulesAt (F : Frame.Run.Node) : Prop :=
  PosmFrame F → AllStaticProtectedKept F → FrameSized F →
    PosmFrameShape F ∧
      ∀ (ref : World) (t : U256) (a : Address), PosmPreApart (ownHashes F ++ watchedPre ref t a) →
        PosmFrameStores F ref t a

/-- **The frame rules at one frame, in their old form** (before 2026-12-11): as
`PosmFrameRulesAt`, for a frame that stops (`FrameStops`). Kept for proofs written against it. -/
def PosmFrameRulesStopsAt (F : Frame.Run.Node) : Prop :=
  PosmFrame F → FrameStops F → AllStaticProtectedKept F → FrameSized F →
    PosmFrameShape F ∧
      ∀ (ref : World) (t : U256) (a : Address), PosmPreApart (ownHashes F ++ watchedPre ref t a) →
        PosmFrameStores F ref t a

/-- The prefix form gives the old form: a frame that stops is a frame. -/
theorem PosmFrameRulesAt.stops {F : Frame.Run.Node} (rules : PosmFrameRulesAt F) :
    PosmFrameRulesStopsAt F :=
  fun frame _ static sized => rules frame static sized

/-- **The frame rules** (the walks' deliverable, rows B2a to B2h): `PosmFrameRulesAt`, of every
frame. -/
def PosmFrameRules : Prop := ∀ F : Frame.Run.Node, PosmFrameRulesAt F

/-- **B1** (store keys and call classification) proves this, and the two facts every B2 row
starts from: under `PosmPreApart`, a store whose key is a watched word of `t` is at one of that
word's store sites; and only the sites the clauses name can send the manager `modifyLiquidity`
or `unlock`.

**A frame of the position manager sends only calls, static calls and delegate calls to its own
address** (operand form, revised 2026-12-11, Neon finding 1): every message instruction a frame of
the position manager reaches, with any selector and whatever the frame's exit, is `CALL`,
`STATICCALL` or `DELEGATECALL` (no `CALLCODE`, no creation), and a `DELEGATECALL`'s target
operand is the frame's own recipient. It is about the operand, before the EVM resolves the
target's code: whether the code at the position manager's address is `Posm.code` (not an EIP-7702
delegation, not destroyed) is not the walks' but C1's (`PosmCodeHeldStatement`). With the two, every
frame that runs as the position manager runs `Posm.code` (`CodeStaysStatement`). No hash premise,
no token. Proved over the deployed runtime by `Lift.UniswapV4.PositionManager.message_opcode_cases`
and `delegatecall_site_operand`. `[no preimage]` -/
def PosmDelegatesToSelf : Prop :=
  ∀ F : Frame.Run.Node, PosmFrame F → ∀ x ∈ Frame.Run.spine F.run, ∀ m : MessageOp,
    x.start.context.code.getOp x.start.pc = some (.next (.message m)) →
      (m = .call ∨ m = .staticcall ∨ m = .delegatecall) ∧
        (m = .delegatecall → ∃ gas rest, x.start.state.stack = gas :: F.start.context.recipient.toU256 :: rest)

/-! ## 6. What a minting and a burn do besides (for the past; a candidate) -/

/-- **What the past induction (C4) needs of a frame, beyond the checks**, for position `t`.

The past induction shows that a position that exists has a record and a filed key that a minting
put there (`KeyFiledStatement`). The checks of `PosmFrameStores` say who may store; these two say
what a minting and a burn leave. **A candidate**: C4's induction is not written, and whoever
writes it may amend these before B2f is walked against them. -/
structure PosmFramePast (F : Frame.Run.Node) (t : U256) : Prop where
  /-- **A minting completes.** A store of an owner that is not zero for `t`, in a frame that is
  not a transfer and that finishes, is followed in the same frame, with no outside call between,
  by a call to the manager's `modifyLiquidity` with salt `t` that succeeded; and where that call
  is made, if the tick spacing filed for `t` reads zero then the key the call sends has tick
  spacing zero. (A minting files its key where none is filed, then sends the manager that key,
  and fails if the manager's call fails.) With the manager's side, a minted position has its key
  filed. `[value identity]` -/
  minted : ∀ w, StoreTo F w (tokenSlot t Posm.ownerOfBase) → entrySelector F ∉ transferSelectors →
    wordAddr (storedWord w) ≠ 0 → Frame.rawFinished F.exit = true →
    ∃ c s, c ∈ Frame.Run.spine w.run ∧ QuietUpto w c ∧ nodeSpawn c = some s ∧
      s.child.message.context.recipient = manager ∧
      calldataSelector s.child.message.context.calldata = selModifyLiquidity ∧
      calldataWord s.child.message.context.calldata 8 = t.toNat ∧ succeeded s.result = true ∧
      (spacingBits (nodeWorldN c) (nodeWorldN c) t = 0 →
        bits (calldataWord s.child.message.context.calldata 3) 0 24 = 0)
  /-- **A record that changes is a burn's or a minting's.** A store to the record word of `t`
  that changes more than its low byte is followed in the same frame, with no outside call
  between, by a store that clears the owner word (a burn clears the record, then the owner); or
  the token had no owner where it was last checked (a minting). So the record of a position that
  exists keeps its id prefix. `[value identity]` -/
  recordChange : ∀ w, StoreTo F w (tokenSlot t Posm.infoBase) →
    storedWord w / 2 ^ 8 ≠ sload Posm.addr (nodeWorldN w) (tokenSlot t Posm.infoBase) / 2 ^ 8 →
    (∃ w', w' ∈ Frame.Run.spine w.run ∧ QuietUpto w w' ∧
        StoreTo F w' (tokenSlot t Posm.ownerOfBase) ∧ wordAddr (storedWord w') = 0) ∨
      CheckedBefore F w (Unminted t)

/-- **The rules for the past at one frame**: `PosmFramePast`, if the frame is a frame of the
position manager that stops, under the other antecedents of `PosmFrameRulesAt`. Unlike the frame
rules it keeps `FrameStops`: `minted` and `recordChange` speak of steps after the store, and the
past induction reads only what blocks kept, which a halted frame does not add to. -/
def PosmFramePastAt (F : Frame.Run.Node) : Prop :=
  PosmFrame F → FrameStops F → AllStaticProtectedKept F → FrameSized F →
    ∀ (ref : World) (t : U256) (a : Address), PosmPreApart (ownHashes F ++ watchedPre ref t a) →
      PosmFramePast F t

/-- **The rules for the past**: `PosmFramePastAt`, of every frame. By row (`posmPastRules_of_rows`):
B2f's for the minting and the burn handlers, which make both kinds of store; B2c's for the
transfers, which store a non-zero owner (`minted` excludes them by selector) and a record word that
changes only in its low byte (`recordChange`'s antecedent fails); B2d's for `subscribe` and
`unsubscribe`, whose record store changes only the low byte too; and the other rows', whose entries
make neither store. (Corrected 2026-12-11, Neon finding 11: the transfers and the subscription
entries do store.) -/
def PosmPastRules : Prop := ∀ F : Frame.Run.Node, PosmFramePastAt F

/-! ## 6b. A request with no burn and no minting (H-req, for the companion) -/

/-- The data the manager sends the position manager's `unlockCallback` for a request whose
actions are `acts`: the bytes `modifyLiquidities` passed to `unlock`, as an ABI `bytes`. -/
def callbackRequest (acts : List PosmAction) : Bytes :=
  (wordOf selCallbackEntry).drop 28 ++ wordOf 32 ++ Lp.abiBytes (encodeActions acts)

/-- **The frame is entered with a request whose actions are `acts`**, in the plain encoding:
`modifyLiquidities` with some deadline, or `unlockCallback` as the manager calls it back. -/
def RunsRequest (F : Frame.Run.Node) (acts : List PosmAction) : Prop :=
  (∃ deadline, F.start.context.calldata = actionsRequest (.unlocking deadline) acts) ∨
    F.start.context.calldata = callbackRequest acts

/-- **An action that neither burns nor mints**: its code is not `MINT_POSITION` (`0x02`),
`BURN_POSITION` (`0x03`) or `MINT_POSITION_FROM_DELTAS` (`0x05`). -/
def _root_.Blanc.V4.PosmAction.Spares (act : PosmAction) : Prop :=
  act.code ≠ 0x02 ∧ act.code ≠ 0x03 ∧ act.code ≠ 0x05

/-- **H-req: a request with no burn and no minting stores none of a token's words** (Neon finding
7, design F4). In a frame of the position manager entered with `modifyLiquidities` or
`unlockCallback` whose actions contain no burn and no minting, under the antecedents of the frame
rules and the hash premise for `t`, no step of the frame's own stores to the owner, approval or
subscriber word of `t`, and a store to its record word keeps every bit from bit 8 up.

The companion needs it: inside the owner's own withdrawal the locker is the owner, who passes
every check, so the frame rules alone allow a burn there, and after a burn a stranger could mint
the token again. The withdrawal request (a decrease and a take) is such a request. Owned by rows
B2e (the request shell and its action loop) and B2f (the handlers that do run store none of these
words, but for the subscriber flag), with B2g's remainder (the twelve other actions store none).
`[value identity]` -/
def PosmRequestSpares : Prop :=
  ∀ F : Frame.Run.Node, PosmFrame F → AllStaticProtectedKept F → FrameSized F →
    ∀ acts : List PosmAction, RunsRequest F acts → (∀ act ∈ acts, act.Spares) →
      ∀ (ref : World) (t : U256) (a : Address), PosmPreApart (ownHashes F ++ watchedPre ref t a) →
        ∀ w, ¬ StoreTo F w (tokenSlot t Posm.ownerOfBase) ∧
          ¬ StoreTo F w (tokenSlot t Posm.approvedBase) ∧
          ¬ StoreTo F w (tokenSlot t Posm.subscriberBase) ∧
          (StoreTo F w (tokenSlot t Posm.infoBase) →
            storedWord w / 2 ^ 8 = sload Posm.addr (nodeWorldN w) (tokenSlot t Posm.infoBase) / 2 ^ 8)

/-! ## 7. The rows: who proves which part

`PosmFrameRules` is split by the frame's entry selector, one part per row of the price
(`d14-integrity-price-20261210.md`, section 5). `posmFrameRules_of_rows` puts the parts together. -/

/-- The frame rules, for the frames whose entry selector satisfies `S`. -/
def PosmFrameRulesOn (S : Nat → Prop) : Prop :=
  ∀ F : Frame.Run.Node, S (entrySelector F) → PosmFrameRulesAt F

/-- The old form of the frame rules (`PosmFrameRulesStopsAt`, frames that stop), for the frames
whose entry selector satisfies `S`. A row proved in this form still owes the prefix form. -/
def PosmFrameRulesStopsOn (S : Nat → Prop) : Prop :=
  ∀ F : Frame.Run.Node, S (entrySelector F) → PosmFrameRulesStopsAt F

/-- A row in the prefix form gives the old form. -/
theorem PosmFrameRulesOn.stops {S : Nat → Prop} (rules : PosmFrameRulesOn S) : PosmFrameRulesStopsOn S :=
  fun F selected => (rules F selected).stops

/-- **B2a** (`approve`, `setApprovalForAll`, `revokeNonce`) proves `approved`'s first disjunct
(the owner or an operator sends `approve`) and `operator`'s first (the key hashes the sender);
every other clause holds because these entries make no other watched store and no call. -/
def rowB2a : List Nat := [selApprove, selSetApprovalForAll, selRevokeNonce]

/-- **B2b** (`permit`, `permitForAll`) proves `approved`'s third disjunct (the frame is `permit`
for `t`) and `operator`'s second (`permitForAll` names the owner; a clear flag stores a word that
makes no operator); its calls are static (signature checks), and it makes no other watched
store. -/
def rowB2b : List Nat := [selPermit, selPermitForAll]

/-- **B2c** (`transferFrom` and the two `safeTransferFrom`) proves the first disjuncts of `owner`,
`approved`, `subscriber` and `info` (all four stores follow the sender's check with no call
between; the unsubscribing store changes only the flag byte). -/
def rowB2c : List Nat := transferSelectors

/-- **B2d** (`subscribe`, `unsubscribe`) proves the first disjuncts of `subscriber` and `info`
(the sender's check, then the two stores, then the notifying call). -/
def rowB2d : List Nat := [selSubscribe, selUnsubscribe]

/-- The frames of rows B2e, B2f and (in part) B2g: the request's entries. Their part of the frame
rules is split by clause (`PosmShellRulesOn`, `PosmHandlerRulesOn`, joined by
`posmFrameRulesOn_rowB2ef`):

**B2e** (the request shell: `modifyLiquidities`, `modifyLiquiditiesWithoutUnlock`,
`unlockCallback`, the lock, the action loop) proves `PosmShellRulesOn`: `unlockCalls` and
`lockRestored`. It also gives the lemma B2f's checks rest on, `LockerIs` where a handler checks (the
second part of `LockerPasses`), and with B2f it owns `PosmRequestSpares` (H-req).

**B2f** (the six liquidity handlers, which run in the last two entries) proves
`PosmHandlerRulesOn`: `liquidityCalls`, and `PosmFrameStores` (the locker disjuncts of `owner`,
`approved`, `subscriber` and `info`, a burn; the minting disjuncts; `filed`, a minting); and its
part of `PosmPastRules` (mint, burn).

**B2g's remainder**: the twelve other actions run in these frames too, and B2g shows they make no
watched store and no `modifyLiquidity` call. It is a lemma inside B2f's proof of
`PosmHandlerRulesOn` (no clause of this interface names the action a step belongs to). -/
def rowB2ef : List Nat := [selModifyLiquidities, selModifyLiquiditiesWithoutUnlock, selCallbackEntry]

/-- **B2e's part, for frames whose entry selector satisfies `S`**: the shell's clauses of
`PosmFrameShape`, `unlockCalls` and `lockRestored`, under the antecedents of the frame rules. -/
def PosmShellRulesOn (S : Nat → Prop) : Prop :=
  ∀ F : Frame.Run.Node, S (entrySelector F) → PosmFrame F → AllStaticProtectedKept F → FrameSized F →
    (∀ (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run →
      nodeSpawn c = some s → s.child.message.context.recipient = manager →
      calldataSelector s.child.message.context.calldata = selUnlockSent →
      locker (nodeWorldN c) = senderOf F) ∧
    (LockKept F → ∀ m ∈ Frame.Run.spine F.run, IsFinishNode m = true →
      locker (nodeWorldN m) = locker (nodeWorldN F))

/-- **B2f's part (with B2g's remainder), for frames whose entry selector satisfies `S`**:
`liquidityCalls` and `PosmFrameStores`, under the antecedents of the frame rules. -/
def PosmHandlerRulesOn (S : Nat → Prop) : Prop :=
  ∀ F : Frame.Run.Node, S (entrySelector F) → PosmFrame F → AllStaticProtectedKept F → FrameSized F →
    (∀ (t : U256) (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run →
      nodeSpawn c = some s → s.child.message.context.recipient = manager →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = t.toNat →
      CheckedBefore F c (LockerPasses F t) ∨ CheckedBefore F c (Unminted t)) ∧
    ∀ (ref : World) (t : U256) (a : Address), PosmPreApart (ownHashes F ++ watchedPre ref t a) →
      PosmFrameStores F ref t a

/-- **B2e and B2f give the request entries' frame rules.** -/
theorem posmFrameRulesOn_of_shell_handlers {S : Nat → Prop} (shell : PosmShellRulesOn S)
    (handlers : PosmHandlerRulesOn S) : PosmFrameRulesOn S := by
  intro F selected frame static sized
  obtain ⟨unlockCalls, lockRestored⟩ := shell F selected frame static sized
  obtain ⟨liquidityCalls, stores⟩ := handlers F selected frame static sized
  exact ⟨⟨liquidityCalls, unlockCalls, lockRestored⟩, stores⟩

/-- The request entries' row, from its two parts. -/
theorem posmFrameRulesOn_rowB2ef (b2e : PosmShellRulesOn (· ∈ rowB2ef))
    (b2f : PosmHandlerRulesOn (· ∈ rowB2ef)) : PosmFrameRulesOn (· ∈ rowB2ef) :=
  posmFrameRulesOn_of_shell_handlers b2e b2f

/-- **B2h** (`multicall`) proves every clause for its own frame: its steps store nothing and call
only itself by `DELEGATECALL` (the delegated frames are frames of the other rows, with the sender
kept), so every store clause and the call clauses hold vacuously, and `lockRestored` holds because
its steps write no transient word (not vacuously: a `multicall` frame that finishes has finish
nodes). -/
def rowB2h : List Nat := [selMulticall]

/-- **B2g** (every other selector: the views, the Permit2 forwarders, `initializePool`,
`receive`, an unknown selector) proves every clause: no watched store and no `modifyLiquidity` or
`unlock` call (vacuous), and no write of the lock (`lockRestored`, which is not vacuous on a frame
that finishes). -/
def OtherEntry (sel : Nat) : Prop :=
  sel ∉ rowB2a ∧ sel ∉ rowB2b ∧ sel ∉ rowB2c ∧ sel ∉ rowB2d ∧ sel ∉ rowB2ef ∧ sel ∉ rowB2h

/-- **The rows give the frame rules**: every frame's entry selector is in one row. -/
theorem posmFrameRules_of_rows (b2a : PosmFrameRulesOn (· ∈ rowB2a)) (b2b : PosmFrameRulesOn (· ∈ rowB2b))
    (b2c : PosmFrameRulesOn (· ∈ rowB2c)) (b2d : PosmFrameRulesOn (· ∈ rowB2d))
    (b2ef : PosmFrameRulesOn (· ∈ rowB2ef)) (b2h : PosmFrameRulesOn (· ∈ rowB2h))
    (b2g : PosmFrameRulesOn OtherEntry) : PosmFrameRules := by
  intro F
  by_cases ha : entrySelector F ∈ rowB2a
  · exact b2a F ha
  by_cases hb : entrySelector F ∈ rowB2b
  · exact b2b F hb
  by_cases hc : entrySelector F ∈ rowB2c
  · exact b2c F hc
  by_cases hd : entrySelector F ∈ rowB2d
  · exact b2d F hd
  by_cases he : entrySelector F ∈ rowB2ef
  · exact b2ef F he
  by_cases hh : entrySelector F ∈ rowB2h
  · exact b2h F hh
  exact b2g F ⟨ha, hb, hc, hd, he, hh⟩

/-- The rules for the past, for the frames whose entry selector satisfies `S`. -/
def PosmPastRulesOn (S : Nat → Prop) : Prop :=
  ∀ F : Frame.Run.Node, S (entrySelector F) → PosmFramePastAt F

/-- **The rows give the rules for the past** (Neon finding 11): B2f's for the request entries
(mint, burn), B2c's and B2d's (whose record stores change only the low byte, and whose owner store
is a transfer's), and the other rows', which make neither store. -/
theorem posmPastRules_of_rows (b2a : PosmPastRulesOn (· ∈ rowB2a)) (b2b : PosmPastRulesOn (· ∈ rowB2b))
    (b2c : PosmPastRulesOn (· ∈ rowB2c)) (b2d : PosmPastRulesOn (· ∈ rowB2d))
    (b2ef : PosmPastRulesOn (· ∈ rowB2ef)) (b2h : PosmPastRulesOn (· ∈ rowB2h))
    (b2g : PosmPastRulesOn OtherEntry) : PosmPastRules := by
  intro F
  by_cases ha : entrySelector F ∈ rowB2a
  · exact b2a F ha
  by_cases hb : entrySelector F ∈ rowB2b
  · exact b2b F hb
  by_cases hc : entrySelector F ∈ rowB2c
  · exact b2c F hc
  by_cases hd : entrySelector F ∈ rowB2d
  · exact b2d F hd
  by_cases he : entrySelector F ∈ rowB2ef
  · exact b2ef F he
  by_cases hh : entrySelector F ∈ rowB2h
  · exact b2h F hh
  exact b2g F ⟨ha, hb, hc, hd, he, hh⟩

/-! ## 8. The carry side's pieces (stated, not proved) -/

/-- **Every call that runs as the position manager runs its code**, among what code did. -/
def PosmCodeRunsIn (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    made.message.context.recipient = Posm.addr → made.message.context.code = Posm.code

/-- **The account at the position manager's address holds `Posm.code`** where every call among
what code did starts: not an EIP-7702 delegation, not destroyed. -/
def PosmCodeHeldIn (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    made.start.state.getCode Posm.addr = Posm.code

/-- **C1a, stated** (Neon finding 1): from the position manager fresh at the end of block
`posmFreshAt`, the account at its address holds `Posm.code` wherever a call of a later block
starts. Owed by the carry side (C1): the bytes hold no `SELFDESTRUCT`, and no authorization can
set a delegation on an account whose key nobody holds. It is apart from the walks'
`PosmDelegatesToSelf`, which is about the operand of the code's own delegate call. -/
def PosmCodeHeldStatement : Prop :=
  ∀ (hist : History) (freshAt posmFreshAt readAt : Nat),
    UnderManagerForks hist → ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    ∀ blk ∈ hist.runs.drop (posmFreshAt + 1), PosmCodeHeldIn (blockDid blk)

/-- **C1a over the withdrawal's block**: the same, wherever a call starts in what the block in
progress did before the withdrawal and in what the withdrawal tried. -/
def PosmCodeHeldInSpanStatement : Prop :=
  ∀ (gasFigure : Lp.GasFigure) (hist : History) (freshAt posmFreshAt readAt : Nat) (held : Holding)
    (ask : Ask) (landing : BlockInProgress hist) (tx : Jaune.Transaction)
    (admitted : Transaction.Admitted) (execution : TopLevel.Execution),
    UnderManagerForks hist → ReadAtBlockEnds hist freshAt posmFreshAt readAt held →
    SendsAs gasFigure landing tx admitted held ask → IsRunAs landing tx admitted execution →
    PosmCodeHeldIn (didSoFar landing ++ [attempt execution])

/-- **C1, stated.** From the position manager fresh at the end of block `posmFreshAt`, every
call of a later block that runs as the position manager runs `Posm.code`. Owed by the carry side
(route: a call to the address runs the account's code, which C1a says is `Posm.code`; a delegated
frame of the position manager targets its own address, by `PosmDelegatesToSelf`, and so runs it
too; and the code sends no `CALLCODE`). -/
def CodeStaysStatement : Prop :=
  PosmDelegatesToSelf → ∀ (hist : History) (freshAt posmFreshAt readAt : Nat),
    UnderManagerForks hist → ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    (∀ blk ∈ hist.runs.drop (posmFreshAt + 1), PosmCodeHeldIn (blockDid blk)) →
    ∀ blk ∈ hist.runs.drop (posmFreshAt + 1), PosmCodeRunsIn (blockDid blk)

/-- **C1 over the withdrawal's block** (Neon finding 11: the companion's carry needs it, and no
piece owned it): every call that runs as the position manager in what the block in progress did
before the withdrawal and in what the withdrawal tried runs `Posm.code`. -/
def CodeStaysInSpanStatement : Prop :=
  PosmDelegatesToSelf →
    ∀ (gasFigure : Lp.GasFigure) (hist : History) (freshAt posmFreshAt readAt : Nat) (held : Holding)
      (ask : Ask) (landing : BlockInProgress hist) (tx : Jaune.Transaction)
      (admitted : Transaction.Admitted) (execution : TopLevel.Execution),
      UnderManagerForks hist → ReadAtBlockEnds hist freshAt posmFreshAt readAt held →
      SendsAs gasFigure landing tx admitted held ask → IsRunAs landing tx admitted execution →
      (∀ blk ∈ hist.runs.drop (posmFreshAt + 1), PosmCodeHeldIn (blockDid blk)) →
      PosmCodeHeldIn (didSoFar landing ++ [attempt execution]) →
      PosmCodeRunsIn (didSoFar landing ++ [attempt execution])

/-- **The manager calls `unlockCallback` only on the sender of the `unlock` it serves**, among what
code did: a call the manager's code makes with the selector of `unlockCallback` is made by a frame
of the manager entered with `unlock`, to that frame's sender. -/
def ManagerCallsBackToUnlocker (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items → ∀ ctx : CallContext,
    made.caller = some ctx → ctx.recipient = manager → ctx.code = managerCode →
    calldataSelector made.message.context.calldata = selCallbackEntry →
    calldataSelector ctx.calldata = selUnlockSent ∧ made.message.context.recipient = ctx.caller

/-- **C3a, stated** (design C3a, Neon findings 9 and 11): from the manager fresh at the end of
block `freshAt`, in every later block the manager calls `unlockCallback` only on the sender of the
`unlock` it serves. With `PosmFrameShape.unlockCalls` it is how the carry finds the holder of the
lock in case 2 of `LockerIs`. Owed by the carry side, from the manager's code (no hook call and no
transfer uses that selector). -/
def ManagerCallbackStatement : Prop :=
  ∀ (hist : History) (freshAt posmFreshAt readAt : Nat),
    UnderManagerForks hist → ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    ∀ blk ∈ hist.runs.drop (freshAt + 1), ManagerCallsBackToUnlocker (blockDid blk)

/-- **C3a over the withdrawal's block.** -/
def ManagerCallbackInSpanStatement : Prop :=
  ∀ (gasFigure : Lp.GasFigure) (hist : History) (freshAt posmFreshAt readAt : Nat) (held : Holding)
    (ask : Ask) (landing : BlockInProgress hist) (tx : Jaune.Transaction)
    (admitted : Transaction.Admitted) (execution : TopLevel.Execution),
    UnderManagerForks hist → ReadAtBlockEnds hist freshAt posmFreshAt readAt held →
    SendsAs gasFigure landing tx admitted held ask → IsRunAs landing tx admitted execution →
    ManagerCallsBackToUnlocker (didSoFar landing ++ [attempt execution])

/-- **The position's pool key is filed**, in world `w`: the tick spacing filed under its record's
id prefix does not read zero. So no minting rewrites the key (`PosmFrameStores.filed`). -/
def KeyFiled (w : World) (t : U256) : Prop := spacingBits w w t ≠ 0

/-- **C4, stated.** A position that exists at the end of block `readAt` has its pool key filed.
Owed by the carry side, by an induction over the past from the fresh position manager: a token
gets an owner only by a minting that completes (`PosmFramePast.minted`, with the manager's side),
its record keeps its id prefix while it exists (`recordChange`), and a filed key is not rewritten
(`PosmFrameStores.filed`).

Revised on 2026-12-10 by the user's decision (Neon finding 3): solmate's `transferFrom` does not
ask the token to have an owner, so a call from the zero address, or from an operator of the zero
address, could give an owner to a token that was never minted. The statement therefore takes no
call from the zero address after `posmFreshAt`, and the zero address's operator words for each
earlier caller kept apart (`PastCallersSlotsApart`): with the permit clauses' non-zero owner,
nothing then makes anybody an operator of the zero address or approved for a token nobody owns. -/
def KeyFiledStatement : Prop :=
  PosmDelegatesToSelf → PosmFrameRules → PosmPastRules →
    ∀ (hist : History) (freshAt posmFreshAt readAt : Nat) (t : U256) (read : World),
      UnderManagerForks hist → ContractsInPlaceBy hist freshAt posmFreshAt readAt →
      ExistsAtBlockEnd hist readAt t read → PositionSlotsApart hist read t (Lp.owner read t) →
      (∀ blk ∈ hist.runs.drop (posmFreshAt + 1), NoCallFromZero (blockDid blk)) →
      PastCallersSlotsApart hist posmFreshAt readAt read t →
      KeyFiled read t

/-- **The record and the filed key of `t` are, word for word, as at the reading**: the record
word but for its low byte (the subscriber flag), and the three words of the key filed under the
reading's id prefix.

`SamePosition` reads these decoded (addresses, a range, a tick spacing), which does not fix the
words. The carry needs the words: the slots the frame rules and the hash premise watch are named
by the reading's record, so a step from one block's end to the next is inductive only if the
record still names them. Across a call that `KeptBy` jumps, the record's id bits are kept by the
argument in `PosmFrameStores.info`'s comment, and the filed words because a filed key is never
rewritten (`filed`, with `KeyFiled`). -/
def RecordKept (read : World) (t : U256) (w : World) : Prop :=
  Posm.info w t / 2 ^ 8 = Posm.info read t / 2 ^ 8 ∧
    ∀ j < 3, sload Posm.addr w (filedSlot read t j) = sload Posm.addr read (filedSlot read t j)

/-- **Position `t` is kept in world `w`**: the two conclusions of `v4_position_kept_headline`,
read in one world, with `RecordKept`. It is the invariant the carry takes from one block's end to
the next. -/
def KeptAt (hist : History) (read : World) (t : U256) (w : World) : Prop :=
  SamePosition t read w ∧ RecordKept read t w ∧
    ∀ account, PosmSlotsApart hist read t account [] →
      Lp.ApprovedOrOwner w account t → Lp.ApprovedOrOwner read account t

/-- **C2, stated: the carry over one block.** With the frame rules, the code fact (C1's
conclusion), the manager's callback fact (C3a's) and the filed key (C4's): if position `t` is kept
at the end of block `n`, no earlier than the reading, and in block `n + 1` the accounts that may
act at the reading keep it (`KeptBy`), no permit is accepted, no call comes from the zero address
and the callers' slots are apart, then `t` is kept at the end of block `n + 1`, and nobody new may
act on it where any call of that block starts.

It is stated at the grain the joining theorem needs. Its proof goes through a lemma about one
call and what is inside it (the invariant at every node of a frame not nested in a call by an
account that may act at the reading; a call by such an account is jumped by `KeptBy`), which the
companion reuses; that lemma's statement is the carry's to fix. The frames it meets include those
that end in an exceptional halt, which the prefix form of the frame rules covers; a frame that
does not finish keeps nothing, and its calls are read by the rules up to where it halted. C3b (F2
in history form) and C5 (lane separation, from `PosmSlotsApart` to `PosmPreApart`) are inside this
piece. -/
def BlockCarryStatement : Prop :=
  PosmFrameRules →
    ∀ (hist : History) (freshAt posmFreshAt readAt : Nat) (t : U256) (read : World) (n : Nat)
      (inHist : n + 1 < hist.runs.length),
      UnderManagerForks hist → ContractsInPlaceBy hist freshAt posmFreshAt readAt →
      ExistsAtBlockEnd hist readAt t read →
      (∀ blk ∈ hist.runs.drop (posmFreshAt + 1), PosmCodeRunsIn (blockDid blk)) →
      (∀ blk ∈ hist.runs.drop (freshAt + 1), ManagerCallsBackToUnlocker (blockDid blk)) →
      KeyFiled read t →
      PositionSlotsApart hist read t (Lp.owner read t) → readAt ≤ n →
      KeptBy read t (blockDid hist.runs[n + 1]) →
      NoPermitAccepted (Lp.owner read t) t (blockDid hist.runs[n + 1]) →
      NoCallFromZero (blockDid hist.runs[n + 1]) →
      CallersSlotsApartIn hist read t [] (blockDid hist.runs[n + 1]) →
      KeptAt hist read t (stateWorld (hist.runs[n]'(Nat.lt_of_succ_lt inHist)).post.state) →
      KeptAt hist read t (stateWorld hist.runs[n + 1].post.state) ∧
        NobodyNewIn hist read t [] (blockDid hist.runs[n + 1])

/-- **The companion's carry, stated**: `v4_position_kept_throughout` from the same frame rules,
the walk hypothesis H-req (`PosmRequestSpares`, Neon finding 7: inside the owner's own request,
which runs no burn and no minting, the position manager stores none of the token's words), with
the code fact and the manager's callback fact over the span (the blocks after the fresh ones, the
block in progress and what the withdrawal tried) and the filed key. It reads frames that revert
and frames that halt. -/
def SpanCarryStatement : Prop :=
  PosmFrameRules → PosmRequestSpares →
    ∀ (gasFigure : Lp.GasFigure) (hist : History) (freshAt posmFreshAt readAt : Nat) (held : Holding)
      (ask : Ask) (landing : BlockInProgress hist) (tx : Jaune.Transaction)
      (admitted : Transaction.Admitted) (execution : TopLevel.Execution) (read : World),
      UnderManagerForks hist → ReadAtBlockEnds hist freshAt posmFreshAt readAt held →
      AtBlockEnd hist readAt read →
      SendsAs gasFigure landing tx admitted held ask → IsRunAs landing tx admitted execution →
      (∀ blk ∈ hist.runs.drop (posmFreshAt + 1), PosmCodeRunsIn (blockDid blk)) →
      PosmCodeRunsIn (didSoFar landing ++ [attempt execution]) →
      (∀ blk ∈ hist.runs.drop (freshAt + 1), ManagerCallsBackToUnlocker (blockDid blk)) →
      ManagerCallsBackToUnlocker (didSoFar landing ++ [attempt execution]) →
      KeyFiled read held.t →
      KeptThroughout hist readAt landing execution read held.t →
      NoCallFromZeroThroughout hist posmFreshAt landing execution →
      SpanSlotsApart hist readAt landing execution held read →
      ClosedAndSameThroughout hist readAt landing execution read held.t

/-! ## 9. The pieces meet -/

/-- A position is the same as itself. -/
theorem samePosition_refl (t : U256) (w : World) : SamePosition t w w :=
  ⟨rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩

/-- The reading keeps the position. -/
theorem keptAt_read (hist : History) (read : World) (t : U256) : KeptAt hist read t read :=
  ⟨samePosition_refl t read, ⟨rfl, fun _ _ => rfl⟩, fun _ _ mayAct => mayAct⟩

/-- An element at or after index `i` is in the list from `i` on. -/
theorem getElem_mem_drop {α : Type} {l : List α} {i j : Nat} (inList : j < l.length) (le : i ≤ j) :
    l[j] ∈ l.drop i := by
  refine List.mem_iff_getElem.mpr ⟨j - i, ?_, ?_⟩
  · rw [List.length_drop]
    omega
  · simp only [List.getElem_drop, Nat.add_sub_cancel' le]

/-- A hash premise over what an account hashed in the history and in `run` gives the same premise
with nothing hashed beyond the history. -/
theorem AccountSlotsApart.nil {acct : Address} {plain : Nat} {hist : History} {run : List Item}
    {watched : List Bytes} (apart : AccountSlotsApart acct plain hist run watched) :
    AccountSlotsApart acct plain hist [] watched := by
  obtain ⟨separated, clear⟩ := apart
  have sub : ∀ x ∈ (hist.runs.flatMap fun r => hashedBy acct (blockDid r)) ++ hashedBy acct [] ++ watched,
      x ∈ (hist.runs.flatMap fun r => hashedBy acct (blockDid r)) ++ hashedBy acct run ++ watched := by
    intro x member
    have empty : hashedBy acct [] = [] := by simp only [hashedBy, everywhere, List.filterMap_nil]
    rw [empty, List.append_nil] at member
    rcases List.mem_append.mp member with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ h)
    · exact List.mem_append_right _ h
  exact ⟨fun x hx y hy ne => separated x (sub x hx) y (sub y hy) ne, fun x hx => clear x (sub x hx)⟩

/-- The withdrawal's hash premise, with nothing hashed beyond the history, is the position's. -/
theorem WithdrawalSlotsApart.nil {hist : History} {w : World} {t : U256} {a : Address}
    {run : List Item} (apart : WithdrawalSlotsApart hist w t a run) : PositionSlotsApart hist w t a :=
  ⟨AccountSlotsApart.nil apart.1, AccountSlotsApart.nil apart.2⟩

/-- **The joining theorem: the pieces give `v4_position_kept_headline`.** From the walks'
deliverables (`PosmDelegatesToSelf`, `PosmFrameRules`, `PosmPastRules`) and the carry side's
stated pieces (C1a `PosmCodeHeldStatement`, C1 `CodeStaysStatement`, C3a
`ManagerCallbackStatement`, C4 `KeyFiledStatement`, C2 `BlockCarryStatement`), the statement
follows by induction on the blocks after the reading: the reading keeps the position, the block
carry takes it from each block's end to the next, the first conclusion is the invariant at a
block's end, and the second is the invariant there or the block carry's second part where a call
starts. -/
theorem v4_position_kept_of_pieces (delegates : PosmDelegatesToSelf) (rules : PosmFrameRules)
    (pastRules : PosmPastRules) (held : PosmCodeHeldStatement) (code : CodeStaysStatement)
    (callback : ManagerCallbackStatement) (past : KeyFiledStatement) (carry : BlockCarryStatement) :
    v4_position_kept_headline := by
  intro hist freshAt posmFreshAt readAt t read forks placed existing kept slots callers pastCallers
  obtain ⟨keptBy, noPermit, noZero⟩ := kept
  have runs := code delegates hist freshAt posmFreshAt readAt forks placed
    (held hist freshAt posmFreshAt readAt forks placed)
  have callsBack := callback hist freshAt posmFreshAt readAt forks placed
  have filed := past delegates rules pastRules hist freshAt posmFreshAt readAt t read forks placed
    existing slots noZero pastCallers
  have posmBefore : posmFreshAt ≤ readAt := placed.2.2
  obtain ⟨_, readEq⟩ := existing.1
  have step : ∀ (n : Nat) (inHist : n + 1 < hist.runs.length), readAt ≤ n →
      KeptAt hist read t (stateWorld (hist.runs[n]'(Nat.lt_of_succ_lt inHist)).post.state) →
      KeptAt hist read t (stateWorld hist.runs[n + 1].post.state) ∧
        NobodyNewIn hist read t [] (blockDid hist.runs[n + 1]) := by
    intro n inHist after before
    have member : hist.runs[n + 1] ∈ hist.runs.drop (readAt + 1) :=
      getElem_mem_drop inHist (Nat.succ_le_succ after)
    have memberPosm : hist.runs[n + 1] ∈ hist.runs.drop (posmFreshAt + 1) :=
      getElem_mem_drop inHist (by omega)
    exact carry rules hist freshAt posmFreshAt readAt t read n inHist forks placed existing runs
      callsBack filed slots after (keptBy _ member) (noPermit _ member) (noZero _ memberPosm)
      (callers _ member) before
  have all : ∀ later : Nat, readAt ≤ later → ∀ inHist : later < hist.runs.length,
      KeptAt hist read t (stateWorld hist.runs[later].post.state) := by
    intro later le
    induction later, le using Nat.le_induction with
    | base =>
      intro inHist
      have atRead : stateWorld (hist.runs[readAt]'inHist).post.state = read := readEq.symm
      rw [atRead]
      exact keptAt_read hist read t
    | succ n le ih =>
      intro inHist
      exact (step n inHist le (ih (Nat.lt_of_succ_lt inHist))).1
  refine ⟨?_, ?_⟩
  · intro later atEnd le atBlockEnd
    obtain ⟨inHist, isEnd⟩ := atBlockEnd
    rw [isEnd]
    exact (all later le inHist).1
  · intro seen account seenAfter apart mayAct
    cases seenAfter with
    | blockEnd later notBefore inHist => exact (all later notBefore inHist).2.2 account apart mayAct
    | callStart later isLater inHist made inside after inBlock =>
      obtain ⟨n, rfl⟩ : ∃ n, later = n + 1 := ⟨later - 1, by omega⟩
      exact (step n inHist (by omega) (all n (by omega) (Nat.lt_of_succ_lt inHist))).2 made inside after
        inBlock account apart mayAct

/-- **The companion's joining theorem: the pieces give `v4_position_kept_throughout`** (Neon
finding 11: it was unowned). From the walks' deliverables, with H-req (`PosmRequestSpares`), and
the carry side's pieces over the blocks and over the withdrawal's block (C1a, C1, C3a, each in both
forms; C4 `KeyFiledStatement`; `SpanCarryStatement`). The position read is held as the withdrawal
reads it, so it exists; the withdrawal's own hash premise, with nothing hashed beyond the history,
is the position's; and the zero-address premise from the fresh position manager covers the blocks
before the reading that C4 reads. -/
theorem v4_position_kept_throughout_of_pieces (delegates : PosmDelegatesToSelf)
    (rules : PosmFrameRules) (pastRules : PosmPastRules) (spares : PosmRequestSpares)
    (held : PosmCodeHeldStatement) (heldSpan : PosmCodeHeldInSpanStatement)
    (code : CodeStaysStatement) (codeSpan : CodeStaysInSpanStatement)
    (callback : ManagerCallbackStatement) (callbackSpan : ManagerCallbackInSpanStatement)
    (past : KeyFiledStatement) (carry : SpanCarryStatement) :
    v4_position_kept_throughout := by
  intro gasFigure hist freshAt posmFreshAt readAt holding ask landing tx execution read
    forks readEnds atRead sends' isRun' kept noZero apart pastCallers
  obtain ⟨admitted, sends, isRun⟩ := Sends.isRunAs sends' isRun'
  have placed := readEnds.1
  obtain ⟨inHist, heldAs⟩ := readEnds.2.1
  obtain ⟨inHist', readEq⟩ := atRead
  have ownerEq : Lp.owner read holding.t = holding.owner := by
    rw [readEq]
    exact heldAs.2.1
  have existing : ExistsAtBlockEnd hist readAt holding.t read :=
    ⟨⟨inHist', readEq⟩, by rw [ownerEq]; exact heldAs.1⟩
  have slots : PositionSlotsApart hist read holding.t (Lp.owner read holding.t) := by
    have asRead := apart.1 inHist'
    rw [← readEq] at asRead
    rw [ownerEq]
    exact WithdrawalSlotsApart.nil asRead
  have heldBlocks := held hist freshAt posmFreshAt readAt forks placed
  have runs := code delegates hist freshAt posmFreshAt readAt forks placed heldBlocks
  have runsSpan := codeSpan delegates gasFigure hist freshAt posmFreshAt readAt holding ask landing tx
    admitted execution forks readEnds sends isRun heldBlocks
    (heldSpan gasFigure hist freshAt posmFreshAt readAt holding ask landing tx admitted execution forks
      readEnds sends isRun)
  have callsBack := callback hist freshAt posmFreshAt readAt forks placed
  have callsBackSpan := callbackSpan gasFigure hist freshAt posmFreshAt readAt holding ask landing tx
    admitted execution forks readEnds sends isRun
  have filed := past delegates rules pastRules hist freshAt posmFreshAt readAt holding.t read forks
    placed existing slots noZero.1.1 pastCallers
  exact carry rules spares gasFigure hist freshAt posmFreshAt readAt holding ask landing tx admitted
    execution read forks readEnds ⟨inHist', readEq⟩ sends isRun runs runsSpan callsBack callsBackSpan
    filed kept noZero apart

end Blanc.V4.Proof

/-! ## Checks of the constants the bytes fix -/

namespace Blanc.V4.Proof

open Blanc.Chain Blanc.V4 Blanc.V4.Headline

/-- Some five bytes of the list are `want`. -/
def holds5 (want : List UInt8) : List UInt8 → Bool
  | [] => false
  | b :: rest => (b :: rest).take 5 == want || holds5 want rest

/-- `PUSH4 sel` occurs in the certified runtime: the dispatcher compares the selector with it. -/
def dispatches (sel : Nat) : Bool := holds5 (0x63 :: (wordOf sel).drop 28) Posm.code.toList

-- Every entry a row names is an entry of the certified runtime, and the rows do not overlap.
#guard (rowB2a ++ rowB2b ++ rowB2c ++ rowB2d ++ rowB2ef ++ rowB2h).all dispatches
#guard (rowB2a ++ rowB2b ++ rowB2c ++ rowB2d ++ rowB2ef ++ rowB2h).Nodup
-- The control: a word that is no entry's selector is not found.
#guard !dispatches 0xdeadbeef
-- The selector the position manager sends the manager, against its ABI derivation.
#guard selUnlockSent = 0x48c89491

end Blanc.V4.Proof
