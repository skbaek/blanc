import Blanc.Chain.SpineInvariant
import Blanc.Lift.SpineTransient
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Composition.Lift.UniswapV4.PositionManager.ApprovalNonce
import Blanc.Composition.Lift.UniswapV4.PositionManager.ApprovalOperator
import Blanc.Composition.Lift.UniswapV4.PositionManager.ApproveStore
import Blanc.Composition.Uniswap.V4.Proof.IntegrityQuiet
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallbackGas

/-! # Integrity of the deployed approval entries

The actual store paths give the preimages the frame hashes, as well as the owner or operator
check for `approve`. Hash separation only identifies a watched word with one of those stores.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PositionManager (code cert cert_check t_0000_c0)
open Blanc.Lift.UniswapV4.PositionManager.ApprovalSites
open Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk
open Blanc.Lift.UniswapV4.PoolManager (calldataWord_shr_of_selector hashSlot_mapPre_zero wordOf_toNat)

private def abiSelector : ApprovalEntry → Nat
  | .approve => selApprove
  | .setApprovalForAll => selSetApprovalForAll
  | .revokeNonce => selRevokeNonce

private theorem selectorWord (entry : ApprovalEntry) {F : Frame.Run.Node}
    (h : entrySelector F = abiSelector entry) :
    Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = entry.selector := by
  have small : abiSelector entry < 2 ^ 32 := by cases entry <;> decide +kernel
  have word := calldataWord_shr_of_selector h small
  have encoded : (abiSelector entry).toU256 = entry.selector := by cases entry <;> decide +kernel
  exact word.trans encoded

private inductive WriteEvidence (F w : Frame.Run.Node) : Prop where
  | approval (entry : entrySelector F = selApprove) (write : ApprovalWrite F w)
  | operator (entry : entrySelector F = selSetApprovalForAll) (write : OperatorWrite F w)
  | nonce (write : NonceWrite F w)

private theorem positionManagerStores (entry : ApprovalEntry) {F w : Frame.Run.Node}
    (selected : entrySelector F = abiSelector entry) (frame : PosmFrame F)
    (member : w ∈ Frame.Run.spine F.run) (store : IsSStoreNode w) : WriteEvidence F w := by
  have word := selectorWord entry selected
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  cases entry with
  | approve =>
    exact .approval selected ((dispatch .approve word spine rfl frame.entered.stack memory rfl
      (fun _ hs hc hst hm hw => approve_body hs hc hst hm hw)) List.suffix_rfl member store)
  | setApprovalForAll =>
    exact .operator selected ((dispatch .setApprovalForAll word spine rfl frame.entered.stack memory rfl
      (fun _ hs hc hst hm hw => setApprovalForAll_body hs hc hst hm hw)) List.suffix_rfl member store)
  | revokeNonce =>
    exact .nonce ((dispatch .revokeNonce word spine rfl frame.entered.stack memory rfl
      (fun _ hs hc hst hm hw => revokeNonce_body hs hc hst hm hw)) List.suffix_rfl member store)

private theorem approvalShape {F : Frame.Run.Node}
    (free : ∀ x ∈ Frame.Run.spine F.run, callAndTransientFree (x.start.context.code.getOp x.start.pc) = true) :
    PosmFrameShape F ∧ ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x ≠ some s := by
  have noMessage (x : Frame.Run.Node) (hx : x ∈ Frame.Run.spine F.run) (m : MessageOp) :
      x.start.context.code.getOp x.start.pc ≠ some (.next (.message m)) := by
    intro decoded
    have safe := free x hx
    rw [decoded] at safe
    cases safe
  have noSpawn (x : Frame.Run.Node) (hx : x ∈ Frame.Run.spine F.run) (s : Spawn) : nodeSpawn x ≠ some s := by
    intro spawned
    obtain ⟨m, decoded⟩ := nodeSpawn_getOp spawned
    exact noMessage x hx m decoded
  refine ⟨⟨?_, ?_, ?_⟩, noSpawn⟩
  · intro t c s hc spawn
    exact (noSpawn c hc s spawn).elim
  · intro c s hc spawn
    exact (noSpawn c hc s spawn).elim
  · intro _ m hm _
    apply spine_all_of_edges (P := fun w => locker w = locker (nodeWorldN F)) rfl _ m hm
    intro x hx n next previous
    have notCall : IsCallNode x = false := by
      cases h : IsCallNode x with
      | false => rfl
      | true => obtain ⟨op, decoded⟩ := isCallNode_getOp h; exact (noMessage x hx op decoded).elim
    have notTransient : x.start.context.code.getOp x.start.pc ≠ some (.next (.plain .tstore)) := by
      intro decoded
      have safe := free x hx
      rw [decoded] at safe
      cases safe
    have unchanged := quiet_parentNext_transient notCall next notTransient
    apply Eq.trans _ previous
    unfold locker tload
    rw [unchanged]

/-- The preimage of a mapping word: key, then base. -/
def pairPre (key base : U256) : Bytes := key.toBytes ++ base.toBytes

theorem pairPre_zero (key base : U256) :
    hashSlot (pairPre key base) 0 = (keccakTwoWords key base).toNat := by
  rw [pairPre, ← wordOf_toNat base]
  exact hashSlot_mapPre_zero key base

theorem pairPre_eq {key key' base base' : U256}
    (eq : pairPre key base = pairPre key' base') : key = key' ∧ base = base' := by
  unfold pairPre at eq
  have keys := congrArg (fun bytes => wordAt bytes 0) eq
  rw [wordAt_toBytes_append, wordAt_toBytes_append] at keys
  have bases := congrArg (fun bytes => wordAt bytes 1) eq
  rw [wordAt_append_succ (U256.length_toBytes _), wordAt_append_succ (U256.length_toBytes _),
    ← List.append_nil (base.toBytes), ← List.append_nil (base'.toBytes),
    wordAt_toBytes_append, wordAt_toBytes_append] at bases
  exact ⟨U256.toNat_inj _ _ keys, U256.toNat_inj _ _ bases⟩

theorem zeroOffset : 0 ∈ slotOffsets := by decide

/-- **A store whose key hashes a pair the frame hashed is not to `nextTokenId`**, under the hash
premise for the frame's own preimages (its plain-slot clause). -/
theorem not_nextId_of_pair {F w : Frame.Run.Node} (apart : PosmPreApart (ownHashes F)) {k b : U256}
    (seen : pairPre k b ∈ ownHashes F) (key : SStoreKey w = keccakTwoWords k b) :
    ¬ StoreTo F w Posm.nextTokenIdSlot := by
  intro store
  have eq := store.2.2
  rw [key, ← pairPre_zero] at eq
  exact apart.2 _ seen 0 zeroOffset _ (by decide) eq

theorem alignWrite {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a))
    {src srcBase dst dstBase : U256} {j : Nat} (offset : j ∈ slotOffsets)
    (observed : pairPre src srcBase ∈ ownHashes F) (key : SStoreKey w = keccakTwoWords src srcBase)
    (watch : pairPre dst dstBase ∈ watchedPre ref t a)
    (store : StoreTo F w (hashSlot (pairPre dst dstBase) j)) : src = dst ∧ srcBase = dstBase := by
  have equal := store.2.2
  rw [key, ← pairPre_zero] at equal
  exact pairPre_eq (apart.1 _ (List.mem_append_left _ observed) _ (List.mem_append_right _ watch)
    0 zeroOffset j offset equal).1

theorem nestedBase_ne_plain {F : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) {pre key b : U256}
    (observed : pairPre key b ∈ ownHashes F) (small : pre.toNat < Posm.plainSlots) :
    keccakTwoWords key b ≠ pre := by
  intro same
  exact apart.2 _ (List.mem_append_left _ observed) 0 zeroOffset _ small
    ((pairPre_zero key b).trans (congrArg U256.toNat same))

private theorem plainWrite {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a))
    (evidence : WriteEvidence F w) {key base : U256} {j : Nat}
    (small : base.toNat < Posm.plainSlots) (offset : j ∈ slotOffsets)
    (watch : pairPre key base ∈ watchedPre ref t a)
    (store : StoreTo F w (hashSlot (pairPre key base) j)) :
    entrySelector F = selApprove ∧ base = 4 ∧ ApproveAllowed F.start.context (nodeWorldN w) key ∧
      key = Bytes.toU256 (F.start.context.calldata.sliceD 36 32 0) := by
  cases evidence with
  | approval entry write =>
    obtain ⟨tok, named, observed, atKey, allowed⟩ := write
    obtain ⟨rfl, sameBase⟩ := alignWrite apart offset observed atKey watch store
    exact ⟨entry, sameBase.symm, allowed, named⟩
  | operator _ write =>
    obtain ⟨op, inner, outer, atKey, -⟩ := write
    exact (nestedBase_ne_plain apart inner small (alignWrite apart offset outer atKey watch store).2).elim
  | nonce write =>
    obtain ⟨holder, index, inner, outer, atKey⟩ := write
    exact (nestedBase_ne_plain apart inner small (alignWrite apart offset outer atKey watch store).2).elim

private theorem operatorWrite {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) (evidence : WriteEvidence F w)
    (store : StoreTo F w (operatorSlot (Lp.owner ref t) a)) :
    (entrySelector F = selSetApprovalForAll ∧ senderOf F = Lp.owner ref t ∧
      wordAddr (Blanc.Chain.calldataWord F.start.context.calldata 0) = a) ∧
      (Bytes.toU256 (F.start.context.calldata.sliceD 36 32 0) = 0 → (SStoreVal w).toNat % 2 ^ 8 = 0) := by
  let h := Lp.owner ref t
  have watchedInner : pairPre h.toU256 5 ∈ watchedPre ref t a := by
    change Posm.operatorInnerPre h ∈ watchedPre ref t a
    simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, h, true_or, or_true]
  have preEq : Posm.operatorPre h a = pairPre a.toU256 (keccakTwoWords h.toU256 5) := by
    unfold Posm.operatorPre Posm.operatorInnerPre mapPre addrWord pairPre keccakN keccakTwoWords keccakBytes
    rw [wordOf_toNat]
    rfl
  have watchedOuter : pairPre a.toU256 (keccakTwoWords h.toU256 5) ∈ watchedPre ref t a := by
    rw [← preEq]
    simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, h, true_or, or_true]
  change StoreTo F w (hashSlot (Posm.operatorPre h a) 0) at store
  rw [preEq] at store
  have sameInner {owner base : U256} (seen : pairPre owner base ∈ ownHashes F)
      (eq : keccakTwoWords owner base = keccakTwoWords h.toU256 5) : owner = h.toU256 ∧ base = 5 := by
    have same := congrArg U256.toNat eq
    rw [← pairPre_zero, ← pairPre_zero] at same
    exact pairPre_eq (apart.1 _ (List.mem_append_left _ seen) _ (List.mem_append_right _ watchedInner)
      0 zeroOffset 0 zeroOffset same).1
  cases evidence with
  | approval _ write =>
    obtain ⟨token, -, observed, atKey, _⟩ := write
    have same := (alignWrite apart zeroOffset observed atKey watchedOuter store).2
    exact (apart.2 _ (List.mem_append_right _ watchedInner) 0 zeroOffset 4 (by decide)
      ((pairPre_zero _ _).trans (congrArg U256.toNat same.symm))).elim
  | operator entry write =>
    obtain ⟨op, inner, outer, atKey, cleared, decoded⟩ := write
    obtain ⟨operator, base⟩ := alignWrite apart zeroOffset outer atKey watchedOuter store
    refine ⟨⟨entry, ?_, ?_⟩, cleared⟩
    · simpa only [toAddress_toU256, h, senderOf] using
        congrArg U256.toAddress (sameInner inner base).1
    · rw [← UniswapV4.PoolManager.calldataWord_eq, UniswapV4.PoolManager.wordAddr_eq_toAddress]
      exact decoded.symm.trans (by simpa only [toAddress_toU256] using congrArg U256.toAddress operator)
  | nonce write =>
    obtain ⟨holder, index, inner, outer, atKey⟩ := write
    exact ((by decide : (6 : U256) ≠ 5)
      (sameInner inner (alignWrite apart zeroOffset outer atKey watchedOuter store).2).2).elim

theorem approvedPasses {F : Frame.Run.Node} {W : World} {t : U256} (frame : PosmFrame F)
    (guard : ApproveAllowed F.start.context W t) : SenderPasses F t W := by
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  have owner : loadedOwner F.start.context W t = Lp.owner W t := by
    rw [loadedOwner, Lp.owner_eq, Posm.word, recipient]
  rcases guard with h | h
  · exact Or.inl (h.trans owner)
  · rw [owner, recipient] at h
    exact Or.inr (Or.inr ((Lp.isOperator_iff W _ _).mpr h))

private theorem approvalStores {F : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (frame : PosmFrame F) (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a))
    (evidence : ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w → WriteEvidence F w)
    (noSpawn : ∀ w ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn w ≠ some s) : PosmFrameStores F ref t a := by
  have plain (w : Frame.Run.Node) (b : Nat) (small : b < Posm.plainSlots)
      (mem : Posm.tokenPre t b ∈ watchedPre ref t a) (store : StoreTo F w (tokenSlot t b)) :
      entrySelector F = selApprove ∧ b.toU256 = 4 ∧ SenderPasses F t (nodeWorldN w) := by
    have preEq : Posm.tokenPre t b = pairPre t b.toU256 := Posm.tokenPre_eq t b
    rw [preEq] at mem
    unfold tokenSlot at store
    rw [preEq] at store
    have width : Posm.plainSlots < 2 ^ 256 := by decide +kernel
    have less : b.toU256.toNat < Posm.plainSlots := by
      rw [U256.toNat_toU256_of_lt (Nat.lt_trans small width)]
      exact small
    obtain ⟨entry, base, guard, -⟩ := plainWrite apart (evidence w store.1 store.2.1) less zeroOffset mem store
    exact ⟨entry, base, approvedPasses frame guard⟩
  constructor
  · intro w store
    have h := plain w Posm.ownerOfBase (by decide)
      (by simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or]) store
    exact ((by decide : Posm.ownerOfBase.toU256 ≠ 4) h.2.1).elim
  · intro w store
    have h := plain w Posm.approvedBase (by decide)
      (by simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]) store
    refine Or.inl ⟨?_, w, ⟨store.1, spine_self_mem w⟩, ?_, h.2.2⟩
    · rw [h.1]
      exact List.mem_cons_self
    · intro x hx _ _ s spawned
      exact (noSpawn x (spine_mem_spine_trans store.1 hx) s spawned).elim
  · intro w store
    exact Or.inl (operatorWrite apart (evidence w store.1 store.2.1) store).1
  · intro w store
    have h := plain w Posm.subscriberBase (by decide)
      (by simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]) store
    exact ((by decide : Posm.subscriberBase.toU256 ≠ 4) h.2.1).elim
  · intro w store
    have h := plain w Posm.infoBase (by decide)
      (by simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]) store
    exact ((by decide : Posm.infoBase.toU256 ≠ 4) h.2.1).elim
  · intro w j bound store
    let ix := (bits (Posm.info ref t) 56 200 * 2 ^ 56).toU256
    have preEq : Posm.poolKeyPre ref t = pairPre ix 10 := rfl
    have mem : Posm.poolKeyPre ref t ∈ watchedPre ref t a := by
      simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]
    unfold filedSlot at store
    rw [preEq] at mem store
    have offset : j ∈ slotOffsets := List.mem_append_left _ (List.mem_range.mpr (by omega))
    have h := plainWrite apart (evidence w store.1 store.2.1) (by decide) offset mem store
    exact ((by decide : (10 : U256) ≠ 4) h.2.1).elim

private theorem approvalEntryOf {F : Frame.Run.Node} (member : entrySelector F ∈ rowB2a) :
    ∃ entry : ApprovalEntry, entrySelector F = abiSelector entry := by
  simp only [rowB2a, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h
  · exact ⟨.approve, h⟩
  · exact ⟨.setApprovalForAll, h⟩
  · exact ⟨.revokeNonce, h⟩

/-- **Row B2a**: all integrity clauses in I0 for `approve`, `setApprovalForAll`, and `revokeNonce`,
for every frame of the position manager, whatever its exit (prefix form). -/
theorem approval_entries_frame_rules : PosmFrameRulesOn (· ∈ rowB2a) := by
  intro F member frame _static _sized
  obtain ⟨entry, eq⟩ := approvalEntryOf member
  have free := fun x hx => entry_spine entry frame.code frame.entered.pc frame.entered.stack
    (selectorWord entry eq) (x := x) hx
  obtain ⟨shape, noSpawn⟩ := approvalShape free
  exact ⟨shape, fun _ _ _ apart => approvalStores frame apart
    (fun _ => positionManagerStores entry eq frame) noSpawn⟩

/-- **Row B2a is quiet**: `approve`, `setApprovalForAll` and `revokeNonce` write no transient word
and make no call. -/
theorem approval_entries_quiet : PosmQuietOn (· ∈ rowB2a) := by
  intro F member frame
  obtain ⟨entry, eq⟩ := approvalEntryOf member
  have free := fun x hx => entry_spine entry frame.code frame.entered.pc frame.entered.stack
    (selectorWord entry eq) (x := x) hx
  refine ⟨fun x hx decoded => ?_, sendsNoLiquidityAction_of_noSpawn (approvalShape free).2⟩
  have safe := free x hx
  rw [decoded] at safe
  cases safe

/-- **Row B2a stores nothing to `nextTokenId`**: every store's key hashes a pair the frame hashed. -/
theorem approval_entries_sparesNextId : PosmSparesNextIdOn (· ∈ rowB2a) := by
  intro F member frame apart w store
  obtain ⟨entry, eq⟩ := approvalEntryOf member
  cases positionManagerStores entry eq frame store.1 store.2.1 with
  | approval _ write =>
    obtain ⟨token, -, observed, atKey, _⟩ := write
    exact not_nextId_of_pair apart observed atKey store
  | operator _ write =>
    obtain ⟨op, inner, outer, atKey, -⟩ := write
    exact not_nextId_of_pair apart outer atKey store
  | nonce write =>
    obtain ⟨holder, index, inner, outer, atKey⟩ := write
    exact not_nextId_of_pair apart outer atKey store


/-- **No store of the frame's own spine is to token `t`'s owner word** (`ownerOf[t]`). -/
def SparesOwner (F : Frame.Run.Node) (t : U256) : Prop :=
  ∀ w, ¬ StoreTo F w (tokenSlot t Posm.ownerOfBase)

/-- **The entries whose selector satisfies `S` spare every token's owner word**, in every frame of
the position manager whatever its exit, under the hash premise for the frame's own preimages and
the words of `t` as `ref` names them (the premise `PosmSparesRecordOn` takes). -/
def PosmSparesOwnerOn (S : Nat → Prop) : Prop :=
  ∀ F : Frame.Run.Node, S (entrySelector F) → PosmFrame F → ∀ (ref : World) (t : U256) (a : Address),
    PosmPreApart (ownHashes F ++ watchedPre ref t a) → SparesOwner F t

/-- A frame with no `SSTORE` on its spine spares every owner word. -/
theorem sparesOwner_of_noSStore {F : Frame.Run.Node}
    (none : ∀ w ∈ Frame.Run.spine F.run,
      w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .sstore))) (t : U256) :
    SparesOwner F t :=
  fun w store => none w store.1 store.2.1.1

/-- **Row B2a spares every owner word**: every store is `approve`'s (base 4), an operator's or a
nonce's, none of them `ownerOf` (base 2). -/
theorem approval_entries_sparesOwner : PosmSparesOwnerOn (· ∈ rowB2a) := by
  intro F member frame ref t a apart w store
  obtain ⟨entry, eq⟩ := approvalEntryOf member
  have evidence : ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w → WriteEvidence F w :=
    fun _ hw st => positionManagerStores entry eq frame hw st
  have preEq : Posm.tokenPre t Posm.ownerOfBase = pairPre t Posm.ownerOfBase.toU256 :=
    Posm.tokenPre_eq t _
  have mem : Posm.tokenPre t Posm.ownerOfBase ∈ watchedPre ref t a := by
    simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or]
  rw [preEq] at mem
  unfold tokenSlot at store
  rw [preEq] at store
  have width : Posm.plainSlots < 2 ^ 256 := by decide +kernel
  have small : Posm.ownerOfBase < Posm.plainSlots := by decide
  have less : Posm.ownerOfBase.toU256.toNat < Posm.plainSlots := by
    rw [U256.toNat_toU256_of_lt (Nat.lt_trans small width)]
    exact small
  obtain ⟨-, base, -, -⟩ := plainWrite apart (evidence w store.1 store.2.1) less zeroOffset mem store
  exact ((by decide : Posm.ownerOfBase.toU256 ≠ 4) base).elim

/-- **Row B2a spares every record**: no store reaches a token's record word or a filed key (every
store is `approve`'s, an operator's or a nonce's). -/
theorem approval_entries_sparesRecord : PosmSparesRecordOn (· ∈ rowB2a) := by
  intro F member frame ref t a apart
  obtain ⟨entry, eq⟩ := approvalEntryOf member
  have evidence : ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w → WriteEvidence F w :=
    fun _ hw st => positionManagerStores entry eq frame hw st
  refine ⟨fun w store => ?_, fun w j bound store => ?_⟩
  · have preEq : Posm.tokenPre t Posm.infoBase = pairPre t Posm.infoBase.toU256 := Posm.tokenPre_eq t _
    have mem : Posm.tokenPre t Posm.infoBase ∈ watchedPre ref t a := by
      simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]
    rw [preEq] at mem
    unfold tokenSlot at store
    rw [preEq] at store
    have width : Posm.plainSlots < 2 ^ 256 := by decide +kernel
    have small : Posm.infoBase < Posm.plainSlots := by decide
    have less : Posm.infoBase.toU256.toNat < Posm.plainSlots := by
      rw [U256.toNat_toU256_of_lt (Nat.lt_trans small width)]
      exact small
    obtain ⟨-, base, -, -⟩ := plainWrite apart (evidence w store.1 store.2.1) less zeroOffset mem store
    exact ((by decide : Posm.infoBase.toU256 ≠ 4) base).elim
  · let ix := (bits (Posm.info ref t) 56 200 * 2 ^ 56).toU256
    have preEq : Posm.poolKeyPre ref t = pairPre ix 10 := rfl
    have mem : Posm.poolKeyPre ref t ∈ watchedPre ref t a := by
      simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]
    unfold filedSlot at store
    rw [preEq] at mem store
    have offset : j ∈ slotOffsets := List.mem_append_left _ (List.mem_range.mpr (by omega))
    have h := plainWrite apart (evidence w store.1 store.2.1) (by decide) offset mem store
    exact ((by decide : (10 : U256) ≠ 4) h.2.1).elim

/-- **A frame of row B2a spawns nothing** (F2, H-self). -/
theorem approval_entries_no_spawn {F : Frame.Run.Node} (member : entrySelector F ∈ rowB2a)
    (frame : PosmFrame F) : ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x ≠ some s := by
  obtain ⟨entry, eq⟩ := approvalEntryOf member
  exact (approvalShape fun x hx => entry_spine entry frame.code frame.entered.pc frame.entered.stack
    (selectorWord entry eq) (x := x) hx).2

/-- **Row B2a names its token** (W1, `Proof/ConductInterface.lean`). In a frame of `approve`,
`setApprovalForAll` or `revokeNonce`, under the hash premise for `t`:

1. a store to one of `t`'s owner, approval, subscriber or record words is made only by `approve`,
   whose call data names `t` (its second argument word);
2. a store to the operator word of `t`'s owner for `a` with the call data's flag clear stores a
   word whose low byte is zero. -/
theorem approval_entries_name {F : Frame.Run.Node} (member : entrySelector F ∈ rowB2a)
    (frame : PosmFrame F) {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) :
    (∀ w (b : Nat), b ∈ [Posm.ownerOfBase, Posm.approvedBase, Posm.subscriberBase, Posm.infoBase] →
        StoreTo F w (tokenSlot t b) →
        entrySelector F = selApprove ∧ Blanc.Chain.calldataWord F.start.context.calldata 1 = t.toNat) ∧
      ∀ w, StoreTo F w (operatorSlot (Lp.owner ref t) a) →
        Blanc.Chain.calldataWord F.start.context.calldata 1 = 0 → bits (storedWord w) 0 8 = 0 := by
  obtain ⟨entry, eq⟩ := approvalEntryOf member
  have evidence := fun w => positionManagerStores entry eq frame (w := w)
  refine ⟨fun w b which store => ?_, fun w store zero => ?_⟩
  · have small : b < Posm.plainSlots := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at which
      rcases which with rfl | rfl | rfl | rfl <;> decide
    have mem : Posm.tokenPre t b ∈ watchedPre ref t a := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at which
      rcases which with rfl | rfl | rfl | rfl <;>
        simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]
    have preEq : Posm.tokenPre t b = pairPre t b.toU256 := Posm.tokenPre_eq t b
    rw [preEq] at mem
    unfold tokenSlot at store
    rw [preEq] at store
    have width : Posm.plainSlots < 2 ^ 256 := by decide +kernel
    have less : b.toU256.toNat < Posm.plainSlots := by
      rw [U256.toNat_toU256_of_lt (Nat.lt_trans small width)]
      exact small
    obtain ⟨selected, -, -, named⟩ :=
      plainWrite apart (evidence w store.1 store.2.1) less zeroOffset mem store
    refine ⟨selected, ?_⟩
    rw [← Blanc.Lift.UniswapV4.PoolManager.calldataWord_eq, named]
    rfl
  · have cleared := (operatorWrite apart (evidence w store.1 store.2.1) store).2
    have flag : Bytes.toU256 (F.start.context.calldata.sliceD 36 32 0) = 0 := by
      apply U256.toNat_inj
      rw [show U256.toNat 0 = 0 from rfl, ← zero, ← Blanc.Lift.UniswapV4.PoolManager.calldataWord_eq]
      rfl
    unfold bits storedWord
    rw [Nat.pow_zero, Nat.div_one]
    exact cleared flag

end Blanc.V4.Proof
