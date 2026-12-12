import Blanc.Chain.AddrWords
import Blanc.Lift.UniswapV4.PoolManager.LayoutBridgeSlices
import Blanc.Composition.Lift.UniswapV4.PositionManager.PermitFrame
import Blanc.Composition.Uniswap.V4.Proof.IntegrityApprovalEntries
import Blanc.Composition.Uniswap.V4.Proof.IntegrityStoreFree

/-! # Integrity of the deployed `permit` and `permitForAll`

One walk of the actual code (`PermitWalk`) gives every store and every call of the frame: the
nonce bitmap's word, and `getApproved[tokenId]` (`permit`) or
`isApprovedForAll[owner][operator]` (`permitForAll`) after the signature check accepted the
owner; and only static calls, to `ecrecover` or with the first data byte of `isValidSignature`.
Hash separation identifies a watched word with one of the two entry stores.

The signature check accepts an owner of zero only through an ERC-1271 call to address zero, so the
walk gives a nonzero owner or code at address zero, and I0's `approved` (`permit`) and `operator`
(`permitForAll`) clauses both admit the second. `permitForAll` reads address zero's code in the
world the frame starts in, and makes only static calls, so that is a check before its store. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PositionManager (code cert cert_check t_0000_c0)
open Blanc.Lift.UniswapV4.PositionManager.PermitSites
open Blanc.Lift.UniswapV4.PositionManager.PermitWalk
open Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk (NonceWrite loadedOwner)
open Blanc.Lift.UniswapV4.PoolManager (calldataWord_shr_of_selector)

private def permitSelector : PermitEntry → Nat
  | .permit => selPermit
  | .permitForAll => selPermitForAll

private theorem permitSelectorWord (entry : PermitEntry) {F : Frame.Run.Node}
    (h : entrySelector F = permitSelector entry) :
    Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = entry.selector := by
  have small : permitSelector entry < 2 ^ 32 := by cases entry <;> decide +kernel
  have word := calldataWord_shr_of_selector h small
  have encoded : (permitSelector entry).toU256 = entry.selector := by cases entry <;> decide +kernel
  exact word.trans encoded

/-- Every store of the frame is the entry's `EntryWrite` and every call a `PermitCall`, whatever
the frame's exit: the prefix lift (`lift_prefix_node`) and the walk over the prefix run. -/
private theorem permitFrameWalk (entry : PermitEntry) {F : Frame.Run.Node}
    (word : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = entry.selector)
    (frame : PosmFrame F) :
    ∀ x ∈ Frame.Run.spine F.run,
      (IsSStoreNode x → EntryWrite entry F x) ∧ ∀ s, nodeSpawn x = some s → PermitCall x s := by
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  exact dispatchWalk entry frame.noStateGas rfl word spine rfl frame.entered.stack memory rfl
    List.suffix_rfl

/-- The first byte of a permit call's data is not that of the pool manager's `modifyLiquidity` or
`unlock`, and a call to the `ecrecover` precompile is not a call to the manager. -/
private theorem callSafe {x : Frame.Run.Node} {s : Spawn} (call : PermitCall x s)
    (toManager : s.child.message.context.recipient = manager) :
    calldataSelector s.child.message.context.calldata ≠ selModifyLiquidity ∧
      calldataSelector s.child.message.context.calldata ≠ selUnlockSent := by
  have modify : selModifyLiquidity = (Bytes.toU256 [0x5a, 0x6b, 0xcf, 0xda]).toNat := by decide +kernel
  have unlock : selUnlockSent = (Bytes.toU256 [0x48, 0xc8, 0x94, 0x91]).toNat := by decide +kernel
  obtain ⟨-, target | head⟩ := call
  · rw [toManager] at target
    exact ((by decide : manager ≠ (1 : U256).toAddress) target).elim
  constructor
  · rw [modify]
    apply calldataSelector_ne_of_head rfl
    intro first
    rw [first] at head
    exact absurd head (by decide)
  · rw [unlock]
    apply calldataSelector_ne_of_head rfl
    intro first
    rw [first] at head
    exact absurd head (by decide)

/-- What a store of a permit frame is, with the entry it belongs to. -/
private inductive PermitEvidence (F w : Frame.Run.Node) : Prop where
  | nonce (write : NonceWrite F w)
  | approve (entry : entrySelector F = selPermit) (write : ApproveWrite F w)
  | operator (entry : entrySelector F = selPermitForAll) (write : OperatorPermitWrite F w)

private theorem evidenceOf {entry : PermitEntry} {F w : Frame.Run.Node}
    (selected : entrySelector F = permitSelector entry) (write : EntryWrite entry F w) :
    PermitEvidence F w := by
  cases entry with
  | permit =>
    rcases write with h | h
    · exact .nonce h
    · exact .approve selected h
  | permitForAll =>
    rcases write with h | h
    · exact .nonce h
    · exact .operator selected h

/-- A store to a word of `t` at a plain base is `permit`'s approval store, of the token argument. -/
private theorem plainPermitWrite {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a))
    (evidence : PermitEvidence F w) {key base : U256} {j : Nat}
    (small : base.toNat < Posm.plainSlots) (offset : j ∈ slotOffsets)
    (watch : pairPre key base ∈ watchedPre ref t a)
    (store : StoreTo F w (hashSlot (pairPre key base) j)) :
    entrySelector F = selPermit ∧ base = 4 ∧ argWord F 1 = key ∧ ApproveWrite F w := by
  cases evidence with
  | nonce write =>
    obtain ⟨holder, index, inner, outer, atKey⟩ := write
    exact (nestedBase_ne_plain apart inner small (alignWrite apart offset outer atKey watch store).2).elim
  | approve entry write =>
    obtain ⟨seen, atKey, rest⟩ := write
    obtain ⟨same, sameBase⟩ := alignWrite apart offset seen atKey watch store
    exact ⟨entry, sameBase.symm, same, seen, atKey, rest⟩
  | operator _ write =>
    obtain ⟨op, -, -, inner, outer, atKey, -, -⟩ := write
    exact (nestedBase_ne_plain apart inner small (alignWrite apart offset outer atKey watch store).2).elim

private theorem permitStores {F : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (frame : PosmFrame F) (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a))
    (evidence : ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w → PermitEvidence F w)
    (static : ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      s.child.message.context.isStatic = true) : PosmFrameStores F ref t a := by
  have plain (w : Frame.Run.Node) (b : Nat) (small : b < Posm.plainSlots)
      (mem : Posm.tokenPre t b ∈ watchedPre ref t a) (store : StoreTo F w (tokenSlot t b)) :
      entrySelector F = selPermit ∧ b.toU256 = 4 ∧ argWord F 1 = t ∧ ApproveWrite F w := by
    have preEq : Posm.tokenPre t b = pairPre t b.toU256 := Posm.tokenPre_eq t b
    rw [preEq] at mem
    unfold tokenSlot at store
    rw [preEq] at store
    have width : Posm.plainSlots < 2 ^ 256 := by decide +kernel
    have less : b.toU256.toNat < Posm.plainSlots := by
      rw [U256.toNat_toU256_of_lt (Nat.lt_trans small width)]
      exact small
    exact plainPermitWrite apart (evidence w store.1 store.2.1) less zeroOffset mem store
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  constructor
  · intro w store
    have h := plain w Posm.ownerOfBase (by decide)
      (by simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or]) store
    exact ((by decide : Posm.ownerOfBase.toU256 ≠ 4) h.2.1).elim
  · intro w store
    obtain ⟨entry, -, token, write⟩ := plain w Posm.approvedBase (by decide)
      (by simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]) store
    obtain ⟨-, -, ⟨g, gMem, wIn, owner⟩, quiet⟩ := write
    refine Or.inr (Or.inr ⟨entry, ?_, ⟨g, ⟨gMem, wIn⟩, ?_, ?_⟩, Or.inr quiet⟩)
    · rw [← UniswapV4.PoolManager.calldataWord_eq]
      exact congrArg U256.toNat token
    · intro x hx _ _ s spawned
      exact static x (spine_mem_spine_trans gMem hx) s spawned
    · have loaded (W : World) (k : U256) : loadedOwner F.start.context W k = Lp.owner W k := by
        rw [loadedOwner, Lp.owner_eq, Posm.word, recipient]
      show Lp.owner (nodeWorldN g) t ≠ 0 ∨ ((nodeWorldN g).state.get 0).code.size ≠ 0
      rw [← token, ← loaded]
      exact owner
  · intro w store
    let h := Lp.owner ref t
    have watchedInner : pairPre h.toU256 5 ∈ watchedPre ref t a := by
      change Posm.operatorInnerPre h ∈ watchedPre ref t a
      simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, h, true_or, or_true]
    have preEq : Posm.operatorPre h a = pairPre a.toU256 (keccakTwoWords h.toU256 5) := by
      unfold Posm.operatorPre Posm.operatorInnerPre mapPre addrWord pairPre keccakN keccakTwoWords keccakBytes
      rw [UniswapV4.PoolManager.wordOf_toNat]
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
    cases evidence w store.1 store.2.1 with
    | nonce write =>
      obtain ⟨holder, index, inner, outer, atKey⟩ := write
      exact ((by decide : (6 : U256) ≠ 5)
        (sameInner inner (alignWrite apart zeroOffset outer atKey watchedOuter store).2).2).elim
    | approve _ write =>
      obtain ⟨seen, atKey, -, -⟩ := write
      have same := (alignWrite apart zeroOffset seen atKey watchedOuter store).2
      exact (apart.2 _ (List.mem_append_right _ watchedInner) 0 zeroOffset 4 (by decide)
        ((pairPre_zero _ _).trans (congrArg U256.toNat same.symm))).elim
    | operator entry write =>
      obtain ⟨op, canonical, nonzero, inner, outer, atKey, flag, quiet, decoded⟩ := write
      obtain ⟨operator, base⟩ := alignWrite apart zeroOffset outer atKey watchedOuter store
      have same := (sameInner inner base).1
      have target : wordAddr (calldataWord F.start.context.calldata 1) = a := by
        rw [← UniswapV4.PoolManager.calldataWord_eq, UniswapV4.PoolManager.wordAddr_eq_toAddress]
        change (argWord F 1).toAddress = a
        simpa only [toAddress_toU256] using congrArg U256.toAddress (decoded.symm.trans operator)
      have named : wordAddr (calldataWord F.start.context.calldata 0) = (argWord F 0).toAddress := by
        rw [← UniswapV4.PoolManager.calldataWord_eq]
        change wordAddr (argWord F 0).toNat = _
        rw [show (argWord F 0).toNat = (argWord F 0).toAddress.toU256.toNat from
          congrArg U256.toNat canonical.symm, wordAddr_toNat]
      have owner : (argWord F 0).toAddress = h := by
        simpa only [toAddress_toU256] using congrArg U256.toAddress same
      have checked : wordAddr (calldataWord F.start.context.calldata 0) ≠ 0 ∨
          CheckedBefore F w (fun x => (x.state.get 0).code.size ≠ 0) :=
        nonzero.imp (fun h => named ▸ h) fun codeful =>
          ⟨F, ⟨spine_self_mem F, store.1⟩, fun x hx _ _ s spawned => static x hx s spawned, codeful⟩
      refine Or.inr ⟨entry, named.trans owner, target, checked, ?_, Or.inr quiet⟩
      by_cases cleared : calldataWord F.start.context.calldata 2 = 0
      · refine Or.inr ?_
        have zeroWord : argWord F 2 = 0 := by
          apply U256.toNat_inj
          rw [show (0 : U256).toNat = 0 from rfl, ← cleared, ← UniswapV4.PoolManager.calldataWord_eq]
          rfl
        unfold bits storedWord
        rw [Nat.pow_zero, Nat.div_one]
        exact flag zeroWord
      · exact Or.inl cleared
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
    have h := plainPermitWrite apart (evidence w store.1 store.2.1) (by decide) offset mem store
    exact ((by decide : (10 : U256) ≠ 4) h.2.1).elim

private theorem permitEntryOf {F : Frame.Run.Node} (member : entrySelector F ∈ rowB2b) :
    ∃ entry : PermitEntry, entrySelector F = permitSelector entry := by
  simp only [rowB2b, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h
  · exact ⟨.permit, h⟩
  · exact ⟨.permitForAll, h⟩

/-- **Row B2b is quiet**: `permit` and `permitForAll` write no transient word, and their calls
(signature checks) are no liquidity action. -/
theorem permit_entries_quiet : PosmQuietOn (· ∈ rowB2b) := by
  intro F member frame
  obtain ⟨entry, eq⟩ := permitEntryOf member
  have word := permitSelectorWord entry eq
  have walk := permitFrameWalk entry word frame
  exact ⟨fun _ hx => permit_no_tstore entry frame.code frame.entered.pc frame.entered.stack word hx,
    fun c s hc spawn toManager => callSafe ((walk c hc).2 s spawn) toManager⟩

/-- **Row B2b** at one frame, whatever its exit: all integrity clauses in I0 for `permit` and
`permitForAll`. -/
theorem permit_entries_frame_rules_at {F : Frame.Run.Node} (member : entrySelector F ∈ rowB2b) :
    PosmFrameRulesAt F := by
  intro frame _static _sized
  obtain ⟨entry, eq⟩ := permitEntryOf member
  have walk := permitFrameWalk entry (permitSelectorWord entry eq) frame
  obtain ⟨noTransient, sends⟩ := permit_entries_quiet F member frame
  have shape : PosmFrameShape F := frame_shape_of_calls noTransient sends
  exact ⟨shape, fun _ _ _ apart => permitStores frame apart
    (fun w hw store => evidenceOf eq ((walk w hw).1 store))
    (fun x hx s spawn => ((walk x hx).2 s spawn).1)⟩

/-- **Row B2b**: all integrity clauses in I0 for `permit` and `permitForAll`, for every frame
whatever its exit. -/
theorem permit_entries_frame_rules : PosmFrameRulesOn (· ∈ rowB2b) :=
  fun _ member => permit_entries_frame_rules_at member

/-- **Row B2b stores nothing to `nextTokenId`**: every store's key hashes a pair the frame hashed. -/
theorem permit_entries_sparesNextId : PosmSparesNextIdOn (· ∈ rowB2b) := by
  intro F member frame apart w store
  obtain ⟨entry, eq⟩ := permitEntryOf member
  have walk := permitFrameWalk entry (permitSelectorWord entry eq) frame
  cases evidenceOf eq ((walk w store.1).1 store.2.1) with
  | nonce write =>
    obtain ⟨holder, index, inner, outer, atKey⟩ := write
    exact not_nextId_of_pair apart outer atKey store
  | approve _ write =>
    obtain ⟨seen, atKey, -⟩ := write
    exact not_nextId_of_pair apart seen atKey store
  | operator _ write =>
    obtain ⟨op, -, -, inner, outer, atKey, -, -⟩ := write
    exact not_nextId_of_pair apart outer atKey store


/-- **Row B2b spares every owner word**: every store is a permit's approval (base 4) or nonce, none
of them `ownerOf` (base 2). -/
theorem permit_entries_sparesOwner : PosmSparesOwnerOn (· ∈ rowB2b) := by
  intro F member frame ref t a apart w store
  obtain ⟨entry, eq⟩ := permitEntryOf member
  have walk := permitFrameWalk entry (permitSelectorWord entry eq) frame
  have evidence : ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w → PermitEvidence F w :=
    fun w hw store => evidenceOf eq ((walk w hw).1 store)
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
  have h := plainPermitWrite apart (evidence w store.1 store.2.1) less zeroOffset mem store
  exact ((by decide : Posm.ownerOfBase.toU256 ≠ 4) h.2.1).elim

/-- **Row B2b spares every record**: no store reaches a token's record word or a filed key (every
store is `permit`'s approval, an operator's or a nonce's). -/
theorem permit_entries_sparesRecord : PosmSparesRecordOn (· ∈ rowB2b) := by
  intro F member frame ref t a apart
  obtain ⟨entry, eq⟩ := permitEntryOf member
  have walk := permitFrameWalk entry (permitSelectorWord entry eq) frame
  have evidence : ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w → PermitEvidence F w :=
    fun w hw store => evidenceOf eq ((walk w hw).1 store)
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
    have h := plainPermitWrite apart (evidence w store.1 store.2.1) less zeroOffset mem store
    exact ((by decide : Posm.infoBase.toU256 ≠ 4) h.2.1).elim
  · let ix := (bits (Posm.info ref t) 56 200 * 2 ^ 56).toU256
    have preEq : Posm.poolKeyPre ref t = pairPre ix 10 := rfl
    have mem : Posm.poolKeyPre ref t ∈ watchedPre ref t a := by
      simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]
    unfold filedSlot at store
    rw [preEq] at mem store
    have offset : j ∈ slotOffsets := List.mem_append_left _ (List.mem_range.mpr (by omega))
    have h := plainPermitWrite apart (evidence w store.1 store.2.1) (by decide) offset mem store
    exact ((by decide : (10 : U256) ≠ 4) h.2.1).elim

/-- **Every spawn of a frame of row B2b is a `PermitCall`** (F2, H-self): static, to the
`ecrecover` precompile or with data beginning `0x16` (`isValidSignature`) or empty. -/
theorem permit_entries_spawns {F : Frame.Run.Node} (member : entrySelector F ∈ rowB2b)
    (frame : PosmFrame F) : ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → PermitCall x s := by
  obtain ⟨entry, eq⟩ := permitEntryOf member
  exact fun x hx => (permitFrameWalk entry (permitSelectorWord entry eq) frame x hx).2

end Blanc.V4.Proof
