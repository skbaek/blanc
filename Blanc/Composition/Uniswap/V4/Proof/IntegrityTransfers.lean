import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferEntries
import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferSites
import Blanc.Composition.Uniswap.V4.Proof.IntegrityApprovalEntries
import Blanc.Composition.Uniswap.V4.Proof.IntegrityStoreFree

/-! # Integrity of the deployed transfer entries (row B2c)

`transferFrom` and the two `safeTransferFrom` entries check the sender once (owner, operator of
the owner, or approved address, as read), then write the two balances, the owner, the approval,
and, when the token has a subscriber, the record's flag byte and the subscriber, before any call
that can change state. The walk (`TransferWalk.transfer_frame`) proves this of every step; hash
separation identifies a watched word with one of those stores. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PositionManager (code cert cert_check t_0000_c0)
open Blanc.Lift.UniswapV4.PositionManager.TransferWalk
open Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk (ApproveAllowed)
open Blanc.Lift.UniswapV4.PoolManager (calldataWord_shr_of_selector wordOf_toNat)

private def transferSelector : TransferEntry → Nat
  | .transferFrom => selTransferFrom
  | .safeTransferFrom => selSafeTransferFrom
  | .safeTransferFromData => selSafeTransferFromData

private theorem transferWord (entry : TransferEntry) {F : Frame.Run.Node}
    (h : entrySelector F = transferSelector entry) :
    Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = entry.selector := by
  have small : transferSelector entry < 2 ^ 32 := by cases entry <;> decide +kernel
  have word := calldataWord_shr_of_selector h small
  have encoded : (transferSelector entry).toU256 = entry.selector := by cases entry <;> decide +kernel
  exact word.trans encoded

/-- What each step of a transfer frame does, whatever the frame's exit: the prefix lift
(`lift_prefix_node`) and the walk over the prefix run. -/
private theorem transferSteps (entry : TransferEntry) {F : Frame.Run.Node}
    (selected : entrySelector F = transferSelector entry) (frame : PosmFrame F) :
    ∀ x ∈ Frame.Run.spine F.run,
      (IsSStoreNode x → TransferStore F x) ∧ ∀ s, nodeSpawn x = some s → TransferCall x s := by
  have word := transferWord entry selected
  have rules := frame.noStateGas
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  exact transfer_frame entry rules word spine frame.entered.stack memory

/-- The transfers' check is the position manager's check for the sender. -/
private theorem transferPasses {F : Frame.Run.Node} {W : World} {t : U256} (frame : PosmFrame F)
    (allowed : TransferAllowed F.start.context W t) : SenderPasses F t W := by
  rcases allowed with guard | approved
  · exact approvedPasses frame guard
  · have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
    refine Or.inr (Or.inl ?_)
    rw [Lp.approved_eq, Posm.word]
    rw [loadedApproved, recipient] at approved
    exact approved

/-- Between the check and a store, every call is static: a call that is not is followed by no
store. -/
private theorem quietAt {F g w : Frame.Run.Node}
    (steps : ∀ x ∈ Frame.Run.spine F.run,
      (IsSStoreNode x → TransferStore F x) ∧ ∀ s, nodeSpawn x = some s → TransferCall x s)
    (gF : g ∈ Frame.Run.spine F.run) (store : IsSStoreNode w) : QuietUpto g w := by
  intro y hy hw _ s spawned
  rcases ((steps y (spine_mem_spine_trans gF hy)).2 s spawned).2 with static | quiet
  · exact static
  · exact (quiet w hw store).elim

/-- A transfer store's base is one of the four token words, or the balance base `3`. -/
private theorem storeBase {F w : Frame.Run.Node} (store : TransferStore F w) :
    ∃ key base, pairPre key base ∈ ownHashes F ∧ SStoreKey w = keccakTwoWords key base ∧
      (base = 2 ∨ base = 3 ∨ base = 4 ∨ base = 7 ∨ base = 9) := by
  rcases store with ⟨k, seen, key⟩ | ⟨_, token, base, _, _, _, _, seen, key, which⟩
  · exact ⟨k, 3, seen, key, Or.inr (Or.inl rfl)⟩
  · refine ⟨token, base, seen, key, ?_⟩
    rcases which with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h.1)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h.1)))

/-- **A store of a transfer to the word of `t` under base `b`** (one of the four token words)
comes after the sender's check for `t`, with no state-changing call between; a store to the
record word keeps all but its low byte. -/
private theorem tokenWrite {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (frame : PosmFrame F) (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a))
    (steps : ∀ x ∈ Frame.Run.spine F.run,
      (IsSStoreNode x → TransferStore F x) ∧ ∀ s, nodeSpawn x = some s → TransferCall x s)
    {b : Nat} (token : b = 2 ∨ b = 4 ∨ b = 7 ∨ b = 9)
    (mem : Posm.tokenPre t b ∈ watchedPre ref t a) (store : StoreTo F w (tokenSlot t b)) :
    CheckedBefore F w (SenderPasses F t) ∧
      (b = 9 → SStoreVal w = ((w.start.state.world.state.get F.start.context.recipient).storage.get
        (SStoreKey w)).and highBytes) := by
  have preEq : Posm.tokenPre t b = pairPre t b.toU256 := Posm.tokenPre_eq t b
  rw [preEq] at mem
  unfold tokenSlot at store
  rw [preEq] at store
  rcases (steps w store.1).1 store.2.1 with ⟨k, seen, key⟩ | ⟨g, tok, base, gF, inG, allowed, -, seen, key, which⟩
  · have same := (alignWrite apart zeroOffset seen key mem store).2
    rcases token with rfl | rfl | rfl | rfl <;> exact absurd same (by decide +kernel)
  · obtain ⟨rfl, rfl⟩ := alignWrite apart zeroOffset seen key mem store
    refine ⟨⟨g, ⟨gF, inG⟩, quietAt steps gF store.2.1, transferPasses frame allowed⟩, ?_⟩
    rintro rfl
    rcases which with h | h | h | h
    · exact absurd h (by decide +kernel)
    · exact absurd h (by decide +kernel)
    · exact absurd h.1 (by decide +kernel)
    · exact h.2

/-- Clearing the low byte keeps the rest of the word. -/
private theorem highBytes_div (v : U256) : (v.and highBytes).toNat / 2 ^ 8 = v.toNat / 2 ^ 8 := by
  rw [U256.toNat_and, show highBytes.toNat = 2 ^ 256 - 2 ^ 8 from by decide +kernel]
  have hv := U256.toNat_lt v
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_and]
  by_cases high : i + 8 < 256
  · rw [show 2 ^ 256 - 2 ^ 8 = (2 ^ 248 - 1) * 2 ^ 8 from by decide +kernel, Nat.testBit_mul_two_pow,
      Nat.testBit_two_pow_sub_one]
    simp only [show 8 ≤ i + 8 from Nat.le_add_left 8 i, decide_true, Nat.add_sub_cancel,
      show i < 248 by omega, Bool.and_true]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))),
      Bool.false_and]

private theorem infoValue {F w : Frame.Run.Node} {t : U256} (frame : PosmFrame F)
    (store : StoreTo F w (tokenSlot t Posm.infoBase))
    (value : SStoreVal w = ((w.start.state.world.state.get F.start.context.recipient).storage.get
      (SStoreKey w)).and highBytes) :
    storedWord w / 2 ^ 8 = sload Posm.addr (nodeWorldN w) (tokenSlot t Posm.infoBase) / 2 ^ 8 := by
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  unfold storedWord sload nodeWorldN
  rw [value, highBytes_div, ← store.2.2, toU256_toNat, recipient]

/-- No transfer store reaches the operator word or the filed key: their bases are not token bases. -/
private theorem nestedBase {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) {dst dstBase : U256}
    {j : Nat} (offset : j ∈ slotOffsets) (watch : pairPre dst dstBase ∈ watchedPre ref t a)
    (store : StoreTo F w (hashSlot (pairPre dst dstBase) j)) (written : TransferStore F w)
    (notToken : ∀ base : U256, (base = 2 ∨ base = 3 ∨ base = 4 ∨ base = 7 ∨ base = 9) → base ≠ dstBase) :
    False := by
  obtain ⟨key, base, seen, atKey, small⟩ := storeBase written
  exact notToken base small (alignWrite apart offset seen atKey watch store).2

private theorem transferStores {F : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (entry : TransferEntry) (selected : entrySelector F = transferSelector entry)
    (frame : PosmFrame F) (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a))
    (steps : ∀ x ∈ Frame.Run.spine F.run,
      (IsSStoreNode x → TransferStore F x) ∧ ∀ s, nodeSpawn x = some s → TransferCall x s) :
    PosmFrameStores F ref t a := by
  have inTransfers : entrySelector F ∈ transferSelectors := by
    rw [selected]; cases entry <;> decide +kernel
  constructor
  · intro w store
    exact Or.inl ⟨inTransfers, (tokenWrite (b := Posm.ownerOfBase) frame apart steps (Or.inl rfl)
      (by simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or]) store).1⟩
  · intro w store
    exact Or.inl ⟨List.mem_cons_of_mem _ inTransfers, (tokenWrite (b := Posm.approvedBase) frame apart steps (Or.inr (Or.inl rfl))
      (by simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true])
      store).1⟩
  · intro w store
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
    refine (nestedBase apart zeroOffset watchedOuter store ((steps w store.1).1 store.2.1) ?_).elim
    intro base small same
    have plain : base.toNat < Posm.plainSlots := by
      rcases small with rfl | rfl | rfl | rfl | rfl <;> decide
    exact apart.2 _ (List.mem_append_right _ watchedInner) 0 zeroOffset _ plain
      ((pairPre_zero _ _).trans (congrArg U256.toNat same.symm))
  · intro w store
    exact Or.inl ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inTransfers),
      (tokenWrite (b := Posm.subscriberBase) frame apart steps (Or.inr (Or.inr (Or.inl rfl)))
        (by simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true])
        store).1⟩
  · intro w store
    have h := tokenWrite (b := Posm.infoBase) frame apart steps (Or.inr (Or.inr (Or.inr rfl)))
      (by simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]) store
    exact Or.inl ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ inTransfers), h.1,
      infoValue frame store (h.2 rfl)⟩
  · intro w j bound store
    let ix := (bits (Posm.info ref t) 56 200 * 2 ^ 56).toU256
    have preEq : Posm.poolKeyPre ref t = pairPre ix 10 := rfl
    have mem : Posm.poolKeyPre ref t ∈ watchedPre ref t a := by
      simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]
    unfold filedSlot at store
    rw [preEq] at mem store
    have offset : j ∈ slotOffsets := List.mem_append_left _ (List.mem_range.mpr (by omega))
    refine (nestedBase apart offset mem store ((steps w store.1).1 store.2.1) ?_).elim
    intro base small
    rcases small with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem transferEntryOf {F : Frame.Run.Node} (member : entrySelector F ∈ rowB2c) :
    ∃ entry : TransferEntry, entrySelector F = transferSelector entry := by
  simp only [rowB2c, transferSelectors, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h
  · exact ⟨.transferFrom, h⟩
  · exact ⟨.safeTransferFrom, h⟩
  · exact ⟨.safeTransferFromData, h⟩

/-- **Row B2c is quiet**: the transfers write no transient word, and their calls (`exttload`,
`notifyUnsubscribe`, `onERC721Received`) are no liquidity action. -/
theorem transfer_entries_quiet : PosmQuietOn (· ∈ rowB2c) := by
  intro F member frame
  obtain ⟨entry, eq⟩ := transferEntryOf member
  have steps := transferSteps entry eq frame
  refine ⟨fun x hx decoded => ?_, fun c s hc spawn _ => ?_⟩
  · have safe := UniswapV4.PositionManager.TransferSites.entry_spine entry frame.code frame.entered.pc
      frame.entered.stack (transferWord entry eq) (x := x) hx
    rw [decoded] at safe
    cases safe
  · have sent := ((steps c hc).2 s spawn).1
    refine ⟨fun selector => ?_, fun selector => ?_⟩
    · rw [selector] at sent
      exact (by decide +kernel : selModifyLiquidity ∉ sentSelectors) sent
    · rw [selector] at sent
      exact (by decide +kernel : selUnlockSent ∉ sentSelectors) sent

/-- **Row B2c stores nothing to `nextTokenId`**: every store's key hashes a pair the frame hashed. -/
theorem transfer_entries_sparesNextId : PosmSparesNextIdOn (· ∈ rowB2c) := by
  intro F member frame apart w store
  obtain ⟨entry, eq⟩ := transferEntryOf member
  obtain ⟨key, base, seen, atKey, -⟩ :=
    storeBase ((transferSteps entry eq frame w store.1).1 store.2.1)
  exact not_nextId_of_pair apart seen atKey store


/-- **Row B2c spares every record**: a transfer's store to a token's record word (the unsubscribe)
keeps it above the flag byte, and no transfer store reaches a filed key. -/
theorem transfer_entries_sparesRecord : PosmSparesRecordOn (· ∈ rowB2c) := by
  intro F member frame ref t a apart
  obtain ⟨entry, eq⟩ := transferEntryOf member
  have steps := transferSteps entry eq frame
  refine ⟨fun w store => ?_, fun w j bound store => ?_⟩
  · have h := tokenWrite (b := Posm.infoBase) frame apart steps (Or.inr (Or.inr (Or.inr rfl)))
      (by simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]) store
    exact infoValue frame store (h.2 rfl)
  · let ix := (bits (Posm.info ref t) 56 200 * 2 ^ 56).toU256
    have preEq : Posm.poolKeyPre ref t = pairPre ix 10 := rfl
    have mem : Posm.poolKeyPre ref t ∈ watchedPre ref t a := by
      simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]
    unfold filedSlot at store
    rw [preEq] at mem store
    have offset : j ∈ slotOffsets := List.mem_append_left _ (List.mem_range.mpr (by omega))
    refine (nestedBase apart offset mem store ((steps w store.1).1 store.2.1) ?_).elim
    intro base small
    rcases small with rfl | rfl | rfl | rfl | rfl <;> decide

/-- **Row B2c**: all integrity clauses in I0 for `transferFrom` and the two `safeTransferFrom`
entries, proved from the deployed bytecode, for every frame of the position manager, whatever its
exit (prefix form). -/
theorem transfer_entries_frame_rules : PosmFrameRulesOn (· ∈ rowB2c) := by
  intro F member frame _static _sized
  obtain ⟨entry, eq⟩ := transferEntryOf member
  have steps := transferSteps entry eq frame
  obtain ⟨noTransient, sends⟩ := transfer_entries_quiet F member frame
  exact ⟨frame_shape_of_calls noTransient sends,
    fun _ _ _ apart => transferStores entry eq frame apart steps⟩

/-- **Every spawn of a frame of row B2c is a `TransferCall`** (F2, H-self): its selector is
`exttload`'s, `notifyUnsubscribe`'s or `onERC721Received`'s. -/
theorem transfer_entries_spawns {F : Frame.Run.Node} (member : entrySelector F ∈ rowB2c)
    (frame : PosmFrame F) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → TransferCall x s := by
  obtain ⟨entry, eq⟩ := transferEntryOf member
  exact fun x hx => (transferSteps entry eq frame x hx).2

/-- **Row B2c names its token** (W1, `Proof/ConductInterface.lean`): in a frame of a transfer,
under the hash premise for `t`, a store to one of `t`'s owner, approval, subscriber or record
words is made only if the call data names `t` (its third argument word). -/
theorem transfer_entries_name {F : Frame.Run.Node} (member : entrySelector F ∈ rowB2c)
    (frame : PosmFrame F) {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) (w : Frame.Run.Node) (b : Nat)
    (which : b ∈ [Posm.ownerOfBase, Posm.approvedBase, Posm.subscriberBase, Posm.infoBase])
    (store : StoreTo F w (tokenSlot t b)) :
    Blanc.Chain.calldataWord F.start.context.calldata 2 = t.toNat := by
  obtain ⟨entry, eq⟩ := transferEntryOf member
  have steps := transferSteps entry eq frame
  have mem : Posm.tokenPre t b ∈ watchedPre ref t a := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl <;>
      simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]
  have preEq : Posm.tokenPre t b = pairPre t b.toU256 := Posm.tokenPre_eq t b
  rw [preEq] at mem
  unfold tokenSlot at store
  rw [preEq] at store
  rcases (steps w store.1).1 store.2.1 with ⟨k, seen, key⟩ |
      ⟨g, tok, base, gF, inG, allowed, named, seen, key, which'⟩
  · have same := (alignWrite apart zeroOffset seen key mem store).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl <;> exact absurd same (by decide +kernel)
  · obtain ⟨rfl, -⟩ := alignWrite apart zeroOffset seen key mem store
    rw [← Blanc.Lift.UniswapV4.PoolManager.calldataWord_eq, named]
    rfl

end Blanc.V4.Proof
