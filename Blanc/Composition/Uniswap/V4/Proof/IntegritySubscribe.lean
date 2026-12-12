import Blanc.Composition.Lift.UniswapV4.PositionManager.SubscribeFrame
import Blanc.Composition.Uniswap.V4.Proof.IntegrityApprovalEntries
import Blanc.Composition.Uniswap.V4.Proof.IntegrityStoreFree

/-! # Integrity of the deployed `subscribe` and `unsubscribe`

One walk of the actual code (`SubscribeWalk`) gives every store and every call of the frame: the
record word of the token checked and then its subscriber word, each after the sender passed the
`onlyIfApproved` check; and calls whose first data byte is that of the lock query or of a
notification. Hash separation identifies a watched word with one of the two stores. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PositionManager (code cert cert_check t_0000_c0)
open Blanc.Lift.UniswapV4.PositionManager.SubscribeSites
open Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk
open Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk (loadedOwner)
open Blanc.Lift.UniswapV4.PoolManager (calldataWord_shr_of_selector)

private def abiSelector : SubscribeEntry → Nat
  | .subscribe => selSubscribe
  | .unsubscribe => selUnsubscribe

private theorem selectorWord (entry : SubscribeEntry) {F : Frame.Run.Node}
    (h : entrySelector F = abiSelector entry) :
    Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = entry.selector := by
  have small : abiSelector entry < 2 ^ 32 := by cases entry <;> decide +kernel
  have word := calldataWord_shr_of_selector h small
  have encoded : (abiSelector entry).toU256 = entry.selector := by cases entry <;> decide +kernel
  exact word.trans encoded

/-- Every store of the frame is a `SubWrite` and every call a `SubCall`, whatever the frame's exit:
the prefix lift (`lift_prefix_node`) and the walk over the prefix run. -/
private theorem subscribeWalk (entry : SubscribeEntry) {F : Frame.Run.Node}
    (word : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = entry.selector)
    (frame : PosmFrame F) :
    ∀ x ∈ Frame.Run.spine F.run, (IsSStoreNode x → SubWrite F x) ∧ ∀ s, nodeSpawn x = some s → SubCall x s := by
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  exact dispatchWalk entry frame.noStateGas word spine rfl frame.entered.stack memory rfl List.suffix_rfl

/-- The first byte of a subscription entry's call data is not that of the pool manager's
`modifyLiquidity` or `unlock`. -/
private theorem callSafe {x : Frame.Run.Node} {s : Spawn} (call : SubCall x s) :
    calldataSelector s.child.message.context.calldata ≠ selModifyLiquidity ∧
      calldataSelector s.child.message.context.calldata ≠ selUnlockSent := by
  have modify : selModifyLiquidity = (Bytes.toU256 [0x5a, 0x6b, 0xcf, 0xda]).toNat := by decide +kernel
  have unlock : selUnlockSent = (Bytes.toU256 [0x48, 0xc8, 0x94, 0x91]).toNat := by decide +kernel
  unfold SubCall at call
  constructor
  · rw [modify]
    apply calldataSelector_ne_of_head rfl
    intro head
    rw [head] at call
    exact absurd call (by decide)
  · rw [unlock]
    apply calldataSelector_ne_of_head rfl
    intro head
    rw [head] at call
    exact absurd call (by decide)

/-- A step is checked before itself: no call lies between a node and itself. -/
private theorem checkedHere {F w : Frame.Run.Node} {G : World → Prop} (member : w ∈ Frame.Run.spine F.run)
    (holds : G (nodeWorldN w)) : CheckedBefore F w G :=
  ⟨w, ⟨member, spine_self_mem w⟩, fun _ hx hw ne => (ne (spine_mem_antisymm hx hw)).elim, holds⟩

private theorem posmWord {F : Frame.Run.Node} (frame : PosmFrame F) (W : World) (k : U256) :
    Posm.word W k = word F.start.context W k := by
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  unfold Posm.word word
  rw [recipient]

/-- The check read in `W` passes in any world `W'` that agrees with `W` on the words hashed with
a base other than the record's. -/
private theorem guardPasses {F : Frame.Run.Node} {W W' : World} {t : U256} (frame : PosmFrame F)
    (guard : GuardRead F W t)
    (same : ∀ x b : U256, x.toBytes ++ b.toBytes ∈ hashed F → b ≠ 9 →
      word F.start.context W' (keccakTwoWords x b) = word F.start.context W (keccakTwoWords x b))
    (ne9 : ∀ x : U256, x.toBytes ++ (5 : U256).toBytes ∈ hashed F → keccakTwoWords x 5 ≠ 9) :
    SenderPasses F t W' := by
  obtain ⟨h2, passed⟩ := guard
  have owner : Lp.owner W' t = loadedOwner F.start.context W t := by
    rw [Lp.owner_eq, posmWord frame, same t 2 h2 (by decide)]
    rfl
  unfold SenderPasses Passes senderOf
  rcases passed with h | ⟨h4, h⟩ | ⟨h5, hop, h⟩
  · exact Or.inl (h.trans owner.symm)
  · refine Or.inr (Or.inl (h.trans ?_))
    rw [Lp.approved_eq, posmWord frame, same t 4 h4 (by decide)]
  · refine Or.inr (Or.inr ((Lp.isOperator_iff W' _ _).mpr ?_))
    rw [owner, posmWord frame, same _ _ hop (ne9 _ h5)]
    exact h

private theorem keyApart {F : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) {x b y c : U256}
    (hx : pairPre x b ∈ ownHashes F) (hy : pairPre y c ∈ ownHashes F) (ne : b ≠ c) :
    keccakTwoWords x b ≠ keccakTwoWords y c := by
  intro eq
  have slots := congrArg U256.toNat eq
  rw [← pairPre_zero, ← pairPre_zero] at slots
  exact ne (pairPre_eq (apart.1 _ (List.mem_append_left _ hx) _ (List.mem_append_left _ hy)
    0 zeroOffset 0 zeroOffset slots).1).2

private theorem notPlain {F : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) {x b : U256} {n : Nat}
    (hx : pairPre x b ∈ watchedPre ref t a ∨ pairPre x b ∈ ownHashes F) (small : n < Posm.plainSlots) :
    keccakTwoWords x b ≠ n.toU256 := by
  intro eq
  have member : pairPre x b ∈ ownHashes F ++ watchedPre ref t a := by
    rcases hx with h | h
    · exact List.mem_append_right _ h
    · exact List.mem_append_left _ h
  have width : n < 2 ^ 256 := Nat.lt_trans small (by decide +kernel)
  exact apart.2 _ member 0 zeroOffset n small
    ((pairPre_zero x b).trans ((congrArg U256.toNat eq).trans (U256.toNat_toU256_of_lt width)))

/-- What a store to `t`'s word at a plain base is, once hash separation aligns it with a
`SubWrite`. -/
private theorem plainStore {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address} {b : Nat}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) (sub : SubWrite F w)
    (mem : Posm.tokenPre t b ∈ watchedPre ref t a) (store : StoreTo F w (tokenSlot t b)) :
    ∃ W, GuardRead F W t ∧ pairPre t 9 ∈ ownHashes F ∧
      ((b.toU256 = 9 ∧ w.start.state.world = W ∧
          (SStoreVal w).toNat / 2 ^ 8 = (word F.start.context W (keccakTwoWords t 9)).toNat / 2 ^ 8) ∨
        (b.toU256 = 7 ∧ ∀ k, k ≠ keccakTwoWords t 9 →
          word F.start.context w.start.state.world k = word F.start.context W k)) := by
  have preEq : Posm.tokenPre t b = pairPre t b.toU256 := Posm.tokenPre_eq t b
  rw [preEq] at mem
  unfold tokenSlot at store
  rw [preEq] at store
  obtain ⟨tok, W, -, guard, h9, h7, written⟩ := sub
  rcases written with ⟨key, world, value⟩ | ⟨key, keep⟩
  · obtain ⟨rfl, base⟩ := alignWrite apart zeroOffset h9 key mem store
    exact ⟨W, guard, h9, Or.inl ⟨base.symm, world, value⟩⟩
  · obtain ⟨rfl, base⟩ := alignWrite apart zeroOffset h7 key mem store
    exact ⟨W, guard, h9, Or.inr ⟨base.symm, keep⟩⟩

/-- The key of a `SubWrite` hashes a token with base `9` or `7`. -/
private theorem subKey {F w : Frame.Run.Node} (sub : SubWrite F w) :
    ∃ tok base : U256, (base = 9 ∨ base = 7) ∧ pairPre tok base ∈ ownHashes F ∧
      SStoreKey w = keccakTwoWords tok base := by
  obtain ⟨tok, W, -, -, h9, h7, written⟩ := sub
  rcases written with ⟨key, -⟩ | ⟨key, -⟩
  · exact ⟨tok, 9, Or.inl rfl, h9, key⟩
  · exact ⟨tok, 7, Or.inr rfl, h7, key⟩

private theorem subscriptionStores {F : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (frame : PosmFrame F) (selected : entrySelector F ∈ subscriptionSelectors)
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a))
    (evidence : ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w → SubWrite F w) :
    PosmFrameStores F ref t a := by
  have ne9 (x : U256) (hx : x.toBytes ++ (5 : U256).toBytes ∈ hashed F) : keccakTwoWords x 5 ≠ 9 :=
    notPlain (n := 9) apart (Or.inr hx) (by decide)
  constructor
  · intro w store
    obtain ⟨W, -, -, ⟨base, -⟩ | ⟨base, -⟩⟩ := plainStore apart (evidence w store.1 store.2.1)
      (by simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or]) store
    · exact ((by decide : Posm.ownerOfBase.toU256 ≠ 9) base).elim
    · exact ((by decide : Posm.ownerOfBase.toU256 ≠ 7) base).elim
  · intro w store
    obtain ⟨W, -, -, ⟨base, -⟩ | ⟨base, -⟩⟩ := plainStore apart (evidence w store.1 store.2.1)
      (by simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]) store
    · exact ((by decide : Posm.approvedBase.toU256 ≠ 9) base).elim
    · exact ((by decide : Posm.approvedBase.toU256 ≠ 7) base).elim
  · intro w store
    let h := Lp.owner ref t
    have watchedInner : pairPre h.toU256 5 ∈ watchedPre ref t a := by
      change Posm.operatorInnerPre h ∈ watchedPre ref t a
      simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, h, true_or, or_true]
    have preEq : Posm.operatorPre h a = pairPre a.toU256 (keccakTwoWords h.toU256 5) := by
      unfold Posm.operatorPre Posm.operatorInnerPre mapPre addrWord pairPre keccakN keccakTwoWords keccakBytes
      rw [Blanc.Lift.UniswapV4.PoolManager.wordOf_toNat]
      rfl
    have watchedOuter : pairPre a.toU256 (keccakTwoWords h.toU256 5) ∈ watchedPre ref t a := by
      rw [← preEq]
      simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, h, true_or, or_true]
    change StoreTo F w (hashSlot (Posm.operatorPre h a) 0) at store
    rw [preEq] at store
    obtain ⟨tok, base, small, observed, key⟩ := subKey (evidence w store.1 store.2.1)
    have same := (alignWrite apart zeroOffset observed key watchedOuter store).2
    rcases small with rfl | rfl
    · exact (notPlain (n := 9) apart (Or.inl watchedInner) (by decide) same.symm).elim
    · exact (notPlain (n := 7) apart (Or.inl watchedInner) (by decide) same.symm).elim
  · intro w store
    obtain ⟨W, guard, h9, ⟨base, -⟩ | ⟨-, keep⟩⟩ := plainStore apart (evidence w store.1 store.2.1)
      (by simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]) store
    · exact ((by decide : Posm.subscriberBase.toU256 ≠ 9) base).elim
    refine Or.inl ⟨selected, checkedHere store.1 (guardPasses frame guard ?_ ne9)⟩
    intro x b hx hb
    exact keep _ (keyApart apart hx h9 hb)
  · intro w store
    obtain ⟨W, guard, -, ⟨-, world, value⟩ | ⟨base, -⟩⟩ := plainStore apart (evidence w store.1 store.2.1)
      (by simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]) store
    · have passes : SenderPasses F t (nodeWorldN w) := by
        unfold nodeWorldN
        rw [world]
        exact guardPasses frame guard (fun _ _ _ _ => rfl) ne9
      have slot : sload Posm.addr (nodeWorldN w) (tokenSlot t Posm.infoBase) =
          (word F.start.context W (keccakTwoWords t 9)).toNat := by
        unfold tokenSlot nodeWorldN
        rw [Posm.sload_hash, Posm.tokenPre_eq, world, ← posmWord frame]
        rfl
      refine Or.inl ⟨selected, checkedHere store.1 passes, ?_⟩
      unfold storedWord
      rw [value, slot]
    · exact ((by decide : Posm.infoBase.toU256 ≠ 7) base).elim
  · intro w j bound store
    let ix := (bits (Posm.info ref t) 56 200 * 2 ^ 56).toU256
    have preEq : Posm.poolKeyPre ref t = pairPre ix 10 := rfl
    have mem : Posm.poolKeyPre ref t ∈ watchedPre ref t a := by
      simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]
    unfold filedSlot at store
    rw [preEq] at mem store
    have offset : j ∈ slotOffsets := List.mem_append_left _ (List.mem_range.mpr (by omega))
    obtain ⟨tok, base, small, observed, key⟩ := subKey (evidence w store.1 store.2.1)
    have same := (alignWrite apart offset observed key mem store).2
    rcases small with rfl | rfl
    · exact ((by decide : (9 : U256) ≠ 10) same).elim
    · exact ((by decide : (7 : U256) ≠ 10) same).elim

private theorem subscribeEntryOf {F : Frame.Run.Node} (member : entrySelector F ∈ rowB2d) :
    ∃ entry : SubscribeEntry, entrySelector F = abiSelector entry := by
  simp only [rowB2d, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h
  · exact ⟨.subscribe, h⟩
  · exact ⟨.unsubscribe, h⟩

/-- **Row B2d is quiet**: `subscribe` and `unsubscribe` write no transient word, and their calls
(`exttload` and the notifications) are no liquidity action. -/
theorem subscribe_entries_quiet : PosmQuietOn (· ∈ rowB2d) := by
  intro F member frame
  obtain ⟨entry, eq⟩ := subscribeEntryOf member
  have word := selectorWord entry eq
  have walk := subscribeWalk entry word frame
  exact ⟨fun _ hx => subscribe_no_tstore entry frame.code frame.entered.pc frame.entered.stack word hx,
    fun c s hc spawn _ => callSafe ((walk c hc).2 s spawn)⟩

/-- **Row B2d stores nothing to `nextTokenId`**: every store's key hashes a pair the frame hashed. -/
theorem subscribe_entries_sparesNextId : PosmSparesNextIdOn (· ∈ rowB2d) := by
  intro F member frame apart w store
  obtain ⟨entry, eq⟩ := subscribeEntryOf member
  obtain ⟨tok, base, -, seen, atKey⟩ :=
    subKey ((subscribeWalk entry (selectorWord entry eq) frame w store.1).1 store.2.1)
  exact not_nextId_of_pair apart seen atKey store

/-- **Row B2d spares every record**: `subscribe`'s and `unsubscribe`'s store to a token's record
word keeps it above the flag byte, and no store of theirs reaches a filed key. -/
theorem subscribe_entries_sparesRecord : PosmSparesRecordOn (· ∈ rowB2d) := by
  intro F member frame ref t a apart
  obtain ⟨entry, eq⟩ := subscribeEntryOf member
  have walk := subscribeWalk entry (selectorWord entry eq) frame
  have evidence : ∀ w ∈ Frame.Run.spine F.run, IsSStoreNode w → SubWrite F w :=
    fun w hw st => (walk w hw).1 st
  refine ⟨fun w store => ?_, fun w j bound store => ?_⟩
  · obtain ⟨W, -, -, ⟨-, world, value⟩ | ⟨base, -⟩⟩ := plainStore apart (evidence w store.1 store.2.1)
      (by simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]) store
    · have slot : sload Posm.addr (nodeWorldN w) (tokenSlot t Posm.infoBase) =
          (word F.start.context W (keccakTwoWords t 9)).toNat := by
        unfold tokenSlot nodeWorldN
        rw [Posm.sload_hash, Posm.tokenPre_eq, world, ← posmWord frame]
        rfl
      unfold storedWord
      rw [value, slot]
    · exact ((by decide : Posm.infoBase.toU256 ≠ 7) base).elim
  · let ix := (bits (Posm.info ref t) 56 200 * 2 ^ 56).toU256
    have preEq : Posm.poolKeyPre ref t = pairPre ix 10 := rfl
    have mem : Posm.poolKeyPre ref t ∈ watchedPre ref t a := by
      simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]
    unfold filedSlot at store
    rw [preEq] at mem store
    have offset : j ∈ slotOffsets := List.mem_append_left _ (List.mem_range.mpr (by omega))
    obtain ⟨tok, base, small, observed, key⟩ := subKey (evidence w store.1 store.2.1)
    have same := (alignWrite apart offset observed key mem store).2
    rcases small with rfl | rfl
    · exact ((by decide : (9 : U256) ≠ 10) same).elim
    · exact ((by decide : (7 : U256) ≠ 10) same).elim

/-- **Row B2d spares every owner word**: `subscribe`'s and `unsubscribe`'s stores are to a token's
record word (base `9`) and subscriber word (base `7`), never to its owner word (base `2`). -/
theorem subscribe_entries_sparesOwner : PosmSparesOwnerOn (· ∈ rowB2d) := by
  intro F member frame ref t a apart w store
  obtain ⟨entry, eq⟩ := subscribeEntryOf member
  obtain ⟨tok, base, small, observed, key⟩ :=
    subKey ((subscribeWalk entry (selectorWord entry eq) frame w store.1).1 store.2.1)
  have preEq : Posm.tokenPre t Posm.ownerOfBase = pairPre t Posm.ownerOfBase.toU256 :=
    Posm.tokenPre_eq t _
  have mem : Posm.tokenPre t Posm.ownerOfBase ∈ watchedPre ref t a := by
    simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or]
  unfold tokenSlot at store
  rw [preEq] at mem store
  have same := (alignWrite apart zeroOffset observed key mem store).2
  rcases small with rfl | rfl
  · exact ((by decide : (9 : U256) ≠ Posm.ownerOfBase.toU256) same).elim
  · exact ((by decide : (7 : U256) ≠ Posm.ownerOfBase.toU256) same).elim

/-- **Row B2d**: all integrity clauses in I0 for `subscribe` and `unsubscribe`, for every frame of
the position manager, whatever its exit (prefix form). -/
theorem subscribe_entries_frame_rules : PosmFrameRulesOn (· ∈ rowB2d) := by
  intro F member frame _static _sized
  obtain ⟨entry, eq⟩ := subscribeEntryOf member
  have word := selectorWord entry eq
  have walk := subscribeWalk entry word frame
  have selected : entrySelector F ∈ subscriptionSelectors := by
    rw [eq]
    cases entry
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨noTransient, sends⟩ := subscribe_entries_quiet F member frame
  have shape : PosmFrameShape F := frame_shape_of_calls noTransient sends
  exact ⟨shape, fun _ _ _ apart => subscriptionStores frame selected apart (fun w hw => (walk w hw).1)⟩

/-- **Every spawn of a frame of row B2d is a `SubCall`** (F2, H-self): its data begins with `0xf1`
(`exttload`), `0x8d` (`notifySubscribe`) or `0xaf` (`notifyUnsubscribe`). -/
theorem subscribe_entries_spawns {F : Frame.Run.Node} (member : entrySelector F ∈ rowB2d)
    (frame : PosmFrame F) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → SubCall x s := by
  obtain ⟨entry, eq⟩ := subscribeEntryOf member
  exact fun x hx => (subscribeWalk entry (selectorWord entry eq) frame x hx).2

/-- **Row B2d names its token** (W1, `Proof/ConductInterface.lean`): in a frame of `subscribe` or
`unsubscribe`, under the hash premise for `t`, a store to one of `t`'s owner, approval, subscriber
or record words is made only if the call data names `t` (its first argument word). -/
theorem subscribe_entries_name {F : Frame.Run.Node} (member : entrySelector F ∈ rowB2d)
    (frame : PosmFrame F) {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) (w : Frame.Run.Node) (b : Nat)
    (which : b ∈ [Posm.ownerOfBase, Posm.approvedBase, Posm.subscriberBase, Posm.infoBase])
    (store : StoreTo F w (tokenSlot t b)) :
    Blanc.Chain.calldataWord F.start.context.calldata 0 = t.toNat := by
  obtain ⟨entry, eq⟩ := subscribeEntryOf member
  have sub := (subscribeWalk entry (selectorWord entry eq) frame w store.1).1 store.2.1
  have mem : Posm.tokenPre t b ∈ watchedPre ref t a := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at which
    rcases which with rfl | rfl | rfl | rfl <;>
      simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]
  have preEq : Posm.tokenPre t b = pairPre t b.toU256 := Posm.tokenPre_eq t b
  rw [preEq] at mem
  unfold tokenSlot at store
  rw [preEq] at store
  obtain ⟨tok, W, named, -, h9, h7, written⟩ := sub
  have same : tok = t := by
    rcases written with ⟨key, -⟩ | ⟨key, -⟩
    · exact (alignWrite apart zeroOffset h9 key mem store).1
    · exact (alignWrite apart zeroOffset h7 key mem store).1
  rw [← Blanc.Lift.UniswapV4.PoolManager.calldataWord_eq, ← same, named]
  rfl

end Blanc.V4.Proof
