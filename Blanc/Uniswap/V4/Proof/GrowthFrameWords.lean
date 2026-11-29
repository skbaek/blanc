import Blanc.Uniswap.V4.Proof.ClaimPermissionAccounting
import Blanc.Uniswap.V4.Proof.SegmentStart
import Blanc.Lift.UniswapV4.PoolManager.SwapStoreOrigin
import Blanc.Lift.StoreKeys

/-! The fee-growth reader of a seeded range depends on the words of one pool base and two tick
records. A segment that keeps those words keeps the growth inside the range. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

/-- A preimage whose record the fee-growth reader of a listed range reads: a pool's base, or a
tick record of a listed pool. -/
inductive RangeRecord (T : List Bytes) : Bytes → Prop where
  | pool (key : PoolKey) : RangeRecord T (poolPre key)
  | tick (key : PoolKey) (t : Int) (seen : poolPre key ∈ T) : RangeRecord T (tickPre key t)

theorem RangeRecord.accounting {T : List Bytes} {x : Bytes} (kind : RangeRecord T x) : AccountingRecord T x := by
  cases kind with
  | pool key => exact .pool key
  | tick key t seen => exact .tick key t seen

/-- The persistent words of every listed pool base and listed tick record are kept. -/
def RangeWordsKept (T : List Bytes) (w w' : World) : Prop :=
  ∀ x ∈ T, RangeRecord T x → ∀ j < 8, sload manager w' (hashSlot x j) = sload manager w (hashSlot x j)

/-- What the growth reader reads of a pool: the stored tick, both global growths and the listed
tick records. -/
def RangeReadsKept (T : List Bytes) (w w' : World) (key : PoolKey) : Prop :=
  tick w' key = tick w key ∧ (∀ i, feeGrowthGlobal w' key i = feeGrowthGlobal w key i) ∧
    ∀ t, tickPre key t ∈ T → tickInfo w' key t = tickInfo w key t

/-- Kept reads keep the growth inside every range whose two ticks are listed. -/
theorem RangeReadsKept.growth {T : List Bytes} {w w' : World} {key : PoolKey} (kept : RangeReadsKept T w w' key)
    (i : Fin 2) {lo hi : Int} (hlo : tickPre key lo ∈ T) (hhi : tickPre key hi ∈ T) :
    feeGrowthInsideAt w' key i lo hi = feeGrowthInsideAt w key i lo hi := by
  unfold feeGrowthInsideAt
  rw [kept.1, kept.2.1 i, kept.2.2 lo hlo, kept.2.2 hi hhi]

/-- Kept words give kept reads for every listed pool. -/
theorem RangeWordsKept.reads {T : List Bytes} {w w' : World} (kept : RangeWordsKept T w w') {key : PoolKey}
    (base : poolPre key ∈ T) : RangeReadsKept T w w' key := by
  refine ⟨?_, fun i => ?_, fun t seen => ?_⟩
  · unfold tick slot0
    rw [show poolBase key = hashSlot (poolPre key) 0 from rfl, kept _ base (.pool key) 0 (by decide)]
  · unfold feeGrowthGlobal
    rw [Nat.add_assoc, poolBase_add, kept _ base (.pool key) (1 + i.val) (by omega)]
  · unfold tickInfo
    rw [kept _ seen (.tick key t base) 0 (by decide), kept _ seen (.tick key t base) 1 (by decide),
      kept _ seen (.tick key t base) 2 (by decide)]

theorem RangeWordsKept.growth {T : List Bytes} {w w' : World} (kept : RangeWordsKept T w w') {key : PoolKey}
    (i : Fin 2) {lo hi : Int} (base : poolPre key ∈ T) (hlo : tickPre key lo ∈ T) (hhi : tickPre key hi ∈ T) :
    feeGrowthInsideAt w' key i lo hi = feeGrowthInsideAt w key i lo hi :=
  (kept.reads base).growth i hlo hhi

/-- A segment without a persistent write keeps the range words. -/
theorem RangeWordsKept.of_sload {T : List Bytes} {w w' : World}
    (persistent : ∀ k, sload manager w' k = sload manager w k) : RangeWordsKept T w w' :=
  fun _ _ _ _ _ => persistent _

theorem RangeWordsKept.trans {T : List Bytes} {w₁ w₂ w₃ : World} (first : RangeWordsKept T w₁ w₂)
    (second : RangeWordsKept T w₂ w₃) : RangeWordsKept T w₁ w₃ :=
  fun x seen kind j offset => (second x seen kind j offset).trans (first x seen kind j offset)

/-- Writes below the mapping slots keep the range words. -/
theorem RangeWordsKept.of_plain {T : List Bytes} {w w' : World} (apart : PreApart (T ++ constantPres))
    (persistent : ∀ k, plainSlots ≤ k → k < 2 ^ 256 → sload manager w' k = sload manager w k) :
    RangeWordsKept T w w' := by
  intro x seen _ j offset
  refine persistent _ (Nat.le_of_not_gt fun low => ?_) (hashSlot_lt _ _)
  exact apart.2 x (List.mem_append_left _ seen) j (mem_slotOffsets offset) _ low rfl

/-- Writes confined to the ERC-6909 permission words keep the range words. -/
theorem RangeWordsKept.of_permission {T : List Bytes} {w w' : World} (apart : PreApart (T ++ constantPres))
    (persistent : ∀ k < 2 ^ 256, ¬ ClaimPermissionSlot T k → sload manager w' k = sload manager w k) :
    RangeWordsKept T w w' :=
  fun _ seen kind _ offset => persistent _ (hashSlot_lt _ _) (kind.accounting.not_permission apart seen offset)

/-- A segment whose persistent stores all miss the range words keeps them. -/
theorem RangeWordsKept.of_stores {T : List Bytes} {n m : Frame.Run.Node} (finish : SegEndN n m)
    (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (stores : ∀ w ∈ segNodes n m, w ≠ m → IsSStoreNode w → ∀ x ∈ T, RangeRecord T x → ∀ j < 8,
      (SStoreKey w).toNat ≠ hashSlot x j) : RangeWordsKept T (nodeWorldN n) (nodeWorldN m) :=
  fun x seen kind j offset => segment_sload_eq_of_sstore_ne finish (hashSlot_lt _ _) code
    fun w hw ne store => stores w hw ne store x seen kind j offset

/-- A segment resumed after a call keeps the range words when the caller's remaining
instructions make no persistent write. The segment may start at the call itself. -/
theorem RangeWordsKept.of_resumed {T : List Bytes} {site nx n m : Frame.Run.Node}
    (next : site.parentNext = some nx) (quiet : ∀ w ∈ Frame.Run.spine nx.run, ¬ IsSStoreNode w)
    (start : n = site ∧ IsCallNode site = true ∨ n = nx) (finish : SegEndN n m)
    (code : ((nodeWorldN n).state.get manager).code.size ≠ 0) : RangeWordsKept T (nodeWorldN n) (nodeWorldN m) := by
  refine .of_stores finish code fun w hw _ store => ?_
  have member : w ∈ Frame.Run.spine n.run := List.mem_of_mem_take hw
  rcases start with ⟨rfl, call⟩ | rfl
  · rw [spine_of_parentNext_some next, List.mem_cons] at member
    rcases member with rfl | later
    · obtain ⟨x, op⟩ := isCallNode_getOp call
      rw [store.1] at op
      cases op
    · exact (quiet w later store).elim
  · exact (quiet w member store).elim

/-- Pool base preimages determine the pool id. -/
theorem poolPre_id_eq {k key : PoolKey} (same : poolPre k = poolPre key) : k.id = key.id := by
  have word := congrArg (wordAt · 0) same
  unfold poolPre mapPre wordOf PoolKey.id keccakN at word
  rw [wordAt_toBytes_append, wordAt_toBytes_append, U256.toNat_toU256_of_lt (U256.toNat_lt _),
    U256.toNat_toU256_of_lt (U256.toNat_lt _)] at word
  exact word

/-- Under hash separation a listed pool's tick record is not a pool base record. -/
theorem tickPre_ne_poolPre_of_apart {T : List Bytes} (apart : PreApart (T ++ constantPres)) {k key : PoolKey}
    (t : Int) (base : poolPre k ∈ T) : tickPre k t ≠ poolPre key := by
  intro eq
  unfold tickPre poolPre at eq
  have slot := mapPre_base_eq (by unfold intWord wordOf; exact U256.length_toBytes _)
    (by unfold wordOf; exact U256.length_toBytes _) (Nat.mod_lt _ (by decide)) (by decide : 6 < 2 ^ 256) eq
  rw [poolBase_add] at slot
  exact apart.2 _ (List.mem_append_left _ base) 4 (mem_slotOffsets (by decide)) 6 (by decide) slot

/-- A segment whose persistent writes stay in the base record of one listed pool keeps what the
growth reader reads of every listed pool, provided that pool's own stored tick and global growths
are kept. -/
theorem RangeReadsKept.of_pool_record {T : List Bytes} {w w' : World} {key k : PoolKey}
    (apart : PreApart (T ++ constantPres)) (keyBase : poolPre key ∈ T) (base : poolPre k ∈ T)
    (other : ∀ s < 2 ^ 256, (∀ j < 8, s ≠ hashSlot (poolPre key) j) → sload manager w' s = sload manager w s)
    (own : poolPre k = poolPre key →
      tick w' key = tick w key ∧ ∀ i, feeGrowthGlobal w' key i = feeGrowthGlobal w key i) :
    RangeReadsKept T w w' k := by
  have separate {x : Bytes} (seen : x ∈ T) (ne : x ≠ poolPre key) {a : Nat} (offset : a < 8) :
      sload manager w' (hashSlot x a) = sload manager w (hashSlot x a) :=
    other _ (hashSlot_lt _ _) fun j hj eq => ne (apart.1 _ (List.mem_append_left _ seen) _
      (List.mem_append_left _ keyBase) _ (mem_slotOffsets offset) _ (mem_slotOffsets hj) eq).1
  refine ⟨?_, fun i => ?_, fun t seen => ?_⟩
  · by_cases same : poolPre k = poolPre key
    · have kept := (own same).1
      unfold tick slot0 poolBase at kept ⊢
      rw [same]
      exact kept
    · unfold tick slot0
      rw [show poolBase k = hashSlot (poolPre k) 0 from rfl, separate base same (by decide)]
  · by_cases same : poolPre k = poolPre key
    · have kept := (own same).2 i
      unfold feeGrowthGlobal poolBase at kept ⊢
      rw [same]
      exact kept
    · unfold feeGrowthGlobal
      rw [Nat.add_assoc, poolBase_add, separate base same (by omega)]
  · have ne := tickPre_ne_poolPre_of_apart apart (key := key) t base
    unfold tickInfo
    rw [separate seen ne (by decide : 0 < 8), separate seen ne (by decide : 1 < 8),
      separate seen ne (by decide : 2 < 8)]

/-- A selector whose every segment keeps the growth reader's reads of every listed pool has the
growth frame. -/
theorem growthFrameAt_of_reads {F : Frame.Run.Node}
    (reads : ∀ (S : List Bytes) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node),
      ManagerFrame F → Frame.rawFinished F.exit = true → FrameSized F →
      SegStartDone F prev n → SegEndN n m → ((nodeWorldN n).state.get manager).code.size ≠ 0 →
      PreApart (S ++ segPreN n m ++ constantPres) → ∀ key, poolPre key ∈ S ++ segPreN n m →
      RangeReadsKept (S ++ segPreN n m) (nodeWorldN n) (nodeWorldN m) key) : GrowthFrameAt F := by
  intro S prev n m G frame finished _ sized start finish _ code apart _ _ key r side _ _ base lo hi _ _ _ _
  obtain ⟨p, done⟩ := start.exists_done
  exact (reads S p n m frame finished sized done finish code apart key (List.mem_append_left _ base)).growth side
    (List.mem_append_left _ lo) (List.mem_append_left _ hi)

/-- A selector whose every segment keeps the range words has the growth frame. -/
theorem growthFrameAt_of_words {F : Frame.Run.Node}
    (words : ∀ (S : List Bytes) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node),
      ManagerFrame F → Frame.rawFinished F.exit = true → FrameSized F →
      SegStartDone F prev n → SegEndN n m → ((nodeWorldN n).state.get manager).code.size ≠ 0 →
      PreApart (S ++ segPreN n m ++ constantPres) →
      RangeWordsKept (S ++ segPreN n m) (nodeWorldN n) (nodeWorldN m)) : GrowthFrameAt F := by
  intro S prev n m G frame finished _ sized start finish _ code apart _ _ key r side _ _ base lo hi _ _ _ _
  obtain ⟨p, done⟩ := start.exists_done
  exact (words S p n m frame finished sized done finish code apart).growth side
    (List.mem_append_left _ base) (List.mem_append_left _ lo) (List.mem_append_left _ hi)

/-- A selector whose frames make no persistent write has the growth frame. -/
theorem growthFrameAt_of_noStore {F : Frame.Run.Node}
    (noStore : ManagerFrame F → Frame.rawFinished F.exit = true → FrameSized F →
      ∀ w ∈ Frame.Run.spine F.run, ¬ IsSStoreNode w) : GrowthFrameAt F :=
  growthFrameAt_of_words fun _ _ n m frame finished sized start finish code _ => by
    have member : n ∈ Frame.Run.spine F.run := by
      rcases start with ⟨_, rfl⟩ | ⟨c, _, hc, _, next⟩ | ⟨_, hn, _⟩
      · exact mem_spine_self _
      · obtain ⟨P, split⟩ := Blanc.Lift.Keys.spine_split_of_mem hc
        rw [split, spine_of_parentNext_some next]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (mem_spine_self _))
      · exact hn
    obtain ⟨P, split⟩ := Blanc.Lift.Keys.spine_split_of_mem member
    refine .of_stores finish code fun w hw _ store => (noStore frame finished sized w ?_ store).elim
    rw [split]
    exact List.mem_append_right _ (List.mem_of_mem_take hw)

end Blanc.V4.Proof
