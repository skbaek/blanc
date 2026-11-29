import Blanc.Uniswap.V4.Proof.GrowthFrameWords
import Blanc.Uniswap.V4.Proof.SegmentCollectProtocolFees
import Blanc.Uniswap.V4.Proof.FeeAccrualFacts

/-! A pool operation's persistent stores stay in its own pool's records and in the accrued
protocol fee words. Such stores miss what the growth reader reads of every other listed pool.
The two reductions at the end state what the growth frame still owes for `swap` and for
`modifyLiquidity`. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

/-- A persistent slot an operation on the pool `fk` may write: a word of the pool's base record,
a word of one of its tick, bitmap or position records, or an accrued protocol fee word. -/
inductive PoolStoreSlot (T : List Bytes) (fk : PoolKey) : Nat → Prop where
  | base (j : Nat) (offset : j < 8) (seen : poolPre fk ∈ T) : PoolStoreSlot T fk (hashSlot (poolPre fk) j)
  | lane (lane : Nat) (lower : 4 ≤ lane) (upper : lane ≤ 6) (idx : Bytes) (width : idx.length = 32)
      (base : poolPre fk ∈ T) (seen : mapPre idx (hashSlot (poolPre fk) lane) ∈ T) (j : Nat) (offset : j < 8) :
      PoolStoreSlot T fk (hashSlot (mapPre idx (hashSlot (poolPre fk) lane)) j)
  | fees (c : Address) (seen : feesPre c ∈ T) : PoolStoreSlot T fk (hashSlot (feesPre c) 0)

/-- Kept words of one pool's base record and listed tick records give its kept reads. -/
theorem RangeReadsKept.of_records {T : List Bytes} {w w' : World} {k : PoolKey}
    (pool : ∀ j < 8, sload manager w' (hashSlot (poolPre k) j) = sload manager w (hashSlot (poolPre k) j))
    (ticks : ∀ t, tickPre k t ∈ T → ∀ j < 8,
      sload manager w' (hashSlot (tickPre k t) j) = sload manager w (hashSlot (tickPre k t) j)) :
    RangeReadsKept T w w' k := by
  refine ⟨?_, fun i => ?_, fun t seen => ?_⟩
  · unfold tick slot0
    rw [show poolBase k = hashSlot (poolPre k) 0 from rfl, pool 0 (by decide)]
  · unfold feeGrowthGlobal
    rw [Nat.add_assoc, Blanc.V4.Proof.poolBase_add, pool (1 + i.val) (by omega)]
  · unfold tickInfo
    rw [ticks t seen 0 (by decide), ticks t seen 1 (by decide), ticks t seen 2 (by decide)]

/-- A segment whose persistent stores stay in the records of the pool `fk` and in accrued fee
words keeps what the growth reader reads of every listed pool with another base. -/
theorem RangeReadsKept.of_poolStores {T : List Bytes} {n m : Frame.Run.Node} {fk k : PoolKey}
    (apart : PreApart (T ++ constantPres)) (finish : SegEndN n m)
    (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (base : poolPre k ∈ T) (other : poolPre k ≠ poolPre fk)
    (stores : ∀ w ∈ segNodes n m, w ≠ m → IsSStoreNode w → PoolStoreSlot T fk (SStoreKey w).toNat) :
    RangeReadsKept T (nodeWorldN n) (nodeWorldN m) k := by
  have tickShape (t : Int) : tickPre k t = mapPre (intWord t) (hashSlot (poolPre k) 4) := by
    unfold tickPre
    rw [Blanc.V4.Proof.poolBase_add]
  have tickWidth (t : Int) : (intWord t).length = 32 := by
    unfold intWord wordOf
    exact U256.length_toBytes _
  have kept {x : Bytes} (seen : x ∈ T) (shape : x = poolPre k ∨ ∃ t, x = tickPre k t) {j : Nat} (offset : j < 8) :
      sload manager (nodeWorldN m) (hashSlot x j) = sload manager (nodeWorldN n) (hashSlot x j) := by
    refine segment_sload_eq_of_sstore_ne finish (hashSlot_lt _ _) code fun w hw ne store eq => ?_
    have slot := stores w hw ne store
    rw [eq] at slot
    have xMem := List.mem_append_left constantPres seen
    generalize hs : hashSlot x j = s at slot
    cases slot with
    | base j' offset' fkSeen =>
      have same := (apart.1 _ xMem _ (List.mem_append_left _ fkSeen) _ (mem_slotOffsets offset) _
        (mem_slotOffsets offset') hs).1
      rcases shape with rfl | ⟨t, rfl⟩
      · exact other same
      · exact tickPre_ne_poolPre_of_apart apart t base same
    | lane lane lower upper idx width fkSeen recordSeen j' offset' =>
      have same := (apart.1 _ xMem _ (List.mem_append_left _ recordSeen) _ (mem_slotOffsets offset) _
        (mem_slotOffsets offset') hs).1
      rcases shape with rfl | ⟨t, rfl⟩
      · unfold poolPre at same
        have slotEq := mapPre_base_eq (by unfold wordOf; exact U256.length_toBytes _) width (by decide)
          (hashSlot_lt _ _) same
        exact apart.2 _ (List.mem_append_left _ fkSeen) lane (mem_slotOffsets (by omega)) 6 (by decide)
          slotEq.symm
      · rw [tickShape] at same
        have slotEq := mapPre_base_eq (tickWidth t) width (hashSlot_lt _ _) (hashSlot_lt _ _) same
        exact other (apart.1 _ (List.mem_append_left _ base) _ (List.mem_append_left _ fkSeen) _
          (mem_slotOffsets (by decide)) _ (mem_slotOffsets (by omega)) slotEq).1
    | fees c feeSeen =>
      have feeMem := List.mem_append_left constantPres feeSeen
      rcases shape with rfl | ⟨t, rfl⟩
      · exact feesPre_ne_poolBase_of_apart apart feeMem xMem offset hs
      · exact feesPre_ne_lane_of_apart apart (k := k) (lane := 4) (idx := intWord t) (tickWidth t) (by decide)
          (tickShape t) xMem (List.mem_append_left _ base) feeMem offset hs
  exact .of_records (fun j offset => kept base (Or.inl rfl) offset)
    (fun t seen j offset => kept seen (Or.inr ⟨t, rfl⟩) offset)

/-- **The swap case, reduced to its stores.** A swap has the growth frame when every persistent
store of its frame stays in the records of its own pool or in an accrued fee word, and every
segment other than its update segment makes no persistent store. -/
theorem growthFrameAt_swap_of_stores {F : Frame.Run.Node}
    (selector : calldataSelector F.start.context.calldata = selSwap)
    (stores : ∀ (S : List Bytes) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node),
      ManagerFrame F → Frame.rawFinished F.exit = true → FrameSized F → SegStartAt F prev n → SegEndN n m →
      PriorFrameHashes F n S → ((nodeWorldN n).state.get manager).code.size ≠ 0 →
      PreApart (S ++ segPreN n m ++ constantPres) →
      (∀ w ∈ segNodes n m, w ≠ m → IsSStoreNode w →
        PoolStoreSlot (S ++ segPreN n m) (frameKey F) (SStoreKey w).toNat) ∧
      (¬ IsUpdateStart F selBeforeSwap prev n → ∀ w ∈ segNodes n m, w ≠ m → ¬ IsSStoreNode w)) :
    GrowthFrameAt F := by
  intro S prev n m G frame finished _ sized start finish prior code apart _ _ key r side hnot _ base lo hi _ _ _ _
  obtain ⟨typed, quiet⟩ := stores S prev n m frame finished sized start finish prior code apart
  have baseT : poolPre key ∈ S ++ segPreN n m := List.mem_append_left _ base
  suffices reads : RangeReadsKept (S ++ segPreN n m) (nodeWorldN n) (nodeWorldN m) key from
    reads.growth side (List.mem_append_left _ lo) (List.mem_append_left _ hi)
  by_cases same : poolPre key = poolPre (frameKey F)
  · have notUpdate : ¬ IsUpdateStart F selBeforeSwap prev n := fun upd =>
      hnot ⟨(poolPre_id_eq same).symm, Or.inl ⟨selector, upd⟩⟩
    exact (RangeWordsKept.of_stores finish code fun w hw ne store =>
      (quiet notUpdate w hw ne store).elim).reads baseT
  · exact .of_poolStores apart finish code baseT same typed

/-- **The liquidity case, reduced to its stores and the model step.** A liquidity change has the
growth frame when every persistent store of its frame stays in the records of its own pool or in
an accrued fee word, and each segment either makes no persistent store or carries each listed
pool with the frame's id from one refined model pool to the result of one model liquidity change. -/
theorem growthFrameAt_modify_of_stores {F : Frame.Run.Node}
    (stores : ∀ (S : List Bytes) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node) (G : Ghost),
      ManagerFrame F → Frame.rawFinished F.exit = true → FrameSized F → SegStartAt F prev n → SegEndN n m →
      PriorFrameHashes F n S → ((nodeWorldN n).state.get manager).code.size ≠ 0 →
      PreApart (S ++ segPreN n m ++ constantPres) → FreshZero S (segPreN n m) (nodeWorldN n) →
      RelOn S (nodeWorldN n) G →
      (∀ w ∈ segNodes n m, w ≠ m → IsSStoreNode w →
        PoolStoreSlot (S ++ segPreN n m) (frameKey F) (SStoreKey w).toNat) ∧
      (∀ key ∈ poolKeysOf S, key.id = (frameKey F).id →
        (∀ w ∈ segNodes n m, w ≠ m → ¬ IsSStoreNode w) ∨
        ∃ (s s' : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW) (k : Blanc.CL.Model.V4KeyW) (d : Int)
            (c : Blanc.CL.Model.Charge),
          Blanc.CL.Model.modifyLiquidity s k d = some (s', c) ∧
          Blanc.CL.Model.Refines (poolStoreOn S (nodeWorldN n) key) s ∧
          Blanc.CL.Model.Refines (poolStoreOn (S ++ segPreN n m) (nodeWorldN m) key) s')) :
    GrowthFrameAt F := by
  intro S prev n m G frame finished _ sized start finish prior code apart fresh related key r side _ hk base lo hi
    loBefore hiBefore loAfter hiAfter
  obtain ⟨typed, model⟩ := stores S prev n m G frame finished sized start finish prior code apart fresh related
  have baseT : poolPre key ∈ S ++ segPreN n m := List.mem_append_left _ base
  by_cases same : poolPre key = poolPre (frameKey F)
  · rcases model key hk (poolPre_id_eq same) with none | ⟨s, s', k, d, c, step, before, after⟩
    · exact (RangeWordsKept.of_stores finish code fun w hw ne store => (none w hw ne store).elim).growth side
        baseT (List.mem_append_left _ lo) (List.mem_append_left _ hi)
    · exact feeGrowthInsideAt_of_modifyLiquidity r side step before after
        (fun x hx => List.mem_append_left _ hx) base lo hi loBefore hiBefore loAfter hiAfter
  · exact (RangeReadsKept.of_poolStores apart finish code baseT same typed).growth side
      (List.mem_append_left _ lo) (List.mem_append_left _ hi)

end Blanc.V4.Proof
