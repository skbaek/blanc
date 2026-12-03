import Blanc.Uniswap.V4.Proof.GrowthFramePool

/-!
# Every `swap` store writes a slot of its own pool or an accrued fee word

The typed twin of `swap_segment_storeOrigin`: every `SSTORE` of a finished PoolManager `swap`
frame writes a `Blanc.V4.Proof.PoolStoreSlot` of the frame's own pool, against the byte strings
hashed before it. Each accepted `okS` key pattern of the kernel-checked swap annotation, with the
pool id `keccakBytes (frameKey F).idPre` as its base, is a word of the pool's base record
(`.base`), a word of a tick record (`.lane 4`), or an accrued protocol fee word (`.fees`).

* `swap_spine_slots`, `swap_segment_slots`: the spine-wide and segment-wide attribution for any
  slot predicate that every accepted key meets and that grows with the hashed strings.
* `swap_segment_poolStoreSlot`: the `PoolStoreSlot` instance.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.Keys SwapKeys Blanc.Chain

/-- The `swap` store obligation for a slot predicate over the hashed strings. -/
def swapSlotOb (P : List Bytes → Nat → Prop) : NodeOb where
  sstore H w := P H (SStoreKey w).toNat

/-- Per-node store keys accepted by `okS` meet any slot predicate every accepted key meets. -/
theorem histOk_of_slotKeys {P : List Bytes → Nat → Prop} {idPre : Bytes}
    (conv : ∀ {H : List Bytes} {v : SVal} {w : U256}, idPre ∈ H → okS v = true →
      v.Matches (keccakBytes idPre) H w → P H w.toNat) :
    ∀ {H : List Bytes} {l : List Frame.Run.Node},
      idPre ∈ H →
      (∀ Q w L, l = Q ++ w :: L →
        KeyOk (keccakBytes idPre) (H ++ Q.flatMap nodePre) okS okT w) →
      HistOk (swapSlotOb P) H l
  | _, [], _, _ => trivial
  | H, w :: ws, hid, h => by
    refine ⟨⟨fun hs => ?_, fun _ => trivial, fun _ => trivial, fun _ => trivial⟩,
      histOk_of_slotKeys conv (H := H ++ nodeHash w) (l := ws)
        (List.mem_append_left _ hid) (fun Q x L hx => ?_)⟩
    · have hkw := h [] w ws rfl
      rw [List.flatMap_nil, List.append_nil] at hkw
      obtain ⟨v, hv, hm⟩ := hkw.1 hs.1
      exact conv hid hv hm
    · have hkw := h (w :: Q) x L (by rw [hx]; rfl)
      rwa [List.flatMap_cons, nodePre_eq_hashedAt, ← List.append_assoc] at hkw

/-- **Every `SSTORE` on any stopping PoolManager `swap` frame** meets a slot predicate that every
accepted key pattern meets under the frame's pool id. -/
theorem swap_spine_slots {P : List Bytes → Nat → Prop} {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (hst0 : r.state.stack = [])
    (hsel : calldataWord r.context.calldata 0 >>> 0xe0 = Nat.toU256 0xf3cd914c)
    (conv : ∀ {H : List Bytes} {v : SVal} {w : U256}, (V4.calldataKey r.context.calldata 0).idPre ∈ H →
      okS v = true → v.Matches (keccakBytes (V4.calldataKey r.context.calldata 0).idPre) H w → P H w.toNat)
    (t : Frame.Run r (.exit (.ok ex))) :
    SpineHist (swapSlotOb P) [] ⟨r, .ok ex, t⟩ := by
  obtain ⟨f, hf, hsp⟩ := lift_sound_spine cert_check (cert_law _) hcode hpc hstops t
  have hprog0 : cert.prog[0]? = some t_0000_c0 := rfl
  rw [hprog0] at hf
  obtain ⟨rfl⟩ := Option.some.inj hf
  refine (c0_swap_dispatchH hsp rfl hst0 (Memory.byteEq_refl _) hsel
    (fun nd' _ _ mem hs' hc' hst' hm' hfmp => ?_)).spineHist
  refine c236_to_swapTail hs' hc' hst' hm' hfmp
    fun nx H' w1 w2 w3 w4 w5 w6 rest' hs_tail hc_tail hst_tail hmem_id => ?_
  have hk := swapTail_storeKeysOk (H := H') hs_tail hst_tail (fun _ h => by cases h)
  exact ⟨H', fun _ => histOk_of_slotKeys conv hmem_id hk, fun _ h => by cases h⟩

private theorem mem_spine_of_segNodes {n m w : Frame.Run.Node} (hw : w ∈ V4.Proof.segNodes n m) :
    w ∈ Frame.Run.spine n.run :=
  List.mem_of_mem_take hw

/-- **Every `SSTORE` on a segment of a finished `swap` frame** meets a monotone slot predicate
that every accepted key pattern meets, against the strings hashed before the segment and in it. -/
theorem swap_segment_slots {P : List Bytes → Nat → Prop} {F n m : Frame.Run.Node}
    (mono : ∀ {H H' : List Bytes} {k : Nat}, (∀ x ∈ H, x ∈ H') → P H k → P H' k)
    (conv : ∀ {H : List Bytes} {v : SVal} {w : U256}, (V4.Proof.frameKey F).idPre ∈ H →
      okS v = true → v.Matches (keccakBytes (V4.Proof.frameKey F).idPre) H w → P H w.toNat)
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : Blanc.Chain.calldataSelector F.start.context.calldata = V4.selSwap)
    (hn : n ∈ Frame.Run.spine F.run) {S : List Bytes}
    (hS : ∀ P, Frame.Run.spine F.run = P ++ Frame.Run.spine n.run →
      ∀ x ∈ P.filterMap (fun y => hashedAt? (bare y)), x ∈ S) :
    ∀ w ∈ V4.Proof.segNodes n m, IsSStoreNode w → P (S ++ V4.Proof.segPreN n m) (SStoreKey w).toNat := by
  rcases F with ⟨r, out, t⟩
  rcases out with _ | ⟨o, s⟩ | _ | _ <;> simp only [Frame.rawFinished, Bool.false_eq_true] at hfin
  have hsel' := calldataWord_shr_of_selector (hsel.trans selSwap_eq) (by decide)
  have hh := swap_spine_slots (P := P) (hF.code.trans code_eq_managerCode.symm) hF.entered.pc
    (show Stops (.finished o s) from trivial) hF.entered.stack hsel' conv t
  obtain ⟨Pn, hPn⟩ := spine_split_of_mem hn
  intro w hw hss
  have hmem_w : w ∈ Frame.Run.spine t := by
    change Frame.Run.spine t = Pn ++ Frame.Run.spine n.run at hPn
    rw [hPn]
    exact List.mem_append_right _ (mem_spine_of_segNodes hw)
  obtain ⟨j, hj, hAt⟩ := hh.mem hmem_w
  have ho := hAt.1 hss
  rw [List.nil_append] at ho
  obtain ⟨Q, R, hQ⟩ := List.append_of_mem hw
  have hseg : V4.Proof.segNodes n m = (Frame.Run.spine n.run).take
      ((Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1) := rfl
  have hsp : Frame.Run.spine t = (Pn ++ Q) ++ w :: (R ++ (Frame.Run.spine n.run).drop
      ((Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1)) := by
    have h := List.take_append_drop
      ((Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1) (Frame.Run.spine n.run)
    rw [← hseg, hQ] at h
    change Frame.Run.spine t = Pn ++ Frame.Run.spine n.run at hPn
    rw [hPn]
    conv_lhs => rw [← h]
    simp only [List.append_assoc, List.cons_append]
  have hidx : (Frame.Run.spine t)[(Pn ++ Q).length]? = some w := by
    rw [hsp, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  have huniq : (Frame.Run.spine t).take j = Pn ++ Q := by
    rw [Blanc.Chain.spine_index_unique t hj hidx, hsp, List.take_left]
  refine mono (fun x hx => ?_) ho
  rw [huniq, List.filterMap_append, List.mem_append] at hx
  rcases hx with hx | hx
  · exact List.mem_append_left _ (hS Pn hPn x hx)
  · refine List.mem_append_right _ ?_
    obtain ⟨y, hy, hxy⟩ := List.mem_filterMap.mp hx
    exact List.mem_filterMap.mpr ⟨y, by rw [hQ]; exact List.mem_append_left _ hy, hxy⟩

/-! ### The accepted keys are slots of the frame's pool -/

private theorem toU256_zero : Nat.toU256 0 = (0 : U256) := rfl

private theorem poolBytes (idPre : Bytes) :
    (keccakBytes idPre).toBytes ++ (Nat.toU256 6).toBytes = V4.Proof.poolPreOfId idPre := by
  unfold V4.Proof.poolPreOfId mapPre
  rw [show wordOf 6 = (Nat.toU256 6).toBytes from rfl,
    show keccakN idPre = (keccakBytes idPre).toNat from rfl, wordOf_toNat]

private theorem poolWordSlot (idPre : Bytes) (off : Nat) (hoff : off < 2 ^ 256) :
    (keccakTwoWords (keccakBytes idPre) (Nat.toU256 6) + Nat.toU256 off).toNat =
      hashSlot (V4.Proof.poolPreOfId idPre) off := by
  rw [← poolBytes]
  exact (hashSlot_mapPre (keccakBytes idPre) (Nat.toU256 6) off hoff).symm

/-- A swap store has a hashed preimage and offset, and at offset zero belongs to the
pool base record or an accrued protocol fee record. -/
private def SwapStoreWord (H : List Bytes) (k : V4.PoolKey) (slot : Nat) : Prop :=
  ∃ pre ∈ H, ∃ offset < 8, slot = hashSlot pre offset ∧
    (pre = V4.poolPre k ∨ (∃ c, pre = V4.feesPre c) ∨ offset ≠ 0)

private theorem pool_slot {k : V4.PoolKey} {H : List Bytes} {off : Nat} (hoff : off < 8)
    (hmem : (keccakBytes k.idPre + Nat.toU256 0).toBytes ++ (Nat.toU256 6).toBytes ∈ H) :
    let slot := (keccakTwoWords (keccakBytes k.idPre + Nat.toU256 0) (Nat.toU256 6) + Nat.toU256 off).toNat
    V4.Proof.PoolStoreSlot H k slot ∧ SwapStoreWord H k slot := by
  dsimp only
  rw [toU256_zero, U256.add_zero] at hmem ⊢
  rw [poolBytes] at hmem
  rw [poolWordSlot _ off (Nat.lt_trans hoff (by decide))]
  exact ⟨.base off hoff hmem, ⟨V4.poolPre k, hmem, off, hoff, rfl, Or.inl rfl⟩⟩

private theorem tick_slot {k : V4.PoolKey} {H : List Bytes} {x : U256} {off : Nat} (hoff : off < 8)
    (nonzero : off ≠ 0)
    (hpmem : (keccakBytes k.idPre + Nat.toU256 0).toBytes ++ (Nat.toU256 6).toBytes ∈ H)
    (hmem : x.toBytes ++ (keccakTwoWords (keccakBytes k.idPre + Nat.toU256 0) (Nat.toU256 6) +
      Nat.toU256 4).toBytes ∈ H) :
    let slot := (keccakTwoWords x
      (keccakTwoWords (keccakBytes k.idPre + Nat.toU256 0) (Nat.toU256 6) + Nat.toU256 4) + Nat.toU256 off).toNat
    V4.Proof.PoolStoreSlot H k slot ∧ SwapStoreWord H k slot := by
  dsimp only
  rw [toU256_zero, U256.add_zero] at hpmem hmem ⊢
  rw [poolBytes] at hpmem
  have hy : (keccakTwoWords (keccakBytes k.idPre) (Nat.toU256 6) + Nat.toU256 4).toNat =
      hashSlot (V4.poolPre k) 4 := poolWordSlot _ 4 (by decide)
  have hpre : mapPre x.toBytes (hashSlot (V4.poolPre k) 4) ∈ H := by
    rw [mapPre, ← hy, wordOf_toNat]
    exact hmem
  have key : (keccakTwoWords x (keccakTwoWords (keccakBytes k.idPre) (Nat.toU256 6) + Nat.toU256 4) +
      Nat.toU256 off).toNat = hashSlot (mapPre x.toBytes (hashSlot (V4.poolPre k) 4)) off := by
    rw [← hy]
    exact (hashSlot_mapPre x _ off (Nat.lt_trans hoff (by decide))).symm
  rw [key]
  exact ⟨.lane 4 (by decide) (by decide) x.toBytes (U256.length_toBytes _) hpmem hpre off hoff,
    ⟨_, hpre, off, hoff, rfl, Or.inr (Or.inr nonzero)⟩⟩

private theorem mask_eq : Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff = mask160 := by decide

private theorem fee_slot {k : V4.PoolKey} {H : List Bytes} {u : U256}
    (hmem : (u &&& Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff &&&
      Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff).toBytes ++ (Nat.toU256 1).toBytes ∈ H) :
    let slot := (keccakTwoWords (u &&& Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff &&&
      Nat.toU256 0xffffffffffffffffffffffffffffffffffffffff) (Nat.toU256 1) + Nat.toU256 0).toNat
    V4.Proof.PoolStoreSlot H k slot ∧ SwapStoreWord H k slot := by
  dsimp only
  rw [mask_eq] at hmem ⊢
  have hc := (mask160_and_toAddress_toU256 (u &&& mask160)).symm
  generalize (u &&& mask160).toAddress = c at hc
  rw [← hc] at hmem ⊢
  have hpre : V4.feesPre c ∈ H := hmem
  have key : (keccakTwoWords c.toU256 (Nat.toU256 1) + Nat.toU256 0).toNat = hashSlot (V4.feesPre c) 0 :=
    (hashSlot_mapPre c.toU256 (Nat.toU256 1) 0 (by decide)).symm
  rw [key]
  exact ⟨.fees c hpre, ⟨V4.feesPre c, hpre, 0, by decide, rfl, Or.inr (Or.inl ⟨c, rfl⟩)⟩⟩

/-- Every accepted `okS` key under the base `keccakBytes k.idPre` is a slot of the pool `k` or an
accrued fee word, against the strings it matches. -/
private theorem okS_swapStoreWord {k : V4.PoolKey} {w : U256} {H : List Bytes} {v : SVal}
    (hv : okS v = true) (hm : v.Matches (keccakBytes k.idPre) H w) :
    V4.Proof.PoolStoreSlot H k w.toNat ∧ SwapStoreWord H k w.toNat := by
  simp only [okS, okSList, List.contains_cons, List.contains_nil, Bool.or_false,
    Bool.or_eq_true, beq_iff_eq] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [SVal.Matches] at hm
  · obtain ⟨x, y, ⟨z, ⟨u, -, rfl⟩, rfl⟩, rfl, hmem, rfl⟩ := hm
    exact fee_slot hmem
  · obtain ⟨x, y, rfl, rfl, hmem, rfl⟩ := hm
    exact pool_slot (by decide) hmem
  · obtain ⟨x, y, rfl, rfl, hmem, rfl⟩ := hm
    exact pool_slot (by decide) hmem
  · obtain ⟨x, y, rfl, rfl, hmem, rfl⟩ := hm
    exact pool_slot (by decide) hmem
  · obtain ⟨x, y, rfl, rfl, hmem, rfl⟩ := hm
    exact pool_slot (by decide) hmem
  · obtain ⟨x, y, -, ⟨p, q, rfl, rfl, hpmem, rfl⟩, hmem, rfl⟩ := hm
    exact tick_slot (by decide) (by decide) hpmem hmem
  · obtain ⟨x, y, -, ⟨p, q, rfl, rfl, hpmem, rfl⟩, hmem, rfl⟩ := hm
    exact tick_slot (by decide) (by decide) hpmem hmem

/-- Every accepted `okS` key is a slot of the pool or an accrued fee record. -/
theorem okS_poolStoreSlot {k : V4.PoolKey} {w : U256} {H : List Bytes} {v : SVal}
    (hv : okS v = true) (hm : v.Matches (keccakBytes k.idPre) H w) :
    V4.Proof.PoolStoreSlot H k w.toNat := (okS_swapStoreWord hv hm).1

/-- A pool store slot stays one when more strings are hashed. -/
theorem PoolStoreSlot.mono {T T' : List Bytes} {k : V4.PoolKey} {s : Nat} (sub : ∀ x ∈ T, x ∈ T')
    (h : V4.Proof.PoolStoreSlot T k s) : V4.Proof.PoolStoreSlot T' k s := by
  cases h with
  | base j offset seen => exact .base j offset (sub _ seen)
  | lane lane lower upper idx width base seen j offset =>
    exact .lane lane lower upper idx width (sub _ base) (sub _ seen) j offset
  | fees c seen => exact .fees c (sub _ seen)

/-- **Every `SSTORE` on a segment of a finished `swap` frame writes a slot of the frame's pool or
an accrued fee word**, against the strings hashed before the segment and in it. -/
theorem swap_segment_poolStoreSlot {F n m : Frame.Run.Node}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : Blanc.Chain.calldataSelector F.start.context.calldata = V4.selSwap)
    (hn : n ∈ Frame.Run.spine F.run) {S : List Bytes} (hS : V4.Proof.PriorFrameHashes F n S) :
    ∀ w ∈ V4.Proof.segNodes n m, IsSStoreNode w →
      V4.Proof.PoolStoreSlot (S ++ V4.Proof.segPreN n m) (V4.Proof.frameKey F) (SStoreKey w).toNat :=
  swap_segment_slots (P := fun H k => V4.Proof.PoolStoreSlot H (V4.Proof.frameKey F) k)
    (fun sub h => PoolStoreSlot.mono sub h) (fun _ hv hm => okS_poolStoreSlot hv hm) hF hfin hsel hn hS

private theorem SwapStoreWord.avoids_tickGross {H T : List Bytes} {owner key : V4.PoolKey}
    {tick : Int} {slot : Nat} (store : SwapStoreWord H owner slot)
    (apart : V4.Proof.PreApart T) (included : ∀ b ∈ H, b ∈ T)
    (pool : V4.poolPre key ∈ T) (listed : V4.tickPre key tick ∈ T) :
    slot ≠ hashSlot (V4.tickPre key tick) 0 := by
  intro sameSlot
  obtain ⟨pre, member, offset, small, stored, role⟩ := store
  obtain ⟨samePre, sameOffset⟩ := apart.1 _ (included pre member) _ listed offset
    (V4.Proof.mem_slotOffsets small) 0 (V4.Proof.mem_slotOffsets (by decide)) (stored.symm.trans sameSlot)
  rcases role with base | ⟨c, fee⟩ | nonzero
  · have preimage := samePre.symm.trans base
    unfold V4.tickPre V4.poolPre at preimage
    rw [V4.Proof.poolBase_add] at preimage
    have word := V4.Proof.mapPre_base_eq (U256.length_toBytes _) (U256.length_toBytes _)
      (V4.Proof.hashSlot_lt _ _) (by decide) preimage
    exact apart.2 _ pool 4 (V4.Proof.mem_slotOffsets (by decide)) 6 (by decide) word
  · have preimage := samePre.symm.trans fee
    unfold V4.tickPre V4.feesPre at preimage
    rw [V4.Proof.poolBase_add] at preimage
    have word := V4.Proof.mapPre_base_eq (U256.length_toBytes _) (U256.length_toBytes _)
      (V4.Proof.hashSlot_lt _ _) (by decide) preimage
    exact apart.2 _ pool 4 (V4.Proof.mem_slotOffsets (by decide)) 1 (by decide) word
  · exact nonzero sameOffset

/-- An accepted swap or donation store key misses every tracked tick's packed gross/net word. -/
theorem okS_avoids_tickGross {H T : List Bytes} {owner key : V4.PoolKey} {w : U256} {v : SVal}
    (accepted : okS v = true) (matched : v.Matches (keccakBytes owner.idPre) H w)
    (apart : V4.Proof.PreApart T) (included : ∀ b ∈ H, b ∈ T)
    {tick : Int} (pool : V4.poolPre key ∈ T) (listed : V4.tickPre key tick ∈ T) :
    w.toNat ≠ hashSlot (V4.tickPre key tick) 0 :=
  (okS_swapStoreWord accepted matched).2.avoids_tickGross apart included pool listed

/-- Separated swap stores miss the packed gross/net word of any tracked tick. -/
theorem swap_segment_avoids_tickGross {F n m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (selector : calldataSelector F.start.context.calldata = V4.selSwap)
    (start : n ∈ Frame.Run.spine F.run) {S T : List Bytes} (prior : V4.Proof.PriorFrameHashes F n S)
    (apart : V4.Proof.PreApart T) (included : ∀ b ∈ S ++ V4.Proof.segPreN n m, b ∈ T)
    {key : V4.PoolKey} {tick : Int} (pool : V4.poolPre key ∈ T) (listed : V4.tickPre key tick ∈ T) :
    ∀ w ∈ V4.Proof.segNodes n m, IsSStoreNode w →
      (SStoreKey w).toNat ≠ hashSlot (V4.tickPre key tick) 0 := by
  have slots := swap_segment_slots (m := m) (P := fun H slot => SwapStoreWord H (V4.Proof.frameKey F) slot)
    (fun sub ⟨pre, member, offset, small, stored, role⟩ =>
      ⟨pre, sub pre member, offset, small, stored, role⟩) (fun _ hv hm => (okS_swapStoreWord hv hm).2)
    frame finished selector start prior
  intro w inSegment isStore
  exact (slots w inSegment isStore).avoids_tickGross apart included pool listed

end Blanc.Lift.UniswapV4.PoolManager
