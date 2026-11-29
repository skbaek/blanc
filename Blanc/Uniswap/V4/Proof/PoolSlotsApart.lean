import Blanc.Uniswap.V4.Proof.DeltaPosting

/-!
# Separation of the manager's record preimages

The segment rules that move a pool's record (`donate`, `swap`) show that every other masked word of
the book is unchanged. Under `PreApart` that is a statement about preimages: a word whose preimage
is not one of the written records is not written. This module holds what those proofs share:

* the inequalities between the layout's preimages (a pool's base, its tick, bitmap and position
  lanes), and `viewOn_congr`;
* the second word of each record preimage, its mapping's base slot (`preBase_*`), from which two
  preimages of different mappings are told apart;
* `sload_kept_of_unwritten`: a record word of a listed preimage outside a written set is kept;
* `poolStoreOn_eq_of_kept`: a pool whose listed words are kept has the same masked store.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-! ## Preimage inequalities -/

/-- A pool key is determined by the bytes its id hashes. -/
theorem poolKey_idPre_inj {k₁ k₂ : PoolKey} (h : k₁.idPre = k₂.idPre) : k₁ = k₂ := by
  rw [← (keyOfPre_holds k₁).2, ← (keyOfPre_holds k₂).2, h]

/-- A mapping preimage based at a hashed record word is not one based at the pools mapping. -/
theorem mapPre_base_ne_six_of_hash {P : List Bytes} (apart : PreApart P)
    {x : Bytes} (hx : x ∈ P) (offset : Nat) (ho : offset ∈ slotOffsets)
    {k k0 : Bytes} (hk : k.length = 32) (hk0 : k0.length = 32) :
    mapPre k (hashSlot x offset) ≠ mapPre k0 6 := by
  intro heq
  have hb := mapPre_base_eq hk hk0 (hashSlot_lt x offset) (by decide) heq
  exact apart.2 x hx offset ho 6 (by decide) hb

/-- A mapping preimage based at a plain slot below the pools mapping is not one based at it. -/
theorem mapPre_base_ne_six_of_plain {k k0 : Bytes} (hk : k.length = 32) (hk0 : k0.length = 32)
    {b : Nat} (hb : b < 6) :
    mapPre k b ≠ mapPre k0 6 := by
  intro heq
  have h := mapPre_base_eq hk hk0 (lt_trans hb (by decide)) (by decide) heq
  omega

/-- Two touched pools with different keys have different base preimages. -/
theorem poolPre_ne_of_ne {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {key k' : PoolKey} (hkey : key.idPre ∈ T) (hk' : k'.idPre ∈ T) (hne : k' ≠ key) :
    poolPre k' ≠ poolPre key := by
  intro heq
  have hwa := congrArg (wordAt · 0) heq
  unfold poolPre mapPre wordOf PoolKey.id keccakN at hwa
  rw [wordAt_toBytes_append, wordAt_toBytes_append] at hwa
  rw [U256.toNat_toU256_of_lt (U256.toNat_lt k'.idPre.keccak),
    U256.toNat_toU256_of_lt (U256.toNat_lt key.idPre.keccak)] at hwa
  have hid : hashSlot k'.idPre 0 = hashSlot key.idPre 0 := by
    unfold hashSlot keccakN
    rw [Nat.add_zero, Nat.add_zero, hwa]
  have hpre := (apart.1 k'.idPre (List.mem_append_left _ hk') key.idPre (List.mem_append_left _ hkey)
    0 (mem_slotOffsets (by decide)) 0 (mem_slotOffsets (by decide)) hid).1
  exact hne (poolKey_idPre_inj hpre)

/-- A preimage in one of a pool's lanes is no pool's base preimage. -/
theorem poolLanePre_ne_poolPre {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {k' key : PoolKey} (hk' : poolPre k' ∈ T) (h_word : Bytes) (hlen : h_word.length = 32)
    (lane : Nat) (hlane : lane ∈ slotOffsets) :
    mapPre h_word (hashSlot (poolPre k') lane) ≠ poolPre key := by
  unfold poolPre
  exact mapPre_base_ne_six_of_hash apart (List.mem_append_left _ hk') lane hlane hlen (U256.length_toBytes _)

/-- A bitmap word's preimage is no pool's base preimage. -/
theorem bitmapPre_ne_poolPre {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {k' key : PoolKey} (hk' : poolPre k' ∈ T) (pos : Int) :
    bitmapPre k' pos ≠ poolPre key := by
  unfold bitmapPre
  rw [poolBase_add]
  exact poolLanePre_ne_poolPre apart hk' (intWord pos) (U256.length_toBytes _) 5 (mem_slotOffsets (by decide))

/-- A tick record's preimage is no pool's base preimage. -/
theorem tickPre_ne_poolPre {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {k' key : PoolKey} (hk' : poolPre k' ∈ T) (t : Int) :
    tickPre k' t ≠ poolPre key := by
  unfold tickPre
  rw [poolBase_add]
  exact poolLanePre_ne_poolPre apart hk' (intWord t) (U256.length_toBytes _) 4 (mem_slotOffsets (by decide))

/-- A position record's preimage is no pool's base preimage. -/
theorem positionPre_ne_poolPre {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {pos : Pos} {key : PoolKey} (hk' : poolPre pos.key ∈ T) :
    positionPre pos ≠ poolPre key := by
  unfold positionPre
  rw [poolBase_add]
  exact poolLanePre_ne_poolPre apart hk' (wordOf pos.key32) (U256.length_toBytes _) 6 (mem_slotOffsets (by decide))

/-- Two worlds give a pool the same masked view when they agree on its listed words. -/
theorem viewOn_congr {S : List Bytes} {w1 w2 : World} {k : PoolKey}
    (hs0 : poolPre k ∈ S → slot0 w1 k = slot0 w2 k)
    (hfg0 : poolPre k ∈ S → feeGrowthGlobal w1 k 0 = feeGrowthGlobal w2 k 0)
    (hfg1 : poolPre k ∈ S → feeGrowthGlobal w1 k 1 = feeGrowthGlobal w2 k 1)
    (hliq : poolPre k ∈ S → liquidity w1 k = liquidity w2 k)
    (hbm : ∀ pos, bitmapPre k pos ∈ S → bitmapWord w1 k pos = bitmapWord w2 k pos)
    (htk : ∀ t, tickPre k t ∈ S → tickInfo w1 k t = tickInfo w2 k t) :
    viewOn S w1 k = viewOn S w2 k := by
  unfold viewOn
  have h1 : (if poolPre k ∈ S then sqrtPrice w1 k else 0) =
      if poolPre k ∈ S then sqrtPrice w2 k else 0 := by
    by_cases hp : poolPre k ∈ S
    · simp only [ite_eq_left hp, sqrtPrice, hs0 hp]
    · simp only [ite_eq_right hp]
  have h2 : (if poolPre k ∈ S then tick w1 k else 0) =
      if poolPre k ∈ S then tick w2 k else 0 := by
    by_cases hp : poolPre k ∈ S
    · simp only [ite_eq_left hp, tick, hs0 hp]
    · simp only [ite_eq_right hp]
  have h3 : (if poolPre k ∈ S then protocolFee w1 k else 0) =
      if poolPre k ∈ S then protocolFee w2 k else 0 := by
    by_cases hp : poolPre k ∈ S
    · simp only [ite_eq_left hp, protocolFee, hs0 hp]
    · simp only [ite_eq_right hp]
  have h4 : (if poolPre k ∈ S then lpFee w1 k else 0) =
      if poolPre k ∈ S then lpFee w2 k else 0 := by
    by_cases hp : poolPre k ∈ S
    · simp only [ite_eq_left hp, lpFee, hs0 hp]
    · simp only [ite_eq_right hp]
  have h5 : (if poolPre k ∈ S then liquidity w1 k else 0) =
      if poolPre k ∈ S then liquidity w2 k else 0 := by
    by_cases hp : poolPre k ∈ S
    · simp only [ite_eq_left hp, hliq hp]
    · simp only [ite_eq_right hp]
  have h6 : (if poolPre k ∈ S then feeGrowthGlobal w1 k 0 else 0) =
      if poolPre k ∈ S then feeGrowthGlobal w2 k 0 else 0 := by
    by_cases hp : poolPre k ∈ S
    · simp only [ite_eq_left hp, hfg0 hp]
    · simp only [ite_eq_right hp]
  have h7 : (if poolPre k ∈ S then feeGrowthGlobal w1 k 1 else 0) =
      if poolPre k ∈ S then feeGrowthGlobal w2 k 1 else 0 := by
    by_cases hp : poolPre k ∈ S
    · simp only [ite_eq_left hp, hfg1 hp]
    · simp only [ite_eq_right hp]
  have h8 : (fun pos => if bitmapPre k pos ∈ S then bitmapWord w1 k pos else 0) =
      (fun pos => if bitmapPre k pos ∈ S then bitmapWord w2 k pos else 0) := by
    funext pos
    by_cases hp : bitmapPre k pos ∈ S
    · simp only [ite_eq_left hp, hbm pos hp]
    · simp only [ite_eq_right hp]
  have h9 : (fun t => if tickPre k t ∈ S then tickInfo w1 k t else ⟨0, 0, 0, 0⟩) =
      (fun t => if tickPre k t ∈ S then tickInfo w2 k t else ⟨0, 0, 0, 0⟩) := by
    funext t
    by_cases hp : tickPre k t ∈ S
    · simp only [ite_eq_left hp, htk t hp]
    · simp only [ite_eq_right hp]
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9]
/-! ## The base slot of a record preimage -/

/-- The second word of a mapping preimage with a 32-byte key is the mapping's base slot. -/
theorem wordAt_mapPre_one {k : Bytes} (hk : k.length = 32) {b : Nat} (hb : b < 2 ^ 256) :
    wordAt (mapPre k b) 1 = b := by
  unfold mapPre wordOf
  rw [wordAt_append_succ hk _ 0, ← List.append_nil (Nat.toU256 b).toBytes, wordAt_toBytes_append,
    U256.toNat_toU256_of_lt hb]

theorem preBase_poolPre (key : PoolKey) : wordAt (poolPre key) 1 = 6 :=
  wordAt_mapPre_one (U256.length_toBytes _) (by decide)

theorem preBase_feesPre (c : Address) : wordAt (feesPre c) 1 = 1 :=
  wordAt_mapPre_one (U256.length_toBytes _) (by decide)

theorem preBase_tickPre (key : PoolKey) (t : Int) : wordAt (tickPre key t) 1 = hashSlot (poolPre key) 4 := by
  unfold tickPre
  rw [poolBase_add]
  exact wordAt_mapPre_one (U256.length_toBytes _) (hashSlot_lt _ _)

theorem preBase_bitmapPre (key : PoolKey) (pos : Int) :
    wordAt (bitmapPre key pos) 1 = hashSlot (poolPre key) 5 := by
  unfold bitmapPre
  rw [poolBase_add]
  exact wordAt_mapPre_one (U256.length_toBytes _) (hashSlot_lt _ _)

theorem preBase_positionPre (p : Pos) : wordAt (positionPre p) 1 = hashSlot (poolPre p.key) 6 := by
  unfold positionPre
  rw [poolBase_add]
  exact wordAt_mapPre_one (U256.length_toBytes _) (hashSlot_lt _ _)

theorem preBase_claimOuterPre (h c : Address) :
    wordAt (claimOuterPre h c) 1 = hashSlot (claimInnerPre h) 0 := by
  unfold claimOuterPre
  rw [← hashSlot_zero_eq_keccakN]
  exact wordAt_mapPre_one (U256.length_toBytes _) (hashSlot_lt _ _)

/-- Fee preimages of different currencies differ. -/
theorem feesPre_inj {c d : Address} (h : feesPre c = feesPre d) : c = d := by
  have hw : wordAddr (wordAt (feesPre c) 0) = wordAddr (wordAt (feesPre d) 0) := by rw [h]
  exact (wordAddr_word0 c (wordOf 1)).symm.trans (hw.trans (wordAddr_word0 d (wordOf 1)))

/-! ## Words outside a set of written records -/

/-- **A listed record outside the written set keeps its words.** If every manager word that is not
a record word of a written preimage is kept, and the written preimages are listed, then under
separation every record word of a listed preimage that is not written is kept. -/
theorem sload_kept_of_unwritten {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {written : Bytes → Prop} (listed : ∀ x, written x → x ∈ T) {W W' : World}
    (kept : ∀ k < 2 ^ 256, (∀ x, written x → ∀ j ∈ slotOffsets, k ≠ hashSlot x j) →
      sload manager W' k = sload manager W k)
    {y : Bytes} (hy : y ∈ T) (un : ¬ written y) {j : Nat} (hj : j ∈ slotOffsets) :
    sload manager W' (hashSlot y j) = sload manager W (hashSlot y j) :=
  kept _ (hashSlot_lt _ _) fun x wx _ hi =>
    hashSlot_ne_of_preApart apart (List.mem_append_left _ hy) (List.mem_append_left _ (listed x wx)) hj hi
      (Or.inl fun eq => un (eq ▸ wx))

/-- **A pool whose listed words are kept has the same masked store.** -/
theorem poolStoreOn_eq_of_kept {T : List Bytes} {W W' : World} {k : PoolKey}
    (base : poolPre k ∈ T → ∀ j < 8, sload manager W' (hashSlot (poolPre k) j) = sload manager W (hashSlot (poolPre k) j))
    (ticks : ∀ t, tickPre k t ∈ T → ∀ j < 8,
      sload manager W' (hashSlot (tickPre k t) j) = sload manager W (hashSlot (tickPre k t) j))
    (bitmap : ∀ pos, bitmapPre k pos ∈ T →
      sload manager W' (hashSlot (bitmapPre k pos) 0) = sload manager W (hashSlot (bitmapPre k pos) 0))
    (positions : ∀ p, positionPre (posOf k p) ∈ T → ∀ j < 8,
      sload manager W' (hashSlot (positionPre (posOf k p)) j) = sload manager W (hashSlot (positionPre (posOf k p)) j)) :
    poolStoreOn T W' k = poolStoreOn T W k := by
  have view : viewOn T W' k = viewOn T W k := by
    refine viewOn_congr (fun m => ?_) (fun m => ?_) (fun m => ?_) (fun m => ?_) bitmap (fun t m => ?_)
    · exact base m 0 (by decide)
    · unfold feeGrowthGlobal
      rw [Nat.add_assoc, show (1 : Nat) + (0 : Fin 2).val = 1 from rfl, poolBase_add]
      exact base m 1 (by decide)
    · unfold feeGrowthGlobal
      rw [Nat.add_assoc, show (1 : Nat) + (1 : Fin 2).val = 2 from rfl, poolBase_add]
      exact base m 2 (by decide)
    · unfold liquidity
      rw [poolBase_add, base m 3 (by decide)]
    · unfold tickInfo
      rw [ticks t m 0 (by decide), ticks t m 1 (by decide), ticks t m 2 (by decide)]
  unfold poolStoreOn
  rw [view]
  refine congrArg (Blanc.CL.Model.Store.mk _) (funext fun p => ?_)
  by_cases m : positionPre (posOf k p) ∈ T ∧ (posOf k p).keyPre ∈ T
  · rw [ite_eq_left m, ite_eq_left m]
    unfold positionLiquidity positionLast
    rw [positions p m.1 0 (by decide), show (1 : Nat) + (0 : Fin 2).val = 1 from rfl,
      show (1 : Nat) + (1 : Fin 2).val = 2 from rfl, positions p m.1 1 (by decide), positions p m.1 2 (by decide)]
  · rw [ite_eq_right m, ite_eq_right m]

/-! ## Position keys -/

/-- A word below `2 ^ (8 * (32 - n))` is determined by its last `32 - n` bytes. -/
theorem U256.eq_of_toBytes_drop {x y : U256} {n : Nat} (hx : x.toNat < 2 ^ (8 * (32 - n)))
    (hy : y.toNat < 2 ^ (8 * (32 - n))) (h : x.toBytes.drop n = y.toBytes.drop n) : x = y := by
  rw [← U256.toU256_toBytes x, ← U256.toU256_toBytes y]
  congr 1
  apply List.ext_getElem (by simp only [U256.length_toBytes])
  intro i h1 h2
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2]
  rw [U256.length_toBytes] at h1
  by_cases hi : n ≤ i
  · have e := congrArg (fun l => l.getD (i - n) 0) h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_sub_cancel' hi] at e
    simpa only [List.getD_eq_getElem?_getD] using e
  · rw [← UInt8.toNat_inj, U256.toNat_getD_toBytes, U256.toNat_getD_toBytes, ite_eq_left h1, ite_eq_left h1,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have le : 2 ^ (8 * (32 - n)) ≤ 2 ^ (248 - 8 * i) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]

/-- A number below `2 ^ 160` read as a word and then an address is the number read as an
address. -/
theorem toU256_toAddress_eq (n : Nat) : n.toU256.toAddress = n.toAddress := by
  unfold Nat.toU256 U256.toAddress Nat.toAddress
  congr 1
  apply UInt32.toNat_inj.mp
  simp only [Nat.toU128, UInt64.toNat_toUInt32, UInt32.toNat_ofNat', Nat.toUInt64, Nat.toUInt32,
    UInt64.toNat_ofNat']
  omega

/-- The owner word of a model key reads back as the key's owner. -/
theorem owner_toAddress_inj {o o' : Nat} (ho : o < 2 ^ 160) (ho' : o' < 2 ^ 160)
    (h : o.toU256.toAddress = o'.toU256.toAddress) : o = o' := by
  have e := congrArg Address.toNat h
  rw [toU256_toAddress_eq, toU256_toAddress_eq, Nat.toNat_toAddress, Nat.toNat_toAddress] at e
  unfold Nat.lowBits at e
  rwa [Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt ho'] at e

/-- **A model key is determined by its packed position key** (`Pos.keyPre`, the 58 bytes
`Position.calculatePositionKey` hashes): every field of `V4KeyW` is in the width the packing keeps. -/
theorem posOf_keyPre_inj {key : PoolKey} {k k' : Blanc.CL.Model.V4KeyW}
    (h : (posOf key k).keyPre = (posOf key k').keyPre) : k = k' := by
  obtain ⟨⟨o, l, u, s⟩, ho, hl, hu, hs⟩ := k
  obtain ⟨⟨o', l', u', s'⟩, ho', hl', hu', hs'⟩ := k'
  unfold posOf Pos.keyPre at h
  dsimp only at h
  have len : ∀ x : U256, ∀ n, (x.toBytes.drop n).length = 32 - n := fun x n => by
    rw [List.length_drop, U256.length_toBytes]
  obtain ⟨h1, hsalt⟩ := List.append_inj h (by simp only [List.length_append, addrWord, wordOf, len])
  obtain ⟨h2, hup⟩ := List.append_inj h1 (by simp only [List.length_append, addrWord, wordOf, len])
  obtain ⟨hown, hlo⟩ := List.append_inj h2 (by simp only [addrWord, len])
  have tick : ∀ {t t' : Int}, Blanc.CL.InI 24 t → Blanc.CL.InI 24 t' →
      (wordOf (Blanc.CL.wrapU 24 t)).drop 29 = (wordOf (Blanc.CL.wrapU 24 t')).drop 29 → t = t' := by
    intro t t' ht ht' e
    have lt : ∀ t : Int, (Blanc.CL.wrapU 24 t).toU256.toNat < 2 ^ (8 * (32 - 29)) := fun t => by
      rw [U256.toNat_toU256_of_lt (Nat.lt_trans (Blanc.CL.wrapU_lt 24 t) (by decide))]
      exact Blanc.CL.wrapU_lt 24 t
    have e' := congrArg U256.toNat (U256.eq_of_toBytes_drop (lt t) (lt t') e)
    rw [U256.toNat_toU256_of_lt (Nat.lt_trans (Blanc.CL.wrapU_lt 24 t) (by decide)),
      U256.toNat_toU256_of_lt (Nat.lt_trans (Blanc.CL.wrapU_lt 24 t') (by decide))] at e'
    unfold Blanc.CL.wrapU at e'
    unfold Blanc.CL.InI at ht ht'
    norm_num only at ht ht'
    omega
  have hl2 := tick hl hl' hlo
  have hu2 := tick hu hu' hup
  have ho2 : o = o' := by
    have e := U256.eq_of_toBytes_drop (n := 12) (by simpa only using Address.toU256_toNat_lt _)
      (by simpa only using Address.toU256_toNat_lt _) hown
    exact owner_toAddress_inj ho ho' (Address.toU256_inj e)
  have hs2 : s = s' := by
    have e := congrArg (fun b => (Bytes.toU256 b).toNat) hsalt
    simp only [wordOf, U256.toU256_toBytes, U256.toNat_toU256_of_lt hs, U256.toNat_toU256_of_lt hs'] at e
    exact e
  subst hl2 hu2 ho2 hs2
  rfl

/-- **Listed position keys name distinct records**: two model keys whose packed key preimages are
listed and whose record preimages agree are equal (their key hashes agree, so by `PreApart` their
packed keys do). -/
theorem posKey_eq_of_positionPre {T : List Bytes} (apart : PreApart (T ++ constantPres)) {key : PoolKey}
    {k k' : Blanc.CL.Model.V4KeyW} (hk : (posOf key k).keyPre ∈ T) (hk' : (posOf key k').keyPre ∈ T)
    (h : positionPre (posOf key k') = positionPre (posOf key k)) : k' = k := by
  have he := congrArg (fun x => wordAt x 0) h
  simp only [positionPre, mapPre, wordOf, wordAt_toBytes_append, U256.toNat_toU256_of_lt (U256.toNat_lt _),
    keccakN, Pos.key32] at he
  have hid : hashSlot (posOf key k').keyPre 0 = hashSlot (posOf key k).keyPre 0 := by
    rw [hashSlot_zero_eq_keccakN, hashSlot_zero_eq_keccakN]
    exact he
  have zero : (0 : Nat) ∈ slotOffsets := mem_slotOffsets (by decide)
  exact posOf_keyPre_inj (apart.1 _ (List.mem_append_left _ hk') _ (List.mem_append_left _ hk) 0 zero 0 zero hid).1

end Blanc.V4.Proof
