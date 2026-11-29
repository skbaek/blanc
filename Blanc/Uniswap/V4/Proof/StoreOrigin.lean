import Blanc.Uniswap.V4.Proof.OwedEncoding

/-!
# Persistent store origins for the solvency transport

The origin of a persistent slot records the mapping it belongs to and the actual hash inputs
used to reach that mapping. This module proves the finite separation argument for the book's
claim and pool readers.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- The first hash on the way to `isOperator[owner][operator]`. -/
def operatorInnerPre (owner : Address) : Bytes := mapPre (addrWord owner) 3

/-- The first hash on the way to `allowance[owner][spender][id]`. -/
def allowanceOwnerPre (owner : Address) : Bytes := mapPre (addrWord owner) 5

/-- The second hash on the way to `allowance[owner][spender][id]`. -/
def allowanceSpenderPre (owner spender : Address) : Bytes :=
  mapPre (addrWord spender) (hashSlot (allowanceOwnerPre owner) 0)

/-- The pool's base preimage from the actual input to its pool ID hash. -/
def poolPreOfId (idPre : Bytes) : Bytes := mapPre (wordOf (keccakN idPre)) 6

/-- The base word of a persistent mapping other than `_pools` itself and a pool's positions. The
pool lanes at offsets `4` and `5` are ticks and bitmap; the positions lane `6` is keyed by a hash,
whose input its origin records (`StorePreOrigin.position`). -/
inductive StoreMappingOrigin (S : List Bytes) : Nat → Prop where
  | fees : StoreMappingOrigin S 1
  | operator (owner : Address) (h : operatorInnerPre owner ∈ S) :
      StoreMappingOrigin S (hashSlot (operatorInnerPre owner) 0)
  | claim (holder : Address) (h : claimInnerPre holder ∈ S) :
      StoreMappingOrigin S (hashSlot (claimInnerPre holder) 0)
  | allowance (owner spender : Address) (ho : allowanceOwnerPre owner ∈ S)
      (hs : allowanceSpenderPre owner spender ∈ S) :
      StoreMappingOrigin S (hashSlot (allowanceSpenderPre owner spender) 0)
  | poolLane (idPre : Bytes) (offset : Nat) (hlo : 4 ≤ offset) (hhi : offset ≤ 5)
      (hi : idPre ∈ S) (hb : poolPreOfId idPre ∈ S) :
      StoreMappingOrigin S (hashSlot (poolPreOfId idPre) offset)

/-- A record preimage's namespace. The mapping index is a full word, including ERC-6909 IDs. -/
inductive StorePreOrigin (S : List Bytes) : Bytes → Prop where
  | mapping (index : U256) (base : Nat) (h : StoreMappingOrigin S base) :
      StorePreOrigin S (mapPre index.toBytes base)
  | pool (idPre : Bytes) (h : idPre ∈ S) : StorePreOrigin S (poolPreOfId idPre)
  /-- A position record, `positions[keccak256(keyPre)]` in a pool's lane `6`: the 58-byte packed
  position key `keyPre` is a hash input as well. -/
  | position (idPre keyPre : Bytes) (hi : idPre ∈ S) (hb : poolPreOfId idPre ∈ S) (hk : keyPre ∈ S) :
      StorePreOrigin S (mapPre (wordOf (keccakN keyPre)) (hashSlot (poolPreOfId idPre) 6))

/-- A persistent store is in a plain slot or at a supported offset of a record the manager
hashed. The record's origin certifies its intermediate hash inputs as well. -/
def StoreOrigin (S : List Bytes) (slot : Nat) : Prop :=
  slot < plainSlots ∨ ∃ x ∈ S, ∃ offset < 8, slot = hashSlot x offset ∧ StorePreOrigin S x

theorem StoreMappingOrigin.mono {S T : List Bytes} (hsub : ∀ x ∈ S, x ∈ T) {base : Nat}
    (h : StoreMappingOrigin S base) : StoreMappingOrigin T base := by
  cases h with
  | fees => exact .fees
  | operator owner h => exact .operator owner (hsub _ h)
  | claim holder h => exact .claim holder (hsub _ h)
  | allowance owner spender ho hs => exact .allowance owner spender (hsub _ ho) (hsub _ hs)
  | poolLane idPre offset hlo hhi hi hb =>
    exact .poolLane idPre offset hlo hhi (hsub _ hi) (hsub _ hb)

theorem StorePreOrigin.mono {S T : List Bytes} (hsub : ∀ x ∈ S, x ∈ T) {x : Bytes}
    (h : StorePreOrigin S x) : StorePreOrigin T x := by
  cases h with
  | mapping index base h => exact .mapping index base (h.mono hsub)
  | pool idPre h => exact .pool idPre (hsub _ h)
  | position idPre keyPre hi hb hk => exact .position idPre keyPre (hsub _ hi) (hsub _ hb) (hsub _ hk)

theorem StoreOrigin.mono {S T : List Bytes} (hsub : ∀ x ∈ S, x ∈ T) {slot : Nat}
    (h : StoreOrigin S slot) : StoreOrigin T slot := by
  rcases h with h | ⟨x, hx, offset, hoffset, hslot, horigin⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, hsub _ hx, offset, hoffset, hslot, horigin.mono hsub⟩

private theorem originOffset_mem {offset : Nat} (h : offset < 8) : offset ∈ slotOffsets :=
  List.mem_append_left _ (List.mem_range.mpr h)

/-- A separated queried slot can have a store origin only at its exact preimage and offset. -/
theorem StoreOrigin.preimage {S P : List Bytes} (ha : PreApart P) (hsub : ∀ x ∈ S, x ∈ P)
    {x : Bytes} (hx : x ∈ P) {offset : Nat} (hoffset : offset ∈ slotOffsets)
    (h : StoreOrigin S (hashSlot x offset)) : x ∈ S ∧ offset < 8 ∧ StorePreOrigin S x := by
  rcases h with h | ⟨y, hy, other, hother, he, hrole⟩
  · exact (ha.2 x hx offset hoffset _ h rfl).elim
  · obtain ⟨rfl, rfl⟩ := ha.1 x hx y (hsub _ hy) offset hoffset other (originOffset_mem hother) he
    exact ⟨hy, hother, hrole⟩

private theorem slot_lt (x : Bytes) (offset : Nat) : hashSlot x offset < 2 ^ 256 :=
  Nat.mod_lt _ (Nat.two_pow_pos 256)

theorem hashSlot_zero_eq_keccakN (x : Bytes) : hashSlot x 0 = keccakN x := by
  unfold hashSlot keccakN
  rw [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _)]

private theorem poolPre_offset (key : PoolKey) (offset : Nat) :
    (poolBase key + offset) % 2 ^ 256 = hashSlot (poolPre key) offset := by
  rw [poolBase, hashSlot_zero_eq_keccakN, hashSlot]

private theorem mapPre_base {word : Bytes} (hw : word.length = 32) {base : Nat}
    (hb : base < 2 ^ 256) : wordAt (mapPre word base) 1 = base := by
  rw [mapPre, wordAt_append_succ hw (wordOf base) 0, wordOf]
  rw [← List.append_nil (base.toU256.toBytes), wordAt_toBytes_append, U256.toNat_toU256_of_lt hb]

theorem mapPre_base_eq {left right : Bytes} (hl : left.length = 32) (hr : right.length = 32)
    {a b : Nat} (ha : a < 2 ^ 256) (hb : b < 2 ^ 256)
    (h : mapPre left a = mapPre right b) : a = b := by
  have he := congrArg (fun x => wordAt x 1) h
  rwa [mapPre_base hl ha, mapPre_base hr hb] at he

private theorem StoreMappingOrigin.lt_word {S : List Bytes} {base : Nat}
    (h : StoreMappingOrigin S base) : base < 2 ^ 256 := by
  cases h <;> first | exact slot_lt _ _ | decide

/-- A named pool's base preimage is the base preimage of its encoded key. -/
theorem poolPreOfId_id (key : PoolKey) : poolPreOfId key.idPre = poolPre key := rfl

private theorem poolId_mem_of_base_eq {S P : List Bytes} (ha : PreApart P)
    (hsub : ∀ x ∈ S, x ∈ P) {key : PoolKey} (hk : key.idPre ∈ P) {idPre : Bytes}
    (hi : idPre ∈ S) (he : poolPre key = poolPreOfId idPre) : key.idPre ∈ S := by
  rw [← poolPreOfId_id] at he
  have he' := congrArg (fun x => wordAt x 0) he
  simp only [poolPreOfId, mapPre, wordOf, wordAt_toBytes_append,
    U256.toNat_toU256_of_lt (U256.toNat_lt _), keccakN] at he'
  have hid : hashSlot key.idPre 0 = hashSlot idPre 0 := by
    rw [hashSlot_zero_eq_keccakN, hashSlot_zero_eq_keccakN]
    exact he'
  obtain ⟨heq, _⟩ := ha.1 key.idPre hk idPre (hsub _ hi) 0 (originOffset_mem (by decide))
    0 (originOffset_mem (by decide)) hid
  exact heq ▸ hi

private theorem StoreMappingOrigin.claimInner_mem {S P : List Bytes} (ha : PreApart P)
    (hsub : ∀ x ∈ S, x ∈ P) {holder : Address} (hi : claimInnerPre holder ∈ P)
    {base : Nat} (hbase : StoreMappingOrigin S base)
    (he : hashSlot (claimInnerPre holder) 0 = base) : claimInnerPre holder ∈ S := by
  have hzero := originOffset_mem (show 0 < 8 by decide)
  cases hbase with
  | fees => exact (ha.2 _ hi _ hzero 1 (by decide) he).elim
  | operator owner ho =>
    have heq := (ha.1 _ hi _ (hsub _ ho) _ hzero _ hzero he).1
    have hslot : (4 : Nat) = 3 := mapPre_base_eq (U256.length_toBytes _) (U256.length_toBytes _)
      (by decide) (by decide) heq
    exact (by decide : (4 : Nat) ≠ 3) hslot |>.elim
  | claim prior hp =>
    have heq := (ha.1 _ hi _ (hsub _ hp) _ hzero _ hzero he).1
    exact heq ▸ hp
  | allowance owner spender ho hs =>
    have heq := (ha.1 _ hi _ (hsub _ hs) _ hzero _ hzero he).1
    have hslot : (4 : Nat) = hashSlot (allowanceOwnerPre owner) 0 :=
      mapPre_base_eq (U256.length_toBytes _) (U256.length_toBytes _) (by decide) (slot_lt _ _) heq
    exact (ha.2 _ (hsub _ ho) _ hzero 4 (by decide) hslot.symm).elim
  | poolLane idPre offset hlo hhi _ hb =>
    have hoffset := originOffset_mem (Nat.lt_of_le_of_lt hhi (by decide))
    have heq := (ha.1 _ hi _ (hsub _ hb) _ hzero _ hoffset he).2
    omega

/-- A store origin for a queried claim carries that holder's inner preimage. -/
theorem StoreOrigin.claimInner_mem {S P : List Bytes} (ha : PreApart P)
    (hsub : ∀ x ∈ S, x ∈ P) {h c : Address} (hx : claimOuterPre h c ∈ P)
    (hi : claimInnerPre h ∈ P) (origin : StoreOrigin S (hashSlot (claimOuterPre h c) 0)) :
    claimInnerPre h ∈ S := by
  have hr := (origin.preimage ha hsub hx (originOffset_mem (by decide))).2.2
  have hm {word : Bytes} (hw : word.length = 32) {base : Nat} (hb : base < 2 ^ 256)
      (he : claimOuterPre h c = mapPre word base) : hashSlot (claimInnerPre h) 0 = base := by
    rw [hashSlot_zero_eq_keccakN]
    exact mapPre_base_eq (U256.length_toBytes _) hw (U256.toNat_lt _) hb he
  generalize he : claimOuterPre h c = x at hr
  cases hr with
  | mapping index base hbase =>
    exact hbase.claimInner_mem ha hsub hi (hm (U256.length_toBytes _) hbase.lt_word he)
  | pool idPre hid =>
    have hs : hashSlot (claimInnerPre h) 0 = 6 := hm (U256.length_toBytes _) (by decide) he
    exact (ha.2 _ hi 0 (originOffset_mem (by decide)) 6 (by decide) hs).elim
  | position idPre keyPre _ hb _ =>
    have hs := hm (U256.length_toBytes _) (slot_lt _ _) he
    have heq := (ha.1 _ hi _ (hsub _ hb) _ (originOffset_mem (by decide)) _
      (originOffset_mem (by decide)) hs).2
    omega

private theorem StoreMappingOrigin.ne_plain_pool {S P : List Bytes} (ha : PreApart P)
    (hsub : ∀ x ∈ S, x ∈ P) {base : Nat} (hbase : StoreMappingOrigin S base) : base ≠ 6 := by
  have hzero := originOffset_mem (show 0 < 8 by decide)
  cases hbase with
  | fees => decide
  | operator _ h => exact ha.2 _ (hsub _ h) _ hzero 6 (by decide)
  | claim _ h => exact ha.2 _ (hsub _ h) _ hzero 6 (by decide)
  | allowance _ _ _ h => exact ha.2 _ (hsub _ h) _ hzero 6 (by decide)
  | poolLane _ _ _ hhi _ hb =>
    exact ha.2 _ (hsub _ hb) _ (originOffset_mem (Nat.lt_of_le_of_lt hhi (by decide))) 6 (by decide)

/-- A store origin for any word of a pool's base record carries its ID and base inputs. -/
theorem StoreOrigin.poolId_mem_at {S P : List Bytes} (ha : PreApart P)
    (hsub : ∀ x ∈ S, x ∈ P) {key : PoolKey} (hb : poolPre key ∈ P) (hi : key.idPre ∈ P)
    {j : Nat} (hj : j ∈ slotOffsets)
    (origin : StoreOrigin S (hashSlot (poolPre key) j)) : key.idPre ∈ S ∧ poolPre key ∈ S := by
  obtain ⟨hm, _, hr⟩ := origin.preimage ha hsub hb hj
  refine ⟨?_, hm⟩
  generalize he : poolPre key = x at hr
  cases hr with
  | mapping index base hbase =>
    have hslot : (6 : Nat) = base := mapPre_base_eq (U256.length_toBytes _) (U256.length_toBytes _)
      (by decide) hbase.lt_word he
    exact (hbase.ne_plain_pool ha hsub hslot.symm).elim
  | pool idPre hid => exact poolId_mem_of_base_eq ha hsub hi hid he
  | position idPre keyPre _ hb' _ =>
    have hslot : (6 : Nat) = hashSlot (poolPreOfId idPre) 6 := mapPre_base_eq (U256.length_toBytes _)
      (U256.length_toBytes _) (by decide) (slot_lt _ _) he
    exact (ha.2 _ (hsub _ hb') _ (originOffset_mem (by decide)) 6 (by decide) hslot.symm).elim

/-- A store origin for a pool's offset-zero word carries its ID and base inputs. -/
theorem StoreOrigin.poolId_mem {S P : List Bytes} (ha : PreApart P)
    (hsub : ∀ x ∈ S, x ∈ P) {key : PoolKey} (hb : poolPre key ∈ P) (hi : key.idPre ∈ P)
    (origin : StoreOrigin S (hashSlot (poolPre key) 0)) : key.idPre ∈ S ∧ poolPre key ∈ S :=
  origin.poolId_mem_at ha hsub hb hi (originOffset_mem (by decide))

private theorem StoreMappingOrigin.poolParents_mem {S P : List Bytes} (ha : PreApart P)
    (hsub : ∀ x ∈ S, x ∈ P) {key : PoolKey} (hb : poolPre key ∈ P) (hi : key.idPre ∈ P)
    {lane : Nat} (hlo : 4 ≤ lane) (hhi : lane ≤ 6) {base : Nat} (hbase : StoreMappingOrigin S base)
    (he : hashSlot (poolPre key) lane = base) : key.idPre ∈ S ∧ poolPre key ∈ S := by
  have hzero := originOffset_mem (show 0 < 8 by decide)
  have hlane := originOffset_mem (Nat.lt_of_le_of_lt hhi (by decide))
  cases hbase with
  | fees => exact (ha.2 _ hb _ hlane 1 (by decide) he).elim
  | operator _ h =>
    have heq := (ha.1 _ hb _ (hsub _ h) _ hlane _ hzero he).2
    omega
  | claim _ h =>
    have heq := (ha.1 _ hb _ (hsub _ h) _ hlane _ hzero he).2
    omega
  | allowance _ _ _ h =>
    have heq := (ha.1 _ hb _ (hsub _ h) _ hlane _ hzero he).2
    omega
  | poolLane idPre offset _ hhi' hi' hb' =>
    have hoffset := originOffset_mem (Nat.lt_of_le_of_lt hhi' (by decide))
    have heq := (ha.1 _ hb _ (hsub _ hb') _ hlane _ hoffset he).1
    exact ⟨poolId_mem_of_base_eq ha hsub hi hi' heq, heq ▸ hb'⟩

private theorem StoreOrigin.poolLaneParents_mem {S P : List Bytes} (ha : PreApart P)
    (hsub : ∀ x ∈ S, x ∈ P) {key : PoolKey} (hb : poolPre key ∈ P) (hi : key.idPre ∈ P)
    {lane : Nat} (hlo : 4 ≤ lane) (hhi : lane ≤ 6) {index : U256}
    (hx : mapPre index.toBytes (hashSlot (poolPre key) lane) ∈ P) {j : Nat} (hj : j ∈ slotOffsets)
    (origin : StoreOrigin S (hashSlot (mapPre index.toBytes (hashSlot (poolPre key) lane)) j)) :
    key.idPre ∈ S ∧ poolPre key ∈ S := by
  have hr := (origin.preimage ha hsub hx hj).2.2
  have hlane := originOffset_mem (Nat.lt_of_le_of_lt hhi (by decide))
  generalize he : mapPre index.toBytes (hashSlot (poolPre key) lane) = x at hr
  cases hr with
  | mapping index' base hbase =>
    have hs := mapPre_base_eq (U256.length_toBytes index) (U256.length_toBytes index') (slot_lt _ _) hbase.lt_word he
    exact hbase.poolParents_mem ha hsub hb hi hlo hhi hs
  | pool idPre _ =>
    have hs : hashSlot (poolPre key) lane = 6 := mapPre_base_eq (U256.length_toBytes index)
      (U256.length_toBytes _) (slot_lt _ _) (by decide) he
    exact (ha.2 _ hb _ hlane 6 (by decide) hs).elim
  | position idPre keyPre hi' hb' _ =>
    have hs := mapPre_base_eq (U256.length_toBytes index) (U256.length_toBytes _) (slot_lt _ _)
      (slot_lt _ _) he
    have heq := (ha.1 _ hb _ (hsub _ hb') _ hlane _ (originOffset_mem (by decide)) hs).1
    exact ⟨poolId_mem_of_base_eq ha hsub hi hi' heq, heq ▸ hb'⟩

/-- A store origin for any word of a tick record carries its pool's ID and base inputs. -/
theorem StoreOrigin.tickParents_mem_at {S P : List Bytes} (ha : PreApart P)
    (hsub : ∀ x ∈ S, x ∈ P) {key : PoolKey} {t : Int} (hx : tickPre key t ∈ P)
    (hb : poolPre key ∈ P) (hi : key.idPre ∈ P) {j : Nat} (hj : j ∈ slotOffsets)
    (origin : StoreOrigin S (hashSlot (tickPre key t) j)) : key.idPre ∈ S ∧ poolPre key ∈ S := by
  rw [tickPre, poolPre_offset] at hx origin
  exact origin.poolLaneParents_mem ha hsub hb hi (by decide) (by decide) hx hj

/-- A store origin for a tick's offset-zero word carries its pool's ID and base inputs. -/
theorem StoreOrigin.tickParents_mem {S P : List Bytes} (ha : PreApart P)
    (hsub : ∀ x ∈ S, x ∈ P) {key : PoolKey} {t : Int} (hx : tickPre key t ∈ P)
    (hb : poolPre key ∈ P) (hi : key.idPre ∈ P) (origin : StoreOrigin S (hashSlot (tickPre key t) 0)) :
    key.idPre ∈ S ∧ poolPre key ∈ S :=
  origin.tickParents_mem_at ha hsub hx hb hi (originOffset_mem (by decide))

/-- A store origin for a bitmap word carries its pool's ID and base inputs. -/
theorem StoreOrigin.bitmapParents_mem_at {S P : List Bytes} (ha : PreApart P)
    (hsub : ∀ x ∈ S, x ∈ P) {key : PoolKey} {pos : Int} (hx : bitmapPre key pos ∈ P)
    (hb : poolPre key ∈ P) (hi : key.idPre ∈ P) {j : Nat} (hj : j ∈ slotOffsets)
    (origin : StoreOrigin S (hashSlot (bitmapPre key pos) j)) : key.idPre ∈ S ∧ poolPre key ∈ S := by
  rw [bitmapPre, poolPre_offset] at hx origin
  exact origin.poolLaneParents_mem ha hsub hb hi (by decide) (by decide) hx hj

/-- A store origin for any word of a position record carries its pool's ID and base inputs. -/
theorem StoreOrigin.positionParents_mem_at {S P : List Bytes} (ha : PreApart P)
    (hsub : ∀ x ∈ S, x ∈ P) {pos : Pos} (hx : positionPre pos ∈ P)
    (hb : poolPre pos.key ∈ P) (hi : pos.key.idPre ∈ P) {j : Nat} (hj : j ∈ slotOffsets)
    (origin : StoreOrigin S (hashSlot (positionPre pos) j)) : pos.key.idPre ∈ S ∧ poolPre pos.key ∈ S := by
  rw [positionPre, poolPre_offset] at hx origin
  exact origin.poolLaneParents_mem ha hsub hb hi (by decide) (by decide) hx hj

/-- A store origin for a position's offset-zero word carries its pool's ID and base inputs. -/
theorem StoreOrigin.positionParents_mem {S P : List Bytes} (ha : PreApart P)
    (hsub : ∀ x ∈ S, x ∈ P) {pos : Pos} (hx : positionPre pos ∈ P)
    (hb : poolPre pos.key ∈ P) (hi : pos.key.idPre ∈ P)
    (origin : StoreOrigin S (hashSlot (positionPre pos) 0)) : pos.key.idPre ∈ S ∧ poolPre pos.key ∈ S :=
  origin.positionParents_mem_at ha hsub hx hb hi (originOffset_mem (by decide))

private theorem StoreMappingOrigin.ne_positionLane {S P : List Bytes} (ha : PreApart P)
    (hsub : ∀ x ∈ S, x ∈ P) {key : PoolKey} (hb : poolPre key ∈ P) {base : Nat}
    (hbase : StoreMappingOrigin S base) (he : hashSlot (poolPre key) 6 = base) : False := by
  have hzero := originOffset_mem (show 0 < 8 by decide)
  have hlane := originOffset_mem (show 6 < 8 by decide)
  cases hbase with
  | fees => exact ha.2 _ hb _ hlane 1 (by decide) he
  | operator _ h =>
    have heq := (ha.1 _ hb _ (hsub _ h) _ hlane _ hzero he).2
    omega
  | claim _ h =>
    have heq := (ha.1 _ hb _ (hsub _ h) _ hlane _ hzero he).2
    omega
  | allowance _ _ _ h =>
    have heq := (ha.1 _ hb _ (hsub _ h) _ hlane _ hzero he).2
    omega
  | poolLane _ offset _ hhi _ hb' =>
    have heq := (ha.1 _ hb _ (hsub _ hb') _ hlane _
      (originOffset_mem (Nat.lt_of_le_of_lt hhi (by decide))) he).2
    omega

/-- **A store origin for any word of a position record carries the position's packed key**: the
record's origin is the positions lane's, whose key hash input is listed, and under separation that
input is the position's own `keyPre`. -/
theorem StoreOrigin.positionKey_mem_at {S P : List Bytes} (ha : PreApart P)
    (hsub : ∀ x ∈ S, x ∈ P) {pos : Pos} (hx : positionPre pos ∈ P) (hk : pos.keyPre ∈ P)
    (hb : poolPre pos.key ∈ P) {j : Nat} (hj : j ∈ slotOffsets)
    (origin : StoreOrigin S (hashSlot (positionPre pos) j)) : pos.keyPre ∈ S := by
  have hr := (origin.preimage ha hsub hx hj).2.2
  have hzero := originOffset_mem (show 0 < 8 by decide)
  rw [positionPre, poolPre_offset] at hr
  generalize he : mapPre (wordOf pos.key32) (hashSlot (poolPre pos.key) 6) = x at hr
  cases hr with
  | mapping index base hbase =>
    have hs := mapPre_base_eq (U256.length_toBytes _) (U256.length_toBytes index) (slot_lt _ _)
      hbase.lt_word he
    exact (hbase.ne_positionLane ha hsub hb hs).elim
  | pool idPre _ =>
    have hs : hashSlot (poolPre pos.key) 6 = 6 := mapPre_base_eq (U256.length_toBytes _)
      (U256.length_toBytes _) (slot_lt _ _) (by decide) he
    exact (ha.2 _ hb _ (originOffset_mem (by decide)) 6 (by decide) hs).elim
  | position idPre keyPre _ _ hk' =>
    have he' := congrArg (fun x => wordAt x 0) he
    simp only [mapPre, wordOf, wordAt_toBytes_append, U256.toNat_toU256_of_lt (U256.toNat_lt _), keccakN,
      Pos.key32] at he'
    have hid : hashSlot pos.keyPre 0 = hashSlot keyPre 0 := by
      rw [hashSlot_zero_eq_keccakN, hashSlot_zero_eq_keccakN]
      exact he'
    obtain ⟨heq, _⟩ := ha.1 _ hk _ (hsub _ hk') 0 hzero 0 hzero hid
    exact heq ▸ hk'

/-- Every nonzero persistent manager word at this place has an origin in the manager's actual
hash inputs since the rooted place. -/
def PersistentOriginsKept (hist : History) (p a : hist.Place) : Prop :=
  ∀ k < 2 ^ 256, sload manager (hist.world a) k ≠ 0 → StoreOrigin (spanPre manager hist p a) k

theorem PersistentOriginsKept.root {hist : History} {p : hist.Place} (hr : ManagerRooted hist p) :
    PersistentOriginsKept hist p p := by
  intro k hk hn
  rcases hr.1.2.1 k hk with he | hz
  · exact Or.inl (he ▸ (by decide : ownerSlot < plainSlots))
  · exact (hn hz).elim

theorem PersistentOriginsKept.transport {hist : History} {p a b : hist.Place}
    (ha : PersistentOriginsKept hist p a) (hab : a ≤ b)
    (hw : ∀ k, sload manager (hist.world b) k = sload manager (hist.world a) k) :
    PersistentOriginsKept hist p b := by
  intro k hk hn
  rw [hw] at hn
  exact (ha k hk hn).mono (spanPre_mono manager hist hab)

end Blanc.V4.Proof
