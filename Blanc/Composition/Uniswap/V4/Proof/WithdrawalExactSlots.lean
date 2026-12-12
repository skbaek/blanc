import Blanc.Composition.Uniswap.V4.Proof.WithdrawalExact
import Blanc.Uniswap.V4.Proof.PoolSlotsApart

/-!
# The removal's words are apart when their preimages are

`Lp.WordsApart` (`WithdrawalExact.lean`) asks inequalities of storage words. The statements' hash
premises are of the form `Proof.PreApart P`: over a list `P` of preimages, a record word determines
its preimage and offset, and is no plain slot. This module derives the one from the other
(`Lp.wordsApart_of_preApart`), for a list holding the six preimages the removal's words hash: the
pool's, the two ticks', the position's, and the two bitmap words' at the word positions `flipTick`
computes. The two ticks of the range must differ.

Two preimages of different mappings are told apart by their second word, the mapping's base slot
(`Proof.preBase_*`); the two ticks' by their first, the tick.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager (intW)

/-! ### Preimages apart -/

/-- The tick record preimages of two tick indices of a pool are equal only for equal indices. -/
theorem tickPre_index_inj (k : PoolKey) {s t : TickIndex}
    (h : tickPre k s.val = tickPre k t.val) : s = t := by
  unfold tickPre mapPre at h
  have e : (intW s.val).toBytes = (intW t.val).toBytes :=
    (List.append_inj h ((U256.length_toBytes (intW s.val)).trans
      (U256.length_toBytes (intW t.val)).symm)).1
  have e' : intW s.val = intW t.val :=
    (U256.toU256_toBytes _).symm.trans ((congrArg Bytes.toU256 e).trans (U256.toU256_toBytes _))
  exact (PoolManager.tickOf_intW s).symm.trans
    ((congrArg PoolManager.tickOf e').trans (PoolManager.tickOf_intW t))

/-- A preimage whose second word is a record word of a listed pool is no pool's base preimage:
the pools mapping's base is the plain slot `6`. -/
theorem lanePre_ne_poolPre {P : List Bytes} (apart : Proof.PreApart P) {k k' : PoolKey}
    (pool : poolPre k ∈ P) {x : Bytes} {j : Nat} (hj : j < 8)
    (hx : Proof.wordAt x 1 = hashSlot (poolPre k) j) : x ≠ poolPre k' := by
  intro e
  have e1 : Proof.wordAt x 1 = Proof.wordAt (poolPre k') 1 := congrArg (Proof.wordAt · 1) e
  exact apart.2 _ pool j (Proof.mem_slotOffsets hj) 6 (by decide)
    (hx.symm.trans (e1.trans (Proof.preBase_poolPre k')))

/-- Two preimages whose second words are different record words of a listed pool differ. -/
theorem lanePre_ne_lanePre {P : List Bytes} (apart : Proof.PreApart P) {k : PoolKey}
    (pool : poolPre k ∈ P) {x y : Bytes} {i j : Nat} (hi : i < 8) (hj : j < 8) (hij : i ≠ j)
    (hx : Proof.wordAt x 1 = hashSlot (poolPre k) i)
    (hy : Proof.wordAt y 1 = hashSlot (poolPre k) j) : x ≠ y := by
  intro e
  have e1 : Proof.wordAt x 1 = Proof.wordAt y 1 := congrArg (Proof.wordAt · 1) e
  exact hij (apart.1 _ pool _ pool i (Proof.mem_slotOffsets hi) j (Proof.mem_slotOffsets hj)
    (hx.symm.trans (e1.trans hy))).2

/-! ### The thirteen words -/

/-- The four records a removal reads and writes. -/
private inductive RemovalRecord
  | pool | lower | upper | position
  deriving DecidableEq

/-- A record's preimage, for a position. -/
private def RemovalRecord.pre (p : Pos) : RemovalRecord → Bytes
  | .pool => poolPre p.key
  | .lower => tickPre p.key p.lo.val
  | .upper => tickPre p.key p.hi.val
  | .position => positionPre p

/-- The thirteen words by record and offset, in the order of `Lp.recordWords`. -/
private def RemovalRecord.places : List (RemovalRecord × Nat) :=
  [(.pool, 0), (.pool, 1), (.pool, 2), (.pool, 3), (.lower, 0), (.lower, 1), (.lower, 2),
    (.upper, 0), (.upper, 1), (.upper, 2), (.position, 0), (.position, 1), (.position, 2)]

private theorem RemovalRecord.places_nodup : RemovalRecord.places.Nodup := by decide

private theorem RemovalRecord.places_lt : ∀ q ∈ RemovalRecord.places, q.2 < 8 := by decide

/-- **A position's thirteen words are distinct, and no bitmap word of its pool is one of them**,
over any list of preimages that are apart and hold the pool's, the two ticks' and the position's
(and, for a bitmap word, its own). The words are named as the lift names them. -/
theorem positionWords_apart {P : List Bytes} (apart : Proof.PreApart P) (p : Pos)
    (pool : poolPre p.key ∈ P) (lower : tickPre p.key p.lo.val ∈ P)
    (upper : tickPre p.key p.hi.val ∈ P) (position : positionPre p ∈ P)
    (range : p.lo ≠ p.hi) :
    let base := PoolManager.liftBase p.key
    let tl := PoolManager.tickSlot base (intW p.lo.val)
    let tu := PoolManager.tickSlot base (intW p.hi.val)
    let slot := PoolManager.positionSlot base p.owner (intW p.lo.val) (intW p.hi.val) p.salt
    let words : List U256 := [base, base + 1, base + 2, base + 3, tl, tl + 1, tl + 2,
      tu, tu + 1, tu + 2, slot, slot + 1, slot + 2]
    words.Nodup ∧ ∀ pos : U256, bitmapPre p.key pos.toInt ∈ P →
      PoolManager.tickBitmapSlot base pos ∉ words := by
  intro base tl tu slot words
  have listed : ∀ r, RemovalRecord.pre p r ∈ P
    | .pool => pool
    | .lower => lower
    | .upper => upper
    | .position => position
  have n01 : tickPre p.key p.lo.val ≠ poolPre p.key :=
    lanePre_ne_poolPre apart pool (by decide) (Proof.preBase_tickPre _ _)
  have n02 : tickPre p.key p.hi.val ≠ poolPre p.key :=
    lanePre_ne_poolPre apart pool (by decide) (Proof.preBase_tickPre _ _)
  have n03 : positionPre p ≠ poolPre p.key :=
    lanePre_ne_poolPre apart pool (by decide) (Proof.preBase_positionPre p)
  have n12 : tickPre p.key p.lo.val ≠ tickPre p.key p.hi.val :=
    fun e => range (tickPre_index_inj p.key e)
  have n13 : tickPre p.key p.lo.val ≠ positionPre p :=
    lanePre_ne_lanePre apart pool (by decide) (by decide) (by decide)
      (Proof.preBase_tickPre _ _) (Proof.preBase_positionPre p)
  have n23 : tickPre p.key p.hi.val ≠ positionPre p :=
    lanePre_ne_lanePre apart pool (by decide) (by decide) (by decide)
      (Proof.preBase_tickPre _ _) (Proof.preBase_positionPre p)
  have distinct : ∀ r r', RemovalRecord.pre p r = RemovalRecord.pre p r' → r = r'
    | .pool, .pool, _ => rfl
    | .pool, .lower, h => absurd h.symm n01
    | .pool, .upper, h => absurd h.symm n02
    | .pool, .position, h => absurd h.symm n03
    | .lower, .pool, h => absurd h n01
    | .lower, .lower, _ => rfl
    | .lower, .upper, h => absurd h n12
    | .lower, .position, h => absurd h n13
    | .upper, .pool, h => absurd h n02
    | .upper, .lower, h => absurd h.symm n12
    | .upper, .upper, _ => rfl
    | .upper, .position, h => absurd h n23
    | .position, .pool, h => absurd h n03
    | .position, .lower, h => absurd h.symm n13
    | .position, .upper, h => absurd h.symm n23
    | .position, .position, _ => rfl
  -- Each word, as the statements' slot of its record's preimage.
  have eb : ∀ j : Nat, j < 2 ^ 256 →
      (base + Nat.toU256 j).toNat = hashSlot (poolPre p.key) j := fun j hj =>
    (PoolManager.poolBase_add p.key hj).symm.trans (Proof.poolBase_add p.key j)
  have el : ∀ off : Fin 3, (tl + Nat.toU256 off.val).toNat =
      hashSlot (tickPre p.key p.lo.val) off.val := fun off =>
    (PoolManager.tickWord_intW p.key p.lo off).symm
  have eu : ∀ off : Fin 3, (tu + Nat.toU256 off.val).toNat =
      hashSlot (tickPre p.key p.hi.val) off.val := fun off =>
    (PoolManager.tickWord_intW p.key p.hi off).symm
  have ep : ∀ off : Fin 3, (slot + Nat.toU256 off.val).toNat =
      hashSlot (positionPre p) off.val := fun off =>
    (PoolManager.positionPre_intW p off).symm
  have b0 : base.toNat = hashSlot (poolPre p.key) 0 := (PoolManager.poolBase_eq p.key).symm
  have b1 : (base + 1).toNat = hashSlot (poolPre p.key) 1 := eb 1 (by decide)
  have b2 : (base + 2).toNat = hashSlot (poolPre p.key) 2 := eb 2 (by decide)
  have b3 : (base + 3).toNat = hashSlot (poolPre p.key) 3 := eb 3 (by decide)
  have l0 : tl.toNat = hashSlot (tickPre p.key p.lo.val) 0 :=
    (congrArg U256.toNat (U256.add_zero tl)).symm.trans (el 0)
  have l1 : (tl + 1).toNat = hashSlot (tickPre p.key p.lo.val) 1 := el 1
  have l2 : (tl + 2).toNat = hashSlot (tickPre p.key p.lo.val) 2 := el 2
  have u0 : tu.toNat = hashSlot (tickPre p.key p.hi.val) 0 :=
    (congrArg U256.toNat (U256.add_zero tu)).symm.trans (eu 0)
  have u1 : (tu + 1).toNat = hashSlot (tickPre p.key p.hi.val) 1 := eu 1
  have u2 : (tu + 2).toNat = hashSlot (tickPre p.key p.hi.val) 2 := eu 2
  have p0 : slot.toNat = hashSlot (positionPre p) 0 :=
    (congrArg U256.toNat (U256.add_zero slot)).symm.trans (ep 0)
  have p1 : (slot + 1).toNat = hashSlot (positionPre p) 1 := ep 1
  have p2 : (slot + 2).toNat = hashSlot (positionPre p) 2 := ep 2
  have images : words.map U256.toNat =
      RemovalRecord.places.map fun q => hashSlot (RemovalRecord.pre p q.1) q.2 := by
    have lhs : words.map U256.toNat = [base.toNat, (base + 1).toNat, (base + 2).toNat,
        (base + 3).toNat, tl.toNat, (tl + 1).toNat, (tl + 2).toNat, tu.toNat, (tu + 1).toNat,
        (tu + 2).toNat, slot.toNat, (slot + 1).toNat, (slot + 2).toNat] := rfl
    have rhs : (RemovalRecord.places.map fun q => hashSlot (RemovalRecord.pre p q.1) q.2) =
        [hashSlot (poolPre p.key) 0, hashSlot (poolPre p.key) 1, hashSlot (poolPre p.key) 2,
          hashSlot (poolPre p.key) 3, hashSlot (tickPre p.key p.lo.val) 0,
          hashSlot (tickPre p.key p.lo.val) 1, hashSlot (tickPre p.key p.lo.val) 2,
          hashSlot (tickPre p.key p.hi.val) 0, hashSlot (tickPre p.key p.hi.val) 1,
          hashSlot (tickPre p.key p.hi.val) 2, hashSlot (positionPre p) 0,
          hashSlot (positionPre p) 1, hashSlot (positionPre p) 2] := rfl
    rw [lhs, rhs, b0, b1, b2, b3, l0, l1, l2, u0, u1, u2, p0, p1, p2]
  have separated : ∀ q ∈ RemovalRecord.places, ∀ (y : Bytes) (j : Nat), y ∈ P → j < 8 →
      hashSlot (RemovalRecord.pre p q.1) q.2 = hashSlot y j →
      RemovalRecord.pre p q.1 = y ∧ q.2 = j := fun q hq y j hy hj h =>
    apart.1 _ (listed q.1) y hy q.2 (Proof.mem_slotOffsets (RemovalRecord.places_lt q hq)) j
      (Proof.mem_slotOffsets hj) h
  have nodupNat : (words.map U256.toNat).Nodup := by
    rw [images]
    refine List.Nodup.map_on ?_ RemovalRecord.places_nodup
    intro q hq q' hq' h
    obtain ⟨hpre, hoff⟩ := separated q hq _ q'.2 (listed q'.1) (RemovalRecord.places_lt q' hq') h
    exact Prod.ext (distinct _ _ hpre) hoff
  refine ⟨List.Nodup.of_map _ nodupNat, fun pos listedBitmap inWords => ?_⟩
  have inNat : (PoolManager.tickBitmapSlot base pos).toNat ∈ words.map U256.toNat :=
    List.mem_map.mpr ⟨_, inWords, rfl⟩
  rw [images] at inNat
  obtain ⟨q, hq, hval⟩ := List.mem_map.mp inNat
  have same : RemovalRecord.pre p q.1 = bitmapPre p.key pos.toInt :=
    (separated q hq _ 0 listedBitmap (by decide)
      (hval.trans (PoolManager.tickBitmapSlot_eq p.key pos))).1
  have bm := Proof.preBase_bitmapPre p.key pos.toInt
  have offBitmap : ∀ r, RemovalRecord.pre p r ≠ bitmapPre p.key pos.toInt
    | .pool => (lanePre_ne_poolPre apart pool (by decide) bm).symm
    | .lower => lanePre_ne_lanePre apart pool (by decide) (by decide) (by decide)
        (Proof.preBase_tickPre _ _) bm
    | .upper => lanePre_ne_lanePre apart pool (by decide) (by decide) (by decide)
        (Proof.preBase_tickPre _ _) bm
    | .position => lanePre_ne_lanePre apart pool (by decide) (by decide) (by decide)
        (Proof.preBase_positionPre p) bm
  exact offBitmap q.1 same

/-! ### The withdrawal's premise -/

/-- **`Lp.WordsApart` from apartness of preimages.** Over a list of preimages that are apart
(`Proof.PreApart`) and hold the six the removal's words hash — the pool's, the two ticks', the
position's, and the two bitmap words' at the word positions `flipTick` computes for the range's
ticks — the removal's words are apart, when the range's two ticks differ. -/
theorem Lp.wordsApart_of_preApart {o : Address} {W : World} {t : U256} {P : List Bytes}
    (apart : Proof.PreApart P)
    (pool : poolPre (Lp.poolKey W t) ∈ P)
    (lower : tickPre (Lp.poolKey W t) (Lp.position W t).lo.val ∈ P)
    (upper : tickPre (Lp.poolKey W t) (Lp.position W t).hi.val ∈ P)
    (position : positionPre (Lp.positionFor W t o) ∈ P)
    (lowerBitmap : bitmapPre (Lp.poolKey W t)
      (PoolManager.flipWordPos (intW (Lp.position W t).lo.val)
        (intW (Lp.poolKey W t).tickSpacing.val)).toInt ∈ P)
    (upperBitmap : bitmapPre (Lp.poolKey W t)
      (PoolManager.flipWordPos (intW (Lp.position W t).hi.val)
        (intW (Lp.poolKey W t).tickSpacing.val)).toInt ∈ P)
    (range : (Lp.position W t).lo ≠ (Lp.position W t).hi) :
    Lp.WordsApart W t o := by
  obtain ⟨nodup, bitmap⟩ :=
    positionWords_apart apart (Lp.positionFor W t o) pool lower upper position range
  exact ⟨nodup, bitmap _ lowerBitmap, bitmap _ upperBitmap⟩

end Blanc.V4
