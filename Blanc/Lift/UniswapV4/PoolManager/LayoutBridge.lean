import Blanc.Lift.UniswapV4.PoolManager.Layout
import Blanc.Uniswap.V4.Layout
import Jaune.SignedWord
import Jaune.WordBits

/-!
# The lift's storage layout, read in the statement's typed layout

`PoolManager/Layout.lean` computes the `PoolManager`'s slots from `U256` words of decoded calldata
(`poolId`, `poolSlot`, `tickWord`, `positionWord`, `tickBitmapSlot`, `poolLiquiditySlot`,
`keccakTwoWords`). The statements read the same storage through `Blanc.V4`'s typed readers
(`Blanc/Uniswap/V4/Layout.lean`: `PoolKey.id`, `poolBase`, `tickPre`, `bitmapPre`, `positionPre`,
`feesPre`, and the readers over them). This module equates the two.

1. **Keys.** `PoolKey.toV4` reads a lift key at the contract's widths (`fee` its low 24 bits,
   `tickSpacing` through `signextend(2, ·)`), `ofV4` writes a statement key as ABI words. They
   are inverse on keys in width (`PoolKey.InWidth`, the check the ABI decoder makes); a lift key
   out of width hashes to an id no statement key has, so the bridge of the pool id needs it.
2. **Slots.** For a statement key `k`, the lift slots of `ofV4 k` are the statement's slots of
   `k`, with the statement's `% 2 ^ 256` the lift's `U256` addition; a lift tick word is read
   as `tickOf` (`signextend(2, ·)`), which needs no width premise.
3. **Readers.** Each statement reader as a function of the lift word it reads (`liftWord`).

The slice attributions restated over these slots are in `LayoutBridgeSlices.lean`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Chain

/-! ### Word facts -/

/-- A word's signed reading, written back as a word, is the word. -/
theorem wrapU256_toInt (x : U256) : Blanc.CL.wrapU 256 x.toInt = x.toNat := by
  have hx := U256.toNat_lt x
  unfold Blanc.CL.wrapU U256.toInt
  split
  · rw [Int.emod_eq_of_lt (by omega) (by omega)]; rfl
  · have : ((x.toNat : Int) - 2 ^ 256) % (2 ^ 256 : Int) = (x.toNat : Int) := by
      rw [Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    rw [this]; rfl

/-- The statement's word of a word's signed reading is the word's bytes. -/
theorem intWord_toInt (x : U256) : intWord x.toInt = x.toBytes := by
  rw [intWord, wordOf, wrapU256_toInt, toU256_toNat]

/-- The statement's word of a word's value is the word's bytes. -/
theorem wordOf_toNat (x : U256) : wordOf x.toNat = x.toBytes := by
  rw [wordOf, toU256_toNat]

/-- `U256` addition of a small number, as the statement's `% 2 ^ 256`. -/
theorem toNat_add_toU256 (x : U256) {j : Nat} (hj : j < 2 ^ 256) :
    (x + Nat.toU256 j).toNat = (x.toNat + j) % 2 ^ 256 := by
  rw [U256.toNat_add, U256.toNat_toU256_of_lt hj, Nat.lowBits_eq]

/-- `SIGNEXTEND 2`, read signed, is the low 24 bits read as an `int24`. -/
theorem toInt_signextend_two (x : U256) :
    (U256.signextend 2 x).toInt = Int.bmod x.toNat (2 ^ 24) := by
  rw [U256.toInt_signextend]; rfl

/-- `Int.bmod` at `2 ^ 24` is an `int24`. -/
theorem inI24_bmod (z : Int) : Blanc.CL.InI 24 (Int.bmod z (2 ^ 24)) := by
  unfold Blanc.CL.InI Int.bmod
  dsimp only
  split <;> omega

/-- The `int24` reading of a value's low 24 bits is `Int.bmod` at `2 ^ 24`. -/
theorem wrapI24_emod (z : Int) : Blanc.CL.wrapI 24 (z % 2 ^ 24) = Int.bmod z (2 ^ 24) := by
  unfold Blanc.CL.wrapI Int.bmod
  dsimp only
  split <;> split <;> omega

/-- `wrapU 24` of an `Int.bmod` at `2 ^ 24`: the low 24 bits. -/
theorem wrapU24_bmod (n : Nat) : Blanc.CL.wrapU 24 (Int.bmod n (2 ^ 24)) = n % 2 ^ 24 := by
  unfold Blanc.CL.wrapU Int.bmod
  dsimp only
  split <;> omega

/-- The low three bytes of a word depend on its low 24 bits only. -/
theorem toBytes_drop29_of_mod {x y : U256} (h : x.toNat % 2 ^ 24 = y.toNat % 2 ^ 24) :
    x.toBytes.drop 29 = y.toBytes.drop 29 := by
  apply List.ext_getElem (by simp only [List.length_drop, U256.length_toBytes])
  intro i h1 _
  simp only [List.length_drop, U256.length_toBytes] at h1
  rw [List.getElem_drop, List.getElem_drop, ← List.getD_eq_getElem _ 0,
    ← List.getD_eq_getElem _ 0, ← UInt8.toNat_inj, U256.toNat_getD_toBytes,
    U256.toNat_getD_toBytes, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hx := U256.toNat_lt x
  have hy := U256.toNat_lt y
  norm_num only at h
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> norm_num only [ite_true] <;> omega

/-! ### Keys -/

/-- The `int24` a word's low three bytes hold, `signextend(2, x)` read signed: how the contract
reads a tick or a tick spacing word. -/
def tickOf (x : U256) : V4.TickIndex :=
  ⟨(U256.signextend 2 x).toInt, by rw [toInt_signextend_two]; exact inI24_bmod _⟩

/-- The word of a signed value (its two's complement, the statement's `intWord`). -/
def intW (t : Int) : U256 := Nat.toU256 (Blanc.CL.wrapU 256 t)

theorem intW_toBytes (t : Int) : (intW t).toBytes = intWord t := rfl

theorem intW_toNat (t : Int) : (intW t).toNat = Blanc.CL.wrapU 256 t :=
  U256.toNat_toU256_of_lt (Blanc.CL.wrapU_lt 256 t)

/-- An `int24`'s word reads back as that `int24`. -/
theorem tickOf_intW (t : V4.TickIndex) : tickOf (intW t.val) = t := by
  apply Subtype.ext
  change (U256.signextend 2 (intW t.val)).toInt = t.val
  rw [toInt_signextend_two, intW_toNat]
  have h := Blanc.CL.wrapU_emod 256 t.val
  have ht := t.property
  unfold Blanc.CL.InI at ht
  have : Int.bmod (Blanc.CL.wrapU 256 t.val : Int) (2 ^ 24) = Int.bmod t.val (2 ^ 24) := by
    unfold Int.bmod; dsimp only; split <;> split <;> omega
  rw [this]
  unfold Int.bmod; dsimp only; split <;> omega

/-- The word of a word's `int24` reading is its `signextend(2, ·)`. -/
theorem intW_tickOf (x : U256) : intW (tickOf x).val = U256.signextend 2 x := by
  apply U256.toNat_inj
  rw [intW_toNat]; exact wrapU256_toInt _

/-- The statement key a lift key reads as, at the contract's widths: the fee's low 24 bits and the
spacing's `signextend(2, ·)`, as `Blanc.V4.calldataKey` decodes them. -/
def PoolKey.toV4 (key : PoolKey) : V4.PoolKey where
  currency0 := key.currency0
  currency1 := key.currency1
  fee := ⟨key.fee.toNat % 2 ^ 24, Nat.mod_lt _ (Nat.two_pow_pos 24)⟩
  tickSpacing := tickOf key.tickSpacing
  hooks := key.hooks

/-- A statement key as the lift's ABI words. -/
def ofV4 (k : V4.PoolKey) : PoolKey where
  currency0 := k.currency0
  currency1 := k.currency1
  fee := Nat.toU256 k.fee.val
  tickSpacing := intW k.tickSpacing.val
  hooks := k.hooks

/-- A lift key is **in width**: its fee word is a `uint24` and its spacing word a sign-extended
`int24` (what the ABI decoder of `PoolKey` checks before the pool id is computed). -/
def PoolKey.InWidth (key : PoolKey) : Prop :=
  key.fee.toNat < 2 ^ 24 ∧ U256.signextend 2 key.tickSpacing = key.tickSpacing

theorem toV4_ofV4 (k : V4.PoolKey) : (ofV4 k).toV4 = k := by
  have hf : (Nat.toU256 k.fee.val).toNat = k.fee.val :=
    U256.toNat_toU256_of_lt (Nat.lt_trans k.fee.isLt (by decide))
  rcases k with ⟨c0, c1, fee, ts, h⟩
  simp only [PoolKey.toV4, ofV4] at hf ⊢
  rw [tickOf_intW]
  congr 1
  apply Fin.ext
  simp only [hf, Nat.mod_eq_of_lt fee.isLt]

theorem inWidth_ofV4 (k : V4.PoolKey) : (ofV4 k).InWidth := by
  refine ⟨?_, ?_⟩
  · change (Nat.toU256 k.fee.val).toNat < 2 ^ 24
    rw [U256.toNat_toU256_of_lt (Nat.lt_trans k.fee.isLt (by decide))]; exact k.fee.isLt
  · change U256.signextend 2 (intW k.tickSpacing.val) = intW k.tickSpacing.val
    rw [← intW_tickOf, tickOf_intW]

theorem ofV4_toV4 {key : PoolKey} (h : key.InWidth) : ofV4 key.toV4 = key := by
  rcases key with ⟨c0, c1, fee, ts, hk⟩
  obtain ⟨hfee, hts⟩ := h
  simp only [PoolKey.toV4, ofV4, PoolKey.mk.injEq, true_and, and_true]
  refine ⟨?_, ?_⟩
  · apply U256.toNat_inj
    rw [U256.toNat_toU256_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 24)) (by decide)),
      Nat.mod_eq_of_lt hfee]
  · rw [intW_tickOf]; exact hts

/-- A lift key is in width exactly when it is the words of its statement reading. -/
theorem inWidth_iff (key : PoolKey) : key.InWidth ↔ ofV4 key.toV4 = key :=
  ⟨ofV4_toV4, fun h => h ▸ inWidth_ofV4 _⟩

/-! ### Pool id and pool base -/

/-- The lift's encoding of a statement key is the statement's preimage. -/
theorem encode160_ofV4 (k : V4.PoolKey) : (ofV4 k).encode160 = k.idPre := rfl

/-- **The pool id**: the lift's `poolId` of a statement key's words is the statement's id. -/
theorem poolId_ofV4 (k : V4.PoolKey) : (poolId (ofV4 k)).toNat = k.id := by
  rw [poolId, encode160_ofV4]; rfl

/-- The lift's pool id of an in-width lift key is the statement id of its reading. -/
theorem poolId_eq_id {key : PoolKey} (h : key.InWidth) : (poolId key).toNat = key.toV4.id := by
  conv_lhs => rw [← ofV4_toV4 h]
  exact poolId_ofV4 _

/-- `keccakTwoWords a b` is the statement's slot of the preimage `a ‖ b`. -/
theorem hashSlot_mapPre (a b : U256) (j : Nat) (hj : j < 2 ^ 256) :
    hashSlot (mapPre a.toBytes b.toNat) j = (keccakTwoWords a b + Nat.toU256 j).toNat := by
  rw [toNat_add_toU256 _ hj, hashSlot, mapPre, wordOf_toNat]; rfl

theorem hashSlot_mapPre_zero (a b : U256) :
    hashSlot (mapPre a.toBytes b.toNat) 0 = (keccakTwoWords a b).toNat := by
  rw [hashSlot_mapPre a b 0 (by decide)]
  rw [show Nat.toU256 0 = (0 : U256) from rfl, U256.add_zero]

/-- The lift base slot of a statement key: `poolSlot` of its pool id. -/
def liftBase (k : V4.PoolKey) : U256 := poolSlot (poolId (ofV4 k))

/-- **The pool base**: `poolSlot` is the statement's `poolBase`. -/
theorem poolBase_eq (k : V4.PoolKey) : V4.poolBase k = (liftBase k).toNat := by
  rw [V4.poolBase, V4.poolPre, ← poolId_ofV4, wordOf_toNat,
    show (6 : Nat) = (6 : U256).toNat from rfl, hashSlot_mapPre_zero]; rfl

/-- A pool word at an offset, the statement's `% 2 ^ 256` as the lift's `U256` addition. -/
theorem poolBase_add (k : V4.PoolKey) {j : Nat} (hj : j < 2 ^ 256) :
    (V4.poolBase k + j) % 2 ^ 256 = (liftBase k + Nat.toU256 j).toNat := by
  rw [poolBase_eq, toNat_add_toU256 _ hj]

theorem poolSlot_eq_poolBase {key : PoolKey} (h : key.InWidth) :
    (poolSlot (poolId key)).toNat = V4.poolBase key.toV4 := by
  rw [poolBase_eq, liftBase, ofV4_toV4 h]

/-- The pool base word is the hash of the pool preimage. -/
theorem keccak_poolPre_eq_poolBase (key : V4.PoolKey) :
    keccakBytes (V4.poolPre key) = Nat.toU256 (V4.poolBase key) := by
  unfold V4.poolBase hashSlot keccakN
  rw [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _), Jaune.toU256_toNat]; rfl

/-- The pool preimage is the hashed key's word followed by the pools mapping's slot `6`. -/
theorem poolPre_of_keccak_eq (key : V4.PoolKey) :
    (keccakBytes key.idPre).toBytes ++ (Bytes.toU256 [0x06]).toBytes = V4.poolPre key := by
  unfold V4.poolPre V4.PoolKey.id mapPre wordOf
  rw [show keccakN key.idPre = (keccakBytes key.idPre).toNat from rfl,
    Jaune.toU256_toNat, show Bytes.toU256 [0x06] = Nat.toU256 6 by decide]

/-! ### Tick records, bitmap words and positions -/

/-- **A tick record word**: word `j` of the lift tick record of a tick word is word `j` of the
statement's record of its `int24` reading. -/
theorem tickWord_eq (k : V4.PoolKey) (tick : U256) (off : Fin 3) :
    (tickWord (liftBase k) tick off).toNat = hashSlot (V4.tickPre k (tickOf tick)) off.val := by
  rw [V4.tickPre, poolBase_add k (by decide), ← intW_toBytes, intW_tickOf,
    show (4 : Nat) = (4 : U256).toNat from rfl, toU256_toNat,
    hashSlot_mapPre _ _ _ (Nat.lt_trans off.isLt (by decide))]
  rfl

/-- The statement record of an `int24` tick is the lift record of its word. -/
theorem tickWord_intW (k : V4.PoolKey) (t : V4.TickIndex) (off : Fin 3) :
    hashSlot (V4.tickPre k t) off.val = (tickWord (liftBase k) (intW t.val) off).toNat := by
  rw [tickWord_eq, tickOf_intW]

/-- **A bitmap word**: the lift bitmap slot of a word position is the statement's slot of its
signed reading (the statement's `intWord` wraps at 256 bits, so every `Int` position is some
word's). -/
theorem tickBitmapSlot_eq (k : V4.PoolKey) (wordPos : U256) :
    (tickBitmapSlot (liftBase k) wordPos).toNat = hashSlot (V4.bitmapPre k wordPos.toInt) 0 := by
  rw [V4.bitmapPre, poolBase_add k (by decide), intWord_toInt,
    show (5 : Nat) = (5 : U256).toNat from rfl, toU256_toNat, hashSlot_mapPre_zero]
  rfl

theorem bitmapPre_intW (k : V4.PoolKey) (pos : Int) :
    hashSlot (V4.bitmapPre k pos) 0 = (tickBitmapSlot (liftBase k) (intW pos)).toNat := by
  rw [V4.bitmapPre, poolBase_add k (by decide), ← intW_toBytes,
    show (5 : Nat) = (5 : U256).toNat from rfl, toU256_toNat, hashSlot_mapPre_zero]
  rfl

/-- The statement position of a lift position: the key's reading, the owner, the two tick words'
`int24` readings and the salt. -/
def toPos (k : V4.PoolKey) (owner : Address) (tickLower tickUpper salt : U256) : V4.Pos :=
  ⟨k, owner, tickOf tickLower, tickOf tickUpper, salt⟩

/-- The packed position preimage of the lift is the statement's (only the ticks' low three bytes
are hashed, so no width premise). -/
theorem positionKeyBytes_eq (k : V4.PoolKey) (owner : Address) (tickLower tickUpper salt : U256) :
    positionKeyBytes owner tickLower tickUpper salt = (toPos k owner tickLower tickUpper salt).keyPre := by
  have hb : ∀ x : U256,
      (wordOf (Blanc.CL.wrapU 24 (tickOf x).val)).drop 29 = x.toBytes.drop 29 := by
    intro x
    apply toBytes_drop29_of_mod
    change (Nat.toU256 (Blanc.CL.wrapU 24 (U256.signextend 2 x).toInt)).toNat % 2 ^ 24 = _
    rw [toInt_signextend_two, wrapU24_bmod,
      U256.toNat_toU256_of_lt (Nat.lt_trans (Nat.mod_lt _ (Nat.two_pow_pos 24)) (by decide)),
      Nat.mod_mod]
  rw [positionKeyBytes, V4.Pos.keyPre]
  simp only [toPos]
  rw [hb, hb, wordOf_toNat]; rfl

theorem positionKey_eq (k : V4.PoolKey) (owner : Address) (tickLower tickUpper salt : U256) :
    (positionKey owner tickLower tickUpper salt).toNat =
      (toPos k owner tickLower tickUpper salt).key32 := by
  rw [positionKey, positionKeyBytes_eq k]; rfl

/-- **A position word**: word `off` of the lift position record is the statement's
`hashSlot (positionPre p) off`. -/
theorem positionWord_eq (k : V4.PoolKey) (owner : Address) (tickLower tickUpper salt : U256)
    (off : Fin 3) :
    (positionWord (liftBase k) owner tickLower tickUpper salt off).toNat =
      hashSlot (V4.positionPre (toPos k owner tickLower tickUpper salt)) off.val := by
  rw [V4.positionPre, show (toPos k owner tickLower tickUpper salt).key = k from rfl,
    poolBase_add k (by decide), ← positionKey_eq k, wordOf_toNat,
    show (6 : Nat) = (6 : U256).toNat from rfl, toU256_toNat,
    hashSlot_mapPre _ _ _ (Nat.lt_trans off.isLt (by decide))]
  rfl

/-- A statement position is the lift position of its tick words. -/
theorem toPos_intW (p : V4.Pos) : toPos p.key p.owner (intW p.lo.val) (intW p.hi.val) p.salt = p := by
  rcases p with ⟨k, o, lo, hi, s⟩
  simp only [toPos, tickOf_intW]

theorem positionPre_intW (p : V4.Pos) (off : Fin 3) :
    hashSlot (V4.positionPre p) off.val =
      (positionWord (liftBase p.key) p.owner (intW p.lo.val) (intW p.hi.val) p.salt off).toNat := by
  rw [positionWord_eq, toPos_intW]

/-- **The liquidity word**: `poolLiquiditySlot` is the statement's `poolBase + 3`. -/
theorem poolLiquiditySlot_eq (k : V4.PoolKey) :
    (poolLiquiditySlot (liftBase k)).toNat = (V4.poolBase k + 3) % 2 ^ 256 := by
  rw [poolBase_add k (by decide)]; rfl

/-- **The protocol-fees slot** of an address: `keccakTwoWords c 1` is the statement's. -/
theorem feesSlot_eq (c : Address) :
    (keccakTwoWords c.toU256 1).toNat = hashSlot (V4.feesPre c) 0 := by
  rw [V4.feesPre, show (1 : Nat) = (1 : U256).toNat from rfl, addrWord, hashSlot_mapPre_zero]

/-- The claim slot `keccak(id ‖ keccak(h ‖ 4))` of holder `h` in currency `c`. -/
theorem claimSlot_eq (c h : Address) :
    (keccakTwoWords c.toU256 (keccakTwoWords h.toU256 4)).toNat =
      hashSlot (V4.claimOuterPre h c) 0 := by
  have hin : keccakN (V4.claimInnerPre h) = (keccakTwoWords h.toU256 4).toNat := by
    rw [← hashSlot_mapPre_zero]
    simp only [hashSlot, Nat.add_zero]
    exact (Nat.mod_eq_of_lt (U256.toNat_lt _)).symm
  rw [V4.claimOuterPre, hin, V4.currencyId, wordOf_toNat, hashSlot_mapPre_zero]

/-! ### Readers -/

/-- The manager's storage word at a lift slot. -/
def liftWord (w : World) (s : U256) : U256 := (w.state.get V4.manager).storage.get s

theorem sload_toNat (w : World) (s : U256) : sload V4.manager w s.toNat = (liftWord w s).toNat := by
  rw [sload, toU256_toNat]; rfl

/-- A mask of the low `n` bits, as the contract's `and`. -/
def lowMask (n : Nat) : U256 := Nat.toU256 (2 ^ n - 1)

theorem toNat_and_lowMask (x : U256) {n : Nat} (hn : n ≤ 256) :
    (x &&& lowMask n).toNat = x.toNat % 2 ^ n := by
  have h1 : 2 ^ n - 1 < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos n) (by decide)) (Nat.pow_le_pow_right (by decide) hn)
  change (U256.and x (lowMask n)).toNat = _
  rw [U256.toNat_and, lowMask, U256.toNat_toU256_of_lt h1, Nat.and_two_pow_sub_one_eq_mod]

/-- A bit field of a word: shift, then mask (the contract's `and(shr(lo, x), mask)`). -/
theorem bits_eq (x : U256) (lo : Nat) {n : Nat} (hn : n ≤ 256) :
    bits x.toNat lo n = ((x >>> lo) &&& lowMask n).toNat := by
  rw [toNat_and_lowMask _ hn, U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow]; rfl

theorem slot0_eq (w : World) (k : V4.PoolKey) : V4.slot0 w k = (liftWord w (liftBase k)).toNat := by
  rw [V4.slot0, poolBase_eq, sload_toNat]

/-- `sqrtPriceX96`: the low 160 bits of `slot0`. -/
theorem sqrtPrice_eq (w : World) (k : V4.PoolKey) :
    V4.sqrtPrice w k = (liftWord w (liftBase k) &&& lowMask 160).toNat := by
  rw [V4.sqrtPrice, slot0_eq, toNat_and_lowMask _ (by decide)]
  simp only [bits, Nat.pow_zero, Nat.div_one]

/-- `slot0.tick`: `signextend(2, shr(160, slot0))` read signed. -/
theorem tick_eq (w : World) (k : V4.PoolKey) :
    V4.tick w k = (U256.signextend 2 (liftWord w (liftBase k) >>> 160)).toInt := by
  rw [V4.tick, slot0_eq, toInt_signextend_two, U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    bits, Int.natCast_emod, Int.natCast_pow]
  exact wrapI24_emod _

theorem protocolFee_eq (w : World) (k : V4.PoolKey) :
    V4.protocolFee w k = ((liftWord w (liftBase k) >>> 184) &&& lowMask 24).toNat := by
  rw [V4.protocolFee, slot0_eq, bits_eq _ _ (by decide)]

theorem lpFee_eq (w : World) (k : V4.PoolKey) :
    V4.lpFee w k = ((liftWord w (liftBase k) >>> 208) &&& lowMask 24).toNat := by
  rw [V4.lpFee, slot0_eq, bits_eq _ _ (by decide)]

theorem feeGrowthGlobal_eq (w : World) (k : V4.PoolKey) (i : Fin 2) :
    V4.feeGrowthGlobal w k i = (liftWord w (liftBase k + Nat.toU256 (1 + i.val))).toNat := by
  rw [V4.feeGrowthGlobal, Nat.add_assoc, poolBase_add k (Nat.lt_trans (by omega : 1 + i.val < 3)
    (by decide)), sload_toNat]

/-- The active liquidity: the low 128 bits of `poolLiquiditySlot`. -/
theorem liquidity_eq (w : World) (k : V4.PoolKey) :
    V4.liquidity w k = (liftWord w (poolLiquiditySlot (liftBase k)) &&& lowMask 128).toNat := by
  rw [V4.liquidity, ← poolLiquiditySlot_eq, sload_toNat, toNat_and_lowMask _ (by decide)]
  simp only [bits, Nat.pow_zero, Nat.div_one]

/-- The signed high 128 bits of a word: `sar(128, x)` read signed. -/
theorem wrapI128_high (x : U256) :
    Blanc.CL.wrapI 128 (bits x.toNat 128 128) = (x.arithmeticShiftRight 128).toInt := by
  rw [U256.toInt_arithmeticShiftRight, Int.shiftRight_eq_div_pow]
  have hx := U256.toNat_lt x
  unfold Blanc.CL.wrapI bits U256.toInt
  norm_num only
  split <;> split <;> omega

/-- **A tick record** of a lift tick word, read through the lift words. -/
theorem tickInfo_eq (w : World) (k : V4.PoolKey) (tick : U256) :
    V4.tickInfo w k (tickOf tick) =
      { liquidityGross := (liftWord w (tickWord (liftBase k) tick 0) &&& lowMask 128).toNat
        liquidityNet := ((liftWord w (tickWord (liftBase k) tick 0)).arithmeticShiftRight 128).toInt
        feeGrowthOutside0 := (liftWord w (tickWord (liftBase k) tick 1)).toNat
        feeGrowthOutside1 := (liftWord w (tickWord (liftBase k) tick 2)).toNat } := by
  have h0 := tickWord_eq k tick 0
  have h1 := tickWord_eq k tick 1
  have h2 := tickWord_eq k tick 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  simp only [V4.tickInfo, ← h0, ← h1, ← h2, sload_toNat, ← wrapI128_high,
    toNat_and_lowMask _ (show 128 ≤ 256 by decide), bits, Nat.pow_zero, Nat.div_one]

/-- The statement's record of an `int24` tick, through the lift words of the tick's word. -/
theorem tickInfo_intW (w : World) (k : V4.PoolKey) (t : V4.TickIndex) :
    V4.tickInfo w k t = V4.tickInfo w k (tickOf (intW t.val)) := by
  rw [tickOf_intW]

theorem bitmapWord_eq (w : World) (k : V4.PoolKey) (pos : Int) :
    V4.bitmapWord w k pos = (liftWord w (tickBitmapSlot (liftBase k) (intW pos))).toNat := by
  rw [V4.bitmapWord, bitmapPre_intW, sload_toNat]

theorem positionLiquidity_eq (w : World) (k : V4.PoolKey) (owner : Address)
    (tickLower tickUpper salt : U256) :
    V4.positionLiquidity w (toPos k owner tickLower tickUpper salt) =
      (liftWord w (positionWord (liftBase k) owner tickLower tickUpper salt 0) &&&
        lowMask 128).toNat := by
  rw [V4.positionLiquidity, show (0 : Nat) = (0 : Fin 3).val from rfl, ← positionWord_eq,
    sload_toNat, toNat_and_lowMask _ (by decide)]
  simp only [bits, Fin.val_zero, Nat.pow_zero, Nat.div_one]

theorem positionLast_eq (w : World) (k : V4.PoolKey) (owner : Address)
    (tickLower tickUpper salt : U256) (i : Fin 2) :
    V4.positionLast w (toPos k owner tickLower tickUpper salt) i =
      (liftWord w (positionWord (liftBase k) owner tickLower tickUpper salt
        ⟨1 + i.val, by omega⟩)).toNat := by
  have h := positionWord_eq k owner tickLower tickUpper salt ⟨1 + i.val, by omega⟩
  rw [V4.positionLast, ← sload_toNat, h]

theorem protocolFeesAccrued_eq (w : World) (c : Address) :
    V4.protocolFeesAccrued w c = (liftWord w (keccakTwoWords c.toU256 1)).toNat := by
  rw [V4.protocolFeesAccrued, ← feesSlot_eq, sload_toNat]

theorem claimBalance_eq (w : World) (c h : Address) :
    V4.claimBalance w c h =
      (liftWord w (keccakTwoWords c.toU256 (keccakTwoWords h.toU256 4))).toNat := by
  rw [V4.claimBalance, ← claimSlot_eq, sload_toNat]

end Blanc.Lift.UniswapV4.PoolManager
