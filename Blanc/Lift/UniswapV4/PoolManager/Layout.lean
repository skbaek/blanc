import Blanc.Lift.MemFacts

/-!
# Uniswap v4 `PoolManager` storage layout and `modifyLiquidity` calldata layout

Storage slot formulas, `PoolKey` / `ModifyLiquidityParams` ABI calldata decoding predicate,
the write-slot attribution predicate `ModifyLiquidityWriteSlot` for `modifyLiquidity`, the
disjointness hypothesis `PositionSlotApart`, and multi-word memory read helpers.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune

/-! ### Hashing and storage slots -/

/-- Hash a byte sequence with EVM `KECCAK256` as a `U256`. -/
def keccakBytes (bs : Bytes) : U256 :=
  bs.keccak

/-- Hash two contiguous 32-byte words `(a, b)` as in Solidity mapping-slot derivation. -/
def keccakTwoWords (a b : U256) : U256 :=
  keccakBytes (a.toBytes ++ b.toBytes)

/-- Read a big-endian 32-byte word at byte offset `off` from calldata (zero-padded past EOF). -/
def calldataWord (cd : Bytes) (off : Nat) : U256 :=
  Bytes.toU256 (cd.sliceD off 32 0)

/-- Canonical `PoolKey` identifying a Uniswap v4 pool. -/
structure PoolKey where
  currency0 : Address
  currency1 : Address
  fee : U256
  tickSpacing : U256
  hooks : Address
  deriving DecidableEq

/-- The 160-byte ABI head encoding of `PoolKey` hashed to form `PoolId`. -/
def PoolKey.encode160 (k : PoolKey) : Bytes :=
  k.currency0.toU256.toBytes ++ k.currency1.toU256.toBytes ++ k.fee.toBytes ++
    k.tickSpacing.toBytes ++ k.hooks.toU256.toBytes

/-- `PoolId.toId(key) = keccak256(abi.encode(key))`. -/
def poolId (k : PoolKey) : U256 :=
  keccakBytes k.encode160

/-- Base storage slot `keccak256(id, 6)` of `PoolManager._pools[id]`. -/
def poolSlot (id : U256) : U256 :=
  keccakTwoWords id 6

/-- Packed 58-byte `Position.calculatePositionKey(owner, tickLower, tickUpper, salt)`. -/
def positionKeyBytes (owner : Address) (tickLower tickUpper salt : U256) : Bytes :=
  owner.toU256.toBytes.drop 12 ++ tickLower.toBytes.drop 29 ++
    tickUpper.toBytes.drop 29 ++ salt.toBytes

/-- `Position.calculatePositionKey(owner, tickLower, tickUpper, salt)`. -/
def positionKey (owner : Address) (tickLower tickUpper salt : U256) : U256 :=
  keccakBytes (positionKeyBytes owner tickLower tickUpper salt)

/-- Base storage slot of `self.positions[positionKey]` inside `_pools[id]` (`slot + 6`). -/
def positionSlot (pSlot : U256) (owner : Address) (tickLower tickUpper salt : U256) : U256 :=
  keccakTwoWords (positionKey owner tickLower tickUpper salt) (pSlot + 6)

/-- Storage word `off ∈ {0, 1, 2}` of `Position.State` (`liquidity`, `feeGrowthInside0LastX128`,
`feeGrowthInside1LastX128`). -/
def positionWord (pSlot : U256) (owner : Address) (tickLower tickUpper salt : U256)
    (off : Fin 3) : U256 :=
  positionSlot pSlot owner tickLower tickUpper salt + Nat.toU256 off.val

/-- Base storage slot `keccak256(int24(tick), pSlot + 4)` of `self.ticks[tick]`. -/
def tickSlot (pSlot tick : U256) : U256 :=
  keccakTwoWords (U256.signextend 2 tick) (pSlot + 4)

/-- Storage word `off ∈ {0, 1, 2}` of `TickInfo` (`liquidityGross/Net`, `feeGrowthOutside0X128`,
`feeGrowthOutside1X128`). -/
def tickWord (pSlot tick : U256) (off : Fin 3) : U256 :=
  tickSlot pSlot tick + Nat.toU256 off.val

/-- Storage slot `keccak256(wordPos, pSlot + 5)` of `self.tickBitmap[wordPos]`. -/
def tickBitmapSlot (pSlot wordPos : U256) : U256 :=
  keccakTwoWords wordPos (pSlot + 5)

/-- Storage slot `pSlot + 3` of `Pool.State.liquidity`. -/
def poolLiquiditySlot (pSlot : U256) : U256 :=
  pSlot + 3

/-! ### `modifyLiquidity` calldata and write-slot attribution -/

/-- Decoded `ModifyLiquidityParams` fields (without `hookData`). -/
structure ModifyLiquidityParams where
  tickLower : U256
  tickUpper : U256
  liquidityDelta : U256
  salt : U256
  deriving DecidableEq

/-- Calldata carries an ABI-encoded `modifyLiquidity(key, params, hookData)` call with selector
`0x5a6bcfda`. -/
def ModifyLiquidityCall (cd : Bytes) (key : PoolKey) (params : ModifyLiquidityParams) : Prop :=
  0x144 ≤ cd.length ∧
    calldataWord cd 0 >>> 0xe0 = Nat.toU256 0x5a6bcfda ∧
    calldataWord cd 0x04 = key.currency0.toU256 ∧
    calldataWord cd 0x24 = key.currency1.toU256 ∧
    calldataWord cd 0x44 = key.fee ∧
    calldataWord cd 0x64 = key.tickSpacing ∧
    calldataWord cd 0x84 = key.hooks.toU256 ∧
    calldataWord cd 0xa4 = params.tickLower ∧
    calldataWord cd 0xc4 = params.tickUpper ∧
    calldataWord cd 0xe4 = params.liquidityDelta ∧
    calldataWord cd 0x104 = params.salt

/-- Every persistent `SSTORE` executed in `PoolManager.modifyLiquidity` targets one of the pool's
position words, lower-tick words, upper-tick words, a tick-bitmap word, or the pool liquidity
word. -/
def ModifyLiquidityWriteSlot (pSlot : U256) (owner : Address)
    (tickLower tickUpper salt slot : U256) : Prop :=
  (∃ off : Fin 3, slot = positionWord pSlot owner tickLower tickUpper salt off) ∨
    (∃ off : Fin 3, slot = tickWord pSlot tickLower off) ∨
    (∃ off : Fin 3, slot = tickWord pSlot tickUpper off) ∨
    (∃ wordPos : U256, slot = tickBitmapSlot pSlot wordPos) ∨
    slot = poolLiquiditySlot pSlot

/-- Hypothesis isolating position slots from non-position pool storage slots (ticks, bitmap, and
pool liquidity), without trusting keccak collision freeness inside the kernel proof. -/
def PositionSlotApart (pSlot : U256) (_owner : Address)
    (tickLower tickUpper _salt slot : U256) : Prop :=
  (∀ off : Fin 3, slot ≠ tickWord pSlot tickLower off) ∧
    (∀ off : Fin 3, slot ≠ tickWord pSlot tickUpper off) ∧
    (∀ wordPos : U256, slot ≠ tickBitmapSlot pSlot wordPos) ∧
    slot ≠ poolLiquiditySlot pSlot

theorem ModifyLiquidityWriteSlot.eq_positionWord_of_apart {pSlot : U256} {owner : Address}
    {tickLower tickUpper salt slot : U256}
    (hw : ModifyLiquidityWriteSlot pSlot owner tickLower tickUpper salt slot)
    (hapart : PositionSlotApart pSlot owner tickLower tickUpper salt slot) :
    ∃ off : Fin 3, slot = positionWord pSlot owner tickLower tickUpper salt off := by
  rcases hw with hpos | ⟨off, h⟩ | ⟨off, h⟩ | ⟨wp, h⟩ | h
  · exact hpos
  · exact absurd h (hapart.1 off)
  · exact absurd h (hapart.2.1 off)
  · exact absurd h (hapart.2.2.1 wp)
  · exact absurd h hapart.2.2.2

/-! ### Memory slice and multi-word read helpers -/

theorem Memory.agreeOn_trans {m₁ m₂ m₃ : Memory} {lo hi : Nat}
    (h12 : m₁.AgreeOn lo hi m₂) (h23 : m₂.AgreeOn lo hi m₃) : m₁.AgreeOn lo hi m₃ :=
  fun j hj1 hj2 => (h12 j hj1 hj2).trans (h23 j hj1 hj2)

theorem Memory.agreeOn_mono {m₁ m₂ : Memory} {lo hi lo' hi' : Nat}
    (h : m₁.AgreeOn lo hi m₂) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) : m₁.AgreeOn lo' hi' m₂ :=
  fun j hj1 hj2 => h j (Nat.le_trans hlo hj1) (Nat.lt_of_lt_of_le hj2 hhi)

theorem Memory.wordAt_eq_of_byteEq {m₁ m₂ : Memory} (h : m₁.ByteEq m₂) (i : Nat) :
    m₁.wordAt i = m₂.wordAt i :=
  Memory.wordAt_eq_of_agreeOn (fun j _ _ => h j)

/-- Writing a 32-byte word at `i` produces `word` as the read at `i` even without unfolding
`Memory.write`. -/
theorem Memory.read_word_exact (m : Memory) (i : Nat) (w : U256) :
    (m.write i w.toBytes).wordAt i = w :=
  Memory.wordAt_write_self m i w

private theorem UInt16.ofBytes_toNat (a b : UInt8) :
    ((a.toUInt16 <<< 8) ||| b.toUInt16).toNat = a.toNat * 256 + b.toNat := by
  have ha : a.toNat < 2 ^ 8 := a.toBitVec.isLt
  have hb : b.toNat < 2 ^ 8 := b.toBitVec.isLt
  have h8 : (8 : UInt16).toNat % 16 = 8 := rfl
  have ha16 : a.toUInt16.toNat = a.toNat := rfl
  have hlo : (a.toUInt16 <<< 8).toNat = a.toNat * 2 ^ 8 := by
    rw [UInt16.toNat_shiftLeft, h8, Nat.shiftLeft_eq, ha16]
    exact Nat.mod_eq_of_lt (by omega)
  have hb16 : b.toUInt16.toNat = b.toNat := rfl
  rw [UInt16.toNat_or, hlo, hb16]
  have hor := (@Nat.shiftLeft_add_eq_or_of_lt 8 b.toNat hb a.toNat).symm
  rw [Nat.shiftLeft_eq] at hor
  exact hor

private theorem UInt16.ofBytes_toBytes (a b : UInt8) :
    ((a.toUInt16 <<< 8) ||| b.toUInt16).toBytes = [a, b] := by
  have hxy := UInt16.ofBytes_toNat a b
  have ha : a.toNat < 256 := a.toBitVec.isLt
  have hb : b.toNat < 256 := b.toBitVec.isLt
  simp only [UInt16.toBytes]
  refine List.cons.injEq _ _ _ _ |>.mpr ⟨?_, List.cons.injEq _ _ _ _ |>.mpr ⟨?_, rfl⟩⟩
  · rw [← UInt8.toNat_inj, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight,
      show (8 : UInt16).toNat % 16 = 8 from rfl, Nat.shiftRight_eq_div_pow, hxy]
    omega
  · rw [← UInt8.toNat_inj, UInt16.toNat_toUInt8, hxy]
    omega

private theorem UInt32.ofBytes_toBytes (a b c d : UInt8) :
    (UInt32.ofBytes a b c d).toBytes = [a, b, c, d] := by
  rw [UInt32.ofBytes_eq_halves]
  change (((a.toUInt16 <<< 8) ||| b.toUInt16).toUInt32 <<< 16 |||
      ((c.toUInt16 <<< 8) ||| d.toUInt16).toUInt32).toBytes = [a, b, c, d]
  set hi := (a.toUInt16 <<< 8) ||| b.toUInt16
  set lo := (c.toUInt16 <<< 8) ||| d.toUInt16
  have hsum : (hi.toUInt32 <<< 16 ||| lo.toUInt32).toNat = hi.toNat * 65536 + lo.toNat := by
    have hhi : hi.toNat < 2 ^ 16 := hi.toBitVec.isLt
    have hlo : lo.toNat < 2 ^ 16 := lo.toBitVec.isLt
    have h16 : (16 : UInt32).toNat % 32 = 16 := rfl
    have hhi32 : hi.toUInt32.toNat = hi.toNat := rfl
    have hsh : (hi.toUInt32 <<< 16).toNat = hi.toNat * 2 ^ 16 := by
      rw [UInt32.toNat_shiftLeft, h16, Nat.shiftLeft_eq, hhi32]
      exact Nat.mod_eq_of_lt (by omega)
    have hlo32 : lo.toUInt32.toNat = lo.toNat := rfl
    rw [UInt32.toNat_or, hsh, hlo32]
    have hor := (@Nat.shiftLeft_add_eq_or_of_lt 16 lo.toNat hlo hi.toNat).symm
    rw [Nat.shiftLeft_eq] at hor
    exact hor
  have h1 : ((hi.toUInt32 <<< 16 ||| lo.toUInt32) >>> 16).toUInt16 = hi := by
    rw [← UInt16.toNat_inj, UInt32.toNat_toUInt16, UInt32.toNat_shiftRight,
      show (16 : UInt32).toNat % 32 = 16 from rfl, Nat.shiftRight_eq_div_pow, hsum]
    have hhi : hi.toNat < 65536 := hi.toBitVec.isLt
    have hlo : lo.toNat < 65536 := lo.toBitVec.isLt
    omega
  have h2 : (hi.toUInt32 <<< 16 ||| lo.toUInt32).toUInt16 = lo := by
    rw [← UInt16.toNat_inj, UInt32.toNat_toUInt16, hsum]
    have hlo : lo.toNat < 65536 := lo.toBitVec.isLt
    omega
  simp only [UInt32.toBytes, h1, h2]
  rw [UInt16.ofBytes_toBytes, UInt16.ofBytes_toBytes]
  rfl

private theorem UInt64.ofBytes_toBytes (a b c d e f g h : UInt8) :
    (UInt64.ofBytes a b c d e f g h).toBytes = [a, b, c, d, e, f, g, h] := by
  rw [UInt64.ofBytes_eq_halves]
  set hi := UInt32.ofBytes a b c d
  set lo := UInt32.ofBytes e f g h
  have hsum : (hi.toUInt64 <<< 32 ||| lo.toUInt64).toNat = hi.toNat * 2 ^ 32 + lo.toNat := by
    have hhi : hi.toNat < 2 ^ 32 := hi.toBitVec.isLt
    have hlo : lo.toNat < 2 ^ 32 := lo.toBitVec.isLt
    have h32 : (32 : UInt64).toNat % 64 = 32 := rfl
    have hhi64 : hi.toUInt64.toNat = hi.toNat := rfl
    have hsh : (hi.toUInt64 <<< 32).toNat = hi.toNat * 2 ^ 32 := by
      rw [UInt64.toNat_shiftLeft, h32, Nat.shiftLeft_eq, hhi64]
      exact Nat.mod_eq_of_lt (by omega)
    have hlo64 : lo.toUInt64.toNat = lo.toNat := rfl
    rw [UInt64.toNat_or, hsh, hlo64]
    have hor := (@Nat.shiftLeft_add_eq_or_of_lt 32 lo.toNat hlo hi.toNat).symm
    rw [Nat.shiftLeft_eq] at hor
    exact hor
  have h1 : ((hi.toUInt64 <<< 32 ||| lo.toUInt64) >>> 32).toUInt32 = hi := by
    rw [← UInt32.toNat_inj, UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
      show (32 : UInt64).toNat % 64 = 32 from rfl, Nat.shiftRight_eq_div_pow, hsum]
    have hhi : hi.toNat < 2 ^ 32 := hi.toBitVec.isLt
    have hlo : lo.toNat < 2 ^ 32 := lo.toBitVec.isLt
    omega
  have h2 : (hi.toUInt64 <<< 32 ||| lo.toUInt64).toUInt32 = lo := by
    rw [← UInt32.toNat_inj, UInt64.toNat_toUInt32, hsum]
    have hlo : lo.toNat < 2 ^ 32 := lo.toBitVec.isLt
    omega
  simp only [UInt64.toBytes, h1, h2]
  rw [UInt32.ofBytes_toBytes, UInt32.ofBytes_toBytes]
  rfl

private theorem Bytes.toBytes_toU256 (bs : Bytes) (hlen : bs.length = 32) :
    (Bytes.toU256 bs).toBytes = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7,
    _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15,
    _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23,
    _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31, bs'⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp only [List.length_nil, List.length_cons, Nat.reduceAdd] at hlen; try cases hlen
  cases bs' with
  | cons _ _ => cases hlen
  | nil =>
    change (Bytes.toU256.go 0 0 0 0
      (b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 ::
       b8 :: b9 :: b10 :: b11 :: b12 :: b13 :: b14 :: b15 ::
       b16 :: b17 :: b18 :: b19 :: b20 :: b21 :: b22 :: b23 ::
       [b24, b25, b26, b27, b28, b29, b30, b31])).toBytes = _
    rw [Bytes.toU256_go_eight_cons, Bytes.toU256_go_eight_cons,
      Bytes.toU256_go_eight_cons, Bytes.toU256_go_eight]
    simp only [U256.toBytes, U128.toBytes, UInt64.ofBytes_toBytes, List.cons_append,
      List.nil_append]

private theorem Memory.read_wordAt_bytes (m : Memory) (i : Nat) :
    (m.read i 32).1 = (m.wordAt i).toBytes := by
  have h : (m.wordAt i).toBytes = (Bytes.toU256 (m.read i 32).1).toBytes := rfl
  rw [h, Bytes.toBytes_toU256 _ (m.read_length i 32)]

/-- Reading 64 bytes starting at `base` equals the concatenation of `m.wordAt base` and
`m.wordAt (base + 32)`. -/
theorem Memory.read_two_words_eq (m : Memory) (base : Nat) {w0 w1 : U256}
    (h0 : m.wordAt base = w0) (h1 : m.wordAt (base + 32) = w1) :
    (m.read base 64).1 = w0.toBytes ++ w1.toBytes := by
  rw [show (64 : Nat) = 32 + 32 from rfl, Memory.read_append, Memory.read_wordAt_bytes,
    Memory.read_wordAt_bytes, h0, h1]

/-- Reading 160 bytes starting at `base` equals the concatenation of the five 32-byte words
stored at `base`, `base + 32`, `base + 64`, `base + 96`, `base + 128`. -/
theorem Memory.read_five_words_eq (m : Memory) (base : Nat) {w0 w1 w2 w3 w4 : U256}
    (h0 : m.wordAt base = w0) (h1 : m.wordAt (base + 32) = w1)
    (h2 : m.wordAt (base + 64) = w2) (h3 : m.wordAt (base + 96) = w3)
    (h4 : m.wordAt (base + 128) = w4) :
    (m.read base 160).1 =
      w0.toBytes ++ w1.toBytes ++ w2.toBytes ++ w3.toBytes ++ w4.toBytes := by
  rw [show (160 : Nat) = 128 + 32 from rfl, Memory.read_append,
    show (128 : Nat) = 96 + 32 from rfl, Memory.read_append,
    show (96 : Nat) = 64 + 32 from rfl, Memory.read_append,
    show (64 : Nat) = 32 + 32 from rfl, Memory.read_append]
  rw [Memory.read_wordAt_bytes, Memory.read_wordAt_bytes, Memory.read_wordAt_bytes,
    Memory.read_wordAt_bytes, Memory.read_wordAt_bytes, h0, h1, h2, h3, h4]

end Blanc.Lift.UniswapV4.PoolManager
