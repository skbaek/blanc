import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers
import Blanc.CL.TickMathWord
import Blanc.Lift.WordBits

/-!
# Slice 3 (`swap`): internal arithmetic callees of the swap loop proved on the bytes

`c176` (pc `0x5bdb`) is `BitMath.mostSignificantBit`, Solady's `LibBit.fls` lookup, used by the
bitmap search and by `getTickAtSqrtPrice`. Its run returns `msb x`, Blanc/CL's
`TickBitmap.msb` (`Nat.log2`), through the statement-by-statement word transcription
`Blanc.CL.TickMath.msbW` and its theorem `msbW_toNat`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation
open Blanc.CL.TickMath (ltW byteW msbW msbW_toNat w)

theorem encode_ltCheck (a b : U256) : encode (U256.ltCheck a b) = ltW (encode a) (encode b) := by
  unfold U256.ltCheck ltW
  rw [encode_toNat, encode_toNat]
  by_cases h : a < b
  · rw [if_pos h, if_pos (U256.lt_iff_toNat_lt_toNat.mp h)]; decide
  · rw [if_neg h, if_neg (fun h' => h (U256.lt_iff_toNat_lt_toNat.mpr h'))]; decide

theorem encode_ltCheck_shl (a b : U256) {n : Nat} (hn : n < 8) :
    encode (U256.ltCheck a b <<< n) = ltW (encode a) (encode b) <<< n := by
  unfold U256.ltCheck ltW
  rw [encode_toNat, encode_toNat]
  by_cases h : a < b
  · rw [if_pos h, if_pos (U256.lt_iff_toNat_lt_toNat.mp h)]
    have key : ∀ n, n < 8 → encode ((1 : U256) <<< n) = w 1 <<< n := by decide +kernel
    exact key n hn
  · rw [if_neg h, if_neg (fun h' => h (U256.lt_iff_toNat_lt_toNat.mpr h'))]
    have key : ∀ n, n < 8 → encode ((0 : U256) <<< n) = w 0 <<< n := by decide +kernel
    exact key n hn

/-- The lookup table of Solady's `fls`. -/
def flsTable : U256 :=
  Bytes.toU256 [7, 6, 6, 5, 6, 2, 5, 0, 6, 2, 3, 2, 5, 4, 0, 1, 6, 5, 2, 5, 3, 3, 4, 1, 5, 5, 3, 4,
    0, 0, 0, 0]

theorem encode_byte_flsTable (i : U256) :
    encode ((List.getD flsTable.toBytes i.toNat 0).toU256) = byteW (encode i) (encode flsTable) := by
  unfold byteW
  rw [encode_toNat]
  by_cases hi : i.toNat < 32
  · rw [if_pos hi]
    obtain ⟨j, hj, rfl⟩ : ∃ j, j < 32 ∧ i = Nat.toU256 j :=
      ⟨i.toNat, hi, (toU256_toNat i).symm⟩
    rw [U256.toNat_toU256_of_lt (by omega)]
    have key : ∀ j, j < 32 → encode (UInt8.toU256 (List.getD flsTable.toBytes j 0)) =
        encode flsTable >>> (8 * (31 - j)) &&& w 255 := by decide +kernel
    exact key j hj
  · rw [if_neg hi, List.getD_eq_default _ _ (by rw [U256.length_toBytes]; omega)]
    rfl

/-- One step of `fls` in the order the bytecode computes it. -/
def flsStep (c k : Nat) (X r : Blanc.CL.TickMath.Word) : Blanc.CL.TickMath.Word :=
  (ltW (w c) (X >>> r.toNat) <<< k) ||| r

/-- `msbW` in the bytecode's operand order. -/
def msbBytecodeForm (X : Blanc.CL.TickMath.Word) : Blanc.CL.TickMath.Word :=
  let r1 := ltW (w 0xffffffffffffffffffffffffffffffff) X <<< 7
  let r2 := flsStep 0xffffffffffffffff 6 X r1
  let r3 := flsStep 0xffffffff 5 X r2
  let r4 := flsStep 0xffff 4 X r3
  let r5 := flsStep 0xff 3 X r4
  byteW (w 0x1f &&& (w 0x8421084210842108cc6318c6db6d54be >>> (X >>> r5.toNat).toNat))
    (w 0x0706060506020500060203020504000106050205030304010505030400000000) ||| r5

theorem msbW_bytecodeForm (X : Blanc.CL.TickMath.Word) : msbBytecodeForm X = msbW X := by
  simp only [msbBytecodeForm, msbW, flsStep]
  rw [BitVec.or_comm (ltW (w 0xffffffffffffffff) _ <<< 6)]
  rw [BitVec.or_comm (ltW (w 0xffffffff) _ <<< 5)]
  rw [BitVec.or_comm (ltW (w 0xffff) _ <<< 4)]
  rw [BitVec.or_comm (ltW (w 0xff) _ <<< 3)]
  rw [BitVec.or_comm (byteW _ _)]

theorem c176_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {x retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_5bdb_c176 endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: retAddr :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hx : x ≠ 0) :
    SpineSeg P
      (fun mid => ∃ r : U256, r.toNat = Nat.log2 x.toNat ∧ mid.start.state.stack = r :: rest ∧
        mid.start.state.memory.ByteEq mem)
      nd endN := by
  dsimp only [t_5bdb_c176] at hs
  apply cps_dest hs hctx hst hmem; intro nx hs hc hst hm
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_5be2_c176] at hs
    step_cps_all
    apply cps_ret hs hst hm
    intro mid _ _ hst' hm'
    norm_stack hst'
    refine ⟨_, ?_, hst', hm'⟩
    rw [← encode_toNat, show Bytes.toU256 [7, 6, 6, 5, 6, 2, 5, 0, 6, 2, 3, 2, 5, 4, 0, 1, 6, 5, 2,
      5, 3, 3, 4, 1, 5, 5, 3, 4, 0, 0, 0, 0] = flsTable from rfl]
    simp only [show (Bytes.toU256 [7]).toNat = 7 from rfl, show (Bytes.toU256 [6]).toNat = 6 from rfl,
      show (Bytes.toU256 [5]).toNat = 5 from rfl, show (Bytes.toU256 [4]).toNat = 4 from rfl,
      show (Bytes.toU256 [3]).toNat = 3 from rfl, encode_or, encode_and, encode_shiftRight,
      encode_byte_flsTable, fun a b => encode_ltCheck_shl a b (n := 7) (by decide),
      fun a b => encode_ltCheck_shl a b (n := 6) (by decide),
      fun a b => encode_ltCheck_shl a b (n := 5) (by decide),
      fun a b => encode_ltCheck_shl a b (n := 4) (by decide),
      fun a b => encode_ltCheck_shl a b (n := 3) (by decide)]
    have hpos : 0 < (encode x).toNat := by
      rw [encode_toNat]
      rcases Nat.eq_zero_or_pos x.toNat with h | h
      · exact absurd (U256.toNat_inj x 0 (by rw [h]; rfl)) hx
      · exact h
    have hmsb := msbW_toNat hpos
    rw [encode_toNat] at hmsb
    rw [← hmsb]
    congr 1
    have e1 : encode (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff]) = w 0xffffffffffffffffffffffffffffffff := by decide
    have e2 : encode (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]) =
      w 0xffffffffffffffff := by decide
    have e3 : encode (Bytes.toU256 [0xff, 0xff, 0xff, 0xff]) = w 0xffffffff := by decide
    have e4 : encode (Bytes.toU256 [0xff, 0xff]) = w 0xffff := by decide
    have e5 : encode (Bytes.toU256 [0xff]) = w 0xff := by decide
    have e6 : encode (Bytes.toU256 [31]) = w 0x1f := by decide
    have e7 : encode (Bytes.toU256 [132, 33, 8, 66, 16, 132, 33, 8, 204, 99, 24, 198, 219, 109, 84,
      190]) = w 0x8421084210842108cc6318c6db6d54be := by decide
    have e8 : encode flsTable =
      w 0x0706060506020500060203020504000106050205030304010505030400000000 := by decide
    rw [e1, e2, e3, e4, e5, e6, e7, e8, ← msbW_bytecodeForm]
    rfl
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

end Blanc.Lift.UniswapV4.PoolManager
