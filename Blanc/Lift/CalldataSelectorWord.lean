import Jaune.KeccakSpec
import Jaune.WordBits
import Mathlib.Data.List.GetD
import Blanc.Lift.MemFacts
import Blanc.Chain.Slots

/-! # The EVM dispatcher word for an ABI selector -/

namespace Blanc.Lift

open Jaune

private theorem toU256_replicate_zero_append (k : Nat) (xs : Bytes) :
    Bytes.toU256 (List.replicate k 0 ++ xs) = Bytes.toU256 xs := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, Bytes.toU256_zero_cons, ih]

private theorem digit_of_toBytes {x : U256} {bs : Bytes} (h : x.toBytes = bs) {i : Nat} (hi : i < 32) :
    (bs.getD i 0).toNat = (x.toNat >>> (248 - 8 * i)) % 256 := by
  subst h
  rw [U256.toNat_getD_toBytes]
  simp only [hi, ↓reduceIte]

/-- **The dispatcher's selector word**: a calldata whose statement selector is `n` has `n` as the
top four bytes of its first word. -/
theorem calldataSelectorWord_shr {cd : Bytes} {n : Nat}
    (h : Blanc.Chain.calldataSelector cd = n) (hn : n < 2 ^ 32) :
    Bytes.toU256 (cd.sliceD 0 32 0) >>> 0xe0 = Nat.toU256 n := by
  let b := cd.sliceD 0 32 0
  change Bytes.toU256 b >>> 0xe0 = _
  let l4 := (cd ++ List.replicate 4 0).take 4
  have hbl : b.length = 32 := List.takeD_length _ _ _
  have hl4 : l4.length = 4 := by
    simp only [l4, List.length_take, List.length_append, List.length_replicate]
    omega
  have hx : (Bytes.toU256 b).toBytes = b := Bytes.toBytes_toU256 b hbl
  have hy : (Bytes.toU256 l4).toBytes = List.replicate 28 0 ++ l4 := by
    rw [← toU256_replicate_zero_append 28 l4]
    exact Bytes.toBytes_toU256 _ (by simp only [List.length_append, List.length_replicate, hl4])
  have hyn : (Bytes.toU256 l4).toNat = n := h
  have hb_i : ∀ i, i < 4 → b.getD i 0 = l4.getD i 0 := by
    intro i hi
    have hib : i < b.length := by omega
    rw [List.getD_eq_getElem _ _ hib]
    simp only [b, List.sliceD, List.drop_zero]
    rw [Jaune.Keccak.FIPS.takeD_getElem']
    have h4 : l4.getD i 0 = cd.getD i 0 := by
      rw [List.getD_eq_getElem _ _ (by rw [hl4]; exact hi)]
      simp only [l4]
      rw [List.getElem_take, List.getElem_append]
      split
      · rename_i hlt; rw [List.getD_eq_getElem _ _ hlt]
      · rename_i hge; rw [List.getElem_replicate, List.getD_eq_default _ _ (by omega)]
    exact h4.symm
  have hy_i : ∀ i, i < 4 → (l4.getD i 0).toNat = ((Bytes.toU256 l4).toNat >>> (24 - 8 * i)) % 256 := by
    intro i hi
    have := digit_of_toBytes hy (i := 28 + i) (by omega)
    rw [List.getD_append_right _ _ _ _ (by simp only [List.length_replicate]; omega),
      List.length_replicate, show 28 + i - 28 = i by omega,
      show 248 - 8 * (28 + i) = 24 - 8 * i by omega] at this
    exact this
  have hx_i : ∀ i, i < 4 →
      (b.getD i 0).toNat = ((Bytes.toU256 b).toNat >>> 224 >>> (24 - 8 * i)) % 256 := by
    intro i hi
    rw [digit_of_toBytes hx (by omega), ← Nat.shiftRight_add,
      show 224 + (24 - 8 * i) = 248 - 8 * i by omega]
  have hq : (Bytes.toU256 b).toNat >>> 224 < 2 ^ 32 := by
    have := U256.toNat_lt (Bytes.toU256 b)
    rw [Nat.shiftRight_eq_div_pow]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rw [← Nat.pow_add]; exact this)
  have e0 := (hx_i 0 (by omega)).symm.trans ((congrArg UInt8.toNat (hb_i 0 (by omega))).trans
    (hy_i 0 (by omega)))
  have e1 := (hx_i 1 (by omega)).symm.trans ((congrArg UInt8.toNat (hb_i 1 (by omega))).trans
    (hy_i 1 (by omega)))
  have e2 := (hx_i 2 (by omega)).symm.trans ((congrArg UInt8.toNat (hb_i 2 (by omega))).trans
    (hy_i 2 (by omega)))
  have e3 := (hx_i 3 (by omega)).symm.trans ((congrArg UInt8.toNat (hb_i 3 (by omega))).trans
    (hy_i 3 (by omega)))
  rw [hyn] at e0 e1 e2 e3
  apply U256.toNat_inj
  rw [U256.toNat_shiftRight, U256.toNat_toU256_of_lt (by omega)]
  simp only [Nat.shiftRight_eq_div_pow, Nat.mul_zero, Nat.sub_zero, Nat.mul_one,
    Nat.reducePow, Nat.reduceMul, Nat.reduceSub, Nat.div_one] at e0 e1 e2 e3 hq ⊢
  omega

/-- The selector depends on the first four calldata bytes, including on short inputs. -/
theorem calldataSelector_take_four (cd : Bytes) :
    Blanc.Chain.calldataSelector (cd.take 4) = Blanc.Chain.calldataSelector cd := by
  by_cases h : 4 ≤ cd.length
  · have ht : 4 ≤ (cd.take 4).length := by rw [List.length_take]; omega
    unfold Blanc.Chain.calldataSelector
    rw [List.take_append_of_le_length ht, List.take_append_of_le_length h,
      List.take_of_length_le (by rw [List.length_take]; omega)]
  · rw [List.take_of_length_le (by omega : cd.length ≤ 4)]

/-- The selector as a `SHR` by 224 computes it is the proxy's decoding. -/
theorem selectorWord_shr_eq_div_and (x : U256) :
    x >>> (Bytes.toU256 [224]).toNat = (x / Nat.toU256 (2 ^ 224)) &&& Nat.toU256 0xffffffff := by
  apply U256.toNat_inj
  rw [U256.toNat_shiftRight, show (Bytes.toU256 [224]).toNat = 224 from rfl, Nat.shiftRight_eq_div_pow,
    show x / Nat.toU256 (2 ^ 224) &&& Nat.toU256 0xffffffff =
      U256.and (x / Nat.toU256 (2 ^ 224)) (Nat.toU256 0xffffffff) from rfl,
    U256.toNat_and, U256.toNat_div (by decide), show (Nat.toU256 (2 ^ 224)).toNat = 2 ^ 224 from rfl,
    show (Nat.toU256 0xffffffff).toNat = 2 ^ 32 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have := x.toNat_lt
  symm
  apply Nat.mod_eq_of_lt
  rw [Nat.div_lt_iff_lt_mul (by positivity)]
  omega

end Blanc.Lift
