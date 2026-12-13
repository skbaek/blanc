import Blanc.Chain.Secp256k1.JointMul
import Jaune.Types

/-!
# Soundness of `Jaune.secp256k1.recover` and ECDSA Signature Existence

Proves:
1. Valid-domain soundness of `Jaune.secp256k1.recover` (`secp256k1_recover_of_witness`),
   connecting `sqrt`, parity selection (`selectRoot`), `jointMul`, `toAffine`,
   and the 20-byte `keccak` address derivation.
2. Universal two-nonce (`k ∈ {1, 2}`) EIP-2 low-`s` ECDSA signature existence
   (`exists_ecdsa_signature`): for any valid private key `0 < sk < curveOrder`
   and any 256-bit digest `h`, there exist `(v, r, s)` with `0 < r < curveOrder`,
   `0 < s ≤ curveOrder / 2`, and `Jaune.secp256k1.recover h v r s = some (addressOf sk)`.
-/

namespace Blanc.Chain.Secp256k1

open Jaune

private theorem curveOrder_pos : 0 < secp256k1.curveOrder := by decide
private theorem curveOrder_lt_prime : secp256k1.curveOrder < secp256k1.prime := by decide
private theorem curveOrder_lt_two_pow_256 : secp256k1.curveOrder < 2 ^ 256 := by decide
private theorem prime_pos : 0 < secp256k1.prime := by decide

/-- Extract the low 20 bytes of a 32-byte hash as an Ethereum `Address`. -/
def hashToAddress (w : Hash32) : Address :=
  match Bytes.toAddress? (List.drop 12 w.toBytes) with
  | some a => a
  | none => 0

theorem toAddress?_drop12_eq (w : Hash32) :
    Bytes.toAddress? (List.drop 12 w.toBytes) = some (hashToAddress w) := by
  unfold hashToAddress
  simp only [U256.toBytes, U128.toBytes, UInt64.toBytes, UInt32.toBytes, UInt16.toBytes,
    List.cons_append, List.nil_append, List.drop_succ_cons, List.drop_zero, Bytes.toAddress?]

/-- Ethereum address derived from an affine secp256k1 public key point
(`keccak(x || y)[12..32]`, `0` at infinity). -/
def pointAddress (Q : SecpPt) : Address :=
  match Q with
  | .inf => 0
  | .pt x y _ =>
    hashToAddress (Bytes.keccak (x.val.toU256.toBytes ++ y.val.toU256.toBytes))

/-- Ethereum EOA address for a secret scalar `sk` (`pointAddress (sk • G)`). -/
def addressOf (sk : Nat) : Address :=
  pointAddress (sk • generatorAffine)

/-- Static mathematical predicate: `addr` matches the secp256k1 address derived
from some valid secret scalar `0 < sk < secp256k1.curveOrder`. This expresses
only mathematical address correspondence, not operational key custody, wallet
availability, or on-chain account code status. -/
def IsEoa (addr : Address) : Prop :=
  ∃ sk : Nat, 0 < sk ∧ sk < secp256k1.curveOrder ∧ addressOf sk = addr

private theorem nsmul_G_mod (m : Nat) :
    m • generatorAffine = (m % secp256k1.curveOrder) • generatorAffine := by
  conv_lhs => rw [← Nat.div_add_mod m secp256k1.curveOrder]
  rw [add_nsmul, mul_nsmul, generator_order_eq, nsmul_zero, zero_add]

theorem zmod_nsmul_G {a b : Nat}
    (h : (a : ZMod secp256k1.curveOrder) = (b : ZMod secp256k1.curveOrder)) :
    a • generatorAffine = b • generatorAffine := by
  have hmod : a % secp256k1.curveOrder = b % secp256k1.curveOrder :=
    (ZMod.natCast_eq_natCast_iff' a b secp256k1.curveOrder).mp h
  rw [nsmul_G_mod a, nsmul_G_mod b, hmod]

theorem nsmul_G_ne_zero {k : Nat} (hk0 : 0 < k) (hkn : k < secp256k1.curveOrder) :
    k • generatorAffine ≠ 0 := by
  intro hz
  have hdvd : addOrderOf generatorAffine ∣ k := addOrderOf_dvd_of_nsmul_eq_zero hz
  rw [generator_addOrderOf] at hdvd
  have hle : secp256k1.curveOrder ≤ k := Nat.le_of_dvd hk0 hdvd
  omega

/-- Valid-domain soundness of `Jaune.secp256k1.recover`: given a valid `(r, v)`
selecting curve point `R = (r, ry)` and non-infinity `Q = rCoeff • R + gCoeff • G`,
`recover h v r s` returns `some (pointAddress Q)`. -/
theorem secp256k1_recover_of_witness (h : U256) (v : Bool) (r s : U256)
    (hr0 : 0 < r.toNat) (hrn : r.toNat < secp256k1.curveOrder)
    {ry : Fp} (hrc : ry ^ 2 = (r.toNat : Fp) ^ 3 + 7)
    (hv : ry.val % 2 = v.toNat)
    {qx qy : Fp} {hqc : qy ^ 2 = qx ^ 3 + 7}
    (hQ :
      ((FieldElement.inv (FieldElement.ofNat r.toNat : FieldElement secp256k1.curveOrder) *
          (FieldElement.ofNat s.toNat : FieldElement secp256k1.curveOrder)).val) • AffinePt.pt (r.toNat : Fp) ry hrc +
      (FieldElement.neg
        (FieldElement.inv (FieldElement.ofNat r.toNat : FieldElement secp256k1.curveOrder) *
          (FieldElement.ofNat h.toNat : FieldElement secp256k1.curveOrder))).val • generatorAffine =
      AffinePt.pt qx qy hqc) :
    secp256k1.recover h v r s = some (pointAddress (AffinePt.pt qx qy hqc)) := by
  unfold secp256k1.recover
  simp only [hr0, hrn, and_self, ↓reduceIte]
  let xFe : secp256k1.CoordinateField := FieldElement.ofNat r.toNat
  let ySq : secp256k1.CoordinateField := (xFe * xFe) * xFe + 7
  let yFe : secp256k1.CoordinateField := ⟨ry.val⟩
  have hx_lt : xFe.val < secp256k1.prime := ofNat_lt prime_pos r.toNat
  have hySq_lt : ySq.val < secp256k1.prime := add_lt prime_pos _ _
  have hy_lt : yFe.val < secp256k1.prime := ZMod.val_lt ry
  have hy_zmod : toZMod yFe = ry := ZMod.natCast_zmod_val ry
  have hsq : toZMod ySq = toZMod yFe ^ 2 := by
    rw [hy_zmod, hrc]
    change toZMod ((xFe * xFe) * xFe + FieldElement.ofNat 7) = (r.toNat : Fp) ^ 3 + 7
    rw [toZMod_add, toZMod_mul, toZMod_mul, toZMod_ofNat, toZMod_ofNat]
    ring
  rcases sqrt_selectRoot ySq yFe v hySq_lt hy_lt hsq hv with ⟨root, hsqrt, hsel⟩
  have hx_ne0 : xFe ≠ 0 := by
    intro h0
    have hv0 := congrArg FieldElement.val h0
    have hltp : r.toNat < secp256k1.prime := lt_trans hrn curveOrder_lt_prime
    change r.toNat % secp256k1.prime = 0 % secp256k1.prime at hv0
    rw [Nat.mod_eq_of_lt hltp, Nat.zero_mod] at hv0
    omega
  have hR_valid : JauneAffValid ⟨xFe, yFe⟩ := by
    refine ⟨hx_lt, hy_lt, Or.inr ?_⟩
    change (toZMod yFe) ^ 2 = (toZMod xFe) ^ 3 + 7
    rw [hy_zmod, toZMod_ofNat]
    exact hrc
  have hR_aff : jauneAffToAffine ⟨xFe, yFe⟩ hR_valid = AffinePt.pt (r.toNat : Fp) ry hrc := by
    unfold jauneAffToAffine
    have hnot0 : ¬ (xFe = 0 ∧ yFe = 0) := fun h0 => hx_ne0 h0.1
    simp only [hnot0, ↓reduceDIte, AffinePt.pt_inj]
    exact ⟨toFp_ofNat r.toNat, hy_zmod⟩
  set rInv : FieldElement secp256k1.curveOrder := FieldElement.inv (FieldElement.ofNat r.toNat)
  set sFe : FieldElement secp256k1.curveOrder := FieldElement.ofNat s.toNat
  set hFe : FieldElement secp256k1.curveOrder := FieldElement.ofNat h.toNat
  set rCoeff : Nat := (rInv * sFe).val
  set gCoeff : Nat := (FieldElement.neg (rInv * hFe)).val
  have hrCoeff_lt : rCoeff < 2 ^ 256 :=
    lt_trans (mul_lt curveOrder_pos rInv sFe) curveOrder_lt_two_pow_256
  have hgCoeff_lt : gCoeff < 2 ^ 256 :=
    lt_trans (neg_lt curveOrder_pos (rInv * hFe)) curveOrder_lt_two_pow_256
  rcases jaune_jointMul_sound hR_valid generator_valid hrCoeff_lt hgCoeff_lt with ⟨hqJ_v, hqJ_eq⟩
  rw [hR_aff] at hqJ_eq
  change jauneJacToAffine _ hqJ_v = rCoeff • AffinePt.pt (r.toNat : Fp) ry hrc + gCoeff • generatorAffine at hqJ_eq
  rw [hQ] at hqJ_eq
  rcases jaune_toAffine_coords hqJ_v hqJ_eq with ⟨hnotinf, htoaff⟩
  change Option.bind (secp256k1.sqrt ySq)
    (fun yFst =>
      let y := selectRoot v yFst
      let qJacobian := secp256k1.jointMul ⟨xFe, y⟩ secp256k1.generator rCoeff gCoeff
      if EllipticCurve.Jacobian.isInfinity qJacobian = true then
        do
          none
          let Q : secp256k1.Point := EllipticCurve.Jacobian.toAffine qJacobian
          let hash := Bytes.keccak <| Q.x.val.toU256.toBytes ++ Q.y.val.toU256.toBytes
          Bytes.toAddress? <| List.drop 12 <| hash.toBytes
      else
        let Q : secp256k1.Point := EllipticCurve.Jacobian.toAffine qJacobian
        let hash := Bytes.keccak <| Q.x.val.toU256.toBytes ++ Q.y.val.toU256.toBytes
        Bytes.toAddress? <| List.drop 12 <| hash.toBytes) =
    some (pointAddress (AffinePt.pt qx qy hqc))
  rw [hsqrt, Option.bind_some]
  dsimp only
  rw [hsel, hnotinf]
  simp only [Bool.false_eq_true, ↓reduceIte, htoaff]
  unfold pointAddress
  exact toAddress?_drop12_eq _

/-! ### Two-nonce (`k ∈ {1, 2}`) low-`s` ECDSA signature existence -/

private def gen2Jac : EllipticCurve.Jacobian.Point secp256k1.CoordinateField :=
  EllipticCurve.Jacobian.double (EllipticCurve.Jacobian.ofAffine secp256k1.generator)

private def gen2Aff : secp256k1.Point :=
  EllipticCurve.Jacobian.toAffine (a := (0 : secp256k1.CoordinateField)) (b := 7) gen2Jac

private theorem gen1_x_pos : 0 < secp256k1.generator.x.val := by decide
private theorem gen1_x_lt_n : secp256k1.generator.x.val < secp256k1.curveOrder := by decide
private theorem gen2_x_pos : 0 < gen2Aff.x.val := by decide +kernel
private theorem gen2_x_lt_n : gen2Aff.x.val < secp256k1.curveOrder := by decide +kernel
private theorem gen1_ne_gen2_x : secp256k1.generator.x.val ≠ gen2Aff.x.val := by decide +kernel

private theorem gen1_pt :
    ∃ (y1 : Fp) (hc1 : y1 ^ 2 = (secp256k1.generator.x.val : Fp) ^ 3 + 7),
      1 • generatorAffine = AffinePt.pt (secp256k1.generator.x.val : Fp) y1 hc1 := by
  rw [one_nsmul]
  unfold generatorAffine jauneAffToAffine
  have hnot0 : ¬ (secp256k1.generator.x = 0 ∧ secp256k1.generator.y = 0) := by decide
  simp only [hnot0, ↓reduceDIte]
  exact ⟨toFp secp256k1.generator.y, generator_valid.2.2.resolve_left hnot0, rfl⟩

private theorem gen2_pt :
    ∃ (y2 : Fp) (hc2 : y2 ^ 2 = (gen2Aff.x.val : Fp) ^ 3 + 7),
      2 • generatorAffine = AffinePt.pt (gen2Aff.x.val : Fp) y2 hc2 := by
  rcases jaune_ofAffine_sound generator_valid with ⟨hG, hG_eq⟩
  rcases jaune_double_sound hG with ⟨h2G, h2G_eq⟩
  have h2_eq : jauneJacToAffine gen2Jac h2G = 2 • generatorAffine := by
    change jauneJacToAffine (EllipticCurve.Jacobian.double (EllipticCurve.Jacobian.ofAffine secp256k1.generator)) h2G = _
    rw [h2G_eq, hG_eq, two_nsmul]
    rfl
  have h2_ne0 : 2 • generatorAffine ≠ 0 := nsmul_G_ne_zero (by decide) (by decide)
  cases hpt : 2 • generatorAffine with
  | inf => exact absurd hpt h2_ne0
  | pt x2 y2 hc2 =>
    rw [hpt] at h2_eq
    rcases jaune_toAffine_coords h2G h2_eq with ⟨_, htoaff⟩
    have hx2 : gen2Aff.x.val = x2.val := by
      unfold gen2Aff gen2Jac
      rw [htoaff]
    have hx2_fp : (gen2Aff.x.val : Fp) = x2 := by
      rw [hx2, ZMod.natCast_zmod_val]
    refine ⟨y2, by rw [hx2_fp]; exact hc2, ?_⟩
    simp only [hx2_fp]

private theorem signature_of_nonce {sk k : Nat} (hkn : k < secp256k1.curveOrder)
    (hsk0 : 0 < sk) (hskn : sk < secp256k1.curveOrder)
    (h : U256)
    {rx : Nat} (hrx0 : 0 < rx) (hrxn : rx < secp256k1.curveOrder)
    {ry : Fp} (hrc : ry ^ 2 = (rx : Fp) ^ 3 + 7)
    (hkG : k • generatorAffine = AffinePt.pt (rx : Fp) ry hrc)
    {sRaw : ZMod secp256k1.curveOrder} (hsne : sRaw ≠ 0)
    (heq : (k : ZMod secp256k1.curveOrder) * sRaw =
      (h.toNat : ZMod secp256k1.curveOrder) + (rx : ZMod secp256k1.curveOrder) * (sk : ZMod secp256k1.curveOrder)) :
    ∃ (v : Bool) (r s : U256),
      0 < r.toNat ∧ r.toNat < secp256k1.curveOrder ∧
      0 < s.toNat ∧ s.toNat ≤ secp256k1.curveOrder / 2 ∧
      secp256k1.recover h v r s = some (addressOf sk) := by
  have hQ_ne0 : sk • generatorAffine ≠ 0 := nsmul_G_ne_zero hsk0 hskn
  cases hQ_pt : sk • generatorAffine with
  | inf => exact absurd hQ_pt hQ_ne0
  | pt qx qy hqc =>
    have hrx_lt256 : rx < 2 ^ 256 := lt_trans hrxn curveOrder_lt_two_pow_256
    have hr_toNat : (rx.toU256).toNat = rx := U256.toNat_toU256_of_lt hrx_lt256
    have hrx_zmod_ne : (rx : ZMod secp256k1.curveOrder) ≠ 0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff rx secp256k1.curveOrder).mp hz
      have hle := Nat.le_of_dvd hrx0 hd
      omega
    have hodd_n : secp256k1.curveOrder % 2 = 1 := by decide
    have hrInv_zmod :
        toZMod (FieldElement.inv (FieldElement.ofNat rx : FieldElement secp256k1.curveOrder)) =
          (rx : ZMod secp256k1.curveOrder)⁻¹ := by
      change toZMod ((FieldElement.ofNat rx : FieldElement secp256k1.curveOrder)⁻¹) = _
      rw [toZMod_inv _ (ofNat_lt curveOrder_pos rx), toZMod_ofNat]
    by_cases hlow : sRaw.val ≤ secp256k1.curveOrder / 2
    · have hs_pos : 0 < sRaw.val := by
        by_contra h0
        have hv0 : sRaw.val = 0 := by omega
        exact hsne (by rw [← ZMod.natCast_zmod_val sRaw, hv0, Nat.cast_zero])
      have hs_lt256 : sRaw.val < 2 ^ 256 :=
        lt_trans (ZMod.val_lt sRaw) curveOrder_lt_two_pow_256
      have hs_toNat : (sRaw.val.toU256).toNat = sRaw.val := U256.toNat_toU256_of_lt hs_lt256
      let v : Bool := decide (ry.val % 2 = 1)
      have hv : ry.val % 2 = v.toNat := by
        dsimp only [v]
        by_cases hp : ry.val % 2 = 1
        · rw [hp]; rfl
        · have hp0 : ry.val % 2 = 0 := by omega
          rw [hp0]; rfl
      refine ⟨v, rx.toU256, sRaw.val.toU256,
        by rw [hr_toNat]; exact hrx0,
        by rw [hr_toNat]; exact hrxn,
        by rw [hs_toNat]; exact hs_pos,
        by rw [hs_toNat]; exact hlow, ?_⟩
      have hrec : secp256k1.recover h v rx.toU256 sRaw.val.toU256 =
          some (pointAddress (AffinePt.pt qx qy hqc)) := by
        refine secp256k1_recover_of_witness h v rx.toU256 sRaw.val.toU256
          (by rw [hr_toNat]; exact hrx0) (by rw [hr_toNat]; exact hrxn)
          (ry := ry) (by rw [hr_toNat]; exact hrc) hv ?_
        simp only [hr_toNat, hs_toNat]
        rw [← hkG, ← mul_nsmul, ← add_nsmul, ← hQ_pt]
        apply zmod_nsmul_G
        set rInv : FieldElement secp256k1.curveOrder := FieldElement.inv (FieldElement.ofNat rx)
        set sFe : FieldElement secp256k1.curveOrder := FieldElement.ofNat sRaw.val
        set hFe : FieldElement secp256k1.curveOrder := FieldElement.ofNat h.toNat
        have h1 : (((rInv * sFe).val : Nat) : ZMod secp256k1.curveOrder) =
            (rx : ZMod secp256k1.curveOrder)⁻¹ * sRaw := by
          change toZMod (rInv * sFe) = _
          rw [toZMod_mul, hrInv_zmod, toZMod_ofNat, ZMod.natCast_zmod_val]
        have h2 : (((FieldElement.neg (rInv * hFe)).val : Nat) : ZMod secp256k1.curveOrder) =
            -((rx : ZMod secp256k1.curveOrder)⁻¹ * (h.toNat : ZMod secp256k1.curveOrder)) := by
          change toZMod (-(rInv * hFe)) = _
          rw [toZMod_neg _ (mul_lt curveOrder_pos rInv hFe), toZMod_mul, hrInv_zmod, toZMod_ofNat]
        rw [Nat.cast_add, Nat.cast_mul, h1, h2]
        have hcancel : (rx : ZMod secp256k1.curveOrder)⁻¹ * (rx : ZMod secp256k1.curveOrder) = 1 :=
          inv_mul_cancel₀ hrx_zmod_ne
        calc
          (k : ZMod secp256k1.curveOrder) * ((rx : ZMod secp256k1.curveOrder)⁻¹ * sRaw) +
              -((rx : ZMod secp256k1.curveOrder)⁻¹ * (h.toNat : ZMod secp256k1.curveOrder))
            = (rx : ZMod secp256k1.curveOrder)⁻¹ * ((k : ZMod secp256k1.curveOrder) * sRaw - (h.toNat : ZMod secp256k1.curveOrder)) := by ring
          _ = (rx : ZMod secp256k1.curveOrder)⁻¹ * ((rx : ZMod secp256k1.curveOrder) * (sk : ZMod secp256k1.curveOrder)) := by
              rw [heq]; ring
          _ = ((rx : ZMod secp256k1.curveOrder)⁻¹ * (rx : ZMod secp256k1.curveOrder)) * (sk : ZMod secp256k1.curveOrder) := by ring
          _ = (sk : ZMod secp256k1.curveOrder) := by rw [hcancel, one_mul]
      rw [hrec]
      unfold addressOf
      rw [hQ_pt]
    · let sNeg : ZMod secp256k1.curveOrder := -sRaw
      have hs_lt_n : sRaw.val < secp256k1.curveOrder := ZMod.val_lt sRaw
      have hsNeg_val : sNeg.val = secp256k1.curveOrder - sRaw.val := by
        have hpos : sRaw.val ≠ 0 := by omega
        have : sNeg = ((secp256k1.curveOrder - sRaw.val : Nat) : ZMod secp256k1.curveOrder) := by
          dsimp only [sNeg]
          rw [Nat.cast_sub hs_lt_n.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
        rw [this, ZMod.val_natCast_of_lt (by omega)]
      have hsNeg_pos : 0 < sNeg.val := by omega
      have hsNeg_low : sNeg.val ≤ secp256k1.curveOrder / 2 := by omega
      have hsNeg_lt256 : sNeg.val < 2 ^ 256 := lt_trans (ZMod.val_lt sNeg) curveOrder_lt_two_pow_256
      have hsNeg_toNat : (sNeg.val.toU256).toNat = sNeg.val := U256.toNat_toU256_of_lt hsNeg_lt256
      have hrc_neg : (-ry) ^ 2 = (rx : Fp) ^ 3 + 7 := by rw [neg_sq]; exact hrc
      have hnkG : (secp256k1.curveOrder - k) • generatorAffine = AffinePt.pt (rx : Fp) (-ry) hrc_neg := by
        have hsum : (secp256k1.curveOrder - k) • generatorAffine + k • generatorAffine = 0 := by
          rw [← add_nsmul, Nat.sub_add_cancel hkn.le, generator_order_eq]
        have hneg : (secp256k1.curveOrder - k) • generatorAffine = -(k • generatorAffine) :=
          eq_neg_of_add_eq_zero_left hsum
        rw [hneg, hkG, AffinePt.neg_pt]
      let v : Bool := decide ((-ry).val % 2 = 1)
      have hv : (-ry).val % 2 = v.toNat := by
        dsimp only [v]
        by_cases hp : (-ry).val % 2 = 1
        · rw [hp]; rfl
        · have hp0 : (-ry).val % 2 = 0 := by omega
          rw [hp0]; rfl
      refine ⟨v, rx.toU256, sNeg.val.toU256,
        by rw [hr_toNat]; exact hrx0,
        by rw [hr_toNat]; exact hrxn,
        by rw [hsNeg_toNat]; exact hsNeg_pos,
        by rw [hsNeg_toNat]; exact hsNeg_low, ?_⟩
      have hrec : secp256k1.recover h v rx.toU256 sNeg.val.toU256 =
          some (pointAddress (AffinePt.pt qx qy hqc)) := by
        refine secp256k1_recover_of_witness h v rx.toU256 sNeg.val.toU256
          (by rw [hr_toNat]; exact hrx0) (by rw [hr_toNat]; exact hrxn)
          (ry := -ry) (by rw [hr_toNat]; exact hrc_neg) hv ?_
        simp only [hr_toNat, hsNeg_toNat]
        rw [← hnkG, ← mul_nsmul, ← add_nsmul, ← hQ_pt]
        apply zmod_nsmul_G
        set rInv : FieldElement secp256k1.curveOrder := FieldElement.inv (FieldElement.ofNat rx)
        set sNegFe : FieldElement secp256k1.curveOrder := FieldElement.ofNat sNeg.val
        set hFe : FieldElement secp256k1.curveOrder := FieldElement.ofNat h.toNat
        have h1 : (((rInv * sNegFe).val : Nat) : ZMod secp256k1.curveOrder) =
            (rx : ZMod secp256k1.curveOrder)⁻¹ * (-sRaw) := by
          change toZMod (rInv * sNegFe) = _
          rw [toZMod_mul, hrInv_zmod, toZMod_ofNat, ZMod.natCast_zmod_val]
        have h2 : (((FieldElement.neg (rInv * hFe)).val : Nat) : ZMod secp256k1.curveOrder) =
            -((rx : ZMod secp256k1.curveOrder)⁻¹ * (h.toNat : ZMod secp256k1.curveOrder)) := by
          change toZMod (-(rInv * hFe)) = _
          rw [toZMod_neg _ (mul_lt curveOrder_pos rInv hFe), toZMod_mul, hrInv_zmod, toZMod_ofNat]
        have hnk_zmod : ((secp256k1.curveOrder - k : Nat) : ZMod secp256k1.curveOrder) =
            -(k : ZMod secp256k1.curveOrder) := by
          rw [Nat.cast_sub hkn.le, ZMod.natCast_self, zero_sub]
        rw [Nat.cast_add, Nat.cast_mul, h1, h2, hnk_zmod]
        have hcancel : (rx : ZMod secp256k1.curveOrder)⁻¹ * (rx : ZMod secp256k1.curveOrder) = 1 :=
          inv_mul_cancel₀ hrx_zmod_ne
        calc
          -(k : ZMod secp256k1.curveOrder) * ((rx : ZMod secp256k1.curveOrder)⁻¹ * (-sRaw)) +
              -((rx : ZMod secp256k1.curveOrder)⁻¹ * (h.toNat : ZMod secp256k1.curveOrder))
            = (rx : ZMod secp256k1.curveOrder)⁻¹ * ((k : ZMod secp256k1.curveOrder) * sRaw - (h.toNat : ZMod secp256k1.curveOrder)) := by ring
          _ = (rx : ZMod secp256k1.curveOrder)⁻¹ * ((rx : ZMod secp256k1.curveOrder) * (sk : ZMod secp256k1.curveOrder)) := by
              rw [heq]; ring
          _ = ((rx : ZMod secp256k1.curveOrder)⁻¹ * (rx : ZMod secp256k1.curveOrder)) * (sk : ZMod secp256k1.curveOrder) := by ring
          _ = (sk : ZMod secp256k1.curveOrder) := by rw [hcancel, one_mul]
      rw [hrec]
      unfold addressOf
      rw [hQ_pt]

/-- Universal EIP-2 low-`s` ECDSA signature existence: for any valid secret
scalar `0 < sk < secp256k1.curveOrder` and any 256-bit digest `h`, there exists
a valid signature `(v, r, s)` (`0 < r < n`, `0 < s ≤ n / 2`) from which
`Jaune.secp256k1.recover` recovers `addressOf sk`.

**Security warning:** The proof constructs a witness using the fixed candidate
nonces `k ∈ {1, 2}` solely to establish mathematical existence. Fixed or reused
nonces completely break ECDSA secrecy and must never be used to produce real
signatures. -/
theorem exists_ecdsa_signature {sk : Nat} (hsk0 : 0 < sk) (hskn : sk < secp256k1.curveOrder)
    (h : U256) :
    ∃ (v : Bool) (r s : U256),
      0 < r.toNat ∧ r.toNat < secp256k1.curveOrder ∧
      0 < s.toNat ∧ s.toNat ≤ secp256k1.curveOrder / 2 ∧
      secp256k1.recover h v r s = some (addressOf sk) := by
  let s1 : ZMod secp256k1.curveOrder :=
    (h.toNat : ZMod secp256k1.curveOrder) +
      (secp256k1.generator.x.val : ZMod secp256k1.curveOrder) * (sk : ZMod secp256k1.curveOrder)
  by_cases hs1 : s1 ≠ 0
  · rcases gen1_pt with ⟨y1, hc1, h1G⟩
    exact signature_of_nonce (k := 1) (by decide) hsk0 hskn h
      gen1_x_pos gen1_x_lt_n hc1 h1G hs1 (by simp only [Nat.cast_one, one_mul, s1])
  · have hs1 : s1 = 0 := not_ne_iff.mp hs1
    rcases gen2_pt with ⟨y2, hc2, h2G⟩
    have h2_ne0 : (2 : ZMod secp256k1.curveOrder) ≠ 0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff 2 secp256k1.curveOrder).mp
        (by simpa only [Nat.cast_ofNat] using hz)
      exact absurd (Nat.le_of_dvd (by decide) hd) (by decide)
    let s2 : ZMod secp256k1.curveOrder :=
      (2 : ZMod secp256k1.curveOrder)⁻¹ *
        ((h.toNat : ZMod secp256k1.curveOrder) +
          (gen2Aff.x.val : ZMod secp256k1.curveOrder) * (sk : ZMod secp256k1.curveOrder))
    have hsk_ne0 : (sk : ZMod secp256k1.curveOrder) ≠ 0 := by
      intro hz
      have hd := (ZMod.natCast_eq_zero_iff sk secp256k1.curveOrder).mp hz
      have hle := Nat.le_of_dvd hsk0 hd
      omega
    have hx_ne : (gen2Aff.x.val : ZMod secp256k1.curveOrder) ≠
        (secp256k1.generator.x.val : ZMod secp256k1.curveOrder) := by
      intro heq
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast_of_lt gen2_x_lt_n, ZMod.val_natCast_of_lt gen1_x_lt_n] at hval
      exact gen1_ne_gen2_x hval.symm
    have hs2_ne0 : s2 ≠ 0 := by
      intro hz
      have hmul : (2 : ZMod secp256k1.curveOrder) * s2 = 0 := by rw [hz, mul_zero]
      have hlin : (h.toNat : ZMod secp256k1.curveOrder) +
          (gen2Aff.x.val : ZMod secp256k1.curveOrder) * (sk : ZMod secp256k1.curveOrder) = 0 := by
        dsimp only [s2] at hmul
        rw [← mul_assoc, mul_inv_cancel₀ h2_ne0, one_mul] at hmul
        exact hmul
      have hdiff : ((gen2Aff.x.val : ZMod secp256k1.curveOrder) -
          (secp256k1.generator.x.val : ZMod secp256k1.curveOrder)) *
          (sk : ZMod secp256k1.curveOrder) = 0 := by
        linear_combination hlin - hs1
      rcases mul_eq_zero.mp hdiff with hdx | hskz
      · exact hx_ne (sub_eq_zero.mp hdx)
      · exact hsk_ne0 hskz
    have h2s2 : ((2 : Nat) : ZMod secp256k1.curveOrder) * s2 =
        (h.toNat : ZMod secp256k1.curveOrder) +
          (gen2Aff.x.val : ZMod secp256k1.curveOrder) * (sk : ZMod secp256k1.curveOrder) := by
      dsimp only [s2]
      rw [Nat.cast_ofNat, ← mul_assoc, mul_inv_cancel₀ h2_ne0, one_mul]
    exact signature_of_nonce (k := 2) (by decide) hsk0 hskn h
      gen2_x_pos gen2_x_lt_n hc2 h2G hs2_ne0 h2s2

end Blanc.Chain.Secp256k1
