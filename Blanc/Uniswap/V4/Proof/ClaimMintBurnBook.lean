import Blanc.Uniswap.V4.Proof.ClaimTransferBook
import Blanc.Uniswap.V4.Proof.SegmentClear
import Blanc.Lift.WordBits

/-!
# Claim mint/burn book identity (`mint` and `burn`)

Shared accounting bridge for the two ERC-6909 claim supply-changing PoolManager selectors
(`mint(address,uint256,uint256)` and `burn(address,uint256,uint256)`):
- Transient delta updates `delta(caller, cur)` by `deltaWord` (`-amount` in `mint`, `+amount` in `burn`)
  via a checked signed `int256` addition, updating `NonzeroDeltaCount` accordingly.
- Persistent storage updates `claimBalance(cur, owner)` (and optionally typed permission slots in
  `burn`), preserving `(claimBalance cur owner : Int) + delta caller cur` and all other slots.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.V4 Blanc.Chain

/-- Combined transient and persistent world effect of deployed ERC-6909 `mint` (`deltaWord = 0 - amount`)
or `burn` (`deltaWord = amount`). -/
structure ClaimMintBurnWorldEffect (T : List Bytes) (caller owner cur : Address) (deltaWord : U256)
    (w w' : World) : Prop where
  unlocked : tload manager w unlockedSlot ≠ 0
  ownerInner : claimInnerPre owner ∈ T
  ownerOuter : claimOuterPre owner cur ∈ T
  deltaHashed : deltaWord ≠ 0 → deltaPre caller cur ∈ T
  otherAcct : ∀ a, a ≠ manager → w'.transientStorage.getD a .empty = w.transientStorage.getD a .empty
  slotVal : (w'.transientStorage.getD manager .empty).get (Nat.toU256 (hashSlot (deltaPre caller cur) 0)) =
    (w.transientStorage.getD manager .empty).get (Nat.toU256 (hashSlot (deltaPre caller cur) 0)) + deltaWord
  intAdd : Blanc.CL.wrapI 256
      (((w.transientStorage.getD manager .empty).get (Nat.toU256 (hashSlot (deltaPre caller cur) 0)) +
          deltaWord).toNat) =
    Blanc.CL.wrapI 256
      ((w.transientStorage.getD manager .empty).get (Nat.toU256 (hashSlot (deltaPre caller cur) 0))).toNat +
      Blanc.CL.wrapI 256 deltaWord.toNat
  countVal : (w'.transientStorage.getD manager .empty).get (Nat.toU256 countSlot) =
    (w.transientStorage.getD manager .empty).get (Nat.toU256 countSlot) +
      (if (w.transientStorage.getD manager .empty).get (Nat.toU256 (hashSlot (deltaPre caller cur) 0)) +
          deltaWord ≠ 0 then 1 else 0) -
      (if (w.transientStorage.getD manager .empty).get (Nat.toU256 (hashSlot (deltaPre caller cur) 0)) ≠ 0
        then 1 else 0)
  otherTransient : ∀ k, k ≠ Nat.toU256 (hashSlot (deltaPre caller cur) 0) → k ≠ Nat.toU256 countSlot →
    (w'.transientStorage.getD manager .empty).get k = (w.transientStorage.getD manager .empty).get k
  claimDeltaEq : (claimBalance w' cur owner : Int) + delta w' caller cur =
    (claimBalance w cur owner : Int) + delta w caller cur
  otherPersistent : ∀ k < 2 ^ 256, k ≠ hashSlot (claimOuterPre owner cur) 0 →
    ¬ ClaimPermissionSlot T k → sload manager w' k = sload manager w k

private theorem tload_eq_nat (k : Nat) (w : World) :
    tload manager w k = ((w.transientStorage.getD manager .empty).get (Nat.toU256 k)).toNat := rfl

private theorem offset_max_mem : 2 ^ 256 - 1 ∈ slotOffsets := by
  unfold slotOffsets
  simp only [List.mem_append, List.mem_singleton, or_true]

private theorem const_mem_of_name (s : String) (h : s ∈ ["Unlocked", "NonzeroDeltaCount", "Currency", "ReservesOf"]) :
    asciiBytes s ∈ constantPres := by
  unfold constantPres
  exact List.mem_map.mpr ⟨s, h, rfl⟩

private theorem u256_zero_ne_count {T : List Bytes} (apart : PreApart (T ++ constantPres)) {caller cur : Address}
    (mem : deltaPre caller cur ∈ T) : hashSlot (deltaPre caller cur) 0 ≠ countSlot :=
  clear_delta_ne_const apart mem (const_mem_of_name "NonzeroDeltaCount" (by decide))

private theorem transient_tload_other {T : List Bytes} {caller owner cur : Address} {deltaWord : U256}
    {w w' : World} (effect : ClaimMintBurnWorldEffect T caller owner cur deltaWord w w')
    {k : Nat} (hk : k < 2 ^ 256)
    (hneD : k ≠ hashSlot (deltaPre caller cur) 0) (hneC : k ≠ countSlot) :
    tload manager w' k = tload manager w k := by
  have hd : Nat.toU256 k ≠ Nat.toU256 (hashSlot (deltaPre caller cur) 0) := by
    intro eq
    apply hneD
    have h := congrArg U256.toNat eq
    rwa [U256.toNat_toU256_of_lt hk, U256.toNat_toU256_of_lt (hashSlot_lt _ _)] at h
  have hc : Nat.toU256 k ≠ Nat.toU256 countSlot := by
    intro eq
    apply hneC
    have h := congrArg U256.toNat eq
    have hc_lt : countSlot < 2 ^ 256 := by unfold countSlot stringSlot; exact Nat.mod_lt _ (by decide)
    rwa [U256.toNat_toU256_of_lt hk, U256.toNat_toU256_of_lt hc_lt] at h
  rw [tload_eq_nat k w', tload_eq_nat k w, effect.otherTransient (Nat.toU256 k) hd hc]

private theorem stringSlot_lt (s : String) : stringSlot s < 2 ^ 256 := by
  unfold stringSlot
  exact Nat.mod_lt _ (by decide)

private theorem u256_add_one_sub_one (c : U256) : c + 1 - 1 = c := by
  apply U256.toNat_inj
  rw [U256.toNat_sub, Nat.lowBits_eq, Blanc.Lift.WordBits.toNat_add_lt]
  have hc := c.toNat_lt
  have h1 : (1 : U256).toNat = 1 := by decide
  rw [h1]
  omega

private theorem transient_tload_of_zero {T : List Bytes} {caller owner cur : Address} {w w' : World}
    (effect : ClaimMintBurnWorldEffect T caller owner cur 0 w w') {k : Nat} (hk : k < 2 ^ 256) :
    tload manager w' k = tload manager w k := by
  by_cases hD : k = hashSlot (deltaPre caller cur) 0
  · subst hD
    rw [tload_eq_nat _ w', tload_eq_nat _ w, effect.slotVal, U256.add_zero]
  · by_cases hC : k = countSlot
    · rw [hC, tload_eq_nat countSlot w', tload_eq_nat countSlot w, effect.countVal, U256.add_zero]
      by_cases h0 : (w.transientStorage.getD manager .empty).get (Nat.toU256 (hashSlot (deltaPre caller cur) 0)) = 0
      · rw [ite_eq_right (not_not.mpr h0), U256.add_zero, U256.sub_zero]
      · rw [ite_eq_left h0, u256_add_one_sub_one]
    · exact transient_tload_other effect hk hD hC

private theorem transient_tload_const {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {caller owner cur : Address} {deltaWord : U256} {w w' : World}
    (effect : ClaimMintBurnWorldEffect T caller owner cur deltaWord w w')
    (s : String) (hs : s = "Unlocked" ∨ s = "Currency" ∨ s = "ReservesOf") :
    tload manager w' (stringSlot s) = tload manager w (stringSlot s) := by
  have slt : stringSlot s < 2 ^ 256 := by unfold stringSlot; exact Nat.mod_lt _ (by decide)
  by_cases h0 : deltaWord = 0
  · subst h0
    exact transient_tload_of_zero effect slt
  · have hmem := effect.deltaHashed h0
    have hs_mem : asciiBytes s ∈ constantPres :=
      const_mem_of_name s (by rcases hs with rfl | rfl | rfl <;> decide)
    have hcnt_mem : asciiBytes "NonzeroDeltaCount" ∈ constantPres :=
      const_mem_of_name "NonzeroDeltaCount" (by decide)
    have hneD : stringSlot s ≠ hashSlot (deltaPre caller cur) 0 :=
      (clear_delta_ne_const apart hmem hs_mem).symm
    have hneC : stringSlot s ≠ countSlot := by
      intro eq
      have same := (apart.1 _ (List.mem_append_right _ hs_mem) _ (List.mem_append_right _ hcnt_mem)
        _ offset_max_mem _ offset_max_mem eq).1
      have lengths := congrArg List.length same
      rcases hs with rfl | rfl | rfl <;> exact absurd lengths (by unfold asciiBytes; decide +kernel)
    exact transient_tload_other effect slt hneD hneC

private theorem claimOuterPre_shape (owner cur : Address) :
    claimOuterPre owner cur = mapPre cur.toU256.toBytes (hashSlot (claimInnerPre owner) 0) := by
  rw [← claimWordPre_currency]
  unfold claimWordPre
  rw [hashSlot_zero_eq_keccakN]

private theorem nonClaim_ne_claimOuter {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {owner cur : Address} (oi : claimInnerPre owner ∈ T) (oo : claimOuterPre owner cur ∈ T)
    {x : Bytes} (hx : x ∈ T) (j : Nat) (off : j < 8)
    (nc : (∃ key, x = poolPre key) ∨ (∃ c, x = feesPre c) ∨
      ∃ key lane, 0 < lane ∧ lane < 8 ∧ poolPre key ∈ T ∧ ∃ w, w.length = 32 ∧
        x = mapPre w ((poolBase key + lane) % 2 ^ 256)) :
    hashSlot x j ≠ hashSlot (claimOuterPre owner cur) 0 := by
  have jMem : j ∈ slotOffsets := mem_slotOffsets off
  have zeroMem : 0 ∈ slotOffsets := mem_slotOffsets (by decide)
  have outerShape := claimOuterPre_shape owner cur
  intro eq
  rcases nc with ⟨key, rfl⟩ | ⟨c, rfl⟩ | ⟨key, lane, hpos, hhi, base, w, width, rfl⟩
  · have same := apart.1 _ (List.mem_append_left _ hx) _ (List.mem_append_left _ oo) _ jMem _ zeroMem eq
    have hb : hashSlot (claimInnerPre owner) 0 = 6 := by
      rw [outerShape] at same
      exact mapPre_base_eq (U256.length_toBytes _) (U256.length_toBytes _)
        (hashSlot_lt _ _) (by decide) same.1.symm
    exact apart.2 _ (List.mem_append_left _ oi) 0 zeroMem 6 (by decide) hb
  · have same := apart.1 _ (List.mem_append_left _ hx) _ (List.mem_append_left _ oo) _ jMem _ zeroMem eq
    have hb : hashSlot (claimInnerPre owner) 0 = 1 := by
      rw [outerShape] at same
      exact mapPre_base_eq (U256.length_toBytes _) (U256.length_toBytes _)
        (hashSlot_lt _ _) (by decide) same.1.symm
    exact apart.2 _ (List.mem_append_left _ oi) 0 zeroMem 1 (by decide) hb
  · have same := apart.1 _ (List.mem_append_left _ hx) _ (List.mem_append_left _ oo) _ jMem _ zeroMem eq
    rw [outerShape] at same
    have hb : (poolBase key + lane) % 2 ^ 256 = hashSlot (claimInnerPre owner) 0 :=
      mapPre_base_eq width (U256.length_toBytes _)
        (Nat.mod_lt _ (by decide)) (hashSlot_lt _ _) same.1
    rw [poolBase_add] at hb
    have parentEq := (apart.1 _ (List.mem_append_left _ base) _ (List.mem_append_left _ oi)
      _ (mem_slotOffsets (by omega)) _ zeroMem hb).2
    omega

private theorem accounting_keep_nonClaim {T : List Bytes} {caller owner cur : Address}
    {deltaWord : U256} {w w' : World} (effect : ClaimMintBurnWorldEffect T caller owner cur deltaWord w w')
    (apart : PreApart (T ++ constantPres))
    {x : Bytes} (hx : x ∈ T) (rec : AccountingRecord T x) (j : Nat) (off : j < 8)
    (hnot : x ≠ claimOuterPre owner cur ∨ j ≠ 0) :
    sload manager w' (hashSlot x j) = sload manager w (hashSlot x j) := by
  have jlt : hashSlot x j < 2 ^ 256 := hashSlot_lt _ _
  have notPerm : ¬ ClaimPermissionSlot T (hashSlot x j) := by
    cases rec with
    | pool key => exact ClaimPermissionSlot.not_plain_mapping apart (U256.length_toBytes _) (by decide) hx off
    | tick key t seen =>
      exact ClaimPermissionSlot.not_pool_mapping apart seen (by decide) (by decide) (U256.length_toBytes _) hx off
    | bitmap key i seen =>
      exact ClaimPermissionSlot.not_pool_mapping apart seen (by decide) (by decide) (U256.length_toBytes _) hx off
    | position p seen =>
      exact ClaimPermissionSlot.not_pool_mapping apart seen (by decide) (by decide) (U256.length_toBytes _) hx off
    | fees c => exact ClaimPermissionSlot.not_plain_mapping apart (U256.length_toBytes _) (by decide) hx off
    | claim a c seen => exact ClaimPermissionSlot.not_claim apart seen hx off
  have neClaim : hashSlot x j ≠ hashSlot (claimOuterPre owner cur) 0 := by
    cases rec with
    | pool key => exact nonClaim_ne_claimOuter apart effect.ownerInner effect.ownerOuter hx j off (Or.inl ⟨key, rfl⟩)
    | tick key t seen =>
      exact nonClaim_ne_claimOuter apart effect.ownerInner effect.ownerOuter hx j off
        (Or.inr (Or.inr ⟨key, 4, by decide, by decide, seen, _, U256.length_toBytes _, rfl⟩))
    | bitmap key i seen =>
      exact nonClaim_ne_claimOuter apart effect.ownerInner effect.ownerOuter hx j off
        (Or.inr (Or.inr ⟨key, 5, by decide, by decide, seen, _, U256.length_toBytes _, rfl⟩))
    | position p seen =>
      exact nonClaim_ne_claimOuter apart effect.ownerInner effect.ownerOuter hx j off
        (Or.inr (Or.inr ⟨p.key, 6, by decide, by decide, seen, _, U256.length_toBytes _, rfl⟩))
    | fees c => exact nonClaim_ne_claimOuter apart effect.ownerInner effect.ownerOuter hx j off (Or.inr (Or.inl ⟨c, rfl⟩))
    | claim a c seen =>
      intro eq
      have same := apart.1 _ (List.mem_append_left _ hx) _ (List.mem_append_left _ effect.ownerOuter)
        _ (mem_slotOffsets off) _ (mem_slotOffsets (by decide)) eq
      have ha_outer : claimWordPre a c.toU256 ∈ T := by rw [claimWordPre_currency]; exact hx
      have ho_outer : claimWordPre owner cur.toU256 ∈ T := by
        rw [claimWordPre_currency]; exact effect.ownerOuter
      have hsame : hashSlot (claimWordPre a c.toU256) 0 = hashSlot (claimWordPre owner cur.toU256) 0 := by
        rw [claimWordPre_currency, claimWordPre_currency, same.1]
      have hc := claimWord_slot_eq apart seen effect.ownerInner ha_outer ho_outer hsame
      rcases hc with ⟨ha_eq, hc'⟩
      have ceq : c = cur := by
        have := congrArg U256.toAddress hc'
        rwa [toAddress_toU256, toAddress_toU256] at this
      subst ceq
      rcases hnot with hne | hne
      · exact hne (by rw [ha_eq])
      · exact hne same.2
  exact effect.otherPersistent _ jlt neClaim notPerm

private theorem count_ite_mod (a : U256) (b1 b0 : Bool) :
    (((a + (if b1 then 1 else 0) - (if b0 then 1 else 0) : U256).toNat : Int) - (a.toNat : Int)) % 2 ^ 256 =
      ((if b1 then (1 : Int) else 0) - (if b0 then (1 : Int) else 0)) % 2 ^ 256 := by
  have ha := a.toNat_lt
  have h1 : (1 : U256).toNat = 1 := by decide
  cases b1 <;> cases b0
  · simp only [Bool.false_eq_true, ↓reduceIte, U256.add_zero, U256.sub_zero, sub_self]
  · simp only [Bool.false_eq_true, ↓reduceIte, U256.add_zero, zero_sub]
    rw [U256.toNat_sub, Nat.lowBits_eq, h1]
    by_cases hz : a.toNat = 0
    · rw [hz]; omega
    · have hlt : 1 ≤ a.toNat := by omega
      rw [show (2 ^ 256 + a.toNat - 1) % 2 ^ 256 = a.toNat - 1 from by omega]
      omega
  · simp only [↓reduceIte, Bool.false_eq_true, U256.sub_zero, sub_zero]
    rw [Blanc.Lift.WordBits.toNat_add_lt, h1]
    by_cases hlt : a.toNat + 1 < 2 ^ 256
    · rw [Nat.mod_eq_of_lt hlt]; omega
    · have heq : a.toNat + 1 = 2 ^ 256 := by omega
      rw [heq, Nat.mod_self]; omega
  · simp only [↓reduceIte, sub_self, Int.zero_emod]
    have hc : a + 1 - 1 = a := by
      apply U256.toNat_inj
      rw [U256.toNat_sub, Nat.lowBits_eq, Blanc.Lift.WordBits.toNat_add_lt, h1]
      omega
    rw [hc, sub_self, Int.zero_emod]

private theorem count_ite_mod_prop (a : U256) (P Q : Prop) [Decidable P] [Decidable Q] :
    (((a + (if P then (1 : U256) else 0) - (if Q then (1 : U256) else 0) : U256).toNat : Int) -
      (a.toNat : Int)) % 2 ^ 256 =
      ((if P then (1 : Int) else 0) - (if Q then (1 : Int) else 0)) % 2 ^ 256 := by
  by_cases hP : P <;> by_cases hQ : Q
  · have h := count_ite_mod a true true
    simp only [↓reduceIte] at h
    rw [ite_eq_left hP, ite_eq_left hQ, ite_eq_left hP, ite_eq_left hQ]
    exact h
  · have h := count_ite_mod a true false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [ite_eq_left hP, ite_eq_right hQ, ite_eq_left hP, ite_eq_right hQ]
    exact h
  · have h := count_ite_mod a false true
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [ite_eq_right hP, ite_eq_left hQ, ite_eq_right hP, ite_eq_left hQ]
    exact h
  · have h := count_ite_mod a false false
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    rw [ite_eq_right hP, ite_eq_right hQ, ite_eq_right hP, ite_eq_right hQ]
    exact h

private theorem filter_nodup_toggle {l : List Bytes} (hl : l.Nodup) {x : Bytes} (hx : x ∈ l)
    {p q : Bytes → Bool} (hother : ∀ y ∈ l, y ≠ x → p y = q y) :
    ((l.filter p).length : Int) - ((l.filter q).length : Int) =
      (if p x = true then (1 : Int) else 0) - (if q x = true then (1 : Int) else 0) := by
  induction l with
  | nil => cases hx
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hx with rfl | hx'
    · have hrest : rest.filter p = rest.filter q :=
        List.filter_congr fun y hy => hother y (List.mem_cons_of_mem _ hy) (fun h => hl.1 (h ▸ hy))
      simp only [List.filter_cons, hrest]
      cases hp : p x <;> cases hq : q x <;> simp only [List.length_cons, Nat.cast_add, Nat.cast_one,
        ite_true, ite_false, Bool.false_eq_true] <;> omega
    · have ha : a ≠ x := fun h => hl.1 (h ▸ hx')
      have hpa : p a = q a := hother a List.mem_cons_self ha
      have ih' := ih hl.2 hx' fun y hy hne => hother y (List.mem_cons_of_mem _ hy) hne
      simp only [List.filter_cons, hpa]
      cases hqa : q a
      · simp only [Bool.false_eq_true, ↓reduceIte]; omega
      · simp only [↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one]; omega

private theorem filter_deltaPres_toggle {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {caller owner cur : Address} {deltaWord : U256} {w w' : World}
    (effect : ClaimMintBurnWorldEffect T caller owner cur deltaWord w w')
    (mem : deltaPre caller cur ∈ T) :
    ((nonzeroDeltas T w' : Int) - (nonzeroDeltas T w : Int)) % 2 ^ 256 =
      ((if (w.transientStorage.getD manager .empty).get (Nat.toU256 (hashSlot (deltaPre caller cur) 0)) +
          deltaWord ≠ 0 then (1 : Int) else 0) -
        (if (w.transientStorage.getD manager .empty).get (Nat.toU256 (hashSlot (deltaPre caller cur) 0)) ≠ 0
          then (1 : Int) else 0)) % 2 ^ 256 := by
  have hmem : deltaPre caller cur ∈ deltaPresOf T := mem_deltaPresOf_of mem rfl
  have hd_lt : hashSlot (deltaPre caller cur) 0 < 2 ^ 256 := hashSlot_lt _ _
  have hother : ∀ y ∈ deltaPresOf T, y ≠ deltaPre caller cur →
      decide (tload manager w' (hashSlot y 0) ≠ 0) = decide (tload manager w (hashSlot y 0) ≠ 0) := by
    intro y hy hne
    have hyT := (mem_deltaPresOf_iff.mp hy).1
    have hyl := (mem_deltaPresOf_iff.mp hy).2
    have hneD : hashSlot y 0 ≠ hashSlot (deltaPre caller cur) 0 := by
      intro eq
      apply hne
      exact (apart.1 _ (List.mem_append_left _ hyT) _ (List.mem_append_left _ mem)
        0 (mem_slotOffsets (by decide)) 0 (mem_slotOffsets (by decide)) eq).1
    have hneC : hashSlot y 0 ≠ countSlot := by
      intro eq
      have countMem : asciiBytes "NonzeroDeltaCount" ∈ constantPres :=
        const_mem_of_name "NonzeroDeltaCount" (by decide)
      have same := (apart.1 _ (List.mem_append_left _ hyT) _ (List.mem_append_right _ countMem)
        0 (mem_slotOffsets (by decide)) (2 ^ 256 - 1) offset_max_mem eq).1
      exact not_const hyl.1 (same ▸ countMem)
    rw [transient_tload_other effect (hashSlot_lt _ _) hneD hneC]
  have hfilt : ((nonzeroDeltas T w' : Int) - (nonzeroDeltas T w : Int)) =
      (if decide (tload manager w' (hashSlot (deltaPre caller cur) 0) ≠ 0) = true then (1 : Int) else 0) -
      (if decide (tload manager w (hashSlot (deltaPre caller cur) 0) ≠ 0) = true then (1 : Int) else 0) :=
    filter_nodup_toggle (List.nodup_dedup _) hmem hother
  rw [hfilt]
  have hw' : decide (tload manager w' (hashSlot (deltaPre caller cur) 0) ≠ 0) =
      decide ((w.transientStorage.getD manager .empty).get (Nat.toU256 (hashSlot (deltaPre caller cur) 0)) +
        deltaWord ≠ 0) := by
    rw [tload_eq_nat _ w', effect.slotVal]
    apply decide_eq_decide.mpr
    constructor
    · intro h eq; apply h; rw [eq]; rfl
    · intro h eq; apply h; exact U256.toNat_inj _ _ eq
  have hw : decide (tload manager w (hashSlot (deltaPre caller cur) 0) ≠ 0) =
      decide ((w.transientStorage.getD manager .empty).get (Nat.toU256 (hashSlot (deltaPre caller cur) 0)) ≠ 0) := by
    rw [tload_eq_nat _ w]
    apply decide_eq_decide.mpr
    constructor
    · intro h eq; apply h; rw [eq]; rfl
    · intro h eq; apply h; exact U256.toNat_inj _ _ eq
  rw [hw', hw]
  simp only [decide_eq_true_eq]

/-- Persistent pool refinement across `ClaimMintBurnWorldEffect`. -/
private theorem ClaimMintBurnWorldEffect.rel {S new : List Bytes} {G : Ghost} {caller owner cur : Address}
    {deltaWord : U256} {w w' : World}
    (effect : ClaimMintBurnWorldEffect (S ++ new) caller owner cur deltaWord w w')
    (apart : PreApart (S ++ new ++ constantPres))
    (fresh : FreshZero S new w)
    (parse : ParseZero S (S ++ new) w)
    (related : RelOn S w G) :
    RelOn (S ++ new) w' (extendGhost S G) := by
  let T := S ++ new
  have hsub : ∀ x ∈ S, x ∈ T := fun x hx => List.mem_append_left _ hx
  have hf : FreshIn S T w := fun x hx notS => fresh x ((List.mem_append.mp hx).resolve_left notS) notS
  have related' : RelOn T w (extendGhost S G) := relOn_extend hsub hf parse related
  have hkeepPool : ∀ {x : Bytes} (hx : x ∈ T) (rec : AccountingRecord T x) (j : Nat) (off : j < 8),
      ((∃ key, x = poolPre key) ∨
        ∃ key lane, 0 < lane ∧ lane < 8 ∧ poolPre key ∈ T ∧ ∃ w0, w0.length = 32 ∧
          x = mapPre w0 ((poolBase key + lane) % 2 ^ 256)) →
      sload manager w' (hashSlot x j) = sload manager w (hashSlot x j) := by
    intro x hx rec j off nc
    have hnc : (∃ key, x = poolPre key) ∨ (∃ c, x = feesPre c) ∨
        ∃ key lane, 0 < lane ∧ lane < 8 ∧ poolPre key ∈ T ∧ ∃ w0, w0.length = 32 ∧
          x = mapPre w0 ((poolBase key + lane) % 2 ^ 256) := by
      rcases nc with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)
    exact accounting_keep_nonClaim effect apart hx rec j off (Or.inl fun eq =>
      nonClaim_ne_claimOuter apart effect.ownerInner effect.ownerOuter hx 0 (by decide) hnc (by rw [eq]))
  have viewEq (key : PoolKey) (base : poolPre key ∈ T) : viewOn T w' key = viewOn T w key := by
    have slot0Eq : slot0 w' key = slot0 w key := hkeepPool base (.pool key) 0 (by decide) (Or.inl ⟨key, rfl⟩)
    have sqrtEq : sqrtPrice w' key = sqrtPrice w key := by unfold sqrtPrice; rw [slot0Eq]
    have tickEq : tick w' key = tick w key := by unfold tick; rw [slot0Eq]
    have protoEq : protocolFee w' key = protocolFee w key := by unfold protocolFee; rw [slot0Eq]
    have lpEq : lpFee w' key = lpFee w key := by unfold lpFee; rw [slot0Eq]
    have liqEq : liquidity w' key = liquidity w key := by
      unfold liquidity
      rw [poolBase_add key 3, hkeepPool base (.pool key) 3 (by decide) (Or.inl ⟨key, rfl⟩)]
    have growEq (i : Fin 2) : feeGrowthGlobal w' key i = feeGrowthGlobal w key i := by
      unfold feeGrowthGlobal
      rcases i with ⟨val, hi⟩
      match val with
      | 0 =>
        rw [Nat.add_zero, poolBase_add key 1, hkeepPool base (.pool key) 1 (by decide) (Or.inl ⟨key, rfl⟩)]
      | 1 =>
        rw [Nat.add_assoc, show 1 + 1 = 2 from rfl, poolBase_add key 2,
          hkeepPool base (.pool key) 2 (by decide) (Or.inl ⟨key, rfl⟩)]
      | _ + 2 => omega
    have bmpEq (i : Int) : (if bitmapPre key i ∈ T then bitmapWord w' key i else 0) =
        (if bitmapPre key i ∈ T then bitmapWord w key i else 0) := by
      split <;> rename_i hx
      · unfold bitmapWord
        exact hkeepPool hx (.bitmap key i base) 0 (by decide)
          (Or.inr ⟨key, 5, by decide, by decide, base, _, U256.length_toBytes _, rfl⟩)
      · rfl
    have tickInfoEq (t : Int) : (if tickPre key t ∈ T then tickInfo w' key t else ⟨0, 0, 0, 0⟩) =
        (if tickPre key t ∈ T then tickInfo w key t else ⟨0, 0, 0, 0⟩) := by
      split <;> rename_i hx
      · unfold tickInfo
        rw [hkeepPool hx (.tick key t base) 0 (by decide)
            (Or.inr ⟨key, 4, by decide, by decide, base, _, U256.length_toBytes _, rfl⟩),
          hkeepPool hx (.tick key t base) 1 (by decide)
            (Or.inr ⟨key, 4, by decide, by decide, base, _, U256.length_toBytes _, rfl⟩),
          hkeepPool hx (.tick key t base) 2 (by decide)
            (Or.inr ⟨key, 4, by decide, by decide, base, _, U256.length_toBytes _, rfl⟩)]
      · rfl
    unfold viewOn
    simp only [Blanc.CL.PoolView.mk.injEq, base, ↓reduceIte, sqrtEq, tickEq, protoEq, lpEq,
      liqEq, growEq, true_and]
    exact ⟨funext bmpEq, funext tickInfoEq⟩
  have storeEq (key : PoolKey) (base : poolPre key ∈ T) :
      poolStoreOn T w' key = poolStoreOn T w key := by
    unfold poolStoreOn
    simp only [Blanc.CL.Model.Store.mk.injEq, viewEq key base, true_and]
    funext k
    split <;> rename_i hx
    · unfold positionLiquidity positionLast
      simp only [Fin.val_zero, Fin.val_one, Nat.add_zero]
      rw [hkeepPool hx (.position (posOf key k) base) 0 (by decide)
          (Or.inr ⟨key, 6, by decide, by decide, base, _, U256.length_toBytes _, rfl⟩),
        hkeepPool hx (.position (posOf key k) base) 1 (by decide)
          (Or.inr ⟨key, 6, by decide, by decide, base, _, U256.length_toBytes _, rfl⟩),
        hkeepPool hx (.position (posOf key k) base) 2 (by decide)
          (Or.inr ⟨key, 6, by decide, by decide, base, _, U256.length_toBytes _, rfl⟩)]
    · rfl
  intro key hk
  have base := (mem_poolKeysOf_iff.mp hk).2
  rw [storeEq key base, viewEq key base]
  exact related' key hk

/-- Currency book conservation across `ClaimMintBurnWorldEffect`. -/
private theorem ClaimMintBurnWorldEffect.book_eq {T : List Bytes} {G : Ghost} {caller owner cur : Address}
    {deltaWord : U256} {w w' : World}
    (effect : ClaimMintBurnWorldEffect T caller owner cur deltaWord w w')
    (apart : PreApart (T ++ constantPres)) (c : Address) :
    book T w' G c = book T w G c := by
  have hfees : (if feesPre c ∈ T then (protocolFeesAccrued w' c : ℚ) else 0) =
      (if feesPre c ∈ T then (protocolFeesAccrued w c : ℚ) else 0) := by
    split <;> rename_i hx
    · unfold protocolFeesAccrued
      rw [accounting_keep_nonClaim effect apart hx (.fees c) 0 (by decide) (Or.inl fun eq =>
        nonClaim_ne_claimOuter apart effect.ownerInner effect.ownerOuter hx 0 (by decide)
          (Or.inr (Or.inl ⟨c, rfl⟩)) (by rw [eq]))]
    · rfl
  have hclaimDiff :
      ((claimHoldersOf T).map fun h => if claimOuterPre h c ∈ T then (claimBalance w' c h : ℚ) else 0).sum -
        ((claimHoldersOf T).map fun h => if claimOuterPre h c ∈ T then (claimBalance w c h : ℚ) else 0).sum =
      if c = cur then (claimBalance w' cur owner : ℚ) - (claimBalance w cur owner : ℚ) else 0 := by
    have hother : ∀ h ∈ claimHoldersOf T, (h ≠ owner ∨ c ≠ cur) →
        (if claimOuterPre h c ∈ T then (claimBalance w' c h : ℚ) else 0) =
          (if claimOuterPre h c ∈ T then (claimBalance w c h : ℚ) else 0) := by
      intro h hh hne
      split <;> rename_i hx
      · unfold claimBalance
        have hnot : claimOuterPre h c ≠ claimOuterPre owner cur := by
          intro eq
          have same := apart.1 _ (List.mem_append_left _ hx) _ (List.mem_append_left _ effect.ownerOuter)
            0 (mem_slotOffsets (by decide)) 0 (mem_slotOffsets (by decide)) (by rw [eq])
          have ha_outer : claimWordPre h c.toU256 ∈ T := by rw [claimWordPre_currency]; exact hx
          have ho_outer : claimWordPre owner cur.toU256 ∈ T := by
            rw [claimWordPre_currency]; exact effect.ownerOuter
          have hsame : hashSlot (claimWordPre h c.toU256) 0 = hashSlot (claimWordPre owner cur.toU256) 0 := by
            rw [claimWordPre_currency, claimWordPre_currency, same.1]
          have hc := claimWord_slot_eq apart (mem_claimHoldersOf_iff.mp hh) effect.ownerInner
            ha_outer ho_outer hsame
          rcases hc with ⟨ha_eq, hc'⟩
          have ceq : c = cur := by
            have := congrArg U256.toAddress hc'
            rwa [toAddress_toU256, toAddress_toU256] at this
          rcases hne with hne | hne
          · exact hne ha_eq
          · exact hne ceq
        rw [accounting_keep_nonClaim effect apart hx (.claim h c (mem_claimHoldersOf_iff.mp hh))
          0 (by decide) (Or.inl hnot)]
      · rfl
    by_cases hc : c = cur
    · subst hc
      have hmem : owner ∈ claimHoldersOf T := mem_claimHoldersOf_iff.mpr effect.ownerInner
      have hnd : (claimHoldersOf T).Nodup := List.nodup_dedup _
      rw [← List.sum_toFinset _ hnd, ← List.sum_toFinset _ hnd,
        ← Finset.add_sum_erase _ _ (List.mem_toFinset.mpr hmem),
        ← Finset.add_sum_erase _ _ (List.mem_toFinset.mpr hmem)]
      have hrest :
          ((claimHoldersOf T).toFinset.erase owner).sum
            (fun h => if claimOuterPre h c ∈ T then (claimBalance w' c h : ℚ) else 0) =
          ((claimHoldersOf T).toFinset.erase owner).sum
            (fun h => if claimOuterPre h c ∈ T then (claimBalance w c h : ℚ) else 0) := by
        refine Finset.sum_congr rfl fun h hh => ?_
        rw [Finset.mem_erase, List.mem_toFinset] at hh
        exact hother h hh.2 (Or.inl hh.1)
      rw [hrest, ite_eq_left effect.ownerOuter, ite_eq_left effect.ownerOuter, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hc]
      have hmap :
          (claimHoldersOf T).map (fun h => if claimOuterPre h c ∈ T then (claimBalance w' c h : ℚ) else 0) =
          (claimHoldersOf T).map (fun h => if claimOuterPre h c ∈ T then (claimBalance w c h : ℚ) else 0) :=
        List.map_congr_left fun h hh => hother h hh (Or.inr hc)
      rw [hmap, sub_self]
  have hdeltaDiff :
      ((deltaAccountsOf T c).map fun a => (delta w' a c : ℚ)).sum -
        ((deltaAccountsOf T c).map fun a => (delta w a c : ℚ)).sum =
      if c = cur then (delta w' caller cur : ℚ) - (delta w caller cur : ℚ) else 0 := by
    by_cases h0 : deltaWord = 0
    · subst h0
      have hcongr : (deltaAccountsOf T c).map (fun a => (delta w' a c : ℚ)) =
          (deltaAccountsOf T c).map (fun a => (delta w a c : ℚ)) := by
        refine List.map_congr_left fun a _ => ?_
        unfold delta
        rw [transient_tload_of_zero effect (hashSlot_lt _ _)]
      have hdeq : delta w' caller cur = delta w caller cur := by
        unfold delta; rw [transient_tload_of_zero effect (hashSlot_lt _ _)]
      rw [hcongr, sub_self, hdeq, sub_self, ite_self]
    · have memD := effect.deltaHashed h0
      have hother : ∀ a ∈ deltaAccountsOf T c, (a ≠ caller ∨ c ≠ cur) →
          (delta w' a c : ℚ) = (delta w a c : ℚ) := by
        intro a ha hne
        unfold deltaAccountsOf at ha
        obtain ⟨x, hx, hshape, rfl⟩ := mem_filterMap_ite (List.mem_dedup.mp ha)
        rw [← hshape] at hx
        have hpreNe : deltaPre (wordAddr (wordAt x 0)) c ≠ deltaPre caller cur := by
          intro eq
          rcases hne with hne | hne
          · apply hne
            have := congrArg (fun b => wordAddr (wordAt b 0)) eq
            rwa [deltaPre_target, deltaPre_target] at this
          · apply hne
            have := congrArg (fun b => wordAddr (wordAt b 1)) eq
            rwa [deltaPre_currency, deltaPre_currency] at this
        have hneD : hashSlot (deltaPre (wordAddr (wordAt x 0)) c) 0 ≠ hashSlot (deltaPre caller cur) 0 := by
          intro eq
          apply hpreNe
          exact (apart.1 _ (List.mem_append_left _ hx) _ (List.mem_append_left _ memD)
            0 (mem_slotOffsets (by decide)) 0 (mem_slotOffsets (by decide)) eq).1
        have hneC : hashSlot (deltaPre (wordAddr (wordAt x 0)) c) 0 ≠ countSlot :=
          u256_zero_ne_count apart hx
        unfold delta
        rw [transient_tload_other effect (hashSlot_lt _ _) hneD hneC]
      by_cases hc : c = cur
      · subst hc
        have hmem : caller ∈ deltaAccountsOf T c := by
          unfold deltaAccountsOf
          rw [List.mem_dedup, List.mem_filterMap]
          refine ⟨deltaPre caller c, memD, ?_⟩
          rw [deltaPre_target, ite_eq_left rfl]
        have hnd : (deltaAccountsOf T c).Nodup := List.nodup_dedup _
        rw [← List.sum_toFinset _ hnd, ← List.sum_toFinset _ hnd,
          ← Finset.add_sum_erase _ _ (List.mem_toFinset.mpr hmem),
          ← Finset.add_sum_erase _ _ (List.mem_toFinset.mpr hmem)]
        have hrest :
            ((deltaAccountsOf T c).toFinset.erase caller).sum (fun a => (delta w' a c : ℚ)) =
            ((deltaAccountsOf T c).toFinset.erase caller).sum (fun a => (delta w a c : ℚ)) := by
          refine Finset.sum_congr rfl fun a ha => ?_
          rw [Finset.mem_erase, List.mem_toFinset] at ha
          exact hother a ha.2 (Or.inl ha.1)
        rw [hrest, ite_eq_left rfl]
        ring
      · rw [ite_eq_right hc]
        have hmap : (deltaAccountsOf T c).map (fun a => (delta w' a c : ℚ)) =
            (deltaAccountsOf T c).map (fun a => (delta w a c : ℚ)) :=
          List.map_congr_left fun a ha => hother a ha (Or.inr hc)
        rw [hmap, sub_self]
  have hbal :
      ((claimBalance w' cur owner : ℚ) - (claimBalance w cur owner : ℚ)) +
        ((delta w' caller cur : ℚ) - (delta w caller cur : ℚ)) = 0 := by
    have hi : ((claimBalance w' cur owner : Int) - (claimBalance w cur owner : Int)) +
        (delta w' caller cur - delta w caller cur) = 0 := by
      linarith [effect.claimDeltaEq]
    exact_mod_cast hi
  have hsub' : book T w' G c - book T w G c =
      (((claimHoldersOf T).map fun h => if claimOuterPre h c ∈ T then (claimBalance w' c h : ℚ) else 0).sum -
        ((claimHoldersOf T).map fun h => if claimOuterPre h c ∈ T then (claimBalance w c h : ℚ) else 0).sum) +
      (((deltaAccountsOf T c).map fun a => (delta w' a c : ℚ)).sum -
        ((deltaAccountsOf T c).map fun a => (delta w a c : ℚ)).sum) := by
    unfold book
    rw [hfees]
    ring
  have hdiff : book T w' G c - book T w G c = 0 := by
    rw [hsub', hclaimDiff, hdeltaDiff]
    split <;> linarith
  linarith

/-- Nonzero-delta count equation across `ClaimMintBurnWorldEffect`. -/
private theorem ClaimMintBurnWorldEffect.count_eq {S new : List Bytes} {caller owner cur : Address}
    {deltaWord : U256} {w w' : World}
    (effect : ClaimMintBurnWorldEffect (S ++ new) caller owner cur deltaWord w w')
    (apart : PreApart (S ++ new ++ constantPres))
    (fresh : FreshZero S new w) :
    ((deltaCount w' : Int) - (deltaCount w : Int)) % 2 ^ 256 =
      ((nonzeroDeltas (S ++ new) w' : Int) - (nonzeroDeltas S w : Int)) % 2 ^ 256 := by
  have hsub : ∀ x ∈ S, x ∈ S ++ new := fun x hx => List.mem_append_left _ hx
  have hf : FreshIn S (S ++ new) w := fun x hx notS => fresh x ((List.mem_append.mp hx).resolve_left notS) notS
  rw [← nonzeroDeltas_extend hsub hf]
  by_cases h0 : deltaWord = 0
  · have effect0 : ClaimMintBurnWorldEffect (S ++ new) caller owner cur 0 w w' := h0 ▸ effect
    have hc : deltaCount w' = deltaCount w := by
      unfold deltaCount
      exact transient_tload_of_zero effect0 (stringSlot_lt "NonzeroDeltaCount")
    have ht (x : Bytes) : tload manager w' (hashSlot x 0) = tload manager w (hashSlot x 0) :=
      transient_tload_of_zero effect0 (hashSlot_lt _ _)
    have hnz : nonzeroDeltas (S ++ new) w' = nonzeroDeltas (S ++ new) w := by
      unfold nonzeroDeltas
      simp only [ht]
    rw [hc, hnz, sub_self, sub_self]
  · have memD := effect.deltaHashed h0
    rw [deltaCount, deltaCount, tload_eq_nat countSlot w', tload_eq_nat countSlot w, effect.countVal]
    exact (count_ite_mod_prop _ _ _).trans (filter_deltaPres_toggle apart effect memD).symm

/-- **Shared mint/burn segment theorem.** -/
theorem ClaimMintBurnWorldEffect.segment {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {G : Ghost} {caller owner cur : Address} {deltaWord : U256}
    (effect : ClaimMintBurnWorldEffect (S ++ segPreN n m) caller owner cur deltaWord
      (nodeWorldN n) (nodeWorldN m))
    (start : startSpawnN prev = none) (finish : nodeSpawn m = none)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  let T := S ++ segPreN n m
  let w := nodeWorldN n
  let w' := nodeWorldN m
  have hsub : ∀ x ∈ S, x ∈ T := fun x hx => List.mem_append_left _ hx
  have hf : FreshIn S T w := fun x hx notS => fresh x ((List.mem_append.mp hx).resolve_left notS) notS
  have bookAtStart : ∀ c, book T w (extendGhost S G) c = book S w G c :=
    fun c => book_extend G hsub hf parse c
  have rel' : RelOn T w' (extendGhost S G) := effect.rel apart fresh parse related
  refine ⟨extendGhost S G, rel', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c
    have hpend0 : (pendingOf c F.start.context (nodeSpawn m) : ℚ) = 0 := by
      simp only [finish, pendingOf, Int.cast_zero]
    have hopen0 : (openedAllow c F.start.context (nodeSpawn m) : ℚ) = 0 := by
      simp only [finish, openedAllow, Nat.cast_zero]
    have hpendStart : (pendingOf c F.start.context (startSpawnN prev) : ℚ) = 0 := by
      simp only [start, pendingOf, Int.cast_zero]
    have hcreditNonneg : (0 : ℚ) ≤ creditStatic F prev n w w' c := by
      unfold creditStatic
      rw [start]
      dsimp only
      split
      · exact add_nonneg (Nat.cast_nonneg _) (by split <;> norm_num only)
      · exact add_nonneg (le_refl _) (by split <;> norm_num only)
    rw [hpend0, hopen0, hpendStart, add_zero, add_zero, add_zero, effect.book_eq apart c, bookAtStart c]
    linarith
  · intro c hc hsync
    left
    have hsc : syncedCurrency w' = syncedCurrency w := by
      unfold syncedCurrency syncedCurrencySlot
      rw [transient_tload_const apart effect "Currency" (Or.inr (Or.inl rfl))]
    have hsr : syncedReserve w' = syncedReserve w := by
      unfold syncedReserve syncedReserveSlot
      rw [transient_tload_const apart effect "ReservesOf" (Or.inr (Or.inr rfl))]
    exact ⟨hsc ▸ hsync, hsr⟩
  · intro hlocked
    exact False.elim (effect.unlocked hlocked)
  · intro _ hlocked
    unfold Locked unlockedSlot at hlocked
    rw [transient_tload_const apart effect "Unlocked" (Or.inl rfl)] at hlocked
    exact False.elim (effect.unlocked hlocked)
  · intro c hpend
    simp only [finish, pendingOf, ne_eq, not_true_eq_false] at hpend
  · exact effect.count_eq apart fresh
  · intro k hk hnot
    constructor
    · refine effect.otherPersistent k hk ?_ ?_
      · intro eq
        apply hnot
        exact Or.inr ⟨claimOuterPre owner cur, List.mem_append_left _ effect.ownerOuter, 0,
          mem_slotOffsets (by decide), eq⟩
      · intro hperm
        exact hnot hperm.attributed
    · by_cases h0 : deltaWord = 0
      · exact transient_tload_of_zero (h0 ▸ effect) hk
      · have memD := effect.deltaHashed h0
        have hneD : k ≠ hashSlot (deltaPre caller cur) 0 := by
          intro eq
          apply hnot
          exact Or.inr ⟨deltaPre caller cur, List.mem_append_left _ memD, 0,
            mem_slotOffsets (by decide), eq⟩
        have hneC : k ≠ countSlot := by
          intro eq
          apply hnot
          exact Or.inr ⟨asciiBytes "NonzeroDeltaCount",
            List.mem_append_right _ (const_mem_of_name "NonzeroDeltaCount" (by decide)),
            2 ^ 256 - 1, offset_max_mem, eq⟩
        exact transient_tload_other effect hk hneD hneC
  · intro k hk hnso
    refine effect.otherPersistent k hk ?_ (fun hp => hnso hp.storeOrigin)
    intro hcl
    apply hnso
    refine Or.inr ⟨claimOuterPre owner cur, effect.ownerOuter, 0,
      by decide, hcl, ?_⟩
    rw [claimOuterPre_shape]
    exact .mapping cur.toU256 _ (.claim owner effect.ownerInner)

end Blanc.V4.Proof
