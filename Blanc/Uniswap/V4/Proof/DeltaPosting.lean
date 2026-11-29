import Blanc.Lift.UniswapV4.PoolManager.DonateSpine
import Blanc.Uniswap.V4.Proof.SolvencyDrop
import Blanc.Uniswap.V4.Proof.OwedEncoding

/-!
# Posting one signed amount to a currency delta

A posting step (`DonateTStoreStep`, the walk's summary of `_accountDelta`) adds a signed amount to
one transient delta word and adjusts the nonzero-delta count. This module reads that step in the
interface's terms, for any selector that posts (`donate`, `settle`, `take`): the other transient
constants and every unattributed word are kept (`deltaPosting_const_eq`, `deltaPosting_frame`), the
count moves with the number of nonzero deltas (`deltaPosting_count`), and the touched delta sum
moves by the signed amount (`accountDelta_signed_sum`, `deltaPosting_deltaSum`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-! ## Slot separation -/

private theorem const_mem (s : String)
    (hs : s ∈ (["Unlocked", "NonzeroDeltaCount", "Currency", "ReservesOf"] : List String)) :
    asciiBytes s ∈ constantPres := List.mem_map_of_mem hs

/-- The last slot offset, where the transient constants live. -/
theorem slotOffsets_max_mem : 2 ^ 256 - 1 ∈ slotOffsets := by
  unfold slotOffsets
  exact List.mem_append_right _ (List.mem_singleton_self _)

/-- Separated preimages give distinct hashed slots, at the offsets the layout uses. -/
theorem hashSlot_ne_of_preApart {P : List Bytes} (apart : PreApart P)
    {p q : Bytes} (hp : p ∈ P) (hq : q ∈ P) {i j : Nat}
    (hi : i ∈ slotOffsets) (hj : j ∈ slotOffsets) (hne : p ≠ q ∨ i ≠ j) :
    hashSlot p i ≠ hashSlot q j := by
  intro heq
  obtain ⟨rfl, rfl⟩ := apart.1 p hp q hq i hi j hj heq
  exact hne.elim (fun h => h rfl) (fun h => h rfl)

/-- A hashed delta word is none of the manager's transient constants. -/
theorem deltaSlot_ne_constantSlot {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {target cur : Address} (hmem : deltaPre target cur ∈ T)
    {s : String} (hs : s ∈ (["Unlocked", "NonzeroDeltaCount", "Currency", "ReservesOf"] : List String))
    {j : Nat} (hj : j ∈ slotOffsets) :
    hashSlot (deltaPre target cur) 0 ≠ hashSlot (asciiBytes s) j := by
  apply hashSlot_ne_of_preApart apart (List.mem_append_left _ hmem) (List.mem_append_right _ (const_mem s hs))
    (mem_slotOffsets (by decide)) hj
  left
  intro hpre
  have h1 : (deltaPre target cur).length = 64 := by
    unfold deltaPre; rw [List.length_append, addrWord_length, addrWord_length]
  have h2 : (asciiBytes s).length < 64 := by
    rcases List.mem_cons.mp hs with rfl | hs
    · decide +kernel
    · rcases List.mem_cons.mp hs with rfl | hs
      · decide +kernel
      · rcases List.mem_cons.mp hs with rfl | hs
        · decide +kernel
        · rcases List.mem_singleton.mp hs with rfl
          decide +kernel
  have hlen := congrArg List.length hpre
  omega

/-- The delta slot the bytecode computes is the hashed slot of `deltaPre`. -/
theorem deltaSlotU256_eq (target cur : Address) :
    deltaSlotU256 target.toU256 cur.toU256 = Nat.toU256 (hashSlot (deltaPre target cur) 0) := by
  unfold deltaSlotU256 deltaPre hashSlot keccakN addrWord
  have hm160 : mask160 = Nat.toU256 (2 ^ 160 - 1) := by decide
  rw [hm160, Address.toU256_and_mask160, Address.toU256_and_mask160]
  apply U256.toNat_inj
  rw [U256.toNat_toU256_of_lt (Nat.mod_lt _ (by decide)), Nat.add_zero,
    Nat.mod_eq_of_lt (U256.toNat_lt _)]

/-- **A hashed delta preimage's slot is not the count slot**, for a raw currency word (the slot
masks it to an address). -/
theorem deltaSlotU256_ne_count {T : List Bytes} {caller : Address} {currency : U256}
    (apart : PreApart (T ++ constantPres))
    (hashed : deltaPre caller (currency &&& mask160).toAddress ∈ T) :
    deltaSlotU256 caller.toU256 currency ≠ countSlotU256 := by
  let cur := (currency &&& mask160).toAddress
  have masked : currency &&& mask160 = cur.toU256 := by
    dsimp only [cur]
    rw [mask160_and_toAddress_toU256, toAddress_toU256]
  have slot : deltaSlotU256 caller.toU256 currency = deltaSlotU256 caller.toU256 cur.toU256 := by
    unfold deltaSlotU256
    rw [masked, mask160_and_toAddress_toU256 cur.toU256, toAddress_toU256]
  rw [slot, deltaSlotU256_eq, Blanc.Lift.UniswapV4.PoolManager.countSlotU256_eq]
  intro he
  have h := congrArg U256.toNat he
  rw [U256.toNat_toU256_of_lt (hashSlot_lt _ _), U256.toNat_toU256_of_lt (show countSlot < 2 ^ 256 from Nat.mod_lt _ (by decide))] at h
  exact deltaSlot_ne_constantSlot apart hashed (s := "NonzeroDeltaCount") (by decide) slotOffsets_max_mem h

private theorem countSlot_eq_hashSlot :
    countSlot = hashSlot (asciiBytes "NonzeroDeltaCount") (2 ^ 256 - 1) := by
  unfold countSlot stringSlot hashSlot
  rfl

/-! ## One posting step -/

private theorem deltaPosting_other {caller cur : Address} {amt : U256} {w w' : World}
    (hs : DonateTStoreStep manager (deltaSlotU256 caller.toU256 cur.toU256) amt w w')
    {k : Nat} (hk : k < 2 ^ 256)
    (hneD : k ≠ hashSlot (deltaPre caller cur) 0) (hneC : k ≠ countSlot) :
    tload manager w' k = tload manager w k := by
  show ((w'.transientStorage.getD manager Storage.empty).get (Nat.toU256 k)).toNat =
    ((w.transientStorage.getD manager Storage.empty).get (Nat.toU256 k)).toNat
  have hd : Nat.toU256 k ≠ deltaSlotU256 caller.toU256 cur.toU256 := by
    intro h
    apply hneD
    rw [deltaSlotU256_eq] at h
    have := congrArg U256.toNat h
    rwa [U256.toNat_toU256_of_lt hk, U256.toNat_toU256_of_lt (hashSlot_lt _ _)] at this
  have hc : Nat.toU256 k ≠ countSlotU256 := by
    intro h
    apply hneC
    rw [countSlotU256_eq] at h
    have := congrArg U256.toNat h
    rwa [U256.toNat_toU256_of_lt hk, U256.toNat_toU256_of_lt
      (by unfold countSlot stringSlot; exact Nat.mod_lt _ (by decide))] at this
  exact congrArg U256.toNat (hs.otherSlot (Nat.toU256 k) hd hc)

private theorem u256_add_sub_cancel_of_le1 (x b : U256) (hb : b.toNat ≤ 1) : x + b - b = x := by
  apply U256.toNat_inj
  rw [U256.toNat_sub, U256.toNat_add]
  unfold Nat.lowBits
  have hx := U256.toNat_lt x
  omega

private theorem deltaPosting_zero {caller cur : Address} {w w' : World}
    (hs : DonateTStoreStep manager (deltaSlotU256 caller.toU256 cur.toU256) 0 w w')
    {k : Nat} (hk : k < 2 ^ 256) :
    tload manager w' k = tload manager w k := by
  by_cases hD : k = hashSlot (deltaPre caller cur) 0
  · rw [hD]
    show ((w'.transientStorage.getD manager Storage.empty).get (Nat.toU256 _)).toNat =
      ((w.transientStorage.getD manager Storage.empty).get (Nat.toU256 _)).toNat
    rw [← deltaSlotU256_eq, hs.slotVal, U256.add_zero]
  · by_cases hC : k = countSlot
    · rw [hC]
      show ((w'.transientStorage.getD manager Storage.empty).get (Nat.toU256 _)).toNat =
        ((w.transientStorage.getD manager Storage.empty).get (Nat.toU256 _)).toNat
      rw [← countSlotU256_eq, hs.countVal, U256.add_zero]
      let xC := (w.transientStorage.getD manager Storage.empty).get countSlotU256
      let bC : U256 := if (w.transientStorage.getD manager Storage.empty).get (deltaSlotU256 caller.toU256 cur.toU256) ≠ 0
        then 1 else 0
      have hb : bC.toNat ≤ 1 := by
        by_cases h : (w.transientStorage.getD manager Storage.empty).get (deltaSlotU256 caller.toU256 cur.toU256) ≠ 0
        · simp only [bC, ite_eq_left h, U256.toNat_one, le_refl]
        · simp only [bC, ite_eq_right h, U256.toNat_zero, Nat.zero_le]
      exact congrArg U256.toNat (u256_add_sub_cancel_of_le1 xC bC hb)
    · exact deltaPosting_other hs hk hD hC

theorem deltaPosting_const_eq {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {caller cur : Address} {amt : U256} {w w' : World}
    (hmem : amt ≠ 0 → deltaPre caller cur ∈ T)
    (hs : DonateTStoreStep manager (deltaSlotU256 caller.toU256 cur.toU256) amt w w')
    (s : String) (hstr : s = "Unlocked" ∨ s = "Currency" ∨ s = "ReservesOf") :
    tload manager w' (stringSlot s) = tload manager w (stringSlot s) := by
  by_cases h0 : amt = 0
  · subst h0
    exact deltaPosting_zero hs (by unfold stringSlot; exact Nat.mod_lt _ (by decide))
  · have hD : stringSlot s ≠ hashSlot (deltaPre caller cur) 0 := by
      unfold stringSlot
      have hs' : s ∈ (["Unlocked", "NonzeroDeltaCount", "Currency", "ReservesOf"] : List String) := by
        rcases hstr with rfl | rfl | rfl <;> decide
      exact (deltaSlot_ne_constantSlot apart (hmem h0) hs' slotOffsets_max_mem).symm
    have hC : stringSlot s ≠ countSlot := by
      unfold stringSlot countSlot
      have hs' : s ∈ (["Unlocked", "NonzeroDeltaCount", "Currency", "ReservesOf"] : List String) := by
        rcases hstr with rfl | rfl | rfl <;> decide
      have he : asciiBytes s ≠ asciiBytes "NonzeroDeltaCount" := by
        rcases hstr with rfl | rfl | rfl <;> decide +kernel
      exact hashSlot_ne_of_preApart apart (List.mem_append_right _ (const_mem s hs'))
        (List.mem_append_right _ (const_mem "NonzeroDeltaCount" (by decide)))
        slotOffsets_max_mem slotOffsets_max_mem (Or.inl he)
    exact deltaPosting_other hs (by unfold stringSlot; exact Nat.mod_lt _ (by decide)) hD hC

theorem deltaPosting_frame {T : List Bytes}
    {caller cur : Address} {amt : U256} {w w' : World}
    (hmem : amt ≠ 0 → deltaPre caller cur ∈ T)
    (hs : DonateTStoreStep manager (deltaSlotU256 caller.toU256 cur.toU256) amt w w')
    {k : Nat} (hk : k < 2 ^ 256) (hnot : ¬ Attributed (T ++ constantPres) k) :
    tload manager w' k = tload manager w k := by
  by_cases h0 : amt = 0
  · subst h0
    exact deltaPosting_zero hs hk
  · refine deltaPosting_other hs hk ?_ ?_
    · intro he
      exact hnot (he ▸ Or.inr ⟨deltaPre caller cur, List.mem_append_left _ (hmem h0), 0,
        mem_slotOffsets (by decide), rfl⟩)
    · intro he
      exact hnot (he ▸ Or.inr ⟨asciiBytes "NonzeroDeltaCount",
        List.mem_append_right _ (const_mem "NonzeroDeltaCount" (by decide)), 2 ^ 256 - 1,
        slotOffsets_max_mem, rfl⟩)

theorem deltaPosting_count {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {caller cur : Address} {amt : U256} {w w' : World}
    (hmem : amt ≠ 0 → deltaPre caller cur ∈ T)
    (hs : DonateTStoreStep manager (deltaSlotU256 caller.toU256 cur.toU256) amt w w') :
    ((deltaCount w' : Int) - (deltaCount w : Int)) % 2 ^ 256 =
      ((nonzeroDeltas T w' : Int) - (nonzeroDeltas T w : Int)) % 2 ^ 256 := by
  by_cases h0 : amt = 0
  · subst h0
    have hc : deltaCount w' = deltaCount w :=
      deltaPosting_zero hs (by unfold countSlot stringSlot; exact Nat.mod_lt _ (by decide))
    have hnd : nonzeroDeltas T w' = nonzeroDeltas T w := by
      unfold nonzeroDeltas
      exact congrArg List.length (List.filter_congr fun x _ => by
        rw [deltaPosting_zero hs (hashSlot_lt x 0)])
    rw [hc, hnd, sub_self, sub_self]
  · let pre := deltaPre caller cur
    have hwritten : pre ∈ T := hmem h0
    let ds := deltaPresOf T
    let common := (ds.filter fun x => decide (x ≠ pre)).filter fun x => decide (tload manager w (hashSlot x 0) ≠ 0)
    have hbase : List.Nodup ds := List.nodup_dedup _
    have bunchanged (x : Bytes) (hx : x ∈ ds) (hne : x ≠ pre) :
        tload manager w' (hashSlot x 0) = tload manager w (hashSlot x 0) := by
      have hT := mem_deltaPresOf hx
      obtain ⟨_, _, shape⟩ := mem_deltaPresOf_iff.mp hx
      have hd : hashSlot x 0 ≠ hashSlot pre 0 :=
        hashSlot_ne_of_preApart apart (List.mem_append_left _ hT) (List.mem_append_left _ hwritten)
          (mem_slotOffsets (by decide)) (mem_slotOffsets (by decide)) (Or.inl hne)
      have hc : hashSlot x 0 ≠ countSlot := by
        have hT_shape : deltaPre (wordAddr (wordAt x 0)) (wordAddr (wordAt x 1)) ∈ T := by
          rwa [shape]
        rw [← shape, countSlot_eq_hashSlot]
        exact deltaSlot_ne_constantSlot apart hT_shape (by decide) slotOffsets_max_mem
      exact deltaPosting_other hs (hashSlot_lt x 0) hd hc
    have hpre_ds : pre ∈ ds := mem_deltaPresOf_of hwritten rfl
    have hnot_pre_common : pre ∉ common := by
      intro hmemc
      have hf := (List.mem_filter.mp (List.mem_filter.mp hmemc).1).2
      rw [decide_eq_true_iff] at hf
      exact hf rfl
    have hperm_w : (ds.filter fun x => decide (tload manager w (hashSlot x 0) ≠ 0)).Perm
        (if tload manager w (hashSlot pre 0) = 0 then common else pre :: common) := by
      have hnd_rhs : (if tload manager w (hashSlot pre 0) = 0 then common else pre :: common).Nodup := by
        split
        · exact (hbase.filter _).filter _
        · exact List.nodup_cons.mpr ⟨hnot_pre_common, (hbase.filter _).filter _⟩
      refine (List.perm_ext_iff_of_nodup (hbase.filter _) hnd_rhs).mpr fun x => ?_
      rw [List.mem_filter, decide_eq_true_eq]
      by_cases hxp : x = pre
      · subst hxp
        by_cases hz : tload manager w (hashSlot pre 0) = 0
        · rw [ite_eq_left hz]
          exact ⟨fun h => False.elim (h.2 hz), fun h => False.elim (hnot_pre_common h)⟩
        · rw [ite_eq_right hz, List.mem_cons]
          exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hpre_ds, hz⟩⟩
      · by_cases hz : tload manager w (hashSlot pre 0) = 0
        · rw [ite_eq_left hz]
          simp only [common, List.mem_filter, decide_eq_true_eq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hxp⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
        · rw [ite_eq_right hz, List.mem_cons, or_iff_right hxp]
          simp only [common, List.mem_filter, decide_eq_true_eq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hxp⟩, h2⟩, fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, h2⟩⟩
    have hperm_w' : (ds.filter fun x => decide (tload manager w' (hashSlot x 0) ≠ 0)).Perm
        (if tload manager w' (hashSlot pre 0) = 0 then common else pre :: common) := by
      have hnd_rhs : (if tload manager w' (hashSlot pre 0) = 0 then common else pre :: common).Nodup := by
        split
        · exact (hbase.filter _).filter _
        · exact List.nodup_cons.mpr ⟨hnot_pre_common, (hbase.filter _).filter _⟩
      refine (List.perm_ext_iff_of_nodup (hbase.filter _) hnd_rhs).mpr fun x => ?_
      rw [List.mem_filter, decide_eq_true_eq]
      by_cases hxp : x = pre
      · subst hxp
        by_cases hz : tload manager w' (hashSlot pre 0) = 0
        · rw [ite_eq_left hz]
          exact ⟨fun h => False.elim (h.2 hz), fun h => False.elim (hnot_pre_common h)⟩
        · rw [ite_eq_right hz, List.mem_cons]
          exact ⟨fun _ => Or.inl rfl, fun _ => ⟨hpre_ds, hz⟩⟩
      · by_cases hz : tload manager w' (hashSlot pre 0) = 0
        · rw [ite_eq_left hz]
          rw [List.mem_filter, List.mem_filter, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hxp⟩, by rw [← bunchanged x h1 hxp]; exact h2⟩,
            fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, by rw [bunchanged x h1 hxp]; exact h2⟩⟩
        · rw [ite_eq_right hz, List.mem_cons, or_iff_right hxp,
            List.mem_filter, List.mem_filter, decide_eq_true_eq, decide_eq_true_eq]
          exact ⟨fun ⟨h1, h2⟩ => ⟨⟨h1, hxp⟩, by rw [← bunchanged x h1 hxp]; exact h2⟩,
            fun ⟨⟨h1, _⟩, h2⟩ => ⟨h1, by rw [bunchanged x h1 hxp]; exact h2⟩⟩
    have hnd_diff : ((nonzeroDeltas T w' : Int) - (nonzeroDeltas T w : Int)) =
        (if tload manager w' (hashSlot pre 0) = 0 then (0 : Int) else 1) -
          (if tload manager w (hashSlot pre 0) = 0 then (0 : Int) else 1) := by
      change ((ds.filter fun x => decide (tload manager w' (hashSlot x 0) ≠ 0)).length : Int) -
          ((ds.filter fun x => decide (tload manager w (hashSlot x 0) ≠ 0)).length : Int) = _
      rw [hperm_w'.length_eq, hperm_w.length_eq]
      split <;> split <;> (try simp only [List.length_cons, Nat.cast_add, Nat.cast_one]) <;> omega
    rw [hnd_diff]
    have hpre_slot_eq : ((w'.transientStorage.getD manager Storage.empty).get (deltaSlotU256 caller.toU256 cur.toU256)).toNat =
        tload manager w' (hashSlot pre 0) ∧
        ((w.transientStorage.getD manager Storage.empty).get (deltaSlotU256 caller.toU256 cur.toU256)).toNat =
        tload manager w (hashSlot pre 0) := by
      rw [deltaSlotU256_eq]
      exact ⟨rfl, rfl⟩
    have hiff1 : ((w'.transientStorage.getD manager Storage.empty).get (deltaSlotU256 caller.toU256 cur.toU256) ≠ 0) ↔
        tload manager w' (hashSlot pre 0) ≠ 0 := by
      constructor <;> intro hn hz
      · exact hn (U256.toNat_inj _ _ (by rw [hpre_slot_eq.1, hz]; rfl))
      · exact hn (by rw [← hpre_slot_eq.1, hz]; rfl)
    have hiff0 : ((w.transientStorage.getD manager Storage.empty).get (deltaSlotU256 caller.toU256 cur.toU256) ≠ 0) ↔
        tload manager w (hashSlot pre 0) ≠ 0 := by
      constructor <;> intro hn hz
      · exact hn (U256.toNat_inj _ _ (by rw [hpre_slot_eq.2, hz]; rfl))
      · exact hn (by rw [← hpre_slot_eq.2, hz]; rfl)
    have hcw' : deltaCount w' = ((w'.transientStorage.getD manager Storage.empty).get countSlotU256).toNat := by
      unfold deltaCount; rw [countSlotU256_eq]; rfl
    have hcw : deltaCount w = ((w.transientStorage.getD manager Storage.empty).get countSlotU256).toNat := by
      unfold deltaCount; rw [countSlotU256_eq]; rfl
    have hc := hs.countVal
    rw [hs.slotVal.symm] at hc
    have hsub_u : ∀ x b1 b0 : U256, b1.toNat ≤ 1 → b0.toNat ≤ 1 →
        ((((x + b1) - b0).toNat : Int) - (x.toNat : Int)) % 2 ^ 256 =
          ((b1.toNat : Int) - (b0.toNat : Int)) % 2 ^ 256 := by
      intro x b1 b0 hb1 hb0
      have hxlt := U256.toNat_lt x
      have hsub1 : (x + b1 - b0).toNat = ((x + b1).toNat + 2 ^ 256 - b0.toNat) % 2 ^ 256 := by
        rw [U256.toNat_sub]
        unfold Nat.lowBits
        have hlt := U256.toNat_lt (x + b1)
        omega
      have hadd1 : (x + b1).toNat = (x.toNat + b1.toNat) % 2 ^ 256 := by
        rw [U256.toNat_add]; rfl
      omega
    rw [hcw', hcw, hc]
    have hb1 : (if (w'.transientStorage.getD manager Storage.empty).get (deltaSlotU256 caller.toU256 cur.toU256) ≠ 0 then (1 : U256) else 0).toNat ≤ 1 := by
      split <;> decide
    have hb0 : (if (w.transientStorage.getD manager Storage.empty).get (deltaSlotU256 caller.toU256 cur.toU256) ≠ 0 then (1 : U256) else 0).toNat ≤ 1 := by
      split <;> decide
    rw [hsub_u _ _ _ hb1 hb0]
    by_cases h1 : tload manager w' (hashSlot pre 0) = 0 <;>
      by_cases h0' : tload manager w (hashSlot pre 0) = 0
    · rw [ite_eq_right (mt hiff1.mp (not_not.mpr h1)),
        ite_eq_right (mt hiff0.mp (not_not.mpr h0')), ite_eq_left h1, ite_eq_left h0']; rfl
    · rw [ite_eq_right (mt hiff1.mp (not_not.mpr h1)), ite_eq_left (hiff0.mpr h0'),
        ite_eq_left h1, ite_eq_right h0']; rfl
    · rw [ite_eq_left (hiff1.mpr h1), ite_eq_right (mt hiff0.mp (not_not.mpr h0')),
        ite_eq_right h1, ite_eq_left h0']; rfl
    · rw [ite_eq_left (hiff1.mpr h1), ite_eq_left (hiff0.mpr h0'),
        ite_eq_right h1, ite_eq_right h0']; rfl

private theorem wrapI_256_eq_toInt (u : U256) :
    Blanc.CL.wrapI 256 u.toNat = u.toInt := by
  unfold Blanc.CL.wrapI U256.toInt
  have hmod : (u.toNat : Int) % (2 ^ 256 : Int) = u.toNat := Int.emod_eq_of_lt (Int.natCast_nonneg _)
    (Int.ofNat_lt.mpr (U256.toNat_lt u))
  rw [hmod]
  split <;> split <;> omega

theorem neg_u256_toInt_of_lt {a : U256} (ha : a.toNat < 2 ^ 127) :
    (0 - a).toInt = -(a.toNat : Int) := by
  by_cases hz : a = 0
  · subst hz; decide
  · have hpos : 0 < a.toNat := by
      rcases Nat.eq_zero_or_pos a.toNat with h0 | hp
      · exact absurd (U256.toNat_inj _ _ (h0.trans U256.toNat_zero.symm)) hz
      · exact hp
    have hnat : (0 - a).toNat = 2 ^ 256 - a.toNat := by
      rw [U256.toNat_sub]
      have hz0 : (0 : U256).toNat = 0 := rfl
      rw [hz0]
      unfold Nat.lowBits
      omega
    unfold U256.toInt
    have hge : 2 ^ 255 ≤ (0 - a).toNat := by omega
    rw [ite_eq_right (by omega), hnat]
    omega

/-- A delta preimage names its account and currency. -/
theorem deltaPre_inj {x c y d : Address} (heq : deltaPre x c = deltaPre y d) : x = y ∧ c = d := by
  have hd32 : (deltaPre x c).drop 32 = (deltaPre y d).drop 32 := congrArg (·.drop 32) heq
  have ht32 : (deltaPre x c).take 32 = (deltaPre y d).take 32 := congrArg (·.take 32) heq
  unfold deltaPre at hd32 ht32
  rw [List.drop_left' (addrWord_length _), List.drop_left' (addrWord_length _)] at hd32
  rw [List.take_left' (addrWord_length _), List.take_left' (addrWord_length _)] at ht32
  constructor
  · have := congrArg (wordAt · 0) ht32
    unfold addrWord at this
    rw [← List.append_nil x.toU256.toBytes, wordAt_toBytes_append,
      ← List.append_nil y.toU256.toBytes, wordAt_toBytes_append] at this
    rw [← toAddress_toU256 x, ← toAddress_toU256 y, U256.toNat_inj _ _ this]
  · have := congrArg (wordAt · 0) hd32
    unfold addrWord at this
    rw [← List.append_nil c.toU256.toBytes, wordAt_toBytes_append,
      ← List.append_nil d.toU256.toBytes, wordAt_toBytes_append] at this
    rw [← toAddress_toU256 c, ← toAddress_toU256 d, U256.toNat_inj _ _ this]

/-- A checked signed posting changes the touched delta sum by precisely its signed
increment for the posted currency. -/
theorem accountDelta_signed_sum {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {caller cur : Address} {a : U256} {w w' : World}
    (hmem : a ≠ 0 → deltaPre caller cur ∈ T)
    (hs : DonateTStoreStep manager (deltaSlotU256 caller.toU256 cur.toU256) a w w')
    (c : Address) :
    ((deltaAccountsOf T c).map fun x => (delta w' x c : ℚ)).sum =
      ((deltaAccountsOf T c).map fun x => (delta w x c : ℚ)).sum +
        (if cur = c then (a.toInt : ℚ) else 0) := by
  by_cases h0 : a = 0
  · subst a
    have hd_eq : (deltaAccountsOf T c).map (fun x => (delta w' x c : ℚ)) =
        (deltaAccountsOf T c).map (fun x => (delta w x c : ℚ)) :=
      List.map_congr_left fun x _ => by
        unfold delta
        rw [deltaPosting_zero hs (hashSlot_lt _ _)]
    rw [hd_eq, show (0 : U256).toInt = 0 from rfl, Int.cast_zero]
    split <;> simp only [add_zero]
  · have hwritten : deltaPre caller cur ∈ T := hmem h0
    have bunchanged (x : Address) (hx : x ∈ deltaAccountsOf T c) (hneq : cur ≠ c ∨ x ≠ caller) :
        delta w' x c = delta w x c := by
      unfold deltaAccountsOf at hx
      obtain ⟨y, hy, hpre, hx_eq⟩ := mem_filterMap_ite (List.mem_dedup.mp hx)
      have hy' : deltaPre x c ∈ T := by rw [← hx_eq, hpre]; exact hy
      have hne_pre : deltaPre x c ≠ deltaPre caller cur := fun heq =>
        hneq.elim (fun h => h (deltaPre_inj heq).2.symm) (fun h => h (deltaPre_inj heq).1)
      have hd : hashSlot (deltaPre x c) 0 ≠ hashSlot (deltaPre caller cur) 0 :=
        hashSlot_ne_of_preApart apart (List.mem_append_left _ hy') (List.mem_append_left _ hwritten)
          (mem_slotOffsets (by decide)) (mem_slotOffsets (by decide)) (Or.inl hne_pre)
      have hc : hashSlot (deltaPre x c) 0 ≠ countSlot :=
        deltaSlot_ne_constantSlot apart hy' (by decide) slotOffsets_max_mem
      unfold delta
      rw [deltaPosting_other hs (hashSlot_lt _ _) hd hc]
    by_cases hcur : cur = c
    · subst hcur
      rw [ite_eq_left rfl]
      have hcaller_mem : caller ∈ deltaAccountsOf T cur := by
        unfold deltaAccountsOf
        rw [List.mem_dedup, List.mem_filterMap]
        refine ⟨deltaPre caller cur, hwritten, ?_⟩
        have hwa0 : wordAddr (wordAt (deltaPre caller cur) 0) = caller := by
          unfold deltaPre addrWord
          rw [wordAt_toBytes_append, wordAddr_addrWord_toNat]
        rw [ite_eq_left (congrArg (fun a => deltaPre a cur) hwa0)]
        exact congrArg some hwa0
      have hcaller_delta : delta w' caller cur = delta w caller cur + a.toInt := by
        unfold delta
        show Blanc.CL.wrapI 256 ((w'.transientStorage.getD manager Storage.empty).get (Nat.toU256 _)).toNat =
          Blanc.CL.wrapI 256 ((w.transientStorage.getD manager Storage.empty).get (Nat.toU256 _)).toNat + a.toInt
        rw [← deltaSlotU256_eq, hs.slotVal, wrapI_256_eq_toInt, wrapI_256_eq_toInt,
          hs.intAdd]
      let rest := (deltaAccountsOf T cur).erase caller
      have hperm : (deltaAccountsOf T cur).Perm (caller :: rest) :=
        List.perm_cons_erase hcaller_mem
      have hrest_map : rest.map (fun x => (delta w' x cur : ℚ)) =
          rest.map (fun x => (delta w x cur : ℚ)) :=
        List.map_congr_left fun x hx => by
          have hx' : x ∈ deltaAccountsOf T cur := List.erase_sublist.subset hx
          have hne : x ≠ caller := fun h => by
            subst h
            exact ((List.nodup_cons.mp (hperm.nodup_iff.mp (List.nodup_dedup _))).1) hx
          rw [bunchanged x hx' (Or.inr hne)]
      rw [(hperm.map _).sum_eq, (hperm.map _).sum_eq]
      simp only [List.map_cons, List.sum_cons, hrest_map, hcaller_delta, Int.cast_add]
      ring
    · rw [ite_eq_right hcur, add_zero]
      exact congrArg List.sum (List.map_congr_left fun x hx => congrArg Int.cast (bunchanged x hx (Or.inl hcur)))

/-- **One checked posting, read at one listed delta**: the posted account's delta in the posted
currency moves by the signed amount, every other listed delta stays. -/
theorem deltaPosting_point {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {caller cur : Address} {a : U256} {w w' : World}
    (hmem : a ≠ 0 → deltaPre caller cur ∈ T)
    (hs : DonateTStoreStep manager (deltaSlotU256 caller.toU256 cur.toU256) a w w')
    {x c : Address} (hx : deltaPre x c ∈ T) :
    delta w' x c = delta w x c + if x = caller ∧ c = cur then a.toInt else 0 := by
  by_cases h0 : a = 0
  · subst a
    unfold delta
    rw [deltaPosting_zero hs (hashSlot_lt _ _), show (0 : U256).toInt = 0 from rfl, ite_self, add_zero]
  by_cases he : x = caller ∧ c = cur
  · obtain ⟨rfl, rfl⟩ := he
    rw [ite_eq_left ⟨rfl, rfl⟩]
    unfold delta
    show Blanc.CL.wrapI 256 ((w'.transientStorage.getD manager Storage.empty).get (Nat.toU256 _)).toNat =
      Blanc.CL.wrapI 256 ((w.transientStorage.getD manager Storage.empty).get (Nat.toU256 _)).toNat + a.toInt
    rw [← deltaSlotU256_eq, hs.slotVal, wrapI_256_eq_toInt, wrapI_256_eq_toInt, hs.intAdd]
  · rw [ite_eq_right he, add_zero]
    have hne_pre : deltaPre x c ≠ deltaPre caller cur := fun heq => he (deltaPre_inj heq)
    have hd : hashSlot (deltaPre x c) 0 ≠ hashSlot (deltaPre caller cur) 0 :=
      hashSlot_ne_of_preApart apart (List.mem_append_left _ hx) (List.mem_append_left _ (hmem h0))
        (mem_slotOffsets (by decide)) (mem_slotOffsets (by decide)) (Or.inl hne_pre)
    have hc : hashSlot (deltaPre x c) 0 ≠ countSlot :=
      deltaSlot_ne_constantSlot apart hx (by decide) slotOffsets_max_mem
    unfold delta
    rw [deltaPosting_other hs (hashSlot_lt _ _) hd hc]

theorem deltaPosting_deltaSum {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {caller cur : Address} {a : U256} {w w' : World}
    (ha : a.toNat < 2 ^ 127)
    (hmem : 0 - a ≠ 0 → deltaPre caller cur ∈ T)
    (hs : DonateTStoreStep manager (deltaSlotU256 caller.toU256 cur.toU256) (0 - a) w w')
    (c : Address) :
    ((deltaAccountsOf T c).map fun x => (delta w' x c : ℚ)).sum =
      ((deltaAccountsOf T c).map fun x => (delta w x c : ℚ)).sum -
        (if cur = c then (a.toNat : ℚ) else 0) := by
  rw [accountDelta_signed_sum apart hmem hs c, neg_u256_toInt_of_lt ha, Int.cast_neg, Int.cast_natCast]
  split <;> ring

end Blanc.V4.Proof
