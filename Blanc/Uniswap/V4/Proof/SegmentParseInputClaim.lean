import Blanc.Uniswap.V4.Proof.SegmentParseInput

/-! The claim parser requires a separate old-field condition on arbitrary input lists. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- Finite separation still allows an old outer claim word to be nonzero,
even when the new inner input is fresh and the old pool relation holds. -/
theorem claim_parseZero_independent {h c : Address} (G : Ghost)
    (distinct : claimInnerPre h ≠ claimOuterPre h c)
    (apart : PreApart ([claimOuterPre h c] ++ [claimInnerPre h] ++ constantPres)) :
    ∃ w : World,
      FreshZero [claimOuterPre h c] [claimInnerPre h] w ∧
        RelOn [claimOuterPre h c] w G ∧
        ¬ ParseZero [claimOuterPre h c] ([claimOuterPre h c] ++ [claimInnerPre h]) w := by
  let outer := claimOuterPre h c
  let inner := claimInnerPre h
  let slot := hashSlot outer 0
  let w : World := ⟨(∅ : State).setStorageValue manager slot.toU256 1, ∅, ∅⟩
  have outerMem : outer ∈ [claimOuterPre h c] ++ [claimInnerPre h] ++ constantPres :=
    List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have innerMem : inner ∈ [claimOuterPre h c] ++ [claimInnerPre h] ++ constantPres :=
    List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  have zeroMem : 0 ∈ slotOffsets := mem_slotOffsets (by decide)
  refine ⟨w, ?_, ?_, ?_⟩
  · intro x hx _ _ j hj
    have xInner : x = inner := List.mem_singleton.mp hx
    subst x
    have disjointWord : slot.toU256 ≠ (hashSlot (claimInnerPre h) j).toU256 := by
      intro eq
      have slotEq := congrArg U256.toNat eq
      rw [U256.toNat_toU256_of_lt (hashSlot_lt outer 0),
        U256.toNat_toU256_of_lt (hashSlot_lt inner j)] at slotEq
      exact distinct (apart.1 inner innerMem outer outerMem j hj 0 zeroMem slotEq.symm).1
    constructor
    · unfold sload
      change ((((∅ : State).setStorageValue manager slot.toU256 1).get manager).storage.get
        (hashSlot (claimInnerPre h) j).toU256).toNat = 0
      rw [State.setStorageValue_get_self, Storage.get_set_ne _ disjointWord]
      simp only [State.get, Account.nil, Storage.get, Storage.empty,
        Std.TreeMap.empty_eq_emptyc, Std.TreeMap.getD_emptyc, U256.toNat_zero]
    · change (((∅ : TransientStorage).getD manager Storage.empty).get (hashSlot inner j).toU256).toNat = 0
      rw [Std.TreeMap.getD_emptyc]
      change ((∅ : Std.TreeMap U256 U256 compare).getD (hashSlot inner j).toU256 0).toNat = 0
      rw [Std.TreeMap.getD_emptyc]
      exact U256.toNat_zero
  · intro key hk
    have equal : key.idPre = outer := List.mem_singleton.mp (mem_poolKeysOf_iff.mp hk).1
    have outerLength : outer.length = 64 := by
      simp only [outer, claimOuterPre, mapPre, wordOf, List.length_append, addrWord_length,
        U256.length_toBytes]
    have wrong := congrArg List.length equal
    rw [(keyOfPre_holds key).1, outerLength] at wrong
    cases wrong
  · intro parsed
    have zero := parseZero_claim_of_old_outer parsed
      (List.mem_append_right [claimOuterPre h c] List.mem_cons_self)
      (fun mem => distinct (List.mem_singleton.mp mem)) List.mem_cons_self
    unfold claimBalance sload at zero
    change ((((∅ : State).setStorageValue manager slot.toU256 1).get manager).storage.get
      slot.toU256).toNat = 0 at zero
    rw [State.setStorageValue_get_self, Storage.get_set_self] at zero
    cases zero

end Blanc.V4.Proof
