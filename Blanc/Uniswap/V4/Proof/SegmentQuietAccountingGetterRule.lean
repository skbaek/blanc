import Blanc.Uniswap.V4.Proof.SegmentQuietAccounting
import Blanc.Uniswap.V4.Proof.SegmentQuietAccountingGetter

/-! Segment accounting for a read-only spine and for the deployed supportsInterface frame. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift

private theorem readOnly_entry {F n : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (hF : ReadOnlySpine F) (hstart : SegStartDone F prev n) : prev = none ∧ n = F := by
  rcases hstart with h | ⟨c, hp, hm, hcall, _⟩ | ⟨hp, hm, hcall⟩
  · exact h
  · have hnone := (hF c hm).2.2
    unfold nodeSpawn spawnOf bare at hnone
    unfold IsRanCall at hcall
    cases hh : c.head <;> simp only [hh, Bool.false_eq_true, reduceCtorEq] at hcall hnone
  · have hnone := (hF n hm).2.2
    unfold nodeSpawn spawnOf bare at hnone
    unfold IsDoneCall at hcall
    cases hh : n.head <;> simp only [hh, Bool.false_eq_true, reduceCtorEq] at hcall hnone

/-- A native read-only spine has one segment. It preserves every accounting word and appends
no hashes, so the accounting result applies to any starting parse and related ghost. -/
theorem readOnlySpine_segment_effect {F n m : Frame.Run.Node} {S : List Bytes}
    {prev : Option Frame.Run.Node} {G : Ghost} (hF : ReadOnlySpine F)
    (hstart : SegStartDone F prev n) (hend : SegEndN n m) (hrel : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  obtain ⟨rfl, rfl⟩ := readOnly_entry hF hstart
  obtain ⟨hw, _, hcall⟩ := hF m hend.1
  have heq : WordsEq (nodeWorldN n) (nodeWorldN m) := by
    change nodeWorldN m = nodeWorldN n at hw
    rw [hw]
    exact WordsEq.refl _
  have hhashes : segPreN n m = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x hx
    obtain ⟨w, hm, hh⟩ := List.mem_filterMap.mp hx
    have hn := (hF w (List.mem_of_mem_take hm)).2.1
    rw [hn] at hh
    cases hh
  exact quiet_segment_no_hashes heq rfl hcall hhashes hrel

/-- The accounting clause of SegmentRulesDone for every successful deployed
supportsInterface(bytes4) segment. The certified dispatch supplies quietness,
including the absence of calls and hashes. -/
theorem supportsInterface_segment_effect {F n m : Frame.Run.Node} {S : List Bytes}
    {prev : Option Frame.Run.Node} {G : Ghost} (hF : ManagerFrame F)
    (hfin : Frame.rawFinished F.exit = true) (selector : SupportsInterfaceSelector F.start.context)
    (hstart : SegStartDone F prev n) (hend : SegEndN n m) (hrel : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' :=
  readOnlySpine_segment_effect (supportsInterface_readOnlySpine hF hfin selector) hstart hend hrel

/-- All accounting obligations for a manager frame selected by supportsInterface. -/
theorem supportsInterface_segmentRules {F : Frame.Run.Node} (selector : SupportsInterfaceSelector F.start.context) :
    SegmentRulesAt F := by
  intro S prev n m G frame finished _ _ start finish _ _ _ _ _ _ related
  exact supportsInterface_segment_effect frame finished selector start finish related

end Blanc.V4.Proof
