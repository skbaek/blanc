import Blanc.Uniswap.V4.Proof.SegmentGetterGroupWorld
import Blanc.Uniswap.V4.Proof.SegmentQuietAccountingGetterRule

/-! Segment accounting for the deployed manager's checked getter selector group. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

private theorem getter_segment_entry {F n : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (hist : SpineHist getterOb [] F) (start : SegStartDone F prev n) : prev = none ∧ n = F := by
  have noSpawn (w : Frame.Run.Node) (mem : w ∈ Frame.Run.spine F.run) : nodeSpawn w = none :=
    getterOb_no_spawn (hist.mem mem).choose_spec.2
  rcases start with entry | ⟨w, _, mem, call, _⟩ | ⟨_, mem, call⟩
  · exact entry
  · have absent := noSpawn w mem
    unfold nodeSpawn spawnOf bare at absent
    unfold IsRanCall at call
    cases head : w.head <;> simp only [head, Bool.false_eq_true, reduceCtorEq] at call absent
  · have absent := noSpawn n mem
    unfold nodeSpawn spawnOf bare at absent
    unfold IsDoneCall at call
    cases head : n.head <;> simp only [head, Bool.false_eq_true, reduceCtorEq] at call absent

/-- Every successful segment of a checked deployed reader satisfies the accounting rule.
The rule preserves both kinds of storage words and keeps actual hash preimages in the book prefix. -/
theorem getterSelector_segmentRules {F : Frame.Run.Node}
    (selector : GetterSelector (calldataSelector F.start.context.calldata)) : SegmentRulesAt F := by
  by_cases interface : calldataSelector F.start.context.calldata = 0x01ffc9a7
  · exact supportsInterface_segmentRules (calldataWord_shr_of_selector interface (by decide))
  intro S prev n m G frame finished _ _ start finish _ _ code _ fresh parse related
  obtain ⟨ex, exitEq⟩ := rawFinished_ok finished
  have stops : Stops ex := by
    rw [exitEq] at finished
    cases ex <;> trivial
  have hist := getterSelector_spineHist frame.code frame.entered exitEq stops selector
  obtain ⟨rfl, rfl⟩ := getter_segment_entry hist start
  have words := getterSpine_words hist code finish.1
  have noSpawn := getterOb_no_spawn (hist.mem finish.1).choose_spec.2
  exact quiet_segment_no_calls words rfl noSpawn fresh parse related

end Blanc.V4.Proof
