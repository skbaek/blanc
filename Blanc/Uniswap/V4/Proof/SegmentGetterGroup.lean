import Blanc.Uniswap.V4.Proof.SegmentGetterGroupWorld
import Blanc.Uniswap.V4.Proof.SegmentQuietAccountingGetterRule
import Blanc.Uniswap.V4.Proof.SegmentStart

/-! Segment accounting for the deployed manager's checked getter selector group. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

private theorem getter_segment_entry {F n : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (hist : SpineHist getterOb [] F) (start : SegStartDone F prev n) : prev = none ∧ n = F :=
  segStartDone_of_no_spawn (fun _ mem => getterOb_no_spawn (hist.mem mem).choose_spec.2) start

/-- A getter segment starts at entry, preserves the manager's words and opens no child. -/
theorem getterSegment_words {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (selector : GetterSelector (calldataSelector F.start.context.calldata))
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (start : SegStartDone F prev n) (finish : SegEndN n m)
    (code : ((nodeWorldN n).state.get manager).code.size ≠ 0) :
    prev = none ∧ WordsEq (nodeWorldN n) (nodeWorldN m) ∧ nodeSpawn m = none := by
  obtain ⟨ex, exitEq⟩ := rawFinished_ok finished
  have stops : Stops ex := by
    rw [exitEq] at finished
    cases ex <;> trivial
  have hist := getterSelector_spineHist frame.code frame.entered exitEq stops selector
  obtain ⟨rfl, rfl⟩ := getter_segment_entry hist start
  have words := getterSpine_words hist code finish.1
  have noSpawn := getterOb_no_spawn (hist.mem finish.1).choose_spec.2
  exact ⟨rfl, words, noSpawn⟩

/-- Every successful segment of a checked deployed reader satisfies the accounting rule.
The rule preserves both kinds of storage words and keeps actual hash preimages in the book prefix. -/
theorem getterSelector_segmentRules {F : Frame.Run.Node}
    (selector : GetterSelector (calldataSelector F.start.context.calldata)) : SegmentRulesAt F := by
  by_cases interface : calldataSelector F.start.context.calldata = 0x01ffc9a7
  · exact supportsInterface_segmentRules (calldataWord_shr_of_selector interface (by decide))
  intro S prev n m G frame finished _ _ start finish _ _ _ _ _ code _ fresh parse related
  obtain ⟨rfl, words, noSpawn⟩ := getterSegment_words selector frame finished start finish code
  exact quiet_segment_no_calls words rfl noSpawn fresh parse related

end Blanc.V4.Proof
