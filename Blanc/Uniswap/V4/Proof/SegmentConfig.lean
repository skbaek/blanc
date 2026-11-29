import Blanc.Lift.UniswapV4.PoolManager.ConfigSpine
import Blanc.Uniswap.V4.Proof.SegmentPlainStorage
import Blanc.Uniswap.V4.Proof.SegmentStart

/-! Accounting for the two checked manager configuration selectors. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

private theorem config_finishing_node {F m : Frame.Run.Node} {out : Bytes} {st : Frame.State}
    (raw : F.exit = .ok (.finished out st)) (member : m ∈ Frame.Run.spine F.run)
    (stop : m.start.getOp = some (.halt .stop)) : nodeWorldN m = st.world ∧ nodeSpawn m = none := by
  obtain ⟨_, same, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F m).mpr member
  have hex := same.trans raw
  rcases m with ⟨r, exit, run⟩
  dsimp only at hex stop
  subst exit
  have step := step_of_halt (l := .stop) stop
  have finish := (run_of_halt run step).1
  have equal : Frame.Exit.finished [] r.state = .finished out st := Except.ok.inj finish
  refine ⟨congrArg (fun s : Frame.State => s.world) (Frame.Exit.finished.inj equal).2, ?_⟩
  cases run with
  | halt => rfl
  | next h | callDone h | callRan h | callDoneEnd h | callRanEnd h =>
    rw [step] at h
    cases h

/-- Configuration calls have a single segment. Their writes leave all mapped persistent words
and every transient word unchanged. -/
theorem configSegment_words (method : ConfigMethod) {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    (selector : managerSelectorWord F.start.context = method.selector)
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (size : FrameSized F)
    (start : SegStartDone F prev n) (finish : SegEndN n m) :
    prev = none ∧ nodeSpawn m = none ∧
      (∀ k, plainSlots ≤ k → k < 2 ^ 256 → sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k) ∧
      (∀ k, tload manager (nodeWorldN m) k = tload manager (nodeWorldN n) k) := by
  obtain ⟨out, st, raw⟩ := rawFinished_form finished
  have observations := method.frame_spine frame raw selector
  have noCall (w : Frame.Run.Node) (hw : w ∈ Frame.Run.spine F.run) : IsCallNode w = false := by
    obtain ⟨_, _, ob⟩ := observations.mem hw
    exact Bool.eq_false_iff.mpr ob.2.2.1
  have entry := segStartDone_of_no_call noCall start
  obtain ⟨hp, hn⟩ := entry
  subst prev
  subst n
  have done := finish.2.1
  rw [noCall m finish.1, Bool.false_or] at done
  obtain ⟨_, _, observed⟩ := observations.mem finish.1
  have stop := observed.2.2.2 done
  obtain ⟨world, noSpawn⟩ := config_finishing_node raw finish.1 stop
  have writes := method.exit_words frame finished size raw selector
  refine ⟨rfl, noSpawn, ?_, ?_⟩
  · intro k lower upper
    have outside : k.toU256 ≠ method.slot := by
      intro eq
      have he := congrArg U256.toNat eq
      rw [U256.toNat_toU256_of_lt upper] at he
      exact Nat.not_lt_of_ge lower (he ▸ method.slot_lt)
    unfold sload
    rw [world]
    exact congrArg U256.toNat (writes.persistent manager k.toU256 outside)
  · intro k
    unfold tload
    rw [world, writes.transient]
    rfl

/-- A selected configuration frame has one segment and preserves all masked accounting words. -/
theorem config_segmentRulesAt (method : ConfigMethod) {F : Frame.Run.Node}
    (selector : managerSelectorWord F.start.context = method.selector) : SegmentRulesAt F := by
  intro S prev n m G frame finished _ size start finish _ _ _ apart fresh parse related
  obtain ⟨rfl, noSpawn, persistent, transient⟩ :=
    configSegment_words method selector frame finished size start finish
  exact segment_plain_storage persistent transient rfl noSpawn apart fresh parse related

/-- Accounting for the deployed `setProtocolFeeController(address)` selector. -/
theorem segmentRulesAt_setProtocolFeeController {F : Frame.Run.Node}
    (selector : managerSelectorWord F.start.context = Nat.toU256 0x2d771389) : SegmentRulesAt F :=
  config_segmentRulesAt .setProtocolFeeController selector

/-- Accounting for the deployed `transferOwnership(address)` selector. -/
theorem segmentRulesAt_transferOwnership {F : Frame.Run.Node}
    (selector : managerSelectorWord F.start.context = Nat.toU256 0xf2fde38b) : SegmentRulesAt F :=
  config_segmentRulesAt .transferOwnership selector

end Blanc.V4.Proof
