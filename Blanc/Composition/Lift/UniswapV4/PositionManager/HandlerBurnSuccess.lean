import Blanc.Lift.CallRunWords
import Blanc.Lift.SpineCall
import Blanc.Composition.Lift.UniswapV4.PositionManager.TailKit
import Blanc.Chain.HistoryFrames

/-! The burn propagates a failed manager call through the shared revert block. -/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall

open Jaune Blanc.Lift Blanc.Chain Blanc.Chain.CallView
open HandlerKit TailKit SubscribeWalk

/-- The burn's CALL and its test of the status word, starting at 0x433d. -/
def burnCallSite : SFunc :=
  .next (.message .call) (.next (.plain (.dup 0)) (.next (.plain .iszero)
    (.next (.push [0x13, 0xc9] (by decide)) (.branch t_4344_c326 t_13c9_c326))))

/-- When a finished frame reached the burn call, its CALL spawned a successful child.
A refused CALL and a failed child both leave a zero flag and go to REVERT. -/
theorem burnCall_success {F nd : Frame.Run.Node} {ek : Option Frame.Run.Node}
    (rules : nd.start.context.block.rules.stateGas = none)
    (run : SFunc.RunPrefix cert nd burnCallSite ek) :
    Ends F (∃ s, nodeSpawn nd = some s ∧ succeeded s.result = true) nd ek := by
  unfold burnCallSite at run
  cases run with
  | cut hop last => exact Ends.last last (not_finish_of_op hop (fun _ h => by cases h))
  | @next _ nx _ _ _ hop step next _ hs =>
    obtain ⟨_, _, _, _, _, _, _, _, args⟩ := call_run_words rules step
    obtain ⟨flag, hst⟩ := NextOp.call_run_stack args step
    have returned := hst
    refine Ends.cons (e := ek) next ?_
    have hc := (parentNext_context next).1
    have hm : nx.start.state.memory.ByteEq nx.start.state.memory := fun _ => rfl
    have hw : nx.start.state.world = nx.start.state.world := rfl
    let Q := ∃ s, nodeSpawn nd = some s ∧ succeeded s.result = true
    show Ends F Q nx ek
    step_spine_all
    refine cpsPre_branch (R := Ends F Q) hs hc hst hm hw ?_ ?_
    · intro _ hz _ _ _ _ _
      have nonzero : flag ≠ 0 := fun h => by rw [h] at hz; exact absurd hz (by decide)
      obtain ⟨s, sp, _, _, _, _, _, _, _, _, _, _, result⟩ :=
        callNode_success hop next rules args returned nonzero
      exact Ends.of_true ⟨s, sp, by rw [result]; rfl⟩
    · intro nx _ hs hc hst hm hw
      show Ends F Q nx ek
      dsimp only [t_13c9_c326] at hs
      step_spine_all
      refine cpsPre_jump (show cert.prog[329]? = some t_23fe_c329 from rfl) hs hc hst hm hw ?_
      intro nx hs _ _ _ _
      exact TailWalk.closed hs ⟨⟨_, _, quiet_checked, closed_checked, by decide +kernel⟩,
        by decide +kernel⟩

end Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall
