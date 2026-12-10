import Blanc.Lift.Basic
import Blanc.Lift.CallKeepRun
import Blanc.Chain.FrameFacts

/-! # Settlement world of a recorded call followed by another call -/

namespace Blanc.Chain

open Jaune Blanc.Lift

/-- A prefix of an actual frame run reaches its last state under the driver invariants. -/
theorem reaches_of_prefix {r site : Frame.Running} (path : Frame.Run.Prefix r site) :
    Frame.Running.Reaches r site := by
  refine Frame.Run.prefix_induction (P := Frame.Running.Reaches r)
    (fun step seen => seen.next step) ?_ path .refl
  intro state child pending pc result resumed spawn actual next seen
  obtain ⟨value, eq, continued⟩ := resumeCaller_ok next
  apply seen.resume spawn _ continued
  cases actual with
  | done entered => exact .done (eq ▸ entered)
  | ran entered => exact Frame.Returns.of_run entered eq

/-- A call's raw record supplies the returned result for the driver's settlement invariants. -/
theorem returns_of_callItem {child : Frame} {made : CallView.Call} {inside : List CallView.Item}
    {result : Frame.Result} (item : CallItemOf child made inside) (success : made.result = .ok result) :
    Frame.Returns child result := by
  rcases item with ⟨_, entered, _, _⟩ | ⟨_, _, _, run, entered, _, recorded, _⟩
  · exact .done (success ▸ entered)
  · apply Frame.Returns.of_run entered
    rw [(Frame.run_iff ..).mp ⟨run⟩, ← recorded, success]

/-- If the frame made another immediate call, it resumed after the first. The trace records
the settled world of that successful first call in the resumed state. -/
theorem CallView.first_success_world {r : Frame.Running} {e : Frame.Run.End} (run : Frame.Run r e)
    {made : CallView.Call} {inside : List CallView.Item} {after world : World}
    {next : CallView.Item} {rest : List CallView.Item} {output : Bytes} {gas : Nat}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (first : CallView.calls (CallView.tried run) = .call made inside after :: next :: rest)
    (success : made.result = .ok (.success output gas meter world sub trail)) : after = world := by
  cases run with
  | stop | halt | callRanEnd | callDoneEnd =>
    have count := congrArg List.length first
    simp only [CallView.tried, CallView.calls, List.length_cons, List.length_nil] at count
    omega
  | next _ tail =>
    rw [CallView.tried, CallView.calls] at first
    exact CallView.first_success_world tail first success
  | callDone _ _ resumed _ | callRan _ _ _ resumed _ =>
    simp only [CallView.tried, CallView.calls, List.cons.injEq] at first
    cases first.1
    obtain ⟨res, settled, atWorld⟩ := resumeCaller_ok_world resumed
    cases Except.ok.inj (settled.symm.trans success)
    exact atWorld
termination_by sizeOf run

end Blanc.Chain
