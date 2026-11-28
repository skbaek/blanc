import Blanc.Lift.UniswapV4.PoolManager.ManagerOps
import Blanc.Lift.CodeStarts
import Blanc.Uniswap.V4.Proof.Interface

/-!
# The manager's entry step, the step after each of its calls, and J9 for every frame

Bytecode facts about `Blanc.V4.managerCode` in the interface's `ManagerFrame` form, the walk-side
code facts of `Blanc/Uniswap/V4/Proof/SolvencyInterface.lean` and
`Blanc/Uniswap/V4/Proof/FeeAccrual.lean` (both files declare `ManagerEntryNotCallStatement`, so
their instances live in two modules, `WalkFacts` and `FeeWalkFacts`, over the theorems here).

* `managerCode_getOp_zero`: the code begins with `PUSH1` (`0x60 0xa0`), so a manager frame's first
  node neither calls out (`managerFrame_entry_not_call`) nor finishes
  (`managerFrame_entry_not_finish`).
* `managerCode_startClosed`, `managerCode_startsOk`: by evaluation over the lifted bytes, the code
  is start-closed (`Blanc.Lift.StartClosed`), and no instruction start holds `CALLCODE`,
  `DELEGATECALL` or `SELFDESTRUCT`, nor a message operation directly followed by another. So
  **every** manager frame, stopping or not, runs at instruction starts
  (`Blanc.Lift.frame_spine_startAt`), executes none of the three (`managerFrame_noDelegate_all`,
  J9 without the stopping premise), and resumes from a call at a node that does not call out
  (`managerFrame_resume_not_call`). The raw bytes do hold five adjacent pairs of message-operation
  bytes (at 474, 889, 10779, 11259, 17070), all inside `PUSH` immediates.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- The lifted code begins with a push. -/
theorem code_getOp_zero : OpQuiet (code.getOp 0) = true := by decide +kernel

/-- **`managerCode` begins with `PUSH1`**: its first operation is neither a message nor a halting
operation. -/
theorem managerCode_getOp_zero : OpQuiet (Blanc.V4.managerCode.getOp 0) = true := by
  rw [← code_eq_managerCode]; exact code_getOp_zero

/-- **A manager frame's first node does not call out.** -/
theorem managerFrame_entry_not_call {F : Frame.Run.Node} (hF : Blanc.V4.Proof.ManagerFrame F) :
    IsCallNode F = false :=
  isCallNode_of_opQuiet (by rw [hF.code, hF.entered.pc]; exact managerCode_getOp_zero)

/-- **A manager frame's first node does not finish it.** -/
theorem managerFrame_entry_not_finish {F : Frame.Run.Node} (hF : Blanc.V4.Proof.ManagerFrame F) :
    IsFinishNode F = false :=
  isFinishNode_of_opQuiet (by rw [hF.code, hF.entered.pc]; exact managerCode_getOp_zero)

/-! ## Instruction starts of the manager's code -/

theorem code_noStack :
    startsAll (fun b _ => b != 0xE6 && b != 0xE7 && b != 0xE8) (starts code.data.toList 0)
      code.data.toList = true := by decide +kernel

theorem code_scan : opStarts code = starts code.data.toList 0 := by decide +kernel

theorem code_startsOk : startsAll startOk (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

/-- **The manager's code is start-closed.** -/
theorem managerCode_startClosed : StartClosed Blanc.V4.managerCode := by
  rw [← code_eq_managerCode]; exact ⟨code_noStack, code_scan⟩

theorem managerCode_startsOk :
    startsAll startOk (starts Blanc.V4.managerCode.data.toList 0) Blanc.V4.managerCode.data.toList = true := by
  rw [← code_eq_managerCode]; exact code_startsOk

/-- **J9 for every manager frame**, stopping or not: no node of its spine executes `SELFDESTRUCT`,
`DELEGATECALL` or `CALLCODE`. -/
theorem managerFrame_noDelegate_all {F : Frame.Run.Node} (hcode : F.start.context.code = Blanc.V4.managerCode)
    (hpc : F.start.pc = 0) : ∀ w ∈ Frame.Run.spine F.run, NoDelegateOrDestruct w := by
  intro w hw
  obtain ⟨hc, hs⟩ := frame_spine_startAt managerCode_startClosed hcode hpc w hw
  unfold NoDelegateOrDestruct
  rw [hc]
  exact (startOk_spec managerCode_startsOk hs).1

/-- **The step after a call is not a call**, for every manager frame: on its spine, the node after
any node that calls out does not call out. -/
theorem managerFrame_resume_not_call {F : Frame.Run.Node} (hF : Blanc.V4.Proof.ManagerFrame F) :
    ∀ c ∈ Frame.Run.spine F.run, IsCallNode c = true →
      ∀ n, c.parentNext = some n → IsCallNode n = false := by
  intro c hc hcall n hn
  obtain ⟨hcc, hs⟩ := frame_spine_startAt managerCode_startClosed hF.code hF.entered.pc c hc
  obtain ⟨x, hx⟩ := isCallNode_getOp hcall
  have hpc : n.start.pc = c.start.pc + 1 := by
    rcases parentNext_step hn with h | ⟨ch, q, h⟩
    · obtain ⟨ch, q, pc, hy⟩ := isCallNode_step hcall
      rw [hy] at h; cases h
    · exact (step_spawn_pc h).choose_spec.2
  have hnc : n.start.context.code = Blanc.V4.managerCode := by
    rw [(parentNext_context hn).1]; exact hcc
  cases hm : IsCallNode n
  · rfl
  · obtain ⟨y, hy⟩ := isCallNode_getOp hm
    rw [hnc, hpc] at hy
    rw [hcc] at hx
    exact absurd hy ((startOk_spec managerCode_startsOk hs).2 x hx y)

end Blanc.Lift.UniswapV4.PoolManager
