import Blanc.Lift.SpinePredTable
import Blanc.Lift.UniswapV4.PositionManager.CallSites

/-! # The operand of every position-manager delegate call

The inventory covers every selector. The two preceding instructions put the executing
recipient in the target slot before the EVM resolves the target's code.
-/

namespace Blanc.Lift.UniswapV4.PositionManager

open Jaune Blanc.Chain Blanc.Lift
open CallSites (decT)

private def supportedSite (p : Nat) : Bool :=
  match decT p with
  | some (.next (.message .delegatecall)) => p == 0x1be1
  | some (.next (.message .call)) | some (.next (.message .staticcall)) => true
  | _ => false

private theorem sites_checked : CallSites.sites.all supportedSite = true := by decide +kernel

/-- All message operations in the deployed program are CALL, STATICCALL, or the single
DELEGATECALL. This also covers instructions that fail before creating a child. -/
theorem message_opcode_cases {F x : Frame.Run.Node} {m : MessageOp}
    (hc : F.start.context.code = code) (hp : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run)
    (op : x.start.context.code.getOp x.start.pc = some (.next (.message m))) :
    m = .call ∨ m = .staticcall ∨ (m = .delegatecall ∧ x.start.pc = 0x1be1) := by
  have site := List.all_eq_true.mp sites_checked _ (CallSites.posmFrame_message_site hc hp hx op)
  rw [spine_context_of_mem hx, hc] at op
  cases m <;> simp_all only [supportedSite, CallSites.decT_apply, beq_iff_eq, reduceCtorEq,
    Bool.false_eq_true, false_and, false_or, true_or, true_and, or_true]

private def predecessors : List (Nat × Nat) := [(0x1be1, 0x1be0), (0x1be0, 0x1bdf)]

private theorem predecessors_checked :
    startsAllAt (tablePredecessorAt predecessors) 0 (starts code.data.toList 0)
      code.data.toList = true := by decide +kernel

/-- Every delegate-call instruction reached in any position-manager frame entered at zero uses its own
recipient as the target operand. The gas argument is the gas remaining after `GAS`. -/
theorem delegatecall_site_operand {F x : Frame.Run.Node}
    (hc : F.start.context.code = code) (hp : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run)
    (op : x.start.context.code.getOp x.start.pc = some (.next (.message .delegatecall))) :
    x.start.pc = 0x1be1 ∧ ∃ rest, x.start.state.stack =
      x.start.state.gasLeft.toU256 :: F.start.context.recipient.toU256 :: rest := by
  obtain h | h | ⟨_, site⟩ := message_opcode_cases hc hp hx op
  · cases h
  · cases h
  obtain ⟨g, hg, hgx, pg, cg⟩ := spine_predecessor_of_table CallSites.code_startClosed
    predecessors_checked hc hp hx site (by decide) (p := 0x1be0) (by decide) (by decide +kernel)
  obtain ⟨a, ha, hag, pa, ca⟩ := spine_predecessor_of_table CallSites.code_startClosed
    predecessors_checked hc hp hg pg (by decide) (p := 0x1bdf) (by decide) (by decide +kernel)
  have oa : a.start.context.code.getOp a.start.pc = some (.next (.plain .address)) := by
    rw [ca, pa]
    exact CallSites.op_next (by decide +kernel)
  have og : g.start.context.code.getOp g.start.pc = some (.next (.plain .gas)) := by
    rw [cg, pg]
    exact CallSites.op_next (by decide +kernel)
  have address := (step_address (parentNext_nextOp oa hag).1.toNextOpRun).1
  have gas := (step_gas (parentNext_nextOp og hgx).1.toNextOpRun).1
  rw [address, spine_context_of_mem ha] at gas
  exact ⟨site, _, gas⟩

end Blanc.Lift.UniswapV4.PositionManager
