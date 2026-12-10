import Blanc.Lift.SpineJumpIn
import Blanc.Lift.UniswapV4.PositionManager.CallSites

/-! # The incoming jump at the liquidity query -/

namespace Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites

open Jaune Blanc.Chain Blanc.Lift

private def queryJumpOk (pc : Nat) (words : List AVal) : Bool :=
  jumpInAtM CallSites.decT 0x2f0f [0x2f0e] [] false pc words &&
    retModeOkAt cert CallSites.decT 0x2f0f [] pc words

private def entries := List.range 369

private def batch (i : Nat) := List.range' (41 * i) 41

private theorem checked0 : scanClosedOnB cert queryJumpOk entries (batch 0) = true := by
  decide +kernel

private theorem checked1 : scanClosedOnB cert queryJumpOk entries (batch 1) = true := by
  decide +kernel

private theorem checked2 : scanClosedOnB cert queryJumpOk entries (batch 2) = true := by
  decide +kernel

private theorem checked3 : scanClosedOnB cert queryJumpOk entries (batch 3) = true := by
  decide +kernel

private theorem checked4 : scanClosedOnB cert queryJumpOk entries (batch 4) = true := by
  decide +kernel

private theorem checked5 : scanClosedOnB cert queryJumpOk entries (batch 5) = true := by
  decide +kernel

private theorem checked6 : scanClosedOnB cert queryJumpOk entries (batch 6) = true := by
  decide +kernel

private theorem checked7 : scanClosedOnB cert queryJumpOk entries (batch 7) = true := by
  decide +kernel

private theorem checked8 : scanClosedOnB cert queryJumpOk entries (batch 8) = true := by
  decide +kernel

private theorem queryJump_closed :
    ScanClosed cert (fun pc a => queryJumpOk pc a = true) entries := by
  intro k member e f entryAt programAt
  have bound := List.mem_range.mp member
  let batchIndex := k / 41
  have classified : batchIndex = 0 ∨ batchIndex = 1 ∨ batchIndex = 2 ∨ batchIndex = 3 ∨
      batchIndex = 4 ∨ batchIndex = 5 ∨ batchIndex = 6 ∨ batchIndex = 7 ∨ batchIndex = 8 := by
    unfold batchIndex
    omega
  have inside : k ∈ batch batchIndex := by
    rw [batch, List.mem_range']
    unfold batchIndex
    exact ⟨k % 41, by omega, by omega⟩
  have checked : scanClosedOnB cert queryJumpOk entries (batch batchIndex) = true := by
    rcases classified with h | h | h | h | h | h | h | h | h <;> rw [h]
    · exact checked0
    · exact checked1
    · exact checked2
    · exact checked3
    · exact checked4
    · exact checked5
    · exact checked6
    · exact checked7
    · exact checked8
  exact scanClosedOnB_spec checked k inside e f entryAt programAt

/-- The query at `0x2f0f` is entered only from the packet builder's terminal jump. -/
theorem liquidityQuery_pred {F x : Frame.Run.Node} (codeEq : F.start.context.code = code)
    (entry : F.start.pc = 0) (member : x ∈ Frame.Run.spine F.run) (site : x.start.pc = 0x2f0f) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x2f0e ∧
      ∃ target, y.start.state.stack = target :: x.start.state.stack ∧
        x.start.state.memory = y.start.state.memory := by
  let Q (mode : Bool) (pc : Nat) (words : List AVal) := mode = false ∧ queryJumpOk pc words = true
  let K (mode : Bool) := if mode then [] else entries
  have closure (mode : Bool) : ScanClosed cert (Q mode) (K mode) := by
    cases mode
    · intro k hk e f entryAt programAt
      have scan := queryJump_closed k hk e f entryAt programAt
      exact ⟨fun pa member => ⟨rfl, scan.1 pa member⟩, scan.2⟩
    · intro k hk
      cases hk
  have calls : CallsIn code cert Q K (fun r => decide (r.toNat = 0x2f0f)) := by
    refine callsIn_retModeAt (dec := CallSites.decT) (tpcs := []) CallSites.decT_apply ?_ ?_ ?_
    · intro mode pc a checked
      have metadata := checked.2
      simp only [queryJumpOk, Bool.and_eq_true] at metadata
      exact metadata.2
    · intro k e entryAt
      have length : cert.entries.length = 369 := by decide +kernel
      exact List.mem_range.mpr (length ▸ (List.getElem?_eq_some_iff.mp entryAt).1)
    · intro k e _ h
      cases h
  obtain ⟨y, hy, next, source, jumped⟩ := spine_jumpIn_mode
    (sites := [0x2f0e]) (retSites := []) (R := fun _ => True) cert_check CallSites.decT_apply
    closure (fun _ _ _ _ _ _ _ _ => trivial) calls
    (fun mode pc a checked => by
      rw [checked.1]
      have metadata := checked.2
      simp only [queryJumpOk, Bool.and_eq_true] at metadata
      exact metadata.1)
    (by decide) codeEq entry member site (by decide)
  have sourcePc : y.start.pc = 0x2f0e := by
    simpa only [List.append_nil, List.contains_cons, List.contains_nil, Bool.or_false,
      beq_iff_eq] using source
  have opcode : y.start.context.code.getOp y.start.pc = some (.jump .jump) := by
    rw [spine_context_of_mem hy, codeEq, sourcePc]
    exact CallSites.op_jump (by decide +kernel)
  have jumpCode := opcode
  rw [spine_context_of_mem hy, codeEq] at jumpCode
  rcases jumped with ⟨_, target, rest, stack, _⟩ | ⟨conditional, _⟩
  · obtain ⟨r, step, _, state⟩ := parentNext_jumpOp opcode next
    have popped := (jump_run stack step).2.2
    exact ⟨y, hy, next, sourcePc, target, by rw [← state]; exact popped.machine.stack,
      by rw [← state]; exact popped.memory_eq⟩
  · rw [jumpCode] at conditional
    cases conditional

end Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites
