import Blanc.Lift.UniswapV4.PositionManager.Permit2Census

/-! # The jump into the initializer's call block

`0x2941`, where the pool initializer stores the price and makes its call, is entered only by the
jump at `0x2940`, checked over every certificate entry.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.InitializePool

open Jaune Blanc.Lift
open Permit2 (allEntries batch batches batches_cover mem_allEntries)

/-- `0x2941` is entered only by the jump at `0x2940`. -/
def callBlockJumpOk (pc : Nat) (words : List AVal) : Bool :=
  jumpInAtM CallSites.decT 0x2941 [0x2940] [] false pc words &&
    retModeOkAt cert CallSites.decT 0x2941 [] pc words

private theorem jump0 : scanClosedOnB cert callBlockJumpOk allEntries (batch 0) = true := by
  decide +kernel
private theorem jump1 : scanClosedOnB cert callBlockJumpOk allEntries (batch 1) = true := by
  decide +kernel
private theorem jump2 : scanClosedOnB cert callBlockJumpOk allEntries (batch 2) = true := by
  decide +kernel
private theorem jump3 : scanClosedOnB cert callBlockJumpOk allEntries (batch 3) = true := by
  decide +kernel
private theorem jump4 : scanClosedOnB cert callBlockJumpOk allEntries (batch 4) = true := by
  decide +kernel
private theorem jump5 : scanClosedOnB cert callBlockJumpOk allEntries (batch 5) = true := by
  decide +kernel
private theorem jump6 : scanClosedOnB cert callBlockJumpOk allEntries (batch 6) = true := by
  decide +kernel
private theorem jump7 : scanClosedOnB cert callBlockJumpOk allEntries (batch 7) = true := by
  decide +kernel
private theorem jump8 : scanClosedOnB cert callBlockJumpOk allEntries (batch 8) = true := by
  decide +kernel

theorem callBlockJump_closed :
    ScanClosed cert (fun p a => callBlockJumpOk p a = true) allEntries := by
  refine scanClosed_of_batches batches batches_cover fun Ks member => ?_
  simp only [batches, List.range, List.range.loop, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at member
  rcases member with h | h | h | h | h | h | h | h | h <;> subst h
  · exact jump0
  · exact jump1
  · exact jump2
  · exact jump3
  · exact jump4
  · exact jump5
  · exact jump6
  · exact jump7
  · exact jump8

/-- A node at `0x2941` follows the jump at `0x2940`, which popped only its target. -/
theorem callBlock_pred {F x : Frame.Run.Node} (codeEq : F.start.context.code = code)
    (entry : F.start.pc = 0) (member : x ∈ Frame.Run.spine F.run) (site : x.start.pc = 0x2941) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x2940 ∧
      ∃ target, y.start.state.stack = target :: x.start.state.stack ∧
        x.start.state.memory = y.start.state.memory := by
  let Q (mode : Bool) (pc : Nat) (words : List AVal) :=
    mode = false ∧ callBlockJumpOk pc words = true
  let K (mode : Bool) := if mode then [] else allEntries
  have closure (mode : Bool) : ScanClosed cert (Q mode) (K mode) := by
    cases mode
    · intro k hk e f entryAt programAt
      have scan := callBlockJump_closed k hk e f entryAt programAt
      exact ⟨fun pa member => ⟨rfl, scan.1 pa member⟩, scan.2⟩
    · intro k hk
      cases hk
  have calls : CallsIn code cert Q K (fun r => decide (r.toNat = 0x2941)) := by
    refine callsIn_retModeAt (dec := CallSites.decT) (tpcs := []) CallSites.decT_apply ?_ ?_ ?_
    · intro mode pc a checked
      have metadata := checked.2
      simp only [callBlockJumpOk, Bool.and_eq_true] at metadata
      exact metadata.2
    · intro k e entryAt
      exact mem_allEntries entryAt
    · intro k e _ h
      cases h
  obtain ⟨y, hy, next, source, jumped⟩ := spine_jumpIn_mode
    (sites := [0x2940]) (retSites := []) (R := fun _ => True) cert_check CallSites.decT_apply
    closure (fun _ _ _ _ _ _ _ _ => trivial) calls
    (fun mode pc a checked => by
      rw [checked.1]
      have metadata := checked.2
      simp only [callBlockJumpOk, Bool.and_eq_true] at metadata
      exact metadata.1)
    (by decide) codeEq entry member site (by decide)
  have sourcePc : y.start.pc = 0x2940 := by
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

end Blanc.Lift.UniswapV4.PositionManager.InitializePool
