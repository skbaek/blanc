import Blanc.Lift.Sound
import Blanc.Lift.Transfer
import Blanc.Chain.SpineBridge

/-!
# Which operations call out or finish a frame

Contract-neutral facts relating a spine node's kind (`Blanc.Chain.IsCallNode`,
`Blanc.Chain.IsFinishNode`) to the operation its bytes hold at its program counter.

* `step_spawn_getOp`, `isCallNode_getOp`: a node that calls out executes a message operation;
* `isFinishNode_getOp`: a node that finishes its frame executes a halting operation;
* `OpQuiet`, `isCallNode_of_opQuiet`, `isFinishNode_of_opQuiet`: a node whose operation is not a
  message or halting operation (a push, a plain operation, a jump, or an undecodable byte)
  neither calls out nor finishes.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-! ## Node kinds and operations -/

/-- A step that spawns a child executes a message operation at the program counter. -/
theorem step_spawn_getOp {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (h : step r = .ok (.spawn child p pc)) :
    ∃ x, r.context.code.getOp r.pc = some (.next (.message x)) := by
  unfold step at h
  split at h
  · cases h
  · rename_i n hop
    have h' := Except.ok.inj h
    cases n with
    | message x => exact ⟨x, hop⟩
    | push xs hb => exact absurd h' ofHalt_ne_spawn
    | plain op => exact absurd h' ofHalt_ne_spawn
    | dupn i => exact absurd h' ofHalt_ne_spawn
    | swapn i => exact absurd h' ofHalt_ne_spawn
    | exchange i => exact absurd h' ofHalt_ne_spawn
  · have h' := Except.ok.inj h
    unfold Step.ofJump at h'
    split at h' <;> cases h'
  · rename_i l _
    cases hl : HaltOp.step r.context r.state l <;> rw [hl] at h <;> cases h

/-- A node that calls out is a node whose step spawns. -/
theorem isCallNode_step {w : Frame.Run.Node} (h : IsCallNode w = true) :
    ∃ child p pc, step w.start = .ok (.spawn child p pc) := by
  rcases w with ⟨r, out, t⟩
  cases t <;>
    simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_none,
      Bool.false_eq_true] at h <;>
    exact ⟨_, _, _, by assumption⟩

/-- A node that calls out executes a message operation. -/
theorem isCallNode_getOp {w : Frame.Run.Node} (h : IsCallNode w = true) :
    ∃ x, w.start.context.code.getOp w.start.pc = some (.next (.message x)) := by
  rcases w with ⟨r, out, t⟩
  cases t <;>
    simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_none,
      Bool.false_eq_true] at h <;>
    exact step_spawn_getOp (by assumption)

/-- A node that finishes its frame executes a halting operation. -/
theorem isFinishNode_getOp {w : Frame.Run.Node} (h : IsFinishNode w = true) :
    ∃ l, w.start.context.code.getOp w.start.pc = some (.halt l) := by
  rcases w with ⟨r, out, t⟩
  cases t with
  | halt hs =>
    rcases out with f | e
    · simp only [IsFinishNode, Frame.Run.Node.head, Bool.false_eq_true] at h
    · rcases e with ⟨o, st⟩ | ⟨o, st⟩ | ⟨reason, st⟩
      · simp only [Except.map] at hs
        unfold step at hs
        split at hs
        · cases hs
        · rename_i n _
          have h' := Except.ok.inj hs
          rcases nextOp_step_cases r n with ⟨s, e⟩ | ⟨c, p, e⟩ | ⟨rs, s, e⟩ <;> rw [e] at h' <;>
            cases h'
        · have h' := Except.ok.inj hs
          unfold Step.ofJump at h'
          split at h' <;> cases h'
        · rename_i l hop
          exact ⟨l, hop⟩
      · simp only [IsFinishNode, Frame.Run.Node.head, Bool.false_eq_true] at h
      · simp only [IsFinishNode, Frame.Run.Node.head, Bool.false_eq_true] at h
  | _ => simp only [IsFinishNode, Frame.Run.Node.head, Bool.false_eq_true] at h

/-- The operation at a program counter is neither a message operation nor a halting operation. -/
def OpQuiet : Option Op → Bool
  | some (.next (.message _)) => false
  | some (.halt _) => false
  | _ => true

theorem isCallNode_of_opQuiet {w : Frame.Run.Node}
    (h : OpQuiet (w.start.context.code.getOp w.start.pc) = true) : IsCallNode w = false := by
  cases hc : IsCallNode w
  · rfl
  · obtain ⟨x, hx⟩ := isCallNode_getOp hc
    rw [hx] at h
    cases h

theorem isFinishNode_of_opQuiet {w : Frame.Run.Node}
    (h : OpQuiet (w.start.context.code.getOp w.start.pc) = true) : IsFinishNode w = false := by
  cases hc : IsFinishNode w
  · rfl
  · obtain ⟨l, hl⟩ := isFinishNode_getOp hc
    rw [hl] at h
    cases h

end Blanc.Lift
