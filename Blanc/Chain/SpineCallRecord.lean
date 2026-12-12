import Blanc.Chain.SpineBridge

/-! # Recorded results of a frame's own calls -/

namespace Blanc.Chain

open Jaune

private theorem recordFrom {r out} (t : Frame.Run r (.exit out))
    (path kept start enclosing counter) {x : Frame.Run.Node} {s : Spawn}
    (mem : x ∈ Frame.Run.spine t) (spawn : nodeSpawn x = some s) :
    ∃ c ∈ Frame.Run.callsFrom t path kept start enclosing counter,
      c.site.node = x ∧ c.child = s.child ∧ c.result = s.result := by
  cases t with
  | halt =>
    rw [Frame.Run.spine, List.mem_singleton] at mem
    subst x
    cases spawn
  | next _ rest =>
    rw [Frame.Run.spine, List.mem_cons] at mem
    rcases mem with rfl | mem
    · cases spawn
    rw [Frame.Run.callsFrom]
    exact recordFrom rest _ _ _ _ _ mem spawn
  | callDone _ _ _ rest =>
    rw [Frame.Run.spine, List.mem_cons] at mem
    rw [Frame.Run.callsFrom]
    rcases mem with rfl | mem
    · cases spawn
      exact ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩
    obtain ⟨c, found, same⟩ := recordFrom rest path kept false enclosing (counter + 1) mem spawn
    exact ⟨c, List.Mem.tail _ found, same⟩
  | callRan _ _ _ _ rest =>
    rw [Frame.Run.spine, List.mem_cons] at mem
    rw [Frame.Run.callsFrom]
    rcases mem with rfl | mem
    · cases spawn
      exact ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩
    obtain ⟨c, found, same⟩ := recordFrom rest path kept false enclosing (counter + 1) mem spawn
    exact ⟨c, List.Mem.tail _ (List.mem_append_right _ found), same⟩
  | callDoneEnd | callRanEnd =>
    rw [Frame.Run.spine, List.mem_singleton] at mem
    subst x
    cases spawn
    rw [Frame.Run.callsFrom]
    exact ⟨_, List.mem_cons_self, rfl, rfl, rfl⟩
termination_by sizeOf t

/-- The call at this node has this precise child and result, including
calls that finished at entry or returned to a failing caller. -/
theorem spine_call_record {F x : Frame.Run.Node} {s : Spawn}
    (mem : x ∈ Frame.Run.spine F.run) (spawn : nodeSpawn x = some s) :
    ∃ c ∈ Frame.Run.calls F.run, c.site.node = x ∧ c.child = s.child ∧ c.result = s.result :=
  recordFrom F.run [] true true [] 0 mem spawn

end Blanc.Chain
