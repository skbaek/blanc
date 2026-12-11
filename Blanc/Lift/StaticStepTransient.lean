import Blanc.Chain.StaticCallFacts
import Blanc.Lift.SpineTransient

/-! # Transient storage across static calls on a frame's spine -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- A step other than `TSTORE` which spawns only a static child, if any, keeps the whole
transient store at the caller's next node. -/
theorem parentNext_static_transient {n nx : Frame.Run.Node}
    (next : n.parentNext = some nx)
    (noStore : n.start.context.code.getOp n.start.pc ≠ some (.next (.plain .tstore)))
    (static : ∀ s, nodeSpawn n = some s → s.child.message.context.isStatic = true) :
    nx.start.state.world.transientStorage = n.start.state.world.transientStorage := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd => cases next
  | next hs tail =>
    exact quiet_parentNext_transient (n := ⟨r, out, .next hs tail⟩) rfl next noStore
  | callDone hs he hr rest =>
    exact parentNext_callDone_transient (n := ⟨r, out, .callDone hs he hr rest⟩) rfl next
  | @callRan _ child _ _ cr raw _ _ hs he t hr rest =>
    have hst : child.message.context.isStatic = true := static _ rfl
    have hnx := parentNext_callRan (n := ⟨r, out, .callRan hs he t hr rest⟩) rfl next
    obtain ⟨res, hres, world⟩ := resumeCaller_ok_world hr
    have checkpoint := (spawn_checkpoint_accounts hs).1
    show nx.start.state.world.transientStorage = r.state.world.transientStorage
    rw [← hnx, world]
    cases res with
    | success out gas meter w sub trail =>
      have kept := static_child_keeps hs hst (.inr ⟨cr, raw, ⟨t⟩, he, rfl⟩) hres
      have entered : child.enteredWorld = child.checkpoint.world := by
        unfold Frame.enteredWorld
        rw [static_spawn_call hs hst]
      exact kept.1.trans ((congrArg World.transientStorage entered).trans checkpoint)
    | revert | halt => exact checkpoint

/-- A stretch with only static spawns and no `TSTORE` keeps the whole transient store. -/
theorem transient_of_static_stretch :
    ∀ (pre : List Frame.Run.Node) (y x : Frame.Run.Node),
      pre ++ Frame.Run.spine x.run = Frame.Run.spine y.run →
      (∀ n ∈ pre, n.start.context.code.getOp n.start.pc ≠ some (.next (.plain .tstore))) →
      (∀ n ∈ pre, ∀ s, nodeSpawn n = some s → s.child.message.context.isStatic = true) →
      x.start.state.world.transientStorage = y.start.state.world.transientStorage
  | [], y, x, eq, _, _ => by
    have h0 := spine_zero x.run
    have h1 := spine_zero y.run
    rw [List.nil_append] at eq
    rw [eq] at h0
    exact congrArg (fun n : Frame.Run.Node => n.start.state.world.transientStorage)
      (Option.some.inj (h0.symm.trans h1))
  | n :: pre, y, x, eq, noStore, static => by
    have hy : n = y := by
      have h1 := spine_zero y.run
      rw [← eq, List.cons_append, List.getElem?_cons_zero] at h1
      exact Option.some.inj h1
    subst hy
    cases next : n.parentNext with
    | none =>
      rw [spine_of_parentNext_none next, List.cons_append, List.cons.injEq] at eq
      have mem := spine_self_mem x
      rw [(List.append_eq_nil_iff.mp eq.2).2] at mem
      cases mem
    | some nx =>
      rw [spine_of_parentNext_some next, List.cons_append, List.cons.injEq] at eq
      exact (transient_of_static_stretch pre nx x eq.2
        (fun m h => noStore m (List.mem_cons_of_mem _ h))
        (fun m h => static m (List.mem_cons_of_mem _ h))).trans
          (parentNext_static_transient next (noStore n List.mem_cons_self) (static n List.mem_cons_self))

end Blanc.Lift
