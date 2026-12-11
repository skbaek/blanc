import Blanc.Lift.SpineStorage
import Blanc.Lift.Store

/-! # Storage across static calls on a frame's spine

A node of a frame's spine that is not an `SSTORE` and spawns nothing or only a static child keeps,
at its next node, the storage and code of every account holding code (`parentNext_static_storage`):
a plain step writes storage only by `SSTORE`; a child that finished at entry keeps every protected
account (`parentNext_done_keeps`); a static child that ran code keeps every protected account from
its entered world (`static_child_keeps`), and a reverted one leaves the call site's world. Along a
stretch of the spine with no `SSTORE` whose spawns are all static, the storage of an account
holding code at its start is the same at its end (`storage_of_static_stretch`).
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- **A spine step that is not an `SSTORE` and spawns nothing or only a static child keeps every
account holding code**: its storage words and its code are the same at the next node. -/
theorem parentNext_static_storage {n nx : Frame.Run.Node} {a : Address}
    (hn : n.parentNext = some nx) (noStore : ¬ IsSStoreNode n)
    (static : ∀ s, nodeSpawn n = some s → s.child.message.context.isStatic = true)
    (coded : (n.start.state.world.state.get a).code.size ≠ 0) :
    (∀ k, (nx.start.state.world.state.get a).storage.get k =
      (n.start.state.world.state.get a).storage.get k) ∧
    (nx.start.state.world.state.get a).code = (n.start.state.world.state.get a).code := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd => cases hn
  | next hs tail =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hn
    subst hn
    refine ⟨fun k => next_sload_eq (.inl coded) hs fun op _ => ?_, step_code coded hs⟩
    exact (noStore ⟨op, _, _, rfl⟩).elim
  | callDone hs he hres rest =>
    have kept := parentNext_done_keeps (n := ⟨r, out, .callDone hs he hres rest⟩) rfl hn
      (protected_of_code coded)
    exact ⟨fun k => by rw [kept.storage], kept.code⟩
  | @callRan _ child _ _ cr raw _ _ hs he t hres rest =>
    have hst : child.message.context.isStatic = true := static _ rfl
    have hnx := parentNext_callRan (n := ⟨r, out, .callRan hs he t hres rest⟩) rfl hn
    obtain ⟨result, hr, hworld⟩ := resumeCaller_ok_world hres
    have hk := static_spawn_call hs hst
    obtain ⟨hstate, -⟩ := checkpoint_call_world hs hk
    show (∀ k, (nx.start.state.world.state.get a).storage.get k =
      (r.state.world.state.get a).storage.get k) ∧
      (nx.start.state.world.state.get a).code = (r.state.world.state.get a).code
    rw [← hnx, hworld]
    cases result with
    | success o g m w sub tr =>
      have pk := static_child_keeps hs hst (.inr ⟨cr, raw, ⟨t⟩, he, rfl⟩) hr
      have hent : child.enteredWorld = child.checkpoint.world := by
        unfold Frame.enteredWorld; rw [hk]
      rw [hent] at pk
      have prot : child.checkpoint.world.state.Protected a := by
        rw [hstate]; exact protected_of_code coded
      obtain ⟨st, cd, -⟩ := pk.2 a prot
      exact ⟨fun k => by unfold afterWorld; rw [st, hstate], by unfold afterWorld; rw [cd, hstate]⟩
    | revert => exact ⟨fun k => by unfold afterWorld; rw [hstate], by unfold afterWorld; rw [hstate]⟩
    | halt => exact ⟨fun k => by unfold afterWorld; rw [hstate], by unfold afterWorld; rw [hstate]⟩

/-- **Storage along a stretch with no `SSTORE` whose spawns are all static**: from `y` to a node `x`
of its spine, with no `SSTORE` and only static spawns strictly before `x`, every account holding
code at `y` has at `x` the storage words it has at `y`. -/
theorem storage_of_static_stretch {a : Address} :
    ∀ (pre : List Frame.Run.Node) (y x : Frame.Run.Node), pre ++ Frame.Run.spine x.run = Frame.Run.spine y.run →
      (∀ n ∈ pre, ¬ IsSStoreNode n) →
      (∀ n ∈ pre, ∀ s, nodeSpawn n = some s → s.child.message.context.isStatic = true) →
      (y.start.state.world.state.get a).code.size ≠ 0 →
      ∀ k, (x.start.state.world.state.get a).storage.get k = (y.start.state.world.state.get a).storage.get k
  | [], y, x, eq, _, _, _ => by
    have e : x = y := by
      have h0 := spine_zero x.run
      have h1 := spine_zero y.run
      rw [List.nil_append] at eq
      rw [eq] at h0
      exact Option.some.inj (h0.symm.trans h1)
    subst e
    exact fun _ => rfl
  | n :: pre, y, x, eq, noStore, static, coded => by
    have hy : n = y := by
      have h1 := spine_zero y.run
      rw [← eq, List.cons_append, List.getElem?_cons_zero] at h1
      exact Option.some.inj h1
    subst hy
    cases hn : n.parentNext with
    | none =>
      rw [spine_of_parentNext_none hn, List.cons_append, List.cons.injEq] at eq
      have mem := spine_self_mem x
      rw [(List.append_eq_nil_iff.mp eq.2).2] at mem
      cases mem
    | some nx =>
      rw [spine_of_parentNext_some hn, List.cons_append, List.cons.injEq] at eq
      obtain ⟨st, cd⟩ := parentNext_static_storage hn (noStore n (List.mem_cons_self ..))
        (static n (List.mem_cons_self ..)) coded
      intro k
      rw [storage_of_static_stretch pre nx x eq.2 (fun m h => noStore m (List.mem_cons_of_mem _ h))
        (fun m h => static m (List.mem_cons_of_mem _ h)) (by rw [cd]; exact coded) k, st]

end Blanc.Lift
