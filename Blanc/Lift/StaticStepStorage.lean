import Blanc.Lift.SpineStorage
import Blanc.Lift.Store

/-! # Storage across static calls on a frame's spine

A step that spawns only static children keeps the storage of a coded account if any
`SSTORE` belongs to another account. The same fact holds for a whole stretch of a frame's
spine. A stretch with no stores at all is a special case.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- Static spawns and stores to other accounts preserve the protected account. -/
theorem parentNext_static_storage {n nx : Frame.Run.Node} {a : Address}
    (hn : n.parentNext = some nx) (spares : IsSStoreNode n → n.start.context.recipient ≠ a)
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
    refine ⟨fun k => next_sload_eq (.inl coded) hs fun op recipient => ?_, step_code coded hs⟩
    exact (spares ⟨op, _, _, rfl⟩ recipient).elim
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

/-- A static stretch may include stores by the running frame provided they target
another account. -/
theorem storage_of_static_stretch_of_spared {a : Address} :
    ∀ (pre : List Frame.Run.Node) (y x : Frame.Run.Node), pre ++ Frame.Run.spine x.run = Frame.Run.spine y.run →
      (∀ n ∈ pre, IsSStoreNode n → n.start.context.recipient ≠ a) →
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
  | n :: pre, y, x, eq, spares, static, coded => by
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
      obtain ⟨st, cd⟩ := parentNext_static_storage hn (spares n (List.mem_cons_self ..))
        (static n (List.mem_cons_self ..)) coded
      intro k
      rw [storage_of_static_stretch_of_spared pre nx x eq.2 (fun m h => spares m (List.mem_cons_of_mem _ h))
        (fun m h => static m (List.mem_cons_of_mem _ h)) (by rw [cd]; exact coded) k, st]

/-- **Storage along a stretch with no `SSTORE` whose spawns are all static**: from `y` to a node `x`
of its spine, with no `SSTORE` and only static spawns strictly before `x`, every account holding
code at `y` has at `x` the storage words it has at `y`. -/
theorem storage_of_static_stretch {a : Address} :
    ∀ (pre : List Frame.Run.Node) (y x : Frame.Run.Node), pre ++ Frame.Run.spine x.run = Frame.Run.spine y.run →
      (∀ n ∈ pre, ¬ IsSStoreNode n) →
      (∀ n ∈ pre, ∀ s, nodeSpawn n = some s → s.child.message.context.isStatic = true) →
      (y.start.state.world.state.get a).code.size ≠ 0 →
      ∀ k, (x.start.state.world.state.get a).storage.get k = (y.start.state.world.state.get a).storage.get k
  | pre, y, x, eq, noStore, static, coded =>
    storage_of_static_stretch_of_spared pre y x eq (fun n hn store => (noStore n hn store).elim) static coded

end Blanc.Lift
