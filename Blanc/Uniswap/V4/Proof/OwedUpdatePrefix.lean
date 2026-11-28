import Blanc.Chain.DoneCallFacts
import Blanc.Uniswap.V4.Proof.FeeAccrual
import Blanc.Lift.UniswapV4.PoolManager.WalkCore

/-!
# Storage between the start of a fee update segment and its update node

The deployed walk supplies the entry step that keeps the world. A before-hook
that ran code resumes at the update node itself. If it finished during entry,
the caller's protected storage is unchanged by the call and resumption.

`ManagerFrame` identifies the executing code. Account protection comes from the
history's `RecipientOK` invariant at a visit, which yields protection at the
selected call.
-/

namespace Blanc.V4.Proof.Owed

open Jaune Blanc.Chain Blanc.Lift.UniswapV4.PoolManager

private theorem beforeCall_site {F c : Frame.Run.Node} {sel : Nat}
    (hb : beforeCall F sel = some c) :
    c ∈ Frame.Run.spine F.run ∧ ∃ sp, nodeSpawn c = some sp := by
  unfold beforeCall at hb
  split at hb
  · next first hf =>
    split at hb
    · next sp hsp =>
      split at hb
      · cases hb
        exact ⟨List.mem_of_find?_eq_some hf, sp, hsp⟩
      · cases hb
    · cases hb
  · cases hb

/-- The update-prefix equality with protection required only at the selected before-call
that finished at entry. -/
theorem update_prefix_of_protected {F n u : Frame.Run.Node} {sel : Nat}
    {prev : Option Frame.Run.Node} (hF : ManagerFrame F)
    (hst : IsUpdateStart F sel prev n) (hu : updateNode F sel = some u)
    (hp : ∀ c, beforeCall F sel = some c → IsRanCall c = false →
      c.start.state.world.state.Protected manager) :
    ∀ k, sload manager (nodeWorldN u) k = sload manager (nodeWorldN n) k := by
  intro k
  unfold nodeWorldN
  unfold IsUpdateStart at hst
  unfold updateNode at hu
  rcases hb : beforeCall F sel with _ | c <;> rw [hb] at hst hu
  · obtain ⟨_, rfl⟩ := hst
    rw [managerFrame_entry_world hF hu]
  · change c.parentNext = some u at hu
    cases hr : IsRanCall c with
    | true =>
      simp only [hr, ↓reduceIte] at hst
      rw [hst.2] at hu
      cases hu
      rfl
    | false =>
      simp only [hr, Bool.false_eq_true, ↓reduceIte] at hst
      obtain ⟨_, hn⟩ := hst
      subst n
      obtain ⟨_, sp, hsp⟩ := beforeCall_site hb
      have hd : IsDoneCall c = true := by
        rcases parentNext_head_not_ran hu hr with ⟨_, _, hh, _⟩ | ⟨_, _, _, _, hh, _⟩
        · simp only [nodeSpawn, spawnOf, bare, hh, reduceCtorEq] at hsp
        · simp only [IsDoneCall, hh]
      have hstore := (parentNext_done_keeps hd hu (hp c hb hr)).storage
      unfold sload
      rw [hstore]

/-- The update-prefix equality for a manager frame satisfying the history's recipient invariant. -/
theorem update_prefix_of_recipientOK {F n u : Frame.Run.Node} {sel : Nat}
    {prev : Option Frame.Run.Node} (hF : ManagerFrame F) (hrec : RecipientOK F.start)
    (hst : IsUpdateStart F sel prev n) (hu : updateNode F sel = some u) :
    ∀ k, sload manager (nodeWorldN u) k = sload manager (nodeWorldN n) k := by
  apply update_prefix_of_protected hF hst hu
  intro c hc _
  obtain ⟨hmem, sp, hsp⟩ := beforeCall_site hc
  obtain ⟨_, _, hs⟩ := spawnOf_step hsp
  have hctx := spine_context F.run c hmem
  have hmanager : F.start.context.recipient = manager := eq_of_beq hF.runsAs
  rw [← hmanager, ← hctx]
  exact spawner_protected hs (spine_recipientOK hrec hmem)

/-- The fee interface can take the recipient invariant from the actual frame. -/
theorem update_prefix : UpdatePrefixStatement :=
  fun _ _ _ _ _ hf hr hs hu => update_prefix_of_recipientOK hf hr hs hu

/-- At a history visit, the recipient invariant supplies the update-prefix equality. -/
theorem update_prefix_at_visit (hist : History) {j : hist.Place} {v : Frame.Run.Visit}
    (hv : (hist.pt j).visit = some v) {sel : Nat} {prev : Option Frame.Run.Node}
    {n u : Frame.Run.Node} (hF : ManagerFrame v.node)
    (hst : IsUpdateStart v.node sel prev n) (hu : updateNode v.node sel = some u) :
    ∀ k, sload manager (nodeWorldN u) k = sload manager (nodeWorldN n) k :=
  update_prefix_of_recipientOK hF (history_recipients hist j v hv) hst hu

end Blanc.V4.Proof.Owed
