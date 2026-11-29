import Blanc.Chain.MessageTransient
import Blanc.Chain.SpineNodes
import Blanc.Lift.StoreKeys
import Blanc.Lift.SpineHashes

/-! Transient storage across a native spine that neither spawns nor executes TSTORE. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift

private theorem permission_step_transient {r : Frame.Running} {pc : Nat} {s : Frame.State}
    (hs : step r = .ok (.next pc s)) (notTStore : r.getOp ≠ some (.next (.plain .tstore))) :
    s.world.transientStorage = r.state.world.transientStorage := by
  unfold step at hs
  cases opEq : r.getOp with
  | none => rw [opEq] at hs; cases hs
  | some op =>
    rw [opEq] at hs
    cases op with
    | halt l =>
      simp only [Except.map] at hs
      split at hs <;> cases hs
    | jump j =>
      have keeps := JumpOp.runCore_wk (R := fun _ τ => τ = r.state.world.transientStorage)
        r.pc r.context rfl j
      simp only [JumpOp.step] at hs
      split at hs
      · cases hs
      · rename_i p next he
        rw [he] at keeps
        cases hs
        exact keeps
    | next n =>
      have next := Except.ok.inj hs
      cases n with
      | message m =>
        have keeps : StepWK (fun _ τ => τ = r.state.world.transientStorage)
            (NextOp.step r (.message m)) :=
          MessageOp.Outcome.toStep_wk
            (MessageOp.step_wkg r.context ⟨fun _ _ _ h _ => h⟩ r.state rfl m)
        rw [next] at keeps
        exact keeps
      | _ =>
        apply Blanc.Lift.Keys.NextOp.Run.transient_eq (fun _ h => by cases h) (fun h => notTStore (h ▸ opEq))
        exact ⟨r.pc, pc, Or.inl next⟩

private theorem permission_edge_transient {w n : Frame.Run.Node}
    (next : w.parentNext = some n) (noCall : IsCallNode w = false)
    (noStore : ¬ IsTStoreNode w) :
    n.start.state.world.transientStorage = w.start.state.world.transientStorage := by
  rcases w with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd => cases next
  | callDone | callRan => cases noCall
  | next hs rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst n
    exact permission_step_transient hs noStore

/-- A call-free spine without TSTORE preserves the whole transient store at every node. -/
theorem permission_spine_transient {F m : Frame.Run.Node}
    (safe : ∀ w ∈ Frame.Run.spine F.run, IsCallNode w = false ∧ ¬ IsTStoreNode w)
    (hm : m ∈ Frame.Run.spine F.run) :
    m.start.state.world.transientStorage = F.start.state.world.transientStorage := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  clear hm
  induction i generalizing m with
  | zero =>
    rcases F with ⟨r, out, run⟩
    rw [spine_zero run, Option.some.injEq] at hi
    rw [← hi]
  | succ i ih =>
    let prev := (Frame.Run.spine F.run)[i]'(Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp hi).1)
    have atPrev : (Frame.Run.spine F.run)[i]? = some prev := List.getElem?_eq_getElem _
    obtain ⟨noCall, noStore⟩ := safe prev (List.mem_of_getElem? atPrev)
    exact (permission_edge_transient (spine_next F.run i prev m atPrev hi) noCall noStore).trans (ih atPrev)

end Blanc.V4.Proof
