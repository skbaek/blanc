import Blanc.Lift.LocalFrameStorage
import Blanc.Chain.PlaceCarry

/-! # A predicate on one word through a local frame

A store into the selected slot can reestablish the predicate using the
old word. The first such store can also establish it independently. -/

namespace Blanc.Lift

open Jaune Blanc.Chain

variable {F : Frame.Run.Node} {a : Address} {k : U256} {P : U256 → Prop}
    {data : Bytes} {s : Frame.State}

theorem local_word (ops : SpineAll (fun n => localStorageOp n.start.getOp = true) F)
    (recipient : F.start.context.recipient = a)
    (start : P ((F.start.state.world.state.get a).storage.get k))
    (keep : ∀ n ∈ Frame.Run.spine F.run, IsSStoreNode n → SStoreKey n = k →
      P ((n.start.state.world.state.get a).storage.get k) → P (SStoreVal n))
    (finished : F.exit = .ok (.finished data s)) :
    P ((s.world.state.get a).storage.get k) := by
  refine invariant_of_local_frame (P := fun w => P ((w.state.get a).storage.get k))
    ops ?_ start ?_ finished
  · intro u v same prior
    rwa [same]
  · intro n mem y next prior
    by_cases hit : IsSStoreNode n ∧ SStoreKey n = k
    · have recp := (congrArg CallContext.recipient (spine_context F.run n mem)).trans recipient
      rw [← hit.2, (PlaceCarry.sstore_post_world hit.1 next recp).1]
      exact keep n mem hit.1 hit.2 prior
    · rw [storage_of_local_next (ops n mem) next (fun st eq => hit ⟨st, eq⟩)]
      exact prior

theorem local_word_after_store (ops : SpineAll (fun n => localStorageOp n.start.getOp = true) F)
    (recipient : F.start.context.recipient = a) (hit : IsSStoreNode F) (key : SStoreKey F = k)
    (written : P (SStoreVal F))
    (keep : ∀ n ∈ Frame.Run.spine F.run, IsSStoreNode n → SStoreKey n = k →
      P ((n.start.state.world.state.get a).storage.get k) → P (SStoreVal n))
    (finished : F.exit = .ok (.finished data s)) :
    P ((s.world.state.get a).storage.get k) := by
  have progress : ∃ y, F.parentNext = some y := by
    obtain ⟨_, _, _, head⟩ := hit
    rcases F with ⟨r, e, run⟩
    cases run <;> first | exact ⟨_, rfl⟩ | cases head
  obtain ⟨y, next⟩ := progress
  have same := parentNext_context next
  refine local_word (F := y) (ops.tail next) ((congrArg CallContext.recipient same.1).trans recipient)
    ?_ ?_ (same.2.trans finished)
  · rwa [← key, (PlaceCarry.sstore_post_world hit next recipient).1]
  · intro n mem
    exact keep n (by rw [spine_of_parentNext_some next]; exact List.mem_cons_of_mem _ mem)

end Blanc.Lift
