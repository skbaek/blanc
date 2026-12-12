import Blanc.Chain.SpineInvariant
import Blanc.Chain.SpawnFinished
import Blanc.Chain.SegmentBridgeEnd
import Blanc.Lift.QuietFrameStorage
import Blanc.Lift.SpineAll

/-! # An unwritten storage word in a frame with no messages or self-destruction -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- Allow writes to other slots but rule out messages and account deletion. -/
def localStorageOp : Option Op → Bool
  | some (.next (.message _)) | some (.halt .selfdestruct) => false
  | _ => true

/-- A local step keeps a storage word when it does not write that word. -/
theorem storage_of_local_next {n nx : Frame.Run.Node} {a : Address} {k : U256}
    (op : localStorageOp n.start.getOp = true) (next : n.parentNext = some nx)
    (ne : IsSStoreNode n → SStoreKey n ≠ k) :
    (nx.start.state.world.state.get a).storage.get k =
      (n.start.state.world.state.get a).storage.get k := by
  have noMsg : ∀ m, n.start.getOp ≠ some (.next (.message m)) := by
    intro m h
    rw [h] at op
    cases op
  rcases n with ⟨r, e, t⟩
  cases t with
  | next hs tail =>
    cases Option.some.inj next
    exact next_sload_eq (a := a) (k := k) (.inr fun m h => (noMsg m h).elim) hs
      (fun hop _ => ne ⟨hop, _, _, rfl⟩)
  | callDone hs | callRan hs =>
    obtain ⟨m, h, _⟩ := spawn_opcode hs
    exact (noMsg m h).elim
  | halt | callDoneEnd | callRanEnd => cases next

/-- Carry a world predicate through the edges of a local frame and its finishing halt. -/
theorem invariant_of_local_frame {F : Frame.Run.Node} {P : World → Prop}
    (ops : SpineAll (fun n => localStorageOp n.start.getOp = true) F)
    (transport : ∀ u v : World, v.state = u.state → P u → P v)
    (start : P F.start.state.world)
    (keep : ∀ n ∈ Frame.Run.spine F.run, ∀ nx, n.parentNext = some nx →
      P n.start.state.world → P nx.start.state.world)
    {data : Bytes} {s : Frame.State} (finished : F.exit = .ok (.finished data s)) :
    P s.world := by
  have keeps := spine_all_of_edges (F := F) (P := P) start keep
  obtain ⟨last, atEnd, halt⟩ := spine_last_finish F.run (by rw [finished]; rfl)
  have member := List.mem_of_getLast? atEnd
  have prev := keeps last member
  have op : localStorageOp last.start.getOp = true := ops last member
  have exit := (CallView.spine_exit_eq (F := F) member).trans finished
  have noDelete : last.start.getOp ≠ some (.halt .selfdestruct) := by
    intro eq
    rw [eq] at op
    cases op
  rcases last with ⟨r, e, t⟩
  change e = _ at exit
  subst e
  cases t with
  | halt hs =>
    exact transport _ _ (finished_step_state noDelete hs).1 prev
  | next | callRan | callDone | callRanEnd | callDoneEnd => cases halt

/-- A successful local frame preserves any word omitted by its store keys. The
account need not have installed code at entry. -/
theorem storage_of_local_frame {F : Frame.Run.Node} {a : Address} {k : U256}
    (ops : SpineAll (fun n => localStorageOp n.start.getOp = true) F)
    (spared : SpineSStoreP F (fun n => SStoreKey n ≠ k))
    {data : Bytes} {s : Frame.State} (finished : F.exit = .ok (.finished data s)) :
    (s.world.state.get a).storage.get k = (F.start.state.world.state.get a).storage.get k := by
  let P := fun w : World => (w.state.get a).storage.get k = (F.start.state.world.state.get a).storage.get k
  refine invariant_of_local_frame (P := P) ops ?_ rfl ?_ finished
  · intro u v same prior
    unfold P at prior ⊢
    rwa [same]
  intro n member nx next prev
  have op : localStorageOp n.start.getOp = true := ops n member
  exact (storage_of_local_next (a := a) op next (spared n member)).trans prev

end Blanc.Lift
