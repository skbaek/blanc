import Blanc.Lift.LocalFrameStorage
import Blanc.Lift.StaticCallStorage

/-! # Frames with static calls and no persistent writes

A successful frame whose only external messages are STATICCALL and
which neither stores nor self-destructs preserves every storage word
and the code of every account holding code. -/

namespace Blanc.Lift

open Jaune Blanc.Chain

structure ReadsKept (before after : World) : Prop where
  words : WordsKept before after
  code : ∀ a : Address, (before.state.get a).code.size ≠ 0 →
    (after.state.get a).code = (before.state.get a).code

theorem ReadsKept.refl (w : World) : ReadsKept w w :=
  ⟨WordsKept.refl w, fun _ _ => rfl⟩

theorem ReadsKept.trans {u v w : World} (first : ReadsKept u v) (last : ReadsKept v w) :
    ReadsKept u w := by
  refine ⟨first.words.trans last.words, ?_⟩
  intro a present
  have same := first.code a present
  exact (last.code a (same.symm ▸ present)).trans same

theorem ReadsKept.of_state {u v : World} (same : v.state = u.state) : ReadsKept u v :=
  ⟨WordsKept.of_state same, fun _ _ => by rw [same]⟩

/-- The code part also holds on a local step that writes another slot. -/
theorem code_of_local_next {n nx : Frame.Run.Node} {a : Address}
    (op : localStorageOp n.start.getOp = true) (next : n.parentNext = some nx)
    (coded : (n.start.state.world.state.get a).code.size ≠ 0) :
    (nx.start.state.world.state.get a).code = (n.start.state.world.state.get a).code := by
  rcases n with ⟨r, e, t⟩
  change localStorageOp r.getOp = true at op
  cases t with
  | next hs tail =>
    cases Option.some.inj next
    exact step_code coded hs
  | callDone hs | callRan hs =>
    obtain ⟨m, hop, _⟩ := spawn_opcode hs
    rw [hop] at op
    cases op
  | halt | callDoneEnd | callRanEnd => cases next

theorem reads_of_staticcall_next {n nx : Frame.Run.Node}
    (op : n.start.getOp = some (.next (.message .staticcall)))
    (legacy : n.start.context.block.rules.stateGas = none) (next : n.parentNext = some nx) :
    ReadsKept n.start.state.world nx.start.state.world := by
  refine ⟨storage_of_staticcall_next op legacy next, ?_⟩
  intro a coded
  refine (parentNext_static_storage next ?_ ?_ coded).2
  · rintro ⟨store, _⟩
    change n.start.getOp = _ at store
    rw [op] at store
    cases store
  · intro sp spawned
    obtain ⟨p, step⟩ := message_spawn_of_nodeSpawn op spawned
    obtain ⟨_, _, _, _, _, _, _, args⟩ := staticcall_spawn_stack legacy step
    exact staticcall_spawn_static args legacy step

/-- Persistent storage is quiet, including on the external edges. -/
def StaticRead (n : Frame.Run.Node) : Prop :=
  ¬ IsSStoreNode n ∧
    (localStorageOp n.start.getOp = true ∨ n.start.getOp = some (.next (.message .staticcall)))

theorem reads_of_static_frame {F : Frame.Run.Node} {data : Bytes} {s : Frame.State}
    (ops : SpineAll StaticRead F) (legacy : F.start.context.block.rules.stateGas = none)
    (finish : F.exit = .ok (.finished data s)) :
    ReadsKept F.start.state.world s.world := by
  refine invariant_of_frame_edges (P := ReadsKept F.start.state.world) ?_
    (fun _ _ eq kept => kept.trans (.of_state eq)) (.refl _) ?_ finish
  · intro n mem destroy
    rcases (ops n mem).2 with op | op <;> rw [destroy] at op <;> cases op
  intro n mem nx next prev
  obtain ⟨quiet, op | op⟩ := ops n mem
  · exact prev.trans ⟨fun _ _ => storage_of_local_next op next (fun h => (quiet h).elim),
      fun _ => code_of_local_next op next⟩
  · exact prev.trans (reads_of_staticcall_next op (by rw [spine_context F.run n mem]; exact legacy) next)

end Blanc.Lift
