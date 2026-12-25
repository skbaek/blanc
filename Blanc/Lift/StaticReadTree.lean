import Blanc.Chain.TriedCallSites
import Blanc.Lift.StaticReadFrame

/-!
# Every call made under a frame that only reads

A frame that stores nothing and calls out only by `STATICCALL` starts a tree of calls in which no
storage word and no contract's code ever changes: every frame below it is static. So each call
that is made anywhere in the tree, and each frame that such a call runs, sees the storage and the
code of the world in which the first frame started (`tried_call_reads`). Contract-neutral.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain Blanc.Chain.CallView

/-- Storage and code are read from the world state alone. -/
theorem ReadsKept.of_storageKept {u v : World} (kept : StorageKept u v) : ReadsKept u v :=
  ⟨fun a _ => by rw [kept.2 a], fun a coded => (kept.1.2 a (.inr coded)).2.1⟩

/-- A frame in the tree of calls under a frame that only reads: it runs in block `B`, starts with
the storage and code of `W`, and is static or only reads itself. -/
structure ReadTree (W : World) (B : BlockContext) (F : Frame.Run.Node) : Prop where
  block : F.start.context.block = B
  kept : ReadsKept W F.start.state.world
  ok : StaticOK F.start
  quiet : F.start.context.isStatic = true ∨ SpineAll StaticRead F

section

variable {W : World} {B : BlockContext} {F w : Frame.Run.Node}

/-- One step of a static frame keeps all storage, also when it is a call that settles. -/
theorem static_parentNext_kept {n nx : Frame.Run.Node} (start : StaticStart n.start)
    (next : n.parentNext = some nx) : StorageKept n.start.state.world nx.start.state.world := by
  rcases n with ⟨r, e, t⟩
  cases t with
  | next hs tail =>
    cases Option.some.inj next
    exact static_step_sk start.1 hs
  | callDone hs he hr tail =>
    cases Option.some.inj next
    exact static_resumed_sk hs start.1 start (.inl he) hr
  | callRan hs he run hr tail =>
    cases Option.some.inj next
    exact static_resumed_sk hs start.1 start (.inr ⟨_, _, ⟨run⟩, he, rfl⟩) hr
  | halt | callDoneEnd | callRanEnd => cases next

/-- Along a frame of the tree the storage and the code of `W` stay. -/
theorem ReadTree.spine (T : ReadTree W B F) (legacy : B.rules.stateGas = none)
    (mem : w ∈ Frame.Run.spine F.run) :
    ReadsKept W w.start.state.world ∧ StaticOK w.start := by
  have context := spine_context F.run w mem
  by_cases static : F.start.context.isStatic = true
  · have start := T.ok static
    have all := spine_all_of_edges (F := F) (P := StorageKept F.start.state.world)
      (StorageKept.refl _) (fun n nmem nx next kept => by
        refine kept.trans (static_parentNext_kept ?_ next)
        rw [StaticStart, spine_context F.run n nmem]
        exact ⟨static, start.2.imp_right fun p => kept.1.prot p⟩) w mem
    refine ⟨T.kept.trans (.of_storageKept all), fun _ => ?_⟩
    rw [StaticStart, context]
    exact ⟨static, start.2.imp_right fun p => all.1.prot p⟩
  · have ops := T.quiet.resolve_left static
    refine ⟨T.kept.trans (spine_all_of_edges (F := F) (P := ReadsKept F.start.state.world)
      (.refl _) (fun n nmem nx next kept => ?_) w mem), fun s => (static (context ▸ s)).elim⟩
    obtain ⟨quiet, op | op⟩ := ops n nmem
    · exact kept.trans ⟨fun _ _ => storage_of_local_next op next (fun h => (quiet h).elim),
        fun _ => code_of_local_next op next⟩
    · refine kept.trans (reads_of_staticcall_next op ?_ next)
      rw [spine_context F.run n nmem, T.block]
      exact legacy

/-- A call of the tree is static. -/
theorem ReadTree.spawn_static (T : ReadTree W B F) (legacy : B.rules.stateGas = none)
    (mem : w ∈ Frame.Run.spine F.run) {f : Frame} {p : Pending} {pc : Nat}
    (hs : step w.start = .ok (.spawn f p pc)) : f.message.context.isStatic = true := by
  have context := spine_context F.run w mem
  rcases T.quiet with static | ops
  · exact (step_spawn_static hs (context ▸ static)).2
  · obtain ⟨op, hop, spawn⟩ := spawn_opcode hs
    rcases (ops w mem).2 with h | h
    · rw [hop] at h; cases h
    · cases (Option.some.inj (hop.symm.trans h))
      have none : w.start.context.block.rules.stateGas = none := by
        rw [context, T.block]; exact legacy
      obtain ⟨_, _, _, _, _, _, _, args⟩ := staticcall_spawn_stack none spawn
      exact staticcall_spawn_static args none spawn

/-- A call of the tree is entered on the state in which it is made. -/
theorem spawn_call_state {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn f p pc)) (kind : f.message.kind = .call) :
    f.checkpoint.world.state = r.state.world.state := by
  obtain ⟨x, hx⟩ := step_spawn_message hs
  have h := MessageOp.step_code r.context (W := r.state.world.state) r.state rfl x
  rw [hx] at h
  exact (h kind).1

/-- The code that a call of the tree runs is in the tree. -/
theorem ReadTree.child (T : ReadTree W B F) (legacy : B.rules.stateGas = none)
    (mem : w ∈ Frame.Run.spine F.run) {f : Frame} {p : Pending} {pc : Nat} {cr : Frame.Running}
    {out : Except Fault Frame.Exit} (run : Frame.Run cr (.exit out))
    (hs : step w.start = .ok (.spawn f p pc)) (he : enter f = .run cr) :
    ReadTree W B ⟨cr, out, run⟩ := by
  obtain ⟨kept, ok⟩ := T.spine legacy mem
  have static := T.spawn_static legacy mem hs
  have kind := static_spawn_call hs static
  have start := static_child_start hs ok static he
  refine ⟨?_, ?_, fun _ => start, .inl start.1⟩
  · change cr.context.block = B
    rw [Frame.enter_run_context he, step_spawn_block hs, spine_context F.run w mem, T.block]
  · exact (kept.trans (.of_state (spawn_call_state hs kind))).trans
      (.of_storageKept (static_entry_sk hs ok static ((enter_call_world kind).1 cr he)))

/-- **Every call made in the tree is made, and run, on the storage and the code of `W`.** It was
spawned by a step `r` in block `B`, and either ended at entry or ran a frame. -/
theorem ReadTree.tried_call (T : ReadTree W B F) (legacy : B.rules.stateGas = none) {made : Call}
    {inside : List Item} {after : World}
    (member : Item.call made inside after ∈ everywhere (tried F.run)) :
    ∃ (r : Frame.Running) (f : Frame) (p : Pending) (pc : Nat),
      step r = .ok (.spawn f p pc) ∧ r.context.block = B ∧ ReadsKept W r.state.world ∧
      made.caller = some r.context ∧ made.message = f.message ∧ f.message.kind = .call ∧
      (enter f = .done made.result ∨ ∃ cr, enter f = .run cr ∧ ReadsKept W cr.state.world ∧
        made.result = Frame.run cr >>= settle f) := by
  obtain ⟨G, w, sp, tree, mem, spawned, caller, message, item⟩ :=
    tried_call_item (P := ReadTree W B) (fun run T mem hs he => T.child legacy mem run hs he)
      F T made inside after member
  obtain ⟨p, pc, hs⟩ := nodeSpawn_step spawned
  refine ⟨w.start, sp.child, p, pc, hs, ?_, (tree.spine legacy mem).1, caller, message,
    static_spawn_call hs (tree.spawn_static legacy mem hs), ?_⟩
  · rw [spine_context G.run w mem, tree.block]
  · rcases item with ⟨_, done, _⟩ | ⟨_, cr, raw, run, he, _, result, _⟩
    · exact .inl done
    · refine .inr ⟨cr, he, (tree.child legacy mem run hs he).kept, ?_⟩
      rw [(Frame.run_iff _ _).mp ⟨run⟩]
      exact result

end

end Blanc.Lift
