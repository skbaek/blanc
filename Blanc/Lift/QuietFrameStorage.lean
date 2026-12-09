import Blanc.Lift.SpineStorage
import Blanc.Chain.WordsHistoryMessage
import Blanc.Chain.CodeHistoryRoute
import Blanc.Chain.HistoryFrames

/-!
# A frame that writes no storage and sends no message keeps every storage word

Contract-neutral (goal `blanc-uniswap-line-v1`, unit F6). A **quiet** frame run is one whose spine
executes no `SSTORE` and no message operation (`QuietNode`). Such a run spawns no child, so its events
are its own visits; every point of its events holds every storage word of every account as the frame
was entered (`quiet_points_words`, each step by `next_sload_eq`), and when it finishes without
`SELFDESTRUCT`, so does its exit state (`finished_step_state`).

Also: every visit of a history keeps its root's gas bound (`History.visit_gasMeasure_lt`).
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- The node executes neither `SSTORE` nor a message operation. -/
def QuietNode (x : Frame.Run.Node) : Prop :=
  (∀ op, x.start.context.code.getOp x.start.pc ≠ some (.next (.message op))) ∧
    x.start.context.code.getOp x.start.pc ≠ some (.next (.plain .sstore))

/-- Two worlds hold the same storage words at every account. -/
def WordsKept (w w' : World) : Prop :=
  ∀ a k, (w'.state.get a).storage.get k = (w.state.get a).storage.get k

theorem WordsKept.refl (w : World) : WordsKept w w := fun _ _ => rfl

theorem WordsKept.trans {w₁ w₂ w₃ : World} (h₁ : WordsKept w₁ w₂) (h₂ : WordsKept w₂ w₃) : WordsKept w₁ w₃ :=
  fun a k => (h₂ a k).trans (h₁ a k)

theorem WordsKept.of_state {w w' : World} (h : w'.state = w.state) : WordsKept w w' :=
  fun a k => by rw [h]

/-- **A quiet frame run keeps every storage word**: at every point of its events, and at a finished
exit when its spine executes no `SELFDESTRUCT`. -/
theorem quiet_points_words : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    (out : Except Fault Frame.Exit) (he : e = .exit out), (∀ x ∈ Frame.Run.spine (he ▸ t), QuietNode x) →
    (∀ (b : Nat) (c : Bool) (o : List (List Address)) (path : List Nat) (kept fs : Bool) (enc : List CallContext)
      (counter : Nat), ∀ pt ∈ eventPoints b c o (Frame.Run.eventsFrom (he ▸ t) path kept fs enc counter),
        WordsKept r.state.world pt.world) ∧
    ∀ bytes s, out = .ok (.finished bytes s) →
      (∀ x ∈ Frame.Run.spine (he ▸ t), x.start.context.code.getOp x.start.pc ≠ some (.halt .selfdestruct)) →
      WordsKept r.state.world s.world := by
  intro r e t
  induction t with
  | stop => intro _ he; cases he
  | @halt r0 o0 hs =>
    intro out he hq
    cases he
    refine ⟨fun b c o path kept fs enc counter pt hpt => ?_, fun bytes s hout hsd => ?_⟩
    · rw [Frame.Run.eventsFrom, eventPoints, eventPoints, List.mem_singleton] at hpt
      subst hpt
      exact WordsKept.refl _
    · subst hout
      have hsd0 := hsd ⟨r0, _, .halt hs⟩ (by rw [Frame.Run.spine]; exact List.mem_singleton_self _)
      exact WordsKept.of_state (finished_step_state hsd0 hs).1
  | @next r0 pc0 st0 e0 hs rest ih =>
    intro out he hq
    subst he
    have hq0 := hq ⟨r0, _, .next hs rest⟩ (by rw [Frame.Run.spine]; exact List.mem_cons_self)
    have hrest : ∀ x ∈ Frame.Run.spine rest, QuietNode x := fun x hx =>
      hq x (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hx)
    have hstep : WordsKept r0.state.world st0.world := fun a k =>
      next_sload_eq (.inr fun op h => (hq0.1 op h).elim) hs (fun h _ => (hq0.2 h).elim)
    obtain ⟨h1, h2⟩ := ih out rfl hrest
    refine ⟨fun b c o path kept fs enc counter pt hpt => ?_, fun bytes s hout hsd => ?_⟩
    · rw [Frame.Run.eventsFrom, eventPoints] at hpt
      rcases List.mem_cons.mp hpt with rfl | hpt
      · exact WordsKept.refl _
      · exact hstep.trans (h1 b c _ path kept false enc counter pt hpt)
    · exact hstep.trans (h2 bytes s hout fun x hx => hsd x (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hx))
  | @callDone r0 _ _ _ _ _ _ hs he hr rest =>
    intro out heq hq
    subst heq
    obtain ⟨op, hop, -⟩ := spawn_opcode hs
    exact ((hq ⟨r0, _, .callDone hs he hr rest⟩ (by rw [Frame.Run.spine]; exact List.mem_cons_self)).1 op hop).elim
  | @callRan r0 _ _ _ _ _ _ _ hs he child hr rest =>
    intro out heq hq
    subst heq
    obtain ⟨op, hop, -⟩ := spawn_opcode hs
    exact ((hq ⟨r0, _, .callRan hs he child hr rest⟩ (by rw [Frame.Run.spine]; exact List.mem_cons_self)).1
      op hop).elim
  | @callDoneEnd r0 _ _ _ _ _ hs he hr =>
    intro out heq hq
    cases heq
    obtain ⟨op, hop, -⟩ := spawn_opcode hs
    exact ((hq ⟨r0, _, .callDoneEnd hs he hr⟩ (by rw [Frame.Run.spine]; exact List.mem_singleton_self _)).1
      op hop).elim
  | @callRanEnd r0 _ _ _ _ _ _ hs he child hr =>
    intro out heq hq
    cases heq
    obtain ⟨op, hop, -⟩ := spawn_opcode hs
    exact ((hq ⟨r0, _, .callRanEnd hs he child hr⟩ (by rw [Frame.Run.spine]; exact List.mem_singleton_self _)).1
      op hop).elim

end Blanc.Lift

namespace Jaune

/-- Every actual visit of a history keeps its root's gas bound. -/
theorem History.visit_gasMeasure_lt (hist : History) {j : hist.Place} {v : Frame.Run.Visit}
    (hv : (hist.pt j).visit = some v) : v.node.start.state.machine.gasMeasure < 2 ^ 63 := by
  obtain ⟨r, hr, root, hroot, hvisit⟩ := hist.visit_mem_roots hv
  have hmem : root ∈ hist.executions := by
    change root ∈ hist.runs.flatMap (fun r => r.body.executions)
    exact List.mem_flatMap.mpr ⟨r, hr, hroot⟩
  exact Frame.Run.visits_gasMeasure_lt root.run (hist.executions_run_entered root hmem).2 hvisit

end Jaune
