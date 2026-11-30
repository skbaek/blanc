import Blanc.Chain.ReturnStorage
import Blanc.Chain.SegmentBridgeCover
import Blanc.Uniswap.V4.Proof.NextWorldsOuter

/-! The final instruction of a committed nested frame and the storage at its caller’s return. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

/-- A nested return identifies the child's last instruction at its immediately preceding history
place, including its actual exit, and the state in which the caller resumes. -/
theorem history_committed_return {hist : History} {a b : hist.Place} (adj : b.val = a.val + 1)
    (closes : (hist.pt b).closes = true) (kept : (hist.pt b).kept = true)
    (restored : (hist.pt b).restored = false) :
    ∃ (v caller : Frame.Run.Visit) (f : Frame) (cr : Frame.Running)
      (out : Bytes) (raw : Frame.State) (pc : Nat) (s : Frame.State),
      (hist.pt a).visit = some v ∧ v.node.head = .halt (.ok (.finished out raw)) ∧
      caller.node.head = .callRan f cr (.ok (.finished out raw)) pc s ∧
      Frame.settlementCommits f (.ok (.finished out raw)) = true ∧ (hist.pt b).openFrames = v.enclosing ∧ hist.world b = s.world := by
  obtain ⟨X, Y, bn, root, points, bound, w, event, o, pt⟩ :=
    exit_in_root hist b.val (hist.pt b) (getElem?_pt hist b) closes
  let c := Frame.settlementCommits root.frame root.outcome
  let E := Frame.Run.events root.run
  let k := b.val - X.length
  have kw : (w.kept && c) = true := by
    rw [Bool.and_eq_true_iff]
    exact eventPoint_kept bn c o (.exit w) (pt ▸ kept)
  have hit : E[k]? = some (.exit w) := event
  have kl := (List.getElem?_eq_some_iff.mp hit).1
  have split : E = E.take k ++ Frame.Run.Event.exit w :: E.drop (k + 1) := by
    rw [← (List.getElem?_eq_some_iff.mp hit).2, ← List.drop_eq_getElem_cons kl, List.take_append_drop]
  obtain ⟨priorEvents, f, cr, raw, pc, st, node, index, head, _, exit, pre⟩ :=
    exit_site root.run root.outcome rfl c [] true true [] 0
      (fun h => Frame.raw_commits_of_settlementCommits (by rw [Bool.true_and] at h; exact h))
      (E.take k) (E.drop (k + 1)) w split kw
  have ret := eventPoint_exit_ran bn c o w head
  have cm : Frame.settlementCommits f raw = true := by
    have eq := (pt ▸ restored : (eventPoint bn c o (.exit w)).1.restored = false)
    rw [ret.2.2.2.1] at eq
    simpa only [Bool.not_eq_false'] using eq
  obtain ⟨out, state, hraw⟩ := rawFinished_form (Frame.raw_commits_of_settlementCommits cm)
  rw [hraw] at cm head exit pre
  have fin : Frame.rawFinished node.exit = true := by rw [exit]; rfl
  obtain ⟨ev, ⟨childPre, last⟩, _, shape, lastFrames⟩ :=
    eventsFrom_last node.run node.exit rfl (w.path ++ [index])
      (w.kept && Frame.settlementCommits f (.ok (.finished out state))) true (w.node.start.context :: w.enclosing) 0
  cases ev with
  | exit v => have bad := fin.symm.trans shape.2; cases bad
  | visit v =>
    have terminal := (Owed.finalEvent_head_halt shape fin).trans (congrArg Frame.Run.Head.halt exit)
    let front := priorEvents ++ .visit w :: childPre
    have atEnd : E.take k = front ++ [.visit v] := by
      rw [pre, last]
      simp only [front, List.append_assoc, List.cons_append]
    have pos : front.length + 1 = k := by
      have len := congrArg List.length atEnd
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt kl), List.length_append,
        List.length_singleton] at len
      exact len.symm
    have hitV : E[front.length]? = some (.visit v) := by
      conv_lhs => rw [split, atEnd, List.append_assoc, List.getElem?_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.singleton_append, List.getElem?_cons_zero]
    obtain ⟨outer, hV⟩ := rootEvent_get points hitV
    have indexEq : X.length + front.length = a.val := by
      dsimp only [k] at pos
      omega
    rw [indexEq, getElem?_pt hist a, Option.some.injEq] at hV
    refine ⟨v, w, f, cr, out, state, pc, st, ?_, terminal, head, cm, ?_, ?_⟩
    · rw [hV]
      rfl
    · have enc := lastFrames bn c outer
      change v.node.start.context :: v.enclosing = _ :: w.node.start.context :: w.enclosing at enc
      rw [pt]
      simpa only [eventPoint, head] using (List.cons.inj enc).2.symm
    · change (hist.pt b).world = st.world
      rw [pt]
      exact ret.1

/-- A committed child return preserves the manager’s storage, including a return from creation. -/
theorem OtherConfig.worlds_return {hist : History} {p a b : hist.Place} (h : OtherConfig hist p a b)
    (hc : ManagerCoded hist a) (closes : (hist.pt b).closes = true) (kept : (hist.pt b).kept = true) :
    WordsEq (hist.world a) (hist.world b) ∧ ManagerCoded hist b := by
  have le : p ≤ b := le_trans h.pa (show a ≤ b from Nat.le_of_lt (h.next ▸ Nat.lt_succ_self a.val))
  have coded := Owed.manager_stored_code_statement hist h.covered p b h.rooted le
  obtain ⟨v, caller, f, cr, out, raw, pc, st, hv, halt, call, cm, _, resumed⟩ :=
    history_committed_return h.next closes kept h.notRestored
  have start := visit_world hist a.val (hist.pt a) v (getElem?_pt hist a) hv
  change hist.world a = v.node.start.state.world at start
  have hpCode := hc.prot
  rw [start] at hpCode
  have safe : v.node.start.context.recipient = manager → v.node.start.getOp ≠ some (.halt .selfdestruct) :=
    fun eq => ((Owed.manager_code_at_or_after_root hist h.covered p a h.rooted h.pa).2 v hv (beq_iff_eq.mpr eq)).2.1
  have first := finished_node_keeps_account hpCode safe halt
  have size := coded.size_ne
  rw [resumed] at size
  obtain ⟨hs, ht⟩ := callRan_return_storage call cm size
  refine ⟨?_, coded⟩
  rw [start, resumed]
  change (st.world.state.get manager).storage = (raw.world.state.get manager).storage at hs
  change st.world.transientStorage = raw.world.transientStorage at ht
  exact (WordsEq.of_kept first).trans ⟨fun k => by unfold sload; rw [hs], fun k => by unfold tload; rw [ht]⟩

end Blanc.V4.Proof
