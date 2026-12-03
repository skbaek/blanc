import Blanc.Chain.SegmentBridgeCover
import Blanc.Chain.SegmentBridgeEnd
import Blanc.Chain.WordsHistoryMessage
import Blanc.Uniswap.V4.Proof.OwedFrames
import Blanc.Uniswap.V4.Proof.OwedCodeHistory
import Blanc.Uniswap.V4.Proof.Solvency
import Jaune.FrameRun.Unique

/-! The checked history occurrences used to prove that a locked frame's calls resume locked. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- A message operation on the frame's spine that starts locked resumes locked. -/
def ManagerCallsKeepLocked (F : Frame.Run.Node) : Prop :=
  ∀ w ∈ Frame.Run.spine F.run,
    (∃ op, w.start.context.code.getOp w.start.pc = some (.next (.message op))) →
    Locked (nodeWorldN w) → ∀ n, w.parentNext = some n → Locked (nodeWorldN n)

/-- The manager walk's lock result once its call preservation premise is supplied. -/
def ManagerFinishesLockedOfCalls : Prop :=
  ∀ F : Frame.Run.Node, ManagerFrame F → Frame.rawFinished F.exit = true →
    Locked F.start.state.world → ManagerCallsKeepLocked F →
    ∀ m ∈ Frame.Run.spine F.run, IsFinishNode m = true → Locked (nodeWorldN m)

/-- The kept occurrence of a spine node lies at or after its actual kept frame entry. -/
theorem kept_spine_visit {hist : History} {entry : hist.Place} {F : Frame.Run.Visit} {n : Frame.Run.Node}
    (hentry : (hist.pt entry).visit = some F) (hstart : F.frameStart = true)
    (hkept : (hist.pt entry).kept = true) (hn : n ∈ Frame.Run.spine F.node.run) :
    ∃ (site : hist.Place) (v : Frame.Run.Visit), entry ≤ site ∧
      (hist.pt site).visit = some v ∧ v.node = n ∧ (hist.pt site).kept = true := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hn
  obtain ⟨hlen, placed, _⟩ := spine_bridge hist entry.val (hist.pt entry) F (getElem?_pt hist entry) hentry hstart
  have bound : i < (spinePos F.node.run).length := by
    rw [hlen]
    exact (List.getElem?_eq_some_iff.mp hi).1
  obtain ⟨pt, hpt, hv, _, _, _, hk, _⟩ := placed i n _ hi (List.getElem?_eq_getElem bound)
  have hplace := (List.getElem?_eq_some_iff.mp hpt).1
  refine ⟨⟨_, hplace⟩, spineVisit n F.path F.kept true F.enclosing i,
    Nat.le_add_right _ _, ?_, rfl, ?_⟩
  · rw [pt_of_getElem? hpt hplace]
    exact hv
  · rw [pt_of_getElem? hpt hplace, hk]
    exact hkept

private theorem nodes_eq_of_start {x y : Frame.Run.Node} (h : x.start = y.start) : x = y := by
  rcases x with ⟨r, raw, run⟩
  rcases y with ⟨s, out, other⟩
  dsimp only at h
  subst s
  cases Frame.Run.exit_unique run other
  cases Subsingleton.elim run other
  rfl

private theorem call_child {n : Frame.Run.Node} {f : Frame} {cr : Frame.Running}
    {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State}
    (head : n.head = .callRan f cr raw pc s) :
    ∃ run : Frame.Run cr (.exit raw), Frame.Run.Node.Sub ⟨cr, raw, run⟩ n := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | callRan _ _ child _ _ =>
    simp only [Frame.Run.Node.head, Frame.Run.Head.callRan.injEq] at head
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := head
    exact ⟨child, List.mem_cons_self⟩
  | halt | next | callDone | callDoneEnd | callRanEnd => cases head

/-- At a committing call's child entry, the kept visit contains the actual structural subrun. -/
theorem kept_call_child {hist : History} {site : hist.Place} {v : Frame.Run.Visit}
    {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State}
    (hv : (hist.pt site).visit = some v) (hkept : (hist.pt site).kept = true)
    (head : v.node.head = .callRan f cr raw pc s) (commits : Frame.settlementCommits f raw = true) :
    ∃ (entry : hist.Place) (child : Frame.Run.Visit), site ≤ entry ∧ (hist.pt entry).visit = some child ∧
      child.frameStart = true ∧ (hist.pt entry).kept = true ∧ child.node.start = cr ∧
      child.node.exit = raw ∧ Frame.Run.Node.Sub child.node v.node := by
  obtain ⟨entry, child, next, hentry, _, _, start, observed⟩ := history_child_entry_at hv head hkept
  obtain ⟨run, sub⟩ := call_child head
  have childNode : child.node = ⟨cr, raw, run⟩ := nodes_eq_of_start start
  rcases observed commits with tip | ⟨actual, ha, hfs, hk, hroot⟩
  · rw [visit_not_tip hentry] at tip
    cases tip
  · have heq := Option.some.inj (ha.symm.trans hentry)
    subst actual
    refine ⟨entry, child, ?_, hentry, hfs, ?_, start, ?_, ?_⟩
    · change site.val ≤ entry.val
      omega
    · rw [(point_shape hist entry).visitKept child hentry, hk, hroot]
      rfl
    · rw [childNode]
    · rw [childNode]
      exact sub

theorem locked_of_transient_eq {w w' : World} (h : w'.transientStorage = w.transientStorage)
    (locked : Locked w) : Locked w' := by
  unfold Locked tload at ⊢ locked
  rw [h]
  exact locked

/-- A rooted visit's actual world has protected manager code. -/
theorem rooted_visit_code_size {hist : History} (hcov : UnderManagerForks hist) {p site : hist.Place}
    {v : Frame.Run.Visit} (rooted : ManagerRooted hist p) (hp : p ≤ site)
    (hv : (hist.pt site).visit = some v) :
    (v.node.start.state.world.state.get manager).code.size ≠ 0 := by
  have h := (Owed.manager_stored_code_statement hist hcov p site rooted hp).size_ne
  rw [show hist.world site = _ from visit_world hist site.val (hist.pt site) v (getElem?_pt hist site) hv] at h
  exact h

private theorem halt_head_exit {n : Frame.Run.Node} {raw : Except Fault Frame.Exit}
    (h : n.head = .halt raw) : n.exit = raw := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | halt => exact Frame.Run.Head.halt.inj h
  | next | callRan | callDone | callDoneEnd | callRanEnd => cases h

/-- A finishing node passes its lock state through its actual halt to the checked raw exit. -/
theorem finishing_exit_locked {hist : History} (hcov : UnderManagerForks hist) {p site : hist.Place}
    {v : Frame.Run.Visit}
    (rooted : ManagerRooted hist p) (hp : p ≤ site) (hv : (hist.pt site).visit = some v)
    (hfin : IsFinishNode v.node = true) (locked : Locked (nodeWorldN v.node))
    {e : Frame.Exit} (he : v.node.exit = .ok e) : Locked e.state.world := by
  have code := rooted_visit_code_size hcov rooted hp hv
  have safe : v.node.start.context.recipient = manager → v.node.start.getOp ≠ some (.halt .selfdestruct) :=
    fun eq => ((Owed.manager_code_at_or_after_root hist hcov p site rooted hp).2 v hv (beq_iff_eq.mpr eq)).2.1
  unfold IsFinishNode at hfin
  split at hfin
  · rename_i out s head
    have eq := Except.ok.inj (he.symm.trans (halt_head_exit head))
    rw [eq]
    exact ((finished_node_keeps_account (protected_of_code code) safe head).tload_eq unlockedSlot).trans locked
  · cases hfin

end Blanc.V4.Proof
