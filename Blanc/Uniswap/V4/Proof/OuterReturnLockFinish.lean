import Blanc.Uniswap.V4.Proof.OwedFrames
import Blanc.Uniswap.V4.Proof.OwedSizes
import Blanc.Uniswap.V4.Proof.SolvencyNodes
import Blanc.Chain.SegmentBridgeVisits

/-! A finishing visit supplies the node segment needed for `FinishLocked`. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

private theorem nonterminal_node_kind {n m : Frame.Run.Node} (h : n.parentNext = some m) :
    (IsCallNode n || IsFinishNode n) = false ∨ IsRanCall n = true ∨ IsDoneCall n = true := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd => cases h
  | next => exact Or.inl rfl
  | callRan => exact Or.inr (Or.inl rfl)
  | callDone => exact Or.inr (Or.inr rfl)

private theorem finish_not_done_local {n : Frame.Run.Node} (h : IsFinishNode n = true) :
    IsDoneCall n = false := by
  unfold IsFinishNode at h
  split at h
  · rename_i hh
    unfold IsDoneCall
    rw [hh]
  · cases h

/-- The greatest segment start at or before a finishing spine node reaches that node. -/
theorem finishing_node_segment {F m : Frame.Run.Node} {k : Nat}
    (hm : (Frame.Run.spine F.run)[k]? = some m) (finish : IsFinishNode m = true) :
    ∃ prev n, SegStartDone F prev n ∧ SegEndN n m := by
  classical
  let sp := Frame.Run.spine F.run
  let starts := (Finset.range (k + 1)).filter (SegStart sp)
  have hM : ∀ j, j ≤ k → SegStart sp j → j ∈ starts := by
    intro j hj hs
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hs⟩
  have hne : starts.Nonempty := ⟨0, hM 0 (Nat.zero_le _) (Or.inl rfl)⟩
  let i := starts.max' hne
  obtain ⟨hi, hstart⟩ := Finset.mem_filter.mp (Finset.max'_mem starts hne)
  have hik := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hk : k < sp.length := (List.getElem?_eq_some_iff.mp hm).1
  have hilt : i < sp.length := Nat.lt_of_le_of_lt hik hk
  let n := sp[i]
  have hn : sp[i]? = some n := List.getElem?_eq_getElem hilt
  have hend : SegEnd sp i k := by
    refine ⟨hik, ⟨m, hm, by rw [finish, Bool.or_true], fun _ => finish_not_done_local finish⟩, ?_⟩
    intro j x hij hjk hx
    have hb : j + 1 < sp.length := Nat.lt_of_le_of_lt hjk hk
    let y := sp[j + 1]
    have hy : sp[j + 1]? = some y := List.getElem?_eq_getElem hb
    rcases nonterminal_node_kind (spine_next F.run j x y hx hy) with off | ran | done
    · exact Or.inl off
    · have hs' : SegStart sp (j+1) := Or.inr (Or.inl ⟨x, Nat.succ_pos _, by rw [Nat.add_sub_cancel]; exact hx, ran⟩)
      have hmax : j + 1 ≤ i := Finset.le_max' starts _ (hM _ hjk hs')
      omega
    · have hs' : SegStart sp j := Or.inr (Or.inr ⟨x, hx, done⟩)
      have hmax : j ≤ i := Finset.le_max' starts _ (hM _ (le_of_lt hjk) hs')
      exact Or.inr ⟨le_antisymm hmax hij, done⟩
  obtain ⟨prev, hs, _, he, _, _, _, _⟩ := segment_nodes F i k n m hn hm hstart hend
  rcases segStartDone_of_segStartAt hs with hs | ⟨_, _, hs⟩
  · exact ⟨prev, n, hs, he⟩
  · exact ⟨some n, n, hs, he⟩

/-- A kept manager frame that entered locked finishes locked at its actual history visit. -/
def HistoryFinishLocked : Prop :=
  ∀ {hist : History} {p entry : hist.Place} {F : Frame.Run.Visit},
    ManagerRooted hist p → p ≤ entry → (hist.pt entry).visit = some F → F.frameStart = true →
    (hist.pt entry).kept = true → RunsAs manager F.node.start.context = true →
    Locked F.node.start.state.world → ∀ m ∈ Frame.Run.spine F.node.run,
    IsFinishNode m = true → Locked (nodeWorldN m)

/-- An unrestricted finish rule also applies to each rooted history entry. -/
theorem historyFinishLocked_of_rule (code : ManagerCodeStatement) (rule : FinishLocked) : HistoryFinishLocked := by
  intro hist p entry F rooted hpage hentry hstart hkept run entryLocked m member finish
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp member
  have frame := Owed.manager_frames code hist p entry F rooted hpage hentry hstart run
  have kept := hkept
  rw [(point_shape hist entry).visitKept F hentry, Bool.and_eq_true_iff] at kept
  have finished := hist.kept_visit_finished hentry kept.1 kept.2
  have sized := Owed.frame_sized hist p entry F rooted hpage hentry hstart run
  obtain ⟨prev, n, hs, he⟩ := finishing_node_segment hk finish
  exact rule F.node prev n m frame finished (allStaticProtectedKept F.node) sized hs he finish entryLocked

/-- At the last visit of a kept manager frame that entered locked, `FinishLocked` applies to the
frame's actual entry and final node. -/
theorem locked_finishing_visit_of_history {hist : History} {p a entry : hist.Place} {F v : Frame.Run.Visit}
    {k : Nat} (rooted : ManagerRooted hist p) (hpage : p ≤ entry)
    (hentry : (hist.pt entry).visit = some F) (hstart : F.frameStart = true) (run : RunsAs manager F.node.start.context = true)
    (hkept : (hist.pt entry).kept = true) (hv : (hist.pt a).visit = some v)
    (hk : (Frame.Run.spine F.node.run)[k]? = some v.node) (finish : IsFinishNode v.node = true)
    (entryLocked : Locked F.node.start.state.world) (rule : HistoryFinishLocked) :
    Locked (hist.world a) := by
  have world : hist.world a = nodeWorldN v.node := visit_world hist a.val (hist.pt a) v (getElem?_pt hist a) hv
  rw [world]
  exact rule rooted hpage hentry hstart hkept run entryLocked _ (List.mem_of_getElem? hk) finish

/-- At the last visit of a kept manager frame that entered locked, `FinishLocked` applies to the
frame's actual entry and final node. -/
theorem locked_finishing_visit {hist : History} {p a entry : hist.Place} {F v : Frame.Run.Visit}
    {k : Nat} (rooted : ManagerRooted hist p) (hpage : p ≤ entry)
    (hentry : (hist.pt entry).visit = some F) (hstart : F.frameStart = true) (run : RunsAs manager F.node.start.context = true)
    (hkept : (hist.pt entry).kept = true) (hv : (hist.pt a).visit = some v)
    (hk : (Frame.Run.spine F.node.run)[k]? = some v.node) (finish : IsFinishNode v.node = true)
    (entryLocked : Locked F.node.start.state.world) (code : ManagerCodeStatement) (rule : FinishLocked) :
    Locked (hist.world a) := by
  exact locked_finishing_visit_of_history rooted hpage hentry hstart run hkept hv hk finish entryLocked
    (historyFinishLocked_of_rule code rule)

end Blanc.V4.Proof
