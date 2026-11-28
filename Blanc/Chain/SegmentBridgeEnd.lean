import Blanc.Chain.PointPairs
import Blanc.Chain.SegmentPlaces
import Blanc.Chain.ScanFramesFacts

/-! A finishing frame has a unique end for each segment start on its spine. -/

namespace Blanc.Chain

open Jaune

/-- A finishing instruction cannot also be a call that ends at entry. -/
theorem finish_not_done {n : Frame.Run.Node} (h : IsFinishNode n = true) :
    IsDoneCall n = false := by
  unfold IsFinishNode at h
  split at h
  · rename_i hh
    unfold IsDoneCall
    rw [hh]
  · cases h

/-- The last node of a raw-successful frame's spine is a finishing halt. -/
theorem spine_last_finish {r out} (t : Frame.Run r (.exit out)) (h : Frame.rawFinished out = true) :
    ∃ n, (Frame.Run.spine t).getLast? = some n ∧ IsFinishNode n = true := by
  suffices aux : ∀ {r e} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (he : e = .exit out), Frame.rawFinished out = true →
      ∃ n, (Frame.Run.spine (he ▸ t)).getLast? = some n ∧ IsFinishNode n = true
    from aux t out rfl h
  have add_head {x n : Frame.Run.Node} {ns : List Frame.Run.Node} (he : ns.getLast? = some n) :
      (x :: ns).getLast? = some n := by rw [List.getLast?_cons, he]; rfl
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt run =>
    intro out he h
    cases he
    rename_i r0 out0
    refine ⟨⟨r0, out0, .halt run⟩, by rw [Frame.Run.spine]; rfl, ?_⟩
    rcases out0 with f | ⟨o, s⟩ | ⟨o, s⟩ | ⟨reason, s⟩ <;> first | rfl | cases h
  | next step rest ih =>
    intro out he h
    subst he
    obtain ⟨n, hn, hf⟩ := ih out rfl h
    refine ⟨n, ?_, hf⟩
    rw [Frame.Run.spine]
    exact add_head hn
  | callDone step enter resume rest ih =>
    intro out he h
    subst he
    obtain ⟨n, hn, hf⟩ := ih out rfl h
    refine ⟨n, ?_, hf⟩
    rw [Frame.Run.spine]
    exact add_head hn
  | callRan step enter child resume rest ihc ih =>
    intro out he h
    subst he
    obtain ⟨n, hn, hf⟩ := ih out rfl h
    refine ⟨n, ?_, hf⟩
    rw [Frame.Run.spine]
    exact add_head hn
  | callDoneEnd step enter resume =>
    intro out he h
    cases he
    rw [resumeCaller_error_raw resume] at h
    cases h
  | callRanEnd step enter child resume ihc =>
    intro out he h
    cases he
    rw [resumeCaller_error_raw resume] at h
    cases h

/-- The next eligible call or finishing node exists after any node of a finishing run. -/
theorem exists_segEnd {F n : Frame.Run.Node} {i : Nat}
    (hi : (Frame.Run.spine F.run)[i]? = some n) (hfinished : Frame.rawFinished F.exit = true) :
    ∃ k, SegEnd (Frame.Run.spine F.run) i k := by
  classical
  let sp := Frame.Run.spine F.run
  let Eligible := fun k => i ≤ k ∧
    ∃ m, sp[k]? = some m ∧ (IsCallNode m || IsFinishNode m) = true ∧ (k = i → IsDoneCall m = false)
  obtain ⟨last, hl, hf⟩ := spine_last_finish F.run hfinished
  have len : i < sp.length := (List.getElem?_eq_some_iff.mp hi).1
  have hex : ∃ k, Eligible k := by
    have hl' : sp[sp.length - 1]? = some last := by rwa [← List.getLast?_eq_getElem?]
    exact ⟨sp.length - 1, by omega, last, hl', by rw [hf, Bool.or_true], fun _ => finish_not_done hf⟩
  let k := Nat.find hex
  obtain ⟨hik, lastEligible⟩ := Nat.find_spec hex
  refine ⟨k, hik, lastEligible, ?_⟩
  intro j m hij hjk hm
  cases hflag : IsCallNode m || IsFinishNode m
  · exact Or.inl rfl
  · by_cases hsame : j = i ∧ IsDoneCall m = true
    · exact Or.inr hsame
    · have hd : j = i → IsDoneCall m = false :=
        fun h => Bool.eq_false_iff.mpr fun hh => hsame ⟨h, hh⟩
      exact False.elim (Nat.find_min hex hjk ⟨hij, m, hm, hflag, hd⟩)

/-- Two segment ends from the same index are the same index. -/
theorem segEnd_unique {sp : List Frame.Run.Node} {i k k' : Nat}
    (h : SegEnd sp i k) (h' : SegEnd sp i k') : k = k' := by
  have not_lt {a b} (ha : SegEnd sp i a) (hb : SegEnd sp i b) : ¬ a < b := by
    intro hab
    obtain ⟨n, hn, hflag, hdone⟩ := ha.2.1
    rcases hb.2.2 a n ha.1 hab hn with off | ⟨same, done⟩
    · rw [hflag] at off
      cases off
    · rw [hdone same] at done
      cases done
  exact Nat.le_antisymm (Nat.le_of_not_gt (not_lt h' h)) (Nat.le_of_not_gt (not_lt h h'))

/-- A successful frame node that neither calls nor finishes proceeds on its own spine. -/
theorem finished_stays_of_quiet {n : Frame.Run.Node} (hfin : Frame.rawFinished n.exit = true)
    (hc : IsCallNode n = false) (hf : IsFinishNode n = false) : StaysIn n = true := by
  obtain ⟨r, out, run⟩ := n
  cases run with
  | halt step =>
    rcases out with f | ⟨o, s⟩ | ⟨o, s⟩ | ⟨why, s⟩
    · cases hfin
    · cases hf
    · cases hfin
    · cases hfin
  | next => rfl
  | callDone | callRan | callDoneEnd | callRanEnd => cases hc

end Blanc.Chain
