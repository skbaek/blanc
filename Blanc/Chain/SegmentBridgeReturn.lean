import Blanc.Chain.SegmentBridgeVisits

/-!
# Recovering a kept return's spine occurrence

The visit immediately following a kept return is a continuation in the same
frame. Its spine predecessor must have entered a child. A plain step or a
call that finishes at entry would instead put a visit at the return place.
-/

namespace Blanc.Chain

open Jaune

/-- A kept return locates its caller, the node of the child call, and the
resumption node. The world of the return is the latter's start world. -/
theorem return_on_spine (hist : History) (a : hist.Place)
    (hnext : a.val + 1 < hist.points.length)
    (hclose : (hist.pt a).closes = true) (hkept : (hist.pt a).kept = true) :
    ∃ (entryAt : hist.Place) (entry : Frame.Run.Visit) (i d : Nat) (prev n : Frame.Run.Node),
      (hist.pt entryAt).visit = some entry ∧ entry.frameStart = true ∧
      (hist.pt entryAt).kept = true ∧ 0 < i ∧
      (Frame.Run.spine entry.node.run)[i - 1]? = some prev ∧ IsRanCall prev = true ∧
      (Frame.Run.spine entry.node.run)[i]? = some n ∧ prev.parentNext = some n ∧
      (spinePos entry.node.run)[i]? = some d ∧
      a.val + 1 = entryAt.val + d ∧
      a.val = entryAt.val + segStartOff (Frame.Run.spine entry.node.run) (spinePos entry.node.run) i ∧
      hist.world a = n.start.state.world ∧
      (hist.pt a).frame = some entry.node.start.context ∧ (hist.pt a).path = some entry.path := by
  let b : hist.Place := ⟨a.val + 1, hnext⟩
  obtain ⟨v, hv, hf⟩ := (point_pairs hist a b rfl).closes hclose hkept
  obtain ⟨entryAt, entry, d, offset, he, hs, i, hn, hd, vEq⟩ := visit_on_spine hist b v hv
  have hpos : 0 < i := by
    by_contra! h
    have hz : i = 0 := by omega
    rw [vEq, hz] at hf
    cases hf
  let sp := Frame.Run.spine entry.node.run
  let P := spinePos entry.node.run
  have hi := (List.getElem?_eq_some_iff.mp hn).1
  have hprevBound : i - 1 < sp.length := by change i - 1 < (Frame.Run.spine entry.node.run).length; omega
  let prev := sp[i - 1]
  have hp : sp[i - 1]? = some prev := List.getElem?_eq_getElem hprevBound
  obtain ⟨hlen, hvis, hstep⟩ := spine_bridge hist entryAt.val (hist.pt entryAt) entry
    (getElem?_pt hist entryAt) he hs
  have hpBound : i - 1 < P.length := by
    change i - 1 < (spinePos entry.node.run).length
    rw [hlen]
    exact hprevBound
  let d0 := P[i - 1]
  have hd0 : P[i - 1]? = some d0 := List.getElem?_eq_getElem hpBound
  have succEq : i - 1 + 1 = i := by omega
  have hn' : sp[i - 1 + 1]? = some v.node := by rw [succEq]; exact hn
  have hd' : P[i - 1 + 1]? = some d := by rw [succEq]; exact hd
  have step := hstep (i - 1) prev v.node d0 d hp hn' hd0 hd'
  have ran : IsRanCall prev = true := by
    cases h : IsRanCall prev with
    | true => rfl
    | false =>
      have dEq := step.1 h
      obtain ⟨pt, wherePt, visitPt, _, _, _, _, _, noClose, _⟩ := hvis (i - 1) prev d0 hp hd0
      have idx : entryAt.val + d0 = a.val := by
        change entryAt.val + d = a.val + 1 at offset
        omega
      rw [idx, getElem?_pt hist a, Option.some.injEq] at wherePt
      rw [← wherePt, hclose] at noClose
      cases noClose
  obtain ⟨dist, ⟨pt, wherePt, _, _, world, frame, path, keptEntry, _, _⟩, _⟩ := step.2 ran
  have idx : entryAt.val + d - 1 = a.val := by
    change entryAt.val + d = a.val + 1 at offset
    omega
  rw [idx, getElem?_pt hist a, Option.some.injEq] at wherePt
  refine ⟨entryAt, entry, i, d, prev, v.node, he, hs, keptEntry.symm.trans (wherePt ▸ hkept), hpos, hp, ran, hn,
    spine_next entry.node.run (i - 1) prev v.node hp hn', hd, offset.symm, ?_,
    ?_, wherePt ▸ frame, wherePt ▸ path⟩
  · have hmap : (sp[i - 1]?.map IsRanCall) = some true := by rw [hp, Option.map_some, ran]
    unfold segStartOff
    rw [ite_eq_left ⟨hpos, hmap⟩, hd, Option.getD_some]
    omega
  · unfold History.world
    rw [wherePt]
    exact world

end Blanc.Chain
