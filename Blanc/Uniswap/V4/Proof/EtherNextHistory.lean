import Blanc.Uniswap.V4.Proof.EtherNextInner

/-! The ether condition for every actual successor outside a manager segment. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

private theorem kept_halt_finish {hist : History} {a : hist.Place} {v : Frame.Run.Visit}
    {out : Except Fault Frame.Exit} (hv : (hist.pt a).visit = some v) (hkept : (hist.pt a).kept = true)
    (head : v.node.head = .halt out) : IsFinishNode v.node = true := by
  have hfinish := history_kept_visit_finishes hv hkept
  unfold IsFinishNode
  rw [head]
  have he : ∀ n : Frame.Run.Node, n.head = .halt out → n.exit = out := by
    rintro ⟨r, e, t⟩ hh
    cases t with
    | halt => cases hh; rfl
    | next | callDone | callRan | callDoneEnd | callRanEnd => cases hh
  rw [he v.node head] at hfinish
  obtain ⟨outBytes, st, hout⟩ := Owed.rawFinished_form hfinish
  rw [hout]

/-- Every actual outside-segment successor satisfies the ether inequality, with supply headroom
from the block bound and with the manager's actual code giving the frame restrictions. -/
theorem etherNext_history : EtherNextStatement := by
  intro hist p a b h hB hc
  change EtherMove manager (hist.pt a) (hist.pt b)
  have cont (hc : ∃ v, (hist.pt b).visit = some v ∧ v.frameStart = false) :
      EtherMove manager (hist.pt a) (hist.pt b) := by
    obtain ⟨v, hv, hf⟩ := hc
    exact h.ether_cont hB hv hf
  cases hva : (hist.pt a).visit with
  | none =>
    cases hclose : (hist.pt a).closes with
    | true => exact cont (h.pair.closes hclose h.kept)
    | false =>
      have hframe : (hist.pt a).frame = none := by
        cases hf : (hist.pt a).frame with
        | none => rfl
        | some ctx =>
          obtain ⟨v, hv⟩ := (point_shape hist a).frameVisit ctx hf hclose
          rw [hva] at hv
          cases hv
      exact h.ether_outer hB hc (.inr ⟨hva, h.kept, hframe, hclose,
        (point_shape hist a).markerFrames hva hclose⟩)
  | some v =>
    cases head : v.node.head with
    | next pc s => exact cont (h.pair.stays v hva (by unfold StaysIn; rw [head]))
    | callDone f res pc s => exact cont (h.pair.stays v hva (by unfold StaysIn; rw [head]))
    | callRan f cr raw pc s => exact h.ether_child hB hva head
    | callDoneEnd f res out =>
      have he := kept_not_endsOnCall hist a hva h.kept
      simp only [EndsOnCall, head, Bool.true_eq_false] at he
    | callRanEnd f cr raw out =>
      have he := kept_not_endsOnCall hist a hva h.kept
      simp only [EndsOnCall, head, Bool.true_eq_false] at he
    | halt out =>
      obtain ⟨j, hnext, hkept, hshape⟩ := history_finish_successor hva (kept_halt_finish hva h.kept head) h.kept
      have hj : j = b := Fin.ext (hnext.trans h.next.symm)
      subst j
      cases hclose : (hist.pt b).closes with
      | true => exact h.ether_return hB hclose hkept
      | false =>
        have hframe := hshape.resolve_right fun hc => by rw [hclose] at hc; cases hc.1
        have hv : (hist.pt b).visit = none := by
          cases hv : (hist.pt b).visit with
          | none => rfl
          | some v =>
            have hf := (point_shape hist b).visitFrame v hv
            rw [hframe] at hf
            cases hf
        exact h.ether_outer hB hc (.inl ⟨hv, hclose⟩)

end Blanc.V4.Proof
