import Blanc.Uniswap.V4.Proof.FeeHopClassOwnership

/-! A fee hop has a finite ordinary boundary path and a unique owner at each suppressed cut. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- Ordinary boundary cuts exhaust the interval up to a known boundary. Each edge stays
within the specified interval. -/
theorem ordinary_cuts_cover {hist : History} {p a b : hist.Place}
    (hab : a ≤ b) (hb : Boundary hist p b) :
    Relation.ReflTransGen (fun x y : hist.Place => a ≤ x ∧ y ≤ b ∧ NextBoundary hist p x y) a b := by
  suffices go : ∀ n t : Nat, b.val - t = n → ∀ (x : hist.Place), x.val = t → a ≤ x → x ≤ b →
      Relation.ReflTransGen (fun x y : hist.Place => a ≤ x ∧ y ≤ b ∧ NextBoundary hist p x y) x b
    from go (b.val - a.val) a.val rfl a rfl le_rfl hab
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t hn x hx hax hxb
    rcases eq_or_lt_of_le hxb with rfl | hlt
    · exact .refl
    · obtain ⟨c, hcb, hnext⟩ := first_ordinary_cut hlt hb
      have hxc : x.val < c.val := hnext.1
      have hcb' : c.val ≤ b.val := hcb
      have hlt' : b.val - c.val < n := by omega
      exact Relation.ReflTransGen.head ⟨hax, hcb, hnext⟩
        (ih _ hlt' c.val rfl c rfl (le_trans hax hnext.1.le) hcb)

/-- Between consecutive fee cuts, every intermediate ordinary boundary is the update of exactly
one eligible entry. The ordinary edges themselves form a path up to the next fee cut. -/
theorem fee_hop_ordinary_path {hist : History} {p a b : hist.Place} {key : PoolKey} {side : Side}
    (hyps : FeeHyps) (hr : ManagerRooted hist p) (hcov : UnderManagerForks hist) (hpa : p ≤ a) (hab : a < b)
    (ha : FeeBoundary hist key side p.val a.val) (hb : FeeBoundary hist key side p.val b.val)
    (hno : ∀ s, a.val < s → s < b.val → ¬ FeeBoundary hist key side p.val s) :
    Boundary hist p a ∧ Boundary hist p b ∧
      Relation.ReflTransGen (fun x y : hist.Place => a ≤ x ∧ y ≤ b ∧ NextBoundary hist p x y) a b ∧
      ∀ q : hist.Place, a < q → q < b → Boundary hist p q →
        ∃! entry : hist.Place,
          p ≤ entry ∧ updOf hist.points entry.val (hist.pt entry) = some q.val ∧
          frameCredits hist.points key side entry.val (hist.pt entry) ≠ .ok [] := by
  have hba := ((feeBoundary_iff_ordinary hyps hr hcov hpa).mp ha).1
  have hbb := ((feeBoundary_iff_ordinary hyps hr hcov (le_trans hpa hab.le)).mp hb).1
  refine ⟨hba, hbb, ordinary_cuts_cover hab.le hbb, fun q haq hqb hqd => ?_⟩
  obtain ⟨entry, hp, hu, hc⟩ := update_of_skipped_ordinary_boundary hyps hr hcov
    (le_trans hpa haq.le) hqd (hno q.val haq hqb)
  refine ⟨entry, ⟨hp, hu, hc⟩, fun other h => ?_⟩
  exact fee_credit_entry_unique hyps hr hcov h.1 hp h.2.1 hu h.2.2 hc

end Blanc.V4.Proof
