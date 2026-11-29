import Blanc.Uniswap.V4.Proof.FeeBoundaryClass

/-! Ordinary cuts and the eligible entries indexed by a fee interval. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open Classical

/-- The first ordinary boundary after a place, bounded by a known ordinary boundary. -/
theorem first_ordinary_cut {hist : History} {p a b : hist.Place}
    (hab : a < b) (hb : Boundary hist p b) :
    ∃ c : hist.Place, c ≤ b ∧ NextBoundary hist p a c := by
  classical
  let P := fun j : Nat => ∃ c : hist.Place, c.val = j ∧ a < c ∧ Boundary hist p c
  have hP : ∃ j, P j := ⟨b.val, b, rfl, hab, hb⟩
  obtain ⟨c, hc, hac, hcb⟩ := Nat.find_spec hP
  refine ⟨c, ?_, hac, hcb, ?_⟩
  · change c.val ≤ b.val
    rw [hc]
    exact Nat.find_min' hP ⟨b, rfl, hab, hb⟩
  · intro q haq hqc hqb
    have hmin := Nat.find_min' hP ⟨q, rfl, haq, hqb⟩
    have hqv : q.val < c.val := hqc
    omega

/-- An indexed entry with a nonempty or failed fee outcome is a kept, committing manager frame
of the queried pool, with an applicable selector and paying side. -/
theorem eligible_of_frameCredits_ne_empty {pts : List Point} {j : Nat} {pt : Point}
    {key : PoolKey} {side : Side} (h : frameCredits pts key side j pt ≠ .ok []) :
    ∃ v, pt.visit = some v ∧ v.frameStart = true ∧ v.kept = true ∧ pt.rootCommits = true ∧
      RunsAs manager v.node.start.context = true ∧ (frameKey v.node).id = key.id ∧
      ((calldataSelector v.node.start.context.calldata = selSwap ∧
        paidOf v.node.start.context.calldata = side.idx) ∨
        calldataSelector v.node.start.context.calldata = selDonate) := by
  unfold frameCredits at h
  cases hv : pt.visit with
  | none => rw [hv] at h; exact (h rfl).elim
  | some v =>
    rw [hv] at h
    dsimp only at h
    split at h
    next eligible =>
      obtain ⟨hs, hk, hc, hm, hid⟩ := eligible
      refine ⟨v, rfl, hs, hk, hc, hm, hid, ?_⟩
      split at h
      next hs =>
        left
        refine ⟨hs, ?_⟩
        by_contra hpaid
        unfold paidOf at hpaid
        rw [ite_eq_left hpaid] at h
        exact h rfl
      next =>
        split at h
        next hd => exact Or.inr hd
        next => exact (h rfl).elim
    next => exact (h rfl).elim

end Blanc.V4.Proof
