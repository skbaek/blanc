import Blanc.Uniswap.V4.Proof.Interface
import Blanc.Chain.SpineNodes

/-! Facts about `SegEndN`, the node form of a segment's end, shared by the selector proofs. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

/-- **A segment has one end**: two ends of the segment starting at `n` are the same node. -/
theorem segEndN_unique {n m₁ m₂ : Frame.Run.Node}
    (h₁ : SegEndN n m₁) (h₂ : SegEndN n m₂) : m₁ = m₂ := by
  obtain ⟨j₁, hj₁⟩ := List.mem_iff_getElem?.mp h₁.1
  obtain ⟨j₂, hj₂⟩ := List.mem_iff_getElem?.mp h₂.1
  have hnot (m₁ m₂ : Frame.Run.Node) {j₁ j₂ : Nat}
      (hj₁ : (Frame.Run.spine n.run)[j₁]? = some m₁) (hj₂ : (Frame.Run.spine n.run)[j₂]? = some m₂)
      (a₁ : SegEndN n m₁) (a₂ : SegEndN n m₂) (hlt : j₁ < j₂) : False := by
    have hmem : m₂ ∈ Frame.Run.spine m₁.run := spine_mem_drop n.run hj₁ hj₂ (Nat.le_of_lt hlt)
    have hne : m₁ ≠ m₂ := fun he => by
      subst he
      exact Nat.ne_of_lt hlt (spine_index_unique n.run hj₁ hj₂)
    rcases a₂.2.2.2 m₁ a₁.1 hmem hne with hno | ⟨hm1_eq, hdone⟩
    · rw [a₁.2.1] at hno; cases hno
    · have hj₁' : (Frame.Run.spine n.run)[j₁]? = some n := hm1_eq ▸ hj₁
      have h0 : (Frame.Run.spine n.run)[0]? = some n := spine_zero n.run
      have hjeq := spine_index_unique n.run hj₁' h0
      subst hjeq
      have h0d := a₁.2.2.1 hm1_eq
      rw [h0d] at hdone; cases hdone
  rcases Nat.lt_trichotomy j₁ j₂ with hlt | heq | hgt
  · exact (hnot m₁ m₂ hj₁ hj₂ h₁ h₂ hlt).elim
  · subst heq; exact Option.some.inj (hj₁.symm.trans hj₂)
  · exact (hnot m₂ m₁ hj₂ hj₁ h₂ h₁ hgt).elim

end Blanc.V4.Proof
