import Blanc.Composition.Uniswap.V4.Headline.Withdrawal

/-! # Hash inputs along an inclusion of execution traces -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView

/-- What an account hashed, for a list of items each listed in everything that happened in
another, is among what it hashed there. -/
theorem hashedBy_sub {acct : Address} {A B : List Item}
    (sub : ∀ i ∈ everywhere A, i ∈ everywhere B) : ∀ pre ∈ hashedBy acct A, pre ∈ hashedBy acct B := by
  intro pre hp
  obtain ⟨i, hi, e⟩ := List.mem_filterMap.mp hp
  exact List.mem_filterMap.mpr ⟨i, sub i hi, e⟩

end Blanc.V4.Headline
