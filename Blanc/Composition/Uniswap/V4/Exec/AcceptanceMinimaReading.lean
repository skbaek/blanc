import Blanc.Composition.Uniswap.V4.Exec.WidenedRequestCheck

/-! # Signed minima for the observed removal of position 484266 -/

namespace Blanc.V4.Witness.Acceptance

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- The two amounts from the principal formula at the recorded range, price and tick.
Both equal the corresponding field of the owner's signed request. -/
private theorem principal_at_read :
    Blanc.CL.principalDown 0 WidenedRequest.ask.amount (-200824) (-197312)
      3292892235306196220391531 (-201777) = WidenedRequest.ask.min0.val ∧
    Blanc.CL.principalDown 1 WidenedRequest.ask.amount (-200824) (-197312)
      3292892235306196220391531 (-201777) = WidenedRequest.ask.min1.val := by
  decide +kernel

/-- Readings at the removal call suffice for the headline's minima premise on the attempted
withdrawal. The block-end account proofs establish the range and quoted pool values there.
The historical application also needs those values where the manager takes the removal. -/
theorem minimaMet_of_removal_read {attempted : Item}
    (read : ∀ c ∈ liquidityCallsIn attempted,
      let w := c.call.start
      let p := Lp.position w WidenedRequest.held.t
      p.lo.val = -200824 ∧ p.hi.val = -197312 ∧
        sqrtPrice w p.key = 3292892235306196220391531 ∧ tick w p.key = -201777) :
    MinimaMet WidenedRequest.held WidenedRequest.ask attempted := by
  intro c hc
  obtain ⟨lo, hi, price, atTick⟩ := read c hc
  simp only [Lp.principal, lo, hi, price, atTick]
  exact ⟨Nat.le_of_eq principal_at_read.1.symm, Nat.le_of_eq principal_at_read.2.symm⟩

end Blanc.V4.Witness.Acceptance
