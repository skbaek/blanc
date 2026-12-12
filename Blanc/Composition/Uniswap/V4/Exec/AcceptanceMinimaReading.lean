import Blanc.Composition.Uniswap.V4.Exec.WidenedRequestCheck

/-! # Pricing, fee readings and signed minima for the observed removal of position 484266 -/

namespace Blanc.V4.Witness.Acceptance

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- The position and ticks used for pricing, in the state before the transaction. -/
def LandingReads (w : World) : Prop :=
  let p := Lp.position w WidenedRequest.held.t
  p.key.currency0 = 0 ∧ p.lo.val = -200824 ∧ p.hi.val = -197312 ∧
    tick w p.key = -201777 ∧
    tickLiquidityGrossAt w.state p.key p.lo.val = 3259719039773903867 ∧
    tickLiquidityGrossAt w.state p.key p.hi.val = 2150416333532927

/-- The range, price and six growth readings at entry to the manager's removal. -/
def RemovalReads (w : World) : Prop :=
  let p := Lp.position w WidenedRequest.held.t
  (p.lo.val = -200824 ∧ p.hi.val = -197312 ∧
    sqrtPrice w p.key = 3292892235306196220391531 ∧ tick w p.key = -201777) ∧
    (tickInfo w p.key (-200824)).outside 0 = 20428010232718107424821822702052514208752 ∧
    (tickInfo w p.key (-197312)).outside 0 = 1381183702755356671245282964947963801180 ∧
    positionLast w p 0 = 1828166686068283292014856746410710664112 ∧
    (tickInfo w p.key (-200824)).outside 1 = 45170581250532803647125556716655 ∧
    (tickInfo w p.key (-197312)).outside 1 = 2403475675621029602784026927904 ∧
    positionLast w p 1 = 4249518049739031956435655422632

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
