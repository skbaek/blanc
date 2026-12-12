import Blanc.Composition.Uniswap.V4.Exec.AcceptancePayment

/-! # The two payments for position 484266

At removal the tick is below the range. The inside growth on each side
is therefore the lower outside reading less the upper outside reading,
with word subtraction. The entire USDC payment comes from fees. -/

namespace Blanc.V4.Witness.Acceptance

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline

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

theorem amounts_at_removal {w : World} (reads : RemovalReads w)
    (liq : Lp.liquidity w WidenedRequest.held.t = WidenedRequest.held.liquidity) :
    Lp.owed w WidenedRequest.held.t pricedAsk.amount Side.token0.idx = 1206506822981513460 ∧
    Lp.owed w WidenedRequest.held.t pricedAsk.amount Side.token1.idx = 36466184 := by
  obtain ⟨⟨lo, hi, price, atTick⟩, a, b, c, d, e, f⟩ := reads
  unfold Lp.liquidity at liq
  simp only [Lp.owed, Lp.feesOwed, Side.idx, feeGrowthInsideAt, Blanc.CL.getFeeGrowthInside,
    price, atTick, lo, hi, ite_eq_left (show (-201777 : Int) < -200824 by decide),
    a, b, c, d, e, f, liq]
  decide +kernel

/-- Exactly two kept payments, in order. The ether call carries the total,
and the USDC transfer increases the owner's balance by the fee amount. -/
def BothPayments (execution : TopLevel.Execution) : Prop :=
  ∃ eth token, paymentsIn (executionDid execution) = [eth, token] ∧
    PaysEther eth WidenedRequest.held.owner 1206506822981513460 ∧
    PaysToken usdcBook token WidenedRequest.held.owner 36466184

theorem both_payments_tx115 {hist : History} {landing : BlockInProgress hist}
    {execution : TopLevel.Execution} {unused : RuleBook} {read : State}
    {moments : List Moment} {place : Nat}
    (withdrawn : Withdrawn ⟨unused, usdcBook⟩ WidenedRequest.held pricedAsk landing tx execution)
    (paid : PaidFromReading WidenedRequest.held pricedAsk read moments place (executionDid execution))
    (reads : ∀ c ∈ liquidityCallsIn (attempt execution), RemovalReads c.call.start) :
    BothPayments execution := by
  obtain ⟨_, _, removal, ⟨⟨_, _, _, _, _, success⟩, _⟩, only, payments, _⟩ := withdrawn
  obtain ⟨_, op, ⟨_, same⟩, _, liq, _⟩ := paid
  have eq := List.singleton_inj.mp (only.symm.trans same)
  have kept : removal ∈ liquidityCallsIn (ownCall execution).made.kept := by
    rw [withdrawal_ownCall_kept_eq_executionDid execution (by rw [success]; rfl), only]
    exact List.mem_singleton_self _
  obtain ⟨c, tried, call⟩ := attempted_removal_of_kept kept
  have actual := reads c tried
  rw [call] at actual
  obtain ⟨ether, token⟩ := amounts_at_removal actual (by rw [eq]; exact liq)
  have sides : Lp.owedSides removal.call.start WidenedRequest.held.t pricedAsk.amount =
      [.token0, .token1] := by
    simp only [Lp.owedSides, List.filter_cons, ether, token, List.filter_nil]
    decide
  rw [PaidAsOwedAt, sides] at payments
  obtain ⟨x, rest, fst, tail, shape⟩ := List.forall₂_cons_left_iff.mp payments
  obtain ⟨y, last, snd, empty, restShape⟩ := List.forall₂_cons_left_iff.mp tail
  rw [Pays, ite_eq_left (show currencyOf WidenedRequest.held.pool .token0 = 0 from rfl), ether] at fst
  rw [Pays, ite_eq_right (show currencyOf WidenedRequest.held.pool .token1 ≠ 0 by decide),
    token] at snd
  exact ⟨x, y, by rw [shape, restShape, List.forall₂_nil_left_iff.mp empty], fst, snd⟩

end Blanc.V4.Witness.Acceptance
