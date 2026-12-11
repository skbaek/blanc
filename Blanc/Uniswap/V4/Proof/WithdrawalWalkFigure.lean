import Blanc.Uniswap.V4.Proof.WithdrawalRunSubscribed
import Blanc.Uniswap.V4.Headline.GasFigure

/-!
# The walks run within the gas figure

`Lp.walkFigure` (`Headline/GasFigure.lean`) states its charges as plain numerals. Here they are the
floors the walks of the deployed bytes take: the removal's figure is `Lp.withdrawGasFloor false`
and the bundle's is `Lp.withdrawGasFloorBundled`, so gas covering the figure covers the floor the
join theorems ask for.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Headline

theorem Lp.passing_eq_inv64 (n : Nat) : Lp.passing n = Blanc.Lift.UniswapV4.PositionManager.GasCallback.inv64 n := rfl

/-- The removal's figure is the removal's floor. -/
theorem Lp.removalFigure_eq (g0 g1 : Nat) :
    Lp.removalFigure g0 g1 = Lp.withdrawGasFloor false g0 g1 0 := rfl

/-- The bundle's figure is the bundle's floor. -/
theorem Lp.bundledFigure_eq (g0 g1 : Nat) :
    Lp.bundledFigure g0 g1 = Lp.withdrawGasFloorBundled g0 g1 := rfl

/-- **The walks' gas figure covers the removal's floor** for a position with no subscriber. -/
theorem Lp.walkFigure_covers {fork : Fork} {w : World} {held : Holding} {ask : Ask} {G : Nat}
    (h : Lp.walkFigure fork w held ask ≤ G) (unsubscribed : held.subscribed = false) :
    Lp.withdrawGasFloor false (ask.gas.forSide .token0) (ask.gas.forSide .token1) 0 ≤ G := by
  simp only [Lp.walkFigure, unsubscribed, Bool.false_eq_true, ↓reduceIte, Lp.removalFigure_eq] at h
  exact h

/-- **The walks' gas figure covers the bundle's floor** for a position with a subscriber. -/
theorem Lp.walkFigure_covers_bundled {fork : Fork} {w : World} {held : Holding} {ask : Ask}
    {G : Nat} (h : Lp.walkFigure fork w held ask ≤ G) (subscribed : held.subscribed = true) :
    Lp.withdrawGasFloorBundled (ask.gas.forSide .token0) (ask.gas.forSide .token1) ≤ G := by
  simp only [Lp.walkFigure, subscribed, ↓reduceIte, Lp.bundledFigure_eq] at h
  exact h

end Blanc.V4
