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

/-! ### The tight figure is at most the walks' figure -/

theorem Lp.passing_mono {a b : Nat} (h : a ≤ b) : Lp.passing a ≤ Lp.passing b := by
  unfold Lp.passing
  omega

theorem Lp.modifyFigureAt_le (lowerClear upperClear : Bool) (side : Lp.PriceSide) :
    Lp.modifyFigureAt lowerClear upperClear side ≤ Lp.modifyFigure := by
  cases lowerClear <;> cases upperClear <;> cases side <;> decide

theorem Lp.etherTariff_le (warm delegated empty : Bool) : Lp.etherTariff warm delegated empty ≤ 36600 := by
  cases warm <;> cases delegated <;> cases empty <;> decide

theorem Lp.etherArmFigure_le (tariff g : Nat) :
    Lp.etherArmFigure tariff g ≤ Lp.payArmFigure g := by
  unfold Lp.etherArmFigure Lp.payArmFigure
  exact Nat.add_le_add_left (Lp.passing_mono (max_le_max (by omega) (by omega))) 390

theorem Lp.tokenArmFigure_le (g : Nat) : Lp.tokenArmFigure g ≤ Lp.payArmFigure g := by
  unfold Lp.tokenArmFigure Lp.payArmFigure
  exact Nat.add_le_add_left (Lp.passing_mono (max_le_max (by omega) (by omega))) 390

/-- **The tight figure over plain inputs is at most the walks' figure**, whatever the inputs. -/
theorem Lp.walkFigureOf_le (subscribed : Bool) (g0 g1 : Nat) (ether0 : Bool) (tariff amount : Nat) (tick lo hi : Int) (grossLo grossHi : Nat) :
    Lp.walkFigureOf subscribed g0 g1 ether0 tariff amount tick lo hi grossLo grossHi ≤
      (if subscribed then Lp.bundledFigure g0 g1 else Lp.removalFigure g0 g1) := by
  have hmod : (if amount = 0 then Lp.modifyFigure
      else Lp.modifyFigureAt (Lp.MayClear grossLo amount) (Lp.MayClear grossHi amount)
        (Lp.priceSide tick lo hi)) ≤ Lp.modifyFigure := by
    split
    · exact Nat.le_refl _
    · exact Lp.modifyFigureAt_le _ _ _
  have harm0 : (if ether0 then Lp.etherArmFigure tariff g0 else Lp.tokenArmFigure g0) ≤
      Lp.payArmFigure g0 := by
    split
    · exact Lp.etherArmFigure_le tariff g0
    · exact Lp.tokenArmFigure_le g0
  have hpair : Lp.payPairFigureOf g0
      (if ether0 then Lp.etherArmFigure tariff g0 else Lp.tokenArmFigure g0) (Lp.tokenArmFigure g1) ≤
      Lp.payPairFigure g0 g1 := by
    unfold Lp.payPairFigureOf Lp.payPairFigure
    have := Lp.tokenArmFigure_le g1
    exact max_le_max (by omega) (by omega)
  have hrem : 4258 + Lp.passing (3690 + Lp.passing (23971 +
      (if amount = 0 then Lp.modifyFigure
        else Lp.modifyFigureAt (Lp.MayClear grossLo amount) (Lp.MayClear grossHi amount)
          (Lp.priceSide tick lo hi)) +
      (841 + (650 + Lp.payPairFigureOf g0
        (if ether0 then Lp.etherArmFigure tariff g0 else Lp.tokenArmFigure g0)
        (Lp.tokenArmFigure g1))))) ≤ Lp.removalFigure g0 g1 := by
    unfold Lp.removalFigure
    exact Nat.add_le_add_left (Lp.passing_mono (Nat.add_le_add_left
      (Lp.passing_mono (by omega)) 3690)) 4258
  unfold Lp.walkFigureOf
  dsimp only
  cases subscribed
  · simpa only [Bool.false_eq_true, ↓reduceIte] using hrem
  · simp only [↓reduceIte, Nat.le_refl]

/-- The tight figure is `Lp.walkFigureOf` at the words it reads off the world. -/
theorem Lp.tightFigure_eq (fork : Fork) (w : World) (held : Holding) (ask : Ask) :
    Lp.tightFigure fork w held ask =
      Lp.walkFigureOf held.subscribed ask.gas.forCurrency0 ask.gas.forCurrency1
        (decide ((Lp.position w held.t).key.currency0 = 0)) (Lp.etherTariffIn w held ask) ask.amount
        (tick w (Lp.position w held.t).key) (Lp.position w held.t).lo.val (Lp.position w held.t).hi.val
        (tickInfo w (Lp.position w held.t).key (Lp.position w held.t).lo.val).liquidityGross
        (tickInfo w (Lp.position w held.t).key (Lp.position w held.t).hi.val).liquidityGross :=
  rfl

/-- **The tight figure is at most the walks' figure**: an owner who signs before knowing the world
the withdrawal lands in can give the walks' figure. -/
theorem Lp.tightFigure_le_walkFigure (fork : Fork) (w : World) (held : Holding) (ask : Ask) :
    Lp.tightFigure fork w held ask ≤ Lp.walkFigure fork w held ask := by
  rw [Lp.tightFigure_eq]
  refine (Lp.walkFigureOf_le _ _ _ _ _ _ _ _ _ _ _).trans ?_
  unfold Lp.walkFigure
  exact Nat.le_refl _

/-! ### The manager's `modifyLiquidity` within its branch's figure

The walk of a removal's `modifyLiquidity` (`modifyNegative_successfulCallKeepsAt`) asks that the
call's gas cover the prefix's charge, the fees' `48924`, the clears' charges, the route's reserve and
the `4609` of the event and the postings. Each is decided by a word of the frame's world: the two
ticks' flip flags (`lowerSame`, `upperSame`; the clears follow the same flags, as the words the walk
keeps at `0x280` and `0x2c0`) and the tick against the range, read for the fee growth and for the
route. Given those **branch facts**, the walk's need is at most `Lp.modifyFigureAt` of the branch. -/

open Blanc.Lift.UniswapV4 Blanc.Lift.UniswapV4.PoolManager.GasModify in
/-- A charge decided by a word that is zero when the branch says so is at most the branch's. -/
theorem Lp.flagCharge_le {b : Bool} {w : U256} (h : b = false → w = 0) {x y : Nat} (hxy : x ≤ y) :
    (if w = 0 then x else y) ≤ (if b then y else x) := by
  cases b
  · rw [h rfl, if_pos rfl]
    exact Nat.le_refl x
  · split <;> simp only [↓reduceIte] <;> omega

open Blanc.Lift.UniswapV4 Blanc.Lift.UniswapV4.PoolManager.GasModify in
/-- The fee growth's reserve is its price side's term. -/
theorem Lp.insideBranchReserve_eq {ct lo up : U256} {side : Lp.PriceSide}
    (h : Lp.priceSide ct.toInt lo.toInt up.toInt = side) :
    insideBranchReserve ct lo up =
      (match side with | .below => 8463 | .inside => 12744 | .above => 8501) := by
  unfold Lp.priceSide at h
  unfold insideBranchReserve
  by_cases a : ct.toInt < lo.toInt
  · rw [if_pos a] at h ⊢
    subst h
    rfl
  · rw [if_neg a] at h ⊢
    by_cases b : ct.toInt < up.toInt
    · rw [if_pos b] at h ⊢
      subst h
      rfl
    · rw [if_neg b] at h ⊢
      subst h
      rfl

open Blanc.Lift.UniswapV4 Blanc.Lift.UniswapV4.PoolManager.GasModify in
/-- The route's reserve is its price side's term. -/
theorem Lp.negativeRouteReserve_eq {tick lo up : U256} {side : Lp.PriceSide}
    (h : Lp.priceSide tick.toInt lo.toInt up.toInt = side) :
    PoolManager.negativeRouteReserve tick lo up =
      (match side with | .below => 5439 | .inside => 32334 | .above => 5124) := by
  unfold Lp.priceSide at h
  unfold PoolManager.negativeRouteReserve
  by_cases a : tick.toInt < lo.toInt
  · rw [if_pos a] at h ⊢
    subst h
    rfl
  · rw [if_neg a] at h ⊢
    by_cases b : tick.toInt < up.toInt
    · rw [if_pos b] at h ⊢
      subst h
      rfl
    · rw [if_neg b] at h ⊢
      subst h
      rfl

open Blanc.Lift.UniswapV4 Blanc.Lift.UniswapV4.PoolManager.GasModify in
/-- **The removal's `modifyLiquidity` needs at most its branch's figure.** For the frame's world `W`
and context `ctx`, the words `lower` and `upper` the walk keeps for the clears, the tick `ct` read for
the fee growth and the tick `tick` read for the route: when a tick the branch does not clear has
neither its bitmap flipped (`flipLo`, `flipHi`) nor its record cleared (`clearLo`, `clearHi`), and both
ticks lie on the branch's price side (`insideAt`, `routeAt`), the gas the walk asks for is at most
`Lp.modifyFigureAt lc uc side`. These are the branch facts the frame's world must be shown to give. -/
theorem Lp.modifyBudget_le_figureAt (W : World) (ctx : CallContext) {ct tick lo up lower upper : U256}
    {lc uc : Bool} {side : Lp.PriceSide}
    (flipLo : lc = false → U256.eqCheck (lowerSame W ctx) 0 = 0)
    (flipHi : uc = false → U256.eqCheck (upperSame W ctx) 0 = 0)
    (clearLo : lc = false → lower = 0) (clearHi : uc = false → upper = 0)
    (insideAt : Lp.priceSide ct.toInt lo.toInt up.toInt = side)
    (routeAt : Lp.priceSide tick.toInt lo.toInt up.toInt = side) :
    (tickFlagsCharge W ctx + 2297 + insideBranchReserve ct lo up + 2365 + 24387) + 48924 +
        ((if lower = 0 then 26 else 66461) + (if upper = 0 then 20 else 66455) + 15 +
          PoolManager.negativeRouteReserve tick lo up) + 4609 ≤
      Lp.modifyFigureAt lc uc side := by
  have f1 := Lp.flagCharge_le flipLo (show 10 ≤ 24432 by decide)
  have f2 := Lp.flagCharge_le flipHi (show 29 ≤ 24450 by decide)
  have c1 := Lp.flagCharge_le clearLo (show 26 ≤ 66461 by decide)
  have c2 := Lp.flagCharge_le clearHi (show 20 ≤ 66455 by decide)
  unfold tickFlagsCharge Lp.modifyFigureAt
  rw [Lp.insideBranchReserve_eq insideAt, Lp.negativeRouteReserve_eq routeAt]
  cases side <;> simp only at * <;> omega

/-- Every branch's figure covers the walk's costliest prefix (`144367`), and is at most the
costliest branch's (`Lp.modifyFigure`, `363165`). -/
theorem Lp.modifyFigureAt_ge (lc uc : Bool) (side : Lp.PriceSide) :
    144367 ≤ Lp.modifyFigureAt lc uc side := by
  cases lc <;> cases uc <;> cases side <;> decide

/-! ### The figures by branch (at `g0 = 0`, `g1 = 30000`, ether in currency 0, a token in currency 1)

With the ether send at its costliest tariff (`36600`, a cold empty recipient): -/

/-- In range, no tick cleared. -/
example : Lp.walkFigureOf false 0 30000 true 36600 1 0 (-10) 10 2 2 = 303529 := by decide
/-- Below the range, no tick cleared. -/
example : Lp.walkFigureOf false 0 30000 true 36600 1 (-20) (-10) 10 2 2 = 271355 := by decide
/-- At or above the range, no tick cleared. -/
example : Lp.walkFigureOf false 0 30000 true 36600 1 20 (-10) 10 2 2 = 271069 := by decide
/-- In range, both ticks cleared. -/
example : Lp.walkFigureOf false 0 30000 true 36600 1 0 (-10) 10 1 1 = 491056 := by decide
/-- In range, no tick cleared, paying the sender (warm, existing, no delegation). -/
example : Lp.walkFigureOf false 0 30000 true (Lp.etherTariff true false false) 1 0 (-10) 10 2 2 =
    303529 := by decide
/-- The walks' figure at the same budgets. -/
example : Lp.removalFigure 0 30000 = 526619 := by decide

end Blanc.V4
