import Blanc.Uniswap.V4.Proof.WithdrawalRunSubscribed
import Blanc.Uniswap.V4.Proof.WithdrawalBooksWords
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

/-- **The walks' gas figure covers the removal's floor at the costliest modification and the take
pair's need at any currency and tariff**, for a position with no subscriber. -/
theorem Lp.walkFigure_floor {c0 : Address} (fork : Fork) (w : World) (held : Holding) (ask : Ask)
    (T0 : Nat) (unsubscribed : held.subscribed = false) :
    Lp.withdrawGasFloorAt 363165
        (Lp.pairNeed c0 T0 (ask.gas.forSide .token0) (ask.gas.forSide .token1)) ≤
      Lp.walkFigure fork w held ask :=
  (Lp.withdrawGasFloorAt_mono (Lp.pairNeed_le _ _ _ _)).trans
    (Lp.walkFigure_covers (Nat.le_refl _) unsubscribed)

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

/-- **The take of the pair by currency and tariff is at most the uniform one**, whatever the
inputs: each arm at most the uniform arm, the first arm's spend at most `40123`, and the uniform
second arm at least `36871`. -/
theorem Lp.payPairFigureAt_le (ether0 : Bool) (tariff g0 g1 : Nat) :
    Lp.payPairFigureAt ether0 tariff g0 g1 ≤ Lp.payPairFigure g0 g1 := by
  have arm0 : (if ether0 then Lp.etherArmFigure tariff g0 else Lp.tokenArmFigure g0) ≤
      Lp.payArmFigure g0 := by
    split
    · exact Lp.etherArmFigure_le tariff g0
    · exact Lp.tokenArmFigure_le g0
  have spend : (if ether0 then 35628 - (36600 - tariff) else 4073) ≤ 35628 := by
    split <;> omega
  have arm1 := Lp.tokenArmFigure_le g1
  have big : 36871 ≤ Lp.payArmFigure g1 := by
    unfold Lp.payArmFigure Lp.passing
    omega
  unfold Lp.payPairFigureAt Lp.payPairFigure
  exact max_le_max (by omega) (by omega)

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
  have hpair : Lp.payPairFigureAt ether0 tariff g0 g1 ≤ Lp.payPairFigure g0 g1 :=
    Lp.payPairFigureAt_le ether0 tariff g0 g1
  have hrem : 4258 + Lp.passing (3690 + Lp.passing (23971 +
      (if amount = 0 then Lp.modifyFigure
        else Lp.modifyFigureAt (Lp.MayClear grossLo amount) (Lp.MayClear grossHi amount)
          (Lp.priceSide tick lo hi)) +
      (841 + (650 + Lp.payPairFigureAt ether0 tariff g0 g1)))) ≤ Lp.removalFigure g0 g1 := by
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

/-- **The figure priced by the modification's branch is at most the walks' figure.** -/
theorem Lp.walkFigureMid_le_walkFigure (fork : Fork) (w : World) (held : Holding) (ask : Ask) :
    Lp.walkFigureMid fork w held ask ≤ Lp.walkFigure fork w held ask := by
  unfold Lp.walkFigureMid Lp.walkFigure Lp.removalFigure
  cases held.subscribed
  · have modify : (if ask.amount = 0 then Lp.modifyFigure
        else Lp.modifyFigureAt
          (Lp.MayClear (tickInfo w (Lp.position w held.t).key
            (Lp.position w held.t).lo.val).liquidityGross ask.amount)
          (Lp.MayClear (tickInfo w (Lp.position w held.t).key
            (Lp.position w held.t).hi.val).liquidityGross ask.amount)
          (Lp.priceSide (tick w (Lp.position w held.t).key) (Lp.position w held.t).lo.val
            (Lp.position w held.t).hi.val)) ≤ Lp.modifyFigure := by
      split
      · exact Nat.le_refl _
      · exact Lp.modifyFigureAt_le _ _ _
    exact Nat.add_le_add_left (Lp.passing_mono (Nat.add_le_add_left (Lp.passing_mono
      (Nat.add_le_add_right (Nat.add_le_add_left modify _) _)) _)) _
  · exact Nat.le_refl _

/-- **The figure priced by the modification's branch covers the removal's floor at that branch**,
for a position with no subscriber removing a nonzero amount: `Lp.withdrawGasFloorAt` of the branch's
figure in `w` and the uniform take of the pair. -/
theorem Lp.walkFigureMid_covers {fork : Fork} {w : World} {held : Holding} {ask : Ask} {G : Nat}
    (h : Lp.walkFigureMid fork w held ask ≤ G) (unsubscribed : held.subscribed = false)
    (nonzero : ask.amount ≠ 0) :
    Lp.withdrawGasFloorAt
      (Lp.modifyFigureAt
        (Lp.MayClear (tickInfo w (Lp.position w held.t).key
          (Lp.position w held.t).lo.val).liquidityGross ask.amount)
        (Lp.MayClear (tickInfo w (Lp.position w held.t).key
          (Lp.position w held.t).hi.val).liquidityGross ask.amount)
        (Lp.priceSide (tick w (Lp.position w held.t).key) (Lp.position w held.t).lo.val
          (Lp.position w held.t).hi.val))
      (Blanc.Lift.UniswapV4.PositionManager.GasCallback.takePairBodyGas
        (ask.gas.forSide .token0) (ask.gas.forSide .token1)) ≤ G := by
  simp only [Lp.walkFigureMid, unsubscribed, nonzero, Bool.false_eq_true, ↓reduceIte] at h
  exact h

/-! ### The manager's `modifyLiquidity` within its branch's figure

The walk of a removal's `modifyLiquidity`, priced by what it knows
(`modifyNegative_successfulCallKeepsAtPriced`), asks that the call's gas cover the prefix's charge,
the fees' `44724`, the clears' charges, the route's reserve and the `4609` of the event and the
postings. Each is decided by a word of the frame's world: the two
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
/-- The priced route's reserve is its price side's term. -/
theorem Lp.negativeRouteReservePriced_eq {tick lo up : U256} {side : Lp.PriceSide}
    (h : Lp.priceSide tick.toInt lo.toInt up.toInt = side) :
    PoolManager.negativeRouteReservePriced tick lo up =
      (match side with | .below => 3439 | .inside => 9134 | .above => 3124) := by
  unfold Lp.priceSide at h
  unfold PoolManager.negativeRouteReservePriced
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
    (tickFlagsChargePriced W ctx + 297 + insideBranchReserve ct lo up + 2365 + 3187) + 44724 +
        ((if lower = 0 then 26 else 15161) + (if upper = 0 then 20 else 15155) + 15 +
          PoolManager.negativeRouteReservePriced tick lo up) + 4609 ≤
      Lp.modifyFigureAt lc uc side := by
  have f1 := Lp.flagCharge_le flipLo (show 10 ≤ 22332 by decide)
  have f2 := Lp.flagCharge_le flipHi (show 29 ≤ 22350 by decide)
  have c1 := Lp.flagCharge_le clearLo (show 26 ≤ 15161 by decide)
  have c2 := Lp.flagCharge_le clearHi (show 20 ≤ 15155 by decide)
  unfold tickFlagsChargePriced Lp.modifyFigureAt
  rw [Lp.insideBranchReserve_eq insideAt, Lp.negativeRouteReservePriced_eq routeAt]
  cases lc <;> cases uc <;> cases side <;> simp only [Bool.false_eq_true, ↓reduceIte] at * <;> omega

/-- Every branch's figure covers the priced walk's costliest prefix (`78567`), and is at most the
costliest branch's (`Lp.modifyFigure`, `363165`). -/
theorem Lp.modifyFigureAt_ge (lc uc : Bool) (side : Lp.PriceSide) :
    78567 ≤ Lp.modifyFigureAt lc uc side := by
  cases lc <;> cases uc <;> cases side <;> decide

/-! ### The branch facts, from the books, at the world the callback calls `modifyLiquidity` from

The walk's flip flags, its clear words, the tick it reads for the fee growth and the tick it reads
for the route are decided by words of the frame's world, `Lp.callbackWorld W a`; these are the
words of `W` (the manager's storage where the callback is entered is where the withdrawal starts,
`Lp.sget_callbackWorld`). The tie of `W`'s words to `landing.world`'s is
`Proof/WithdrawalFigureTie.lean` (`Lp.tick_tie`, `Lp.tickInfo_tie`, `Lp.position_tie`). -/

section BranchFacts

open Blanc.Lift Blanc.Lift.UniswapV4 Blanc.Lift.UniswapV4.PoolManager.GasModify
open Blanc.Lift.UniswapV4.PoolManager (intW)

/-- A tick the removal of `x` leaves with gross liquidity (more than `x` before it) is not flipped:
its flip test, on the low halves of the word after (`g`, the gross less `x`) and the word before
(`w`), reads zero. -/
theorem Lp.flag_of_gross {w g : U256} {x : Nat} (less : g.toNat = w.toNat % 2 ^ 128 - x)
    (more : x < w.toNat % 2 ^ 128) :
    U256.eqCheck (U256.eqCheck (U256.eqCheck (U256.and g 0xffffffffffffffffffffffffffffffff) 0)
      (U256.eqCheck (U256.and w 0xffffffffffffffffffffffffffffffff) 0)) 0 = 0 := by
  have below : w.toNat % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by decide)
  have h1 : U256.eqCheck (U256.and g 0xffffffffffffffffffffffffffffffff) 0 = 0 :=
    U256.eqCheck_eq_zero_iff.mpr fun z => by
      have hn := congrArg U256.toNat z
      rw [toNat_and_low128, show (0 : U256).toNat = 0 from rfl,
        Nat.mod_eq_of_lt (by omega)] at hn
      omega
  have h2 : U256.eqCheck (U256.and w 0xffffffffffffffffffffffffffffffff) 0 = 0 :=
    U256.eqCheck_eq_zero_iff.mpr fun z => by
      have hn := congrArg U256.toNat z
      rw [toNat_and_low128, show (0 : U256).toNat = 0 from rfl] at hn
      omega
  rw [h1, h2]
  decide

/-- **The flip flags from the books**: for a token whose position the books hold with liquidity,
removing `0 < x` at most that liquidity, a tick the removal may not clear (`Lp.MayClear` of its
gross liquidity in `W` is `false`) is not flipped by the walk from the callback's world. -/
theorem Lp.flips_of_booked {W : World} {a : Address} {t : U256} {x : Nat} {ctx : CallContext}
    (booked : PositionBooked W (Lp.position W t)) (hx : 0 < x) (part : x ≤ Lp.liquidity W t)
    (apart : Lp.WordsApart W t) (hcd : ctx.calldata = Lp.modifyCalldata W t x)
    (hrec : ctx.recipient = manager) :
    (Lp.MayClear (tickInfo W (Lp.position W t).key (Lp.position W t).lo.val).liquidityGross x =
        false → U256.eqCheck (lowerSame (Lp.callbackWorld W a) ctx) 0 = 0) ∧
      (Lp.MayClear (tickInfo W (Lp.position W t).key (Lp.position W t).hi.val).liquidityGross x =
        false → U256.eqCheck (upperSame (Lp.callbackWorld W a) ctx) 0 = 0) := by
  obtain ⟨lowerIs, upperIs⟩ := Lp.tickWords_callback (a := a) apart hcd hrec
  have small : x ≤ 2 ^ 127 := (Lp.modifyOwed_of_booked (a := a) booked part hcd hrec).small
  have liq : x ≤ positionLiquidity W (Lp.position W t) := part
  have negExt := (negWord_facts hx small).2.2
  have cD : cw ctx 0xe4 = intW (-(x : Int)) :=
    Lp.modify_cw W t x hcd 0xe4 7 _ (by decide +kernel) rfl
  have delta3 : U256.signextend 0xf (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))) =
      intW (-(x : Int)) := by rw [cD, negExt, negExt, negExt]
  have grossLo : (tickInfo W (Lp.position W t).key (Lp.position W t).lo.val).liquidityGross =
      (lowerWord (Lp.callbackWorld W a) ctx).toNat % 2 ^ 128 := by
    rw [lowerIs]
    exact (tickInfo_halves W (Lp.position W t).key (Lp.position W t).lo).1
  have grossHi : (tickInfo W (Lp.position W t).key (Lp.position W t).hi.val).liquidityGross =
      (upperWord (Lp.callbackWorld W a) ctx).toNat % 2 ^ 128 := by
    rw [upperIs]
    exact (tickInfo_halves W (Lp.position W t).key (Lp.position W t).hi).1
  have coversLo := booked.lowerGross.1
  have coversHi := booked.upperGross.1
  rw [grossLo] at coversLo ⊢
  rw [grossHi] at coversHi ⊢
  have lowerSum : (lowerGross (Lp.callbackWorld W a) ctx).toNat =
      (lowerWord (Lp.callbackWorld W a) ctx).toNat % 2 ^ 128 - x := by
    unfold lowerGross
    rw [delta3]
    exact grossLess_toNat hx small (by omega)
  have upperSum : (upperGross (Lp.callbackWorld W a) ctx).toNat =
      (upperWord (Lp.callbackWorld W a) ctx).toNat % 2 ^ 128 - x := by
    unfold upperGross
    rw [delta3]
    exact grossLess_toNat hx small (by omega)
  refine ⟨fun keep => ?_, fun keep => ?_⟩
  · have more : ¬ (lowerWord (Lp.callbackWorld W a) ctx).toNat % 2 ^ 128 ≤ x :=
      of_decide_eq_false keep
    exact Lp.flag_of_gross lowerSum (by omega)
  · have more : ¬ (upperWord (Lp.callbackWorld W a) ctx).toNat % 2 ^ 128 ≤ x :=
      of_decide_eq_false keep
    exact Lp.flag_of_gross upperSum (by omega)

/-- **The removal's `modifyLiquidity` needs at most the figure of its branch in `W`**, read off
the world the withdrawal starts in: which ticks may be cleared (`Lp.MayClear` of their gross
liquidity in `W`) and where `W`'s price lies against the range. The budget is exactly the one
`modifyNegative_successfulCallKeepsAtPriced` asks for of a frame entered from `Lp.callbackWorld W a`,
whose call data is the token's removal of `0 < x` at most its liquidity, booked and with its words
apart. -/
theorem Lp.modifyBudget_le_figure_of_booked {W : World} {a : Address} {t : U256} {x : Nat}
    {C : CallContext} {pLo pUp a0 a1 : U256}
    (booked : PositionBooked W (Lp.position W t)) (hx : 0 < x) (part : x ≤ Lp.liquidity W t)
    (apart : Lp.WordsApart W t) (hcaller : C.caller = Posm.addr) (hrec : C.recipient = manager)
    (hcd : C.calldata = Lp.modifyCalldata W t x) :
    let V := Lp.callbackWorld W a
    let d := U256.signextend 0xf (cw C 0xe4)
    let base := poolSlot C
    let lo := U256.signextend 2 (cw C 0xa4)
    let up := U256.signextend 2 (cw C 0xc4)
    let salt := cw C 0x104
    let slot := PoolManager.positionSlot base C.caller lo up salt
    let tickWorld := tickFlagsWorld V C
    let tickMemory := tickFlagsMemory V C
    let old := sget tickWorld C slot
    let in0 := PoolManager.insideWord tickWorld C.recipient base lo up 1
    let in1 := PoolManager.insideWord tickWorld C.recipient base lo up 2
    let scratch := insideScratch (insideScratch tickMemory base lo) base up
    let m := positionLoadMemory (positionKeyMemory scratch C.caller lo up salt)
      (PoolManager.positionKey C.caller lo up salt) base
    let written := sstoreWorld tickWorld C.recipient slot
      (positionLiquidityStoreWord old (positionLiquiditySum old d))
    let spent := tickFlagsChargePriced V C + 297 +
      insideBranchReserve (insideCurrentTick tickWorld C base) lo up + 2365 + 3187
    let checkpoints := positionCheckpointWorld written C.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints
      else clearTickWorld checkpoints C.recipient (PoolManager.tickSlot base lo)
    let W2 := if upper = 0 then W1 else clearTickWorld W1 C.recipient (PoolManager.tickSlot base up)
    let lowerCost := if lower = 0 then 26 else 15161
    let upperCost := if upper = 0 then 20 else 15155
    let slot0 := sget W2 C base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    spent + 44724 + (lowerCost + upperCost + 15 + PoolManager.negativeRouteReservePriced tick lo up) +
        4609 ≤
      Lp.modifyFigureAt
        (Lp.MayClear (tickInfo W (Lp.position W t).key (Lp.position W t).lo.val).liquidityGross x)
        (Lp.MayClear (tickInfo W (Lp.position W t).key (Lp.position W t).hi.val).liquidityGross x)
        (Lp.priceSide (Blanc.V4.tick W (Lp.position W t).key) (Lp.position W t).lo.val
          (Lp.position W t).hi.val) := by
  intro V d base lo up salt slot tickWorld tickMemory old in0 in1 scratch m written spent
    checkpoints lower upper W1 W2 lowerCost upperCost slot0 tick
  have R : Lp.ModifyWords W t x C := Lp.modifyWords hcaller hrec hcd
  obtain ⟨flipLo, flipHi⟩ := Lp.flips_of_booked (a := a) booked hx part apart hcd hrec
  obtain ⟨lowerIs, upperIs⟩ := positionFeeEntryMemory_flags V C
  change lower = U256.eqCheck (lowerSame V C) 0 at lowerIs
  change upper = U256.eqCheck (upperSame V C) 0 at upperIs
  obtain ⟨loEq, hiEq⟩ := R.ticks
  have sameState : V.state = W.state := rfl
  have atFlags : sget tickWorld C base = sget W C (poolSlot C) :=
    (R.sget_tickFlagsWorld apart V 0 (s := poolSlot C) rfl (by decide) (by decide)).trans
      (sget_of_state_eq sameState C _)
  have atRoute : slot0 = sget W C (poolSlot C) :=
    R.sget_cleared apart sameState (positionLiquidityStoreWord old (positionLiquiditySum old d))
      in0 in1 (lower = 0) (upper = 0) 0 (s := poolSlot C) rfl (by decide)
  have ctEq : (insideCurrentTick tickWorld C base).toInt = Blanc.V4.tick W (Lp.poolKey W t) :=
    (R.price atFlags).1
  have tickEq : tick.toInt = Blanc.V4.tick W (Lp.poolKey W t) := (R.price atRoute).1
  have side : ∀ {u : U256}, u.toInt = Blanc.V4.tick W (Lp.poolKey W t) →
      Lp.priceSide u.toInt lo.toInt up.toInt =
        Lp.priceSide (Blanc.V4.tick W (Lp.position W t).key) (Lp.position W t).lo.val
          (Lp.position W t).hi.val := fun h => by
    rw [h, loEq, hiEq]
    rfl
  exact Lp.modifyBudget_le_figureAt V C flipLo flipHi
    (fun keep => lowerIs.trans (flipLo keep)) (fun keep => upperIs.trans (flipHi keep))
    (side ctEq) (side tickEq)

/-- **The removal's need is within its branch's figure in `W`** (`Lp.ModifyWithin`), for a token
whose position the books hold, removing `0 < x` at most its liquidity, its words apart: the
figure `Lp.modifyFigureAt` of which ticks may be cleared and where `W`'s price lies. -/
theorem Lp.modifyWithin_figure {W : World} {a : Address} {t : U256} {x : Nat}
    (booked : PositionBooked W (Lp.position W t)) (hx : 0 < x) (part : x ≤ Lp.liquidity W t)
    (apart : Lp.WordsApart W t) :
    Lp.ModifyWithin W a t x
      (Lp.modifyFigureAt
        (Lp.MayClear (tickInfo W (Lp.position W t).key (Lp.position W t).lo.val).liquidityGross x)
        (Lp.MayClear (tickInfo W (Lp.position W t).key (Lp.position W t).hi.val).liquidityGross x)
        (Lp.priceSide (Blanc.V4.tick W (Lp.position W t).key) (Lp.position W t).lo.val
          (Lp.position W t).hi.val)) :=
  ⟨Lp.modifyFigureAt_ge _ _ _, Lp.modifyFigureAt_le _ _ _, fun _ hcaller hrec hcd =>
    Lp.modifyBudget_le_figure_of_booked (a := a) (pLo := 0) (pUp := 0) (a0 := 0) (a1 := 0)
      booked hx part apart hcaller hrec hcd⟩

end BranchFacts

/-! ### The figures by branch (at `g0 = 0`, `g1 = 30000`, a token in currency 1)

The manager's `modifyLiquidity` priced by what the walk knows (`Lp.modifyFigureAt`): in range
without a clear `92452`, below `82476`, above `82199`, in range with both ticks cleared `167365`.
With ether in currency 0 and the send at its costliest tariff (`36600`, a cold empty recipient): -/

/-- In range, no tick cleared. -/
example : Lp.walkFigureOf false 0 30000 true 36600 1 0 (-10) 10 2 2 = 213206 := by decide
/-- Below the range, no tick cleared. -/
example : Lp.walkFigureOf false 0 30000 true 36600 1 (-20) (-10) 10 2 2 = 202910 := by decide
/-- At or above the range, no tick cleared. -/
example : Lp.walkFigureOf false 0 30000 true 36600 1 20 (-10) 10 2 2 = 202625 := by decide
/-- In range, both ticks cleared. -/
example : Lp.walkFigureOf false 0 30000 true 36600 1 0 (-10) 10 1 1 = 290516 := by decide
/-- In range, no tick cleared, paying the sender (warm, existing, no delegation: `9100`). -/
example : Lp.walkFigureOf false 0 30000 true (Lp.etherTariff true false false) 1 0 (-10) 10 2 2 =
    184826 := by decide
/-- Below the range, paying the sender. -/
example : Lp.walkFigureOf false 0 30000 true (Lp.etherTariff true false false) 1 (-20) (-10) 10 2 2 =
    174531 := by decide
/-- At or above the range, paying the sender. -/
example : Lp.walkFigureOf false 0 30000 true (Lp.etherTariff true false false) 1 20 (-10) 10 2 2 =
    174245 := by decide
/-- In range, no tick cleared, a token in currency 0 (the tariff is not read). -/
example : Lp.walkFigureOf false 0 30000 false 0 1 0 (-10) 10 2 2 = 180641 := by decide
/-- Below the range, a token in currency 0. -/
example : Lp.walkFigureOf false 0 30000 false 0 1 (-20) (-10) 10 2 2 = 170346 := by decide
/-- At or above the range, a token in currency 0. -/
example : Lp.walkFigureOf false 0 30000 false 0 1 20 (-10) 10 2 2 = 170060 := by decide
/-- The walks' figure at the same budgets. -/
example : Lp.removalFigure 0 30000 = 526619 := by decide

end Blanc.V4
