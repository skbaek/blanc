import Blanc.Uniswap.V4.Headline.Withdrawal

/-!
# The withdrawal's gas figure

`Lp.walkFigure` is the gas figure (`Lp.GasFigure`) the withdrawal statements fix: for the fork, the
world the transaction lands in, the position as read and the ask, the gas the transaction's call
must be given, beyond its intrinsic cost, for the withdrawal to run to its end.

Every number here is a sum of the charges the walks of the deployed bytes count, stated as plain
numerals so that the figure can be evaluated without the walks; `Proof/WithdrawalWalkFigure.lean`
shows the walks run within it.

## What it reads

So far nothing of the fork or the world: the walks price every account and storage access cold and
every storage write at its worst case, so no charge they count varies with the fork or the state.
The figure reads the position's subscriber flag (a subscribed position's request is the bundle of
`unsubscribe` and the removal) and the gas the ask gives each paying call.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Headline

/-- **The gas a caller must hold at a call for the callee to be given at least `n`.** A call passes
on at most all of the caller's remaining gas but one 64th (EIP-150), so holding `n + n / 63 + 1`
passes on at least `n`. -/
def Lp.passing (n : Nat) : Nat := n + n / 63 + 1

/-- **One paying arm of the request's take of the pair**, given that the paying call is to be given
at least `g`: the position manager's own `390` steps of the arm, then its call to the manager's
`take`, which needs `39629` to run to its end, and in any case its own `37901` steps and enough to
give the paying call (an ether send or a token's `transfer`) at least `g`. -/
def Lp.payArmFigure (g : Nat) : Nat :=
  390 + Lp.passing (max 39629 (37901 + Lp.passing g))

/-- **The take of the pair**, with `g0` and `g1` for the paying calls of currency 0 and currency 1:
the larger of what the first arm needs (after the `3943` steps that look up its delta) and what both
arms need (the first arm spends at most `40123` and its `g0`, then `3928` steps look up the second
delta before the second arm). -/
def Lp.payPairFigure (g0 g1 : Nat) : Nat :=
  max (3943 + Lp.payArmFigure g0) (40123 + g0 + (3928 + Lp.payArmFigure g1))

/-- **The manager's `modifyLiquidity` for a removal**, at its worst: every storage read priced
cold, every write at `22100`, and each branch the code can take at its costliest. -/
def Lp.modifyFigure : Nat := 363165

/-- **The removal request's figure**, with `g0` and `g1` for the paying calls: the position
manager's `4258` steps from entry to its call of the manager's `unlock`; the manager's `3690` steps
to its call of the position manager's `unlockCallback`; the callback's `23971` steps up to its call
of `modifyLiquidity`, and that call (`Lp.modifyFigure`); `841` steps after it; and the take of the
pair, with its `650` steps of dispatch. -/
def Lp.removalFigure (g0 g1 : Nat) : Nat :=
  4258 + Lp.passing (3690 + Lp.passing (23971 + Lp.modifyFigure + (841 + (650 + Lp.payPairFigure g0 g1))))

/-- **The bundled request's figure**, for a position with a subscriber: `237600` for the
`multicall`'s own steps and its first call, `unsubscribe` (at most `230000`, the `150000` allowed
the subscriber included), then enough to give the second call, the removal, its figure. -/
def Lp.bundledFigure (g0 g1 : Nat) : Nat :=
  237600 + Lp.passing (Lp.removalFigure g0 g1)

/-- **The withdrawal's gas figure.** For a position with a subscriber, the bundle's
(`Lp.bundledFigure`); for one without, the removal's (`Lp.removalFigure`); each with the gas the ask
gives the paying calls. -/
def Lp.walkFigure : Lp.GasFigure := fun _fork _w held ask =>
  if held.subscribed then Lp.bundledFigure ask.gas.forCurrency0 ask.gas.forCurrency1
  else Lp.removalFigure ask.gas.forCurrency0 ask.gas.forCurrency1

end Blanc.V4
