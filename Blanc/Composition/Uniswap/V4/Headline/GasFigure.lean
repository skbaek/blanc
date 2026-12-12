import Blanc.Composition.Uniswap.V4.Headline.Withdrawal

/-!
# The withdrawal's gas figure

`Lp.walkFigure` is the gas figure (`Lp.GasFigure`) the withdrawal statements fix: for the fork, the
world the transaction lands in, the position as read and the ask, the gas the transaction's call
must be given, beyond its intrinsic cost, for the withdrawal to run to its end.

Every number here is a sum of the charges the walks of the deployed bytes count, stated as plain
numerals so that the figure can be evaluated without the walks; `Proof/WithdrawalWalkFigure.lean`
shows the walks run within it.

`Lp.walkFigure` prices two account accesses warm (EIP-2929, `100` in place of `2600`), because the
run itself makes them warm: the manager's call of the position manager's `unlockCallback` (the
position manager is the transaction's recipient, which preparing the transaction warms), and the
callback's call of the manager's `modifyLiquidity` (the position manager's call of `unlock` warmed
the manager, and the callback runs inside that call). `Lp.uniformFigure` prices every access
cold.

## What it reads

The world the transaction lands in, through about a dozen of its words: for a position without a
subscriber, the branch the removal's `modifyLiquidity` takes (for a nonzero amount, which of the
position's two ticks the removal may clear and where the pool's price lies against its range),
whether currency 0 is ether, and what the ether send to the recipient is charged (whether the
recipient is the sender, so warm; whether it is empty; whether its code is a delegation
designator). Nothing of the fork. It reads also the position's subscriber flag (a subscribed
position's request is the bundle of `unsubscribe` and the removal, priced at its costliest: the
subscriber's code runs first and can change every word the figure would read) and the gas the ask
gives each paying call.

`Lp.uniformFigure` reads none of the world: every branch, currency and tariff at its worst. An
owner who signs before knowing where the withdrawal lands can give it, since it is at least
`Lp.walkFigure` wherever that is (`Lp.walkFigure_le_uniform` in
`Proof/WithdrawalWalkFigure.lean`).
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

/-- **The uniform figure**, the guarantee before signing: for a position with a subscriber, the
bundle's (`Lp.bundledFigure`); for one without, the removal's (`Lp.removalFigure`); each with the gas
the ask gives the paying calls, and every branch, currency and tariff at its worst. -/
def Lp.uniformFigure : Lp.GasFigure := fun _fork _w held ask =>
  if held.subscribed then Lp.bundledFigure ask.gas.forCurrency0 ask.gas.forCurrency1
  else Lp.removalFigure ask.gas.forCurrency0 ask.gas.forCurrency1

/-! ## The figure by the situation

`Lp.walkFigure` prices the run that actually happens in the world it lands in, from about a dozen
of that world's words; `Lp.walkFigureOf` is the same figure over those words as plain inputs, so it
can be evaluated from archive reads. It is at most `Lp.uniformFigure` (`Lp.walkFigure_le_uniform`
in `Proof/WithdrawalWalkFigure.lean`). -/

/-- **Where the pool's price lies against a position's range**: below its lower tick, inside it, or
at or above its upper tick. -/
inductive Lp.PriceSide where
  | below
  | inside
  | above
  deriving DecidableEq, Repr

/-- The price side of the pool's current tick `tick` against the range `[lo, hi)`. -/
def Lp.priceSide (tick lo hi : Int) : Lp.PriceSide :=
  if tick < lo then .below else if tick < hi then .inside else .above

/-- **A tick the removal of `amount` may clear**: its gross liquidity `gross` is at most the amount.
A tick whose gross liquidity the removal takes to zero is flipped in the bitmap and its record
deleted; a tick with more is neither. (With less, the removal does not run.) -/
def Lp.MayClear (gross amount : Nat) : Bool := decide (gross ≤ amount)

/-- **The manager's `modifyLiquidity` for a removal of a nonzero amount, by branch**: whether the
lower and the upper tick may be cleared (`Lp.MayClear`) and where the price lies. Each read and
write priced by what the walk knows of the slot: a slot read or written before in the call is warm
(a read `100`; a write at most `2900` if the word was nonzero where the transaction started, else at
most `20000`); a write that leaves a word zero, or a nonzero word nonzero, is at most `5000`; any
other write is `22100`. The words written at `2900` below (both ticks' first words, the position's
record and, inside the range, the pool's active liquidity) each hold the position's liquidity, so
they are nonzero where the transaction starts because the position holds liquidity in the world it
lands in: a reader evaluating the figure from archive reads reads no word for this beyond the
position's liquidity, at that state (the state the transaction lands in, not the end of an earlier
block).

1. `15292`: the head, up to the tests of the two ticks' bitmap bits, with both ticks' first words
   written warm and nonzero.
2. Each tick's bitmap flip: `22332` (lower) and `22350` (upper) when it may be cleared (the word
   written warm), else the `10` and `29` steps of the test.
3. `297 + 2365 + 3187`, and the fee growth inside the range by price side (`8463` below, `12744`
   inside, `8501` above): the pool's first word re-read warm, the position's record read and
   written warm and nonzero.
4. `44724`: the fees owed, settled (both checkpoint words written warm).
5. Each tick's record deleted: `15161` (lower) and `15155` (upper) when it may be cleared (each
   word written zero), else the `26` and `20` steps of the test; and `15` steps.
6. The principal by price side, the pool's first word read warm: `3439` below (currency 0 only),
   `9134` inside (both currencies, and the pool's active liquidity re-read warm and written warm
   and nonzero), `3124` above (currency 1 only).
7. `3217`, and `1392` for the two currencies' deltas recorded. -/
def Lp.modifyFigureAt (lowerClear upperClear : Bool) (side : Lp.PriceSide) : Nat :=
  15292 + (if lowerClear then 22332 else 10) + (if upperClear then 22350 else 29) +
    297 + (match side with | .below => 8463 | .inside => 12744 | .above => 8501) + 2365 + 3187 +
    44724 +
    ((if lowerClear then 15161 else 26) + (if upperClear then 15155 else 20) + 15 +
      (match side with | .below => 3439 | .inside => 9134 | .above => 3124)) +
    3217 + 1392

/-- **What the ether send to the recipient is charged at the manager's call**, at most `36600`:
`100` if the recipient is warm (it is the sender, warmed when the transaction is prepared) or
`2600` if cold; `25000` if it is empty (a new account), or else `2600` more if its code is a
delegation designator (EIP-7702), whose delegate is accessed too; and `9000` for sending value. -/
def Lp.etherTariff (warm delegated empty : Bool) : Nat :=
  (if warm then 100 else 2600) + (if empty then 25000 else if delegated then 2600 else 0) + 9000

/-- **One paying arm, paying ether**, with the paying call given at least `g` and the send charged
`tariff`: `Lp.payArmFigure g` with the `36600` the manager's `take` reserves for the send lowered to
the tariff. -/
def Lp.etherArmFigure (tariff g : Nat) : Nat :=
  390 + Lp.passing (max (39629 - (36600 - tariff)) (37901 - (36600 - tariff) + Lp.passing g))

/-- **One paying arm, paying a token**, with its `transfer` given at least `g`: the position
manager's `390` steps, then its call to the manager's `take`, given at least `10206` (the `take`
needs `9995` to run to its end, and the 64th the call keeps back must cover the position manager's
`162` steps after it returns), and in any case its own `3979` steps and enough to give the
`transfer` at least `g`. -/
def Lp.tokenArmFigure (g : Nat) : Nat :=
  390 + Lp.passing (max 10206 (3979 + Lp.passing g))

/-- **The take of the pair, by currency and tariff**, with `g0` and `g1` for the paying calls of
currency 0 and currency 1, currency 0 ether (`ether0`) or a token, and the ether send charged
`tariff`: the larger of what the first arm needs (after the `3943` steps that look up its delta) and
what both arms need. The first arm spends its `390` steps, the manager's `take` (`35628` for ether,
lowered with the tariff from `36600`, or `4073` for a token), `g0`, and `162` steps to resume; then
`3928` steps look up the second delta before the second arm (a token), which is given at least
`36871`, so that the 64th its call keeps back covers the steps after it returns. -/
def Lp.payPairFigureAt (ether0 : Bool) (tariff g0 g1 : Nat) : Nat :=
  max (3943 + (if ether0 then Lp.etherArmFigure tariff g0 else Lp.tokenArmFigure g0))
    (3943 + 162 + 390 + (if ether0 then 35628 - (36600 - tariff) else 4073) + g0 +
      (3928 + max (Lp.tokenArmFigure g1) 36871))

/-- **The withdrawal's gas figure over plain inputs.**

For a position with a subscriber the figure is the bundle's at its costliest
(`Lp.bundledFigure`, every branch, currency and tariff at its worst): the subscriber's
notification runs outside code before the removal, and that code can move the price, the ticks'
gross liquidity and the recipient's account, so the words of the world the transaction lands in do
not decide the removal's branch.

* `subscribed`: whether the position has a subscriber (the request is then the bundle).
* `g0`, `g1`: the gas the ask gives the paying calls of currency 0 and currency 1.
* `ether0`: whether currency 0 is ether (address zero; currency 1 never is).
* `tariff`: what the ether send to the recipient is charged (`Lp.etherTariff`).
* `amount`: the liquidity removed; for a zero amount the figure is the costliest branch.
* `tick`, `lo`, `hi`: the pool's current tick and the position's range.
* `grossLo`, `grossHi`: the two ticks' gross liquidity.

The removal's line: the position manager's `4258` steps to its call of the manager's `unlock`
(that call's access priced cold); the manager's `1190` to its call of the position manager's
`unlockCallback`, and the callback's `21471` up to its call of `modifyLiquidity`, each call's
access priced warm (`100`: the position manager is the transaction's recipient, warm from
preparation; the manager is warm from the position manager's call of `unlock`, inside which the
callback runs); the modification; `841` steps after it; and the take of the pair with its `650`
steps of dispatch. -/
def Lp.walkFigureOf (subscribed : Bool) (g0 g1 : Nat) (ether0 : Bool) (tariff amount : Nat)
    (tick lo hi : Int) (grossLo grossHi : Nat) : Nat :=
  let modify := if amount = 0 then Lp.modifyFigure
    else Lp.modifyFigureAt (Lp.MayClear grossLo amount) (Lp.MayClear grossHi amount)
      (Lp.priceSide tick lo hi)
  let removal := 4258 + Lp.passing (1190 + Lp.passing (21471 + modify +
    (841 + (650 + Lp.payPairFigureAt ether0 tariff g0 g1))))
  if subscribed then Lp.bundledFigure g0 g1 else removal

/-- **What the ether send is charged in world `w`**, for a request from `held`'s owner paying
`ask.recipient`: warm if the recipient is the owner (the sender), cold otherwise; the recipient's
code and emptiness as `w` has them. -/
def Lp.etherTariffIn (w : World) (held : Holding) (ask : Ask) : Nat :=
  let recipient := w.state.get ask.recipient
  Lp.etherTariff (decide (ask.recipient = held.owner))
    (getDelegatedCodeAddress recipient.code).isSome (decide recipient.isEmpty)

/-- **The withdrawal's gas figure**: `Lp.walkFigureOf` with its inputs read off the world `w` the
transaction lands in, the position as `w` has it (its pool, range and ticks) and the ask. -/
def Lp.walkFigure : Lp.GasFigure := fun _fork w held ask =>
  let pos := Lp.position w held.t
  Lp.walkFigureOf held.subscribed ask.gas.forCurrency0 ask.gas.forCurrency1
    (decide (pos.key.currency0 = 0)) (Lp.etherTariffIn w held ask) ask.amount
    (tick w pos.key) pos.lo.val pos.hi.val
    (tickLiquidityGrossAt w.state pos.key pos.lo.val) (tickLiquidityGrossAt w.state pos.key pos.hi.val)

end Blanc.V4
