import Blanc.Lift.AlmProxy.Frame
import Blanc.Uniswap.V4.Headline.GasFigure

/-!
# `ALMProxy.doCall`: the gas it needs

`Lp.almProxyFigure L n`, the gas a `doCall` frame with a request of `L` bytes needs for the child
its `CALL` opens to be given at least `n` and for the frame to finish after it:

* `preCall L` before the `CALL` (`SLOAD` of the role priced cold, `2100`), then the `CALL`'s
  access (`2600`, cold), then the larger of `Lp.passing n` (all but one 64th of it is at least
  `n`) and `64 · postCall` (one 64th of it, which the `CALL` keeps, covers the `3104` the frame
  spends after the call, `EXTCODESIZE` priced cold).

`Lp.almProxyFigure_bound` is what `doCall_finishes` asks of the gas; the withdrawal requests
(`676` bytes unsubscribed, `964` subscribed) meet its length premise `2 ≤ rounds L`
(`rounds_676`, `rounds_964`).
-/

namespace Blanc.V4

open Jaune Blanc.Lift Blanc.Lift.AlmProxy.Walk

/-- **The gas a `doCall` frame needs**, for a request of `L` bytes whose forwarded call needs `n`. -/
def Lp.almProxyFigure (L n : Nat) : Nat :=
  preCall L + 2600 + max (Lp.passing n) (64 * postCall)

/-- **What the figure gives**: at a start figure `G'` at least `G ≥ Lp.almProxyFigure L n` and an
access price `acc ≤ 2600`, the walk to the `CALL` and the access are paid, the child is given at
least `n`, and the frame keeps `postCall` after the child, whatever it returns. -/
theorem Lp.almProxyFigure_bound {L n G G' acc : Nat} (hG : Lp.almProxyFigure L n ≤ G)
    (h1 : G ≤ G') (hacc : acc ≤ 2600) :
    preCall L + 2600 ≤ G ∧ n ≤ except64th (G' - preCall L - acc) ∧
      ∀ g, postCall ≤ G' - preCall L - (except64th (G' - preCall L - acc) + acc) + g := by
  unfold Lp.almProxyFigure Lp.passing at hG
  unfold except64th
  unfold postCall at hG ⊢
  refine ⟨by omega, by omega, fun g => by omega⟩

theorem rounds_676 : 2 ≤ rounds 676 := by decide
theorem rounds_964 : 2 ≤ rounds 964 := by decide

end Blanc.V4
