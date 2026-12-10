import Blanc.Uniswap.V4.Headline.FeeAccrual

/-!
# The before-callback a swap or a donation makes first

`beforeSelOf` (`Headline/FeeAccrual.lean`) names, by selector, the hook callback a call to the
manager makes before it reads the pool. These two lemmas evaluate it on a swap and on a donation.
The fee-accrual proof (`FeeAccrualCallBooks.lean`) and the fees-owed proof (`FeesOwedMoments.lean`)
both read them from here.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-- A swap's before-callback is `beforeSwap`. -/
theorem beforeSelOf_eq_swap {made : Call}
    (hsel : calldataSelector made.message.context.calldata = selSwap) :
    Blanc.V4.Headline.beforeSelOf made = some selBeforeSwap := by
  unfold Blanc.V4.Headline.beforeSelOf
  dsimp only
  rw [ite_eq_left hsel]

/-- A donation's before-callback is `beforeDonate`. -/
theorem beforeSelOf_eq_donate {made : Call}
    (hsel : calldataSelector made.message.context.calldata = selDonate) :
    Blanc.V4.Headline.beforeSelOf made = some selBeforeDonate := by
  have neSwap : selDonate ≠ selSwap := by decide +kernel
  unfold Blanc.V4.Headline.beforeSelOf
  dsimp only
  rw [hsel, ite_eq_right neSwap, ite_eq_left rfl]

end Blanc.V4.Proof
