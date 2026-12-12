import Blanc.Uniswap.V4.Proof.FeesAccrueUndisturbed
import Blanc.Uniswap.V4.Proof.FeesOwedProof

/-! # Fee growth from a block-end reading -/

namespace Blanc.V4.Headline

/-- While no liquidity call on this position takes effect, each intervening
credit adds to the growth observed at the reading. -/
theorem v4_fees_accrue_undisturbed_native : v4_fees_accrue_undisturbed :=
  fees_accrue_undisturbed_of_fees_owed v4_fees_owed_headline_native

end Blanc.V4.Headline
