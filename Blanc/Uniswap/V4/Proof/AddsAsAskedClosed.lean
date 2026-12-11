import Blanc.Uniswap.V4.Proof.AddsAsAsked
import Blanc.Uniswap.V4.Proof.LiquidityCallData
import Blanc.Uniswap.V4.Proof.TokenExistsRequest

/-! # Additions with the increase call and ownership check discharged -/

namespace Blanc.V4.Proof

/-- The additions assembly uses the increase handler's actual call data and its
ownership check. The remaining hypotheses concern the liquidity round, ownership
across requests, and the state of a minted position. -/
theorem v4_adds_as_asked (rounds : LiquidityRoundCalls) (owners : RequestKeepsOwner)
    (post : MintPostState) (ownerAfter : MintKeepsOwnerAfter) (ownerBefore : MintOwnerBefore)
    (empty : UnmintedEmpty) : Headline.v4_adds_as_asked_headline :=
  v4_adds_as_asked_of_named rounds LiquidityCallData.increaseCallNamed owners
    (TokenExistsRequest.tokenExistsAtGuard rounds) post ownerAfter ownerBefore empty

end Blanc.V4.Proof
