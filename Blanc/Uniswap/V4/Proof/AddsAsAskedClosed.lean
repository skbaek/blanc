import Blanc.Uniswap.V4.Proof.AddsAsAsked
import Blanc.Uniswap.V4.Proof.LiquidityCallData
import Blanc.Uniswap.V4.Proof.RoundCallWalk
import Blanc.Uniswap.V4.Proof.TokenExistsRequest

/-! # The proved liquidity round in the additions and removals assemblies -/

namespace Blanc.V4.Proof

/-- An addition uses the proved liquidity round, increase call data and ownership
check. The remaining hypotheses concern ownership across requests and the
state of a minted position. -/
theorem v4_adds_as_asked (owners : RequestKeepsOwner)
    (post : MintPostState) (ownerAfter : MintKeepsOwnerAfter) (ownerBefore : MintOwnerBefore)
    (empty : UnmintedEmpty) : Headline.v4_adds_as_asked_headline :=
  v4_adds_as_asked_of_named RoundCallsRequest.liquidityRoundCalls LiquidityCallData.increaseCallNamed owners
    (TokenExistsRequest.tokenExistsAtGuard RoundCallsRequest.liquidityRoundCalls) post ownerAfter ownerBefore empty

/-- A removal does what it asks if the request keeps the position's owner.
The liquidity round, call data, manager accounting and ownership check are proved. -/
theorem v4_removes_as_asked_of_owner (owners : RequestKeepsOwner) :
    Headline.v4_removes_as_asked_headline :=
  v4_removes_as_asked RoundCallsRequest.liquidityRoundCalls LiquidityCallData.decreaseCallNamed
    owners (TokenExistsRequest.tokenExistsAtGuard RoundCallsRequest.liquidityRoundCalls)

end Blanc.V4.Proof
