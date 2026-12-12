import Blanc.Composition.Uniswap.V4.Proof.AddsAsAsked
import Blanc.Composition.Uniswap.V4.Proof.IsolationRequestOwner
import Blanc.Composition.Uniswap.V4.Proof.LiquidityCallData
import Blanc.Composition.Uniswap.V4.Proof.MintPostState
import Blanc.Composition.Uniswap.V4.Proof.RoundCallWalk
import Blanc.Composition.Uniswap.V4.Proof.TokenExistsRequest

/-! # Ownership and mint facts for the additions and removals assemblies -/

namespace Blanc.V4.Proof

/-- A finished mint records the pool prefix and the resolved owner. The filed key
and the requested ticks determine the minted position at the manager call. -/
theorem mintPostState : MintPostState := by
  intro F pay key lo hi owner ask frame apart sized coded
  exact mintAtCallPosition (F := F) pay key lo hi owner ask frame sized coded apart

/-- Additions use the checked liquidity round, guard, ownership before the
request's manager call, and the mint handler's stores. -/
theorem v4_adds_as_asked (ownersAfter : RequestKeepsOwnerAfter)
    (mintIso : MintRequestIsolated) (empty : UnmintedEmptyFrom) : Headline.v4_adds_as_asked_headline :=
  let rounds := RoundCallsRequest.liquidityRoundCalls
  v4_adds_as_asked_of rounds LiquidityCallData.increaseCallNamed
    (requestKeepsOwnerBefore rounds) ownersAfter (TokenExistsRequest.tokenExistsAtGuard rounds)
    mintPostState mintIso empty

/-- A removal does what it asks if ownership is preserved after the manager call. -/
theorem v4_removes_as_asked_of_owner (ownersAfter : RequestKeepsOwnerAfter) :
    Headline.v4_removes_as_asked_headline :=
  let rounds := RoundCallsRequest.liquidityRoundCalls
  v4_removes_as_asked rounds LiquidityCallData.decreaseCallNamed
    (requestKeepsOwnerBefore rounds) ownersAfter (TokenExistsRequest.tokenExistsAtGuard rounds)

end Blanc.V4.Proof
