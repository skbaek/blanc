import Blanc.Composition.Uniswap.V4.Proof.IntegrityBridgeMint
import AxiomAudit

/-! # Exact axiom audit for row B2f's mint bridge: the mint's walk and its obligations -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMint.mintFront
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall.mintCall
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall.mintSpec
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mint_checked
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mint_hCall
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintStore_clauses
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMintDeltas.mintDeltasWalk
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMintDeltas.mintDeltasSpec
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintDeltas_spec
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Lift.StorePath.step
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.StorePath.extend
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMint.MintPrefix.static
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMint.MintPrefix.decode
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMint.MintAhead.mappingHash
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintCheck.checkedBefore
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintStoreClauses.owner
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintStoreClauses.info
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintStoreClauses.infoPath
  [propext, Classical.choice, Quot.sound]
