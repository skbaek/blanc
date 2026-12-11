import Blanc.Uniswap.V4.Proof.MintAtCallRequest
import AxiomAudit

/-! # Axiom audit for a mint at its liquidity call (`Proof/MintAtCallRequest.lean`) -/

#expect_axioms Blanc.V4.Proof.MintAtCallRequest.nextPositionNumber_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintAtCallRequest.mintAtCallBase [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintAtCallRequest.quietC_sendsSafe [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintAtCallRequest.quietBody [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintAtCallRequest.quiet_of_next [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintAtCallRequest.mintQuiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintAtCallRequest.quietSpecs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintAtCallRequest.request_quietFromCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintAtCallRequest.mint_noStoreFromCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMint.slotUpd_of_run [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMint.keyWord1_bits [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMint.spacing_nonzero [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMint.recipient_nonzero [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMint.writesN [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMint.writesF [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMint.mintFrontAtOfV [propext, Classical.choice, Quot.sound]
