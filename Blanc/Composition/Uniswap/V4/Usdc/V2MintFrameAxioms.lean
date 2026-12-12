import Blanc.Composition.Uniswap.V4.Usdc.V2MintFrame
import AxiomAudit

/-! Dependencies of the V2 and V2.1 mint proofs and their guard checks. -/

#expect_axioms Blanc.V4.Usdc.RawMint.run [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawMint.v2Failures [propext]
#expect_axioms Blanc.V4.Usdc.RawMint.v21Failures [propext]
#expect_axioms Blanc.V4.Usdc.RawMintFrame.handler [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawMintFrame.v2Mint [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawMintFrame.v21Mint [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawMintFrame.Effect.ledger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawMintFrame.Effect.allowance [propext, Classical.choice, Quot.sound]
