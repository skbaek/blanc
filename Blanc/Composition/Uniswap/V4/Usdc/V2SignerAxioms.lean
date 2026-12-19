import Blanc.Composition.Uniswap.V4.Usdc.V2Signer
import AxiomAudit

/-! Successful V2 and V2.1 recovery helpers return recorded nonzero signers. -/

#expect_axioms Blanc.Lift.SolcRecovery.ready [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcRecovery.returnBase [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Recover.signer [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Recover.recover [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Recover.Checked.result [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Recover.v2 [propext, Classical.choice]
#expect_axioms Blanc.V4.Usdc.Authorization.Recover.v21 [propext, Classical.choice]
