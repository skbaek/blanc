import Blanc.Composition.Uniswap.V4.Proof.MintCarryCallRecord
import AxiomAudit

/-! # Exact checks for the record at a manager liquidity call -/

#expect_axioms Blanc.V4.Proof.CallGuard.increaseSpec [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.CallGuard.decreaseSpec [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.CallGuard.deltasSpec [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.read_filed_key_either [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.HistoricalMint.mintCallFacts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.HistoricalMint.mintRecordSpec [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.HistoricalMint.mintDeltasRecordSpec [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.burnRecordSpec [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintRecordCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callRecord [propext, Classical.choice, Quot.sound]
