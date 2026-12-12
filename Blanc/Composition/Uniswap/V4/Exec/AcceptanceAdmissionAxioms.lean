import Blanc.Composition.Uniswap.V4.Exec.AcceptanceAdmission
import AxiomAudit

/-! Transaction 115 holding, calldata, chain ID and admitted sender. -/

#expect_axioms Blanc.V4.Witness.Acceptance.holding_tx115 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Witness.Acceptance.calldata_tx115 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Witness.Acceptance.chain_tx115 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Witness.Acceptance.entry_tx115 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Witness.Acceptance.signature_tx115 [propext, Classical.choice, Quot.sound]
