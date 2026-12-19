import Blanc.Composition.Uniswap.V4.Proof.SlippageRequest
import AxiomAudit

/-! # Axiom audit for the request-level slippage clause (`Proof/SlippageRequest.lean`) -/

#expect_axioms Blanc.V4.Proof.SlippageRequest.code_toNat [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SlippageRequest.code_eq []
#expect_axioms Blanc.V4.Proof.SlippageRequest.code_ne []
#expect_axioms Blanc.V4.Proof.SlippageRequest.word_of_prefix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SlippageRequest.word_at_off [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SlippageRequest.slipC_of_head [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SlippageRequest.slipC_sendsSafe [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SlippageRequest.slipC_of_other [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SlippageRequest.slipSpecs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SlippageRequest.withoutUnlock_slip [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SlippageRequest.callback_slip [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SlippageRequest.request_slippage [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SlippageRequest.witness_of_settles [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SlippageRequest.slip_removal [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SlippageRequest.slip_addition [propext, Classical.choice, Quot.sound]
