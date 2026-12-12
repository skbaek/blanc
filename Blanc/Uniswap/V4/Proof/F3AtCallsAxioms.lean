import Blanc.Uniswap.V4.Proof.F3AtCalls
import AxiomAudit

/-! # Session accounting at a reached call -/

#expect_axioms Blanc.V4.Proof.token_session_bounds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.token_at_session_call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ether_at_session_call [propext, Classical.choice, Quot.sound]
