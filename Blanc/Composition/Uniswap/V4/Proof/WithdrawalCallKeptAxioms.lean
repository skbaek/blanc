import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallKept
import AxiomAudit

/-! # Exact axiom checks of integrity inside a withdrawal call -/

#expect_axioms Blanc.V4.Proof.outsideCall_good_inCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.outsideCall_samePosition_inCall [propext, Classical.choice, Quot.sound]
