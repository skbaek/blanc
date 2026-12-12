import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinPremises
import AxiomAudit

/-! # Axiom audit for the join's premises from the headline's parts -/

#expect_axioms Blanc.V4.Lp.joinPremises_of_headline [propext, Classical.choice, Quot.sound]
