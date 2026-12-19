import Blanc.CL.PrincipalCases
import Blanc.Composition.Uniswap.V4.Proof.AsAskedBounds
import AxiomAudit

/-! # Axiom audit for the slippage checks read as the as-asked headlines' bounds, and the signed
principal's cases -/

#expect_axioms Blanc.CL.principalUp_zero_liquidity [propext]
#expect_axioms Blanc.CL.principalSigned_of_nonneg [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.CL.principalSigned_of_nonpos [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.CL.principalSigned_natCast [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.CL.principalSigned_neg_natCast [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.maxIn_sides [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.minOut_sides [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.replyWords_of_take [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.principal_bound [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.principal_bound_min [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.principal_bound_of_take [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.principal_bound_min_of_take [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.principal_bound_mint [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.principal_bound_mint_of_take [propext, Classical.choice, Quot.sound]
