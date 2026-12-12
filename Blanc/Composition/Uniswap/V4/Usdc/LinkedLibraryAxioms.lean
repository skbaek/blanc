import Blanc.Composition.Uniswap.V4.Usdc.LinkedLibrary
import AxiomAudit

/-! Exact axiom checks for the historical FiatTokenV2_2 delegate operand and frame guard. -/

#expect_axioms Blanc.V4.Usdc.v22SignatureCheckerOperand [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.mainnetV22DelegatesOnly [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22Ops [propext, Classical.choice, Quot.sound]
