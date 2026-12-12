import Blanc.Composition.Uniswap.V4.Proof.MintCarryFiled
import AxiomAudit

/-! # Exact axiom checks of the filed-key persistence (route (B)) -/

#expect_axioms Blanc.V4.Proof.FiledAs.not_unfiled [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.filedAsCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.filedAs_call [propext, Classical.choice, Quot.sound]
