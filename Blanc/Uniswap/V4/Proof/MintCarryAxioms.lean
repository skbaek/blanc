import Blanc.Uniswap.V4.Proof.MintCarry
import AxiomAudit

/-! # Exact axiom checks of the mint base carry's reduction -/

#expect_axioms Blanc.V4.Proof.mintInv_base [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintInv_respect [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.liquidity_zero_of_mintInv [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.request_posWords_before [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.unmintedEmptyFrom_of_carried [propext, Classical.choice, Quot.sound]
