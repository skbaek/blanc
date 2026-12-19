import Blanc.Composition.Uniswap.V4.Proof.MintCarryReduction
import AxiomAudit

/-! # Exact axiom checks of the mint base carry's reduction (route (B)) -/

#expect_axioms Blanc.V4.Proof.hashSlot_zero_succ [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.tickSpacing_ofBits_zero [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.spacingBits_ne_of_filedUnder [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.unmintedEmptyFrom_of_carried [propext, Classical.choice, Quot.sound]
