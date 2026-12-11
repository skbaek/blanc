import Blanc.Uniswap.V4.Proof.MintCarryFinal
import AxiomAudit

/-! # Exact axiom checks of the mint carry with WSL's walks plugged in -/

#expect_axioms Blanc.V4.Proof.mintCarryWalks_of_burnStoreOrder [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.unmintedEmptyFrom_of_burnStoreOrder [propext, Classical.choice, Quot.sound]
