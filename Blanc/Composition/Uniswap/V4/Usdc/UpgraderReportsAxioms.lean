import Blanc.Composition.Uniswap.V4.Usdc.UpgraderReports
import AxiomAudit

/-! # Axiom audit for the two reports from each upgrader's CALL certificate -/

#expect_axioms Blanc.V4.Usdc.UpgraderConduct.reports [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.UpgraderConduct.lifted_of_observed [propext, Classical.choice, Quot.sound]
