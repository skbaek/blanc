import Blanc.Composition.Uniswap.V4.Usdc.Behaves
import AxiomAudit

/-! # Axiom audit for USDC behavior at manager and outside calls -/

#expect_axioms Blanc.V4.Headline.usdc_sends_keep_usable_proved [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.usdc_behaves_proved [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.CallMade.forRules_of_ours [propext, Classical.choice, Quot.sound]
