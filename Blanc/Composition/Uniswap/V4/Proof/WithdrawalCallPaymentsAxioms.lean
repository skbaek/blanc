import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallPayments
import AxiomAudit

/-! # Exact axiom checks of a withdrawal call's removal-site payments and tariff -/

#expect_axioms Blanc.V4.Lp.callSeeds_hashed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.removalPaymentSiteAt_of_books [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.modifyWithin_needAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.floor_le_of_walkFigure [propext, Classical.choice, Quot.sound]
