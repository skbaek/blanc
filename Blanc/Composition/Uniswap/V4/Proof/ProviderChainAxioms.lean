import Blanc.Composition.Uniswap.V4.Headline.Conduct
import Blanc.Uniswap.V4.Proof.FeesAccrueUndisturbedClosed
import AxiomAudit

/-! # The interval result and the link from integrity to withdrawal -/

#expect_axioms Blanc.V4.Headline.v4_fees_accrue_undisturbed_native
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_kept_gives_left_alone_proved
  [propext, Classical.choice, Quot.sound]
