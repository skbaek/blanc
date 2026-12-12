import Blanc.Composition.Uniswap.V4.Proof.ZeroSpacingNested
import AxiomAudit

/-! # Exact axiom checks of no liquidity under a pool of tick spacing zero at every kept call -/

#expect_axioms Blanc.V4.Headline.retainedFrame_callBooks [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.callBooks_fromFresh [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callsZeroSpacing_of_fresh [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callsZeroSpacing [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.CallsZeroSpacing.mono [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.CallsZeroSpacing.nested [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.nestedZeroSpacing [propext, Classical.choice, Quot.sound]
