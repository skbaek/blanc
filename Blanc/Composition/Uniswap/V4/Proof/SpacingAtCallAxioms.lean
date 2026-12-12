import Blanc.Composition.Uniswap.V4.Proof.SpacingAtCall
import AxiomAudit

/-! # Exact axiom checks of the tick spacing where a call starts -/

#expect_axioms Blanc.V4.Proof.relOn_at_callTried [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.spacing_ne_zero_at_call [propext, Classical.choice, Quot.sound]
