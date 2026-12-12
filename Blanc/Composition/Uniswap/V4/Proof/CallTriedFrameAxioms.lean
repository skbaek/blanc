import Blanc.Composition.Uniswap.V4.Proof.CallTriedFrame
import AxiomAudit

/-! # Exact axiom checks of the frame of a call tried in the next transaction -/

#expect_axioms Blanc.V4.Proof.mem_everywhere_of_callsTried [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.TriedFrame.child [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callTried_frame [propext, Classical.choice, Quot.sound]
