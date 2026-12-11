import Blanc.Uniswap.V4.Proof.IsolationMintRequest
import AxiomAudit

/-! # Exact axiom checks of a mint request's action-frame facts -/

#expect_axioms Blanc.V4.Proof.prefix_nextId_of_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintRequest_frame_own [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.prefix_record_of_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.keyFiledAsNamed_of_recordKept [propext, Classical.choice, Quot.sound]
