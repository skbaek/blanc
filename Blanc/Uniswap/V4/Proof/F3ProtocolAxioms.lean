import Blanc.Uniswap.V4.Proof.F3Protocol
import AxiomAudit

/-! # The stored and unwrapped protocol claim -/

#expect_axioms Blanc.V4.Proof.swapUpdate_accrued_word [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.swapUpdate_book_unwrapped [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.swapUpdate_book [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ProtocolCounter.credit [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ProtocolCounter.collect [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.session_after_rollback [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SwapUpdateAt.accounted [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.Postings.protocol [propext, Classical.choice, Quot.sound]
