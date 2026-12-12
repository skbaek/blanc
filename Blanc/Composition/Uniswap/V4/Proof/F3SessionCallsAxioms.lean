import Blanc.Uniswap.V4.Proof.F3SessionCalls
import Blanc.Composition.Uniswap.V4.Proof.F3SessionStores
import AxiomAudit

/-! # Full session accounting at deployed call sites -/

#expect_axioms Blanc.V4.Proof.ProtocolCounter.carry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.session_protocol [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SessionFunds.obligations [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SessionFunds.locked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SessionFunds.segment [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ProtocolMove.carry_le [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SessionFunds.transport [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SessionReading.small [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SessionReading.restored [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SessionChildren.resume [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.FundedSpine.result [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.manager_session_funded [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.FundedSpine.atCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.FundedSpine.lockedCalls [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.manager_store_readers [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.book_store_readers [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posting_store_readers [propext, Classical.choice, Quot.sound]
