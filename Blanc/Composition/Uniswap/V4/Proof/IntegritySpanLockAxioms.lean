import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanLock
import AxiomAudit

/-! # Exact axiom checks of the lock word across the attempt's outside calls (C2 U6, part 3) -/

#expect_axioms Blanc.V4.Proof.lockCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.outsideCall_lockKept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.outsideCall_noRequest [propext, Classical.choice, Quot.sound]
