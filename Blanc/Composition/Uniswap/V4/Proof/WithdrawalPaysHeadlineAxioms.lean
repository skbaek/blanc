import Blanc.Composition.Uniswap.V4.Proof.WithdrawalPaysHeadline
import AxiomAudit

/-! # Axiom audit for `v4_withdrawal_pays` -/

-- Moved here with the deleted withdrawal headline's rows (2026-12-12).
#expect_axioms Blanc.V4.Proof.NoCallFromZeroThroughout.of_le [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_withdrawal_pays [propext, Classical.choice, Quot.sound]
