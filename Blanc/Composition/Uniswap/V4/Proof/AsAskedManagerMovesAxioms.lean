import Blanc.Composition.Uniswap.V4.Proof.AsAskedManagerMoves
import AxiomAudit

/-! # Exact axiom checks of the manager's liquidity accounting at a liquidity call -/

#expect_axioms Blanc.V4.Proof.positionReader_after_updated_of [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.positionLiquidity_words [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.liquidity_before_call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.liquidity_at_call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.liquidity_zero_nonempty_at_call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.liquidity_reply_frame [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.reply_length_at_call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.managerRemovalMoves [propext, Classical.choice, Quot.sound]
