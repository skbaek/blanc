import Blanc.Uniswap.V4.Proof.ModifyLiquidityZeroNonempty
import AxiomAudit

/-! # Exact axiom checks of the zero-change and snapshot lemmas for additions -/

#expect_axioms Blanc.V4.Proof.modifyLiquidity_zero_nonempty_model
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modifyLiquidity_zero_nonempty
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.liquidityJoin_snapshot_of_nonneg
  [propext, Classical.choice, Quot.sound]
