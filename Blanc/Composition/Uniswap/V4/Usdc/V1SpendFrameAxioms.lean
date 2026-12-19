import Blanc.Composition.Uniswap.V4.Usdc.V1SpendFrame
import AxiomAudit

/-! Exact checks on the nested debit and both frame consequences. -/

#expect_axioms Blanc.V4.Usdc.V1TransferEffect.keeps_allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1Walk.boolCallStack [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.transfer_call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1BalanceKey_toNat [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.sload_balance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1MappingInput [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.allowanceInput [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Spend_prefix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Spend_stores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Spend_effect [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Spend_frame [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Spend_allowance [propext, Classical.choice, Quot.sound]
