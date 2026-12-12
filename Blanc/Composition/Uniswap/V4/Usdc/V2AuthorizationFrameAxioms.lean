import Blanc.Composition.Uniswap.V4.Usdc.V2AuthorizationFrame
import AxiomAudit

/-! Exact dependencies of static calls, read-only delegates and signed USDC frame effects. -/

#expect_axioms Blanc.Chain.spawn_call_code_at_recipient [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.delegatecall_spawn_fields [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.invariant_of_frame_edges [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.staticcall_start [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.staticcall_resume [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.storage_of_staticcall_next [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.ReadsKept.refl [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.ReadsKept.trans [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.ReadsKept.of_state [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.code_of_local_next [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.reads_of_staticcall_next [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.reads_of_static_frame [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.reads_of_delegate_next [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.library_staticRead [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.legacy [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Guard.edge [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Guard.keeps [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Guard.ledger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Guard.allowance [propext, Classical.choice, Quot.sound]
