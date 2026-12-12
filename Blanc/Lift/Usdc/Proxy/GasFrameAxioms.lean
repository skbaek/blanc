import Blanc.Lift.Usdc.Proxy.GasFrame
import AxiomAudit

/-! # Trust checks for the USDC proxy payment walk -/

#expect_axioms Blanc.Lift.GasDispatch.chain_miss [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Sh.returndatacopyR [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.Proxy.Payment.fallback [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.Proxy.Payment.readSlot [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.Proxy.Payment.toGuard [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.Proxy.Payment.toLookup [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.Proxy.Payment.toGas [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.Proxy.Payment.requestMem_bytes [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.Proxy.Payment.proxyReturn [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.Proxy.Payment.atDelegate [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.Proxy.Payment.resumeWord [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.Proxy.Payment.transfer [propext, Classical.choice, Quot.sound]
