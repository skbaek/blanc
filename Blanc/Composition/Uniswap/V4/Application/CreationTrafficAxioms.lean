import Blanc.Composition.Uniswap.V4.Application.CreationTraffic
import AxiomAudit

/-! # The manager deployment block, including the system call -/

#expect_axioms Blanc.Chain.frames_of_callFree [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.creationTraffic_of_transactions
  [propext, Classical.choice, Quot.sound]
