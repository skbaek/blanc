import Blanc.Lift.SolcAbiCopy
import Blanc.Lift.SelectorMemory
import Blanc.Lift.ZeroResult
import AxiomAudit

#expect_axioms Blanc.Lift.SolcAbiCopy.subWord [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcAbiCopy.copy [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Memory.selector_of_wordAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.selector_high_bytes [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Memory.zeroResult [propext, Classical.choice, Quot.sound]
