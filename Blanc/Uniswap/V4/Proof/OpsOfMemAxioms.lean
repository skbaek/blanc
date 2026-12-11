import Blanc.Uniswap.V4.Proof.OpsOfMem
import AxiomAudit

/-! # Exact axiom checks of the operations on a pool as calls of what was done -/

#expect_axioms Blanc.V4.Proof.mem_opsOf [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mem_opsIn [propext, Classical.choice, Quot.sound]
