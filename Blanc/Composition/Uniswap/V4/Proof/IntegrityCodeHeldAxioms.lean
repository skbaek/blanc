import Blanc.Composition.Uniswap.V4.Proof.IntegrityCodeStays
import AxiomAudit

/-!
# The axioms C1a and C1 reach

Each row fails this file's elaboration unless the named proof reaches exactly the axioms listed,
by the pinned Jaune's from-scratch walk (`#expect_axioms`, module `AxiomAudit`). A `sorry`
anywhere under a proof shows here as `sorryAx`. One row per theorem of the unit (C1a, C1) and its
generic lemmas.
-/

#expect_axioms Blanc.Chain.tried_call_start_code
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.root_call_start_code
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.delegatecall_spawn_code
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.CodeHeldFrame.tried_calls_code
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.root_calls_code
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.posmCodeHeldStatement
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.posmCodeHeldInSpanStatement
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.codeStaysStatement
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.codeStaysInSpanStatement
  [propext, Classical.choice, Quot.sound]
