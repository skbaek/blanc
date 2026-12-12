import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanRequest
import AxiomAudit

/-! # Exact axiom checks of the weak invariant along the owner's request (C2 U6, part 2a) -/

#expect_axioms Blanc.V4.Proof.Wk.of_rebased [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.Wk.seen_of_rebased [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.Wk.of_agree [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmReqHyps.next [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.did_call_mem_keeping [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ReqFrm.posmHyps [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.GoodIn.call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PremIn.cons_call [propext, Classical.choice, Quot.sound]
