import Blanc.Composition.Uniswap.V4.Proof.IsolationNextToken
import AxiomAudit

/-! # Exact axiom checks of `nextTokenId` from a request's start to the mint's first store -/

#expect_axioms Blanc.Chain.spine_prefix_of_edges [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.RanAt.nextId_kept_of_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callback_child_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callback_prefix_nextId [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.quietPrefix_nextId [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ScopeFrame.nextId_next_other [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modify_nextId_next [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.unlock_call_quietPrefix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.nextId_at_mint_of [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.RanAt.modifyFirstCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.nextId_at_mint [propext, Classical.choice, Quot.sound]
