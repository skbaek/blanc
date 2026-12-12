import Blanc.Composition.Uniswap.V4.Proof.TokenExistsRequest
import AxiomAudit

/-! # Axiom audit for the token existing at an increase's or a decrease's liquidity call (`Proof/TokenExistsRequest.lean`), with the walks that hand on the owner read at the check -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerKit.ownerReadSZ [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerKit.guardWalkZ [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerIncDec.decreaseWalkLZ [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerIncDec.increaseWalkLZ [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.TokenExistsRequest.tokC_of_noMod [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.TokenExistsRequest.tokC_sendsSafe [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.TokenExistsRequest.ne_zero_of_toU256 []
#expect_axioms Blanc.V4.Proof.TokenExistsRequest.token_word [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.TokenExistsRequest.increaseSpecT [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.TokenExistsRequest.decreaseSpecT [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.TokenExistsRequest.tokSpecs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.TokenExistsRequest.withoutUnlock_tok [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.TokenExistsRequest.callback_tok [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.TokenExistsRequest.request_tokC [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.TokenExistsRequest.request_tokenExists [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.TokenExistsRequest.request_tokenExistsAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.TokenExistsRequest.increase_word0 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.TokenExistsRequest.decrease_word0 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.TokenExistsRequest.tokenExistsAtGuard [propext, Classical.choice, Quot.sound]
