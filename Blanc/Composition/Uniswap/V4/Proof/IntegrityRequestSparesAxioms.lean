import Blanc.Composition.Uniswap.V4.Proof.IntegrityRequestSpares
import AxiomAudit

/-! # Exact axiom audit of H-req (`posmRequestSpares`) and the callback's decoded walk -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.CallbackActions.callbackFrameOk
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callback_codes
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.request_spares_noSStore
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmRequestSpares
  [propext, Classical.choice, Quot.sound]
