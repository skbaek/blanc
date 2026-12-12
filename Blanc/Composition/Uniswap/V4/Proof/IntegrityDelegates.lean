import Blanc.Lift.UniswapV4.PositionManager.DelegateOperand
import Blanc.Composition.Uniswap.V4.Proof.IntegrityInterface

/-!
# The position manager's delegate calls target its own address (D14, B1 delegation)

Goal `blanc-uniswap-line-v1`, D14. `posmDelegatesToSelf` proves the walk hypothesis
`PosmDelegatesToSelf` (`Proof/IntegrityInterface.lean`, operand form): every message instruction a
frame of the position manager reaches, whatever the frame's exit, is `CALL`, `STATICCALL` or
`DELEGATECALL`, and a `DELEGATECALL`'s target operand is the frame's own recipient. It reads the
deployed runtime through `Lift.UniswapV4.PositionManager.message_opcode_cases` and
`delegatecall_site_operand`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- **A frame of the position manager sends only calls, static calls and delegate calls to its
own address** (`PosmDelegatesToSelf`). -/
theorem posmDelegatesToSelf : PosmDelegatesToSelf := by
  intro F frame x hx m op
  have hp : F.start.pc = 0 := frame.entered.pc
  refine ⟨?_, ?_⟩
  · rcases Blanc.Lift.UniswapV4.PositionManager.message_opcode_cases frame.code hp hx op with
      h | h | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro hm
    subst hm
    obtain ⟨_, rest, hs⟩ :=
      Blanc.Lift.UniswapV4.PositionManager.delegatecall_site_operand frame.code hp hx op
    exact ⟨_, rest, hs⟩

end Blanc.V4.Proof
