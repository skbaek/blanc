import Blanc.Lift.UniswapV4.PositionManager.GasToCall

/-! The deployed position manager's return-data size check after modifying liquidity. -/

namespace Blanc.Lift.UniswapV4.PositionManager.GasCallback

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie)

/-- With a two-word reply, the size check falls through to the fixed-size decoder.
It takes 21 gas and preserves the stack, memory, and world. -/
theorem modifyReply_size64 {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G : Nat}
    (hc : ctx.code = code) (h : Sh W s S m G 0)
    (reply : s.machine.returnData.length = 64) (gas : 21 ≤ G) (room : S.length + 1 < 1024) :
    Reach ⟨0x57c5, ctx, s⟩ fun r => r.pc = 0x57cd ∧ r.context = ctx ∧ Sh W r.state S m G 21 := by
  have valid := dec_plain hc (pc := 0x57c5) (op := .returndatasize) (nextAt_trie (by decide +kernel))
  have enough : Gas.base ≤ s.machine.gasLeft := by rw [h.gas]; unfold Gas.base; omega
  have fits : s.machine.stack.length < 1024 := by rw [h.stack]; omega
  refine Reach.next (Forward.step_context (r := ⟨0x57c5, ctx, s⟩) rfl valid enough fits) ?_
  have size : Sh W (wordPost s (s.machine.returnData.length.toU256 :: s.machine.stack) Gas.base)
      (0x40 :: S) m G 2 := by
    refine ⟨?_, h.memory, ?_, by omega, h.world⟩
    · dsimp only [wordPost]; rw [reply, h.stack]; rfl
    · dsimp only [wordPost]; rw [h.gas]; rfl
  refine size.push hc (pc := 0x57c6) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) room 0x40 5 rfl rfl fun s' pushed => ?_
  refine pushed.binary hc (pc := 0x57c8) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by omega) 8 rfl fun s'' compared => ?_
  have test : Sh W s'' (0 :: S) m G 8 := compared
  refine test.push hc (pc := 0x57c9) [0x43, 0xa7] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) room 0x43a7 11 rfl rfl fun s''' branch => ?_
  exact branch.jumpi_fall hc (pc := 0x57cc) (jumpAt_trie (by decide +kernel)) (by omega) 21 rfl
    fun resume ready => Reach.here ⟨rfl, rfl, ready⟩

end Blanc.Lift.UniswapV4.PositionManager.GasCallback
