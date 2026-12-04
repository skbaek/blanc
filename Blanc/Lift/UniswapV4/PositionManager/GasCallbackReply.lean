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

/-- The fixed-size decoder reads the two words from the call's reply window and
returns to the modification continuation in 64 gas. -/
theorem modifyReply_decode64 {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G : Nat}
    (hc : ctx.code = code) (h : Sh W s (0x240 :: 0x280 :: 0x57d6 :: S) m G 0)
    (first : memorySizeAfterAccess m.size 0x240 32 = m.size)
    (second : memorySizeAfterAccess m.size 0x260 32 = m.size)
    (gas : 64 ≤ G) (room : S.length + 4 < 1024) :
    Reach ⟨0x43e3, ctx, s⟩ fun r => r.pc = 0x57d6 ∧ r.context = ctx ∧
      Sh W r.state (m.wordAt 0x260 :: m.wordAt 0x240 :: S) m G 64 := by
  refine h.jumpdest hc (pc := 0x43e3) (jumpAt_trie (by decide +kernel))
    (by omega) 1 rfl fun _ dest => ?_
  refine dest.swap hc (pc := 0x43e4) 1 rfl (nextAt_trie (by decide +kernel))
    (by omega) 4 rfl fun _ swapped => ?_
  refine swapped.swap hc (pc := 0x43e5) 0 rfl (nextAt_trie (by decide +kernel))
    (by omega) 7 rfl fun _ reordered => ?_
  have decodeArgs : Sh W _ (0x280 :: 0x57d6 :: 0x240 :: S) m G 7 := reordered
  refine decodeArgs.dup hc (pc := 0x43e6) 2 rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 10 rfl fun _ copied => ?_
  refine copied.push hc (pc := 0x43e7) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x40 13 rfl rfl fun _ limit => ?_
  refine limit.swap hc (pc := 0x43e9) 1 rfl (nextAt_trie (by decide +kernel))
    (by omega) 16 rfl fun _ bounds => ?_
  have interval : Sh W _ (0x280 :: 0x240 :: 0x40 :: 0x57d6 :: 0x240 :: S) m G 16 := bounds
  refine interval.binary hc (pc := 0x43ea) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 19 rfl fun _ length => ?_
  have size : Sh W _ (0x40 :: 0x40 :: 0x57d6 :: 0x240 :: S) m G 19 := length
  refine size.binary hc (pc := 0x43eb) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 22 rfl fun _ fits => ?_
  have condition : Sh W _ (0 :: 0x57d6 :: 0x240 :: S) m G 22 := fits
  refine condition.push hc (pc := 0x43ec) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x2a6 25 rfl rfl fun _ branch => ?_
  refine branch.jumpi_fall hc (pc := 0x43ef) (jumpAt_trie (by decide +kernel))
    (by omega) 35 rfl fun _ inBounds => ?_
  refine inBounds.push hc (pc := 0x43f0) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x20 38 rfl rfl fun _ spacing => ?_
  refine spacing.dup hc (pc := 0x43f2) 2 rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 41 rfl fun _ lowAddress => ?_
  refine lowAddress.mload hc (pc := 0x43f3) (nextAt_trie (by decide +kernel)) first
    (by omega) (by simp only [List.length_cons]; omega) (m.wordAt 0x240) rfl 44 rfl fun _ low => ?_
  refine low.swap hc (pc := 0x43f4) 2 rfl (nextAt_trie (by decide +kernel))
    (by omega) 47 rfl fun _ nextAddress => ?_
  have secondAddress : Sh W _ (0x240 :: 0x20 :: 0x57d6 :: m.wordAt 0x240 :: S) m G 47 := nextAddress
  refine secondAddress.binary hc (pc := 0x43f5) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 50 rfl fun _ highAddress => ?_
  refine highAddress.mload hc (pc := 0x43f6) (nextAt_trie (by decide +kernel)) second
    (by omega) (by simp only [List.length_cons]; omega) (m.wordAt 0x260) rfl 53 rfl fun _ high => ?_
  refine high.swap hc (pc := 0x43f7) 0 rfl (nextAt_trie (by decide +kernel))
    (by omega) 56 rfl fun _ returned => ?_
  exact returned.jump hc (pc := 0x43f8) (jumpAt_trie (by decide +kernel))
    (by decide +kernel) (by omega) 0x57d6 64 rfl rfl fun _ ready => Reach.here ⟨rfl, rfl, ready⟩

end Blanc.Lift.UniswapV4.PositionManager.GasCallback
