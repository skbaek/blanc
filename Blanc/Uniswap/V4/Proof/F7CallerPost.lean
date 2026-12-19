import Blanc.Uniswap.V4.Proof.F7ExactStatement
import Blanc.Lift.UniswapV4.PoolManager.CallerPostAnchor

/-!
# F7: the caller's posting site is the walk's `t_1857_c22` node

`callerPostNode F` (`F7ExactStatement`) is the **last** node of the frame's spine at `callerPostPc`
(`0x1857`). `callerPostNode_eq`: a node of the spine that enters `t_1857_c22` at `0x1857`, with a
stack entry 22's frame matches, is that last node, in every run (finished or not): no later node of
the frame runs at `0x1857` (`callerPost_visited_once`, from the prefix lemma `prefix_scan`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

/-- **The caller's posting node is the walk's node at `0x1857`.** -/
theorem callerPostNode_eq {F nd : Frame.Run.Node} (hmem : nd ∈ Frame.Run.spine F.run)
    (hcode : nd.start.context.code = Blanc.Lift.UniswapV4.PoolManager.code) (hpc : nd.start.pc = callerPostPc) {ρ : U256}
    {S base : List U256} (hs : nd.start.state.stack = S ++ base) (hm : FrameMatches ρ frame22 S) :
    callerPostNode F = some nd := by
  unfold callerPostNode
  apply spine_reverse_find? hmem (decide_eq_true hpc)
  intro x hx hne
  exact decide_eq_false (callerPost_visited_once hcode hpc hs hm x hx hne)

/-- `callerPostNode_eq` for a stack written out (third word the continuation `0x1860`). -/
theorem callerPostNode_eq_of_stack {F nd : Frame.Run.Node} (hmem : nd ∈ Frame.Run.spine F.run)
    (hcode : nd.start.context.code = Blanc.Lift.UniswapV4.PoolManager.code) (hpc : nd.start.pc = callerPostPc)
    {w0 w1 w3 w4 w5 w6 : U256} {rest : List U256}
    (hs : nd.start.state.stack = w0 :: w1 :: Nat.toU256 0x1860 :: w3 :: w4 :: w5 :: w6 :: rest) :
    callerPostNode F = some nd := by
  unfold callerPostNode
  apply spine_reverse_find? hmem (decide_eq_true hpc)
  intro x hx hne
  exact decide_eq_false (callerPost_visited_once_of_stack hcode hpc hs x hx hne)

end Blanc.V4.Proof
