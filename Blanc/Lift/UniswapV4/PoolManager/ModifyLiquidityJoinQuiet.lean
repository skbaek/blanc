import Blanc.Lift.StoresFirst
import Blanc.Lift.UniswapV4.PoolManager.Lift

/-!
# `modifyLiquidity` stores nothing after its delta join

From the delta join `t_179e_c21` on (the state after `Pool.modifyLiquidity`'s last store), the
deployed `modifyLiquidity` runs the caller's delta posting, the `afterModifyLiquidity` helper and
the hook's delta posting, which store nothing persistent: the spine of every run of the tree has
no `SSTORE` (`liquidityJoin_noSStore`), by kernel evaluation of `SFunc.noSStore` over one entry
mask (the greatest one closed under the program's calls and jumps).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- Membership in a list of closed index ranges. -/
private def inRanges (rs : List (Nat × Nat)) (k : Nat) : Bool := rs.any fun r => r.1 ≤ k && k ≤ r.2

/-- Entries that store nothing (`SFunc.noSStore`). -/
private def joinQuiet : List Bool := (List.range cert.prog.length).map (inRanges [(7, 9), (13, 14),
  (21, 23), (36, 36), (39, 41), (43, 83), (115, 145), (147, 153), (155, 162), (164, 167), (169, 169),
  (171, 174), (176, 185), (187, 187), (191, 207), (209, 210), (212, 212), (215, 216), (218, 218),
  (221, 221), (225, 225), (227, 234)])

private theorem joinQuiet_ok : entriesNoSStore cert.prog joinQuiet = true := by decide +kernel

private theorem join_tree_ok : t_179e_c21.noSStore joinQuiet = true := by decide +kernel

/-- **From the delta join on**, a `modifyLiquidity` frame makes no persistent store. -/
theorem liquidityJoin_noSStore {nd : Frame.Run.Node} (hs : SFunc.RunSpine cert nd t_179e_c21 none) :
    SpineSStoreP nd (fun _ => False) :=
  hs.noSStore_of_tree joinQuiet_ok join_tree_ok (fun _ h => by cases h)

end Blanc.Lift.UniswapV4.PoolManager
