import Blanc.Lift.StoresFirst
import Blanc.Lift.UniswapV4.PoolManager.Lift

/-!
# `swap` stores only before its first external call after `beforeSwap`

From the instruction after the `beforeSwap` helper returns (`t_064e_c236`, reached on every path:
the hook skipped, or called and returned), the deployed `swap` runs `Pool.swap` and the protocol
credit, which store and make no external call, and then the `afterSwap` helper and the posting,
which store nothing. So on the rest of the frame every `SSTORE` precedes every call
(`swapResume_storesFirst`), by kernel evaluation of `SFunc.storesFirst` over three entry masks.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- Membership in a list of closed index ranges. -/
private def inRanges (rs : List (Nat × Nat)) (k : Nat) : Bool := rs.any fun r => r.1 ≤ k && k ≤ r.2

/-- Entries that make no external call (`SFunc.internalOnly`). -/
private def resumeFree : Nat → Bool := inRanges [(44, 124), (126, 129), (133, 138), (140, 140),
  (142, 145), (147, 147), (151, 151), (153, 154), (157, 158), (160, 162), (164, 166), (169, 195),
  (198, 198), (200, 201), (204, 206)]

/-- Entries that store nothing (`SFunc.noSStore`). -/
private def resumePost : List Bool := (List.range cert.prog.length).map (inRanges [(7, 9), (13, 14),
  (21, 23), (36, 36), (39, 41), (43, 83), (115, 145), (147, 153), (155, 162), (164, 167), (169, 169),
  (171, 174), (176, 185), (187, 187), (191, 207), (209, 210), (212, 212), (215, 216), (218, 218),
  (221, 221), (225, 225), (227, 234)])

/-- Entries whose trees store only before their first external call (`SFunc.storesFirst`). -/
private def resumePre : List Bool := (List.range cert.prog.length).map (inRanges [(1, 30), (32, 32),
  (34, 145), (147, 212), (214, 221), (224, 235), (237, 237)])

private theorem resumePost_ok : entriesNoSStore cert.prog resumePost = true := by decide +kernel

private theorem resumePre_ok : entriesStoresFirst cert.prog resumePre resumePost resumeFree = true := by
  decide +kernel

private theorem resumeFree_ok : (List.range cert.prog.length).all (fun j => !resumeFree j ||
    cert.prog[j]?.elim false (SFunc.returnTree false resumeFree)) = true := by
  decide +kernel

private theorem resume_tree_ok : t_064e_c236.storesFirst resumePre resumePost resumeFree = true := by
  decide +kernel

/-- **From the return of the `beforeSwap` helper on**, every `SSTORE` of a `swap` frame precedes
every call node. -/
theorem swapResume_storesFirst {nd : Frame.Run.Node} (hs : SFunc.RunSpine cert nd t_064e_c236 none) :
    StoresFirst nd :=
  hs.storesFirst_of_tree resumePost_ok resumePre_ok (SFunc.returnTree_closed resumeFree_ok) resume_tree_ok
    (fun _ h => by cases h)

end Blanc.Lift.UniswapV4.PoolManager
