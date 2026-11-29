import Blanc.Uniswap.V4.Proof.SegmentModifyLiquidity

/-!
# Segment accounting for `modifyLiquidity` after an enabled before hook: the record-base-generic
statements

A frame whose before hook runs resumes after the hook's call into the position body with the
position record allocated at the free pointer `r` above the hook packet and reply, not at `0x1c0`.
The walks of `PM/ModifyLiquidity{Ticks,Upper,Inside,Position,Join}` are stated for any record base
(`LiquidityBodyAt`, `LiquidityJoinAtB`); this module states what the body's store refinement owes
for a join reached from a start node `R` with its record at `r` (`ModifyLiquidityRefinesB`), the
resumed counterpart of `ModifyLiquidityRefines`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- **The store refinement of `modifyLiquidity`'s body from a start node `R` with the record at
base `r`, to the delta join.** For a finished manager frame `F` of a public liquidity change, a
node `R` of its spine in its context, and the walk from `R` to the delta join `nj` with the record
at `r` (`LiquidityJoinAtB`, from `LiquidityBodyAt.join`):

* the body leaves the manager's transient words as they were at `R`;
* for a segment `R … m` (`m` ahead of the join), every list `S` and ghost `G` related at `R` under
  the segment's premises, some ghost is related at the join over the extended list, the book at the
  join plus the side of the caller's delta is at most the book at `R`, persistent words that are no
  typed store address are unchanged, and a nonzero price of a listed pool stays nonzero.

At `R = F` and `r = 0x1c0` it is `ModifyLiquidityRefines` (whose join is `LiquidityJoinAtB.toOld` of
this one); after an enabled before hook `R` is the node resuming after the hook's call. The
statement is phrased only through `RelOn`, `book`, `StoreOrigin` and `sqrtPrice`, so it does not
depend on how `RelOn` masks the position records. -/
def ModifyLiquidityRefinesB : Prop :=
  ∀ (F R ne nf nj : Frame.Run.Node) (r : Nat) (p : ModifyLiquidityParams) (off len liq c0 c1 x y z pd : U256)
    (Wf Wc : World),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda →
    R ∈ Frame.Run.spine F.run → R.start.context = F.start.context →
    LiquidityJoinAtB R ne nf nj (frameKey F) p r off len liq c0 c1 x y z pd Wf Wc →
    (∀ k, tload manager (nodeWorldN nj) k = tload manager (nodeWorldN R) k) ∧
    ∀ (S : List Bytes) (m : Frame.Run.Node) (G : Ghost),
      SegEndN R m → m ∈ Frame.Run.spine nj.run →
      PriorFrameHashes F R S → PriorKeepsPrice F R S →
      PreApart (S ++ segPreN R m ++ constantPres) →
      FreshZero S (segPreN R m) (nodeWorldN R) →
      ParseZero S (S ++ segPreN R m) (nodeWorldN R) →
      RelOn S (nodeWorldN R) G →
      ∃ G1, RelOn (S ++ segPreN R m) (nodeWorldN nj) G1 ∧
        (∀ c, book (S ++ segPreN R m) (nodeWorldN nj) G1 c + deltaSide (frameKey F) (liquidityJoinDelta pd c0 c1) c ≤
          book S (nodeWorldN R) G c) ∧
        (∀ k < 2 ^ 256, ¬ StoreOrigin (S ++ segPreN R m) k →
          sload manager (nodeWorldN nj) k = sload manager (nodeWorldN R) k) ∧
        (∀ key, poolPre key ∈ S ++ segPreN R m → sqrtPrice (nodeWorldN R) key ≠ 0 →
          sqrtPrice (nodeWorldN nj) key ≠ 0)

end Blanc.V4.Proof
