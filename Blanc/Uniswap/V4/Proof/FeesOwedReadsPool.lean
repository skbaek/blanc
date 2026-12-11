import Blanc.Uniswap.V4.Proof.FeesOwedMoments

/-!
# Where a call to the manager reads the pool, on the frame's spine

The fee statement and the integrity headlines read the pool where a call's before-callback has
returned (`readsPoolIn`, read off the call view: the call and what its code did). F7
(`modifyLiquidity_feesOwed`, `F7Statement`) reads it at the frame's update node
(`nodeWorldN u`, with `updateNode` or `liquidityUpdateNode` giving `u`). This file joins the two
for a manager frame the call view shows (`ManagerCallOnView`).

* `readsPoolIn_eq_nodeWorldN`: a call that makes a before-callback reads the pool at the update
  node for that callback's selector.
* `readsPoolIn_eq_entry`: a call that makes none reads it where the frame starts.
* `readsPoolIn_eq_liquidityUpdateNode`: a liquidity call reads the pool at F7's update node.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4
open Blanc.V4.Headline

/-- **A call to the manager that makes a before-callback reads the pool at the update node**: for
a manager frame `F` the call view shows as `made`, with what its code did, whose before-callback
selector is `sel`, the world the call reads the pool in is the world at `updateNode F sel`. -/
theorem readsPoolIn_eq_nodeWorldN {made : Call} {F u : Frame.Run.Node} {sel : Nat}
    (view : ManagerCallOnView made F) (beforeSel : beforeSelOf made = some sel)
    (update : updateNode F sel = some u) :
    readsPoolIn made (did F.run) = nodeWorldN u := by
  unfold readsPoolIn
  rw [beforeSel]
  exact (callInputs_atUpdate view.frame view.finished view.start update).2

/-- **A call to the manager that makes no before-callback reads the pool where its frame
starts.** -/
theorem readsPoolIn_eq_entry {made : Call} {F : Frame.Run.Node} {inside : List Item}
    (view : ManagerCallOnView made F) (beforeSel : beforeSelOf made = none) :
    readsPoolIn made inside = nodeWorldN F := by
  unfold readsPoolIn
  rw [beforeSel]
  exact view.start

/-- **A liquidity call reads the pool at F7's update node**: for a manager frame `F` running
`modifyLiquidity` that the call view shows as `made`, the world the call reads the pool in is the
world at `liquidityUpdateNode F`, the node F7 reads the fees owed at. -/
theorem readsPoolIn_eq_liquidityUpdateNode {made : Call} {F u : Frame.Run.Node}
    (view : ManagerCallOnView made F)
    (modify : calldataSelector F.start.context.calldata = selModifyLiquidity)
    (update : liquidityUpdateNode F = some u) :
    readsPoolIn made (did F.run) = nodeWorldN u :=
  readsPoolIn_eq_nodeWorldN view (beforeSelOf_eq_modify view.calldata modify) update

end Blanc.V4.Proof
