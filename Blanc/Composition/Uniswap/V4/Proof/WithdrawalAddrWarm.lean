import Blanc.Composition.Uniswap.V4.Proof.WithdrawalFigureTie
import Blanc.Lift.UniswapV4.PoolManager.GasUnlock
import Blanc.Lift.UniswapV4.PositionManager.GasCallback

/-!
# Address warmth at the withdrawal's two inner `CALL`s (EIP-2929)

The warm-callee variants of the two inner `CALL`s of a withdrawal
(`PoolManager.GasUnlock.to_callback_call_warm`, grant exactly `except64th (G − 1190)`;
`PositionManager.GasCallback.to_modify_call_paid_warm`, grant at least `except64th (G − 21471)`)
each take one warmth premise where their frame starts. This module proves both from the run:

* **the position manager**, the transaction's recipient, is warm where the call starts
  (`Lp.posm_warm_at_entry`: preparing the transaction warms its sender and its recipient), so at
  every visit and in every frame of the call's run (`Lp.posm_warm_at_visits`,
  `Lp.posm_warm_at_frames`: the accessed set only grows, `Frame.Run.visits_warm`); in particular
  where the manager's `unlock` frame starts, whose caller it is;
* **the manager** is warm where the position manager's `unlockCallback` frame starts
  (`Lp.manager_warm_at_callback_entry`): the position manager's `CALL` of `unlock` warmed it in
  its checkpoint, which the `unlock` frame starts with (`Lp.manager_warm_at_unlock_entry`); the
  `unlock` frame's own steps keep it (`Frame.Run.Prefix.warm`), and its `CALL` of the callback
  hands it to the child (`step_spawn_child_warm`).

`warm_at_child_entry` is the step both use: a warm address at a frame's start is warm where a
child it spawns after a same-frame stretch starts. It and the manager's two lemmas live in
`WithdrawalUnlockGas.lean`, where the withdrawal's walks use them.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4 Headline Proof
open Blanc.Lift.UniswapV4.PositionManager.GasToCall

/-! ### The position manager, the transaction's recipient -/

/-- **The position manager is warm where the call starts**: preparing the transaction puts its
recipient in the accessed set (EIP-2929), and entering the call keeps the set. -/
theorem Lp.posm_warm_at_entry {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution}
    (code : landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution) :
    Posm.addr ∈ execution.running.state.accessedAddresses :=
  Headline.Lp.posm_warm_of_run code sends run

/-- **The position manager is warm at every visit of the call's run**, in every frame it enters
(frames that later revert included). -/
theorem Lp.posm_warm_at_visits {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution}
    (code : landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    {v : Frame.Run.Visit} (hv : v ∈ Frame.Run.visits execution.run) :
    Posm.addr ∈ v.node.start.state.accessedAddresses :=
  Frame.Run.visits_warm execution.run (Lp.posm_warm_at_entry code sends run) hv

/-- **The position manager is warm where every frame of the call's run starts.** -/
theorem Lp.posm_warm_at_frames {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution}
    (code : landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    {n : Frame.Run.Node} (hn : n ∈ execution.run.frames) :
    Posm.addr ∈ n.start.state.accessedAddresses :=
  TopLevel.Execution.frames_warm execution (Lp.posm_warm_at_entry code sends run) hn

end Blanc.V4
