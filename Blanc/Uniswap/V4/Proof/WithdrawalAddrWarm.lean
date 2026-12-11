import Blanc.Uniswap.V4.Proof.WithdrawalFigureTie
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
child it spawns after a same-frame stretch starts.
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
    Posm.addr ∈ execution.running.state.accessedAddresses := by
  obtain ⟨-, -, -, -, -, fee, carries, -⟩ := sends
  obtain ⟨prep, f, prepares, entry⟩ := run
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  rw [(Lp.entryWorld_eq_checkpoint noGas fee carries code prepares entry).2]
  have hp := prepares.1
  unfold Transaction.prepare at hp
  obtain ⟨feePaid, -, hp⟩ := Except.bind_eq_ok hp
  have ht : tx.type.to? = some Posm.addr := carries.1
  simp only [ht, pure, Except.pure] at hp
  cases hp
  exact Std.HashSet.mem_insertMany_list.2
    (.inr (List.elem_iff.mpr (List.mem_append_right _
      (List.mem_cons_of_mem _ List.mem_cons_self))))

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

/-! ### Down one call -/

/-- **A warm address is warm where a spawned child starts**: warm at the start of a same-frame
stretch `path`, it is warm at its end (`Frame.Run.Prefix.warm`), and the spawning step hands it to
the child it enters (`step_spawn_child_warm`). -/
theorem warm_at_child_entry {r q cr : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    {a : Address} (path : Frame.Run.Prefix r q) (hstep : step q = .ok (.spawn child p pc))
    (hent : enter child = .run cr) (ha : a ∈ r.state.accessedAddresses) :
    a ∈ cr.state.accessedAddresses :=
  step_spawn_child_warm hstep hent (path.warm ha)

/-! ### The manager -/

/-- **The manager is warm where its `unlock` frame starts**: the position manager's `CALL` of
`unlock` (`unlockChild`) warms its callee in its checkpoint, and entering the child keeps it. -/
theorem Lp.manager_warm_at_unlock_entry {ctx : CallContext} {W : World} {s : Frame.State}
    {G : Nat} {d : U256} {acc : Nat} {cr : Frame.Running}
    (hent : enter (unlockChild ctx W s G d acc) = .run cr) :
    manager ∈ cr.state.accessedAddresses := by
  rw [Frame.enter_run_accessedAddresses hent, ← managerWord_toAddress]
  exact callCheckpoint_callee_warm

/-- **The manager is warm where the position manager's `unlockCallback` frame starts**: warm
where its `unlock` frame `cr` starts (`Lp.manager_warm_at_unlock_entry`), kept along the frame's
stretch `path` to the `CALL` of the callback, and handed to the child the `CALL` enters. -/
theorem Lp.manager_warm_at_callback_entry {ctx : CallContext} {W : World} {s : Frame.State}
    {G : Nat} {d : U256} {acc : Nat} {cr q cr' : Frame.Running} {child : Frame} {p : Pending}
    {pc : Nat} (hent : enter (unlockChild ctx W s G d acc) = .run cr)
    (path : Frame.Run.Prefix cr q) (hstep : step q = .ok (.spawn child p pc))
    (hent' : enter child = .run cr') :
    manager ∈ cr'.state.accessedAddresses :=
  warm_at_child_entry path hstep hent' (Lp.manager_warm_at_unlock_entry hent)

/-- The manager's warmth at the callback's entry in the form `to_modify_call_paid_warm` takes. -/
theorem Lp.managerWord_warm_at_callback_entry {ctx : CallContext} {W : World} {s : Frame.State}
    {G : Nat} {d : U256} {acc : Nat} {cr q cr' : Frame.Running} {child : Frame} {p : Pending}
    {pc : Nat} (hent : enter (unlockChild ctx W s G d acc) = .run cr)
    (path : Frame.Run.Prefix cr q) (hstep : step q = .ok (.spawn child p pc))
    (hent' : enter child = .run cr') :
    managerWord.toAddress ∈ cr'.state.accessedAddresses := by
  rw [managerWord_toAddress]
  exact Lp.manager_warm_at_callback_entry hent path hstep hent'

end Blanc.V4
