import Jaune

/-! # A call frame that targets a precompile finishes at entry

The frame moves no value, so its world is the checkpoint's whether the
precompile succeeds or halts. A success returns the precompile's output and
the gas it did not charge; an exceptional halt returns nothing and keeps all
the gas the frame was given. -/

namespace Blanc.Chain

open Jaune

/-- What a precompile frame reads: its calldata, its gas and its fork. -/
def precompileInputOf (m : Message) : PrecompileInput :=
  { calldata := m.context.calldata, gasLeft := m.gas, fork := m.context.block.fork }

/-- A frame entered at a precompile's address is the precompile's result, settled. -/
theorem enter_precompile {f : Frame} {a : Address} (kind : f.message.kind = .call)
    (value : f.message.context.value = 0) (code : f.message.codeAddress = some a)
    (dispatch : (!f.message.disablePrecompiles && f.message.context.block.rules.isPrecompile a) = true) :
    enter f = .done (Frame.Exit.ofPrecompileResult
      (Frame.entered f f.startState f.checkpoint.world).state
      (Precompile.run (precompileInputOf f.message) a) >>= settle f) := by
  have still : f.message.transfer f.enteredWorld = .ok f.checkpoint.world := by
    unfold Message.transfer Frame.enteredWorld
    rw [ite_eq_right fun moves => moves.2 value, kind]
  unfold enter enterWith
  dsimp only
  rw [still, code]
  dsimp only
  rw [ite_eq_left dispatch]
  rfl

/-- The output of a successful precompile frame is the precompile's own. -/
theorem enter_precompile_output {f : Frame} {a : Address} {out : Bytes} {gas : Nat}
    {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (kind : f.message.kind = .call) (value : f.message.context.value = 0)
    (code : f.message.codeAddress = some a)
    (dispatch : (!f.message.disablePrecompiles && f.message.context.block.rules.isPrecompile a) = true)
    (done : enter f = .done (.ok (.success out gas meter w sub trail))) :
    w = f.checkpoint.world ∧ ∃ cost, gas = f.message.gas - cost ∧
      Precompile.run (precompileInputOf f.message) a = .ok cost out := by
  rw [enter_precompile kind value code dispatch, Frame.Entry.done.injEq] at done
  cases result : Precompile.run (precompileInputOf f.message) a with
  | ok cost bytes =>
    rw [result] at done
    simp only [Frame.Exit.ofPrecompileResult, bind, Except.bind, settle, kind] at done
    cases done
    exact ⟨rfl, cost, rfl, rfl⟩
  | error reason cost =>
    rw [result] at done
    cases reason <;> simp only [Frame.Exit.ofPrecompileResult, bind, Except.bind, settle] at done
    all_goals cases done

/-- A success: the output, the unspent gas and the checkpoint's world. The child
logs nothing, refunds nothing and warms nothing beyond its checkpoint. -/
theorem enter_precompile_ok {f : Frame} {a : Address} {cost : Nat} {out : Bytes}
    (legacy : f.message.context.block.rules.stateGas = none)
    (kind : f.message.kind = .call) (value : f.message.context.value = 0)
    (code : f.message.codeAddress = some a)
    (dispatch : (!f.message.disablePrecompiles && f.message.context.block.rules.isPrecompile a) = true)
    (result : Precompile.run (precompileInputOf f.message) a = .ok cost out) :
    ∃ meter sub trail, enter f = .done (.ok (.success out (f.message.gas - cost) meter
        f.checkpoint.world sub trail)) ∧
      sub.logs = [] ∧ sub.refund = 0 ∧
      sub.accessedAddresses = f.checkpoint.substate.accessedAddresses ∧
      sub.accessedStorageKeys = f.checkpoint.substate.accessedStorageKeys := by
  rw [enter_precompile kind value code dispatch, result]
  simp only [Frame.Exit.ofPrecompileResult, bind, Except.bind, settle, kind]
  refine ⟨_, _, _, rfl, ?_, rfl, rfl, rfl⟩
  change f.message.transferLogs = []
  unfold Message.transferLogs
  rw [legacy]

/-- An exceptional halt: no output, and none of the frame's gas comes back. -/
theorem enter_precompile_halt {f : Frame} {a : Address} {cost : Nat} {reason : ExceptionalHalt}
    (kind : f.message.kind = .call) (value : f.message.context.value = 0)
    (code : f.message.codeAddress = some a)
    (dispatch : (!f.message.disablePrecompiles && f.message.context.block.rules.isPrecompile a) = true)
    (result : Precompile.run (precompileInputOf f.message) a = .error (.halt reason) cost) :
    ∃ meter trail, enter f = .done (.ok (.halt reason meter trail)) := by
  rw [enter_precompile kind value code dispatch, result]
  exact ⟨_, _, rfl⟩

end Blanc.Chain
