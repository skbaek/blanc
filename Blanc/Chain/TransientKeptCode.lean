import Blanc.Chain.TransientKept
import Blanc.Chain.CodeHistoryFrame

/-!
# A call keeps the code of an account that holds code

`TransientKept` asks that no frame of the call run as the account. Code needs no such premise:
no frame can change nonempty code, its own or another's (`frame_events_keep_code`). So a call
child that is not a creation at the account returns a world where the account's code is as at the
child's checkpoint, whatever ran in between.
-/

namespace Blanc.Chain

open Jaune

/-- **A call that ran code keeps nonempty code.** A child frame that is not a creation at `b`,
spawned on a world where `b` holds code, that ran and settled in success, returns a world where
`b`'s code is the same. -/
theorem call_keeps_code {b : Address} {child : Frame} {running : Frame.Running} {raw : Frame.Exit}
    {out : Bytes} {gas : Nat} {meters : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (code : (child.checkpoint.world.state.get b).code.size ≠ 0)
    (callee : child.message.kind = .call ∨ child.message.context.recipient ≠ b)
    (entered : enter child = .run running) (t : Frame.Run running (.exit (.ok raw)))
    (settled : settle child raw = .ok (.success out gas meters w sub trail)) :
    (w.state.get b).code = (child.checkpoint.world.state.get b).code := by
  have kent : AccountKept b child.checkpoint.world running.state.world :=
    (enter_keeps b child (protected_of_code code) callee).1 running entered
  have atExit : raw.state.world.state.getCode b = (child.checkpoint.world.state.get b).code :=
    (frame_events_keep_code t code kent.code [] false false [] 0).1 raw rfl
  exact ((settle_world settled).2 b callee).code.trans atExit

/-- **A call that finishes at entry keeps nonempty code.** -/
theorem callDone_keeps_code {b : Address} {child : Frame} {out : Bytes} {gas : Nat}
    {meters : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (code : (child.checkpoint.world.state.get b).code.size ≠ 0)
    (callee : child.message.kind = .call ∨ child.message.context.recipient ≠ b)
    (entered : enter child = .done (.ok (.success out gas meters w sub trail))) :
    (w.state.get b).code = (child.checkpoint.world.state.get b).code :=
  ((enter_keeps b child (protected_of_code code) callee).2 out gas meters w sub trail entered).code

end Blanc.Chain
