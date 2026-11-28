import Blanc.Lift.UniswapV4.PoolManagerCreation.Check
import Blanc.Lift.Sound

/-!
# The Uniswap v4 PoolManager's creation code: lifting theorem

Instantiates `lift_sound_noMessage` on the certificate of the PoolManager's 24,226-byte creation
code (`Cert.lean`, checked by `Check.cert_check`). The certificate's entries are the constructor's
(pc `0x00` to `0xb8`): it has no message operation, so the lift holds on every fork with no
premise. The embedded runtime and the argument word are data no entry reaches.
-/

namespace Blanc.Lift.UniswapV4.PoolManagerCreation

open Jaune Blanc.Lift

/-- The constructor has no message node. -/
theorem cert_noMessage : cert.prog.all treeNoMessage = true := by
  decide +kernel

/-- Every execution of the creation code from entry `0` that stops or reverts is a synthetic run
of the certified program. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    SProg.Run cert.prog r.context r.state ex :=
  lift_sound_noMessage cert_check cert_noMessage hcode hpc hstops t

end Blanc.Lift.UniswapV4.PoolManagerCreation
