import Blanc.Lift.UniswapV4.PoolManager.Check
import Blanc.Lift.Sound

/-!
# Deployed Uniswap v4 PoolManager lifting theorem

Instantiates `lift_sound_located` on the registered certificate for the deployed mainnet
Uniswap v4 `PoolManager` runtime (`0x000000000004444c5dc75cB358380D2e3dE08A90`, block
`26,507,640`). Its message operations are `CALL` and `STATICCALL` only, both discharged by
Jaune (`ProgMessageLaw.of_call_staticcall`), so every lifted step is located in the frame run
with no unproved call hypothesis.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- Every message node in the PoolManager certificate is `CALL` or `STATICCALL`. -/
theorem cert_messages :
    (cert.prog.flatMap treeMessages).all
      (fun x => decide (x ∈ [MessageOp.call, .staticcall])) = true := by
  decide +kernel

/-- Jaune discharges the call premise on every fork (`messageStackLaw_call`,
`messageStackLaw_staticcall`). -/
theorem cert_law (rules : ForkRules) : ProgMessageLaw rules cert.prog :=
  ProgMessageLaw.of_call_staticcall cert_messages

/-- Every execution of the deployed PoolManager runtime from entry `0` that stops or reverts
is a located synthetic run of the certified program. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) cert.prog r.context r.state ex :=
  lift_sound_located cert_check (cert_law _) hcode hpc hstops t

end Blanc.Lift.UniswapV4.PoolManager
