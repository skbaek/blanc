import Blanc.Nitro.Osp.Headline

/-!
# The commitment of a machine that starts a program

`getStartMachineHash` is the third function that both verifiers have. Arbitrum's challenge manager
does not call it, so its theorem is not a headline. It says that the machine from which
`Machine.next` starts a program again is the one that the verifiers mean by a start.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain Blanc.Chain.CallView

/--
The input of `getStartMachineHash`: the commitment to a global state, and the root of the modules.
-/
def getStartMachineHashInput (setting : Setting) (globalState : GlobalState) : Bytes :=
  callData "getStartMachineHash(bytes32,bytes32)"
    (globalState.commitment.bytes ++ (modulesRoot setting.program).bytes)

/--
What `getStartMachineHash` has to satisfy: it returns nothing but the commitment of the machine that
starts the program, and with 20,000 gas it returns it.
-/
def StartHashIsRight (verifier : Verifier) : Prop :=
  ∀ (call : Jaune.Frame) (setting : Setting) (globalState : GlobalState),
    verifier.Asked call (getStartMachineHashInput setting globalState) →
      (∀ output, replyBytes? (outcome call) = some output →
        output = (setting.start globalState).hash) ∧
      (20000 ≤ call.message.gas →
        ReturnsWithin 20000 call.message (outcome call) (setting.start globalState).hash)

end Blanc.Nitro
