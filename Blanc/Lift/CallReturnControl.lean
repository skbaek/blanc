import Blanc.Lift.Sound

/-!
# Non-vacuity control: a call-and-return certificate with two message nodes

The rebased checker accepts a real 39-byte runtime that makes one `STATICCALL` and one `CALL`,
then calls an internal function and returns from it; the same certificate with a wrong
pending-return count (the callee's `rets`) is refused; and the lifting theorem instantiates on it
with the call premise discharged by Jaune (`ProgMessageLaw.of_call_staticcall`, from
`messageStackLaw_call` and `messageStackLaw_staticcall`), located and plain.

```
 0  PUSH1 0 ×6       the six STATICCALL operands
12  STATICCALL       the first message node
13  POP
14  PUSH1 0 ×7       the seven CALL operands
28  CALL             the second message node
29  POP
30  PUSH1 0x23       return tag (pc 35)
32  PUSH1 0x25       callee entry (pc 37)
34  JUMP             callNext 1
35  JUMPDEST         continuation
36  STOP
37  JUMPDEST         callee: entry 1, frame [ret], returns 0 words
38  JUMP             ret
```

Trimmed when the first registered certificate in the tree has a `callNext` node and both
message nodes and is checked by its own module: that check is then the positive evidence, and
the lift-certificate gate's own mutants the refusal.
-/

namespace Blanc.Lift.CallReturnControl

open Jaune Blanc.Lift

def code : ByteArray := ⟨#[
  0x60, 0x00, 0x60, 0x00, 0x60, 0x00, 0x60, 0x00, 0x60, 0x00, 0x60, 0x00,
  0xfa, 0x50,
  0x60, 0x00, 0x60, 0x00, 0x60, 0x00, 0x60, 0x00, 0x60, 0x00, 0x60, 0x00, 0x60, 0x00,
  0xf1, 0x50,
  0x60, 0x23, 0x60, 0x25, 0x56, 0x5b, 0x00, 0x5b, 0x56]⟩

def main : SFunc :=
  .next (.push [0x00] (by decide)) <| .next (.push [0x00] (by decide)) <|
  .next (.push [0x00] (by decide)) <| .next (.push [0x00] (by decide)) <|
  .next (.push [0x00] (by decide)) <| .next (.push [0x00] (by decide)) <|
  .next (.message .staticcall) <| .next (.plain .pop) <|
  .next (.push [0x00] (by decide)) <| .next (.push [0x00] (by decide)) <|
  .next (.push [0x00] (by decide)) <| .next (.push [0x00] (by decide)) <|
  .next (.push [0x00] (by decide)) <| .next (.push [0x00] (by decide)) <|
  .next (.push [0x00] (by decide)) <|
  .next (.message .call) <| .next (.plain .pop) <|
  .next (.push [0x23] (by decide)) <| .next (.push [0x25] (by decide)) <|
  .callNext 1 (.dest (.last .stop))

def callee : SFunc := .dest .ret

/-- The certificate: the callee returns no word. -/
def cert : Cert := [(⟨0, [], 0⟩, main), (⟨37, [.ret], 0⟩, callee)]

/-- The same certificate with a wrong pending-return count. -/
def wrongRets : Cert := [(⟨0, [], 0⟩, main), (⟨37, [.ret], 1⟩, callee)]

theorem cert_check : Cert.check code cert = true := by decide +kernel

theorem wrongRets_refused : Cert.check code wrongRets = false := by decide +kernel

/-- The certificate's message operations are exactly `STATICCALL` then `CALL`: the call premise
is not vacuous here, and both of Jaune's laws are used. -/
theorem cert_messages :
    cert.prog.flatMap treeMessages = [MessageOp.staticcall, MessageOp.call] := by decide +kernel

/-- Its message operations are among `CALL` and `STATICCALL`, so Jaune discharges the call
premise on every fork. -/
theorem cert_law (rules : ForkRules) : ProgMessageLaw rules cert.prog :=
  ProgMessageLaw.of_call_staticcall (by decide +kernel)

/-- The lifting theorem instantiates with no premise beyond the run, every lifted step located. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit} (hcode : r.context.code = code)
    (hpc : r.pc = 0) (hstops : Stops ex) (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) cert.prog r.context r.state ex :=
  lift_sound_located cert_check (cert_law _) hcode hpc hstops t

end Blanc.Lift.CallReturnControl
