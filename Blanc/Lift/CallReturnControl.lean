import Blanc.Lift.Sound

/-!
# Non-vacuity control: a call-and-return certificate with one message node

The rebased checker accepts a real 23-byte runtime that makes one `STATICCALL`, then calls an
internal function and returns from it; the same certificate with a wrong pending-return count
(the callee's `rets`) is refused; and the lifting theorem instantiates on it with the call
premise discharged by Jaune (`messageStackLaw_staticcall`), located and plain.

```
 0  PUSH1 0 ×6       the six STATICCALL operands
12  STATICCALL       the message node
13  POP
14  PUSH1 0x13       return tag (pc 19)
16  PUSH1 0x15       callee entry (pc 21)
18  JUMP             callNext 1
19  JUMPDEST         continuation
20  STOP
21  JUMPDEST         callee: entry 1, frame [ret], returns 0 words
22  JUMP             ret
```

Trimmed when the first registered certificate in the tree has a `callNext` node and a message
node and is checked by its own module: that check is then the positive evidence, and the
lift-certificate gate's own mutants the refusal.
-/

namespace Blanc.Lift.CallReturnControl

open Jaune Blanc.Lift

def code : ByteArray := ⟨#[
  0x60, 0x00, 0x60, 0x00, 0x60, 0x00, 0x60, 0x00, 0x60, 0x00, 0x60, 0x00,
  0xfa, 0x50, 0x60, 0x13, 0x60, 0x15, 0x56, 0x5b, 0x00, 0x5b, 0x56]⟩

def main : SFunc :=
  .next (.push [0x00] (by decide)) <| .next (.push [0x00] (by decide)) <|
  .next (.push [0x00] (by decide)) <| .next (.push [0x00] (by decide)) <|
  .next (.push [0x00] (by decide)) <| .next (.push [0x00] (by decide)) <|
  .next (.message .staticcall) <| .next (.plain .pop) <|
  .next (.push [0x13] (by decide)) <| .next (.push [0x15] (by decide)) <|
  .callNext 1 (.dest (.last .stop))

def callee : SFunc := .dest .ret

/-- The certificate: the callee returns no word. -/
def cert : Cert := [(⟨0, [], 0⟩, main), (⟨21, [.ret], 0⟩, callee)]

/-- The same certificate with a wrong pending-return count. -/
def wrongRets : Cert := [(⟨0, [], 0⟩, main), (⟨21, [.ret], 1⟩, callee)]

theorem cert_check : Cert.check code cert = true := by decide +kernel

theorem wrongRets_refused : Cert.check code wrongRets = false := by decide +kernel

/-- The certificate has a message node: the call premise is not vacuous here. -/
theorem cert_hasMessage : cert.prog.all treeNoMessage = false := by decide +kernel

/-- Its only message operation is `STATICCALL`, so Jaune discharges the call premise on every
fork. -/
theorem cert_law (rules : ForkRules) : ProgMessageLaw rules cert.prog :=
  ProgMessageLaw.of_ops (ops := [.staticcall]) (by decide +kernel)
    fun x hx => (List.mem_singleton.mp hx) ▸ messageStackLaw_staticcall rules

/-- The lifting theorem instantiates with no premise beyond the run, every lifted step located. -/
theorem lift {r : Frame.Running} {ex : Frame.Exit} (hcode : r.context.code = code)
    (hpc : r.pc = 0) (hstops : Stops ex) (t : Frame.Run r (.exit (.ok ex))) :
    SProg.RunP (StepIn ⟨r, .ok ex, t⟩) cert.prog r.context r.state ex :=
  lift_sound_located cert_check (cert_law _) hcode hpc hstops t

end Blanc.Lift.CallReturnControl
