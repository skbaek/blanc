import Blanc.Lift.AlmProxy.CheckTrie

/-! Control: the `ALMProxy` certificate with its DELEGATECALL claimed as a CALL is rejected.

`callMutantInner` is the generated node `t_04f5_c28` (the `doDelegateCall` forward, after the copy
of its data) with its `.message .delegatecall` at byte `1281` (`0x501`, opcode `0xf4`) replaced by
`.message .call`; `callMutant` is the generated `t_04d8_c28` calling it instead; `mutant` is `cert`
with entry 28's tree replaced by `callMutant` and nothing else changed. `cert_check` accepts
`cert`; the kernel rejects `mutant`, since the code byte is `0xf4`, not CALL's `0xf1`. The decision
reads the code through the generated trie (`Cert.checkD_eq`, `getOpT_eq`), so it states the
rejection by `Cert.check` itself. -/

namespace Blanc.Lift.AlmProxy

open Jaune Blanc.Lift

/-- `t_04f5_c28` with the DELEGATECALL node at byte `1281` replaced by `.message .call`. -/
def callMutantInner : SFunc := (.dest (.next (.push [0x00] (by decide)) (.next (.push [0x40] (by decide)) (.next (.plain .mload) (.next (.plain (.dup 0)) (.next (.plain (.dup 3)) (.next (.plain .sub) (.next (.plain (.dup 1)) (.next (.plain (.dup 5)) (.next (.plain .gas) (.next (.message .call) (.next (.plain (.swap 1)) (.next (.plain .pop) (.next (.plain .pop) (.next (.plain .returndatasize) (.next (.plain (.dup 0)) (.next (.push [0x00] (by decide)) (.next (.plain (.dup 1)) (.next (.plain .eq) (.next (.push [0x05, 0x30] (by decide)) (.branch t_050f_c28 t_0530_c28)))))))))))))))))))))

/-- `t_04d8_c28` calling `callMutantInner`. -/
def callMutant : SFunc := (.dest (.next (.push [0x60] (by decide)) (.next (.push [0x00] (by decide)) (.next (.plain (.dup 0)) (.next (.plain (.dup 4)) (.next (.push [0x01] (by decide)) (.next (.push [0x01] (by decide)) (.next (.push [0xa0] (by decide)) (.next (.plain .shl) (.next (.plain .sub) (.next (.plain .and) (.next (.plain (.dup 4)) (.next (.push [0x40] (by decide)) (.next (.plain .mload) (.next (.push [0x04, 0xf5] (by decide)) (.next (.plain (.swap 1)) (.next (.plain (.swap 0)) (.next (.push [0x08, 0xd3] (by decide)) (.callNext 40 callMutantInner)))))))))))))))))))

/-- The certificate with entry 28 (`0x4d8`) running `callMutant`. -/
def mutant : Cert :=
  cert.set 28 (⟨0x4d8, [.unk, .unk, .ret], 1⟩, callMutant)

/-- **Control**: a CALL claimed at the proxy's DELEGATECALL site fails `Cert.check`. -/
theorem cert_call_mutant_rejected : Cert.check code mutant = false := by
  rw [← Cert.checkD_eq (getOpT_eq codeTrie)]
  decide +kernel

end Blanc.Lift.AlmProxy
