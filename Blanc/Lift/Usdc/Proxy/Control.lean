import Blanc.Lift.Usdc.Proxy.CheckTrie

/-! Control: the proxy certificate with its DELEGATECALL claimed as a CALL is rejected.

`callMutant` is the generated node `t_0682_c23` (the `Proxy._delegate` block entered at the
JUMPDEST `0x682`) with its `.message .delegatecall` at byte `1680` (`0x690`, opcode `0xf4`)
replaced by `.message .call`; `mutant` is `cert` with entry 23's tree replaced by it and nothing
else changed. `cert_check` accepts `cert`; the kernel rejects `mutant`, since the code byte is
`0xf4`, not CALL's `0xf1`. The decision reads the code through the generated trie
(`Cert.checkD_eq`, `getOpT_eq`), so it states the rejection by `Cert.check` itself. -/

namespace Blanc.Lift.Usdc.Proxy

open Jaune Blanc.Lift

/-- `t_0682_c23` with the DELEGATECALL node at byte `1680` replaced by `.message .call`. -/
def callMutant : SFunc := (.dest (.next (.plain .calldatasize) (.next (.push [0x00] (by decide)) (.next (.plain (.dup 0)) (.next (.plain .calldatacopy) (.next (.push [0x00] (by decide)) (.next (.plain (.dup 0)) (.next (.plain .calldatasize) (.next (.push [0x00] (by decide)) (.next (.plain (.dup 4)) (.next (.plain .gas) (.next (.message .call) (.next (.plain .returndatasize) (.next (.push [0x00] (by decide)) (.next (.plain (.dup 0)) (.next (.plain .returndatacopy) (.next (.plain (.dup 0)) (.next (.push [0x00] (by decide)) (.next (.plain (.dup 1)) (.next (.plain .eq) (.next (.push [0x06, 0xa3] (by decide)) (.branch t_069f_c23 t_06a3_c23))))))))))))))))))))))

/-- The proxy certificate with entry 23 (`0x682`) running `callMutant`. -/
def mutant : Cert :=
  cert.set 23 (⟨0x682, [.unk, (.const (Nat.toU256 0x211)), (.const (Nat.toU256 0x75)), .unk], 0⟩,
    callMutant)

/-- **Control**: a CALL claimed at the proxy's DELEGATECALL site fails `Cert.check`. -/
theorem cert_call_mutant_rejected : Cert.check code mutant = false := by
  rw [← Cert.checkD_eq (getOpT_eq codeTrie)]
  decide +kernel

end Blanc.Lift.Usdc.Proxy
