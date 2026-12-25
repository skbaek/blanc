import Blanc.Nitro.Osp.Terms
import Blanc.Nitro.Wavm.WitnessSize

/-!
# Gas for the verifier and its input

`honest_step_fits` puts the bound on the proof bytes of an honest party next to the gas of
`Verifier.stepGas` and to the limit of Ethereum on the gas of a transaction.
-/

namespace Blanc.Nitro

open Jaune Blanc.Chain

private theorem length_wordOf (value : Nat) : (wordOf value).length = 32 := U256.length_toBytes _

private theorem length_modulesRoot (modules : List Module) :
    (modulesRoot modules).bytes.length = 32 :=
  size_merkleRoot fun _ member => by
    obtain ⟨module, -, rfl⟩ := List.mem_map.mp member
    exact Module.size_commitment module

private theorem length_hash (machine : Machine) : machine.hash.length = 32 := by
  cases machine <;> exact Commitment.size_keccak _

/--
The input of a call that asks for one step has at most 259 bytes more than the proof.
-/
theorem length_proveOneStepInput (setting : Setting) (bridge : Address) (step : Nat)
    (before : Machine) (proof : Bytes) :
    (proveOneStepInput setting bridge step before proof).length ≤ proof.length + 259 := by
  unfold proveOneStepInput callData abiBytes
  simp only [List.length_append, List.length_take, U256.length_toBytes, length_wordOf,
    length_modulesRoot, length_hash, List.length_replicate]
  omega

/--
With a supply of at most 131,072 bytes and a blob proof of at most 192 bytes, the base charge,
40 gas per byte of verifier input and the verifier's gas budget together fit in 9,500,000 gas.
This conservative allowance is below the Osaka transaction cap. EIP-7623 sets a floor on the
total cost. It does not charge the floor in addition to execution.

This leaves the caller's execution, gas forwarding and extra calldata to be accounted for.
131,072 bytes is a sufficient bound here. Ethereum charges for the actual bytes in a transaction.
-/
theorem honest_step_fits {verifier : Verifier} {setting : Setting} {bridge : Address} {step : Nat}
    {machine : Machine} {supply : Supply} {blobProof : Bytes}
    (sizes : machine.WellFormed ∧ machine.IndicesFit) (blob : blobProof.length ≤ 192)
    (short : supply.size ≤ 131072) :
    let proof := (machine.witness step supply blobProof).bytes
    let input := proveOneStepInput setting bridge step machine proof
    21000 + 40 * input.length + verifier.stepGas proof.length ≤ 9500000 ∧ 9500000 < 2 ^ 24 := by
  refine ⟨?_, by decide⟩
  have proof := Machine.witness_length_le (step := step) (supply := supply) sizes.1 sizes.2 blob
  have input := length_proveOneStepInput setting bridge step machine
    (machine.witness step supply blobProof).bytes
  generalize (machine.witness step supply blobProof).bytes = bytes at proof input ⊢
  have most : bytes.length ≤ 140272 := by omega
  have square : bytes.length ^ 2 / 200000 ≤ 140272 ^ 2 / 200000 :=
    Nat.div_le_div_right (Nat.pow_le_pow_left most 2)
  unfold Verifier.stepGas
  cases verifier <;> dsimp only <;> omega

end Blanc.Nitro
