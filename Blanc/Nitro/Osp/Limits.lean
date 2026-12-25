import Blanc.Chain.CalldataFloor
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

/-! ## What can be sent in a transaction -/

/--
An honest read of a Keccak-256 or SHA-256 preimage includes the whole preimage in the witness.
A blob read uses the point proof instead. At the last step the witness omits the instruction.
-/
theorem preimage_length_le_witness {state : Running} {step : Nat} {module : Module}
    {kind : PreimageKind} (ordinary : kind ≠ .versionedHash) (early : step ≠ lastStep)
    (present : state.modules[state.pc.module.toNat]? = some module)
    (read : state.instruction = some (.read_preimage kind)) (content blobProof : Bytes) :
    content.length ≤
      ((Machine.running state).witness step (.preimage content) blobProof).bytes.length := by
  change content.length ≤ (Machine.witness step _ _ _).size
  cases kind with
  | versionedHash => exact absurd rfl ordinary
  | keccak256 | sha256 =>
    simp only [Machine.witness, present, read, early, ↓reduceIte, Instruction.shown,
      Commitment.size_append, Commitment.size_raw]
    omega

/--
If a transaction carries at least as many bytes as this witness, a large enough preimage rules
out the transaction even at ten gas per byte. The transaction fails validation before execution.
This does not apply to a witness constructed inside the EVM from a shorter transaction.
-/
theorem preimage_transaction_invalid {fork : Fork} {tx : Jaune.Transaction}
    (covered : fork ∈ [.osaka, .bpo1, .bpo2]) {state : Running} {step : Nat} {module : Module}
    {kind : PreimageKind} (ordinary : kind ≠ .versionedHash) (early : step ≠ lastStep)
    (present : state.modules[state.pc.module.toNat]? = some module)
    (read : state.instruction = some (.read_preimage kind)) {content blobProof : Bytes}
    (carried : ((Machine.running state).witness step (.preimage content) blobProof).bytes.length ≤
      tx.data.length)
    (large : 2 ^ 24 < 21000 + 10 * content.length) (sender : Address) :
    ∃ reason, validateTransaction fork.ruleSet tx sender = .error reason := by
  have bytes := preimage_length_le_witness ordinary early present read content blobProof
  have floor := (calldata_floor_bounds covered tx sender).1
  exact validateTransaction_error_of_over_cap covered (.inr (by omega))

/--
An EIP-1559 transaction with an empty access list has room for an honest call and a caller
allowance if the caller budgets separately for its extra data and gas. The initial execution
gas covers both allowances. This checks Jaune's transaction gas, nonce and initcode conditions.
It does not check signatures, balances, fees or the block. The caller still has to reach the
verifier and forward enough gas, allowing for the EIP-150 forwarding limit.
-/
theorem honest_step_transaction_budget {fork : Fork} {tx : Jaune.Transaction}
    (covered : fork ∈ [.osaka, .bpo1, .bpo2]) {chain : UInt64} {priority fee : Nat}
    {recipient : Address} (call : tx.type = .eip1559 chain priority fee (some recipient) [])
    (nonce : tx.nonce ≠ UInt64.max) (cap : tx.gasLimit ≤ 2 ^ 24)
    (verifier : Verifier) {setting : Setting} {bridge : Address} {step : Nat}
    {machine : Machine} {supply : Supply} {blobProof : Bytes}
    (sizes : machine.WellFormed ∧ machine.IndicesFit) (blob : blobProof.length ≤ 192)
    (short : supply.size ≤ 131072) {extra caller : Nat}
    (data : tx.data.length ≤ (proveOneStepInput setting bridge step machine
      (machine.witness step supply blobProof).bytes).length + extra)
    (budget : 9500000 + 40 * extra + caller ≤ tx.gasLimit) (sender : Address) :
    validateTransaction fork.ruleSet tx sender =
      .ok (Transaction.intrinsicGas fork.ruleSet tx sender) ∧
    verifier.stepGas (machine.witness step supply blobProof).bytes.length + caller ≤
      (allocateEvmGas fork.ruleSet tx.gasLimit
        (Transaction.intrinsicGas fork.ruleSet tx sender).1).executionGas := by
  have fits := (honest_step_fits (verifier := verifier) (setting := setting) (bridge := bridge)
    (step := step) sizes blob short).1
  apply validateTransaction_of_call_budget covered call nonce cap _ sender
  omega

end Blanc.Nitro
