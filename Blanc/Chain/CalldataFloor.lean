import Jaune.Transaction.Parts

/-!
# Calldata limits for transactions from Osaka through BPO2

The EIP-7623 calldata floor charges at least ten gas per byte on top of the base cost.
Jaune checks this floor and intrinsic gas against the transaction gas limit and applies
the EIP-7825 cap to that limit before any call runs.
-/

namespace Blanc.Chain

open Jaune

variable {fork : Fork} {tx : Jaune.Transaction} {sender : Address}

private theorem capped_rules (covered : fork ∈ [.osaka, .bpo1, .bpo2]) :
    fork.ruleSet.stateGas = none ∧ fork.ruleSet.tx.maxGas = some (2 ^ 24) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at covered
  rcases covered with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩

private theorem byte_charge_bounds (bytes : Bytes) (start zeroCost nonzeroCost : Nat)
    (le : zeroCost ≤ nonzeroCost) :
    let total := bytes.foldl (fun n b => n + if b = 0 then zeroCost else nonzeroCost) start
    start + zeroCost * bytes.length ≤ total ∧ total ≤ start + nonzeroCost * bytes.length := by
  induction bytes generalizing start with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons byte rest ih =>
    dsimp only [List.length_cons, List.foldl_cons]
    have next := ih (start + if byte = 0 then zeroCost else nonzeroCost)
    dsimp only at next
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_one]
    by_cases zero : byte = 0 <;> simp only [zero, ↓reduceIte] at next ⊢ <;> omega

/-- Both gas checks, plus the two remaining conditions that Jaune checks in this phase.
Signature, fee and block checks belong to other phases of transaction admission. -/
theorem validateTransaction_capped_iff (covered : fork ∈ [.osaka, .bpo1, .bpo2])
    {costs : Nat × Nat} :
    validateTransaction fork.ruleSet tx sender = .ok costs ↔
      costs = Transaction.intrinsicGas fork.ruleSet tx sender ∧
      max costs.1 costs.2 ≤ tx.gasLimit ∧ tx.gasLimit ≤ 2 ^ 24 ∧
      checkInitcodeLimit fork.ruleSet tx.type.to? tx.data.length = .ok () ∧
      tx.nonce ≠ UInt64.max := by
  obtain ⟨noState, cap⟩ := capped_rules covered
  unfold validateTransaction
  rw [noState]
  generalize Transaction.intrinsicGas fork.ruleSet tx sender = pair
  obtain ⟨intrinsic, floor⟩ := pair
  simp only [cap, checkTransactionGasCap, checkTransactionGasLimit]
  constructor
  · intro ran
    split at ran
    · cases ran
    rename_i enough
    obtain ⟨_, init, ran⟩ := Except.bind_eq_ok ran
    split at ran
    · cases ran
    rename_i limit
    simp only [bind, Except.bind] at ran
    split at ran
    · cases ran
    rename_i nonce
    cases ran
    exact ⟨rfl, Nat.not_lt.mp enough, Nat.not_lt.mp limit, init, nonce⟩
  · rintro ⟨rfl, enough, limit, init, nonce⟩
    simp only [gt_iff_lt, Nat.not_lt.mpr enough, Nat.not_lt.mpr limit, init, nonce, ↓reduceIte]
    rfl

/-- Each byte contributes between one and four tokens, at ten gas per token. -/
theorem calldata_floor_bounds (covered : fork ∈ [.osaka, .bpo1, .bpo2])
    (tx : Jaune.Transaction) (sender : Address) :
    21000 + 10 * tx.data.length ≤ (Transaction.intrinsicGas fork.ruleSet tx sender).2 ∧
    (Transaction.intrinsicGas fork.ruleSet tx sender).2 ≤ 21000 + 40 * tx.data.length := by
  have bounds := byte_charge_bounds tx.data 0 1 4 (by decide)
  dsimp only at bounds
  have price : (Transaction.intrinsicGas fork.ruleSet tx sender).2 =
      tx.data.foldl (fun n b => n + if b = 0 then 1 else 4) 0 * 10 + 21000 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at covered
    rcases covered with rfl | rfl | rfl <;> rfl
  rw [price]
  omega

/-- The invalid transaction can fail an earlier check, so the reason is left open. -/
theorem validateTransaction_error_of_over_cap (covered : fork ∈ [.osaka, .bpo1, .bpo2])
    (over : 2 ^ 24 < tx.gasLimit ∨
      2 ^ 24 < (Transaction.intrinsicGas fork.ruleSet tx sender).2) :
    ∃ reason, validateTransaction fork.ruleSet tx sender = .error reason := by
  cases ran : validateTransaction fork.ruleSet tx sender with
  | error reason => exact ⟨reason, rfl⟩
  | ok costs =>
    obtain ⟨rfl, enough, cap, -⟩ := (validateTransaction_capped_iff covered).mp ran
    omega

/-- At least 2 MiB of transaction calldata exceeds the cap even if every byte is zero. -/
theorem validateTransaction_error_of_two_mib (covered : fork ∈ [.osaka, .bpo1, .bpo2])
    (large : 2 * 1024 * 1024 ≤ tx.data.length) (sender : Address) :
    ∃ reason, validateTransaction fork.ruleSet tx sender = .error reason := by
  apply validateTransaction_error_of_over_cap covered
  have floor := (calldata_floor_bounds covered tx sender).1
  exact .inr (by omega)

/-- A sufficient gas budget for an EIP-1559 call with no access list. The execution grant
is for the top frame, before any nested call. -/
theorem validateTransaction_of_call_budget (covered : fork ∈ [.osaka, .bpo1, .bpo2])
    {chain : UInt64} {priority fee budget : Nat} {recipient : Address}
    (call : tx.type = .eip1559 chain priority fee (some recipient) [])
    (nonce : tx.nonce ≠ UInt64.max) (cap : tx.gasLimit ≤ 2 ^ 24)
    (enough : 21000 + 40 * tx.data.length + budget ≤ tx.gasLimit) (sender : Address) :
    validateTransaction fork.ruleSet tx sender =
      .ok (Transaction.intrinsicGas fork.ruleSet tx sender) ∧
    budget ≤ (allocateEvmGas fork.ruleSet tx.gasLimit
      (Transaction.intrinsicGas fork.ruleSet tx sender).1).executionGas := by
  have floor := (calldata_floor_bounds covered tx sender).2
  have intrinsic : (Transaction.intrinsicGas fork.ruleSet tx sender).1 ≤
      21000 + 16 * tx.data.length := by
    have prices : (Transaction.intrinsicGas fork.ruleSet tx sender).1 =
        21000 + tx.data.foldl (fun n b => n + if b = 0 then 4 else 16) 0 := by
      unfold Transaction.intrinsicGas
      rw [call]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at covered
      rcases covered with rfl | rfl | rfl <;> rfl
    rw [prices]
    have := (byte_charge_bounds tx.data 0 4 16 (by decide)).2
    omega
  constructor
  · refine (validateTransaction_capped_iff covered).mpr ⟨rfl, by omega, cap, ?_, nonce⟩
    rw [call]
    unfold checkInitcodeLimit checkInitcodeSize
    split <;> rfl
  · unfold allocateEvmGas
    rw [(capped_rules covered).1]
    dsimp only
    omega

end Blanc.Chain
