import Blanc.Chain.WordBytes

/-! # What the MODEXP precompile returns on three words

The input is `abi.encode(32, 32, 32, b, e, m)`: three length headers, then the
base, the exponent and the modulus, one word each. The output is one word. The
price depends only on the exponent and on the fork's schedule: EIP-2565 through
Prague, EIP-7883 with EIP-7823's length bound from Osaka on. -/

namespace Blanc.Chain

open Jaune

/-- `abi.encode(32, 32, 32, b, e, m)`. -/
def modexpInput (b e m : U256) : Bytes :=
  (32 : U256).toBytes ++ (32 : U256).toBytes ++ (32 : U256).toBytes ++
    b.toBytes ++ e.toBytes ++ m.toBytes

/-- The word MODEXP returns: `b ^ e % m`, and zero when `m` is zero. -/
def modexpWord (b e m : U256) : U256 := (Jaune.Nat.powMod b.toNat e.toNat m.toNat).toU256

theorem modexpInput_length (b e m : U256) : (modexpInput b e m).length = 192 := by
  simp only [modexpInput, List.length_append, U256.length_toBytes]

/-- A modulus above one gives the ordinary modular power. -/
theorem modexpWord_toNat {b e m : U256} (large : 1 < m.toNat) :
    (modexpWord b e m).toNat = b.toNat ^ e.toNat % m.toNat := by
  rw [modexpWord, Jaune.Nat.powMod_eq, ite_eq_right (by omega), U256.toNat_toU256_of_lt]
  exact Nat.lt_trans (Nat.mod_lt _ (by omega)) (U256.toNat_lt m)

/-- The moduli zero and one both give zero. -/
theorem modexpWord_eq_zero {b e m : U256} (small : m.toNat ≤ 1) : modexpWord b e m = 0 := by
  rw [modexpWord, Jaune.Nat.powMod_eq, ite_eq_left small]
  rfl

/-- The price of a three-word call with exponent `e` under a fork's rules. -/
def modexpWordCost (rules : ForkRules) (e : Nat) : Nat :=
  modexpGasCost rules.modexpComplexity rules.modexp 32 32 32 e

/-- The precompile's whole result on three words, under every fork. A modulus
of zero is not a failure: it returns 32 zero bytes. -/
theorem modexp_words {input : PrecompileInput} {b e m : U256}
    (data : input.calldata = modexpInput b e m) :
    Precompile.modexp input =
      if modexpWordCost input.rules e.toNat ≤ input.gasLeft then
        .ok (modexpWordCost input.rules e.toNat) (modexpWord b e m).toBytes
      else .error (.halt (.outOfGas .none)) 0 := by
  have l (x : U256) : x.toBytes.length = 32 := U256.length_toBytes x
  have t : (32 : U256).toNat = 32 := rfl
  have h0 : Bytes.sliceToNat input.calldata 0 32 = 32 := by
    have := sliceToNat_word [] ((32 : U256).toBytes ++ (32 : U256).toBytes ++ b.toBytes ++ e.toBytes ++
      m.toBytes) 32 (start := 0) rfl
    rw [data, modexpInput]
    simpa only [List.append_assoc, List.nil_append, t] using this
  have h1 : Bytes.sliceToNat input.calldata 32 32 = 32 := by
    have := sliceToNat_word (32 : U256).toBytes ((32 : U256).toBytes ++ b.toBytes ++ e.toBytes ++
      m.toBytes) 32 (start := 32) (l _)
    rw [data, modexpInput]
    simpa only [List.append_assoc, t] using this
  have h2 : Bytes.sliceToNat input.calldata 64 32 = 32 := by
    have := sliceToNat_word ((32 : U256).toBytes ++ (32 : U256).toBytes) (b.toBytes ++ e.toBytes ++
      m.toBytes) 32 (start := 64) (by rw [List.length_append, l])
    rw [data, modexpInput]
    simpa only [List.append_assoc, t] using this
  have h3 : Bytes.sliceToNat input.calldata 96 32 = b.toNat := by
    have := sliceToNat_word ((32 : U256).toBytes ++ (32 : U256).toBytes ++ (32 : U256).toBytes)
      (e.toBytes ++ m.toBytes) b (start := 96) (by rw [List.length_append, List.length_append, l])
    rw [data, modexpInput]
    simpa only [List.append_assoc] using this
  have h4 : Bytes.sliceToNat input.calldata 128 32 = e.toNat := by
    have := sliceToNat_word ((32 : U256).toBytes ++ (32 : U256).toBytes ++ (32 : U256).toBytes ++
      b.toBytes) m.toBytes e (start := 128)
      (by simp only [List.length_append, U256.length_toBytes])
    rw [data, modexpInput]
    simpa only [List.append_assoc] using this
  have h5 : Bytes.sliceToNat input.calldata 160 32 = m.toNat := by
    have := sliceToNat_word ((32 : U256).toBytes ++ (32 : U256).toBytes ++ (32 : U256).toBytes ++
      b.toBytes ++ e.toBytes) [] m (start := 160)
      (by simp only [List.length_append, U256.length_toBytes])
    rw [data, modexpInput]
    simpa only [List.append_assoc, List.append_nil] using this
  have bounded : modexpLengthsInBounds input.rules.modexp 32 32 32 = true := by
    unfold PrecompileInput.rules
    cases input.fork <;> decide
  have output : (if m.toNat = 0 then List.replicate 32 (0 : UInt8)
      else (Jaune.Nat.toBytes (Jaune.Nat.powMod b.toNat e.toNat m.toNat)).pack 32) = (modexpWord b e m).toBytes := by
    split
    · rw [modexpWord_eq_zero (by omega)]
      rfl
    · rw [modexpWord, pack_toBytes_word]
      rw [Jaune.Nat.powMod_eq]
      split
      · exact Nat.two_pow_pos 256
      · exact Nat.lt_trans (Nat.mod_lt _ (by omega)) (U256.toNat_lt m)
  unfold Precompile.modexp
  simp only [h0, h1, h2, Nat.min_self, Nat.reduceAdd, h3, h4, h5, bounded, not_true_eq_false,
    OfNat.ofNat_ne_zero, and_self, ite_false, output]
  rfl

/-- A three-word call that succeeds returned the word and charged the price. -/
theorem modexp_words_ok {input : PrecompileInput} {b e m : U256} {cost : Nat} {out : Bytes}
    (data : input.calldata = modexpInput b e m) (success : Precompile.modexp input = .ok cost out) :
    cost = modexpWordCost input.rules e.toNat ∧ cost ≤ input.gasLeft ∧
      out = (modexpWord b e m).toBytes := by
  rw [modexp_words data] at success
  split at success
  · cases success
    exact ⟨rfl, ‹_›, rfl⟩
  · cases success

/-! ### The price -/

private theorem iterations_word (rules : ModexpRules) (e : Nat) :
    modexpIterations rules 32 e = max (Nat.log2 e) 1 := by
  unfold modexpIterations
  dsimp only
  rw [ite_eq_left (Nat.le_refl 32)]
  split
  · subst e
    rfl
  · rfl

/-- Cancun and Prague (EIP-2565): a sixteenth-word multiplication per exponent
bit, divided by three, at least 200. -/
theorem modexpWordCost_eip2565 {f : Fork} (fork : f ∈ [Fork.cancun, .prague]) (e : Nat) :
    modexpWordCost (Fork.ruleSet f) e = max 200 (16 * max (Nat.log2 e) 1 / 3) := by
  have rules : ∀ f ∈ [Fork.cancun, .prague], (Fork.ruleSet f).modexpComplexity = .eip2565 ∧
      (Fork.ruleSet f).modexp = pragueModexpRules := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl <;> exact ⟨rfl, rfl⟩
  unfold modexpWordCost modexpGasCost
  rw [(rules f fork).1, (rules f fork).2, iterations_word]
  rfl

/-- Osaka, BPO1 and BPO2 (EIP-7883): the same product undivided, at least 500. -/
theorem modexpWordCost_eip7883 {f : Fork} (fork : f ∈ [Fork.osaka, .bpo1, .bpo2]) (e : Nat) :
    modexpWordCost (Fork.ruleSet f) e = max 500 (16 * max (Nat.log2 e) 1) := by
  have rules : ∀ f ∈ [Fork.osaka, .bpo1, .bpo2], (Fork.ruleSet f).modexpComplexity = .eip2565 ∧
      (Fork.ruleSet f).modexp = osakaModexpRules := by
    intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  unfold modexpWordCost modexpGasCost
  rw [(rules f fork).1, (rules f fork).2, iterations_word,
    ← Nat.div_one (16 * max (Nat.log2 e) 1)]
  rfl

private theorem log2_le {e k : Nat} (h : e < 2 ^ (k + 1)) : Nat.log2 e ≤ k := by
  by_cases zero : e = 0
  · subst e
    exact Nat.zero_le _
  · exact Nat.le_of_lt_succ ((Nat.log2_lt zero).mpr h)

/-- Any exponent word costs at most 1360 through Prague and 4080 from Osaka. -/
theorem modexpWordCost_le (e : U256) :
    (∀ f ∈ [Fork.cancun, .prague], modexpWordCost (Fork.ruleSet f) e.toNat ≤ 1360) ∧
      ∀ f ∈ [Fork.osaka, .bpo1, .bpo2], modexpWordCost (Fork.ruleSet f) e.toNat ≤ 4080 := by
  have bits := log2_le (k := 255) (U256.toNat_lt e)
  constructor
  · intro f hf
    rw [modexpWordCost_eip2565 hf]
    omega
  · intro f hf
    rw [modexpWordCost_eip7883 hf]
    omega

/-- An exponent below `2 ^ 32` costs the floor: 200 through Prague, 500 from Osaka. -/
theorem modexpWordCost_small {e : Nat} (small : e < 2 ^ 32) :
    (∀ f ∈ [Fork.cancun, .prague], modexpWordCost (Fork.ruleSet f) e = 200) ∧
      ∀ f ∈ [Fork.osaka, .bpo1, .bpo2], modexpWordCost (Fork.ruleSet f) e = 500 := by
  have bits := log2_le (k := 31) small
  constructor
  · intro f hf
    rw [modexpWordCost_eip2565 hf]
    omega
  · intro f hf
    rw [modexpWordCost_eip7883 hf]
    omega

end Blanc.Chain
