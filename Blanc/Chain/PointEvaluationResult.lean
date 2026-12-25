import Jaune

/-! # What the point-evaluation precompile accepts

The precompile at `0x0A` reads 192 bytes: a versioned hash, a point `z`, a
claimed value `y`, a commitment and a proof. `PointEvaluationAccepted` names
the inputs it accepts. `verifyKzgProof` stays opaque: nothing here speaks
about the pairing, only about when the precompile succeeds, what it returns
and what it costs. -/

namespace Blanc.Chain

open Jaune

namespace PointEvaluation

/-- Bytes 0 to 31. -/
def versionedHash (input : Bytes) : Bytes := input.take 32
/-- Bytes 32 to 63: the evaluation point, big-endian. -/
def z (input : Bytes) : Bytes := (input.drop 32).take 32
/-- Bytes 64 to 95: the claimed value, big-endian. -/
def y (input : Bytes) : Bytes := (input.drop 64).take 32
/-- Bytes 96 to 143. -/
def commitment (input : Bytes) : Bytes := (input.drop 96).take 48
/-- Bytes 144 to 191. -/
def proof (input : Bytes) : Bytes := (input.drop 144).take 48

/-- The two words every success returns: the 4096 field elements of a blob, and
the BLS12-381 scalar modulus. -/
def output : Bytes := (4096 : Nat).toU256.toBytes ++ blsModulus.toU256.toBytes

theorem output_length : output.length = 64 := by
  simp only [output, List.length_append, U256.length_toBytes]

end PointEvaluation

open PointEvaluation

/-- The point-evaluation inputs the precompile accepts: 192 bytes whose
versioned hash is the commitment's and whose proof verifies. -/
structure PointEvaluationAccepted (input : Bytes) : Prop where
  length : input.length = 192
  versionedHash : kzgCommitmentToVersionedHash (commitment input) = versionedHash input
  verified : verifyKzgProof (commitment input) (z input) (y input) (proof input) = .ok true

/-- An input laid out from its five parts is accepted when the hash is the
commitment's and the proof verifies. -/
theorem pointEvaluationAccepted_parts {hash zs ys comm prf : Bytes} (hh : hash.length = 32)
    (hz : zs.length = 32) (hy : ys.length = 32) (hc : comm.length = 48) (hp : prf.length = 48) :
    PointEvaluationAccepted (hash ++ zs ++ ys ++ comm ++ prf) ↔
      kzgCommitmentToVersionedHash comm = hash ∧ verifyKzgProof comm zs ys prf = .ok true := by
  have e0 : versionedHash (hash ++ zs ++ ys ++ comm ++ prf) = hash := by
    simp only [versionedHash, List.append_assoc]
    exact List.take_left' hh
  have cut (a b c : Bytes) {i n : Nat} (ha : a.length = i) (hb : b.length = n) :
      ((a ++ (b ++ c)).drop i).take n = b := by
    rw [List.drop_left' ha, List.take_left' hb]
  have e1 : z (hash ++ zs ++ ys ++ comm ++ prf) = zs := by
    have := cut hash zs (ys ++ comm ++ prf) hh hz
    simpa only [z, List.append_assoc] using this
  have e2 : y (hash ++ zs ++ ys ++ comm ++ prf) = ys := by
    have := cut (hash ++ zs) ys (comm ++ prf) (i := 64) (by rw [List.length_append, hh, hz]) hy
    simpa only [y, List.append_assoc] using this
  have e3 : commitment (hash ++ zs ++ ys ++ comm ++ prf) = comm := by
    have := cut (hash ++ zs ++ ys) comm prf (i := 96)
      (by rw [List.length_append, List.length_append, hh, hz, hy]) hc
    simpa only [commitment, List.append_assoc] using this
  have e4 : proof (hash ++ zs ++ ys ++ comm ++ prf) = prf := by
    have := cut (hash ++ zs ++ ys ++ comm) prf [] (i := 144)
      (by simp only [List.length_append, hh, hz, hy, hc]) hp
    simpa only [proof, List.append_assoc, List.append_nil] using this
  constructor
  · rintro ⟨_, same, verified⟩
    rw [e3, e0] at same
    rw [e3, e1, e2, e4] at verified
    exact ⟨same, verified⟩
  · rintro ⟨same, verified⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, hh, hz, hy, hc, hp]
    · rw [e3, e0, same]
    · rw [e3, e1, e2, e4, verified]

private theorem canonical_of_field {data : Bytes} {v : Nat} (h : bytesToBlsField data = .ok v) :
    data.length = 32 ∧ Bytes.toNat data < blsModulus ∧ v = Bytes.toNat data := by
  unfold bytesToBlsField at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals cases h
  exact ⟨not_not.mp ‹_›, Nat.lt_of_not_ge ‹_›, rfl⟩

/-- The point and the value of an accepted input are canonical field elements. -/
theorem PointEvaluationAccepted.canonical {input : Bytes} (accepted : PointEvaluationAccepted input) :
    Bytes.toNat (z input) < blsModulus ∧ Bytes.toNat (y input) < blsModulus := by
  have h := accepted.verified
  unfold verifyKzgProof at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨_, hz, h⟩ := Except.bind_eq_ok h
  obtain ⟨_, hy, _⟩ := Except.bind_eq_ok h
  exact ⟨(canonical_of_field hz).2.1, (canonical_of_field hy).2.1⟩

/-- An accepted input succeeds when 50,000 gas is there. -/
theorem pointEvaluation_accepted {input : PrecompileInput} (gas : 50000 ≤ input.gasLeft)
    (accepted : PointEvaluationAccepted input.calldata) :
    Precompile.pointEvaluation input = .ok 50000 output := by
  obtain ⟨length, same, verified⟩ := accepted
  unfold commitment versionedHash at same
  unfold commitment z y proof at verified
  unfold Precompile.pointEvaluation Precompile.chargeGas
  dsimp only
  rw [show pointEvaluationPrecompileGas = 50000 from rfl, ite_eq_right (not_not.mpr length), ite_eq_left gas, ite_eq_right (not_not.mpr same), verified]
  rfl

/-- Any other input, or too little gas, is an exceptional halt. -/
theorem pointEvaluation_rejected {input : PrecompileInput}
    (rejected : ¬ (50000 ≤ input.gasLeft ∧ PointEvaluationAccepted input.calldata)) :
    ∃ reason cost, Precompile.pointEvaluation input = .error (.halt reason) cost := by
  cases result : Precompile.pointEvaluation input with
  | ok cost out =>
    refine (rejected ?_).elim
    unfold Precompile.pointEvaluation Precompile.chargeGas at result
    dsimp only at result
    repeat' split at result
    all_goals cases result
    exact ⟨‹_›, not_not.mp ‹_›, not_not.mp ‹_›, ‹_›⟩
  | error reason cost =>
    unfold Precompile.pointEvaluation Precompile.chargeGas at result
    dsimp only at result
    repeat' split at result
    all_goals cases result
    all_goals exact ⟨_, _, rfl⟩

/-- The precompile succeeds exactly on the accepted inputs with 50,000 gas, and
then charges 50,000 and returns the two constants. -/
theorem pointEvaluation_ok_iff {input : PrecompileInput} {cost : Nat} {out : Bytes} :
    Precompile.pointEvaluation input = .ok cost out ↔
      (50000 ≤ input.gasLeft ∧ PointEvaluationAccepted input.calldata) ∧
        cost = 50000 ∧ out = output := by
  constructor
  · intro success
    have met : 50000 ≤ input.gasLeft ∧ PointEvaluationAccepted input.calldata := by
      by_contra unmet
      obtain ⟨_, _, failed⟩ := pointEvaluation_rejected unmet
      rw [success] at failed
      cases failed
    rw [pointEvaluation_accepted met.1 met.2] at success
    cases success
    exact ⟨met, rfl, rfl⟩
  · rintro ⟨⟨gas, accepted⟩, rfl, rfl⟩
    exact pointEvaluation_accepted gas accepted

end Blanc.Chain
