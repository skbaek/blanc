import Jaune

/-! # What the SHA2-256 precompile returns

The precompile at `0x02` succeeds exactly when its gas covers `60 + 12` per
input word, and its output is the FIPS 180-4 digest of the input. -/

namespace Blanc.Chain

open Jaune

/-- The precompile's price for `size` input bytes. -/
def sha256Cost (size : Nat) : Nat := 60 + 12 * ceilDiv size 32

/-- The precompile's whole result. -/
theorem sha256_result (input : PrecompileInput) :
    Precompile.sha256 input =
      if sha256Cost input.calldata.length ≤ input.gasLeft then
        .ok (sha256Cost input.calldata.length) (Bytes.sha256 input.calldata).toBytes
      else .error (.halt (.outOfGas .none)) 0 := rfl

/-- The digest a success returns is the one FIPS 180-4 defines. -/
theorem sha256_ok {input : PrecompileInput} {cost : Nat} {out : Bytes}
    (success : Precompile.sha256 input = .ok cost out) :
    cost = sha256Cost input.calldata.length ∧ cost ≤ input.gasLeft ∧
      out = (Bytes.sha256 input.calldata).toBytes ∧
      out = (SHA256.FIPS.hash input.calldata).toBytes := by
  rw [sha256_result] at success
  split at success
  · cases success
    exact ⟨rfl, ‹_›, rfl, by rw [Bytes.sha256_eq_fips]⟩
  · cases success

end Blanc.Chain
