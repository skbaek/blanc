import Jaune

/-! # A dispatched precompile never faults

`Frame.Exit.ofPrecompileResult` turns a precompile's `.crypto` or `.internal` error into a fault
of the model. This file shows that no precompile the rules dispatch returns either: every result
is a success, an exceptional halt or a revert (`Benign`).

The sites:

* the unknown-precompile branch of `Precompile.run`: dispatch reaches `run` only at an address in
  the fork's activation list, and every fork's list sits inside Osaka's;
* `BLAKE2F`'s `Blake2.compress` returns `none` only on a chaining value other than 8 words or a
  message block other than 16; the reader always produces those widths;
* the BN254 and BLS12-381 pairings return `none` only off the curve; the decoders build every
  point through `EllipticCurve.mk?`, which keeps only points on the curve. -/

namespace Blanc.Chain

open Jaune

/-- A precompile result that is not a fault of the model. -/
def Benign : PrecompileResult → Prop
  | .ok _ _ => True
  | .error (.halt _) _ => True
  | .error .revert _ => True
  | .error (.crypto _) _ => False
  | .error (.internal _) _ => False

theorem benign_chargeGas {cost : Nat} {input : PrecompileInput} {pr : Unit → PrecompileResult}
    (h : Benign (pr ())) : Benign (Precompile.chargeGas cost input pr) := by
  unfold Precompile.chargeGas
  split
  · exact h
  · trivial

/-! ### Generic loops -/

/-- A loop in `Except` fails only with an error its body can fail with. -/
theorem forIn_except_error {ε σ α : Type} (P : ε → Prop) (l : List α) (init : σ)
    (f : α → σ → Except ε (ForInStep σ)) (hf : ∀ a b e, f a b = .error e → P e) :
    ∀ e, forIn l init f = .error e → P e := by
  induction l generalizing init with
  | nil => intro e h; cases h
  | cons a l ih =>
    intro e h
    rw [List.forIn_cons] at h
    cases hb : f a init with
    | error e' =>
      rw [hb] at h
      cases h
      exact hf a init e hb
    | ok step =>
      rw [hb] at h
      cases step with
      | done b => cases h
      | yield b => exact ih b e h

/-- A loop in `Option` whose body always answers always answers. -/
theorem forIn_option_ne_none {σ α : Type} (l : List α) (init : σ)
    (f : α → σ → Option (ForInStep σ)) (hf : ∀ a b, f a b ≠ none) :
    forIn l init f ≠ none := by
  induction l generalizing init with
  | nil => intro h; cases h
  | cons a l ih =>
    rw [List.forIn_cons]
    cases hb : f a init with
    | none => exact absurd hb (hf a init)
    | some step =>
      cases step with
      | done b => intro h; cases h
      | yield b => exact ih b

/-! ### The precompiles without a fault branch -/

theorem benign_ecrecover (i : PrecompileInput) : Benign (Precompile.ecrecover i) := by
  unfold Precompile.ecrecover
  apply benign_chargeGas
  dsimp only
  repeat' split
  all_goals trivial

theorem benign_p256verify (i : PrecompileInput) : Benign (Precompile.p256verify i) := by
  unfold Precompile.p256verify
  apply benign_chargeGas
  dsimp only
  repeat' split
  all_goals trivial

theorem benign_sha256 (i : PrecompileInput) : Benign (Precompile.sha256 i) := by
  unfold Precompile.sha256
  exact benign_chargeGas trivial

theorem benign_ripemd160 (i : PrecompileInput) : Benign (Precompile.ripemd160 i) := by
  unfold Precompile.ripemd160
  exact benign_chargeGas trivial

theorem benign_identity (i : PrecompileInput) : Benign (Precompile.identity i) := by
  unfold Precompile.identity
  exact benign_chargeGas trivial

theorem benign_modexp (i : PrecompileInput) : Benign (Precompile.modexp i) := by
  unfold Precompile.modexp
  dsimp only
  split
  · trivial
  · apply benign_chargeGas
    split <;> trivial

theorem benign_ecAdd (i : PrecompileInput) : Benign (Precompile.ecAdd i) := by
  unfold Precompile.ecAdd
  apply benign_chargeGas
  dsimp only
  repeat' split
  all_goals trivial

theorem benign_ecMul (i : PrecompileInput) : Benign (Precompile.ecMul i) := by
  unfold Precompile.ecMul
  apply benign_chargeGas
  dsimp only
  repeat' split
  all_goals trivial

theorem benign_pointEvaluation (i : PrecompileInput) : Benign (Precompile.pointEvaluation i) := by
  unfold Precompile.pointEvaluation
  dsimp only
  split
  · trivial
  · apply benign_chargeGas
    repeat' split
    all_goals trivial

theorem benign_bls12G1Add (i : PrecompileInput) : Benign (Precompile.bls12G1Add i) := by
  unfold Precompile.bls12G1Add
  dsimp only
  split
  · trivial
  · apply benign_chargeGas
    split <;> trivial

theorem benign_bls12G2Add (i : PrecompileInput) : Benign (Precompile.bls12G2Add i) := by
  unfold Precompile.bls12G2Add
  dsimp only
  split
  · trivial
  · apply benign_chargeGas
    split <;> trivial

theorem benign_bls12G1Msm (i : PrecompileInput) : Benign (Precompile.bls12G1Msm i) := by
  unfold Precompile.bls12G1Msm
  dsimp only
  split
  · trivial
  · apply benign_chargeGas
    split <;> trivial

theorem benign_bls12G2Msm (i : PrecompileInput) : Benign (Precompile.bls12G2Msm i) := by
  unfold Precompile.bls12G2Msm
  dsimp only
  split
  · trivial
  · apply benign_chargeGas
    split <;> trivial

theorem benign_bls12MapFpToG1 (i : PrecompileInput) : Benign (Precompile.bls12MapFpToG1 i) := by
  unfold Precompile.bls12MapFpToG1
  dsimp only
  split
  · trivial
  · apply benign_chargeGas
    split <;> trivial

theorem benign_bls12MapFp2ToG2 (i : PrecompileInput) : Benign (Precompile.bls12MapFp2ToG2 i) := by
  unfold Precompile.bls12MapFp2ToG2
  dsimp only
  split
  · trivial
  · apply benign_chargeGas
    split <;> trivial

/-! ### `BLAKE2F` -/

/-- The compression answers on an 8-word chaining value and a 16-word block. -/
theorem blake2_compress_some (n : Nat) {h m : List UInt64} (t0 t1 : UInt64) (f : Bool)
    (hh : h.length = 8) (hm : m.length = 16) : ∃ out, Blake2.compress n h m t0 t1 f = some out := by
  unfold Blake2.compress
  split
  · exact ⟨_, rfl⟩
  · contradiction

theorem benign_blake2f (i : PrecompileInput) : Benign (Precompile.blake2f i) := by
  unfold Precompile.blake2f getBlake2Parameters
  dsimp only
  split
  · trivial
  · apply benign_chargeGas
    have hh := length_readLittleEndianUInt64Words i.calldata 4 8
    have hm := length_readLittleEndianUInt64Words i.calldata 68 16
    split
    · obtain ⟨o, ho⟩ := blake2_compress_some (Bytes.sliceToNat i.calldata 0 4)
        ((readLittleEndianUInt64Words i.calldata 196 2).getD 0 0)
        ((readLittleEndianUInt64Words i.calldata 196 2).getD 1 0) false hh hm
      rw [ho]
      trivial
    · obtain ⟨o, ho⟩ := blake2_compress_some (Bytes.sliceToNat i.calldata 0 4)
        ((readLittleEndianUInt64Words i.calldata 196 2).getD 0 0)
        ((readLittleEndianUInt64Words i.calldata 196 2).getD 1 0) true hh hm
      rw [ho]
      trivial
    · trivial

/-! ### The pairings -/

theorem option_bind_ne_none {α β : Type} {x : Option α} {f : α → Option β} (hx : x ≠ none)
    (hf : ∀ a, f a ≠ none) : x >>= f ≠ none := by
  cases x with
  | none => exact absurd rfl hx
  | some a => exact hf a

theorem millerLoop_ne_none (q p : AltBn128Fp12Pair) (finalExp : Bool) :
    millerLoop q p finalExp ≠ none := by
  unfold millerLoop
  apply option_bind_ne_none
  · apply forIn_option_ne_none
    intro a b
    dsimp only
    repeat' split
    all_goals exact Option.some_ne_none _
  · intro a
    dsimp only
    repeat' split
    all_goals exact Option.some_ne_none _

theorem guard_eq_some {c : Prop} [Decidable c] (h : c) : (guard c : Option Unit) = some () := by
  unfold guard
  rw [ite_eq_left h]
  rfl

theorem pairing_ne_none {q : AltBn128G2} {p : AltBn128G1} (hq : q.isOnCurve) (hp : p.isOnCurve)
    (finalExp : Bool) : pairing q p finalExp ≠ none := by
  unfold pairing
  rw [guard_eq_some hq]
  dsimp only [bind, Option.bind]
  rw [guard_eq_some hp]
  dsimp only
  split
  · exact Option.some_ne_none _
  · exact millerLoop_ne_none _ _ _

theorem blsPairing_ne_none {q : Bls12G2} {p : Bls12G1} (hq : q.isOnCurve) (hp : p.isOnCurve)
    (finalExp : Bool) : blsPairing q p finalExp ≠ none := by
  unfold blsPairing
  rw [guard_eq_some hq]
  dsimp only [bind, Option.bind]
  rw [guard_eq_some hp]
  dsimp only
  split
  · exact Option.some_ne_none _
  · exact Option.some_ne_none _

/-- `EllipticCurve.mk?` keeps only points on the curve. -/
theorem mk?_isOnCurve {F : Type} [Zero F] [DecidableEq F] [HAdd F F F] [HMul F F F] [HPow F Nat F]
    [ToString F] {a b : F} {x y : F} {p : EllipticCurve F a b}
    (h : EllipticCurve.mk? x y = some p) : p.isOnCurve := by
  unfold EllipticCurve.mk? at h
  dsimp only at h
  split at h
  · cases h
    assumption
  · cases h

theorem except_bind_eq_error {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {e : ε}
    (h : (x >>= f) = .error e) : x = .error e ∨ ∃ v, x = .ok v ∧ f v = .error e := by
  cases x with
  | error e' => cases h; exact .inl rfl
  | ok v => exact .inr ⟨v, rfl, h⟩

/-- An error of the precompile catch is an exceptional halt. -/
theorem catch_error {ξ : Type} {cost : Nat} {cond : ExceptionalHalt → Bool}
    {x : Except ExceptionalHalt ξ} {e : EvmError × Nat}
    (h : catchWithOutOfGasPrecompile cost cond x = .error e) : ∃ r, e.1 = .halt r := by
  unfold catchWithOutOfGasPrecompile at h
  split at h
  · cases h
  · split at h
    · cases h; exact ⟨_, rfl⟩
    · cases h; exact ⟨_, rfl⟩

theorem catch_ok {ξ : Type} {cost : Nat} {cond : ExceptionalHalt → Bool}
    {x : Except ExceptionalHalt ξ} {v : ξ}
    (h : catchWithOutOfGasPrecompile cost cond x = .ok v) : x = .ok v := by
  unfold catchWithOutOfGasPrecompile at h
  split at h
  · cases h; rfl
  · split at h <;> cases h

theorem toExceptAltBn128G1_isOnCurve {data : Bytes} {p : AltBn128G1}
    (h : Bytes.toExceptAltBn128G1 data = .ok p) : p.isOnCurve := by
  unfold Bytes.toExceptAltBn128G1 at h
  dsimp only at h
  repeat' split at h
  all_goals first | cases h | exact mk?_isOnCurve (Option.toExcept_eq_ok h)

theorem toExceptAltBn128G2_isOnCurve {data : Bytes} {p : AltBn128G2}
    (h : Bytes.toExceptAltBn128G2 data = .ok p) : p.isOnCurve := by
  unfold Bytes.toExceptAltBn128G2 at h
  dsimp only at h
  repeat' split at h
  all_goals first | cases h | exact mk?_isOnCurve (Option.toExcept_eq_ok h)

theorem toExceptBls12G1_isOnCurve {data : Bytes} {sg : Bool} {p : Bls12G1}
    (h : Bytes.toExceptBls12G1 data sg = .ok p) : p.isOnCurve := by
  unfold Bytes.toExceptBls12G1 at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨x, -, h⟩ := Except.bind_eq_ok h
    obtain ⟨y, -, h⟩ := Except.bind_eq_ok h
    obtain ⟨q, hq, h⟩ := Except.bind_eq_ok h
    have hc := mk?_isOnCurve (Option.toExcept_eq_ok hq)
    repeat' split at h
    all_goals first | (cases h; exact hc) | cases h

theorem toExceptBls12G2_isOnCurve {data : Bytes} {sg : Bool} {p : Bls12G2}
    (h : Bytes.toExceptBls12G2 data sg = .ok p) : p.isOnCurve := by
  unfold Bytes.toExceptBls12G2 at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨x, -, h⟩ := Except.bind_eq_ok h
    obtain ⟨y, -, h⟩ := Except.bind_eq_ok h
    obtain ⟨q, hq, h⟩ := Except.bind_eq_ok h
    have hc := mk?_isOnCurve (Option.toExcept_eq_ok hq)
    repeat' split at h
    all_goals first | (cases h; exact hc) | cases h

theorem altBn128PairingCheckInner_error {data : Bytes} {cost : Nat} {e : EvmError × Nat}
    (h : altBn128PairingCheckInner data cost = .error e) : ∃ r, e.1 = .halt r := by
  unfold altBn128PairingCheckInner at h
  dsimp only at h
  split at h
  · cases h; exact ⟨_, rfl⟩
  · rcases except_bind_eq_error h with h | ⟨v, -, h⟩
    · refine forIn_except_error (fun e => ∃ r, e.1 = .halt r) _ _ _ (fun a b e hb => ?_) e h
      rcases except_bind_eq_error hb with hb | ⟨p, hp, hb⟩
      · exact catch_error hb
      rcases except_bind_eq_error hb with hb | ⟨q, hq, hb⟩
      · exact catch_error hb
      have hpc := toExceptAltBn128G1_isOnCurve (catch_ok hp)
      have hqc := toExceptAltBn128G2_isOnCurve (catch_ok hq)
      repeat' split at hb
      all_goals first
        | exact absurd ‹pairing q p = none› (pairing_ne_none hqc hpc true)
        | (cases hb; exact ⟨_, rfl⟩)
        | cases hb
    · cases h

theorem bls12PairingCheckInner_error {data : Bytes} {cost : Nat} {e : EvmError × Nat}
    (h : bls12PairingCheckInner data cost = .error e) : ∃ r, e.1 = .halt r := by
  unfold bls12PairingCheckInner at h
  rcases except_bind_eq_error h with h | ⟨v, -, h⟩
  · refine forIn_except_error (fun e => ∃ r, e.1 = .halt r) _ _ _ (fun a b e hb => ?_) e h
    rcases except_bind_eq_error hb with hb | ⟨p, hp, hb⟩
    · exact catch_error hb
    rcases except_bind_eq_error hb with hb | ⟨q, hq, hb⟩
    · exact catch_error hb
    have hpc := toExceptBls12G1_isOnCurve (catch_ok hp)
    have hqc := toExceptBls12G2_isOnCurve (catch_ok hq)
    repeat' split at hb
    all_goals first
      | exact absurd ‹blsPairing q p = none› (blsPairing_ne_none hqc hpc true)
      | cases hb
  · cases h

theorem benign_ecPairingCheck (i : PrecompileInput) : Benign (Precompile.ecPairingCheck i) := by
  unfold Precompile.ecPairingCheck
  apply benign_chargeGas
  dsimp only
  split
  · trivial
  · rename_i msg c h
    obtain ⟨r, hr⟩ := altBn128PairingCheckInner_error h
    change msg = _ at hr
    rw [hr]
    trivial

theorem benign_bls12PairingCheck (i : PrecompileInput) : Benign (Precompile.bls12PairingCheck i) := by
  unfold Precompile.bls12PairingCheck
  dsimp only
  split
  · trivial
  · apply benign_chargeGas
    split
    · trivial
    · rename_i msg c h
      obtain ⟨r, hr⟩ := bls12PairingCheckInner_error h
      change msg = _ at hr
      rw [hr]
      trivial

/-! ### Dispatch -/

/-- Every fork's activation list sits inside Osaka's. -/
theorem precompiles_sub_osaka (f : Fork) (a : Address) (h : a ∈ (Fork.ruleSet f).precompiles) :
    a ∈ osakaPrecompiles := by
  cases f <;> revert a <;> decide

/-- Osaka's precompile addresses, one by one. -/
theorem osaka_cases : ∀ a : Address, a ∈ osakaPrecompiles →
    a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨
      a = 10 ∨ a = 11 ∨ a = 12 ∨ a = 13 ∨ a = 14 ∨ a = 15 ∨ a = 16 ∨ a = 17 ∨ a = 256 := by
  decide

/-- **A dispatched precompile is benign.** At an address the block's rules list, the precompile
returns a success, an exceptional halt or a revert, never a fault of the model. -/
theorem benign_run (input : PrecompileInput) {f : Fork} {a : Address}
    (h : (Fork.ruleSet f).isPrecompile a) : Benign (Precompile.run input a) := by
  have ho := precompiles_sub_osaka f a h
  have hcases := osaka_cases a ho
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact benign_ecrecover input
  · exact benign_sha256 input
  · exact benign_ripemd160 input
  · exact benign_identity input
  · exact benign_modexp input
  · exact benign_ecAdd input
  · exact benign_ecMul input
  · exact benign_ecPairingCheck input
  · exact benign_blake2f input
  · exact benign_pointEvaluation input
  · exact benign_bls12G1Add input
  · exact benign_bls12G1Msm input
  · exact benign_bls12G2Add input
  · exact benign_bls12G2Msm input
  · exact benign_bls12PairingCheck input
  · exact benign_bls12MapFpToG1 input
  · exact benign_bls12MapFp2ToG2 input
  · exact benign_p256verify input

/-- **A dispatched precompile run never faults**: at an address its block's rules list, running
the precompile on a running frame exits with a result. -/
theorem runPrecompile_ne_error (r : Frame.Running) (a : Address)
    (ha : r.context.block.rules.isPrecompile a) (fault : Fault) : runPrecompile r a ≠ .error fault := by
  have hb := benign_run r.precompileInput (f := r.context.block.fork) ha
  unfold runPrecompile
  generalize Precompile.run r.precompileInput a = x at hb
  unfold Frame.Exit.ofPrecompileResult
  intro h
  cases x with
  | ok c out => cases h
  | error reason c =>
    cases reason with
    | halt rr => cases h
    | revert => cases h
    | crypto rr => exact (show False from hb).elim
    | internal rr => exact (show False from hb).elim

end Blanc.Chain
