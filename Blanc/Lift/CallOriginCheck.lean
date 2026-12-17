import Blanc.Lift.SpinePrefix

/-! # Certificate checks for internal-call origins

The checked call sites for a continuation can be computed independently of
the theorem that locates their actual local runs on a frame spine.
-/

namespace Blanc.Lift

open Jaune

/-! ### Decidable scan for `callNext`-continuation origin -/

/-- Check that `pc ≠ p`, no non-call step lands at `p`, and every `.callNext k f` whose return
slot holds `.const r` with `r.toNat = p` satisfies `(pc, k) ∈ callSites`, `f = .dest f0`, and `f0`
passes the same check from `p + 1`. -/
def callOriginScanB (es : List Entry) (p : Nat) (callSites : List (Nat × Nat)) (K : List Nat) :
    Nat → List AVal → SFunc → Bool
  | pc, a, .next n f =>
    pc != p &&
      match absNext n a with
      | some a' =>
        (nextFrames n f a').all fun b => callOriginScanB es p callSites K (pc + n.size) b f
      | none => false
  | pc, _, .last _ => pc != p
  | pc, a, .dest f => pc != p && callOriginScanB es p callSites K (pc + 1) a f
  | pc, a, .branch f g =>
    pc != p &&
      match a with
      | .const t :: v :: a' =>
        (v.jumps? == some true || callOriginScanB es p callSites K (pc + 1) a' f) &&
        (v.jumps? == some false || callOriginScanB es p callSites K t.toNat a' g)
      | _ => false
  | pc, a, .branchTo f k =>
    pc != p && K.contains k &&
      match a with
      | _ :: v :: a' =>
        v.jumps? == some true || callOriginScanB es p callSites K (pc + 1) a' f
      | _ => false
  | pc, _, .jump k => pc != p && K.contains k
  | pc, a, .callNext k (.dest f0) =>
    pc != p && K.contains k &&
      match a, es[k]? with
      | _ :: a', some e =>
        match e.frame.findIdx? (· == .ret) with
        | some i =>
          match a'[i]? with
          | some (.const r) =>
            if r.toNat == p then
              callSites.contains (pc, k) &&
                callOriginScanB es p callSites K (p + 1)
                  (List.replicate e.rets .unk ++ a'.drop e.frame.length) f0
            else
              callOriginScanB es p callSites K r.toNat
                (List.replicate e.rets .unk ++ a'.drop e.frame.length) (.dest f0)
          | _ => false
        | none => true
      | _, _ => false
  | _, _, .callNext _ _ => false
  | pc, _, .ret => pc != p
  | pc, a, .pcAt _ f =>
    pc != p && callOriginScanB es p callSites K (pc + 1) (.const pc.toU256 :: a) f
  | pc, _, .undefined => pc != p

/-- Every entry in `K` passes `callOriginScanB` within closure `K`. -/
def CallOriginClosed (c : Cert) (p : Nat) (callSites : List (Nat × Nat)) (K : List Nat) : Prop :=
  ∀ k ∈ K, ∀ (e : Entry) (g : SFunc), c.entries[k]? = some e → c.prog[k]? = some g →
    callOriginScanB c.entries p callSites K e.pc e.frame g = true

/-- Batched decidable closure check for `callOriginScanB` over entries `Ks`. -/
def callOriginClosedOnB (c : Cert) (p : Nat) (callSites : List (Nat × Nat))
    (K Ks : List Nat) : Bool :=
  Ks.all fun k =>
    match c.entries[k]?, c.prog[k]? with
    | some e, some g => callOriginScanB c.entries p callSites K e.pc e.frame g
    | _, _ => true

theorem callOriginClosedOnB_spec {c : Cert} {p : Nat} {callSites : List (Nat × Nat)}
    {K Ks : List Nat} (h : callOriginClosedOnB c p callSites K Ks = true) :
    ∀ k ∈ Ks, ∀ (e : Entry) (g : SFunc), c.entries[k]? = some e → c.prog[k]? = some g →
      callOriginScanB c.entries p callSites K e.pc e.frame g = true := by
  intro k hk e g he hg
  have hk' := List.all_eq_true.mp h k hk
  simp only [he, hg] at hk'
  exact hk'

/-- Assemble `CallOriginClosed` from verified batches covering `K`. -/
theorem callOriginClosed_of_batches {c : Cert} {p : Nat} {callSites : List (Nat × Nat)}
    {K : List Nat} (parts : List (List Nat)) (hcov : ∀ k ∈ K, ∃ Ks ∈ parts, k ∈ Ks)
    (hparts : ∀ Ks ∈ parts, callOriginClosedOnB c p callSites K Ks = true) :
    CallOriginClosed c p callSites K := by
  intro k hk e g he hg
  obtain ⟨Ks, hKs, hkKs⟩ := hcov k hk
  exact callOriginClosedOnB_spec (hparts Ks hKs) k hkKs e g he hg

end Blanc.Lift
