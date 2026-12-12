import Blanc.Lift.FreePtr
import Blanc.Lift.StepFacts
import Blanc.Lift.WordBits
import Jaune.MulDiv

/-!
# The meaning of the free-pointer checker's facts, and their rules' soundness

The free-pointer checker (`Blanc/Lift/FreePtr.lean`) reasons about symbols through a list of
`Fact`s. This module gives each fact its meaning under a symbol valuation `ν : Nat → U256`
(`Fact.Holds`, `AllHold`) and proves every rule that produces facts sound over a bare
`List Fact`:

* the interval reading `bndOf`/`bnd2`/`lo`/`hi`, `constOf`, `entails`, and the derived tests
  `good`, `apartW`, `not64`;
* `opFacts` (the facts about an instruction's fresh result) against Jaune's `NextOp.Run`;
* `learn1`/`refineFacts` (what a `JUMPI` arm learns) and the `closeLive` filter;
* `compat` (an incoming state meets an annotation) and `resume` (the caller's facts and the
  callee's renamed summary hold together under one glued valuation).

Ported from Blanc `main`'s `Blanc/Lift/FreePtrFacts.lean` (stated there over the old `B256`
words and `Ninst.Run`); the word arithmetic now comes from Jaune's `U256` laws.
-/

namespace Blanc.Lift.FreePtr

open Jaune

/-! ## Small word and list facts -/

private theorem toNat_eq_zero {x : U256} (h : x.toNat = 0) : x = 0 :=
  U256.toNat_inj _ _ (by rw [h]; rfl)

private theorem or_eq_zero {x y : U256} (h : U256.or x y = 0) : x = 0 ∧ y = 0 := by
  have h' := congrArg U256.toNat h
  rw [U256.toNat_or, U256.toNat_zero] at h'
  have := Nat.or_eq_zero_iff.mp h'
  exact ⟨toNat_eq_zero this.1, toNat_eq_zero this.2⟩

theorem le_foldr_max {l : List Nat} {s : Nat} (h : s ∈ l) : s ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem lt_fresh_kv {l : List Nat} {s : Nat} (h : s ∈ l) : s < l.foldr max 0 + 1 :=
  Nat.lt_succ_of_le (le_foldr_max h)

/-! ## Meaning -/

/-- The meaning of one fact under the symbol valuation `ν`. -/
def Fact.Holds (ν : Nat → U256) : Fact → Prop
  | .bnd s l h => l ≤ (ν s).toNat ∧ (ν s).toNat ≤ h
  | .le s t => (ν s).toNat ≤ (ν t).toNat
  | .lt s t => (ν s).toNat < (ν t).toNat
  | .ltr r x y => ν r = U256.ltCheck (ν x) (ν y)
  | .isz r s => ν r = U256.eqCheck (ν s) 0
  | .orr r x y => ν r = U256.or (ν x) (ν y)
  | .rdsLe _ => True

/-- Every fact of the list holds under `ν`. -/
def AllHold (ν : Nat → U256) (fs : List Fact) : Prop := ∀ f ∈ fs, f.Holds ν

section Meaning

variable {ν ν' : Nat → U256} {fs gs : List Fact}

theorem AllHold.sub (hsub : ∀ g ∈ gs, g ∈ fs) (h : AllHold ν fs) : AllHold ν gs :=
  fun g hg => h g (hsub g hg)

theorem AllHold.append (h1 : AllHold ν fs) (h2 : AllHold ν gs) : AllHold ν (fs ++ gs) := by
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact h1 f hf
  · exact h2 f hf

theorem AllHold.filter (p : Fact → Bool) (h : AllHold ν fs) : AllHold ν (fs.filter p) :=
  h.sub fun _ hg => List.mem_of_mem_filter hg

theorem closeLive_sub {kv : List Nat} {fp : Option Nat} {f : Fact}
    (h : f ∈ closeLive kv fp fs) : f ∈ fs := by
  unfold closeLive at h
  exact List.mem_of_mem_filter h

theorem AllHold.closeLive (kv : List Nat) (fp : Option Nat) (h : AllHold ν fs) :
    AllHold ν (closeLive kv fp fs) :=
  h.sub fun _ hg => closeLive_sub hg

theorem Fact.holds_congr {f : Fact} (h : ∀ s ∈ f.syms, ν s = ν' s) (hf : f.Holds ν) :
    f.Holds ν' := by
  cases f <;> simp only [Fact.syms, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq] at h <;> simp only [Fact.Holds] at hf ⊢
  all_goals first
    | (obtain ⟨h1, h2, h3⟩ := h; rw [← h1, ← h2, ← h3]; exact hf)
    | (obtain ⟨h1, h2⟩ := h; rw [← h1, ← h2]; exact hf)
    | (rw [← h]; exact hf)

theorem Fact.holds_rename {m : Nat → Nat} {f : Fact} :
    (f.rename m).Holds ν ↔ f.Holds (ν ∘ m) := by
  cases f <;> exact Iff.rfl

/-- Facts not naming `r` survive a one-point update at `r`. -/
theorem AllHold.update {r : Nat} {w : U256} (hr : ∀ f ∈ fs, r ∉ f.syms) (h : AllHold ν fs) :
    AllHold (Function.update ν r w) fs := fun f hm =>
  Fact.holds_congr (fun s hs => (Function.update_of_ne
    (by rintro rfl; exact hr f hm hs) _ _).symm) (h f hm)

end Meaning

/-! ## Fresh symbols -/

section Fresh

variable {kv : List Nat} {fs : List Fact} {fp : Option Nat} {s : Nat}

theorem lt_freshSym_kv (h : s ∈ kv) : s < freshSym kv fs fp :=
  lt_fresh_kv (List.mem_append_left _ (List.mem_append_left _ h))

theorem lt_freshSym_fp (h : fp = some s) : s < freshSym kv fs fp :=
  lt_fresh_kv (List.mem_append_left _ (List.mem_append_right _ (by rw [h]; exact List.mem_singleton_self s)))

theorem lt_freshSym_fact {f : Fact} (hf : f ∈ fs) (hs : s ∈ f.syms) : s < freshSym kv fs fp :=
  Nat.lt_succ_of_le (le_foldr_max (List.mem_append_right _ (List.mem_flatMap.mpr ⟨f, hf, hs⟩)))

/-- The fresh symbol names no fact of the list. -/
theorem freshSym_not_mem_syms : ∀ f ∈ fs, freshSym kv fs fp ∉ f.syms :=
  fun _ hf hs => Nat.lt_irrefl _ (lt_freshSym_fact hf hs)

end Fresh

/-! ## The interval reading is sound -/

section Entails

variable {ν : Nat → U256} {fs : List Fact}

/-- A projected `bnd` bound holds under the valuation. -/
private theorem bndProj_sound (hf : AllHold ν fs) {f : Fact} (hmem : f ∈ fs)
    {s' lo hi : Nat} (h : bndProj f = some (s', lo, hi)) :
    lo ≤ (ν s').toNat ∧ (ν s').toNat ≤ hi := by
  have hH := hf f hmem
  cases f with
  | bnd s'' lo' hi' =>
    simp only [Fact.Holds] at hH
    simp only [bndProj] at h
    obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj h
    exact hH
  | le _ _ =>
    simp only [bndProj] at h
    cases h
  | lt _ _ =>
    simp only [bndProj] at h
    cases h
  | ltr _ _ _ =>
    simp only [bndProj] at h
    cases h
  | isz _ _ =>
    simp only [bndProj] at h
    cases h
  | orr _ _ _ =>
    simp only [bndProj] at h
    cases h
  | rdsLe _ =>
    simp only [bndProj] at h
    cases h

/-- A projected order fact holds under the valuation. -/
private theorem ordProj_sound (hf : AllHold ν fs) {f : Fact} (hmem : f ∈ fs)
    {strict : Bool} {a b : Nat} (h : ordProj f = some (strict, a, b)) :
    (strict = true → (ν a).toNat < (ν b).toNat) ∧
      (strict = false → (ν a).toNat ≤ (ν b).toNat) := by
  have hH := hf f hmem
  cases f with
  | lt a' b' =>
    simp only [Fact.Holds] at hH
    simp only [ordProj] at h
    obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj h
    exact ⟨fun _ => hH, fun hcon => absurd hcon (by decide)⟩
  | le a' b' =>
    simp only [Fact.Holds] at hH
    simp only [ordProj] at h
    obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj h
    exact ⟨fun hcon => absurd hcon (by decide), fun _ => hH⟩
  | bnd _ _ _ =>
    simp only [ordProj] at h
    cases h
  | ltr _ _ _ =>
    simp only [ordProj] at h
    cases h
  | isz _ _ =>
    simp only [ordProj] at h
    cases h
  | orr _ _ _ =>
    simp only [ordProj] at h
    cases h
  | rdsLe _ =>
    simp only [ordProj] at h
    cases h

/-- Every symbol value fits in the checker's largest word. -/
private theorem val_le_maxW (ν : Nat → U256) (t : Nat) : (ν t).toNat ≤ maxW := by
  have := U256.toNat_lt (ν t); unfold maxW; omega

theorem bndOf_sound (hf : AllHold ν fs) (s : Nat) :
    (bndOf fs s).1 ≤ (ν s).toNat ∧ (ν s).toNat ≤ (bndOf fs s).2 :=
  BndInterval.bndOfG_sound (val_le_maxW ν)
    (fun _f hmem _ _ _ h => bndProj_sound hf hmem h) s

theorem bnd2_sound (hf : AllHold ν fs) (s : Nat) :
    (bnd2 fs s).1 ≤ (ν s).toNat ∧ (ν s).toNat ≤ (bnd2 fs s).2 :=
  BndInterval.bnd2G_sound (val_le_maxW ν)
    (fun _f hmem _ _ _ h => bndProj_sound hf hmem h)
    (fun _f hmem _ _ _ h => ordProj_sound hf hmem h) s

theorem lo_le (hf : AllHold ν fs) (s : Nat) : lo fs s ≤ (ν s).toNat := (bnd2_sound hf s).1

theorem le_hi (hf : AllHold ν fs) (s : Nat) : (ν s).toNat ≤ hi fs s := (bnd2_sound hf s).2

theorem entails_sound (hf : AllHold ν fs) {g : Fact} (he : entails fs g = true) : g.Holds ν := by
  cases g with
  | bnd s l h =>
    simp only [entails, Bool.and_eq_true, decide_eq_true_eq] at he
    have := bnd2_sound hf s
    exact ⟨by unfold lo at he; omega, by unfold hi at he; omega⟩
  | lt s t =>
    simp only [entails, Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq] at he
    rcases he with he | he
    · exact hf _ he
    · have := le_hi hf s; have := lo_le hf t
      show (ν s).toNat < (ν t).toNat
      omega
  | le s t =>
    simp only [entails, Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq] at he
    rcases he with (he | he) | he
    · exact hf _ he
    · have := hf _ he; simp only [Fact.Holds] at this ⊢; omega
    · have := le_hi hf s; have := lo_le hf t
      show (ν s).toNat ≤ (ν t).toNat
      omega
  | _ =>
    simp only [entails, List.contains_iff_mem] at he
    exact hf _ he

theorem constOf_sound (hf : AllHold ν fs) {s c : Nat} (h : constOf fs s = some c) :
    (ν s).toNat = c := by
  unfold constOf at h
  split at h
  · cases h
    have := lo_le hf s; have := le_hi hf s
    omega
  · cases h

theorem good_sound (hf : AllHold ν fs) {s : Nat} (h : good fs s = true) :
    fpLo ≤ (ν s).toNat ∧ (ν s).toNat ≤ fpCap := by
  simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
  have := lo_le hf s; have := le_hi hf s
  exact ⟨by omega, by omega⟩

theorem apartW_sound (hf : AllHold ν fs) {a lenHi len : Nat} (h : apartW fs a lenHi = true)
    (hl : len ≤ lenHi) : (ν a).toNat + len ≤ 0x40 ∨ 0x60 ≤ (ν a).toNat := by
  simp only [apartW, Bool.or_eq_true, decide_eq_true_eq] at h
  have := lo_le hf a; have := le_hi hf a
  omega

theorem not64_sound (hf : AllHold ν fs) {a : Nat} (h : not64 fs a = true) :
    (ν a).toNat ≠ 64 := by
  simp only [not64, Bool.or_eq_true, decide_eq_true_eq] at h
  have := lo_le hf a; have := le_hi hf a
  omega

end Entails

/-! ## The fact rules of `opFacts` are sound -/

section OpFacts

private theorem ite_one_zero_toNat_le (c : Prop) [Decidable c] :
    (if c then (1 : U256) else 0).toNat ≤ 1 := by
  split
  · exact Nat.le_of_eq rfl
  · exact Nat.zero_le _

private theorem U256.div_toNat_le (x y : U256) : (x / y).toNat ≤ x.toNat := by
  by_cases hy : y = 0
  · subst hy
    show (U256.divMod x 0).fst.toNat ≤ _
    simp only [U256.divMod, ↓reduceIte]
    exact Nat.zero_le _
  · rw [U256.toNat_div hy]
    exact Nat.div_le_self _ _

/-- **The facts `opFacts` attaches to the fresh result `r` hold once `r` names the concrete
result** `w` (the top word after the step): the input symbols `kv` name the words `S` on top
of the stack, and `r` is not among them. -/
theorem opFacts_sound {ν : Nat → U256} {fs : List Fact} {kv : List Nat} {S rest : List U256}
    {n : NextOp} {r : Nat} {w : U256} {ctx : CallContext} {s s' : Frame.State}
    (hf : AllHold ν fs) (hr : r ∉ kv) (hS : List.Forall₂ (fun s w => ν s = w) kv S)
    (hstack : s.stack = S ++ rest) (run : NextOp.Run ctx s n s')
    (htop : s'.stack.head? = some w) :
    AllHold (Function.update ν r w) (opFacts fs n kv r) := by
  have upd : ∀ s ∈ kv, Function.update ν r w s = ν s := fun s hs =>
    Function.update_of_ne (by rintro rfl; exact hr hs) _ _
  have hwr : Function.update ν r w r = w := Function.update_self _ _ _
  have two : ∀ {x y : Nat} {kt : List Nat}, kv = x :: y :: kt →
      ∃ St, s.stack = ν x :: ν y :: St := by
    intro x y kt hk
    subst hk
    cases hS with
    | cons h0 h1 =>
      cases h1 with
      | cons h1 _ => exact ⟨_, by rw [hstack, ← h0, ← h1]; rfl⟩
  have one : ∀ {x : Nat} {kt : List Nat}, kv = x :: kt → ∃ St, s.stack = ν x :: St := by
    intro x kt hk
    subst hk
    cases hS with
    | cons h0 _ => exact ⟨_, by rw [hstack, ← h0]; rfl⟩
  have headOf : ∀ {v : U256} {St : List U256}, s'.stack = v :: St → w = v := by
    intro v St h
    rw [h] at htop
    simp only [List.head?_cons, Option.some.injEq] at htop
    exact htop.symm
  have m0 : ∀ {x : Nat} {kt : List Nat}, x ∈ x :: kt := List.mem_cons_self
  have m1 : ∀ {x y : Nat} {kt : List Nat}, y ∈ x :: y :: kt :=
    List.mem_cons_of_mem _ List.mem_cons_self
  intro f hm
  cases n with
  | push _ _ => simp only [opFacts, List.not_mem_nil] at hm
  | message _ => simp only [opFacts, List.not_mem_nil] at hm
  | dupn _ => simp only [opFacts, List.not_mem_nil] at hm
  | swapn _ => simp only [opFacts, List.not_mem_nil] at hm
  | exchange _ => simp only [opFacts, List.not_mem_nil] at hm
  | plain rr =>
  cases rr
  all_goals try (simp only [opFacts, List.not_mem_nil] at hm; done)
  case eq =>
    simp only [opFacts, List.mem_singleton] at hm
    subst hm
    obtain ⟨pc, ⟨a, b⟩, St, -, -, -, hout⟩ := step_word_ok (op := .eq) rfl run
    have hv := headOf hout
    show _ ≤ (Function.update ν r w r).toNat ∧ (Function.update ν r w r).toNat ≤ _
    rw [hwr, hv]
    exact ⟨Nat.zero_le _, ite_one_zero_toNat_le _⟩
  case add =>
    rcases kv with _ | ⟨x, _ | ⟨y, kt⟩⟩
    · simp only [opFacts, List.not_mem_nil] at hm
    · simp only [opFacts, List.not_mem_nil] at hm
    obtain ⟨St, hst⟩ := two rfl
    have hv := headOf (step_binary (op := .add) rfl hst run).1
    have := lo_le hf x; have := le_hi hf x; have := lo_le hf y; have := le_hi hf y
    simp only [opFacts] at hm
    split at hm
    · rename_i hle
      have hsum : (ν x + ν y).toNat = (ν x).toNat + (ν y).toNat := by
        rw [WordBits.toNat_add_lt, Nat.mod_eq_of_lt]
        unfold maxW at hle
        omega
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl
      · show _ ≤ (Function.update ν r w r).toNat ∧ (Function.update ν r w r).toNat ≤ _
        rw [hwr, hv, hsum]; omega
      · show (Function.update ν r w x).toNat ≤ (Function.update ν r w r).toNat
        rw [upd x m0, hwr, hv, hsum]; omega
      · show (Function.update ν r w y).toNat ≤ (Function.update ν r w r).toNat
        rw [upd y m1, hwr, hv, hsum]; omega
    · simp only [List.not_mem_nil] at hm
  case sub =>
    rcases kv with _ | ⟨x, _ | ⟨y, kt⟩⟩
    · simp only [opFacts, List.not_mem_nil] at hm
    · simp only [opFacts, List.not_mem_nil] at hm
    obtain ⟨St, hst⟩ := two rfl
    have hv := headOf (step_binary (op := .sub) rfl hst run).1
    have := lo_le hf x; have := le_hi hf x; have := lo_le hf y; have := le_hi hf y
    simp only [opFacts] at hm
    split at hm
    · rename_i hle
      have hd := U256.toNat_sub_eq_of_le (ν x) (ν y)
        (U256.le_iff_toNat_le_toNat.mpr (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · show _ ≤ (Function.update ν r w r).toNat ∧ (Function.update ν r w r).toNat ≤ _
        rw [hwr, hv, hd]; omega
      · show (Function.update ν r w r).toNat ≤ (Function.update ν r w x).toNat
        rw [upd x m0, hwr, hv, hd]; omega
    · simp only [List.not_mem_nil] at hm
  case mul =>
    rcases kv with _ | ⟨x, _ | ⟨y, kt⟩⟩
    · simp only [opFacts, List.not_mem_nil] at hm
    · simp only [opFacts, List.not_mem_nil] at hm
    obtain ⟨St, hst⟩ := two rfl
    have hv := headOf (step_binary (op := .mul) rfl hst run).1
    have := lo_le hf x; have := le_hi hf x; have := lo_le hf y; have := le_hi hf y
    simp only [opFacts] at hm
    split at hm
    · rename_i hle
      have hp1 := Nat.mul_le_mul (le_hi hf x) (le_hi hf y)
      have hp0 := Nat.mul_le_mul (lo_le hf x) (lo_le hf y)
      have hd : (ν x * ν y).toNat = (ν x).toNat * (ν y).toNat := by
        rw [U256.toNat_mul, Nat.lowBits_eq_of_lt]
        unfold maxW at hle
        omega
      simp only [List.mem_singleton] at hm
      subst hm
      show _ ≤ (Function.update ν r w r).toNat ∧ (Function.update ν r w r).toNat ≤ _
      rw [hwr, hv, hd]
      exact ⟨hp0, hp1⟩
    · simp only [List.not_mem_nil] at hm
  case div =>
    rcases kv with _ | ⟨x, _ | ⟨y, kt⟩⟩
    · simp only [opFacts, List.not_mem_nil] at hm
    · simp only [opFacts, List.not_mem_nil] at hm
    obtain ⟨St, hst⟩ := two rfl
    have hv := headOf (step_binary (op := .div) rfl hst run).1
    simp only [opFacts] at hm
    split at hm
    · rename_i hle
      have hy1 : 1 ≤ (ν y).toNat := Nat.le_trans hle (lo_le hf y)
      have hy0 : ν y ≠ 0 := fun h => by rw [h] at hy1; exact absurd hy1 (by decide)
      simp only [List.mem_singleton] at hm
      subst hm
      show _ ≤ (Function.update ν r w r).toNat ∧ (Function.update ν r w r).toNat ≤ _
      rw [hwr, hv, U256.toNat_div hy0]
      exact ⟨Nat.div_le_div (lo_le hf x) (le_hi hf y) (by omega),
        Nat.div_le_div (le_hi hf x) (lo_le hf y) (by omega)⟩
    · simp only [List.mem_singleton] at hm
      subst hm
      show _ ≤ (Function.update ν r w r).toNat ∧ (Function.update ν r w r).toNat ≤ _
      rw [hwr, hv]
      exact ⟨Nat.zero_le _, Nat.le_trans (U256.div_toNat_le _ _) (le_hi hf x)⟩
  case and =>
    rcases kv with _ | ⟨x, _ | ⟨y, kt⟩⟩
    · simp only [opFacts, List.not_mem_nil] at hm
    · simp only [opFacts, List.not_mem_nil] at hm
    obtain ⟨St, hst⟩ := two rfl
    have hv := headOf (step_binary (op := .and) rfl hst run).1
    simp only [opFacts, List.mem_singleton] at hm
    subst hm
    show _ ≤ (Function.update ν r w r).toNat ∧ (Function.update ν r w r).toNat ≤ _
    rw [hwr, hv, U256.toNat_and]
    exact ⟨Nat.zero_le _, Nat.le_min.mpr ⟨Nat.le_trans Nat.and_le_left (le_hi hf x),
      Nat.le_trans Nat.and_le_right (le_hi hf y)⟩⟩
  case or =>
    rcases kv with _ | ⟨x, _ | ⟨y, kt⟩⟩
    · simp only [opFacts, List.not_mem_nil] at hm
    · simp only [opFacts, List.not_mem_nil] at hm
    obtain ⟨St, hst⟩ := two rfl
    have hv := headOf (step_binary (op := .or) rfl hst run).1
    simp only [opFacts, List.mem_singleton] at hm
    subst hm
    show (Function.update ν r w r) = U256.or (Function.update ν r w x) (Function.update ν r w y)
    rw [upd x m0, upd y m1, hwr, hv]
  case shr =>
    rcases kv with _ | ⟨x, _ | ⟨y, kt⟩⟩
    · simp only [opFacts, List.not_mem_nil] at hm
    · simp only [opFacts, List.not_mem_nil] at hm
    obtain ⟨St, hst⟩ := two rfl
    have hv := headOf (step_binary_shift (op := .shr) rfl hst run).1
    simp only [opFacts, List.mem_singleton] at hm
    subst hm
    show _ ≤ (Function.update ν r w r).toNat ∧ (Function.update ν r w r).toNat ≤ _
    rw [hwr, hv, U256.toNat_shiftRight]
    exact ⟨Nat.zero_le _, Nat.le_trans (Nat.shiftRight_le _ _) (le_hi hf y)⟩
  case lt =>
    rcases kv with _ | ⟨x, _ | ⟨y, kt⟩⟩
    · simp only [opFacts, List.not_mem_nil] at hm
    · simp only [opFacts, List.not_mem_nil] at hm
    obtain ⟨St, hst⟩ := two rfl
    have hv := headOf (step_binary (op := .lt) rfl hst run).1
    simp only [opFacts, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · show (Function.update ν r w r) = U256.ltCheck (Function.update ν r w x) (Function.update ν r w y)
      rw [upd x m0, upd y m1, hwr, hv]
    · show _ ≤ (Function.update ν r w r).toNat ∧ (Function.update ν r w r).toNat ≤ _
      rw [hwr, hv]
      exact ⟨Nat.zero_le _, ite_one_zero_toNat_le _⟩
  case gt =>
    rcases kv with _ | ⟨x, _ | ⟨y, kt⟩⟩
    · simp only [opFacts, List.not_mem_nil] at hm
    · simp only [opFacts, List.not_mem_nil] at hm
    obtain ⟨St, hst⟩ := two rfl
    have hv := headOf (step_binary (op := .gt) rfl hst run).1
    simp only [opFacts, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · show (Function.update ν r w r) = U256.ltCheck (Function.update ν r w y) (Function.update ν r w x)
      rw [upd x m0, upd y m1, hwr, hv]
      rfl
    · show _ ≤ (Function.update ν r w r).toNat ∧ (Function.update ν r w r).toNat ≤ _
      rw [hwr, hv]
      exact ⟨Nat.zero_le _, ite_one_zero_toNat_le _⟩
  case iszero =>
    rcases kv with _ | ⟨x, kt⟩
    · simp only [opFacts, List.not_mem_nil] at hm
    obtain ⟨St, hst⟩ := one rfl
    have hv := headOf (step_unary (op := .iszero) rfl hst run).1
    simp only [opFacts, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · show (Function.update ν r w r) = U256.eqCheck (Function.update ν r w x) 0
      rw [upd x m0, hwr, hv]
    · show _ ≤ (Function.update ν r w r).toNat ∧ (Function.update ν r w r).toNat ≤ _
      rw [hwr, hv]
      exact ⟨Nat.zero_le _, ite_one_zero_toNat_le _⟩

end OpFacts


/-! ## What a branch arm learns is sound -/

section Refine

variable {ν : Nat → U256} {fs : List Fact}

private theorem toNat_pos_of_ne {x : U256} (h : x ≠ 0) : 1 ≤ x.toNat :=
  Nat.pos_of_ne_zero fun h0 => h (toNat_eq_zero h0)

private theorem toNat_le_maxW (x : U256) : x.toNat ≤ maxW := by
  have := U256.toNat_lt x; unfold maxW; omega

/-- **`learn1` is sound**: given the symbols `z` known zero and `nz` known nonzero, every learned
fact holds. -/
theorem learn1_sound (hf : AllHold ν fs) {z nz : List Nat} (hz : ∀ s ∈ z, ν s = 0)
    (hnz : ∀ s ∈ nz, ν s ≠ 0) : AllHold ν (learn1 fs z nz) := by
  intro g hg
  obtain ⟨f, hfm, hg⟩ := List.mem_flatMap.mp hg
  have hfh := hf f hfm
  cases f with
  | isz r s =>
    simp only [Fact.Holds] at hfh
    simp only at hg
    split at hg
    · rename_i hr
      simp only [List.mem_singleton] at hg
      subst hg
      have h0 := hz r (List.contains_iff_mem.mp hr)
      have hs : ν s ≠ 0 := by
        intro hs
        rw [hs] at hfh
        simp only [U256.eqCheck, ↓reduceIte] at hfh
        exact U256.one_ne_zero (hfh.symm.trans h0)
      exact ⟨toNat_pos_of_ne hs, toNat_le_maxW _⟩
    · split at hg
      · rename_i _ hr
        simp only [List.mem_singleton] at hg
        subst hg
        have h1 := hnz r (List.contains_iff_mem.mp hr)
        have hs : ν s = 0 := by
          by_contra hs
          rw [hfh] at h1
          simp only [U256.eqCheck, hs, ↓reduceIte] at h1
          exact h1 rfl
        show 0 ≤ (ν s).toNat ∧ (ν s).toNat ≤ 0
        rw [hs]
        exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · simp only [List.not_mem_nil] at hg
  | ltr r x y =>
    simp only [Fact.Holds] at hfh
    simp only at hg
    split at hg
    · rename_i hr
      have h0 := hz r (List.contains_iff_mem.mp hr)
      have hyx : (ν y).toNat ≤ (ν x).toNat := by
        by_contra hlt
        have hxy : ν x < ν y := U256.lt_iff_toNat_lt_toNat.mpr (by omega)
        rw [hfh] at h0
        simp only [U256.ltCheck, hxy, ↓reduceIte] at h0
        exact U256.one_ne_zero h0
      have := le_hi hf x; have := lo_le hf y; have := toNat_le_maxW (ν x)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact hyx
      · exact ⟨Nat.zero_le _, by omega⟩
      · exact ⟨by omega, by omega⟩
    · split at hg
      · rename_i _ hr
        have h1 := hnz r (List.contains_iff_mem.mp hr)
        have hxy' : (ν x).toNat < (ν y).toNat := by
          by_contra hge
          have hxy : ¬ ν x < ν y := fun h => hge (U256.lt_iff_toNat_lt_toNat.mp h)
          rw [hfh] at h1
          simp only [U256.ltCheck, hxy, ↓reduceIte] at h1
          exact h1 rfl
        have := le_hi hf y; have := lo_le hf x; have := toNat_le_maxW (ν y)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact hxy'
        · exact ⟨Nat.zero_le _, by omega⟩
        · exact ⟨by omega, by omega⟩
      · simp only [List.not_mem_nil] at hg
  | orr r x y =>
    simp only [Fact.Holds] at hfh
    simp only at hg
    split at hg
    · rename_i hr
      have h0 := hz r (List.contains_iff_mem.mp hr)
      rw [hfh] at h0
      obtain ⟨hx, hy⟩ := or_eq_zero h0
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · show 0 ≤ (ν x).toNat ∧ (ν x).toNat ≤ 0
        rw [hx]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · show 0 ≤ (ν y).toNat ∧ (ν y).toNat ≤ 0
        rw [hy]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · simp only [List.not_mem_nil] at hg
  | bnd _ _ _ => simp only [List.not_mem_nil] at hg
  | le _ _ => simp only [List.not_mem_nil] at hg
  | lt _ _ => simp only [List.not_mem_nil] at hg
  | rdsLe _ => simp only [List.not_mem_nil] at hg

theorem zeros_sound (hf : AllHold ν fs) : ∀ s ∈ zeros fs, ν s = 0 := by
  intro s hs
  obtain ⟨f, hfm, hs⟩ := List.mem_filterMap.mp hs
  have hfh := hf f hfm
  cases f with
  | bnd s' l h =>
    cases h with
    | zero =>
      simp only [Option.some.injEq] at hs
      subst hs
      exact toNat_eq_zero (Nat.le_zero.mp hfh.2)
    | succ _ => simp only [reduceCtorEq] at hs
  | _ => simp only [reduceCtorEq] at hs

theorem ones_sound (hf : AllHold ν fs) : ∀ s ∈ ones fs, ν s ≠ 0 := by
  intro s hs
  unfold ones at hs
  obtain ⟨f, hfm, hs⟩ := List.mem_filterMap.mp hs
  have hfh := hf f hfm
  cases f with
  | bnd s' l h =>
    by_cases hl : l = 1
    · subst hl
      simp only [Option.some.injEq] at hs
      subst hs
      intro h0
      have := hfh.1
      rw [h0] at this
      exact absurd this (by decide)
    · rcases l with _ | _ | l
      · cases hs
      · exact absurd rfl hl
      · cases hs
  | _ => simp only [reduceCtorEq] at hs

/-- **`refineFacts` is sound** on the arm where the condition word is zero (`zero = true`)
or nonzero (`zero = false`). -/
theorem refineFacts_sound (hf : AllHold ν fs) {c : Nat} {zero : Bool}
    (hz : zero = true → ν c = 0) (hnz : zero = false → ν c ≠ 0) :
    AllHold ν (refineFacts fs c zero) := by
  unfold refineFacts
  have h1 : AllHold ν ((if zero then [Fact.bnd c 0 0] else [Fact.bnd c 1 maxW]) ++ fs) := by
    refine AllHold.append ?_ hf
    cases zero
    · intro f hm
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hm
      subst hm
      exact ⟨toNat_pos_of_ne (hnz rfl), toNat_le_maxW _⟩
    · intro f hm
      simp only [↓reduceIte, List.mem_singleton] at hm
      subst hm
      show 0 ≤ (ν c).toNat ∧ (ν c).toNat ≤ 0
      rw [hz rfl]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  have r1 := learn1_sound h1 (z := if zero then [c] else []) (nz := if zero then [] else [c])
    (by
      cases zero
      · simp only [Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, IsEmpty.forall_iff,
        forall_const]
      · simp only [↓reduceIte, List.mem_singleton, forall_eq]
        exact hz rfl)
    (by
      cases zero
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton, forall_eq]
        exact hnz rfl
      · simp only [↓reduceIte, List.not_mem_nil, IsEmpty.forall_iff, forall_const])
  have h2 := r1.append h1
  have r2 := learn1_sound h2 (zeros_sound r1) (ones_sound r1)
  have h3 := r2.append h2
  exact (learn1_sound h3 (zeros_sound r2) (ones_sound r2)).append h3

/-- A branch arm learns no return-data fact. -/
theorem rdsLe_not_mem_learn1 {z nz : List Nat} {h : Nat} : Fact.rdsLe h ∉ learn1 fs z nz := by
  intro hm
  obtain ⟨f, -, hm⟩ := List.mem_flatMap.mp hm
  cases f <;> simp only at hm <;> (repeat' split at hm) <;>
    simp only [List.mem_cons, List.not_mem_nil, reduceCtorEq, or_self] at hm

/-- The return-data facts after a branch arm are the ones before it. -/
theorem rdsLe_mem_refineFacts {c h : Nat} {zero : Bool} (hm : Fact.rdsLe h ∈ refineFacts fs c zero) :
    Fact.rdsLe h ∈ fs := by
  unfold refineFacts at hm
  simp only [List.mem_append] at hm
  rcases hm with hm | (hm | (hm | (hm | hm)))
  · exact absurd hm rdsLe_not_mem_learn1
  · exact absurd hm rdsLe_not_mem_learn1
  · exact absurd hm rdsLe_not_mem_learn1
  · cases zero <;> simp only [Bool.false_eq_true, ↓reduceIte, List.mem_singleton,
      reduceCtorEq] at hm
  · exact hm

end Refine

/-! ## Joins and call continuations -/

section Joins

private theorem forall₂_of_zip {ν : Nat → U256} {m : Nat → Nat} :
    ∀ {as ss : List Nat} {S : List U256}, as.length = ss.length →
      (∀ p ∈ as.zip ss, m p.1 = p.2) → List.Forall₂ (fun s w => ν s = w) ss S →
      List.Forall₂ (fun a w => ν (m a) = w) as S
  | [], [], [], _, _, _ => .nil
  | a :: as, s :: ss, w :: S, hl, hz, .cons h0 hr => by
    refine .cons ?_ (forall₂_of_zip (Nat.succ.inj hl)
      (fun p hp => hz p (List.mem_cons_of_mem _ hp)) hr)
    rw [hz (a, s) List.mem_cons_self]
    exact h0
  | [], _ :: _, _, hl, _, _ => by cases hl
  | _ :: _, [], _, hl, _, _ => by cases hl

/-- **An accepted join is sound**: if the incoming state `σ` (words `S` named by `σ.kv` under
`ν`, facts holding) passes `compat σ A`, then the annotation `A` holds of the same words under
the renamed valuation `ν ∘ symMap A σ`, and the annotation's pointer symbol names the incoming
pointer symbol's value. -/
theorem compat_sound {σ A : FSt} {ν : Nat → U256} {S : List U256} (hc : compat σ A = true)
    (hS : List.Forall₂ (fun s w => ν s = w) σ.kv S) (hf : AllHold ν σ.facts) :
    List.Forall₂ (fun a w => (ν ∘ symMap A σ) a = w) A.kv S ∧
      AllHold (ν ∘ symMap A σ) A.facts ∧
      ∀ a, A.fp = some a → ∃ s, σ.fp = some s ∧ (ν ∘ symMap A σ) a = ν s := by
  unfold compat at hc
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨hlen, hzip⟩, hfp⟩, hfacts⟩ := hc
  refine ⟨forall₂_of_zip (ν := ν) (m := symMap A σ) hlen.symm (fun p hp => by simpa only [beq_iff_eq] using hzip p hp) hS,
    fun f hm => Fact.holds_rename.mp (entails_sound hf (hfacts f hm)), ?_⟩
  intro a ha
  rw [ha] at hfp
  simp only [Bool.and_eq_true, Option.isSome_iff_exists] at hfp
  obtain ⟨⟨s, hs⟩, _⟩ := hfp
  refine ⟨s, hs, ?_⟩
  simp only [Function.comp_apply, symMap, ha, ↓reduceIte, hs, Option.getD_some]

private theorem forall₂_agree {ν ν' : Nat → U256} {P : Nat → Prop}
    (h : ∀ s, P s → ν' s = ν s) :
    ∀ {l : List Nat} {S : List U256}, (∀ s ∈ l, P s) →
      List.Forall₂ (fun s w => ν s = w) l S → List.Forall₂ (fun s w => ν' s = w) l S
  | [], [], _, _ => .nil
  | s :: l, _ :: _, hl, .cons h0 hr =>
    .cons (by rw [h s (hl s List.mem_cons_self)]; exact h0)
      (forall₂_agree h (fun t ht => hl t (List.mem_cons_of_mem _ ht)) hr)

private theorem forall₂_map_shift {μ ν' : Nat → U256} {base : Nat}
    (h : ∀ s, ν' (base + s) = μ s) :
    ∀ {l : List Nat} {S : List U256}, List.Forall₂ (fun s w => μ s = w) l S →
      List.Forall₂ (fun s w => ν' s = w) (l.map (base + ·)) S
  | [], [], _ => .nil
  | s :: _, _ :: _, .cons h0 hr => .cons (by rw [h s]; exact h0) (forall₂_map_shift h hr)

private theorem forall₂_append' {ν : Nat → U256} :
    ∀ {l l' : List Nat} {S S' : List U256}, List.Forall₂ (fun s w => ν s = w) l S →
      List.Forall₂ (fun s w => ν s = w) l' S' →
      List.Forall₂ (fun s w => ν s = w) (l ++ l') (S ++ S')
  | [], _, [], _, .nil, h => h
  | _ :: _, _, _ :: _, _, .cons h0 hr, h => .cons h0 (forall₂_append' hr h)

/-- **A call continuation resumes soundly**: the caller's words `below` (named under `ν`,
facts holding) and the callee's returned words (named by its summary `R` under `μ`, `R`'s
facts holding) are together named by `resume σ below R` under one valuation that agrees with
`ν` below the fresh base and with `μ` shifted above it. -/
theorem resume_sound {σ R : FSt} {below : List Nat} {ν μ : Nat → U256} {Sb Sr : List U256}
    (hb : ∀ s ∈ below, s ∈ σ.kv) (hS : List.Forall₂ (fun s w => ν s = w) below Sb)
    (hf : AllHold ν σ.facts) (hR : List.Forall₂ (fun s w => μ s = w) R.kv Sr)
    (hRf : AllHold μ R.facts) :
    ∃ ν' : Nat → U256, (∀ s, s < freshSym σ.kv σ.facts σ.fp → ν' s = ν s) ∧
      (∀ s, ν' (freshSym σ.kv σ.facts σ.fp + s) = μ s) ∧
      List.Forall₂ (fun s w => ν' s = w) (resume σ below R).kv (Sr ++ Sb) ∧
      AllHold ν' (resume σ below R).facts ∧
      (resume σ below R).fp = R.fp.map (freshSym σ.kv σ.facts σ.fp + ·) := by
  let base := freshSym σ.kv σ.facts σ.fp
  let ν' : Nat → U256 := fun s => if base ≤ s then μ (s - base) else ν s
  have hlow : ∀ s, s < base → ν' s = ν s := fun s hs => by
    simp only [ν', show ¬ base ≤ s from Nat.not_le.mpr hs, ↓reduceIte]
  have hhigh : ∀ s, ν' (base + s) = μ s := fun s => by
    simp only [ν', Nat.le_add_right, ↓reduceIte, Nat.add_sub_cancel_left]
  refine ⟨ν', hlow, hhigh, ?_, ?_, rfl⟩
  · exact forall₂_append' (forall₂_map_shift hhigh hR)
      (forall₂_agree hlow (fun s hs => lt_freshSym_kv (hb s hs)) hS)
  · refine AllHold.closeLive _ _ (AllHold.filter _ (AllHold.append ?_ ?_))
    · intro g hg
      obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hg
      refine Fact.holds_rename.mpr ?_
      have : ν' ∘ (base + ·) = μ := funext hhigh
      rw [this]
      exact hRf f hfm
    · intro f hfm
      exact Fact.holds_congr (fun s hs => (hlow s (lt_freshSym_fact hfm hs)).symm) (hf f hfm)

end Joins

end Blanc.Lift.FreePtr
