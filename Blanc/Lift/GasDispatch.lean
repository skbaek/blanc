import Blanc.Lift.GasWalk

/-! # Exact gas for consecutive selector comparisons in a dispatcher -/

namespace Blanc.Lift.GasDispatch

open Jaune

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-! ### The dispatcher: a comparison that misses (`DUP1 PUSHn k EQ PUSH2 t JUMPI`, 22 gas) -/

/-- The five instructions of one comparison of the dispatcher decode at `pc`. -/
def roundOk (code : ByteArray) (pc : Nat) (kb t : Bytes) : Bool :=
  if h : kb.length ≤ 32 ∧ t.length ≤ 32 then
    nextAt code pc (.plain (.dup 0)) && nextAt code (pc + 1) (.push kb h.1) &&
      nextAt code (pc + 1 + kb.length + 1) (.plain .eq) &&
      nextAt code (pc + 1 + kb.length + 1 + 1) (.push t h.2) &&
      jumpAt code (pc + 1 + kb.length + 1 + 1 + t.length + 1) .jumpi && !kb.isEmpty && !t.isEmpty
  else false

/-- The pc after a comparison. -/
def roundNext (pc : Nat) (kb t : Bytes) : Nat := pc + 1 + kb.length + 1 + 1 + t.length + 1 + 1

theorem round_miss {code : ByteArray} {pc : Nat} {s : Frame.State} {sel : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (sel :: S) m G c) (hc : ctx.code = code) {kb t : Bytes}
    (hok : roundOk code pc kb t = true) (hmiss : U256.eqCheck kb.toU256 sel = 0)
    (hg : c + 22 ≤ G) (hr : S.length + 3 < 1024)
    (k : ∀ s', Sh W s' (sel :: S) m G (c + 22) → Reach ⟨roundNext pc kb t, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  unfold roundOk at hok
  split at hok
  · rename_i hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hok
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hk⟩, ht⟩ := hok
    refine h.dup hc 0 (v := sel) rfl h1 (by omega) (by simp only [List.length_cons]; omega)
      (c + 3) rfl fun s1 h1' => ?_
    refine h1'.push hc kb hl.1 h2 hk (by omega) (by simp only [List.length_cons]; omega)
      kb.toU256 (c + 6) rfl (by omega) fun s2 h2' => ?_
    refine h2'.binary hc (op := .eq) rfl h3 (by omega) (by simp only [List.length_cons]; omega)
      (c + 9) (by omega) fun s3 h3' => ?_
    refine (h3'.stack_eq (by rw [hmiss])).push hc t hl.2 h4 ht (by omega)
      (by simp only [List.length_cons]; omega) t.toU256 (c + 12) rfl (by omega) fun s4 h4' => ?_
    refine h4'.jumpi_fall hc h5 (by omega) (c + 22) (by omega) fun s5 h5' => ?_
    exact k s5 h5'
  · cases hok

/-- A run of comparisons that all miss `sel`. -/
def chainOk (code : ByteArray) (sel : U256) : Nat → List (Bytes × Bytes) → Bool
  | _, [] => true
  | pc, (kb, t) :: L => roundOk code pc kb t && (U256.eqCheck kb.toU256 sel == 0) &&
      chainOk code sel (roundNext pc kb t) L

def chainEnd : Nat → List (Bytes × Bytes) → Nat
  | pc, [] => pc
  | pc, (kb, t) :: L => chainEnd (roundNext pc kb t) L

theorem chain_miss {code : ByteArray} {sel : U256} {S : List U256} {m : Memory} {G : Nat} (hc : ctx.code = code)
    (hr : S.length + 3 < 1024) :
    ∀ (L : List (Bytes × Bytes)) (pc c : Nat) (s : Frame.State), chainOk code sel pc L = true →
      Sh W s (sel :: S) m G c → c + 22 * L.length ≤ G →
      (∀ s', Sh W s' (sel :: S) m G (c + 22 * L.length) → Reach ⟨chainEnd pc L, ctx, s'⟩ P) →
      Reach ⟨pc, ctx, s⟩ P
  | [], pc, c, s, _, h, _, k => k s h
  | (kb, t) :: L, pc, c, s, hok, h, hg, k => by
    simp only [chainOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hround, hmiss⟩, hrest⟩ := hok
    simp only [List.length_cons] at hg k
    refine round_miss h hc hround hmiss (by omega) hr fun s1 h1 => ?_
    exact chain_miss hc hr L _ (c + 22) s1 hrest h1 (by omega) fun s2 h2 =>
      k s2 (by rw [show c + 22 * (L.length + 1) = c + 22 + 22 * L.length by omega]; exact h2)

end Blanc.Lift.GasDispatch
