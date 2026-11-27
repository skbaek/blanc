import Blanc.CL.TickMathInverse

/-!
# Sizing probe: the bracket by kernel evaluation over one chunk of ticks

Not an import of any proof. It measures what one chunk of the fallback route costs: the bracket
`tickLow (P (t + 1) - 1) ≤ t ≤ tickHigh (P t)` decided by the kernel for consecutive ticks.
-/

namespace Blanc.CL.TickMath

/-- The bracket at one tick, as a Boolean. -/
def bracketAt (t : Int) : Bool :=
  decide (tickLow (sqrtPriceAtTick (t + 1) - 1) ≤ t) && decide (t ≤ tickHigh (sqrtPriceAtTick t))

/-- The bracket at `n` consecutive ticks from `t`. -/
def bracketFrom : Nat → Int → Bool
  | 0, _ => true
  | n + 1, t => bracketAt t && bracketFrom n (t + 1)

theorem bracketFrom_spec : ∀ (n : Nat) (t : Int), bracketFrom n t = true →
    ∀ s : Int, t ≤ s → s < t + n →
      tickLow (sqrtPriceAtTick (s + 1) - 1) ≤ s ∧ s ≤ tickHigh (sqrtPriceAtTick s)
  | 0, t, _, s, h1, h2 => by omega
  | n + 1, t, h, s, h1, h2 => by
      have h' : bracketAt t = true ∧ bracketFrom n (t + 1) = true := by
        simpa only [bracketFrom, Bool.and_eq_true] using h
      rcases Int.lt_or_eq_of_le h1 with hlt | heq
      · exact bracketFrom_spec n (t + 1) h'.2 s (by omega) (by omega)
      · subst heq
        have := h'.1
        simpa only [bracketAt, Bool.and_eq_true, decide_eq_true_eq] using this

/-- One chunk of the fallback: the bracket at the 1,000 lowest ticks. -/
theorem bracket_chunk_probe : bracketFrom 1000 (-887272) = true := by decide +kernel

end Blanc.CL.TickMath
