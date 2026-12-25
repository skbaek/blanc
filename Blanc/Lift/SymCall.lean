import Blanc.Lift.SymTactic

/-!
# Routines and ends

The rules for `SFunc.Ends` where a symbolic walk stops: a call of a routine that has a summary
(itself an `SFunc.Ends`), a return, and the ends of a frame.
-/

namespace Blanc.Lift.SFunc.Ends

open Jaune

variable {R : CallRule} {fs : List SFunc} {W : World} {ctx : CallContext} {a : Core} {f g : SFunc}
  {S : List U256} {d : U256} {i k c : Nat} {P Q : End → Trace → Prop} {m : Memory} {rd : Bytes}

theorem mono {Q' : End → Trace → Prop} (ends : SFunc.Ends R fs W ctx a f k Q)
    (more : ∀ e H, Q e H → Q' e H) : SFunc.Ends R fs W ctx a f k Q' := by
  obtain ⟨e, c, H, ev, lt, q⟩ := ends
  exact ⟨e, c, H, ev, lt, more e H q⟩

/-- A call, by the summary `callee` of the routine, which runs within `c`. -/
theorem call (callee : SFunc.Ends R fs W ctx ⟨S, m, rd⟩ g c P) (entry : fs[i]? = some g)
    (fits : c + 8 ≤ k)
    (back : ∀ b H, P (.returned b) H →
      SFunc.Ends R fs W ctx b f (k - (c + 8)) fun e H' => Q e (H ++ H'))
    (halt : ∀ e H, e.Halts → P e H → Q e H) :
    SFunc.Ends R fs W ctx ⟨d :: S, m, rd⟩ (.callNext i f) k Q := by
  obtain ⟨e, c', H, ev, lt, p⟩ := callee
  cases e with
  | returned b =>
    obtain ⟨e', c'', H', ev', lt', q⟩ := back b H p
    exact ⟨e', _, _, .callRet entry rfl ev ev', by omega, q⟩
  | finished | reverted | stuck =>
    exact ⟨_, _, _, .callHalt entry rfl (by exact trivial) ev, by omega, halt _ _ (by exact trivial) p⟩

theorem ret (gas : 8 < k) (q : Q (.returned ⟨S, m, rd⟩) []) :
    SFunc.Ends R fs W ctx ⟨d :: S, m, rd⟩ .ret k Q :=
  ⟨_, _, _, .ret rfl, gas, q⟩

/-- A `REVERT`, when its data do not matter. -/
theorem revert (gas : 0 < k) (q : Q .stuck []) : SFunc.Ends R fs W ctx a (.last .revert) k Q :=
  ⟨_, _, _, .revertStuck, gas, q⟩

theorem undefined (gas : 0 < k) (q : Q .stuck []) : SFunc.Ends R fs W ctx a .undefined k Q :=
  ⟨_, _, _, .undefined, gas, q⟩

/-- A larger budget. -/
theorem more {k' : Nat} (ends : SFunc.Ends R fs W ctx a f k Q) (le : k ≤ k') :
    SFunc.Ends R fs W ctx a f k' Q := by
  obtain ⟨e, c, H, ev, lt, q⟩ := ends
  exact ⟨e, c, H, ev, by omega, q⟩

end Blanc.Lift.SFunc.Ends
