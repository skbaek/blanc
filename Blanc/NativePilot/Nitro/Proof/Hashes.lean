import Blanc.NativePilot.Nitro.Proof.Walk

/-!
# The native program's two hash functions

`state` hashes a machine that has stopped, `start` one that starts. Neither reads the world.
-/

namespace Blanc.NativePilot.Nitro

open Jaune Blanc.Lift Blanc.NativePilot.Compiler

variable {R : CallRule} {W : World} {ctx : CallContext} {S : List U256} {rd : Bytes} {k L : Nat}
  {Q : End → Trace → Prop} {m : Memory}

/-- The word of the call's input at `i`. -/
abbrev input (ctx : CallContext) (i : Nat) : U256 :=
  Bytes.toU256 (ctx.calldata.sliceD (Nat.toU256 i).toNat 32 0)

theorem state_ends (set : Setting ctx L) (room : S.length + 40 ≤ 1024) (size : m.size ≤ L)
    (gas : 1000 < k) (status : input ctx 132 = Nat.toU256 1) :
    SFunc.Ends R trees W ctx ⟨S, m, rd⟩ Tree.«state» k Q := by
  native_reach
  all_goals trace_state
  · rw [status]
    native_run
    all_goals trace_state
    all_goals sorry
  all_goals sorry

theorem start_ends (set : Setting ctx L) (room : S.length + 40 ≤ 1024) (size : m.size ≤ L)
    (gas : 1000 < k) :
    SFunc.Ends R trees W ctx ⟨S, m, rd⟩ Tree.«start» k Q := by
  native_run
  all_goals trace_state
  all_goals sorry

end Blanc.NativePilot.Nitro
