import Blanc.Lift.DispatchKeys

/-! # Store keys derived from a fixed calldata word -/

namespace Blanc.Lift.BinaryDispatch

open Jaune Blanc.Chain Blanc.Lift.Keys

def calldataWord (ctx : CallContext) (offset : U256) : U256 :=
  Bytes.toU256 (ctx.calldata.sliceD offset.toNat 32 0)

/-- Track the word loaded at a fixed offset as the distinguished base
of the symbolic stack. No assumption on the calldata length is needed. -/
def calldataStep (offset : U256) : KeyStep
  | .plain .calldataload, ⟨.const i :: rest, a, b⟩ =>
      some ⟨(if i == offset then .base 0 else .top) :: rest, a, b⟩
  | n, a => kNext n a

theorem calldataStep_sound (ctx : CallContext) (offset : U256) :
    StepSound (calldataStep offset) (calldataWord ctx offset) ctx := by
  intro H s s' n a a' hk hm run
  unfold calldataStep at hk
  split at hk
  · rename_i i rest m0 m1
    cases Option.some.inj hk
    obtain ⟨⟨words, tail, before, vals⟩, low, high⟩ := hm
    cases vals with
    | cons head more =>
      rw [SVal.Matches] at head
      subst_vars
      obtain ⟨stack, mem, _⟩ := step_calldataload (by rw [before]; rfl) run
      refine ⟨⟨_ :: _, tail, by rw [stack]; rfl, .cons ?_ ?_⟩, ?_, ?_⟩
      · split
        · rename_i eq
          cases beq_iff_eq.mp eq
          rw [SVal.Matches, U256.add_zero]
          rfl
        · trivial
      · exact more.imp fun _ _ h => h.mono (fun _ p => List.mem_append_left _ p)
      · rw [mem]
        exact low.mono (fun _ p => List.mem_append_left _ p)
      · rw [mem]
        exact high.mono (fun _ p => List.mem_append_left _ p)
  · exact kNext_sound hk hm run

end Blanc.Lift.BinaryDispatch
