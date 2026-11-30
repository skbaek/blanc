import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers
import Blanc.Lift.NextTrace

/-! # Concrete stack effects along read-only packet guard traces -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- Eliminate a straight-line read-only step using the concrete stack and memory
equalities returned by the shared instruction lemmas. -/
macro "step_hook_read" : tactic => do
  let trace := Lean.mkIdent `trace
  let stack := Lean.mkIdent `stack
  let memory := Lean.mkIdent `memory
  `(tactic|
    (obtain ⟨_, _, _, run, tail⟩ := $trace
     first
     | have effect := step_push run
       rw [($stack)] at effect
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_caller run
       rw [($stack)] at effect
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_dup (by rw [($stack)]; rfl) run
       rw [($stack)] at effect
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_swap $stack rfl run
       simp only [fin16_0, fin16_1, fin16_2, fin16_3, fin16_4, fin16_5, fin16_6, fin16_7, fin16_8, fin16_9, List.set] at effect
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_binary rfl $stack run
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_binary_shift rfl $stack run
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_mload $stack run
       rw [Memory.wordAt_eq_of_byteEq $memory] at effect
       replace $stack := effect.1
       replace $memory := Memory.byteEq_trans effect.2.1 $memory
     clear run
     replace $trace := tail))

/-- `step_hook_read` extended with `ISZERO`-style unary steps and `POP`, tried before `MLOAD`.
Guard traces with sign and permission tests use this order; the read paths keep
`step_hook_read`, whose order their elaboration budget depends on. -/
macro "step_hook_guard" : tactic => do
  let trace := Lean.mkIdent `trace
  let stack := Lean.mkIdent `stack
  let memory := Lean.mkIdent `memory
  `(tactic|
    (obtain ⟨_, _, _, run, tail⟩ := $trace
     first
     | have effect := step_push run
       rw [($stack)] at effect
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_caller run
       rw [($stack)] at effect
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_dup (by rw [($stack)]; rfl) run
       rw [($stack)] at effect
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_swap $stack rfl run
       simp only [fin16_0, fin16_1, fin16_2, fin16_3, fin16_4, fin16_5, fin16_6, fin16_7, fin16_8, fin16_9, List.set] at effect
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_binary rfl $stack run
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_binary_shift rfl $stack run
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_unary rfl $stack run
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_pop $stack run
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_mload $stack run
       rw [Memory.wordAt_eq_of_byteEq $memory] at effect
       replace $stack := effect.1
       replace $memory := Memory.byteEq_trans effect.2.1 $memory
     clear run
     replace $trace := tail))

end Blanc.Lift.UniswapV4.PoolManager
