import Blanc.Lift.Quiet
import Blanc.NativePilot.Compiler.Eval

/-!
# Stepping through native code by hand

`quiet_step` runs the next instruction of an evaluation goal whose state is written out, and
`quiet_steps` goes on while it can. It stops at a jump, a halt, a `KECCAK256` and a message call, and
at an instruction whose premise it cannot settle. A fork's opcodes come from the context, as facts
like `ctx.block.rules.opcodes.clz = true`. `words` puts the words of the goal into normal form: a
word that counts something is `Nat.toU256 n`.
-/

namespace Blanc.NativePilot.Compiler

open Jaune Lean Meta Simp

private partial def bytesValue? (e : Expr) (acc : Nat) : MetaM (Option Nat) := do
  match e.getAppFnArgs with
  | (``List.nil, _) => return some acc
  | (``List.cons, #[_, b, rest]) =>
    let some b ← getUInt8Value? b | return none
    bytesValue? rest (256 * acc + b.toNat)
  | _ => return none

/-- The word that a `PUSH` writes, as `Nat.toU256` of a numeral. -/
dsimproc_decl pushedWord (Bytes.toU256 _) := fun e => do
  let some n ← bytesValue? e.appArg! 0 | return .continue
  return .done (mkApp (mkConst ``Nat.toU256) (mkNatLit n))

/-- The number that a literal word stands for. -/
dsimproc_decl literalToNat (U256.toNat (Nat.toU256 _)) := fun e => do
  let some n ← getNatValue? e.appArg!.appArg! | return .continue
  return .done (mkNatLit (n % 2 ^ 256))

/-- Close `S.length < 1024` for a stack that is written out. -/
macro "stack_room" : tactic => `(tactic| first
  | omega
  | (simp only [List.length_cons, List.length_nil]; omega))

/-- Run one instruction that is neither a jump, a hash nor a call. -/
macro "quiet_step" : tactic => `(tactic| (
  first
  | refine .next (Quiet.push (List.cons_ne_nil _ _) (by stack_room)) ?_
  | refine .next (Quiet.push0 (by assumption) (by stack_room)) ?_
  | refine .next (Quiet.pop rfl (by stack_room)) ?_
  | refine .next (Quiet.dup rfl (by stack_room)) ?_
  | refine .next (Quiet.swap rfl) ?_
  | refine .next (Quiet.mstore rfl) ?_
  | refine .next (Quiet.mload rfl (by stack_room)) ?_
  | refine .next (Quiet.calldataload rfl (by stack_room)) ?_
  | refine .next (Quiet.clz (by assumption) rfl (by stack_room)) ?_
  | refine .next (Quiet.unary rfl rfl rfl (by stack_room)) ?_
  | refine .next (Quiet.binary rfl rfl rfl (by stack_room)) ?_
  | refine .next (Quiet.binary rfl (by assumption) rfl (by stack_room)) ?_
  | refine .next (Quiet.calldatacopy rfl) ?_
  | refine .next (Quiet.mcopy (by assumption) rfl) ?_
  | refine .next (Quiet.mstore8 rfl) ?_
  | refine .next (Quiet.calldatasize (by stack_room)) ?_
  | refine .next (Quiet.callvalue (by stack_room)) ?_
  | refine .next (Quiet.msize (by stack_room)) ?_
  dsimp only))

/-- Run on to the next jump, hash, call or halt. -/
macro "quiet_steps" : tactic => `(tactic| repeat quiet_step)

/-- Run a `KECCAK256`. -/
macro "hash_step" : tactic => `(tactic| (
  refine .keccak rfl (Quiet.keccak256 rfl (by stack_room)) ?_
  dsimp only))

end Blanc.NativePilot.Compiler
