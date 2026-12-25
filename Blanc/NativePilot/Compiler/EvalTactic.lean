import Blanc.Lift.Quiet
import Blanc.NativePilot.Compiler.Eval
import Jaune.WordBits
import Jaune.WordFacts

/-!
# Stepping through native code by hand

`quiet_step` runs the next instruction of an evaluation goal whose state is written out, and
`quiet_steps` goes on while it can. It stops at a jump, a halt, a `KECCAK256` and a message call, and
at an instruction whose premise it cannot settle. A fork's opcodes come from the context, as facts
like `ctx.block.rules.opcodes.clz = true`. `words` puts the words of the goal into normal form: a
word that counts something is `Nat.toU256 n`.
-/

namespace Blanc.NativePilot.Compiler

open Jaune Blanc.Lift Lean Meta Simp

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

theorem FuncOpt.Eval.stuck {R : CallRule} {rs : List RoutineOpt} {W : World} {ctx : CallContext}
    {i c : Nat} {a : Core} {f : FuncOpt} {H : List Act}
    (ev : FuncOpt.Eval R rs W ctx i a f .stuck c H) : FuncOpt.Eval R rs W ctx i a f .stuck 0 [] :=
  ev.forget trivial

/-- `BYTE`: byte `x` of `y`, from the front. -/
theorem quiet_byte {W : World} {ctx : CallContext} {a : Core} {S : List U256} {x y : U256}
    (stack : a.stack = x :: y :: S) (room : S.length < 1024) :
    Quiet W ctx a (.plain .byte) 3
      { a with stack := (List.getD y.toBytes x.toNat 0).toU256 :: S } :=
  Quiet.binary (f := fun x y => (List.getD y.toBytes x.toNat 0).toU256) rfl rfl stack room

/-! ## Words that count something -/

theorem zero_word : (0 : U256) = Nat.toU256 0 := rfl

theorem byte_word (b : UInt8) : b.toU256 = Nat.toU256 b.toNat :=
  U256.toNat_inj _ _ <| by
    rw [UInt8.toNat_toU256, U256.toNat_toU256_of_lt (Nat.lt_trans b.toNat_lt (by omega))]

theorem toU256_shiftLeft {n : Nat} (small : n < 2 ^ 256) (k : Nat) :
    Nat.toU256 n <<< k = Nat.toU256 (n * 2 ^ k) := by
  apply U256.toNat_inj
  rw [U256.toNat_shiftLeft, U256.toNat_toU256_of_lt small, U256.toNat_toU256, Nat.shiftLeft_eq]
  rfl

theorem toU256_shiftRight {n : Nat} (small : n < 2 ^ 256) (k : Nat) :
    Nat.toU256 n >>> k = Nat.toU256 (n / 2 ^ k) := by
  apply U256.toNat_inj
  rw [U256.toNat_shiftRight, U256.toNat_toU256_of_lt small, U256.toNat_toU256_of_lt
    (Nat.lt_of_le_of_lt (Nat.div_le_self ..) small), Nat.shiftRight_eq_div_pow]

/-- Close `S.length < 1024` for a stack that is written out. -/
macro "stack_room" : tactic => `(tactic| first
  | omega
  | (dsimp only [List.length_cons, List.length_nil]; omega))

/-- Settle an instruction by a fact of `Blanc/Lift/Quiet.lean`: its premises are what the stack
holds, what the fork has, and room on the stack. -/
macro "quiet_by " fact:ident : tactic => `(tactic|
  focus (apply $fact; all_goals first | rfl | assumption | exact List.cons_ne_nil _ _ | stack_room))

/-- Write the state out again after a step. -/
macro "tidy" : tactic => `(tactic|
  try dsimp only [List.set, Fin.isValue, Fin.val_zero, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    zero_word, pushedWord, literalToNat])

/-- The fact of `Blanc/Lift/Quiet.lean` that describes an instruction. -/
private def factFor? (n : Expr) : Option Name :=
  match n.getAppFnArgs with
  | (``NextOp.push, #[bytes, _]) =>
    if bytes.isAppOf ``List.nil then some ``Quiet.push0 else some ``Quiet.push
  | (``NextOp.plain, #[op]) =>
    match op.getAppFn.constName? with
    | some (.str _ name) =>
      match name with
      | "pop" => some ``Quiet.pop
      | "dup" => some ``Quiet.dup
      | "swap" => some ``Quiet.swap
      | "mload" => some ``Quiet.mload
      | "mstore" => some ``Quiet.mstore
      | "mstore8" => some ``Quiet.mstore8
      | "mcopy" => some ``Quiet.mcopy
      | "calldataload" => some ``Quiet.calldataload
      | "calldatacopy" => some ``Quiet.calldatacopy
      | "calldatasize" => some ``Quiet.calldatasize
      | "callvalue" => some ``Quiet.callvalue
      | "msize" => some ``Quiet.msize
      | "clz" => some ``Quiet.clz
      | "byte" => some ``quiet_byte
      | "iszero" | "not" => some ``Quiet.unary
      | "add" | "mul" | "sub" | "div" | "mod" | "lt" | "gt" | "eq" | "and" | "or" | "xor" | "shl"
      | "shr" => some ``Quiet.binary
      | _ => none
    | _ => none
  | _ => none

/-- Run one instruction that is neither a jump, a hash nor a call. -/
elab "quiet_step" : tactic => Elab.Tactic.withMainContext do
  let goal ← instantiateMVars (← Elab.Tactic.getMainTarget)
  let some fact := (goal.find? (·.isAppOfArity ``FuncOpt.next 2)).bind fun f => factFor? f.appFn!.appArg!
    | throwError "quiet_step: no plain instruction comes next"
  Elab.Tactic.evalTactic (← `(tactic| (
    apply FuncOpt.Eval.next
    quiet_by $(mkIdent fact)
    tidy)))

/-- Run on to the next jump, hash, call or halt. -/
macro "quiet_steps" : tactic => `(tactic| repeat quiet_step)

/-- Start on an evaluation that ends as `stuck`, whatever its gas and its acts. -/
macro "stuck_start" : tactic => `(tactic| apply FuncOpt.Eval.stuck)

/-- Start on an evaluation; its gas and its acts are compared with the goal at the end. -/
macro "eval_start" : tactic => `(tactic| apply FuncOpt.Eval.weaken)

/-- Compute with words `Nat.toU256 n`, as long as `omega` sees that nothing wraps. -/
macro "words" : tactic => `(tactic|
  simp (disch := omega) only [pushedWord, literalToNat, byte_word, Nat.toU256_add_toU256,
    Nat.toU256_mul_toU256, Nat.toU256_sub_toU256, U256.toNat_toU256_of_lt])

theorem ceilDiv_le {n k : Nat} (le : n ≤ 32 * k) : ceilDiv n 32 ≤ k := by
  unfold ceilDiv
  split <;> omega

/-- Compare the gas of a stretch with its bound. For a hash or a copy, give a bound on the number
of words before, by `ceilDiv_le`. -/
macro "gas" : tactic => `(tactic| (
  simp only [Gas.veryLow, Gas.low, Gas.base, ← Nat.add_assoc, Nat.reduceAdd]
  omega))

/-- A conditional jump that is not taken, on a word that is zero for a reason. -/
theorem FuncOpt.Eval.pass {R : CallRule} {rs : List RoutineOpt} {W : World} {ctx : CallContext}
    {i j k : Nat} {w : U256} {S : List U256} {m : Memory} {data : Bytes} {f : FuncOpt} {e : End}
    {H : List Act} (zero : w = 0) (room : S.length + 1 < 1024)
    (rest : FuncOpt.Eval R rs W ctx i ⟨S, m, data⟩ f e k H) :
    FuncOpt.Eval R rs W ctx i ⟨w :: S, m, data⟩ (.jumpIf j f) e (13 + k) H :=
  .jumpIfZero (congrArg (· :: S) zero) room rest

/-- A conditional jump that is taken. -/
theorem FuncOpt.Eval.take {R : CallRule} {rs : List RoutineOpt} {W : World} {ctx : CallContext}
    {i j k : Nat} {w : U256} {S : List U256} {m : Memory} {data : Bytes} {f g : FuncOpt} {e : End}
    {H : List Act} (nonzero : w ≠ 0) (lookup : rs[j]? = some ⟨g, true⟩) (room : S.length + 1 < 1024)
    (rest : FuncOpt.Eval R rs W ctx j ⟨S, m, data⟩ g e k H) :
    FuncOpt.Eval R rs W ctx i ⟨w :: S, m, data⟩ (.jumpIf j f) e (14 + k) H :=
  .jumpIfSucc nonzero rfl room lookup rfl rest

/-- Go past a conditional jump, by a proof that its condition is zero. -/
macro "pass " zero:term : tactic => `(tactic| (
  apply FuncOpt.Eval.pass $zero
  focus stack_room))

/-- Take a conditional jump, by a proof that its condition is not zero and the target's lookup. -/
macro "take " nonzero:term " to " lookup:term : tactic => `(tactic| (
  apply FuncOpt.Eval.take $nonzero $lookup
  focus stack_room))

/-- Jump, by the target's lookup. -/
macro "go " lookup:term : tactic => `(tactic| (
  apply FuncOpt.Eval.call_ $lookup rfl
  focus stack_room))

/-- Fall into the next routine, by its lookup. -/
macro "fall " lookup:term : tactic => `(tactic| apply FuncOpt.Eval.fallthrough $lookup)

/-- Run a `KECCAK256`. -/
macro "hash_step" : tactic => `(tactic| (
  apply FuncOpt.Eval.keccak
  focus rfl
  quiet_by Quiet.keccak256
  tidy))

end Blanc.NativePilot.Compiler
