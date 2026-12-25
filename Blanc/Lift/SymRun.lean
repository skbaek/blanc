import Blanc.Lift.Eval
import Blanc.Lift.SymMem

/-!
# Symbolic execution of lifted code

`walk F f s` runs the tree `f` from the symbolic state `s` until it needs a person: a routine call, a
jump to another entry, a return, a message call, or an instruction whose addresses the facts `F` do
not settle. It forks at branches whose condition it cannot decide. `walk_sound` turns an evaluation
goal `SFunc.Ends` into one goal for each place where the walk stopped.
-/

namespace Blanc.Lift

open Jaune

/-- What an evaluation records: strings hashed and static calls. -/
abbrev Trace := List Act

/-- The code ends within the budget `k` in a way that `Q` accepts, given the end and what the
code hashed and called. -/
def SFunc.Ends (R : CallRule) (fs : List SFunc) (W : World) (ctx : CallContext) (a : Core)
    (f : SFunc) (k : Nat) (Q : End → Trace → Prop) : Prop :=
  ∃ e c H, SFunc.Eval R fs W ctx a f e c H ∧ c < k ∧ Q e H

namespace Sym

/-! ## States -/

/-- A state of the walk: the named part of the stack, the writes since the block began (newest
first, down to what was known at the start), the gas bound, and the strings hashed. -/
structure St where
  stack : List Exp
  writes : List Wr
  cost : Nat
  hashed : List Exp

/-- The memory `m` is the one the writes describe. -/
structure Shows (ρ : Env) (ws : List Wr) (m : Memory) : Prop where
  bytes : ∀ j, m.byteAt j = overlay ρ ws j
  size : m.size ≤ ρ.limit

def St.core (ρ : Env) (s : St) (m : Memory) : Core :=
  ⟨s.stack.map (Exp.den ρ) ++ ρ.tail, m, ρ.returnData⟩

def traceOf (ρ : Env) : List Exp → Trace
  | [] => []
  | s :: ss => .hash (s.str ρ) :: traceOf ρ ss

/-! ## One instruction -/

def natOf : Bytes → Nat → Nat
  | [], n => n
  | b :: bs, n => natOf bs (256 * n + b.toNat)

/-- The operation of an instruction with two operands and a fixed price. -/
def binOf : PlainOp → Option (Bin × Nat)
  | .eq => some (.eq, 3)
  | .lt => some (.lt, 3)
  | .gt => some (.gt, 3)
  | .slt => some (.slt, 3)
  | .sgt => some (.sgt, 3)
  | .and => some (.and, 3)
  | .or => some (.or, 3)
  | .xor => some (.xor, 3)
  | .signextend => some (.signextend, 5)
  | .byte => some (.byte, 3)
  | .add => some (.add, 3)
  | .sub => some (.sub, 3)
  | .mul => some (.mul, 5)
  | .div => some (.div, 5)
  | .sdiv => some (.sdiv, 5)
  | .mod => some (.mod, 5)
  | .smod => some (.smod, 5)
  | _ => none

def shiftOf : PlainOp → Option Bin
  | .shl => some .shl
  | .shr => some .shr
  | .sar => some .sar
  | _ => none

def readOf : PlainOp → Option Exp
  | .calldatasize => some .calldatasize
  | .callvalue => some .callvalue
  | .address => some .address
  | .returndatasize => some .returndatasize
  | _ => none

/-- A new word on the stack, if there is room for it. -/
def St.put (F : Facts) (s : St) (x : Exp) (S : List Exp) (c : Nat) : Option St :=
  bif Nat.blt S.length F.room then some { s with stack := x :: S, cost := s.cost + c } else none

/-- The bytes of a range of constant length. -/
def St.string (F : Facts) (s : St) (x : Exp) (n : Nat) : Option Exp :=
  bif F.capped depth x.base (x.off + n) then fetch F s.writes x.base x.off n else none

def St.store (F : Facts) (s : St) (x : Exp) (n : Nat) (str : Exp) (S : List Exp) (c : Nat) :
    Option St :=
  bif F.capped depth x.base (x.off + n) then
    some { s with stack := S, writes := ⟨x.base, x.off, n, str⟩ :: s.writes, cost := s.cost + c }
  else none

/-- `KECCAK256` of `n` bytes. -/
def St.hash (F : Facts) (s : St) (x : Exp) (n : Nat) (S : List Exp) : Option St :=
  match s.string F x n with
  | some str => St.put F { s with hashed := s.hashed ++ [str] } (.keccak str) S
      (30 + 6 * ceilDiv n 32)
  | none => none

def stepPlain (F : Facts) (op : PlainOp) (s : St) : Option St :=
  match binOf op with
  | some (o, c) => match s.stack with
    | x :: y :: S => s.put F (Exp.op o x y) S c
    | _ => none
  | none => match shiftOf op with
    | some o => match s.stack with
      | x :: y :: S => bif F.shifts then s.put F (Exp.op o x y) S 3 else none
      | _ => none
    | none => match readOf op with
      | some x => s.put F x s.stack 2
      | none => none

def step (F : Facts) (n : NextOp) (s : St) : Option St :=
  match n with
  | .push [] _ => bif F.push0 then s.put F (.lit 0) s.stack 2 else none
  | .push (b :: bs) _ => s.put F (.lit (natOf (b :: bs) 0)) s.stack 3
  | .plain .pop => match s.stack with
    | _ :: S => bif Nat.blt S.length F.room then some { s with stack := S, cost := s.cost + 2 }
      else none
    | _ => none
  | .plain (.dup i) => match s.stack[i.val]? with
    | some x => s.put F x s.stack 3
    | none => none
  | .plain (.swap i) => match Jaune.List.swap s.stack i.val with
    | some S => some { s with stack := S, cost := s.cost + 3 }
    | none => none
  | .plain .iszero => match s.stack with
    | x :: S => s.put F x.isz S 3
    | _ => none
  | .plain .not => match s.stack with
    | x :: S => s.put F x.inv S 3
    | _ => none
  | .plain .mload => match s.stack with
    | x :: S => match s.string F x 32 with
      | some v => s.put F v.joinS S 3
      | none => none
    | _ => none
  | .plain .mstore => match s.stack with
    | x :: v :: S => s.store F x 32 (.seg v 0 32 .nil) S 3
    | _ => none
  | .plain .keccak256 => match s.stack with
    | x :: .lit n :: S => s.hash F x (n % wordSize) S
    | _ => none
  | .plain .calldataload => match s.stack with
    | x :: S => s.put F (.calldata x) S 3
    | _ => none
  | .plain op => stepPlain F op s
  | _ => none

/-! ## The walk -/

/-- Where a walk stopped. `goto`: at a taken branch to the entry `i`. -/
inductive Out
  | leaf (s : St) (f : SFunc)
  | goto (s : St) (i : Nat)
  | fork (c : Exp) (zero succ : Out)

/-- Whether the condition of a branch is zero, when it is a constant. -/
def Exp.known : Exp → Option Bool
  | .lit n => some (Nat.beq (n % wordSize) 0)
  | _ => none

theorem Exp.known_sound (ρ : Env) {x : Exp} {b : Bool} (h : x.known = some b) :
    b = true ↔ x.den ρ = 0 := by
  cases x <;> simp only [Exp.known, Option.some.injEq, reduceCtorEq] at h
  subst h
  rw [Nat.beq_eq]
  constructor
  · intro zero
    apply U256.toNat_inj
    rw [Exp.den, U256.toNat_toU256, Nat.lowBits_eq]
    exact zero
  · intro zero
    have zero := congrArg U256.toNat zero
    rw [Exp.den, U256.toNat_toU256, Nat.lowBits_eq] at zero
    exact zero

def branchOn (c : Exp) (zero succ : Out) : Out :=
  match c.known with
  | some true => zero
  | some false => succ
  | none => .fork c zero succ

def walk (F : Facts) : SFunc → St → Out
  | .next n f, s => match step F n s with
    | some s' => walk F f s'
    | none => .leaf s (.next n f)
  | .dest f, s => walk F f { s with cost := s.cost + 1 }
  | .branch f g, s => match s.stack with
    | _ :: c :: S => branchOn c (walk F f { s with stack := S, cost := s.cost + 10 })
        (walk F g { s with stack := S, cost := s.cost + 10 })
    | _ => .leaf s (.branch f g)
  | .branchTo f i, s => match s.stack with
    | _ :: c :: S => branchOn c (walk F f { s with stack := S, cost := s.cost + 10 })
        (.goto { s with stack := S, cost := s.cost + 10 } i)
    | _ => .leaf s (.branchTo f i)
  | .jump i, s => match s.stack with
    | _ :: S => .goto { s with stack := S, cost := s.cost + 8 } i
    | _ => .leaf s (.jump i)
  | f, s => .leaf s f

/-- The condition, readable: `x` is not zero (`true`) or zero. -/
def Exp.Cond (ρ : Env) : Exp → Bool → Prop
  | .iszero x, b => x.Cond ρ !b
  | .bin .eq x y, true => x.den ρ = y.den ρ
  | .bin .eq x y, false => x.den ρ ≠ y.den ρ
  | .bin .sub x y, true => x.den ρ ≠ y.den ρ
  | .bin .sub x y, false => x.den ρ = y.den ρ
  | .bin .lt x y, true => (x.den ρ).toNat < (y.den ρ).toNat
  | .bin .lt x y, false => (y.den ρ).toNat ≤ (x.den ρ).toNat
  | .bin .gt x y, true => (y.den ρ).toNat < (x.den ρ).toNat
  | .bin .gt x y, false => (x.den ρ).toNat ≤ (y.den ρ).toNat
  | x, true => x.den ρ ≠ 0
  | x, false => x.den ρ = 0

theorem Exp.cond (ρ : Env) (x : Exp) : (x.Cond ρ true ↔ x.den ρ ≠ 0) ∧
    (x.Cond ρ false ↔ x.den ρ = 0) := by
  induction x with
  | iszero x ih =>
    simp only [Exp.Cond, Bool.not_true, Bool.not_false, Exp.den, U256.eqCheck_ne_zero_iff,
      U256.eqCheck_eq_zero_iff]
    exact ⟨ih.2, ih.1⟩
  | bin o x y _ _ =>
    cases o
    case eq => exact ⟨U256.eqCheck_ne_zero_iff.symm, U256.eqCheck_eq_zero_iff.symm⟩
    case lt =>
      refine ⟨U256.lt_iff_toNat_lt_toNat.symm.trans U256.ltCheck_ne_zero_iff.symm, ?_⟩
      exact Iff.trans (Nat.not_lt.symm.trans (not_congr U256.lt_iff_toNat_lt_toNat.symm))
        U256.ltCheck_eq_zero_iff.symm
    case gt =>
      refine ⟨U256.lt_iff_toNat_lt_toNat.symm.trans U256.gtCheck_ne_zero_iff.symm, ?_⟩
      exact Iff.trans (Nat.not_lt.symm.trans (not_congr U256.lt_iff_toNat_lt_toNat.symm))
        U256.gtCheck_eq_zero_iff.symm
    case sub =>
      have same : x.den ρ = y.den ρ ↔ x.den ρ - y.den ρ = 0 := by
        have hx := U256.toNat_lt (x.den ρ)
        have hy := U256.toNat_lt (y.den ρ)
        constructor
        · intro h
          apply U256.toNat_inj
          rw [h, U256.toNat_sub, Nat.lowBits_eq]
          change _ = 0
          omega
        · intro h
          have h := congrArg U256.toNat h
          rw [U256.toNat_sub, Nat.lowBits_eq] at h
          change _ = 0 at h
          apply U256.toNat_inj
          omega
      exact ⟨not_congr same, same⟩
    all_goals exact ⟨Iff.rfl, Iff.rfl⟩
  | _ => exact ⟨Iff.rfl, Iff.rfl⟩

/-- The goals that are left. -/
def Out.Goals (R : CallRule) (fs : List SFunc) (W : World) (ρ : Env) (k : Nat)
    (Q : End → Trace → Prop) : Out → Prop
  | .leaf s f => ∀ m, Shows ρ s.writes m → SFunc.Ends R fs W ρ.ctx (s.core ρ m) f (k - s.cost)
      fun e H => Q e (traceOf ρ s.hashed ++ H)
  | .goto s i => ∀ m, Shows ρ s.writes m → ∃ g, fs[i]? = some g ∧
      SFunc.Ends R fs W ρ.ctx (s.core ρ m) g (k - s.cost) fun e H => Q e (traceOf ρ s.hashed ++ H)
  | .fork c zero succ => (c.Cond ρ false → zero.Goals R fs W ρ k Q) ∧
      (c.Cond ρ true → succ.Goals R fs W ρ k Q)

end Sym

end Blanc.Lift
