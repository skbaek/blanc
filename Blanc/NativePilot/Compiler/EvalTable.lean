import Blanc.NativePilot.Compiler.Blocks
import Lean.Elab.Command
import Lean.Elab.Tactic.ElabTerm
import Lean.ToExpr

/-!
# Naming the routines of a linked program

The linker works by evaluation, so a proof about one routine needs its code as a literal.
`declareRoutines` makes a table of them once. For the blocks of a program in the namespace `N` it
declares, for each label `x` that the linker keeps:

* `N.At.«x»`: the index of the routine;
* `N.Code.«x»`: its code, a literal in which every jump names its target `At.«y»`;
* `N.Lookup.«x»`: that the routine is there, as `table[At.«x»]? = some ⟨Code.«x», _⟩`;

and `N.table`, the list of all routines, with `N.link_table`: the linker gives these names and this
table. The kernel evaluates the linker for the last one and for nothing else. The label of the code
after call number `n` of a routine `f` is `$ret.f:n`.

`routine_lookup` proves `table[At.«x»]? = some ?r`.
-/

namespace Blanc.NativePilot.Compiler

open Jaune Lean Meta Elab Command

deriving instance ToExpr for PlainOp
deriving instance ToExpr for MessageOp
deriving instance ToExpr for HaltOp

private def bytesExpr (bs : Bytes) : Expr :=
  let byte := mkConst ``UInt8
  let lit (b : UInt8) : Expr :=
    let n := mkRawNatLit b.toNat
    mkApp3 (mkConst ``OfNat.ofNat [.zero]) byte n (mkApp (mkConst ``UInt8.instOfNat) n)
  bs.foldr (fun b rest => mkApp3 (mkConst ``List.cons [.zero]) byte (lit b) rest)
    (mkApp (mkConst ``List.nil [.zero]) byte)

private def nextOpExpr : NextOp → Expr
  | .plain op => mkApp (mkConst ``NextOp.plain) (toExpr op)
  | .message op => mkApp (mkConst ``NextOp.message) (toExpr op)
  | .push bs _ =>
    mkApp2 (mkConst ``NextOp.push) (bytesExpr bs) <|
      mkApp3 (mkConst ``Nat.le_of_ble_eq_true)
        (mkApp2 (mkConst ``List.length [.zero]) (mkConst ``UInt8) (bytesExpr bs)) (mkNatLit 32)
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
  | .dupn b => mkApp (mkConst ``NextOp.dupn) (toExpr b.toNat)
  | .swapn b => mkApp (mkConst ``NextOp.swapn) (toExpr b.toNat)
  | .exchange b => mkApp (mkConst ``NextOp.exchange) (toExpr b.toNat)

private def codeExpr (at_ : Nat → Expr) : FuncOpt → Expr
  | .last op => mkApp (mkConst ``FuncOpt.last) (toExpr op)
  | .next n f => mkApp2 (mkConst ``FuncOpt.next) (nextOpExpr n) (codeExpr at_ f)
  | .branch f g => mkApp2 (mkConst ``FuncOpt.branch) (codeExpr at_ f) (codeExpr at_ g)
  | .jumpIf i f => mkApp2 (mkConst ``FuncOpt.jumpIf) (at_ i) (codeExpr at_ f)
  | .call i => mkApp (mkConst ``FuncOpt.call) (at_ i)
  | .fallthrough => mkConst ``FuncOpt.fallthrough

/-- Declare the names, codes and lookups of the routines of `program`, a term for `link bs hot`
whose value is `linked`. -/
def declareRoutines (N : Name) (program : Term) (linked : Except String (List String × ProgOpt)) :
    CommandElabM Unit := do
  let (names, prog) ← match linked with
    | .ok linked => pure linked
    | .error reason => throwError reason
  let labels := names.toArray
  let define (name : Name) (type value : Expr) (hints : ReducibilityHints) : CommandElabM Unit :=
    liftCoreM <| addDecl <| .defnDecl
      { name, levelParams := [], type, value, hints, safety := .safe }
  let prove (name : Name) (type value : Expr) : CommandElabM Unit :=
    liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type, value }
  let at_ (i : Nat) : Expr := mkConst (N ++ `At ++ .mkSimple labels[i]!)
  for (label, i) in names.zipIdx do
    let name := N ++ `At ++ .mkSimple label
    define name (mkConst ``Nat) (mkNatLit i) .abbrev
    liftCoreM <| setReducibleAttribute name
  for (label, r) in names.zip prog.routines do
    define (N ++ `Code ++ .mkSimple label) (mkConst ``FuncOpt) (codeExpr at_ r.body) (.regular 1)
  let routine := mkConst ``RoutineOpt
  let entry (label : String) (r : RoutineOpt) : Expr :=
    mkApp2 (mkConst ``RoutineOpt.mk) (mkConst (N ++ `Code ++ .mkSimple label)) (toExpr r.entryDest)
  let all := (names.zip prog.routines).foldr (fun (label, r) rest =>
    mkApp3 (mkConst ``List.cons [.zero]) routine (entry label r) rest)
    (mkApp (mkConst ``List.nil [.zero]) routine)
  let table := mkConst (N ++ `table)
  define (N ++ `table) (mkApp (mkConst ``List [.zero]) routine) all (.regular 2)
  let get (i : Expr) : TermElabM Expr :=
    mkAppM ``GetElem?.getElem? #[table, i]
  for ((label, r), i) in (names.zip prog.routines).zipIdx do
    let some_ := mkApp2 (mkConst ``Option.some [.zero]) routine (entry label r)
    let type ← liftTermElabM do mkEq (← get (at_ i)) some_
    prove (N ++ `Lookup ++ .mkSimple label) type (← liftTermElabM (mkEqRefl some_))
  let labelsExpr := toExpr names
  let type ← liftTermElabM do
    let lhs ← Term.elabTermEnsuringType program
      (some (← mkAppM ``Except #[mkConst ``String, ← mkAppM ``Prod #[← inferType labelsExpr,
        mkConst ``ProgOpt]]))
    Term.synthesizeSyntheticMVarsNoPostponing
    let lhs ← instantiateMVars lhs
    mkEq lhs (← mkAppOptM ``Except.ok #[mkConst ``String, none,
      ← mkAppM ``Prod.mk #[labelsExpr, mkApp (mkConst ``ProgOpt.mk) table]])
  let some (_, lhs, _) := type.eq? | unreachable!
  prove (N ++ `link_table) type (← liftTermElabM (mkEqRefl lhs))

/-- `routine_table N := link bs hot` runs `declareRoutines`. -/
elab "routine_table " N:ident " := " program:term : command => do
  elabCommand (← `(run_cmd declareRoutines $(quote N.getId) (← `($program)) ($program)))

/-- Prove `table[At.«x»]? = some ?r` by `Lookup.«x»`. -/
elab "routine_lookup" : tactic => Tactic.withMainContext do
  let goal ← instantiateMVars (← Tactic.getMainTarget)
  let some found := goal.find? fun e =>
      match e.constName? with
      | some (.str (.str _ "At") _) => true
      | _ => false
    | throwError "routine_lookup: no label in the goal"
  let some (.str (.str N _) label) := found.constName? | unreachable!
  Tactic.closeMainGoalUsing `routine_lookup fun _ _ =>
    return mkConst (N ++ `Lookup ++ .mkSimple label)

end Blanc.NativePilot.Compiler
