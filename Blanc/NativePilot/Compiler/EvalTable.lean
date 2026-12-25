import Blanc.NativePilot.Compiler.Blocks
import Blanc.NativePilot.Compiler.EvalLift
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

It also declares the trees of `Blanc/NativePilot/Compiler/EvalLift.lean`:

* `N.Tree.«x»`: the tree of the routine `x`, and `N.TreeAt.«x»`: `trees[At.«x»]? = some Tree.«x»`;
* `N.Back.«x»`: if `x` goes back to one of several callers, the tree from that place on, where the
  routine is cut, `N.BackAt.«x»` its index and `N.BackTree.«x»` that it is there;
* `N.trees`, all trees, with `N.trees_fit : FitsAll table trees`.

`routine_lookup` proves `table[At.«x»]? = some ?r`.
-/

namespace Blanc.NativePilot.Compiler

open Jaune Blanc.Lift Lean Meta Elab Command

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

/-- Where the code `f` begins to look at the number of the caller, if it does: the place in the code
of the comparison before the first jump to a caller. `isCaller j` says that routine `j` is the code
after a call, and `falls` that the next routine is. -/
def backAt (isCaller : Nat → Bool) (falls : Bool) (f : FuncOpt) : Option Nat := Id.run do
  let mut nodes : Array FuncOpt := #[]
  let mut rest := f
  repeat
    nodes := nodes.push rest
    match rest with
    | .next _ g | .jumpIf _ g => rest := g
    | _ => break
  let isNext (k : Nat) (p : NextOp → Bool) : Bool :=
    match nodes[k]? with
    | some (.next n _) => p n
    | _ => false
  for k in [0:nodes.size] do
    if let some (.jumpIf j g) := nodes[k]? then
      let last := match g with
        | .fallthrough => falls
        | _ => false
      if isCaller j || last then
        let test := k - 1
        if k ≥ 2 && isNext test (· == .plain .iszero) && isNext (k - 2) (· == .plain (.dup 0)) then
          return some (k - 2)
        let pushed := k ≥ 2 && isNext (k - 2) fun n => n matches .push ..
        if k ≥ 3 && pushed && isNext test (· == .plain .eq) &&
            isNext (k - 3) (· == .plain (.dup 0)) then return some (k - 3)
        if pushed && isNext test (· == .plain .xor) then return some (k - 2)
        return some k
  return none

/-- The tree of the code `f`, with `falls` for the next routine and the cut at `back`, a place in the
code and an index. -/
private def treeExpr (falls : Expr) : (back : Option (Nat × Nat)) → FuncOpt → MetaM Expr
  | some (0, k), _ => return jump k
  | back, f => do
    let back := back.map fun (n, k) => (n - 1, k)
    match f with
    | .last op => return mkApp (mkConst ``SFunc.last) (toExpr op)
    | .next n f => return mkApp2 (mkConst ``SFunc.next) (nextOpExpr n) (← treeExpr falls back f)
    | .jumpIf j f =>
      return target (mkApp2 (mkConst ``SFunc.branchTo) (← treeExpr falls back f) (mkNatLit j))
    | .call j => return jump j
    | .fallthrough => return falls
    | .branch .. => throwError "routine_table: a linked program has no local branches"
where
  target (e : Expr) : Expr := mkApp2 (mkConst ``SFunc.next) (nextOpExpr pushTarget) e
  jump (j : Nat) : Expr := target (mkApp (mkConst ``SFunc.jump) (mkNatLit j))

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

/-- Declare the trees of the routines that `declareRoutines` has declared. -/
def declareTrees (N : Name) (linked : Except String (List String × ProgOpt)) :
    CommandElabM Unit := do
  let (names, prog) ← match linked with
    | .ok linked => pure linked
    | .error reason => throwError reason
  let labels := names.toArray
  let tree := mkConst ``SFunc
  -- The walk evaluates the trees while it looks for its way, so they are compiled.
  let define (name : Name) (type value : Expr) : CommandElabM Unit :=
    liftCoreM <| addAndCompile <| .defnDecl
      { name, levelParams := [], type, value, hints := .regular 1, safety := .safe }
  let prove (name : Name) (type value : Expr) : CommandElabM Unit :=
    liftCoreM <| addDecl <| .thmDecl { name, levelParams := [], type, value }
  let isCaller (j : Nat) : Bool := (labels[j]?.getD "").startsWith "$ret."
  let mut cuts : Array String := #[]
  let mut backs : Array Expr := #[]
  let mut falls := mkConst ``SFunc.undefined
  let mut trees : List Expr := []
  for ((label, r), i) in (names.zip prog.routines).zipIdx.reverse do
    let back := (backAt isCaller (isCaller (i + 1)) r.body).map (·, labels.size + cuts.size)
    let x := N ++ `Tree ++ .mkSimple label
    define x tree (mkApp (mkConst ``SFunc.dest)
      (← liftTermElabM (treeExpr falls back r.body)))
    if let some (n, k) := back then
      let mut rest := r.body
      for _ in [0:n] do
        match rest with
        | .next _ f | .jumpIf _ f => rest := f
        | _ => pure ()
      let y := N ++ `Back ++ .mkSimple label
      define y tree (← liftTermElabM (treeExpr falls none rest))
      let at_ := N ++ `BackAt ++ .mkSimple label
      define at_ (mkConst ``Nat) (mkNatLit k)
      liftCoreM <| setReducibleAttribute at_
      cuts := cuts.push label
      backs := backs.push (mkConst y)
    falls := mkConst x
    trees := falls :: trees
  let all := (trees ++ backs.toList).foldr (mkApp3 (mkConst ``List.cons [.zero]) tree · ·)
    (mkApp (mkConst ``List.nil [.zero]) tree)
  let list := mkConst (N ++ `trees)
  define (N ++ `trees) (mkApp (mkConst ``List [.zero]) tree) all
  let lookup (name at_ : Name) (x : Expr) : CommandElabM Unit := do
    let some_ := mkApp2 (mkConst ``Option.some [.zero]) tree x
    let type ← liftTermElabM do mkEq (← mkAppM ``GetElem?.getElem? #[list, mkConst at_]) some_
    prove name type (← liftTermElabM (mkEqRefl some_))
  for (label, x) in names.zip trees do
    lookup (N ++ `TreeAt ++ .mkSimple label) (N ++ `At ++ .mkSimple label) x
  for (label, x) in cuts.zip backs do
    lookup (N ++ `BackTree ++ .mkSimple label) (N ++ `BackAt ++ .mkSimple label) x
  let table := mkConst (N ++ `table)
  prove (N ++ `trees_fit) (mkApp2 (mkConst ``FitsAll) table list) <|
    mkApp3 (mkConst ``fitsAll_sound) table list (← liftTermElabM (mkEqRefl (mkConst ``Bool.true)))

/-- `routine_table N := link bs hot` runs `declareRoutines` and `declareTrees`. -/
elab "routine_table " N:ident " := " program:term : command => do
  elabCommand (← `(run_cmd declareRoutines $(quote N.getId) (← `($program)) ($program)))
  elabCommand (← `(run_cmd declareTrees $(quote N.getId) ($program)))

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
