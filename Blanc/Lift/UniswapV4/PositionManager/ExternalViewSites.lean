import Blanc.Lift.UniswapV4.PositionManager.CallSites
import Blanc.Lift.SpinePredTable
import Blanc.Chain.Slots

/-! # External-call sites of the deployed position manager's views -/

namespace Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites

open Jaune Blanc.Chain Blanc.Lift

inductive View
  | tokenURI
  | positionLiquidity

def View.selector : View → Nat
  | .tokenURI => Blanc.Chain.selector "tokenURI(uint256)"
  | .positionLiquidity => Blanc.Chain.selector "getPositionLiquidity(uint256)"

def View.site : View → Nat
  | .tokenURI => 0x1fcd
  | .positionLiquidity => 0x2f3d

private def View.entries : View → List Nat
  | .tokenURI => [6, 24, 105, 114, 116, 118, 129, 191, 199, 200, 241, 364]
  | .positionLiquidity =>
    [6, 81, 116, 118, 142, 143, 160, 161, 226, 227, 228, 229, 230, 231, 258, 259, 260, 340]

/-- The only message operation in an external view is the listed static call. Neither
view executes a persistent or transient store in its own frame. -/
def allowed (site pc : Nat) (op : Option Op) : Bool :=
  match op with
  | some (.next (.message .staticcall)) => pc == site
  | some (.next (.message _)) | some (.next (.plain .sstore)) | some (.next (.plain .tstore)) =>
    false
  | _ => true

private def allowedAt (site pc : Nat) := allowed site pc (CallSites.decT pc)

private theorem prologue_checked (view : View) :
    CallSites.selectorPrologue.all (allowedAt view.site) = true := by
  cases view <;> decide +kernel

private theorem short_checked (view : View) :
    scanInB (fun p _ => allowedAt view.site p) CallSites.shortK
      (treeScan cert.entries 0x0e [] t_000e_c1) = true := by
  cases view <;> decide +kernel

private theorem short_closed (view : View) :
    scanClosedB cert (fun p _ => allowedAt view.site p) CallSites.shortK = true := by
  cases view <;> decide +kernel

private theorem dispatch_checked (view : View) :
    checkNodeD CallSites.decT cert.entries 0 0x28 [.const view.selector.toU256] CallSites.tail28 =
      true := by
  cases view <;> decide +kernel

private theorem dispatch_scanned (view : View) :
    scanInB (fun p _ => allowedAt view.site p) view.entries
      (treeScan cert.entries 0x28 [.const view.selector.toU256] CallSites.tail28) = true := by
  cases view <;> decide +kernel

private theorem dispatch_closed (view : View) :
    scanClosedB cert (fun p _ => allowedAt view.site p) view.entries = true := by
  cases view <;> decide +kernel

/-- Every instruction on either view's spine falls in its checked instruction set. -/
theorem external_view_spine (view : View) {F x : Frame.Run.Node}
    (hc : F.start.context.code = code) (hp : F.start.pc = 0) (hs : F.start.state.stack = [])
    (selected : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = view.selector.toU256)
    (hx : x ∈ Frame.Run.spine F.run) :
    allowed view.site x.start.pc (x.start.context.code.getOp x.start.pc) = true := by
  rw [spine_context_of_mem hx, hc, ← CallSites.decT_apply]
  apply CallSites.selector_spine (Q := fun p => allowedAt view.site p = true)
    (List.all_eq_true.mp (prologue_checked view)) _ _ hc hp hs selected x hx
  · exact fun _ => CallSites.short_scan (short_checked view) (short_closed view)
  · intro _ hcode hpc _ hst
    exact CallSites.dispatch_scan (checkNode_of_fast codeTrie (dispatch_checked view))
      (dispatch_scanned view) (dispatch_closed view) hcode hpc hst

/-- Every child of a view frame is spawned at that view's static-call site. -/
theorem external_view_spawn (view : View) {F x : Frame.Run.Node} {s : Spawn}
    (hc : F.start.context.code = code) (hp : F.start.pc = 0) (hs : F.start.state.stack = [])
    (selected : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = view.selector.toU256)
    (hx : x ∈ Frame.Run.spine F.run) (spawn : nodeSpawn x = some s) :
    x.start.pc = view.site ∧
      x.start.context.code.getOp x.start.pc = some (.next (.message .staticcall)) := by
  obtain ⟨op, hOp⟩ := nodeSpawn_getOp spawn
  have permitted := external_view_spine view hc hp hs selected hx
  rw [hOp] at permitted
  have static : op = .staticcall := by cases op <;> first | rfl | cases permitted
  subst op
  exact ⟨beq_iff_eq.mp permitted, hOp⟩

/-- A straight-line step's successor PC, instruction PC and opcode. -/
abbrev ViewStep := Nat × Nat × NextOp

def predecessorTable (steps : List ViewStep) : List (Nat × Nat) :=
  steps.map fun (q, p, _) => (q, p)

def checkViewSteps (steps : List ViewStep) : Bool :=
  steps.all fun (q, p, op) => decide
    (q ≠ 0 ∧ (predecessorTable steps).lookup q = some p ∧ jumpable code q = false ∧
      nextAtD CallSites.decT p op = true)

/-- A checked step describes the actual predecessor at a non-jump destination. -/
theorem view_predecessor_step {steps : List ViewStep}
    (tableChecked : startsAllAt (tablePredecessorAt (predecessorTable steps)) 0
      (starts code.data.toList 0) code.data.toList = true)
    (stepsChecked : checkViewSteps steps = true)
    {F x : Frame.Run.Node} {p q : Nat} {op : NextOp}
    (codeEq : F.start.context.code = code) (entry : F.start.pc = 0)
    (member : x ∈ Frame.Run.spine F.run) (site : x.start.pc = q)
    (named : (q, p, op) ∈ steps) :
    ∃ y ∈ Frame.Run.spine F.run, y.start.pc = p ∧
      NextOp.Run y.start.context y.start.state op x.start.state := by
  obtain ⟨nonzero, lookup, noJump, opcode⟩ :=
    of_decide_eq_true (List.all_eq_true.mp stepsChecked _ named)
  obtain ⟨y, hy, next, pc, cy⟩ := spine_predecessor_of_table CallSites.code_startClosed
    tableChecked codeEq entry member site nonzero lookup noJump
  have decoded : y.start.context.code.getOp y.start.pc = some (.next op) := by
    rw [cy, pc]
    exact CallSites.op_next opcode
  exact ⟨y, hy, pc, (parentNext_nextOp decoded next).1.toNextOpRun⟩

end Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites
