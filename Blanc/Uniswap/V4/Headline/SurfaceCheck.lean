import Blanc.Uniswap.V4.Solvency
import Blanc.Chain.HistoryFrames
import Lean

/-!
# The machine check of an assurance surface

`#assurance_surface X` walks everything reachable from `X` by opening definitions (the type of
every name, the body of every definition, the constructors of every inductive type; never the
proof of a theorem). It lists the names the walk meets that Blanc defines, and the names it meets
in Jaune's frame-run modules, which hold Jaune's own vocabulary for one call's execution.
`#assert_surface_clean X` fails if the walk meets the point list or a view that walks every
instruction with bookkeeping (`viewNames`). `#frame_run_names X` prints the frame-run names alone.
-/

/-! ## 1. The check -/

namespace Blanc.V4.Headline.Surface

open Lean Elab Command

/-- Everything reachable from `root` by opening definitions, never proofs. -/
def reach (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => pure ()
    | some ci =>
      todo := todo ++ ci.type.getUsedConstants
      match ci with
      | .defnInfo d => todo := todo ++ d.value.getUsedConstants
      | .opaqueInfo d => todo := todo ++ d.value.getUsedConstants
      | .inductInfo i => todo := todo ++ i.ctors.toArray
      | .ctorInfo c => todo := todo.push c.induct
      | .recInfo r => todo := todo ++ r.all.toArray
      | _ => pure ()
  return seen

/-- The names that make up the project's list of points. -/
def pointNames : List Name :=
  [`Blanc.Chain.Point, `Jaune.History.points, `Jaune.History.Place, `Jaune.History.pt,
    `Jaune.History.world, `Jaune.History.Observed]

/-- Jaune's and Blanc's views of a frame run that walk every instruction with bookkeeping a
headline does not use, and the records built on them. -/
def viewNames : List Name :=
  [`Jaune.Frame.Run.Node, `Jaune.Frame.Run.Kept, `Jaune.Frame.Run.Located, `Jaune.Frame.Run.Visit,
    `Jaune.Frame.Run.Event, `Jaune.Frame.Run.eventsFrom, `Jaune.Frame.Run.events,
    `Jaune.Frame.Run.visits, `Jaune.Frame.Run.Visit.toKept?, `Jaune.Frame.Run.committedFrames,
    `Jaune.Frame.Run.descendantFrames, `Jaune.Frame.Run.retainedNodes, `Jaune.Frame.Run.frames,
    `Jaune.Frame.Run.Call, `Jaune.Frame.Run.calls, `Jaune.Frame.Run.keptCalls, `Jaune.TopLevel.Execution.frames,
    `Jaune.Block.BodyRecord.frames, `Jaune.History.frames, `Blanc.Chain.Spawn, `Blanc.Chain.spawnOf]

/-- The module that defines a name. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => env.mainModule

/-- A name a reader would open: a definition, an inductive type or an axiom, not a helper the
compiler made. -/
def readable (env : Environment) (n : Name) : Bool :=
  let helper := n.components.any fun c =>
    match c with
    | .str _ s => s.startsWith "_" || s.startsWith "match_" || s.startsWith "proof_" ||
        s.startsWith "inst" || s == "ctorIdx"
    | _ => true
  let kind := match env.find? n with
    | some (.defnInfo _) | some (.inductInfo _) | some (.opaqueInfo _) | some (.axiomInfo _) => true
    | _ => false
  kind && !helper && !isAuxRecursor env n && !isNoConfusion env n && !env.isProjectionFn n

/-- Jaune's own vocabulary for one call's execution lives in its `Jaune.FrameRun` modules; the
rest of what a surface reaches in Jaune is the EVM itself (instructions, gas, transactions,
blocks, forks). -/
def traceLayer (env : Environment) (all : NameSet) : Array Name :=
  (all.toList.filter fun n =>
    (`Jaune.FrameRun).isPrefixOf (moduleOf env n) && readable env n).toArray.qsort
      (·.toString < ·.toString)

/-- List the names Blanc defines in the assurance surface of a statement, by module, then the
names it reaches in Jaune's frame-run modules, and say whether the surface is clean. -/
elab "#assurance_surface " id:ident : command => do
  let env ← getEnv
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let all := reach env root
  let blanc := all.toList.filter fun n =>
    (`Blanc).isPrefixOf (moduleOf env n) && readable env n
  let modules := (blanc.map (moduleOf env)).eraseDups.toArray.qsort (·.toString < ·.toString)
  let mut out := s!"{root}: {blanc.length} names defined by Blanc, in {modules.size} modules\n"
  for m in modules do
    let names := (blanc.filter (moduleOf env · == m)).toArray.qsort (·.toString < ·.toString)
    out := out ++ s!"\n{m}\n"
    for n in names do
      out := out ++ s!"  {n}\n"
  let layer := traceLayer env all
  out := out ++ s!"\nJaune frame-run names reached: {layer.size}\n"
  for n in layer do
    out := out ++ s!"  {n}\n"
  let points := pointNames.filter all.contains
  let views := viewNames.filter all.contains
  out := out ++ s!"\nreaches the point list: {if points.isEmpty then "no" else s!"YES, {points}"}"
  out := out ++ s!"\nreaches an instruction-walking view: {if views.isEmpty then "no" else s!"YES, {views}"}"
  logInfo out

/-- The names a statement's surface reaches in Jaune's frame-run modules, on one line. Pinned
under `#guard_msgs` below, so the file fails if a headline starts to reach another. -/
elab "#frame_run_names " id:ident : command => do
  let env ← getEnv
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  logInfo (" ".intercalate ((traceLayer env (reach env root)).toList.map toString))

/-- Fail if the assurance surface of a statement reaches the point list or an
instruction-walking view. -/
elab "#assert_surface_clean " id:ident : command => do
  let env ← getEnv
  let root ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
  let all := reach env root
  let points := pointNames.filter all.contains
  let views := viewNames.filter all.contains
  unless points.isEmpty && views.isEmpty do
    throwError "the assurance surface of {root} reaches {points.length} of the {pointNames.length} point-list names and {views.length} of the {viewNames.length} view names"

end Blanc.V4.Headline.Surface
