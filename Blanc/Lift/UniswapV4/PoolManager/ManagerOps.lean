import Blanc.Lift.UniswapV4.PoolManager.Lift
import Blanc.Lift.UniswapV4.PoolManager.CodeBridge
import Blanc.Lift.SpineOps
import Jaune.FrameRun.Entered

/-!
# J9: the PoolManager runtime never executes `SELFDESTRUCT`, `DELEGATECALL` or `CALLCODE`

The certificate names only `CALL` and `STATICCALL` among message operations (`cert_messages`,
which also excludes the `CREATE` family) and no `SELFDESTRUCT` among halting operations
(`cert_halts`), both decided in the kernel. Through the spine-indexed lift
(`Blanc.Lift.lift_spine_ops`) every operation a stopping PoolManager frame executes itself is
then neither of the three (`spine_noDelegateOrDestruct`), and so is every operation executed
directly in a stopping PoolManager frame nested at any depth of a run
(`nested_noDelegateOrDestruct`) or in the frame of any kept store (`kept_noDelegateOrDestruct`).

Over the statements' code name (`code_eq_managerCode`), `managerFrame_noDelegateOrDestruct`
states J9 in the shape of the interface's `ManagerFrame` (`code`, `entered`) with
`Frame.rawFinished F.exit = true`.

Limit: the frame's own steps only, of frames that stop (finished or reverted). That a frame
running as the manager runs `managerCode` is the history's (`ManagerFrame.code`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- No tree of the PoolManager certificate has a `SELFDESTRUCT` node. -/
theorem cert_halts :
    (cert.prog.flatMap treeHalts).all (fun l => decide (l ≠ HaltOp.selfdestruct)) = true := by
  decide +kernel

/-- The certificate's trees name only `CALL`/`STATICCALL` and no `SELFDESTRUCT`. -/
theorem cert_ops :
    ProgOpsP (· ∈ [MessageOp.call, .staticcall]) (· ≠ HaltOp.selfdestruct) cert.prog :=
  progOpsP_of_all cert_messages cert_halts

/-- **Every operation a stopping PoolManager frame executes itself**, from pc `0`, is a `CALL` or
`STATICCALL` if a message operation, and not `SELFDESTRUCT` if a halting operation. -/
theorem spine_ops {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    ∀ w ∈ Frame.Run.spine t,
      NodeOpsP (· ∈ [MessageOp.call, .staticcall]) (· ≠ HaltOp.selfdestruct) w :=
  lift_spine_ops cert_check cert_ops (cert_law _) hcode hpc hstops t

/-- **J9 on the spine**: a stopping PoolManager frame executes no `SELFDESTRUCT`, `DELEGATECALL`
or `CALLCODE` itself. -/
theorem spine_noDelegateOrDestruct {r : Frame.Running} {ex : Frame.Exit}
    (hcode : r.context.code = code) (hpc : r.pc = 0) (hstops : Stops ex)
    (t : Frame.Run r (.exit (.ok ex))) :
    ∀ w ∈ Frame.Run.spine t, NoDelegateOrDestruct w :=
  fun w hw => noDelegateOrDestruct_of_nodeOps (spine_ops hcode hpc hstops t w hw)

/-- J9 at any depth of a run: every visit directly inside a stopping PoolManager frame (a
`swap` reentered from a hook included) is none of the three. -/
theorem nested_noDelegateOrDestruct {r : Frame.Running}
    {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    {v₀ : Frame.Run.Visit} (hv₀ : v₀ ∈ Frame.Run.visits t) (hfs₀ : v₀.frameStart = true)
    (hcode : v₀.node.start.context.code = code) (hpc : v₀.node.start.pc = 0)
    {ex : Frame.Exit} (hexit : v₀.node.exit = .ok ex) (hstops : Stops ex)
    {v : Frame.Run.Visit} (hv : v ∈ Frame.Run.visits t) (hpath : v.path = v₀.path) :
    NoDelegateOrDestruct v.node := by
  have hmem := mem_spine_of_visit_same_path hv₀ hfs₀ hv hpath
  rcases v₀ with ⟨⟨r₀, out₀, run₀⟩, path₀, kept₀, fs₀⟩
  simp only at hexit hcode hpc hmem
  subst hexit
  exact spine_noDelegateOrDestruct hcode hpc hstops run₀ v.node hmem

/-- J9 for the frame of a kept store: the PoolManager frame a kept store executes in runs none of
the three itself (the frame committed, `FrameStore.kept_frame_stops`). -/
theorem kept_noDelegateOrDestruct (root : TopLevel.Execution)
    {v₀ : Frame.Run.Visit} (hv₀ : v₀ ∈ Frame.Run.visits root.run) (hfs₀ : v₀.frameStart = true)
    (hcode : v₀.node.start.context.code = code) (hpc : v₀.node.start.pc = 0)
    {target : Address} (s : FrameStore root.run target) (hkept : s.Kept root)
    (hpath : s.path = v₀.path)
    {v : Frame.Run.Visit} (hv : v ∈ Frame.Run.visits root.run) (hvpath : v.path = v₀.path) :
    NoDelegateOrDestruct v.node := by
  obtain ⟨ex, hexit, hstops⟩ := FrameStore.kept_frame_stops root hv₀ s hkept hpath
  exact nested_noDelegateOrDestruct root.run hv₀ hfs₀ hcode hpc hexit hstops hv hvpath

/-- **J9 over the statements' code**, for a frame node `F` that stops: from pc `0` with
`managerCode`, no node of `F`'s spine is `SELFDESTRUCT`, `DELEGATECALL` or `CALLCODE`. -/
theorem managerCode_noDelegateOrDestruct {F : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    {ex : Frame.Exit} (hexit : F.exit = .ok ex) (hstops : Stops ex) :
    ∀ w ∈ Frame.Run.spine F.run, NoDelegateOrDestruct w := by
  rcases F with ⟨r, out, t⟩
  simp only at hcode hpc hexit
  subst hexit
  exact spine_noDelegateOrDestruct (hcode.trans code_eq_managerCode.symm) hpc hstops t

/-- **J9 in the interface's form**: a manager frame (`ManagerFrame`'s `code` and `entered`) that
finished (`Frame.rawFinished F.exit = true`) executes no `SELFDESTRUCT`, `DELEGATECALL` or
`CALLCODE` on its spine. -/
theorem managerFrame_noDelegateOrDestruct {F : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hent : F.start.Entered)
    (hfin : Frame.rawFinished F.exit = true) :
    ∀ w ∈ Frame.Run.spine F.run, NoDelegateOrDestruct w := by
  rcases F with ⟨r, out, t⟩
  rcases out with fault | ⟨output, st⟩ | ⟨output, st⟩ | ⟨reason, st⟩
  · cases hfin
  · exact managerCode_noDelegateOrDestruct hcode hent.pc rfl trivial
  · cases hfin
  · cases hfin

end Blanc.Lift.UniswapV4.PoolManager
