import Blanc.Chain.CodeHistoryRoute
import Blanc.Lift.SpineOps

/-!
# Code identity inside a root

A root whose entry carries a steady runtime `code` at `a` (`SteadyCode`) has the same stored code
throughout its execution, including subtrees that later roll back. A child running as `a` either
selects that account directly or inherits `a` as its caller's storage recipient. The code's opcode
exclusion rules out the latter route. Contract-neutral: a contract supplies `SteadyCode` for its
runtime once, from its size and its lift certificate.
-/

namespace Blanc.Chain

open Jaune Blanc.Lift

variable {a : Address} {code : ByteArray}

/-- **What the code-identity argument needs of a deployed runtime**: it is nonempty, it is not an
EIP-7702 delegation designator, and no frame entered at its first instruction reaches
`SELFDESTRUCT`, `DELEGATECALL` or `CALLCODE` (a lift certificate's opcode exclusion gives the
last). An account holding such code keeps it, and every frame running as that account runs it. -/
class SteadyCode (code : ByteArray) : Prop where
  size_ne : code.size ≠ 0
  not_designator : ¬ isValidDelegation code
  noDelegate : ∀ F : Frame.Run.Node, F.start.context.code = code → F.start.pc = 0 →
    ∀ w ∈ Frame.Run.spine F.run, NoDelegateOrDestruct w

variable [SteadyCode code]

/-- Every node of the spine that runs as `a` is at none of `SELFDESTRUCT`, `DELEGATECALL`, `CALLCODE`. -/
def CodeSpineSafe (a : Address) (F : Frame.Run.Node) : Prop :=
  ∀ n ∈ Frame.Run.spine F.run, n.start.context.recipient = a → NoDelegateOrDestruct n

theorem code_spine_safe {F : Frame.Run.Node} (hpc : F.start.pc = 0)
    (hcode : F.start.context.recipient = a → F.start.context.code = code) :
    CodeSpineSafe a F := by
  intro n hn hrecipient
  have hctx := spine_context F.run n hn
  rw [hctx] at hrecipient
  exact SteadyCode.noDelegate F (hcode hrecipient) hpc n hn

private theorem child_executing_code {r cr : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (he : enter child = .run cr)
    (hn : r.context.block.rules.stateGas = none) (hstore : r.state.world.state.getCode a = code)
    (hsafe : r.context.recipient = a →
      r.getOp ≠ some (.next (.message .delegatecall)) ∧ r.getOp ≠ some (.next (.message .callcode))) :
    cr.context.recipient = a → cr.context.code = code := by
  rw [Frame.enter_run_context he]
  intro ha
  exact spawn_code_at_recipient hs hn ha SteadyCode.size_ne hstore SteadyCode.not_designator
    (fun h => (hsafe h).2) (fun h => (hsafe h).1)

theorem frame_visit_code {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (hn : r.context.block.rules.stateGas = none)
    (hstore : r.state.world.state.getCode a = code)
    (hctx : r.context.recipient = a → r.context.code = code)
    (hsafe : CodeSpineSafe a ⟨r, out, t⟩)
    (path : List Nat) (kept start : Bool) (enc : List CallContext) (counter : Nat)
    {v : Frame.Run.Visit} (hv : Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept start enc counter)
    (hvrecipient : v.node.start.context.recipient = a) :
    v.node.start.context.code = code ∧ NoDelegateOrDestruct v.node := by
  have hc : (r.state.world.state.get a).code.size ≠ 0 := by
    change (r.state.world.state.getCode a).size ≠ 0
    rw [hstore]
    exact SteadyCode.size_ne
  cases t with
  | halt | callDoneEnd =>
    simp only [Frame.Run.eventsFrom, List.mem_singleton, Frame.Run.Event.visit.injEq] at hv
    subst v
    exact ⟨hctx hvrecipient, hsafe _ (by rw [Frame.Run.spine]; exact List.mem_singleton_self _) hvrecipient⟩
  | next hs rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact ⟨hctx hvrecipient, hsafe _ (by rw [Frame.Run.spine]; exact List.mem_cons_self) hvrecipient⟩
    · have hnext : _ = code := (step_code hc hs : _ = _).trans hstore
      exact frame_visit_code rest hn hnext hctx
        (fun n hm => hsafe n (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hm))
        path kept false enc counter hv hvrecipient
  | callDone hs he hres rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact ⟨hctx hvrecipient, hsafe _ (by rw [Frame.Run.spine]; exact List.mem_cons_self) hvrecipient⟩
    · have hnext := spawn_resume_done_code SteadyCode.size_ne hstore hs he hres
      exact frame_visit_code rest hn hnext hctx
        (fun n hm => hsafe n (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hm))
        path kept false enc (counter + 1) hv hvrecipient
  | @callRan _ f _ _ cr raw _ _ hs he child hres rest =>
    have hnode : r.context.recipient = a → NoDelegateOrDestruct ⟨r, out, .callRan hs he child hres rest⟩ :=
      hsafe _ (by rw [Frame.Run.spine]; exact List.mem_cons_self)
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact ⟨hctx hvrecipient, hnode hvrecipient⟩
    · have hchild := ((enter_code hs hc).1 _ he).trans hstore
      rcases List.mem_append.mp hv with hv | hv
      · have hctx' := child_executing_code hs he hn hstore (fun h => (hnode h).2)
        have hn' : cr.context.block.rules.stateGas = none := by
          rw [(step_spawn_enter_context hs he).1]
          exact hn
        exact frame_visit_code child hn' hchild hctx'
          (code_spine_safe (Frame.enterWith_run he).1 hctx') (path ++ [counter])
          (kept && Frame.settlementCommits f raw) true (r.context :: enc) 0 hv hvrecipient
      · rcases List.mem_cons.mp hv with here | hv
        · cases here
        · have hraw := (frame_events_keep_code child SteadyCode.size_ne hchild [] true true [] 0).1
          have hnext := spawn_resume_ran_code SteadyCode.size_ne hstore hs hraw hres
          exact frame_visit_code rest hn hnext hctx
            (fun n hm => hsafe n (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hm))
            path kept false enc (counter + 1) hv hvrecipient
  | @callRanEnd _ f _ _ cr raw _ hs he child hres =>
    have hnode : r.context.recipient = a → NoDelegateOrDestruct ⟨r, out, .callRanEnd hs he child hres⟩ :=
      hsafe _ (by rw [Frame.Run.spine]; exact List.mem_singleton_self _)
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact ⟨hctx hvrecipient, hnode hvrecipient⟩
    · rcases List.mem_append.mp hv with hv | hv
      · have hchild := ((enter_code hs hc).1 _ he).trans hstore
        have hctx' := child_executing_code hs he hn hstore (fun h => (hnode h).2)
        have hn' : cr.context.block.rules.stateGas = none := by
          rw [(step_spawn_enter_context hs he).1]
          exact hn
        exact frame_visit_code child hn' hchild hctx'
          (code_spine_safe (Frame.enterWith_run he).1 hctx') (path ++ [counter])
          false true (r.context :: enc) 0 hv hvrecipient
      · have he' := List.mem_singleton.mp hv
        cases he'
termination_by sizeOf t

/-- All visits running as `a` in a root whose actual entry carries the code execute that code.
Their current opcode excludes `SELFDESTRUCT`, `DELEGATECALL`, and `CALLCODE`. -/
theorem code_in_root {root : TopLevel.Execution} (hroot : RootCodeAt root a code)
    {v : Frame.Run.Visit} (hv : v ∈ root.run.visits) (ha : RunsAs a v.node.start.context = true) :
    v.node.start.context.code = code ∧ NoDelegateOrDestruct v.node := by
  obtain ⟨ev, he, hvisit⟩ := List.mem_filterMap.mp hv
  cases ev with
  | exit => cases hvisit
  | visit visit =>
    simp only [Frame.Run.Event.visit?, Option.some.injEq] at hvisit
    subst visit
    exact frame_visit_code root.run hroot.noStateGas hroot.entry hroot.executes
      (code_spine_safe hroot.pcZero hroot.executes) [] true true [] 0 he (eq_of_beq ha)

end Blanc.Chain
