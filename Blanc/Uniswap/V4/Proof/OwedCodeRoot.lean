import Blanc.Chain.CodeHistoryRoute
import Blanc.Lift.UniswapV4.PoolManager.WalkCore
import Blanc.Uniswap.V4.CreationCodeEq

/-!
# Manager code identity inside a root

A root whose entry carries the deployed manager code has the same stored code
throughout its execution, including subtrees that later roll back. A child
running as the manager either selects that account directly or inherits the
manager as its caller's storage recipient. The manager's opcode exclusion
rules out the latter route.
-/

namespace Blanc.V4.Proof.Owed

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

private theorem managerCode_longer_than_designator : eoaDelegatedCodeLength < managerCode.size := by
  rw [managerCode_eq_returned]
  show eoaDelegatedCodeLength < returnedRuntime.length
  unfold returnedRuntime eoaDelegatedCodeLength
  rw [List.length_append, List.length_append, show (addrWord manager).length = 32 from U256.length_toBytes _]
  omega

theorem managerCode_not_designator : ¬ isValidDelegation managerCode :=
  fun h => (Nat.ne_of_gt managerCode_longer_than_designator) h.1

private theorem managerCode_nonempty : managerCode.size ≠ 0 :=
  Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt managerCode_longer_than_designator)

private def ManagerSpineSafe (F : Frame.Run.Node) : Prop :=
  ∀ n ∈ Frame.Run.spine F.run, n.start.context.recipient = manager → NoDelegateOrDestruct n

private theorem manager_spine_safe {F : Frame.Run.Node} (hpc : F.start.pc = 0)
    (hcode : F.start.context.recipient = manager → F.start.context.code = managerCode) :
    ManagerSpineSafe F := by
  intro n hn hrecipient
  have hctx := spine_context F.run n hn
  rw [hctx] at hrecipient
  exact managerFrame_noDelegate_all (hcode hrecipient) hpc n hn

private theorem child_executing_code {r cr : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (he : enter child = .run cr)
    (hn : r.context.block.rules.stateGas = none) (hstore : r.state.world.state.getCode manager = managerCode)
    (hsafe : r.context.recipient = manager →
      r.getOp ≠ some (.next (.message .delegatecall)) ∧ r.getOp ≠ some (.next (.message .callcode))) :
    cr.context.recipient = manager → cr.context.code = managerCode := by
  rw [Frame.enter_run_context he]
  intro ha
  exact spawn_code_at_recipient hs hn ha managerCode_nonempty hstore managerCode_not_designator
    (fun h => (hsafe h).2) (fun h => (hsafe h).1)

private theorem frame_visit_manager_code {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (hn : r.context.block.rules.stateGas = none)
    (hstore : r.state.world.state.getCode manager = managerCode)
    (hctx : r.context.recipient = manager → r.context.code = managerCode)
    (hsafe : ManagerSpineSafe ⟨r, out, t⟩)
    (path : List Nat) (kept start : Bool) (enc : List CallContext) (counter : Nat)
    {v : Frame.Run.Visit} (hv : Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept start enc counter)
    (hvrecipient : v.node.start.context.recipient = manager) :
    v.node.start.context.code = managerCode ∧ NoDelegateOrDestruct v.node := by
  have hc : (r.state.world.state.get manager).code.size ≠ 0 := by
    change (r.state.world.state.getCode manager).size ≠ 0
    rw [hstore]
    exact managerCode_nonempty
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
    · have hnext : _ = managerCode := (step_code hc hs : _ = _).trans hstore
      exact frame_visit_manager_code rest hn hnext hctx
        (fun n hm => hsafe n (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hm))
        path kept false enc counter hv hvrecipient
  | callDone hs he hres rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with here | hv
    · cases here
      exact ⟨hctx hvrecipient, hsafe _ (by rw [Frame.Run.spine]; exact List.mem_cons_self) hvrecipient⟩
    · have hnext := spawn_resume_done_code managerCode_nonempty hstore hs he hres
      exact frame_visit_manager_code rest hn hnext hctx
        (fun n hm => hsafe n (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hm))
        path kept false enc (counter + 1) hv hvrecipient
  | @callRan _ f _ _ cr raw _ _ hs he child hres rest =>
    have hnode : r.context.recipient = manager → NoDelegateOrDestruct ⟨r, out, .callRan hs he child hres rest⟩ :=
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
        exact frame_visit_manager_code child hn' hchild hctx'
          (manager_spine_safe (Frame.enterWith_run he).1 hctx') (path ++ [counter])
          (kept && Frame.settlementCommits f raw) true (r.context :: enc) 0 hv hvrecipient
      · rcases List.mem_cons.mp hv with here | hv
        · cases here
        · have hraw := (frame_events_keep_code child managerCode_nonempty hchild [] true true [] 0).1
          have hnext := spawn_resume_ran_code managerCode_nonempty hstore hs hraw hres
          exact frame_visit_manager_code rest hn hnext hctx
            (fun n hm => hsafe n (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hm))
            path kept false enc (counter + 1) hv hvrecipient
  | @callRanEnd _ f _ _ cr raw _ hs he child hres =>
    have hnode : r.context.recipient = manager → NoDelegateOrDestruct ⟨r, out, .callRanEnd hs he child hres⟩ :=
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
        exact frame_visit_manager_code child hn' hchild hctx'
          (manager_spine_safe (Frame.enterWith_run he).1 hctx') (path ++ [counter])
          false true (r.context :: enc) 0 hv hvrecipient
      · have he' := List.mem_singleton.mp hv
        cases he'
termination_by sizeOf t

/-- All manager visits in a root whose actual entry carries manager code execute that code.
Their current opcode excludes `SELFDESTRUCT`, `DELEGATECALL`, and `CALLCODE`. -/
theorem manager_code_in_root {root : Root} (hroot : RootCodeAt root manager managerCode)
    {v : Frame.Run.Visit} (hv : v ∈ root.run.visits) (ha : RunsAs manager v.node.start.context = true) :
    v.node.start.context.code = managerCode ∧ NoDelegateOrDestruct v.node := by
  obtain ⟨ev, he, hvisit⟩ := List.mem_filterMap.mp hv
  cases ev with
  | exit => cases hvisit
  | visit visit =>
    simp only [Frame.Run.Event.visit?, Option.some.injEq] at hvisit
    subst visit
    exact frame_visit_manager_code root.run hroot.noStateGas hroot.entry hroot.executes
      (manager_spine_safe hroot.pcZero hroot.executes) [] true true [] 0 he (eq_of_beq ha)

/-- An entered root of an actual body operation preserves the manager's deployed code at every
root point and executes that code at each of its manager visits. -/
theorem manager_code_in_operation_root {block : BlockContext} {q : Jaune.Body.Prefix}
    {op : BodyOperation} {rec : BodyOperationRun} {next : Jaune.Body.Prefix} {root : Root}
    (hn : block.rules.stateGas = none) (hc : q.state.getCode manager = managerCode)
    (hop : Body.stepRun block q op = .ok (rec, next)) (hr : rec.enteredRoot = some root) :
    (∀ b point, point ∈ rootPoints b root → point.world.state.getCode manager = managerCode) ∧
      ∀ v ∈ root.run.visits, RunsAs manager v.node.start.context = true →
        v.node.start.context.code = managerCode ∧ NoDelegateOrDestruct v.node := by
  have hroot := stepRun_root_code managerCode_nonempty managerCode_not_designator hn hc hop hr
  exact ⟨fun b => root_points_keep_code root b managerCode_nonempty hroot.checkpoint hroot.entry hroot.depositOther,
    fun _ hv ha => manager_code_in_root hroot hv ha⟩

end Blanc.V4.Proof.Owed
