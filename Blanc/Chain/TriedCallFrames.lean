import Blanc.Chain.TriedCallSites
import Jaune.FrameRun.Calls
import Blanc.Chain.CodeHistoryTop

/-!
# Every call a frame's code tried that ran code is one of the frame's frames

Contract-neutral (goal `blanc-uniswap-line-v1`, the per-call layer). `tried_call_site` names, for
a call listed in what a frame tried, the spine node that spawned it. `tried_call_frame` names
besides the frame the call ran (`CallFrame`): a frame of the run (`Frame.Run.frames`), entered from
the spawned child, starting in the call's start world with the message's context, whose own run
lists what the call lists inside it (`tried`), and whose exit settles to the call's result. A call
whose code did not run (a precompile, a fault at entry) lists nothing inside it.

`ranNodes` lists the runs of a run's calls that ran code, as `Frame.Run.calls` lists them
(`callsFrom_ran`), by the run's own recursion, so `frames_eq_ranNodes` reads `Frame.Run.frames`
constructor by constructor.

`transactionStart_rootCodeAt`: a transaction's top-level call, prepared from a state where an
account holds nonempty code that is no delegation designator, starts its run with that code in
place (`RootCodeAt`), for any such account.
-/

namespace Blanc.Chain

open Jaune

/-- **A transaction's own call starts with an account's code in place**: prepared from a state in
which the account holds nonempty code that is no delegation designator, under rules without state
gas, the call's run starts with that code at the account, and runs it if it runs as the account. -/
theorem transactionStart_rootCodeAt {ctx : BlockContext} (noGas : ctx.rules.stateGas = none)
    {state : State} {admitted : Transaction.Admitted} {tx : Jaune.Transaction}
    {prepared : Transaction.Prepared} {a : Address} {code : ByteArray} (hsize : code.size ≠ 0)
    (hnd : ¬ isValidDelegation code) (coded : state.getCode a = code)
    (prepares : Transaction.prepare ctx state admitted tx = .ok prepared)
    {f : Frame} {refund : Nat}
    (framed : TopLevel.prepare prepared.input = .ok (.frame f.message f.checkpoint refund))
    {execution : TopLevel.Execution} (entered : f.topLevelExecution? = some execution) :
    RootCodeAt execution a code := by
  obtain ⟨inputOK, inputBlock, codeAtInput⟩ := transaction_prepare_code hsize coded prepares
  have inputNoGas : prepared.input.message.context.block.rules.stateGas = none := by
    rw [inputBlock]
    exact noGas
  obtain ⟨atCheckpoint, executes, depositOther, sameBlock⟩ :=
    prepare_code_noStateGas hsize hnd inputNoGas inputOK codeAtInput framed
  obtain ⟨running, entry, rfl⟩ := Frame.topLevelExecution?_eq_some entered
  obtain ⟨atZero, sameContext, _⟩ := Frame.enterWith_run entry
  refine ⟨atCheckpoint, enterWith_keeps_code hsize atCheckpoint depositOther entry,
    fun runsAs => ?_, depositOther, atZero, ?_⟩
  · change running.context.recipient = a at runsAs
    change running.context.code = code
    rw [sameContext] at runsAs ⊢
    exact executes runsAs
  · change running.context.block.rules.stateGas = none
    rw [sameContext, sameBlock]
    exact inputNoGas

end Blanc.Chain

namespace Blanc.Chain.CallView

open Jaune Blanc.Chain

/-- **The runs of a run's calls that ran code**, in execution order, at every depth. -/
def ranNodes {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) :
    List Frame.Run.Node :=
  match t with
  | .halt _ => []
  | .next _ rest => ranNodes rest
  | .callDone _ _ _ rest => ranNodes rest
  | .callRan (cr := cr) (raw := raw) _ _ child _ rest => ⟨cr, raw, child⟩ :: (ranNodes child ++ ranNodes rest)
  | .callDoneEnd .. => []
  | .callRanEnd (cr := cr) (raw := raw) _ _ child _ => ⟨cr, raw, child⟩ :: ranNodes child
termination_by sizeOf t

/-- `ranNodes` is what `Frame.Run.callsFrom` records of the calls that ran, whatever the traversal's
path, kept flag and counter. -/
theorem callsFrom_ran {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (path : List Nat) (kept frameStart : Bool) (enclosing : List CallContext) (counter : Nat) :
    (Frame.Run.callsFrom t path kept frameStart enclosing counter).filterMap Frame.Run.Call.ran =
      ranNodes t := by
  cases t with
  | halt => rw [Frame.Run.callsFrom, ranNodes, List.filterMap_nil]
  | next hs rest => rw [Frame.Run.callsFrom, ranNodes, callsFrom_ran rest]
  | callDone hs he hr rest =>
    rw [Frame.Run.callsFrom, ranNodes, List.filterMap_cons_none rfl, callsFrom_ran rest]
  | callRan hs he child hr rest =>
    rw [Frame.Run.callsFrom, ranNodes, List.filterMap_cons_some (f := Frame.Run.Call.ran) rfl, List.filterMap_append,
      callsFrom_ran child, callsFrom_ran rest]
  | callDoneEnd hs he hr =>
    rw [Frame.Run.callsFrom, ranNodes, List.filterMap_cons_none rfl, List.filterMap_nil]
  | callRanEnd hs he child hr =>
    rw [Frame.Run.callsFrom, ranNodes, List.singleton_append, List.filterMap_cons_some (f := Frame.Run.Call.ran) rfl,
      callsFrom_ran child]
termination_by sizeOf t

/-- **The frames of a run are its root and the runs of its calls that ran code.** -/
theorem frames_eq_ranNodes {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) :
    Frame.Run.frames t = ⟨r, out, t⟩ :: ranNodes t := by
  rw [Frame.Run.frames_eq_calls, Frame.Run.calls, callsFrom_ran]

/-- **The frame a call ran.** `G` was entered from the child a node `w` on the spine of a frame
`W` with `P` spawned; the call's caller is `w`'s context and its message the child's; `G` starts
in the call's start world, with the message's context; what the call lists inside it is what `G`
tried; and the call's result is `G`'s exit, settled. -/
structure CallFrame (P : Frame.Run.Node → Prop) (made : Call) (inside : List Item) (G : Frame.Run.Node) :
    Prop where
  spawn : ∃ (W w : Frame.Run.Node) (f : Frame) (p : Pending) (pc : Nat), P W ∧ w ∈ Frame.Run.spine W.run ∧
    step w.start = .ok (.spawn f p pc) ∧ enter f = .run G.start ∧ made.caller = some w.start.context ∧
    made.message = f.message ∧ made.result = G.exit >>= settle f
  holds : P G
  start : made.start = G.start.state.world
  context : G.start.context = made.message.context
  inside : inside = tried G.run

/-- Within a frame `F` with `P`, from a node of its spine: a call listed in what the node's run
tried lists nothing inside it if its code did not run, and otherwise ran a frame among the node's
`ranNodes`. -/
theorem tried_call_frame_aux {P : Frame.Run.Node → Prop}
    (child : ∀ {F w : Frame.Run.Node} {f : Frame} {p : Pending} {pc : Nat} {cr : Frame.Running}
      {out : Except Fault Frame.Exit} (run : Frame.Run cr (.exit out)), P F →
      w ∈ Frame.Run.spine F.run → step w.start = .ok (.spawn f p pc) → enter f = .run cr →
      P ⟨cr, out, run⟩)
    (F : Frame.Run.Node) (hP : P F) {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (wMem : (⟨r, out, t⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run)
    {made : Call} {inside : List Item} {after : World}
    (hm : Item.call made inside after ∈ everywhere (tried t)) :
    (made.ranCode = false → inside = []) ∧
      (made.ranCode = true → ∃ G ∈ ranNodes t, CallFrame P made inside G) := by
  cases t with
  | halt hs =>
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · rw [everywhere] at h; cases h
  | next hs rest =>
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · obtain ⟨none, some⟩ := tried_call_frame_aux child F hP rest (spine_mem_parentNext wMem rfl) h
      refine ⟨none, fun ran => ?_⟩
      obtain ⟨G, mem, frame⟩ := some ran
      exact ⟨G, by rw [ranNodes]; exact mem, frame⟩
  | callDone hs hen hres rest =>
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rw [everywhere] at hm
      rcases List.mem_cons.mp hm with h | hm
      · cases h
        exact ⟨fun _ => rfl, fun ran => nomatch ran⟩
      · rcases List.mem_append.mp hm with h | h
        · rw [everywhere] at h; cases h
        · obtain ⟨none, some⟩ := tried_call_frame_aux child F hP rest (spine_mem_parentNext wMem rfl) h
          refine ⟨none, fun ran => ?_⟩
          obtain ⟨G, mem, frame⟩ := some ran
          exact ⟨G, by rw [ranNodes]; exact mem, frame⟩
  | @callRan _ f pending pc cr raw _ _ hs hen childRun hres rest =>
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rw [everywhere] at hm
      have childP : P ⟨cr, raw, childRun⟩ := child childRun hP wMem hs hen
      rcases List.mem_cons.mp hm with h | hm
      · cases h
        refine ⟨fun ran => (nomatch ran), fun _ => ⟨⟨cr, raw, childRun⟩, ?_, ?_⟩⟩
        · rw [ranNodes]; exact List.mem_cons_self
        · exact ⟨⟨F, _, f, pending, pc, hP, wMem, hs, hen, rfl, rfl, rfl⟩, childP, rfl,
            Frame.enter_run_context hen, rfl⟩
      · rcases List.mem_append.mp hm with h | h
        · have childMem : (⟨cr, raw, childRun⟩ : Frame.Run.Node) ∈
              Frame.Run.spine (⟨cr, raw, childRun⟩ : Frame.Run.Node).run := by
            change _ ∈ Frame.Run.spine childRun
            rcases childRun <;> simp only [Frame.Run.spine, List.mem_cons, true_or]
          obtain ⟨none, some⟩ := tried_call_frame_aux child _ childP childRun childMem h
          refine ⟨none, fun ran => ?_⟩
          obtain ⟨G, mem, frame⟩ := some ran
          exact ⟨G, by rw [ranNodes]; exact List.mem_cons_of_mem _ (List.mem_append_left _ mem), frame⟩
        · obtain ⟨none, some⟩ := tried_call_frame_aux child F hP rest (spine_mem_parentNext wMem rfl) h
          refine ⟨none, fun ran => ?_⟩
          obtain ⟨G, mem, frame⟩ := some ran
          exact ⟨G, by rw [ranNodes]; exact List.mem_cons_of_mem _ (List.mem_append_right _ mem), frame⟩
  | callDoneEnd hs hen hres =>
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rw [everywhere] at hm
      rcases List.mem_cons.mp hm with h | hm
      · cases h
        exact ⟨fun _ => rfl, fun ran => nomatch ran⟩
      · rw [everywhere, List.nil_append] at hm
        cases hm
  | @callRanEnd _ f pending pc cr raw _ hs hen childRun hres =>
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rw [everywhere] at hm
      have childP : P ⟨cr, raw, childRun⟩ := child childRun hP wMem hs hen
      rcases List.mem_cons.mp hm with h | hm
      · cases h
        refine ⟨fun ran => (nomatch ran), fun _ => ⟨⟨cr, raw, childRun⟩, ?_, ?_⟩⟩
        · rw [ranNodes]; exact List.mem_cons_self
        · exact ⟨⟨F, _, f, pending, pc, hP, wMem, hs, hen, rfl, rfl, rfl⟩, childP, rfl,
            Frame.enter_run_context hen, rfl⟩
      · rw [everywhere, List.append_nil] at hm
        have childMem : (⟨cr, raw, childRun⟩ : Frame.Run.Node) ∈
            Frame.Run.spine (⟨cr, raw, childRun⟩ : Frame.Run.Node).run := by
          change _ ∈ Frame.Run.spine childRun
          rcases childRun <;> simp only [Frame.Run.spine, List.mem_cons, true_or]
        obtain ⟨none, some⟩ := tried_call_frame_aux child _ childP childRun childMem hm
        refine ⟨none, fun ran => ?_⟩
        obtain ⟨G, mem, frame⟩ := some ran
        exact ⟨G, by rw [ranNodes]; exact List.mem_cons_of_mem _ mem, frame⟩
termination_by sizeOf t

/-- **The frame of a tried call.** For a property `P` of frames inherited by every child a frame
enters, a call listed in what a frame `F` with `P` tried lists nothing inside it if its code did
not run, and otherwise ran a frame of `F`'s run (`Frame.Run.frames`) with `P` (`CallFrame`). -/
theorem tried_call_frame {P : Frame.Run.Node → Prop}
    (child : ∀ {F w : Frame.Run.Node} {f : Frame} {p : Pending} {pc : Nat} {cr : Frame.Running}
      {out : Except Fault Frame.Exit} (run : Frame.Run cr (.exit out)), P F →
      w ∈ Frame.Run.spine F.run → step w.start = .ok (.spawn f p pc) → enter f = .run cr →
      P ⟨cr, out, run⟩)
    (F : Frame.Run.Node) (hP : P F) {made : Call} {inside : List Item} {after : World}
    (hm : Item.call made inside after ∈ everywhere (tried F.run)) :
    (made.ranCode = false → inside = []) ∧
      (made.ranCode = true → ∃ G ∈ Frame.Run.frames F.run, CallFrame P made inside G) := by
  rcases F with ⟨r, out, t⟩
  have mem : (⟨r, out, t⟩ : Frame.Run.Node) ∈ Frame.Run.spine t := by
    rcases t <;> simp only [Frame.Run.spine, List.mem_cons, true_or]
  obtain ⟨none, some⟩ := tried_call_frame_aux child _ hP t mem hm
  refine ⟨none, fun ran => ?_⟩
  obtain ⟨G, inNodes, frame⟩ := some ran
  exact ⟨G, by rw [frames_eq_ranNodes]; exact List.mem_cons_of_mem _ inNodes, frame⟩

end Blanc.Chain.CallView
