import Blanc.Chain.CodeHistoryRoute
import Blanc.Chain.CodeHistoryFrame
import Blanc.Chain.TriedCallSites
import Blanc.Chain.TransientKept
import Blanc.Chain.FrameFacts
import Blanc.Chain.SpineBridgeFacts
import Blanc.Chain.CodePersists
import Blanc.Lift.SpinePred

/-!
# Code held where every call starts, and the code a call runs (C1, generic part)

Goal `blanc-uniswap-line-v1`, carry side C1. Contract-neutral.

* `tried_call_start_code`, `did_call_start_code`, `root_call_start_code`: every call listed in
  what a frame (or a top-level call) tried or did starts in a world in which an account holding
  nonempty code where the frame's code started still holds it.
* `delegatecall_spawn_code`: a `DELEGATECALL` whose code operand is `a`, where `a` holds nonempty
  code that is no EIP-7702 designator, spawns a child running that code.
* `CodeHeldFrame.tried_calls_code`, `root_calls_code`: for an account whose code delegates only to
  its own address and sends no `CALLCODE` (`DelegatesToSelfAs`), every call sent to the account
  from a frame where it holds that code runs that code.
-/

namespace Blanc.Chain

open Jaune Blanc.Chain.CallView

/-- The world a spawned child is entered from keeps every nonempty code of the spawning step's
start. -/
theorem enteredWorld_code {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat} {a : Address}
    {code : ByteArray} (hsize : code.size ≠ 0) (hcode : r.state.world.state.getCode a = code)
    (hs : step r = .ok (.spawn child p pc)) : child.enteredWorld.state.getCode a = code := by
  have hc : (r.state.world.state.get a).code.size ≠ 0 := by
    change (r.state.world.state.getCode a).size ≠ 0
    rw [hcode]
    exact hsize
  have atCheckpoint : (child.checkpoint.world.state.get a).code = (r.state.world.state.get a).code :=
    step_code (out := .spawn child p pc) hc hs
  have kept : AccountKept a child.checkpoint.world child.enteredWorld := by
    unfold Frame.enteredWorld
    split
    · exact AccountKept.refl a _
    · rename_i hk
      rcases create_recipient_ne hs hc with hcall | hne
      · rw [hcall] at hk
        cases hk
      · exact createSetUp_kept hne
  change (child.enteredWorld.state.get a).code = code
  rw [kept.code, atCheckpoint]
  exact hcode

/-- **Every call a frame tried starts with the code held where the frame started**: an account
holding nonempty code at the frame's start holds it in the start world of every call listed in
`everywhere (tried t)`, kept or not. -/
theorem tried_call_start_code {a : Address} {code : ByteArray} (hsize : code.size ≠ 0) :
    ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e),
      r.state.world.state.getCode a = code →
      ∀ made inside after, Item.call made inside after ∈ everywhere (tried t) →
        made.start.state.getCode a = code := by
  intro r e t
  induction t with
  | stop => intro _ made inside after hm; rw [tried, everywhere] at hm; cases hm
  | halt hs =>
    intro _ made inside after hm
    rw [tried, everywhere, everywhere] at hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · cases h
  | @next r pc state e hs rest ih =>
    intro hcode made inside after hm
    rw [tried, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · have hc' : (r.state.world.state.get a).code.size ≠ 0 := by
        change (r.state.world.state.getCode a).size ≠ 0
        rw [hcode]
        exact hsize
      exact ih ((step_code hc' hs : _ = _).trans hcode) made inside after hm
  | callDone hs he hres rest ih =>
    intro hcode made inside after hm
    rw [tried, everywhere, everywhere, everywhere, List.nil_append] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rcases List.mem_cons.mp hm with h | hm
      · cases h
        exact enteredWorld_code hsize hcode hs
      · exact ih (spawn_resume_done_code hsize hcode hs he hres) made inside after hm
  | @callRan r f pending pc cr raw state e hs he child hres rest ihChild ihRest =>
    intro hcode made inside after hm
    have hcs : (r.state.world.state.get a).code.size ≠ 0 := by
      change (r.state.world.state.getCode a).size ≠ 0
      rw [hcode]
      exact hsize
    have hchild := ((enter_code hs hcs).1 _ he).trans hcode
    rw [tried, everywhere, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rcases List.mem_cons.mp hm with h | hm
      · cases h
        exact hchild
      · rcases List.mem_append.mp hm with hm | hm
        · exact ihChild hchild made inside after hm
        · have hraw := (frame_events_keep_code child hsize hchild [] true true [] 0).1
          exact ihRest (spawn_resume_ran_code hsize hcode hs hraw hres) made inside after hm
  | callDoneEnd hs he hres =>
    intro hcode made inside after hm
    rw [tried, everywhere, everywhere, everywhere, List.nil_append] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rcases List.mem_cons.mp hm with h | hm
      · cases h
        exact enteredWorld_code hsize hcode hs
      · cases hm
  | @callRanEnd r f pending pc cr raw out hs he child hres ihChild =>
    intro hcode made inside after hm
    have hcs : (r.state.world.state.get a).code.size ≠ 0 := by
      change (r.state.world.state.getCode a).size ≠ 0
      rw [hcode]
      exact hsize
    have hchild := ((enter_code hs hcs).1 _ he).trans hcode
    rw [tried, everywhere, everywhere, everywhere, List.append_nil] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rcases List.mem_cons.mp hm with h | hm
      · cases h
        exact hchild
      · exact ihChild hchild made inside after hm

/-- **Every call a frame did starts with the code held where the frame started**
(`tried_call_start_code`, through `call_did_tried`). -/
theorem did_call_start_code {a : Address} {code : ByteArray} (hsize : code.size ≠ 0)
    {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    (hcode : r.state.world.state.getCode a = code) :
    ∀ made inside after, Item.call made inside after ∈ everywhere (did t) →
      made.start.state.getCode a = code := by
  intro made inside after hm
  obtain ⟨inside', hm'⟩ := call_did_tried t made inside after hm
  exact tried_call_start_code hsize t hcode made inside' after hm'

private theorem popToNat_world {t : Frame.State} {v : Nat × Frame.State} (h : t.popToNat = .ok v) :
    v.2.world = t.world := by
  unfold Frame.State.popToNat Frame.State.liftMachineValue at h
  split at h
  · cases h
  · cases h
    rfl

private theorem ofExcept_spawn {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    {f : Frame} {p : Pending} (h : MessageOp.Outcome.ofExcept x = .spawn f p) :
    x = .ok (.spawn f p) := by
  cases x with
  | error e => cases e; cases h
  | ok o => cases h; rfl

/-- **A `DELEGATECALL` runs the code of its operand**: under no state gas, a `DELEGATECALL` whose
code operand (the second stack word) is `a`, where `a` holds `code`, nonempty and no EIP-7702
designator, spawns a child whose code is `code`. -/
theorem delegatecall_spawn_code {ctx : CallContext} {s : Frame.State} {f : Frame} {p : Pending}
    {g : U256} {a : Address} {rest : List U256} {code : ByteArray}
    (hn : ctx.block.rules.stateGas = none) (hstack : s.machine.stack = g :: a.toU256 :: rest)
    (hc : s.world.state.getCode a = code) (hnd : ¬ isValidDelegation code)
    (spawn : MessageOp.step ctx s .delegatecall = .spawn f p) :
    f.message.context.code = code := by
  simp only [MessageOp.step, hn, Frame.State.pop, Frame.State.popToAddress,
    Frame.State.liftMachineValue, Machine.pop, Machine.popToAddress, hstack, toAddress_toU256,
    Frame.State.withMachine, bind, Except.bind] at spawn
  have spawned := ofExcept_spawn spawn
  have direct : ∀ t : Frame.State, t.world.state.getCode a = code →
      (ctx.block.rules.accessDelegation t a).2.2.1 = code := by
    intro t ht
    have hcode : t.code a = code := ht
    have hd : getDelegatedCodeAddress code = none := by
      unfold getDelegatedCodeAddress
      rw [ite_eq_right hnd]
    unfold ForkRules.accessDelegation
    split
    · unfold GasSchedule.accessDelegation
      simp only [hcode, hd]
    · exact hcode
  split at spawned
  · cases spawned
  rename_i v1 h1
  split at spawned
  · cases spawned
  rename_i v2 h2
  split at spawned
  · cases spawned
  rename_i v3 h3
  split at spawned
  · cases spawned
  rename_i v4 h4
  split at spawned
  · cases spawned
  have w1 : v1.2.world = s.world := (popToNat_world h1).trans rfl
  have hw : v4.2.world = s.world :=
    (popToNat_world h4).trans ((popToNat_world h3).trans ((popToNat_world h2).trans w1))
  have hstep := Except.ok.inj spawned
  unfold prepareCall.step at hstep
  split at hstep
  · have pushed := ofExcept_spawn hstep
    obtain ⟨t, -, hpure⟩ := Except.bind_eq_ok pushed
    cases hpure
  · cases hstep
    apply direct
    split
    · change v4.2.world.state.getCode a = code
      rw [hw]
      exact hc
    · rw [hw]
      exact hc

/-- **Every call listed in a top-level call's view starts with the code held where the call's
code started**: the top-level call itself, and every call its code did if it succeeded. -/
theorem root_call_start_code {root : TopLevel.Execution} {a : Address} {code : ByteArray}
    (hsize : code.size ≠ 0) (hroot : root.running.state.world.state.getCode a = code) :
    ∀ made inside after, Item.call made inside after ∈ everywhere [executionDid root] →
      made.start.state.getCode a = code := by
  intro made inside after hm
  unfold executionDid at hm
  rw [everywhere, everywhere, List.append_nil] at hm
  rcases List.mem_cons.mp hm with h | hm
  · cases h
    exact hroot
  · by_cases hs : succeeded root.settled = true
    · rw [ite_eq_left hs] at hm
      exact did_call_start_code hsize root.run hroot made inside after hm
    · rw [ite_eq_right hs, everywhere] at hm
      cases hm

/-! ## Every call that runs as an account runs its code -/

/-- **A frame from which account `a` holds `code`**, and that runs `code` if it runs as `a`;
entered, under no state gas. -/
structure CodeHeldFrame (a : Address) (code : ByteArray) (F : Frame.Run.Node) : Prop where
  stored : F.start.state.world.state.getCode a = code
  executes : F.start.context.recipient = a → F.start.context.code = code
  entered : F.start.Entered
  noStateGas : F.start.context.block.rules.stateGas = none

/-- **A frame running `code` as `a` delegates only to itself**: every message instruction it
reaches is `CALL`, `STATICCALL` or `DELEGATECALL`, and a `DELEGATECALL`'s code operand is the
frame's own address. The account-generic form of the position manager's `PosmDelegatesToSelf`. -/
def DelegatesToSelfAs (a : Address) (code : ByteArray) : Prop :=
  ∀ F : Frame.Run.Node, F.start.context.recipient = a → F.start.context.code = code →
    F.start.Entered → F.start.context.block.rules.stateGas = none →
    ∀ x ∈ Frame.Run.spine F.run, ∀ m : MessageOp,
      x.start.context.code.getOp x.start.pc = some (.next (.message m)) →
        (m = .call ∨ m = .staticcall ∨ m = .delegatecall) ∧
          (m = .delegatecall → ∃ gas rest, x.start.state.stack = gas :: F.start.context.recipient.toU256 :: rest)

/-- Each node on a frame's spine is the node of a visit of the frame's run. -/
theorem visit_of_spine {F w : Frame.Run.Node} (hw : w ∈ Frame.Run.spine F.run) :
    ∃ v ∈ Frame.Run.visits F.run, v.node = w := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hw
  have bound : i < (spinePos F.run).length := by
    rw [spinePos_length]
    exact (List.getElem?_eq_some_iff.mp hi).1
  have atEvent := (spine_events F.run [] true true [] 0 i w _ hi (List.getElem?_eq_getElem bound)).1
  exact ⟨spineVisit w [] true true [] i,
    List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? atEvent, rfl⟩, rfl⟩

variable {a : Address} {code : ByteArray}

/-- **A child spawned in a frame of `CodeHeldFrame` sent to `a` runs `code`**: a `CALL` or
`STATICCALL` to `a` runs the code `a` holds; a `DELEGATECALL` or `CALLCODE` keeps the spawning
frame's address, so it is sent to `a` only from a frame running `code` as `a`, which sends no
`CALLCODE` and delegates only to `a`. -/
theorem CodeHeldFrame.spawn_code (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (dts : DelegatesToSelfAs a code) {F w : Frame.Run.Node} (h : CodeHeldFrame a code F)
    (hw : w ∈ Frame.Run.spine F.run) {f : Frame} {p : Pending} {pc : Nat}
    (hs : step w.start = .ok (.spawn f p pc)) :
    f.message.context.recipient = a → f.message.context.code = code := by
  intro ha
  have ctx := spine_context F.run w hw
  have hn : w.start.context.block.rules.stateGas = none := by
    rw [ctx]
    exact h.noStateGas
  have stored := (spine_keep_code F.run hsize h.stored).1 w hw
  obtain ⟨op, hop, ho⟩ := spawn_opcode hs
  by_cases hrec : F.start.context.recipient = a
  · obtain ⟨kinds, operand⟩ := dts F hrec (h.executes hrec) h.entered h.noStateGas w hw op hop
    by_cases hd : op = .delegatecall
    · subst hd
      obtain ⟨g, rest, hstack⟩ := operand rfl
      rw [hrec] at hstack
      exact delegatecall_spawn_code hn hstack stored hnd ho
    · refine spawn_code_at_recipient hs hn ha hsize stored hnd (fun _ hcc => ?_) (fun _ hdd => ?_)
      · rw [hop] at hcc
        cases hcc
        rcases kinds with k | k | k <;> cases k
      · rw [hop] at hdd
        cases hdd
        exact hd rfl
  · refine spawn_code_at_recipient hs hn ha hsize stored hnd (fun hr => ?_) (fun hr => ?_)
    · rw [ctx] at hr
      exact (hrec hr).elim
    · rw [ctx] at hr
      exact (hrec hr).elim

/-- **`CodeHeldFrame` is inherited by every child a frame enters.** -/
theorem CodeHeldFrame.child (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (dts : DelegatesToSelfAs a code) {F w : Frame.Run.Node} {f : Frame} {p : Pending} {pc : Nat}
    {cr : Frame.Running} {out : Except Fault Frame.Exit} (run : Frame.Run cr (.exit out))
    (h : CodeHeldFrame a code F) (hw : w ∈ Frame.Run.spine F.run)
    (hs : step w.start = .ok (.spawn f p pc)) (he : enter f = .run cr) :
    CodeHeldFrame a code ⟨cr, out, run⟩ := by
  obtain ⟨v, visited, atSite⟩ := visit_of_spine hw
  have gas : w.start.state.machine.gasMeasure < 2 ^ 63 :=
    atSite ▸ Frame.Run.visits_gasMeasure_lt F.run h.entered visited
  have stored := (spine_keep_code F.run hsize h.stored).1 w hw
  have coded : (w.start.state.world.state.get a).code.size ≠ 0 := by
    change (w.start.state.world.state.getCode a).size ≠ 0
    rw [stored]
    exact hsize
  refine ⟨((enter_code hs coded).1 cr he).trans stored, ?_, step_spawn_enter_entered hs he gas, ?_⟩
  · change cr.context.recipient = a → cr.context.code = code
    rw [Frame.enter_run_context he]
    exact h.spawn_code hsize hnd dts hw hs
  · change cr.context.block.rules.stateGas = none
    rw [(step_spawn_enter_context hs he).1, spine_context F.run w hw]
    exact h.noStateGas

/-- **Every call a frame of `CodeHeldFrame` tried that is sent to `a` runs `code`**, kept or
not. -/
theorem CodeHeldFrame.tried_calls_code (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (dts : DelegatesToSelfAs a code) {F : Frame.Run.Node} (h : CodeHeldFrame a code F) :
    ∀ made inside after, Item.call made inside after ∈ everywhere (tried F.run) →
      made.message.context.recipient = a → made.message.context.code = code := by
  intro made inside after hm ha
  obtain ⟨G, w, sp, hG, hw, hsp, -, hmsg⟩ := tried_call_site (P := CodeHeldFrame a code)
    (fun run hP hw hs hen => CodeHeldFrame.child hsize hnd dts run hP hw hs hen) F h made inside after hm
  obtain ⟨pending, pc, hs⟩ := Blanc.Lift.nodeSpawn_step hsp
  rw [hmsg] at ha ⊢
  exact hG.spawn_code hsize hnd dts hw hs ha

/-- **Every call a frame of `CodeHeldFrame` did that is sent to `a` runs `code`.** -/
theorem CodeHeldFrame.did_calls_code (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (dts : DelegatesToSelfAs a code) {F : Frame.Run.Node} (h : CodeHeldFrame a code F) :
    ∀ made inside after, Item.call made inside after ∈ everywhere (did F.run) →
      made.message.context.recipient = a → made.message.context.code = code := by
  intro made inside after hm
  obtain ⟨inside', hm'⟩ := call_did_tried F.run made inside after hm
  exact h.tried_calls_code hsize hnd dts made inside' after hm'

/-- A top-level call runs the code its entered frame runs: the frame takes the message's context. -/
theorem execution_context (root : TopLevel.Execution) :
    root.running.context = root.frame.message.context :=
  (Frame.enterWith_run root.entered).2.1

/-- **Every call in a top-level call's view that is sent to `a` runs `code`**, for a top-level
call whose frame is of `CodeHeldFrame`. -/
theorem root_calls_code (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (dts : DelegatesToSelfAs a code) {root : TopLevel.Execution}
    (h : CodeHeldFrame a code ⟨root.running, root.outcome, root.run⟩) :
    ∀ made inside after, Item.call made inside after ∈ everywhere [executionDid root] →
      made.message.context.recipient = a → made.message.context.code = code := by
  intro made inside after hm
  unfold executionDid at hm
  rw [everywhere, everywhere, List.append_nil] at hm
  rcases List.mem_cons.mp hm with here | hm
  · cases here
    rw [← execution_context]
    exact h.executes
  · by_cases hs : succeeded root.settled = true
    · rw [ite_eq_left hs] at hm
      exact h.did_calls_code hsize hnd dts made inside after hm
    · rw [ite_eq_right hs, everywhere] at hm
      cases hm

end Blanc.Chain
