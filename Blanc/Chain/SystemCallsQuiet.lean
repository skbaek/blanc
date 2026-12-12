import Blanc.Chain.CallFreeKeeps
import Blanc.Chain.TriedCallFrames
import Blanc.Chain.CodeHistoryRoute
import Blanc.Chain.CodePersists
import Blanc.Chain.CodeHistoryOperationInput
import Blanc.Chain.HistoryInProgress
import Blanc.Chain.WordsHistoryMessage

/-!
# A block's system calls into call-free code

Contract-neutral. The system calls a block makes before its transactions (EIP-4788's beacon-roots
call, EIP-2935's history-storage call: `Body.preExecutionOperations`) run the code at their target
as it is when they run, from the system address, with no value. If that code is call-free
(`CallFreeCode`), nonempty and no delegation designator (`QuietSystemCode`, decided on the bytes
read at the previous block's end), then, under the forks without state gas whose `SELFDESTRUCT`
schedules only an account created in the same transaction (Cancun through BPO2):

* every call among what the system calls did, at any depth, is a system call itself: sent by the
  system address, as a call, to one of the two targets (`preExecution_calls`);
* an account that is neither target, protected (nonzero nonce or code), keeps its nonce, code and
  storage across them (`preExecution_accountKept`).
-/

namespace Blanc.Chain

open Jaune CallView

/-- **No byte of the code is a call or creation opcode**, push data included. -/
def CallFreeCode (code : ByteArray) : Prop :=
  ∀ i (h : i < code.size), code[i].toMessageOp = none

/-- A call-free code decodes no call or creation at any program counter. -/
theorem getOp_ne_message_of_callFree {code : ByteArray} (quiet : CallFreeCode code) (pc : Nat)
    (op : Jaune.MessageOp) : code.getOp pc ≠ some (.next (.message op)) := by
  intro h
  unfold ByteArray.getOp at h
  split at h
  · rename_i hpc
    dsimp only at h
    split at h
    · split at h
      · cases h
      · cases h
      · cases h
      · cases hp : code[pc].toPlainOp <;> rw [hp] at h <;> cases h
    · rename_i hc
      rw [quiet pc hpc] at h
      cases h
    · cases hj : code[pc].toJumpOp <;> rw [hj] at h <;> cases h
    · cases hh : code[pc].toHaltOp <;> rw [hh] at h <;> cases h
    · cases h
  · cases h

/-- **A frame running call-free code spawns nothing.** -/
theorem step_not_spawn_of_callFree {r : Frame.Running} (quiet : CallFreeCode r.context.code)
    (f : Frame) (p : Pending) (pc : Nat) : step r ≠ .ok (.spawn f p pc) := by
  intro hs
  obtain ⟨op, hop, -⟩ := spawn_opcode hs
  exact getOp_ne_message_of_callFree quiet r.pc op hop

/-- Even when the root fails, call-free code entered no other frame. -/
theorem frames_of_callFree {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (quiet : CallFreeCode r.context.code) :
    t.frames = [⟨r, out, t⟩] := by
  rw [frames_eq_ranNodes]
  suffices h : ranNodes t = [] by rw [h]
  cases t with
  | halt => rw [ranNodes]
  | next hs rest =>
    have tail := frames_of_callFree rest quiet
    rw [frames_eq_ranNodes] at tail
    rw [ranNodes]
    exact (List.cons.inj tail).2
  | callDone hs => exact (step_not_spawn_of_callFree quiet _ _ _ hs).elim
  | callRan hs => exact (step_not_spawn_of_callFree quiet _ _ _ hs).elim
  | callDoneEnd hs => exact (step_not_spawn_of_callFree quiet _ _ _ hs).elim
  | callRanEnd hs => exact (step_not_spawn_of_callFree quiet _ _ _ hs).elim
termination_by sizeOf t

/-- **Nothing a frame running call-free code tried is a call.** -/
theorem tried_noCall_of_callFree {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    (quiet : CallFreeCode r.context.code) : NoCallItems (tried t) := by
  induction t with
  | stop r =>
    intro made inside after seen
    simp only [tried, List.not_mem_nil] at seen
  | halt hs =>
    intro made inside after seen
    simp only [tried, List.mem_singleton, reduceCtorEq] at seen
  | next hs rest ih =>
    intro made inside after seen
    rw [tried] at seen
    rcases List.mem_cons.mp seen with h | h
    · cases h
    · exact ih quiet made inside after h
  | callDone hs => exact (step_not_spawn_of_callFree quiet _ _ _ hs).elim
  | callRan hs => exact (step_not_spawn_of_callFree quiet _ _ _ hs).elim
  | callDoneEnd hs => exact (step_not_spawn_of_callFree quiet _ _ _ hs).elim
  | callRanEnd hs => exact (step_not_spawn_of_callFree quiet _ _ _ hs).elim

/-- **Nothing a frame running call-free code did is a call.** -/
theorem did_noCall_of_callFree {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    (quiet : CallFreeCode r.context.code) : NoCallItems (did t) := by
  intro made inside after seen
  obtain ⟨inside', h⟩ := call_did_tried t made inside after (mem_everywhere seen)
  exact (tried_noCall_of_callFree t quiet).everywhere made inside' after h


/-- **A system contract's code that makes no call**: call-free, nonempty, and not a delegation
designator, so the code a system call runs is this code. -/
structure QuietSystemCode (code : ByteArray) : Prop where
  callFree : CallFreeCode code
  nonempty : code.size ≠ 0
  notDelegation : ¬ isValidDelegation code

/-- A system message is prepared as posed, when its code is no delegation designator. -/
theorem systemInput_prepare {block : BlockContext} {q : State} {target : Address}
    {code : ByteArray} {data : Bytes} (hn : block.rules.stateGas = none)
    (hnd : ¬ isValidDelegation code) :
    TopLevel.prepare (TopLevel.systemInput block q target code data) =
      .ok (.frame (TopLevel.systemInput block q target code data).message
        (TopLevel.systemInput block q target code data).checkpoint 0) := by
  have hnone : block.rules.delegatedCodeAddress code = none := by
    unfold ForkRules.delegatedCodeAddress getDelegatedCodeAddress
    simp only [hnd, ↓reduceIte, ite_self]
  unfold TopLevel.systemInput
  dsimp only
  split <;>
  simp only [TopLevel.prepare, hn, TopLevel.prepareWithoutStateGas, TopLevel.applyAuthorizations,
    List.isEmpty_nil, Bool.or_true, ↓reduceIte, TopLevel.resolveCodeDelegation, hnone, bind,
    Except.bind]

/-- **A system call into quiet code runs that code as the system message posed it**: its code
execution, if any, is the system message's own frame, and the code it runs makes no call. -/
theorem systemRun_execution {block : BlockContext} {q : State} {target : Address} {data : Bytes}
    {sr : SystemCall.Result} (hn : block.rules.stateGas = none)
    (quiet : QuietSystemCode (q.getCode target))
    (h : SystemCall.run block q target (q.getCode target) data = .ok sr) {e : TopLevel.Execution}
    (he : sr.messageResult.execution? = some e) :
    e.frame.message = (TopLevel.systemInput block q target (q.getCode target) data).message ∧
      CallFreeCode e.running.context.code := by
  unfold SystemCall.run at h
  obtain ⟨run, hrun, h⟩ := Except.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  obtain ⟨result, refund, hframe, -⟩ := TopLevel.run_execution_settled hrun he
  unfold TopLevel.run at hrun
  rw [systemInput_prepare hn quiet.notDelegation] at hrun
  simp only [bind, Except.bind, TopLevel.Prepared.toPreparation, TopLevel.Preparation.run] at hrun
  obtain ⟨top, -, htop⟩ := map_ok_source hrun
  rw [hframe] at htop
  have hf := (TopLevel.Result.frame.inj htop).1
  have hctx := (Frame.enterWith_run e.entered).2.1
  refine ⟨by rw [← hf], ?_⟩
  rw [hctx, ← hf]
  exact quiet.callFree

/-- **What a system message is**: a call from the system address, with no value, to its target,
running the code it was given. -/
theorem systemInput_message (block : BlockContext) (q : State) (target : Address)
    (code : ByteArray) (data : Bytes) :
    (TopLevel.systemInput block q target code data).message.context.caller = systemAddress ∧
      (TopLevel.systemInput block q target code data).message.kind = .call ∧
      (TopLevel.systemInput block q target code data).message.target = some target ∧
      (TopLevel.systemInput block q target code data).message.context.recipient = target ∧
      (TopLevel.systemInput block q target code data).message.context.value = 0 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **A system call to one of `targets`**, with any data and index. -/
def SystemCallTo (targets : List Address) (op : BodyOperation) : Prop :=
  ∃ addr data idx, op = .systemCall addr data idx ∧ addr ∈ targets

/-- What a system call into quiet code ran, as a code execution: a system message to its target,
running call-free code. -/
def QuietSystemExecution (targets : List Address) (e : TopLevel.Execution) : Prop :=
  e.frame.message.context.caller = systemAddress ∧ e.frame.message.kind = .call ∧
    e.frame.message.target = some e.frame.message.context.recipient ∧
    e.frame.message.context.recipient ∈ targets ∧ CallFreeCode e.running.context.code

/-- **A recorded run of system calls into quiet code**: each operation is a system call to one of
`targets`, each of whose code is quiet where the run starts. Then every code execution it records
is a system message to one of `targets`, running call-free code, and the targets' codes are as
they were. -/
theorem systemCalls_executions {block : BlockContext} {p : Jaune.Body.InterimResult}
    {ops : List BodyOperation} {res : Body.RecordedResult} {targets : List Address}
    (hn : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hops : ∀ op ∈ ops, SystemCallTo targets op)
    (hquiet : ∀ addr ∈ targets, QuietSystemCode (p.state.getCode addr))
    (h : Body.runRecorded block p ops = .ok res) :
    ∀ e ∈ res.executions, QuietSystemExecution targets e := by
  induction ops generalizing p res with
  | nil =>
    cases h
    intro e he
    simp only [Body.RecordedResult.executions, List.filterMap_nil, List.not_mem_nil] at he
  | cons op ops ih =>
    unfold Body.runRecorded at h
    obtain ⟨⟨rec, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨tail, endPrefix⟩, hbody, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨addr, data, idx, rfl, hmem⟩ := hops _ List.mem_cons_self
    have hnext : ∀ x ∈ targets, QuietSystemCode (next.state.getCode x) := by
      intro x hx
      have q := hquiet x hx
      have kept := (stepRun_code_cancun q.nonempty q.notDelegation hn honly rfl hstep).1
      rw [kept]
      exact q
    have hrest := ih (fun o ho => hops o (List.mem_cons_of_mem _ ho)) hnext hbody
    simp only [Body.stepRecorded, Body.stepWith] at hstep
    obtain ⟨bytes, _, hstep⟩ := Except.bind_eq_ok hstep
    obtain ⟨sr, hsr, hstep⟩ := Except.bind_eq_ok hstep
    cases hstep
    have hrun := Except.mapError_eq_ok_iff.mp hsr
    intro e he
    simp only [Body.RecordedResult.executions, List.filterMap_cons,
      Body.OperationResult.execution?] at he
    cases hx : sr.messageResult.execution? with
    | none =>
      rw [hx] at he
      exact hrest e he
    | some e' =>
      rw [hx] at he
      rcases List.mem_cons.mp he with rfl | he
      · obtain ⟨hmsg, hcode⟩ := systemRun_execution hn (hquiet addr hmem) hrun hx
        obtain ⟨h1, h2, h3, h4, -⟩ := systemInput_message block p.state addr (p.state.getCode addr) bytes
        unfold QuietSystemExecution
        rw [hmsg]
        exact ⟨h1, h2, by rw [h3, h4], by rw [h4]; exact hmem, hcode⟩
      · exact hrest e he

/-- **The calls among what quiet system calls did are those system calls**: each call listed at
any depth is a top-level call (no caller frame) whose message is one of the executions'. -/
theorem quietExecutions_calls {targets : List Address} {es : List TopLevel.Execution}
    (quiet : ∀ e ∈ es, QuietSystemExecution targets e) :
    ∀ made inside after, Item.call made inside after ∈ everywhere (es.map executionDid) →
      made.caller = none ∧ made.message.context.caller = systemAddress ∧
        made.message.kind = .call ∧ made.message.target = some made.message.context.recipient ∧
        made.message.context.recipient ∈ targets := by
  induction es with
  | nil =>
    intro made inside after seen
    simp only [List.map_nil, everywhere, List.not_mem_nil] at seen
  | cons e rest ih =>
    intro made inside after seen
    have qe := quiet e List.mem_cons_self
    simp only [List.map_cons, executionDid, everywhere, List.mem_cons, List.mem_append] at seen
    rcases seen with same | inside' | later
    · rw [Item.call.injEq] at same
      rw [same.1]
      exact ⟨rfl, qe.1, qe.2.1, qe.2.2.1, qe.2.2.2.1⟩
    · have none : NoCallItems (if succeeded e.settled then did e.run else []) := by
        split
        · exact did_noCall_of_callFree e.run qe.2.2.2.2
        · intro m i a h
          exact List.not_mem_nil h
      exact (none.everywhere made inside after inside').elim
    · exact ih (fun x hx => quiet x (List.mem_cons_of_mem _ hx)) made inside after later

/-- A block's pre-execution operations are system calls to the beacon-roots and history-storage
contracts. -/
theorem preExecutionOperations_systemCalls (block : BlockContext) :
    ∀ op ∈ Body.preExecutionOperations block,
      SystemCallTo [beaconRootsAddress, historyStorageAddress] op := by
  intro op hop
  unfold Body.preExecutionOperations at hop
  dsimp only at hop
  rcases List.mem_append.mp hop with one | one <;> split at one
  · rcases List.mem_singleton.mp one with rfl
    exact ⟨_, _, _, rfl, List.mem_cons_self⟩
  · cases one
  · rcases List.mem_singleton.mp one with rfl
    exact ⟨_, _, _, rfl, List.mem_cons_of_mem _ List.mem_cons_self⟩
  · cases one

/-- **Every call among what a block's system calls did is one of those system calls**, when the
beacon-roots and history-storage contracts hold quiet code where they start: a top-level call
from the system address, as a call, to one of the two contracts. Under the forks without state
gas whose `SELFDESTRUCT` schedules only an account created in the same transaction. -/
theorem preExecution_calls {block : BlockContext} {p : Jaune.Body.InterimResult}
    {pre : Body.RecordedResult} (hn : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (beacon : QuietSystemCode (p.state.getCode beaconRootsAddress))
    (history : QuietSystemCode (p.state.getCode historyStorageAddress))
    (ran : Body.runRecorded block p (Body.preExecutionOperations block) = .ok pre) :
    ∀ made inside after, Item.call made inside after ∈ everywhere (pre.executions.map executionDid) →
      made.caller = none ∧ made.message.context.caller = systemAddress ∧
        made.message.kind = .call ∧ made.message.target = some made.message.context.recipient ∧
        (made.message.context.recipient = beaconRootsAddress ∨
          made.message.context.recipient = historyStorageAddress) := by
  have hq : ∀ addr ∈ [beaconRootsAddress, historyStorageAddress],
      QuietSystemCode (p.state.getCode addr) := by
    intro addr hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact beacon
    · exact history
  intro made inside after seen
  obtain ⟨h1, h2, h3, h4, h5⟩ := quietExecutions_calls
    (systemCalls_executions hn honly (preExecutionOperations_systemCalls block) hq ran)
    made inside after seen
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- **A system call into quiet code keeps every other protected account**: its nonce, code and
storage where the call settles are as where it started. -/
theorem systemRun_accountKept {block : BlockContext} {q : State} {target a : Address}
    {data : Bytes} {sr : SystemCall.Result} (hn : block.rules.stateGas = none)
    (quiet : QuietSystemCode (q.getCode target)) (hne : target ≠ a) (prot : q.Protected a)
    (h : SystemCall.run block q target (q.getCode target) data = .ok sr) :
    (sr.settlement.state.get a).nonce = (q.get a).nonce ∧
      (sr.settlement.state.get a).code = (q.get a).code ∧
      (sr.settlement.state.get a).storage = (q.get a).storage := by
  have hq := (systemRun_input h).1
  unfold SystemCall.run at h
  obtain ⟨run, hrun, h⟩ := Except.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  obtain ⟨-, hkind, -, hrec, -⟩ := systemInput_message block q target (q.getCode target) data
  unfold TopLevel.run at hrun
  rw [systemInput_prepare hn quiet.notDelegation] at hrun
  simp only [bind, Except.bind, TopLevel.Prepared.toPreparation, TopLevel.Preparation.run] at hrun
  obtain ⟨top, htop, rfl⟩ := map_ok_source hrun
  dsimp only at hq
  have hb : (TopLevel.systemInput block q target (q.getCode target) data).message.context.block.rules.stateGas
      = none := hn
  generalize hin : TopLevel.systemInput block q target (q.getCode target) data = input at *
  have hcp : input.checkpoint.world.state.Protected a := by rw [hq]; exact prot
  -- what the frame keeps of `a`, from its checkpoint to its successful world
  have kept : ∀ out gas meters w sub tr, top = .success out gas meters w sub tr →
      AccountKept a input.checkpoint.world w := by
    intro out gas meters w sub tr htopEq
    subst htopEq
    rw [Frame.runTop_eq] at htop
    split at htop
    · rename_i result henter
      rw [htop] at henter
      exact (enterWith_keeps_account a ⟨input.message, input.checkpoint⟩ input.checkpoint hcp
        (.inl hkind)).2 out gas meters w sub tr henter
    · rename_i r henter
      obtain ⟨x, hx, hs⟩ := Except.bind_eq_ok htop
      have kent := (enterWith_keeps_account a ⟨input.message, input.checkpoint⟩ input.checkpoint
        hcp (.inl hkind)).1 r henter
      have hctx : r.context = input.message.context := (Frame.enterWith_run henter).2.1
      have hcode : CallFreeCode r.context.code := by
        rw [hctx, ← hin]
        exact quiet.callFree
      have hr : r.context.recipient ≠ a := by rw [hctx, hrec]; exact hne
      have t : Frame.Run r (.exit (Frame.run r)) := Frame.Run.canonical r
      have kexit := run_endKept t hr (kent.prot hcp)
        ((did_noCall_of_callFree t hcode).noCodeRunsAs a) x hx
        (by rw [hx]; exact settle_success_rawFinished hs)
      exact kent.trans (kexit.trans ((settle_world hs).2 a (.inl hkind)))
  cases top with
  | success out gas meters w sub tr =>
    have k := kept out gas meters w sub tr rfl
    simp only [SystemCall.Result.settlement, TopLevel.Result.settlement, hb]
    rw [← hq]
    exact ⟨k.nonce, k.code, k.storage⟩
  | revert =>
    simp only [SystemCall.Result.settlement, TopLevel.Result.settlement, hb]
    rw [← hq]
    exact ⟨rfl, rfl, rfl⟩
  | halt =>
    simp only [SystemCall.Result.settlement, TopLevel.Result.settlement, hb]
    rw [← hq]
    exact ⟨rfl, rfl, rfl⟩

/-- **A recorded run of system calls into quiet code keeps every other protected account**: its
nonce, code and storage at the run's end are as at its start. -/
theorem systemCalls_accountKept {block : BlockContext} {p : Jaune.Body.InterimResult}
    {ops : List BodyOperation} {res : Body.RecordedResult} {targets : List Address} {a : Address}
    (hn : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hops : ∀ op ∈ ops, SystemCallTo targets op)
    (hquiet : ∀ addr ∈ targets, QuietSystemCode (p.state.getCode addr))
    (ha : a ∉ targets) (prot : p.state.Protected a)
    (h : Body.runRecorded block p ops = .ok res) :
    (res.final.state.get a).nonce = (p.state.get a).nonce ∧
      (res.final.state.get a).code = (p.state.get a).code ∧
      (res.final.state.get a).storage = (p.state.get a).storage := by
  induction ops generalizing p res with
  | nil =>
    cases h
    exact ⟨rfl, rfl, rfl⟩
  | cons op ops ih =>
    unfold Body.runRecorded at h
    obtain ⟨⟨rec, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨tail, endPrefix⟩, hbody, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨addr, data, idx, rfl, hmem⟩ := hops _ List.mem_cons_self
    have hnext : ∀ x ∈ targets, QuietSystemCode (next.state.getCode x) := by
      intro x hx
      have q := hquiet x hx
      have kept := (stepRun_code_cancun q.nonempty q.notDelegation hn honly rfl hstep).1
      rw [kept]
      exact q
    simp only [Body.stepRecorded, Body.stepWith] at hstep
    obtain ⟨bytes, _, hstep⟩ := Except.bind_eq_ok hstep
    obtain ⟨sr, hsr, hstep⟩ := Except.bind_eq_ok hstep
    cases hstep
    have hne : addr ≠ a := fun he => ha (he ▸ hmem)
    obtain ⟨k1, k2, k3⟩ := systemRun_accountKept hn (hquiet addr hmem) hne prot
      (Except.mapError_eq_ok_iff.mp hsr)
    have prot' : sr.settlement.state.Protected a := by
      unfold State.Protected
      rw [k1, k2]
      exact prot
    obtain ⟨r1, r2, r3⟩ := ih (fun o ho => hops o (List.mem_cons_of_mem _ ho)) hnext prot' hbody
    exact ⟨r1.trans k1, r2.trans k2, r3.trans k3⟩

/-- **A block's system calls keep every other protected account**, when the beacon-roots and
history-storage contracts hold quiet code where they start: an account that is neither, with a
nonzero nonce or code, has the same nonce, code and storage after them. -/
theorem preExecution_accountKept {block : BlockContext} {p : Jaune.Body.InterimResult}
    {pre : Body.RecordedResult} {a : Address} (hn : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (beacon : QuietSystemCode (p.state.getCode beaconRootsAddress))
    (history : QuietSystemCode (p.state.getCode historyStorageAddress))
    (notBeacon : a ≠ beaconRootsAddress) (notHistory : a ≠ historyStorageAddress)
    (prot : p.state.Protected a)
    (ran : Body.runRecorded block p (Body.preExecutionOperations block) = .ok pre) :
    (pre.final.state.get a).nonce = (p.state.get a).nonce ∧
      (pre.final.state.get a).code = (p.state.get a).code ∧
      (pre.final.state.get a).storage = (p.state.get a).storage := by
  have hq : ∀ addr ∈ [beaconRootsAddress, historyStorageAddress],
      QuietSystemCode (p.state.getCode addr) := by
    intro addr hmem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact beacon
    · exact history
  have ha : a ∉ [beaconRootsAddress, historyStorageAddress] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨notBeacon, notHistory⟩
  exact systemCalls_accountKept hn honly (preExecutionOperations_systemCalls block) hq ha prot ran

end Blanc.Chain
