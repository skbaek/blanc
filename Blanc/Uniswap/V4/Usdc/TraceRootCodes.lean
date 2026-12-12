import Blanc.Chain.RootTarget
import Blanc.Chain.TriedCallFrames
import Blanc.Uniswap.V4.Proof.WithdrawalJoinTx
import Blanc.Uniswap.V4.Usdc.TraceRoot

/-! # USDC code at recorded roots after the block-end reading -/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof ProxyWindows

variable {hist : History} {root : TopLevel.Execution} {freshAt readAt : Nat} {r : Address}

abbrev CodeState (s : State) := Codes (stateWorld s)

structure RootCodes (root : TopLevel.Execution) : Prop where
  fresh : root.running.Entered
  proxy : RootCodeAt root usdc PlacePoints.proxyCode
  impl : root.running.state.world.state.getCode usdcImpl = mainnetCodes.v22
  checker : root.running.state.world.state.getCode usdcSignatureChecker = mainnetCodes.lib
  target : root.frame.message.kind = .call →
    root.frame.message.target = some root.frame.message.context.recipient

theorem RootCodes.current {run : List Item} (h : RootCodes root)
    (start : Ready (wordsOf usdc root.frame.checkpoint.world))
    (track : succeeded root.settled = true → Tracks hist run (rootNode root)) :
    Current hist run root :=
  ⟨h.fresh, h.proxy, h.impl, h.checker, h.target, start, track⟩

private theorem implIn : usdcImpl ∈ usdcRunsAs := by decide +kernel
private theorem checkerIn : usdcSignatureChecker ∈ usdcRunsAs := by decide +kernel

private theorem CodeState.body {block : BlockContext} {s : State} {ops : List BodyOperation}
    {res : Body.RecordedResult} (h : CodeState s) (fork : CodePersistsFork block.fork)
    (ran : Body.runRecorded block (.init s) ops = .ok res)
    (fresh : ∀ root ∈ res.executions, root.running.Entered) :
    CodeState res.final.state ∧ ∀ root ∈ res.executions, RootCodes root := by
  have carry {a : Address} {code : ByteArray} (size : code.size ≠ 0)
      (plain : ¬ isValidDelegation code) (initial : s.getCode a = code) :
      res.final.state.getCode a = code ∧ ∀ root ∈ res.executions, RootCodeAt root a code :=
    carryBody (At := fun state => state.getCode a = code) (Seen := fun root => RootCodeAt root a code)
      (fun accepted stored => ⟨(stepRun_code_cancun size plain fork.1 fork.2 stored accepted).1,
        fun _ entry => stepRun_root_code size plain fork.1 stored accepted entry⟩) ran initial
  obtain ⟨proxy, p⟩ := carry ProxyCarry.code_size_ne ProxyCarry.code_not_designator h.proxy
  obtain ⟨impl, i⟩ := carry (mainnetMemberCodes.size_ne _ implIn)
    (mainnetMemberCodes.not_designator _ implIn) h.impl
  obtain ⟨checker, c⟩ := carry (mainnetMemberCodes.size_ne _ checkerIn)
    (mainnetMemberCodes.not_designator _ checkerIn) h.checker
  exact ⟨⟨proxy, impl, checker⟩, fun root mem => ⟨fresh root mem, p root mem, (i root mem).entry,
    (c root mem).entry, body_recorded_target fork.1 ran root mem⟩⟩

theorem CodeState.block {cfg : ChainConfig} {b : Block.Run cfg} (h : CodeState b.parent.state)
    (fork : b.fork ∈ managerForks) :
    CodeState b.post.state ∧ ∀ root ∈ b.body.executions, RootCodes root := by
  have fresh := Block.BodyRecord.executions_entered b.run_eq b.gasLimit_lt
  have post := b.post_state
  have ran := b.run_eq
  unfold Block.runBodyRecorded at ran
  obtain ⟨_, _, ran⟩ := Except.bind_eq_ok ran
  obtain ⟨⟨records, final⟩, body, ran⟩ := Except.bind_eq_ok ran
  rw [← post]
  rw [← Except.ok.inj ran] at fresh ⊢
  exact CodeState.body (res := ⟨records, final⟩) h (codePersistsFork_of_mem fork) body fresh

variable (forks : UnderManagerForks hist)
variable (read : UsdcRead PlacePoints.proxyCode mainnetCodes.v22 mainnetCodes.lib hist freshAt readAt r)

include read in
theorem CodeState.of_read (i : freshAt < hist.runs.length) :
    CodeState hist.runs[freshAt].post.state :=
  ⟨read.2.1.choose_spec, read.2.2.1.choose_spec, read.2.2.2.1.choose_spec⟩

include forks read in
private theorem CodeState.history :
    CodeState hist.now.state ∧ ∀ n (hn : n < hist.runs.length), freshAt ≤ n →
      CodeState hist.runs[n].post.state ∧
        (freshAt < n → ∀ root ∈ hist.runs[n].body.executions, RootCodes root) :=
  carryHistoryFromEnd (At := CodeState) (Seen := RootCodes) hist.isHistory
    (fun b mem h => CodeState.block (b := b) h (forks b mem)) freshAt read.2.1.choose
    (CodeState.of_read read _)

include forks read in
theorem CodeState.now : CodeState hist.now.state :=
  (CodeState.history forks read).1

include forks read in
theorem RootCodes.afterBlock {n : Nat} (hn : n < hist.runs.length) (later : freshAt < n)
    (mem : root ∈ hist.runs[n].body.executions) : RootCodes root :=
  ((CodeState.history forks read).2 n hn later.le).2 later root mem

theorem CodeState.landing (h : CodeState hist.now.state) (landing : BlockInProgress hist) :
    CodeState landing.state ∧
      ∀ root ∈ landing.pre.executions ++ landing.txs.executions, RootCodes root := by
  have joined := runRecorded_joined landing.preRan landing.txsRan
  rw [← executions_joined]
  refine CodeState.body h (codePersistsFork_of_mem landing.fork_mem) joined ?_
  intro root mem
  obtain ⟨record, member, eq⟩ := List.mem_filterMap.mp mem
  rcases List.mem_append.mp member with pre | txs
  · exact Body.runRecorded_preExecution_entered landing.gasLimit_lt landing.preRan record pre root eq
  · exact Body.runRecorded_transactionOperations_entered landing.gasLimit_lt landing.earlier
      landing.txsRan record txs root eq

include forks read in
theorem RootCodes.landing (landing : BlockInProgress hist)
    (mem : root ∈ landing.pre.executions ++ landing.txs.executions) : RootCodes root :=
  (CodeState.landing (CodeState.now forks read) landing).2 root mem

include forks read in
theorem RootCodes.next {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {c : CallTried}
    (tried : TriedInNext landing tx admitted root c) : RootCodes root := by
  have h := (CodeState.landing (CodeState.now forks read) landing).1
  obtain ⟨prep, f, prepared, entry⟩ := tried.2.1
  obtain ⟨frame, fresh, -⟩ := Lp.entered_of_prepares tried.1 landing.gasLimit_lt prepared entry
  obtain ⟨hp, _, framed⟩ := prepared
  have noGas : landing.block.rules.stateGas = none := (codePersistsFork_of_mem landing.fork_mem).1
  refine ⟨fresh, transactionStart_rootCodeAt noGas ProxyCarry.code_size_ne
    ProxyCarry.code_not_designator h.proxy hp framed entry,
    prepared_call_code (mainnetMemberCodes.size_ne _ implIn)
      (mainnetMemberCodes.not_designator _ implIn) noGas h.impl hp framed entry,
    prepared_call_code (mainnetMemberCodes.size_ne _ checkerIn)
      (mainnetMemberCodes.not_designator _ checkerIn) noGas h.checker hp framed entry, ?_⟩
  rw [frame]
  exact transaction_prepared_target noGas hp framed

end Blanc.V4.Usdc.Trace
