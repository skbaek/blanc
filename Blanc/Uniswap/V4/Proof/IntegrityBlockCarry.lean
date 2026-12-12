import Blanc.Uniswap.V4.Proof.IntegrityBlockCarryFrame
import Blanc.Chain.CodePersists
import Blanc.Chain.WordsHistorySettlement
import Blanc.Chain.CodeHistoryOperationInput
import Blanc.Chain.CodeHistoryConstructor
import Blanc.Chain.RootCallerCode
import Blanc.Chain.EtherHistoryBalance
import Blanc.Chain.HashPremiseFacts
import Blanc.Uniswap.V4.Proof.SolvencyShared
import Blanc.Uniswap.V4.Proof.FeeAccrualCallBooks
import Blanc.Uniswap.V4.Proof.FeesOwedHelpers
import Blanc.Uniswap.V4.Proof.OwedCodeRoot

/-!
# The block carry (C2, unit U4)

Goal `blanc-uniswap-line-v1`, C2 unit U4: `BlockCarryStatement`, from the frame-level carry
(`integrityCarry`, `filedCarry` in `IntegrityBlockCarryFrame`). Two block carries run over the
block: the filed key first (its conclusion is `CarryHyps.filedAfter`), then the invariant. Both
carry an invariant that reads only the two contracts' storage, so the plumbing of a block's
operations is shared (`block_books`).
-/

namespace Blanc.Chain

open Jaune

/-- A prepared transaction starts with no account destroyed and none created. -/
theorem transaction_prepare_fresh {block : BlockContext} {s : State} {admitted : Transaction.Admitted}
    {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (h : Transaction.prepare block s admitted tx = .ok prepared) (a : Address) :
    a ∉ prepared.input.checkpoint.selfDestructs ∧ a ∉ prepared.input.checkpoint.createdAccounts := by
  unfold Transaction.prepare at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  exact ⟨Std.HashSet.not_mem_emptyWithCapacity, Std.HashSet.not_mem_emptyWithCapacity⟩

/-- **A system call's root is sent by the system address.** -/
theorem systemCall_root_caller {block : BlockContext} {s : State} {address : Address} {data : Bytes}
    {run : SystemCall.Result} (hn : block.rules.stateGas = none)
    (hsys : SystemCall.run block s address (s.getCode address) data = .ok run)
    {root : TopLevel.Execution} (hr : run.messageResult.execution? = some root) :
    root.frame.message.context.caller = systemAddress := by
  obtain ⟨-, hblock, -, -, htop⟩ := systemRun_input hsys
  obtain ⟨⟨_, hp⟩, _⟩ := topLevel_root_prepared htop hr
  rw [(topLevel_prepare_designator (by rw [hblock]; exact hn) hp).1]
  unfold SystemCall.run at hsys
  obtain ⟨_, _, hsys⟩ := Except.bind_eq_ok hsys
  obtain ⟨_, _, hsys⟩ := Except.bind_eq_ok hsys
  cases hsys
  rfl

namespace CallView

/-- A kept root's view: the root's call, then what its code did. -/
theorem mem_everywhere_executionDid_kept {root : TopLevel.Execution} (kept : succeeded root.settled = true)
    {x : Item} : x ∈ everywhere [executionDid root] ↔ x = executionDid root ∨ x ∈ everywhere (did root.run) := by
  unfold executionDid
  rw [ite_eq_left kept]
  simp only [everywhere, List.append_nil, List.mem_cons]

/-- **The carry for a recorded root, when only a kept root's frame is examined.** As
`SpineCarry.root`, with `Frm` asked of the root's frame only if the root is kept. -/
theorem SpineCarry.rootKept {Frm : Frame.Run.Node → Prop} {Jumped : Call → Prop}
    {Inv : World → Prop} {Seen : Item → Prop} (rules : SpineCarry Frm Jumped Inv Seen)
    (root : TopLevel.Execution) (frm : succeeded root.settled = true → Frm (rootNode root))
    (atCheckpoint : Inv root.frame.checkpoint.world)
    (entry : Inv root.frame.checkpoint.world → Inv root.running.state.world)
    (settles : succeeded root.settled = true → (∀ e, root.outcome = .ok e → Inv e.state.world) →
      Inv (settledWorld root))
    (observe : Inv root.running.state.world → Inv (settledWorld root) → Seen (executionDid root)) :
    Inv (settledWorld root) ∧ ∀ x ∈ everywhere [executionDid root], Seen x := by
  by_cases kept : succeeded root.settled = true
  · exact rules.root root (frm kept) atCheckpoint entry settles observe
  · have failed : Frame.settlementCommits root.frame root.outcome = false := by
      rw [← succeeded_bind_settle]
      exact Bool.eq_false_iff.mpr kept
    have settled : Inv (settledWorld root) := by
      rw [settledWorld_of_not_commits failed]
      exact atCheckpoint
    refine ⟨settled, ?_⟩
    have observed := observe (entry atCheckpoint) settled
    unfold executionDid at observed ⊢
    rw [ite_eq_right kept] at observed ⊢
    simp only [everywhere, List.nil_append, List.mem_singleton]
    rintro _ rfl
    exact observed

end CallView

end Blanc.Chain

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## The two contracts' code and storage across a block's operations -/

theorem Posm.code_size_gt_designator : 23 < Posm.code.size := by decide +kernel

theorem systemAddress_ne_posm : systemAddress ≠ Posm.addr := by decide +kernel

theorem systemAddress_ne_managerAddr : systemAddress ≠ manager := by decide +kernel

/-- Two worlds whose states keep both contracts' storage have the same books. -/
theorem SameBooks.of_unchanged {w w' : World} (posm : StorageUnchanged Posm.addr w.state w'.state)
    (mgr : StorageUnchanged manager w.state w'.state) : SameBooks w w' :=
  .of_storage posm mgr

/-- The two contracts hold their code at a state. -/
def CodesAt (s : State) : Prop :=
  s.getCode Posm.addr = Posm.code ∧ s.getCode manager = managerCode

/-- A property of worlds that reads only the two contracts' storage. -/
def BooksRespect (Inv : World → Prop) : Prop :=
  ∀ w w', SameBooks w w' → Inv w → Inv w'

/-- **What a block carry asks of each recorded root**: from the invariant at the root's
checkpoint, the invariant where it settles and the root's observation, for a root entered where
both contracts hold their code and sent by neither. -/
def RootRule {cfg : ChainConfig} (block : Block.Run cfg) (Inv : World → Prop)
    (Seen : TopLevel.Execution → Prop) : Prop :=
  ∀ root ∈ block.body.executions, RootCodeAt root Posm.addr Posm.code →
    RootCodeAt root manager managerCode → enterWith root.frame root.frame.checkpoint = .run root.running →
    root.frame.message.context.caller ≠ Posm.addr → root.frame.message.context.caller ≠ manager →
    Inv root.frame.checkpoint.world → Inv (settledWorld root) ∧ Seen root

theorem holdsContractCode_of {w : World} {a : Address} {code : ByteArray} (size : code.size ≠ 0)
    (nd : ¬ isValidDelegation code) (coded : w.state.getCode a = code) : HoldsContractCode w a := by
  change (w.state.getCode a).size ≠ 0 ∧ ¬ isValidDelegation (w.state.getCode a)
  rw [coded]
  exact ⟨size, nd⟩

/-- **One top-level message, for a block carry**: the invariant reaches the settlement, and an
entered root is observed. -/
theorem message_books {cfg : ChainConfig} {block : Block.Run cfg} {Inv : World → Prop}
    {Seen : TopLevel.Execution → Prop} (resp : BooksRespect Inv) (rule : RootRule block Inv Seen)
    {input : TopLevel.Input} {run : TopLevel.Result}
    (hn : input.message.context.block.rules.stateGas = none) (hin : InputCodeOK input)
    (codes : CodesAt input.checkpoint.world.state) (h : TopLevel.run input = .ok run)
    (recorded : ∀ root, run.execution? = some root → root ∈ block.body.executions)
    (callers : ∀ root, run.execution? = some root →
      root.frame.message.context.caller ≠ Posm.addr ∧ root.frame.message.context.caller ≠ manager)
    (inv : Inv input.checkpoint.world) :
    Inv (stateWorld (run.settlement input).state) ∧ ∀ root, run.execution? = some root → Seen root := by
  have holdsP := holdsContractCode_of Posm.code_size_ne Posm.code_not_designator codes.1
  have holdsM := holdsContractCode_of managerCode_size_ne Owed.managerCode_not_designator codes.2
  rcases topLevel_settlement_storage holdsP hn h with ⟨none, unP⟩ | ⟨root, entered, entry, unP, settledP⟩ <;>
    rcases topLevel_settlement_storage holdsM hn h with ⟨none', unM⟩ | ⟨root', entered', -, unM, -⟩
  · exact ⟨resp _ _ (.of_storage unP unM) inv, fun root entered => by rw [none] at entered; cases entered⟩
  · rw [none] at entered'
    cases entered'
  · rw [none'] at entered
    cases entered
  · rw [entered] at entered'
    cases entered'
    have codeP := topLevel_root_code_noStateGas Posm.code_size_ne Posm.code_not_designator hn hin codes.1
      h entered
    have codeM := topLevel_root_code_noStateGas managerCode_size_ne Owed.managerCode_not_designator hn hin
      codes.2 h entered
    obtain ⟨notP, notM⟩ := callers root entered
    obtain ⟨settled, seen⟩ := rule root (recorded root entered) codeP codeM entry notP notM
      (resp _ _ (.of_storage unP unM) inv)
    refine ⟨resp _ _ (.of_storage ?_ ?_) settled, fun x seenX => ?_⟩
    · exact congrArg (fun s : State => (s.get Posm.addr).storage) settledP
    · exact congrArg (fun s : State => (s.get manager).storage) settledP
    · rw [entered] at seenX
      cases seenX
      exact seen

/-- **No transaction's root is sent by an account holding code longer than a designator.** -/
theorem transaction_root_caller_ne_coded {block : BlockContext} {s : State} {output : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {nextOutput : BlockOutput}
    {a : Address} {code : ByteArray} (hsize : 23 < code.size) (hn : block.rules.stateGas = none)
    (hcode : s.getCode a = code) (htx : Transaction.run block s output tx index = .ok (run, nextOutput))
    {root : TopLevel.Execution} (hr : run.messageResult.execution? = some root) :
    root.frame.message.context.caller ≠ a := by
  unfold Transaction.run at htx
  obtain ⟨admitted, had, htx⟩ := Except.bind_eq_ok htx
  obtain ⟨prepared, hprep, htx⟩ := Except.bind_eq_ok htx
  obtain ⟨msg, hmsg, htx⟩ := Except.bind_eq_ok htx
  unfold Transaction.settle at htx
  obtain ⟨_, _, htx⟩ := Except.bind_eq_ok htx
  cases htx
  obtain ⟨⟨_, hp⟩, _⟩ := topLevel_root_prepared (Except.mapError_eq_ok_iff.mp hmsg) hr
  obtain ⟨-, hblock, -, -⟩ := transaction_prepare_start hprep
  rw [(topLevel_prepare_designator (by rw [hblock]; exact hn) hp).1,
    (transaction_prepare_etherCuts hprep).1]
  exact sender_ne_of_code hsize hcode (transaction_admitted_sender_code had)

/-- **A block carry of an invariant of the two contracts' storage**: under a fork code persists
under, from both contracts' code and the invariant at the block's parent, the same at its end,
and each recorded root observed, given the rule for a root. -/
theorem block_books {cfg : ChainConfig} {block : Block.Run cfg} {Inv : World → Prop}
    {Seen : TopLevel.Execution → Prop} (fork : CodePersistsFork block.fork) (resp : BooksRespect Inv)
    (rule : RootRule block Inv Seen)
    (initial : CodesAt block.parent.state ∧ Inv (stateWorld block.parent.state)) :
    (CodesAt block.post.state ∧ Inv (stateWorld block.post.state)) ∧
      ∀ root ∈ block.body.executions, Seen root := by
  let ctx := initBlockContext block.fork block.parent block.block.header
  have noGas : ctx.rules.stateGas = none := fork.1
  have only : ctx.rules.settlement.selfdestructOnlyCreated = true := fork.2
  refine carryBlockWithMembership (At := fun s => CodesAt s ∧ Inv (stateWorld s)) block initial ?_
  intro before op record after accepted inBody books
  refine carryRecordedOperationWithRoots (At := fun s => CodesAt s ∧ Inv (stateWorld s)) (block := ctx)
    (Relevant := fun root => root ∈ block.body.executions)
    ?_ ?_ ?_ accepted (fun root entered => List.mem_filterMap.mpr ⟨record, inBody, entered⟩) books
  · intro s ⟨codes, inv⟩ address amount
    have protP : s.Protected Posm.addr := Or.inr (by
      change (s.getCode Posm.addr).size ≠ 0
      rw [codes.1]
      exact Posm.code_size_ne)
    have protM : s.Protected manager := Or.inr (by
      change (s.getCode manager).size ≠ 0
      rw [codes.2]
      exact managerCode_size_ne)
    exact ⟨⟨code_addBalance Posm.code_size_ne codes.1 address amount,
      code_addBalance managerCode_size_ne codes.2 address amount⟩,
      resp _ _ (.of_unchanged (w := stateWorld s) (addBalance_storageUnchanged Posm.addr protP address amount)
        (addBalance_storageUnchanged manager protM address amount)) inv⟩
  · intro s output tx index run nextOutput acceptedTx roots ⟨codes, inv⟩
    obtain ⟨admitted, prepared, acceptedPrep, entryEq, messageRan⟩ := transaction_run_input acceptedTx
    obtain ⟨inputCode, inputBlock, posmAtInput⟩ := transaction_prepare_code Posm.code_size_ne codes.1 acceptedPrep
    obtain ⟨-, -, mgrAtInput⟩ := transaction_prepare_code managerCode_size_ne codes.2 acceptedPrep
    have inputNoGas : prepared.input.message.context.block.rules.stateGas = none := by
      rw [inputBlock]
      exact noGas
    have inputOnly : prepared.input.message.context.block.rules.settlement.selfdestructOnlyCreated = true := by
      rw [inputBlock]
      exact only
    have unP := transaction_prepare_storageUnchanged (a := Posm.addr)
      (by rw [codes.1]; exact Posm.code_size_ne) acceptedPrep
    have unM := transaction_prepare_storageUnchanged (a := manager)
      (by rw [codes.2]; exact managerCode_size_ne) acceptedPrep
    rw [entryEq] at messageRan
    obtain ⟨settledInv, seen⟩ := message_books (block := block) resp rule inputNoGas inputCode
      ⟨posmAtInput, mgrAtInput⟩ messageRan roots
      (fun root entered => ⟨transaction_root_caller_ne_coded Posm.code_size_gt_designator noGas codes.1
          acceptedTx entered,
        transaction_root_caller_ne_coded managerCode_size_gt_designator noGas codes.2 acceptedTx entered⟩)
      (resp _ _ (.of_unchanged (w := stateWorld s) unP unM) inv)
    have freshP := transaction_prepare_fresh acceptedPrep Posm.addr
    have freshM := transaction_prepare_fresh acceptedPrep manager
    have codeP := topLevel_settlement_code_cancun Posm.code_size_ne Posm.code_not_designator inputNoGas
      inputOnly inputCode posmAtInput freshP.1 freshP.2 messageRan
    have codeM := topLevel_settlement_code_cancun managerCode_size_ne Owed.managerCode_not_designator
      inputNoGas inputOnly inputCode mgrAtInput freshM.1 freshM.2 messageRan
    rw [← entryEq] at settledInv codeP codeM inputNoGas
    have suffixP := txSettledState_storageUnchanged Posm.code_size_ne inputNoGas codeP.1 codeP.2
    have suffixM := txSettledState_storageUnchanged managerCode_size_ne inputNoGas codeM.1 codeM.2
    rw [← txSettledState_of_run acceptedTx]
    exact ⟨⟨⟨txSettledState_keep_code Posm.code_size_ne codeP.1 codeP.2,
      txSettledState_keep_code managerCode_size_ne codeM.1 codeM.2⟩,
      resp _ _ (.of_unchanged (w' := stateWorld _) suffixP suffixM) settledInv⟩, seen⟩
  · intro s address data run acceptedSys roots ⟨codes, inv⟩
    obtain ⟨stateEq, inputBlock, inputCode, -, messageRan⟩ := systemRun_input acceptedSys
    obtain ⟨settledInv, seen⟩ := message_books (block := block) resp rule
      (by rw [inputBlock]; exact noGas) inputCode
      ⟨by rw [stateEq]; exact codes.1, by rw [stateEq]; exact codes.2⟩ messageRan roots
      (fun root entered => by
        rw [systemCall_root_caller noGas acceptedSys entered]
        exact ⟨systemAddress_ne_posm, systemAddress_ne_managerAddr⟩)
      (resp _ _ (.of_storage (by rw [stateEq]; rfl) (by rw [stateEq]; rfl)) inv)
    exact ⟨⟨⟨(systemRun_code_cancun Posm.code_size_ne Posm.code_not_designator noGas only codes.1
        acceptedSys).1,
      (systemRun_code_cancun managerCode_size_ne Owed.managerCode_not_designator noGas only codes.2
        acceptedSys).1⟩, settledInv⟩, seen⟩

/-! ## A recorded root -/

/-- **A root's entry and settlement keep the two contracts' books**: from the checkpoint to where
the root's code starts, and, for a kept root, from its frame's exit to where it settles. -/
theorem root_books {root : TopLevel.Execution} (codeP : RootCodeAt root Posm.addr Posm.code)
    (codeM : RootCodeAt root manager managerCode)
    (entry : enterWith root.frame root.frame.checkpoint = .run root.running) :
    SameBooks root.frame.checkpoint.world root.running.state.world ∧
      (succeeded root.settled = true →
        ∃ e, root.outcome = .ok e ∧ SameBooks e.state.world (settledWorld root)) := by
  have protP : root.frame.checkpoint.world.state.Protected Posm.addr := protected_of_code (by
    change (root.frame.checkpoint.world.state.getCode Posm.addr).size ≠ 0
    rw [codeP.checkpoint]
    exact Posm.code_size_ne)
  have protM : root.frame.checkpoint.world.state.Protected manager := protected_of_code (by
    change (root.frame.checkpoint.world.state.getCode manager).size ≠ 0
    rw [codeM.checkpoint]
    exact managerCode_size_ne)
  refine ⟨.of_storage
    ((enterWith_keeps_account Posm.addr root.frame _ protP codeP.depositOther).1 _ entry).storage
    ((enterWith_keeps_account manager root.frame _ protM codeM.depositOther).1 _ entry).storage,
    fun kept => ?_⟩
  have commits : Frame.settlementCommits root.frame root.outcome = true := by
    rw [← succeeded_bind_settle]
    exact kept
  obtain ⟨out, gas, sg, world, sub, trail, success⟩ := Frame.settlementCommits_iff.mp commits
  obtain ⟨e, rawExit, settled⟩ := Except.bind_eq_ok success
  have settledWorldEq : settledWorld root = world := by
    unfold settledWorld TopLevel.Execution.settled
    rw [success]
  refine ⟨e, rawExit, ?_⟩
  rw [settledWorldEq]
  exact .of_storage ((settle_world settled).2 Posm.addr codeP.depositOther).storage
    ((settle_world settled).2 manager codeM.depositOther).storage

/-- A kept root of a block of the history is a frame of the block's scope. -/
theorem ScopeFrame.ofRoot {hist : History} {block : Block.Run hist.cfg} (inHistory : block ∈ hist.runs)
    {root : TopLevel.Execution} (inBlock : root ∈ block.body.executions)
    (codeP : RootCodeAt root Posm.addr Posm.code) (codeM : RootCodeAt root manager managerCode)
    (kept : succeeded root.settled = true) : ScopeFrame (blockDid block) (rootNode root) :=
  ⟨FrameEntryFacts.ofRoot inHistory inBlock codeM, codeP.entry, codeP.executes,
    everywhere_of_keptRoot inBlock kept⟩

/-- A kept root's frame finishes. -/
theorem root_finished {root : TopLevel.Execution} (kept : succeeded root.settled = true) :
    Frame.rawFinished (rootNode root).exit = true :=
  Frame.finished_of_settlementCommits (by rw [← succeeded_bind_settle]; exact kept)

theorem filedKept_respect (read : World) (t : U256) : BooksRespect (FiledKept read t) :=
  fun _ _ same kept => kept.of_posm same.1

theorem integrityInv_respect (hist : History) (run : List Item) (read : World) (t : U256) :
    BooksRespect (IntegrityInvIn hist run read t) :=
  fun _ _ same inv => inv.of_sameBooks same

/-- **The filed-key carry over a recorded root.** -/
theorem filedRootRule {hist : History} {run : List Item} {read : World} {t : U256}
    {block : Block.Run hist.cfg} (inHistory : block ∈ hist.runs) (h : FiledHyps hist run read t (blockDid block)) :
    RootRule block (FiledKept read t) fun root => ∀ x ∈ everywhere [executionDid root], FiledSeen read t x := by
  intro root inBlock codeP codeM entry _ _ atCheckpoint
  obtain ⟨atEntry, settles⟩ := root_books codeP codeM entry
  exact (filedCarry h).rootKept root
    (fun kept => ⟨ScopeFrame.ofRoot inHistory inBlock codeP codeM kept, root_finished kept⟩)
    atCheckpoint (filedKept_respect read t _ _ atEntry)
    (fun kept exits => by
      obtain ⟨e, out, same⟩ := settles kept
      exact filedKept_respect read t _ _ same (exits e out))
    (fun _ settled => settled)

/-- A kept root's call is among what its block did. -/
theorem root_mem_blockDid {cfg : ChainConfig} {block : Block.Run cfg} {root : TopLevel.Execution}
    (inBlock : root ∈ block.body.executions) (kept : succeeded root.settled = true) :
    Item.call ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩ (did root.run)
      (settledWorld root) ∈ everywhere (blockDid block) := by
  apply mem_everywhere_blockDid.mpr
  refine ⟨root, inBlock, ?_⟩
  have member := (mem_everywhere_executionDid_kept kept (x := executionDid root)).mpr (.inl rfl)
  unfold executionDid at member ⊢
  rw [ite_eq_left kept] at member ⊢
  exact member

/-- **The integrity carry over a recorded root.** A kept root to the position manager sent by an
account that may act at the reading is jumped (`KeptBy`); any other root's frame, if kept, is one
the carry examines: its sender is neither contract. -/
theorem integrityRootRule {hist : History} {run : List Item} {read : World} {t : U256}
    {block : Block.Run hist.cfg} (inHistory : block ∈ hist.runs) (h : CarryHyps hist run read t (blockDid block)) :
    RootRule block (IntegrityInvIn hist run read t)
      fun root => ∀ x ∈ everywhere [executionDid root], IntegritySeenIn hist run read t x := by
  intro root inBlock codeP codeM entry notP notM atCheckpoint
  obtain ⟨atEntry, settles⟩ := root_books codeP codeM entry
  have started := atCheckpoint.of_sameBooks atEntry
  have ctx : root.running.context = root.frame.message.context := (Frame.enterWith_run entry).2.1
  let made : Call := ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩
  by_cases jump : succeeded root.settled = true ∧ IntegrityJumped read t made
  · obtain ⟨kept, jumped⟩ := jump
    obtain ⟨after, inside⟩ := integrityInv_jumped h (root_mem_blockDid inBlock kept) jumped started
    refine ⟨after, fun x member => ?_⟩
    rcases (mem_everywhere_executionDid_kept kept).mp member with rfl | inner
    · exact IntegrityInvIn.seen (made := made) started _ _
    · exact inside x inner
  · have sender : senderOf (rootNode root) = root.frame.message.context.caller := by
      change root.running.context.caller = _
      rw [ctx]
    refine (integrityCarry h).rootKept root (fun kept => ?_) atCheckpoint
      (fun inv => inv.of_sameBooks atEntry)
      (fun kept exits => by
        obtain ⟨e, out, same⟩ := settles kept
        exact (exits e out).of_sameBooks same)
      (fun started _ => IntegrityInvIn.seen (made := made) started _ _)
    refine ⟨ScopeFrame.ofRoot inHistory inBlock codeP codeM kept, root_finished kept,
      ⟨made, did root.run, settledWorld root, root_mem_blockDid inBlock kept, ctx.symm, kept⟩,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro recipient may
      apply jump
      refine ⟨kept, ⟨?_, ?_⟩, ?_⟩
      · change root.frame.message.context.recipient = Posm.addr
        rw [← ctx]
        exact recipient
      · change root.frame.message.context.code = Posm.code
        rw [← ctx]
        exact codeP.executes recipient
      · change Lp.ApprovedOrOwner read root.frame.message.context.caller t
        rw [← sender]
        exact may
    · intro _ isManager
      exact absurd (sender.symm.trans isManager) notM
    · intro _ _ isManager
      exact absurd (sender.symm.trans isManager) notM
    · intro _ _ isPosm
      exact absurd (sender.symm.trans isPosm) notP
    · intro _ isPosm
      exact absurd (sender.symm.trans isPosm) notP

/-! ## The hash premises, frame by frame (C5, and C3b's) -/

/-- **The position manager's hash premise at a frame of a block** (C5): a frame's hashing steps are
among what the block did, so its own hashes are among what the position manager hashed in the
history. -/
theorem posmApart_of_block {hist : History} {run : List Item} {read : World} {t : U256}
    {block : Block.Run hist.cfg} (inHistory : block ∈ hist.runs) :
    ∀ F, Listed (blockDid block) F → PosmFrame F → ∀ a, PosmSlotsApart hist read t a run →
      PosmPreApart (ownHashes F ++ watchedPre read t a) :=
  fun F listed frame _ apart => frame.preApart_of_seen apart
    (.inl ⟨block, inHistory, fun n inSpine _ => listed _ (mem_everywhere (spine_step_mem_did F.run n inSpine))⟩)

/-- **The manager's hash premise at a frame of a block** (C3b's): the frame's hashes are among what
the manager hashed in the history, the position the frame's `modifyLiquidity` names is among them,
and the reading's position's words are among those `ManagerSlotsApart` watches. -/
theorem managerApart_of_block {hist : History} {read : World} {t : U256} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) (apart : ManagerSlotsApart hist read t []) :
    ∀ F, Listed (blockDid block) F → ManagerFrame F → Frame.rawFinished F.exit = true → FrameSized F →
      PreApart (frameHashes F ++ namedPre F ++ (Lp.position read t).readPre) := by
  intro F listed frame finished sized
  unfold ManagerSlotsApart ManagerSlotsApartState managerPositionWords AccountSlotsApart at apart
  have hashed : ∀ b ∈ frameHashes F, b ∈ hist.runs.flatMap fun r => hashedBy manager (blockDid r) := by
    intro b member
    obtain ⟨node, inSpine, hashedAt⟩ := List.mem_filterMap.mp member
    rw [← managerHashed_eq]
    exact spine_hashes_mem_managerHashed inHistory listed frame.runsAs node inSpine b hashedAt
  apply hashSlotsApart_of_spacing apart.1 apart.2
  intro b member
  rcases List.mem_append.mp member with left | position
  · apply List.mem_append_left
    apply List.mem_append_left
    rcases List.mem_append.mp left with own | named
    · exact hashed b own
    · unfold namedPre at named
      by_cases sel : calldataSelector F.start.context.calldata = selModifyLiquidity
      · rw [ite_eq_left sel] at named
        have selWord := managerSelectorWord_of_selector (by decide) (sel.trans selModifyLiquidity_eq)
        exact hashed b (manager_modifyLiquidity_readPre_mem_frameHashes frame finished sized selWord b named)
      · rw [ite_eq_right sel] at named
        cases named
  · apply List.mem_append_right
    apply List.mem_append_left
    apply List.mem_append_left
    exact Finset.mem_toList.mpr (Finset.mem_union_left _ (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨_, Finset.mem_singleton_self _, List.mem_toFinset.mpr position⟩))))

/-! ## C2: the carry over one block -/

/-- **C2, proved: the carry over one block.** -/
theorem blockCarryStatement : BlockCarryStatement := by
  intro rules hist run freshAt posmFreshAt readAt t read n inHist forks inPlace exists_ runs callsBack
    keyFiled slotsApart readLe keptBy noPermit noZero callers keptAt
  have inHistory : hist.runs[n + 1] ∈ hist.runs := List.getElem_mem _
  have persists : ∀ r ∈ hist.runs, CodePersistsFork r.fork :=
    fun r member => codePersistsFork_of_mem (forks r member)
  obtain ⟨⟨⟨freshIn, freshM⟩, ⟨posmIn, freshP⟩⟩, freshLe, posmLe⟩ := inPlace
  have codesN : CodesAt (hist.runs[n]'(Nat.lt_of_succ_lt inHist)).post.state :=
    ⟨(isHistory_code_cancun hist.isHistory persists Posm.code_size_ne Posm.code_not_designator
        posmFreshAt posmIn freshP.1).1 n _ (by omega),
      (isHistory_code_cancun hist.isHistory persists managerCode_size_ne Owed.managerCode_not_designator
        freshAt freshIn freshM.1).1 n _ (by omega)⟩
  have parent := consecutive_block_boundary hist.isHistory n inHist
  rw [parent] at codesN keptAt
  have fork := persists _ inHistory
  have filedHyps : FiledHyps hist run read t (blockDid hist.runs[n + 1]) :=
    ⟨rules, runs _ (getElem_mem_drop inHist (by omega)), keyFiled, slotsApart.2,
      posmApart_of_block inHistory⟩
  obtain ⟨-, filedRoots⟩ := block_books fork (filedKept_respect read t)
    (filedRootRule inHistory filedHyps) ⟨codesN, keptAt.filedKept⟩
  have filedSeen := seen_blockDid filedRoots
  have carryHyps : CarryHyps hist run read t (blockDid hist.runs[n + 1]) :=
    { filedHyps with
      exists_ := exists_.2.1
      keptBy := keptBy
      noPermit := noPermit
      noZero := noZero
      callers := callers
      callsBack := callsBack _ (getElem_mem_drop inHist (by omega))
      managerApart := managerApart_of_block inHistory (WithdrawalSlotsApart.nil slotsApart).1
      filedAfter := fun made inside after member => filedSeen _ member }
  obtain ⟨⟨-, inv⟩, roots⟩ := block_books fork (integrityInv_respect hist run read t)
    (integrityRootRule inHistory carryHyps) ⟨codesN, keptAt, keptAt.filedKept⟩
  exact ⟨inv.1, fun made inside after member => seen_blockDid roots _ member⟩

end Blanc.V4.Proof
