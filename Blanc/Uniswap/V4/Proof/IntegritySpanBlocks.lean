import Blanc.Uniswap.V4.Proof.IntegrityBlockCarry
import Blanc.Uniswap.V4.Proof.IntegrityManagerSpan
import Blanc.Uniswap.V4.Proof.IntegrityKeyFiled

/-!
# The companion's span up to the request (C2, unit U6, part 1)

Goal `blanc-uniswap-line-v1`, C2 unit U6, part 1: the pieces of `SpanCarryStatement` that do not
depend on what the owner's request does.

* **The removal call's actions** (`removalCallWith_eq_actionsRequest`): the removal call is the
  plain request of a decrease and a take of the pair, neither of which burns or mints.
* **The blocks after the reading** (`spanBlocks`): by `blockCarryStatement`, from the reading, as
  `v4_position_kept_of_pieces` does: the position is kept at the end of every block from the
  reading on and where the history ends; in each block after the reading nobody new may act
  (over the span's run `didSoFar landing ++ [attempt execution]`), and whoever may act leaves the
  position the same (`LeftTheSame`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## The removal call is a request with no burn and no minting -/

/-- **The actions of the removal call for an ask**: a decrease (`0x01`) with the ask's amount and
minima, then a take of the pool's pair (`0x11`) to the ask's recipient word. -/
def removalActions (K : PoolKey) (t : U256) (ask : Ask) : List PosmAction :=
  [⟨0x01, Lp.decreaseParamsWith t ask.amount ask.min0.val ask.min1.val⟩,
    ⟨0x11, Lp.takePairParams K.currency0 K.currency1 ask.recipientWord⟩]

/-- **The removal call is the plain request of its actions**, with the ask's deadline. -/
theorem removalCallWith_eq_actionsRequest (K : PoolKey) (t : U256) (ask : Ask) :
    removalCallWith K t ask = actionsRequest (.unlocking ask.deadline) (removalActions K t ask) := by
  have width : (Lp.abiBytes [0x01, 0x11]).length = 64 := by decide
  simp only [removalCallWith, actionsRequest, encodeActions, Lp.actions, width, Lp.unlockDataWith, bytesArray,
    removalActions, List.map_cons, List.map_nil, List.length_cons, List.length_nil, List.foldl_cons,
    List.foldl_nil, List.nil_append, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.append_assoc, List.singleton_append]

/-- Neither of the removal call's actions burns or mints. -/
theorem removalActions_spare (K : PoolKey) (t : U256) (ask : Ask) :
    ∀ act ∈ removalActions K t ask, act.Spares := by
  intro act member
  rcases List.mem_cons.mp member with rfl | member
  · exact ⟨show (0x01 : UInt8) ≠ 0x02 by decide, show (0x01 : UInt8) ≠ 0x03 by decide,
      show (0x01 : UInt8) ≠ 0x05 by decide⟩
  rcases List.mem_singleton.mp member with rfl
  exact ⟨show (0x11 : UInt8) ≠ 0x02 by decide, show (0x11 : UInt8) ≠ 0x03 by decide,
    show (0x11 : UInt8) ≠ 0x05 by decide⟩

/-! ## The hash premise's run, and who may act -/

/-- `NobodyNewIn` with nothing hashed beyond the history gives it over any `run`: an account apart
over `run` is apart over `[]` (`PosmSlotsApart.nil`). -/
theorem NobodyNewIn.of_nil {hist : History} {read : World} {t : U256} {run items : List Item}
    (nobody : NobodyNewIn hist read t [] items) : NobodyNewIn hist read t run items :=
  fun made inside after mem account apart may =>
    nobody made inside after mem account (PosmSlotsApart.nil apart) may

/-- The callers' hash premise over `run` gives it with nothing hashed beyond the history. -/
theorem CallersSlotsApartIn.nil {hist : History} {read : World} {t : U256} {run items : List Item}
    (callers : CallersSlotsApartIn hist read t run items) : CallersSlotsApartIn hist read t [] items :=
  fun made inside after mem runs => PosmSlotsApart.nil (callers made inside after mem runs)

/-- **Whoever may act where their call starts leaves the position the same**, where nobody new
may act: by `NobodyNewIn` (with the caller's hash premise) such a sender could act at the reading,
and `KeptBy` (part 1) says its call leaves the position the same. -/
theorem leftTheSame_of_nobodyNew {hist : History} {read : World} {t : U256} {run items : List Item}
    (keptBy : KeptBy hist read t run items) (callers : CallersSlotsApartIn hist read t run items)
    (nobody : NobodyNewIn hist read t run items) : LeftTheSame t items :=
  fun made inside after mem runs may =>
    (keptBy made inside after mem runs
      (nobody made inside after mem (sentBy made) (callers made inside after mem runs) may)).1

/-- An element of a list from index `i` on is the list's element at an index no less than `i`. -/
theorem exists_getElem_of_mem_drop {α : Type} {l : List α} {i : Nat} {x : α} (member : x ∈ l.drop i) :
    ∃ j, ∃ lt : j < l.length, i ≤ j ∧ l[j] = x := by
  obtain ⟨k, lt, eq⟩ := List.mem_iff_getElem.mp member
  rw [List.length_drop] at lt
  exact ⟨i + k, by omega, by omega, by rw [← eq, List.getElem_drop]⟩

/-! ## What the span reads at the reading -/

/-- **The reading, as the companion's premises give it**: the position exists at the end of block
`readAt` with the owner held, and the withdrawal's hash premise holds of it as read, over the
span's run. -/
theorem span_reading {hist : History} {freshAt posmFreshAt readAt : Nat} {held : Holding}
    {landing : BlockInProgress hist} {attempted : Item} {read : World} (forks : UnderManagerForks hist)
    (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held) (atRead : AtBlockEnd hist readAt read)
    (apart : SlotsApartAsRead hist readAt landing held attempted) :
    ExistsAtBlockEnd hist readAt held.t read ∧ Lp.owner read held.t = held.owner ∧
      WithdrawalSlotsApart hist read held.t (Lp.owner read held.t) (didSoFar landing ++ [attempted]) := by
  obtain ⟨_, heldAs⟩ := readEnds.2.1
  obtain ⟨inHist', readEq⟩ := atRead
  have ownerEq : Lp.owner read held.t = held.owner := by
    rw [readEq]
    exact heldAs.2.1
  have poolEq : Lp.poolKey read held.t = held.pool := by
    rw [readEq]
    exact heldAs.2.2.1
  have spacing := spacing_ne_zero_of_read forks readEnds inHist' (apart inHist').1
  have asRead : WithdrawalSlotsApart hist (stateWorld hist.runs[readAt].post.state) held.t
      held.owner (didSoFar landing ++ [attempted]) := apart inHist'
  rw [← readEq] at asRead
  refine ⟨⟨⟨inHist', readEq⟩, by rw [ownerEq]; exact heldAs.1, by rw [poolEq]; exact spacing⟩,
    ownerEq, ?_⟩
  rw [ownerEq]
  exact asRead

/-! ## The blocks after the reading -/

/-- **What the blocks after the reading give the span**: the position is kept at the end of every
block from the reading on and where the history ends; in every block after the reading nobody new
may act (over `run`), and whoever may act where their call starts leaves the position the same. -/
structure SpanBlocks (hist : History) (readAt : Nat) (run : List Item) (read : World) (t : U256) :
    Prop where
  atEnds : ∀ later, readAt ≤ later → ∀ inHist : later < hist.runs.length,
    KeptAtIn hist run read t (stateWorld hist.runs[later].post.state)
  atNow : KeptAtIn hist run read t (stateWorld hist.now.state)
  nobody : ∀ blk ∈ hist.runs.drop (readAt + 1), NobodyNewIn hist read t run (blockDid blk)
  same : ∀ blk ∈ hist.runs.drop (readAt + 1), LeftTheSame t (blockDid blk)

/-- **No call from the zero address from a later block on**: the premise from block `early` on
gives it from any block `late` no earlier, over the same block in progress and transaction. -/
theorem NoCallFromZeroThroughout.of_le {hist : History} {early late : Nat}
    {landing : BlockInProgress hist} {execution : TopLevel.Execution} (le : early ≤ late)
    (noZero : NoCallFromZeroThroughout hist early landing execution) :
    NoCallFromZeroThroughout hist late landing execution := by
  refine ⟨⟨fun blk member => ?_, noZero.1.2⟩, noZero.2⟩
  obtain ⟨j, inHist, after, rfl⟩ := exists_getElem_of_mem_drop member
  exact noZero.1.1 _ (getElem_mem_drop inHist (by omega))

/-- **The companion's blocks after the reading** (U6 part 1, item 1): by `blockCarryStatement`,
from the reading (`keptAtIn_read`), as `v4_position_kept_of_pieces` does but over the span's run
(`KeptBy` speaks of the accounts apart over it), with the premises read off the companion's:
`KeptBy` and `NoPermitAccepted` from `KeptThroughout`, no call from the zero address from
`NoCallFromZeroThroughout`, the callers' hash premise from `SpanSlotsApart`, and the position's from
`SlotsApartAsRead`, all over the span's run. -/
theorem spanBlocks (rules : PosmFrameRules) {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {landing : BlockInProgress hist} {execution : TopLevel.Execution} {read : World}
    (forks : UnderManagerForks hist) (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (atRead : AtBlockEnd hist readAt read)
    (runs : ∀ blk ∈ hist.runs.drop (posmFreshAt + 1), PosmCodeRunsIn (blockDid blk))
    (callsBack : ∀ blk ∈ hist.runs.drop (freshAt + 1), ManagerCallsBackToUnlocker (blockDid blk))
    (filed : KeyFiled read held.t) (kept : KeptThroughout hist readAt landing execution read held.t)
    (noZero : NoCallFromZeroThroughout hist readAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) :
    SpanBlocks hist readAt (didSoFar landing ++ [attempt execution]) read held.t := by
  have placed := readEnds.1
  obtain ⟨existing, -, slotsRun⟩ := span_reading forks readEnds atRead apart.1
  obtain ⟨readIn, readEq⟩ := existing.1
  have step : ∀ (n : Nat) (inHist : n + 1 < hist.runs.length), readAt ≤ n →
      KeptAtIn hist (didSoFar landing ++ [attempt execution]) read held.t
          (stateWorld (hist.runs[n]'(Nat.lt_of_succ_lt inHist)).post.state) →
      KeptAtIn hist (didSoFar landing ++ [attempt execution]) read held.t
          (stateWorld hist.runs[n + 1].post.state) ∧
        NobodyNewIn hist read held.t (didSoFar landing ++ [attempt execution]) (blockDid hist.runs[n + 1]) := by
    intro n inHist after before
    have member : hist.runs[n + 1] ∈ hist.runs.drop (readAt + 1) :=
      getElem_mem_drop inHist (Nat.succ_le_succ after)
    exact blockCarryStatement rules hist _ freshAt posmFreshAt readAt held.t read n inHist forks placed
      existing runs callsBack filed slotsRun after (kept.1.1 _ member) (kept.2.1 _ member)
      (noZero.1.1 _ member) (apart.2.1 _ member) before
  have all : ∀ later : Nat, readAt ≤ later → ∀ inHist : later < hist.runs.length,
      KeptAtIn hist (didSoFar landing ++ [attempt execution]) read held.t
        (stateWorld hist.runs[later].post.state) := by
    intro later le
    induction later, le using Nat.le_induction with
    | base =>
      intro inHist
      have atRead : stateWorld (hist.runs[readAt]'inHist).post.state = read := readEq.symm
      rw [atRead]
      exact keptAtIn_read hist _ read held.t
    | succ n le ih =>
      intro inHist
      exact (step n inHist le (ih (Nat.lt_of_succ_lt inHist))).1
  have nobody : ∀ blk ∈ hist.runs.drop (readAt + 1),
      NobodyNewIn hist read held.t (didSoFar landing ++ [attempt execution]) (blockDid blk) := by
    intro blk member
    obtain ⟨j, inHist, le, rfl⟩ := exists_getElem_of_mem_drop member
    obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
    exact (step n inHist (by omega) (all n (by omega) (Nat.lt_of_succ_lt inHist))).2
  have atLast := all (hist.runs.length - 1) (by omega) (by omega)
  rw [isHistory_last_post hist.isHistory (by omega)] at atLast
  exact ⟨all, atLast, nobody, fun blk member =>
    leftTheSame_of_nobodyNew (kept.1.1 blk member) (apart.2.1 blk member) (nobody blk member)⟩

end Blanc.V4.Proof


namespace Blanc.Chain

open Jaune

/-- **A recorded run carries a state property, with each record's membership**: the fold of
`carryBody` whose step rule also knows that the record is among the run's. -/
theorem carryRecordedMembers {At : State → Prop} {Seen : TopLevel.Execution → Prop}
    {block : BlockContext} {before : Body.InterimResult} {ops : List BodyOperation}
    {ran : Body.RecordedResult} (run : Body.runRecorded block before ops = .ok ran)
    (stepRule : ∀ {before : Body.InterimResult} {op record} {after : Body.InterimResult},
      Body.stepRecorded block before op = .ok (record, after) → record ∈ ran.records →
      At before.state → At after.state ∧ ∀ root, record.execution? = some root → Seen root)
    (initial : At before.state) :
    At ran.final.state ∧ ∀ root ∈ ran.executions, Seen root := by
  induction ops generalizing before ran with
  | nil =>
    unfold Body.runRecorded at run
    cases run
    exact ⟨initial, fun root member => by
      simp only [Body.RecordedResult.executions, List.filterMap_nil, List.not_mem_nil] at member⟩
  | cons op ops ih =>
    unfold Body.runRecorded at run
    obtain ⟨⟨record, next⟩, first, rest⟩ := Except.bind_eq_ok run
    obtain ⟨⟨tail, final⟩, tailRan, linked⟩ := Except.bind_eq_ok rest
    cases linked
    obtain ⟨after, firstSeen⟩ := stepRule first List.mem_cons_self initial
    obtain ⟨finalAt, tailSeen⟩ := ih tailRan
      (fun ran member => stepRule ran (List.mem_cons_of_mem _ member)) after
    refine ⟨finalAt, fun root member => ?_⟩
    obtain ⟨r, inRecords, entered⟩ := List.mem_filterMap.mp member
    rcases List.mem_cons.mp inRecords with rfl | inTail
    · exact firstSeen root entered
    · exact tailSeen root (List.mem_filterMap.mpr ⟨r, inTail, entered⟩)

namespace CallView

/-- What a top-level call among `roots` did is in what the list of them did. -/
theorem mem_everywhere_map_executionDid {roots : List TopLevel.Execution} {root : TopLevel.Execution}
    (member : root ∈ roots) {item : Item} (seen : item ∈ everywhere [executionDid root]) :
    item ∈ everywhere (roots.map executionDid) := by
  induction roots with
  | nil => cases member
  | cons head rest ih =>
    change item ∈ everywhere ([executionDid head] ++ rest.map executionDid)
    rcases List.mem_cons.mp member with rfl | inRest
    · exact mem_everywhere_append.mpr (.inl seen)
    · exact mem_everywhere_append.mpr (.inr (ih inRest))

end CallView

end Blanc.Chain

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## The two contracts' books over a recorded run -/

/-- **`RootRule` for the roots `Relevant` admits**: from the invariant at the root's checkpoint,
the invariant where it settles and the root's observation, for a root entered where both
contracts hold their code and sent by neither. `RootRule block` is its instance at
`(· ∈ block.body.executions)`. -/
def RootRuleOn (Relevant : TopLevel.Execution → Prop) (Inv : World → Prop)
    (Seen : TopLevel.Execution → Prop) : Prop :=
  ∀ root, Relevant root → RootCodeAt root Posm.addr Posm.code →
    RootCodeAt root manager managerCode → enterWith root.frame root.frame.checkpoint = .run root.running →
    root.frame.message.context.caller ≠ Posm.addr → root.frame.message.context.caller ≠ manager →
    Inv root.frame.checkpoint.world → Inv (settledWorld root) ∧ Seen root

/-- **One top-level message**, for the roots `Relevant` admits (`message_books`). -/
theorem message_booksOn {Relevant : TopLevel.Execution → Prop} {Inv : World → Prop}
    {Seen : TopLevel.Execution → Prop} (resp : BooksRespect Inv) (rule : RootRuleOn Relevant Inv Seen)
    {input : TopLevel.Input} {run : TopLevel.Result}
    (hn : input.message.context.block.rules.stateGas = none) (hin : InputCodeOK input)
    (codes : CodesAt input.checkpoint.world.state) (h : TopLevel.run input = .ok run)
    (recorded : ∀ root, run.execution? = some root → Relevant root)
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

/-- **One recorded body operation keeps both contracts' code and the invariant**, in a block
context under a fork code persists under: `block_books`'s step, for the roots `Relevant` admits. -/
theorem operation_books {ctx : BlockContext} (noGas : ctx.rules.stateGas = none)
    (only : ctx.rules.settlement.selfdestructOnlyCreated = true) {Relevant : TopLevel.Execution → Prop}
    {Inv : World → Prop} {Seen : TopLevel.Execution → Prop} (resp : BooksRespect Inv)
    (rule : RootRuleOn Relevant Inv Seen) {before after : Body.InterimResult} {op : BodyOperation}
    {record : Body.OperationResult} (ran : Body.stepRecorded ctx before op = .ok (record, after))
    (covered : ∀ root, record.execution? = some root → Relevant root)
    (initial : CodesAt before.state ∧ Inv (stateWorld before.state)) :
    (CodesAt after.state ∧ Inv (stateWorld after.state)) ∧
      ∀ root, record.execution? = some root → Seen root := by
  refine carryRecordedOperationWithRoots (At := fun s => CodesAt s ∧ Inv (stateWorld s)) (block := ctx)
    (Relevant := Relevant) ?_ ?_ ?_ ran covered initial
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
    obtain ⟨settledInv, seen⟩ := message_booksOn resp rule inputNoGas inputCode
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
    obtain ⟨settledInv, seen⟩ := message_booksOn resp rule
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

/-- **A carry of an invariant of the two contracts' storage over a recorded run** (`block_books`
over any recorded run): from both contracts' code and the invariant where the run starts, the
same where it ends, and each of its roots observed, given the rule for a root of the run. -/
theorem recorded_books {ctx : BlockContext} (noGas : ctx.rules.stateGas = none)
    (only : ctx.rules.settlement.selfdestructOnlyCreated = true) {Inv : World → Prop}
    {Seen : TopLevel.Execution → Prop} (resp : BooksRespect Inv) {before : Body.InterimResult}
    {ops : List BodyOperation} {ran : Body.RecordedResult}
    (run : Body.runRecorded ctx before ops = .ok ran) (rule : RootRuleOn (· ∈ ran.executions) Inv Seen)
    (initial : CodesAt before.state ∧ Inv (stateWorld before.state)) :
    (CodesAt ran.final.state ∧ Inv (stateWorld ran.final.state)) ∧ ∀ root ∈ ran.executions, Seen root :=
  carryRecordedMembers (At := fun s => CodesAt s ∧ Inv (stateWorld s)) run (fun accepted member books => operation_books noGas only resp rule accepted
    (fun _ entered => List.mem_filterMap.mpr ⟨_, member, entered⟩) books) initial

/-! ## A root whose call view is listed -/

/-- **A kept root whose call view is listed is a frame of the scope**, from its entry facts. -/
theorem ScopeFrame.ofListedRoot {L : List Item} {root : TopLevel.Execution}
    (facts : FrameEntryFacts (rootNode root)) (codeP : RootCodeAt root Posm.addr Posm.code)
    (listedRoot : ∀ x ∈ everywhere [executionDid root], x ∈ everywhere L)
    (kept : succeeded root.settled = true) : ScopeFrame L (rootNode root) :=
  ⟨facts, codeP.entry, codeP.executes, fun x seen => listedRoot x (mem_everywhere_executionDid kept seen)⟩

/-- A kept root's call is listed where its call view is. -/
theorem root_call_listed {L : List Item} {root : TopLevel.Execution}
    (listedRoot : ∀ x ∈ everywhere [executionDid root], x ∈ everywhere L)
    (kept : succeeded root.settled = true) :
    Item.call ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩ (did root.run)
      (settledWorld root) ∈ everywhere L := by
  have member := listedRoot _ ((mem_everywhere_executionDid_kept kept (x := executionDid root)).mpr (.inl rfl))
  unfold executionDid at member
  rw [ite_eq_left kept] at member
  exact member

/-- **The filed-key carry over one root whose call view is listed** (`filedRootRule`'s step). -/
theorem filedRootStep {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    (h : FiledHyps hist run read t L) {root : TopLevel.Execution}
    (facts : FrameEntryFacts (rootNode root)) (codeP : RootCodeAt root Posm.addr Posm.code)
    (codeM : RootCodeAt root manager managerCode)
    (entry : enterWith root.frame root.frame.checkpoint = .run root.running)
    (listedRoot : ∀ x ∈ everywhere [executionDid root], x ∈ everywhere L)
    (atCheckpoint : FiledKept read t root.frame.checkpoint.world) :
    FiledKept read t (settledWorld root) ∧ ∀ x ∈ everywhere [executionDid root], FiledSeen read t x := by
  obtain ⟨atEntry, settles⟩ := root_books codeP codeM entry
  exact (filedCarry h).rootKept root
    (fun kept => ⟨ScopeFrame.ofListedRoot facts codeP listedRoot kept, root_finished kept⟩)
    atCheckpoint (filedKept_respect read t _ _ atEntry)
    (fun kept exits => by
      obtain ⟨e, out, same⟩ := settles kept
      exact filedKept_respect read t _ _ same (exits e out))
    (fun _ settled => settled)

/-- **The integrity carry over one root whose call view is listed** (`integrityRootRule`'s step,
over any `run`): a kept root jumped by `KeptBy`, or examined, its sender being neither
contract. -/
theorem integrityRootStep {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    (h : CarryHyps hist run read t L) {root : TopLevel.Execution}
    (facts : FrameEntryFacts (rootNode root)) (codeP : RootCodeAt root Posm.addr Posm.code)
    (codeM : RootCodeAt root manager managerCode)
    (entry : enterWith root.frame root.frame.checkpoint = .run root.running)
    (notP : root.frame.message.context.caller ≠ Posm.addr)
    (notM : root.frame.message.context.caller ≠ manager)
    (listedRoot : ∀ x ∈ everywhere [executionDid root], x ∈ everywhere L)
    (atCheckpoint : IntegrityInvIn hist run read t root.frame.checkpoint.world) :
    IntegrityInvIn hist run read t (settledWorld root) ∧
      ∀ x ∈ everywhere [executionDid root], IntegritySeenIn hist run read t x := by
  obtain ⟨atEntry, settles⟩ := root_books codeP codeM entry
  have started := atCheckpoint.of_sameBooks atEntry
  have ctx : root.running.context = root.frame.message.context := (Frame.enterWith_run entry).2.1
  let made : Call := ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩
  by_cases jump : succeeded root.settled = true ∧ IntegrityJumped read t made
  · obtain ⟨kept, jumped⟩ := jump
    obtain ⟨after, inside⟩ := integrityInv_jumped h (root_call_listed listedRoot kept) jumped started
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
    refine ⟨ScopeFrame.ofListedRoot facts codeP listedRoot kept, root_finished kept,
      ⟨made, did root.run, settledWorld root, root_call_listed listedRoot kept, ctx.symm, kept⟩,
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

/-! ## The manager's hash premise, frame by frame -/

/-- **The manager's hash premise at a frame whose hashes are among the hashed** (C3b's): if what
the frame hashed is among what the manager hashed in the history and in `run`, the frame's hashes,
the position its `modifyLiquidity` names and the reading's position's words are apart.
`managerApart_of_block` is the case `run = []`. -/
theorem managerApart_of_hashed {hist : History} {read : World} {t : U256} {run : List Item}
    (apart : ManagerSlotsApart hist read t run) {F : Frame.Run.Node} (frame : ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (hashed : ∀ b ∈ frameHashes F,
      b ∈ (hist.runs.flatMap fun r => hashedBy manager (blockDid r)) ++ hashedBy manager run) :
    PreApart (frameHashes F ++ namedPre F ++ (Lp.position read t).readPre) := by
  unfold ManagerSlotsApart ManagerSlotsApartState managerPositionWords AccountSlotsApart at apart
  apply hashSlotsApart_of_spacing apart.1 apart.2
  intro b member
  rcases List.mem_append.mp member with left | position
  · apply List.mem_append_left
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

/-- **A frame listed among `run`'s items hashes only what is hashed in `run`.** -/
theorem hashStepsSeen_of_listed {L run : List Item} {F : Frame.Run.Node} (listed : Listed L F)
    (within : ∀ x ∈ everywhere L, x ∈ everywhere run) : HashStepsSeen F run :=
  fun n inSpine _ => within _ (listed _ (mem_everywhere (spine_step_mem_did F.run n inSpine)))

/-! ## The block in progress -/

/-- **The block's top-level calls so far enter as `RootEntry` says.** -/
theorem landing_rootsOK {hist : History} (landing : BlockInProgress hist) :
    ∀ root ∈ landing.pre.executions ++ landing.txs.executions, RootEntry root := by
  have found : ∀ root ∈ landing.pre.executions ++ landing.txs.executions,
      ∃ record, (record ∈ landing.pre.records ∨ record ∈ landing.txs.records) ∧
        record.execution? = some root := by
    intro root member
    obtain ⟨record, hrec, entry⟩ := List.mem_filterMap.mp
      (show root ∈ (⟨landing.pre.records ++ landing.txs.records, landing.txs.final⟩ :
        Body.RecordedResult).executions by rw [executions_joined]; exact member)
    exact ⟨record, List.mem_append.mp hrec, entry⟩
  refine Lp.rootsOK_of_landing landing (fun root member => ?_) (fun root member => ?_)
  · obtain ⟨record, inPre | inTxs, entry⟩ := found root member
    · exact Body.runRecorded_preExecution_entered landing.gasLimit_lt landing.preRan record inPre root entry
    · exact Body.runRecorded_transactionOperations_entered landing.gasLimit_lt landing.earlier
        landing.txsRan record inTxs root entry
  · obtain ⟨record, inPre | inTxs, entry⟩ := found root member
    · exact Body.runRecorded_preExecution_calldata_length_lt_two_pow_63 landing.gasLimit_lt
        landing.preRan record inPre root entry
    · exact Body.runRecorded_transactionOperations_calldata_length_lt_two_pow_63
        landing.gasLimit_lt landing.earlier landing.txsRan record inTxs root entry

/-- **Both contracts hold their code where the history ends**, from their fresh blocks. -/
theorem codesAt_now {hist : History} (forks : UnderManagerForks hist) {freshAt posmFreshAt readAt : Nat}
    (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt) : CodesAt hist.now.state := by
  obtain ⟨⟨fresh, ⟨posmIn, freshP⟩⟩, -, -⟩ := placed
  exact ⟨(isHistory_code_cancun hist.isHistory (fun r member => codePersistsFork_of_mem (forks r member))
      Posm.code_size_ne Posm.code_not_designator posmFreshAt posmIn freshP.1).2,
    managerCode_now forks fresh⟩

/-- **From where a transaction lands to where its call's code starts, the books are the same**:
preparing the transaction and the call keeps both contracts' storage. -/
theorem transactionStart_books {ctx : BlockContext} (noGas : ctx.rules.stateGas = none) {state : State}
    (codes : CodesAt state) {admitted : Transaction.Admitted} {tx : Jaune.Transaction}
    {prepared : Transaction.Prepared} (prepares : Transaction.prepare ctx state admitted tx = .ok prepared)
    {f : Frame} {refund : Nat}
    (framed : TopLevel.prepare prepared.input = .ok (.frame f.message f.checkpoint refund))
    {execution : TopLevel.Execution} (entered : f.topLevelExecution? = some execution) :
    SameBooks (stateWorld state) execution.running.state.world := by
  obtain ⟨inputCode, inputBlock, posmAtInput⟩ := transaction_prepare_code Posm.code_size_ne codes.1 prepares
  obtain ⟨-, -, mgrAtInput⟩ := transaction_prepare_code managerCode_size_ne codes.2 prepares
  have inputNoGas : prepared.input.message.context.block.rules.stateGas = none := by
    rw [inputBlock]
    exact noGas
  have unP := transaction_prepare_storageUnchanged (a := Posm.addr)
    (by rw [codes.1]; exact Posm.code_size_ne) prepares
  have unM := transaction_prepare_storageUnchanged (a := manager)
    (by rw [codes.2]; exact managerCode_size_ne) prepares
  have keptP := prepare_accountKept
    (holdsContractCode_of Posm.code_size_ne Posm.code_not_designator posmAtInput) inputNoGas framed
  have keptM := prepare_accountKept
    (holdsContractCode_of managerCode_size_ne Owed.managerCode_not_designator mgrAtInput) inputNoGas framed
  obtain ⟨atP, -, depositP, -⟩ := prepare_code_noStateGas Posm.code_size_ne Posm.code_not_designator
    inputNoGas inputCode posmAtInput framed
  obtain ⟨atM, -, depositM, -⟩ := prepare_code_noStateGas managerCode_size_ne
    Owed.managerCode_not_designator inputNoGas inputCode mgrAtInput framed
  obtain ⟨running, entry, rfl⟩ := Frame.topLevelExecution?_eq_some entered
  have protP : f.checkpoint.world.state.Protected Posm.addr := protected_of_code (by
    change (f.checkpoint.world.state.getCode Posm.addr).size ≠ 0
    rw [atP]
    exact Posm.code_size_ne)
  have protM : f.checkpoint.world.state.Protected manager := protected_of_code (by
    change (f.checkpoint.world.state.getCode manager).size ≠ 0
    rw [atM]
    exact managerCode_size_ne)
  exact .of_unchanged (w := stateWorld state)
    (StorageUnchanged.trans unP (StorageUnchanged.trans keptP.storage
      ((enterWith_keeps_account Posm.addr f _ protP depositP).1 _ entry).storage))
    (StorageUnchanged.trans unM (StorageUnchanged.trans keptM.storage
      ((enterWith_keeps_account manager f _ protM depositM).1 _ entry).storage))

/-- **What the block in progress gives the span** (U6 part 1, item 2), over the span's run
`run = didSoFar landing ++ [attempt execution]`: the blocks after the reading (`SpanBlocks`); both
contracts' code and the invariant where the withdrawal's transaction lands, and the invariant
where its call's code starts; in what the block did so far nobody new may act, and whoever may
act leaves the position the same. `ClosedAndSameThroughout`'s first two parts are `atLanding`'s
`KeptAtIn` (`atLanding.1.1`, `atLanding.1.2.2`). -/
structure SpanLanding (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (read : World) (t : U256) : Prop where
  blocks : SpanBlocks hist readAt (didSoFar landing ++ [attempt execution]) read t
  codes : CodesAt landing.state
  atLanding : IntegrityInvIn hist (didSoFar landing ++ [attempt execution]) read t landing.world
  atStart : IntegrityInvIn hist (didSoFar landing ++ [attempt execution]) read t
    execution.running.state.world
  nobody : NobodyNewIn hist read t (didSoFar landing ++ [attempt execution]) (didSoFar landing)
  same : LeftTheSame t (didSoFar landing)

/-- **The companion's span up to the withdrawal's call** (U6 part 1, items 1 and 2): the blocks
after the reading by `spanBlocks`, then the two block carries (the filed key, then the invariant)
over the block in progress's recorded run, by `recorded_books`, with the hash premise over the
span's run and the frames listed by `didSoFar landing`; then the transaction's preparation and
entry (`transactionStart_books`). -/
theorem spanLanding (rules : PosmFrameRules) {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {read : World}
    (forks : UnderManagerForks hist) (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (atRead : AtBlockEnd hist readAt read) (isRun : IsRunAs landing tx admitted execution)
    (runs : ∀ blk ∈ hist.runs.drop (posmFreshAt + 1), PosmCodeRunsIn (blockDid blk))
    (runsSpan : PosmCodeRunsIn (didSoFar landing ++ [attempt execution]))
    (callsBack : ∀ blk ∈ hist.runs.drop (freshAt + 1), ManagerCallsBackToUnlocker (blockDid blk))
    (callsBackSpan : ManagerCallsBackToUnlocker (didSoFar landing ++ [attempt execution]))
    (filed : KeyFiled read held.t) (kept : KeptThroughout hist readAt landing execution read held.t)
    (noZero : NoCallFromZeroThroughout hist readAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) :
    SpanLanding hist readAt landing execution read held.t := by
  have blocks := spanBlocks rules forks readEnds atRead runs callsBack filed kept noZero apart
  obtain ⟨existing, -, slotsRun⟩ := span_reading forks readEnds atRead apart.1
  have within : ∀ x ∈ everywhere (didSoFar landing), x ∈ everywhere (didSoFar landing ++ [attempt execution]) :=
    fun x member => mem_everywhere_append.mpr (.inl member)
  have fork := codePersistsFork_of_mem landing.fork_mem
  have joined := runRecorded_joined landing.preRan landing.txsRan
  have roots := landing_rootsOK landing
  have codesNow := codesAt_now forks readEnds.1
  have listedRoot : ∀ root ∈ landing.pre.executions ++ landing.txs.executions,
      ∀ x ∈ everywhere [executionDid root], x ∈ everywhere (didSoFar landing) :=
    fun root member x seen => mem_everywhere_map_executionDid member seen
  have filedHyps : FiledHyps hist (didSoFar landing ++ [attempt execution]) read held.t (didSoFar landing) :=
    ⟨rules, fun made inside after mem => runsSpan made inside after (within _ mem), filed, slotsRun.2,
      fun F listed frame _ apartA => frame.preApart_of_seen apartA (.inr (hashStepsSeen_of_listed listed within))⟩
  obtain ⟨-, filedRoots⟩ := recorded_books fork.1 fork.2 (filedKept_respect read held.t) joined
    (fun root member codeP codeM entry _ _ atCheckpoint => by
      rw [executions_joined] at member
      exact filedRootStep filedHyps ((roots root member).facts codeM) codeP codeM entry
        (listedRoot root member) atCheckpoint)
    ⟨codesNow, blocks.atNow.filedKept⟩
  rw [executions_joined] at filedRoots
  have carryHyps : CarryHyps hist (didSoFar landing ++ [attempt execution]) read held.t (didSoFar landing) :=
    { filedHyps with
      exists_ := existing.2.1
      keptBy := kept.1.2.1
      noPermit := kept.2.2.1
      noZero := noZero.1.2
      callers := apart.2.2.1
      callsBack := fun made inside after mem => callsBackSpan made inside after (within _ mem)
      managerApart := fun F listed frame finished sized => managerApart_of_hashed slotsRun.1 frame finished
        sized fun b own => List.mem_append_right _
          (ownHashes_mem_hashedBy frame.runsAs (hashStepsSeen_of_listed listed within) b own)
      filedAfter := fun made inside after member => by
        obtain ⟨root, inRoots, inRoot⟩ := mem_everywhere_executions member
        exact filedRoots root inRoots _ inRoot }
  obtain ⟨⟨codesLanding, atLanding⟩, integrityRoots⟩ := recorded_books fork.1 fork.2
    (fun _ _ same inv => IntegrityInvIn.of_sameBooks same inv) joined
    (fun root member codeP codeM entry notP notM atCheckpoint => by
      rw [executions_joined] at member
      exact integrityRootStep carryHyps ((roots root member).facts codeM) codeP codeM entry notP notM
        (listedRoot root member) atCheckpoint)
    ⟨codesNow, blocks.atNow, blocks.atNow.filedKept⟩
  rw [executions_joined] at integrityRoots
  have nobody : NobodyNewIn hist read held.t (didSoFar landing ++ [attempt execution]) (didSoFar landing) := by
    intro made inside after member
    obtain ⟨root, inRoots, inRoot⟩ := mem_everywhere_executions member
    exact integrityRoots root inRoots _ inRoot
  obtain ⟨prep, f, ⟨prepares, refund, framed⟩, entered⟩ := isRun
  refine ⟨blocks, codesLanding, atLanding, ?_, nobody,
    leftTheSame_of_nobodyNew kept.1.2.1 apart.2.2.1 nobody⟩
  exact atLanding.of_sameBooks (transactionStart_books fork.1 codesLanding prepares framed entered)

end Blanc.V4.Proof
