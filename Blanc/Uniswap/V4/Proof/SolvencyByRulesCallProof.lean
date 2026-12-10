import Blanc.Uniswap.V4.Headline.SolvencyByRules
import Blanc.Uniswap.V4.Proof.SolvencyTokenProof
import Blanc.Uniswap.V4.Proof.SolvencyShared
import Blanc.Chain.EtherHistoryCalls
import Blanc.Chain.EtherHistoryBalance
import Blanc.Chain.RootCallerCode
import Blanc.Chain.CodeHistoryConstructor
import Blanc.Chain.CodeHistoryOperationInput
import Blanc.Chain.TransferSelector
import Blanc.Lift.QuietFrameStorage
import Blanc.Lift.UniswapV4.PoolManager.CallClassified
import Blanc.Lift.UniswapV4.PoolManager.SelfTransferSelector

/-!
# Native call-view proof of `RulesGiveHonesty` and `v4_solvent_by_rules_headline`

Proves the restated by-rules solvency headline directly on Jaune's `Frame.Run` and
`Blanc.Chain.CallView` (no points list, no `Scan`, no `StackLocks`).

Main deliverables:
* `no_manager_root_caller_call`: after `FreshAtBlockEnd hist k`, no root in block `n > k`
  has `manager` as its caller.
* `frame_did_calls_classified`: every child call in `everywhere (did F.run)` has caller-route
  semantics (`transfersValue → caller = ctx.recipient`) and, when sent by `manager`, matches a
  classified `Sent` role (`IsManagerCall`) or is static.
* `did_static_storage` & `movesFrom_wordsKept`: static calls preserve all storage words
  (hence `B.token.reads` and `B.allowanceReads`) across `movesFrom`.
* `quiet_did_words` & `self_transfer_quiet_call`: when `B.token.addr = manager`, a manager
  `transfer` to `manager` preserves all storage words across `movesFrom`.
* `rulesGiveHonesty_native : RulesGiveHonesty`.
* `v4_solvent_by_rules_headline_native : v4_solvent_by_rules_headline`.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4 Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PoolManager

/-! ## 1. No root frame has `manager` as its caller (`no_manager_root_caller_call`) -/

private theorem systemAddress_ne_manager_call : systemAddress ≠ manager := by decide +kernel

private theorem rootCaller_of_topLevel {input : TopLevel.Input} {run : TopLevel.Result} {root : TopLevel.Execution}
    (hn : input.message.context.block.rules.stateGas = none)
    (htop : TopLevel.run input = .ok run) (hr : run.execution? = some root)
    (hne : input.message.context.caller ≠ manager) :
    root.frame.message.context.caller ≠ manager := by
  obtain ⟨⟨_, hp⟩, _⟩ := topLevel_root_prepared htop hr
  rw [(topLevel_prepare_designator hn hp).1]
  exact hne

private theorem systemCall_root_caller_ne {block : BlockContext} {s : State} {address : Address}
    {data : Bytes} {run : SystemCall.Result}
    (hn : block.rules.stateGas = none)
    (hsys : SystemCall.run block s address (s.getCode address) data = .ok run) :
    ∀ root, run.messageResult.execution? = some root → root.frame.message.context.caller ≠ manager := by
  intro root hr
  obtain ⟨-, hblock, -, -, htop⟩ := systemRun_input hsys
  have hcaller : run.input.message.context.caller = systemAddress := by
    unfold SystemCall.run at hsys
    obtain ⟨_, _, hsys⟩ := Except.bind_eq_ok hsys
    obtain ⟨_, _, hsys⟩ := Except.bind_eq_ok hsys
    cases hsys
    rfl
  exact rootCaller_of_topLevel (by rw [hblock]; exact hn) htop hr
    (by rw [hcaller]; exact systemAddress_ne_manager_call)

private theorem transaction_root_caller_ne {block : BlockContext} {s : State} {output : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {nextOutput : BlockOutput}
    (hn : block.rules.stateGas = none) (hcode : s.getCode manager = managerCode)
    (htx : Transaction.run block s output tx index = .ok (run, nextOutput)) :
    ∀ root, run.messageResult.execution? = some root → root.frame.message.context.caller ≠ manager := by
  intro root hr
  unfold Transaction.run at htx
  obtain ⟨admitted, had, htx⟩ := Except.bind_eq_ok htx
  obtain ⟨prepared, hprep, htx⟩ := Except.bind_eq_ok htx
  obtain ⟨msg, hmsg, htx⟩ := Except.bind_eq_ok htx
  unfold Transaction.settle at htx
  obtain ⟨_, _, htx⟩ := Except.bind_eq_ok htx
  have htop : TopLevel.run prepared.input = .ok run.messageResult := by
    cases htx
    exact Except.mapError_eq_ok_iff.mp hmsg
  have hne : admitted.sender ≠ manager :=
    sender_ne_of_code managerCode_size_gt_designator hcode (transaction_admitted_sender_code had)
  obtain ⟨-, hblock, -, -⟩ := transaction_prepare_start hprep
  obtain ⟨hcaller, -, -, -⟩ := transaction_prepare_etherCuts hprep
  exact rootCaller_of_topLevel (by rw [hblock]; exact hn) htop hr (by rw [hcaller]; exact hne)

/-- One operation of a block's body, in any block context without state gas, from a state that
holds the manager's code: the code stays, and the top-level call the operation enters, if any,
finds the manager's code in place, is not sent by the manager, and is not static. -/
private theorem stepRecorded_rootFacts {ctx : BlockContext} (blockNoGas : ctx.rules.stateGas = none)
    {before after : Body.InterimResult} {op : BodyOperation} {record : Body.OperationResult}
    (accepted : Body.stepRecorded ctx before op = .ok (record, after))
    (code : before.state.getCode manager = managerCode) :
    after.state.getCode manager = managerCode ∧ ∀ root, record.execution? = some root →
      RootCodeAt root manager managerCode ∧ root.frame.message.context.caller ≠ manager ∧
        root.running.context.isStatic = false := by
  have seenCode (root : TopLevel.Execution) (entered : record.execution? = some root) :
      RootCodeAt root manager managerCode :=
    stepRun_root_code (block := ctx) managerCode_size_ne Owed.managerCode_not_designator blockNoGas code accepted entered
  have nextCode : after.state.getCode manager = managerCode :=
    (stepRun_code_noDeletion (block := ctx) managerCode_size_ne Owed.managerCode_not_designator blockNoGas code accepted
      fun root entered visit inRoot recipient =>
        (code_in_root (seenCode root entered) inRoot (beq_iff_eq.mpr recipient)).2.1).1
  refine ⟨nextCode, fun root entered => ⟨seenCode root entered, ?_,
    stepRun_root_dynamic accepted entered⟩⟩
  revert root
  cases op with
  | transaction tx index =>
    simp only [Body.stepRecorded, Body.stepWith] at accepted
    obtain ⟨⟨run, bout⟩, htx, hEq⟩ := Except.bind_eq_ok accepted
    cases hEq
    exact transaction_root_caller_ne blockNoGas code htx
  | systemCall address data index =>
    simp only [Body.stepRecorded, Body.stepWith] at accepted
    obtain ⟨_, _, accepted⟩ := Except.bind_eq_ok accepted
    obtain ⟨run, hrun, hEq⟩ := Except.bind_eq_ok accepted
    cases hEq
    exact systemCall_root_caller_ne blockNoGas (Except.mapError_eq_ok_iff.mp hrun)
  | requestCall _ address index =>
    simp only [Body.stepRecorded, Body.stepWith] at accepted
    obtain ⟨run, hrun, hEq⟩ := Except.bind_eq_ok accepted
    cases hEq
    exact systemCall_root_caller_ne blockNoGas (requestCall_native hrun)
  | withdrawals _ _ =>
    simp only [Body.stepRecorded, Body.stepWith] at accepted
    cases accepted
    intro _ hr; cases hr
  | rewards _ _ _ =>
    simp only [Body.stepRecorded, Body.stepWith] at accepted
    cases accepted
    intro _ hr; cases hr
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at accepted
    obtain ⟨_, _, accepted⟩ := Except.bind_eq_ok accepted
    cases accepted
    intro _ hr; cases hr
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at accepted
    cases accepted
    intro _ hr; cases hr
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at accepted
    obtain ⟨_, _, accepted⟩ := Except.bind_eq_ok accepted
    cases accepted
    intro _ hr; cases hr

private theorem no_manager_root_caller_block {cfg : ChainConfig} (block : Block.Run cfg)
    (noGas : block.fork.ruleSet.stateGas = none)
    (initial : block.parent.state.getCode manager = managerCode) :
    block.post.state.getCode manager = managerCode ∧
      ∀ root ∈ block.body.executions, root.frame.message.context.caller ≠ manager := by
  refine carryBlock (At := fun state => state.getCode manager = managerCode)
    (Seen := fun root => root.frame.message.context.caller ≠ manager) block initial ?_
  intro before op record after accepted code
  have blockNoGas :
      (initBlockContext block.fork block.parent block.block.header).rules.stateGas = none := noGas
  obtain ⟨nextCode, seen⟩ := stepRecorded_rootFacts blockNoGas accepted code
  exact ⟨nextCode, fun root entered => (seen root entered).2.1⟩

/-- **After `FreshAtBlockEnd hist k`, no root in a later block `n > k` has `manager` as its caller.** -/
theorem no_manager_root_caller_call {hist : History} (forks : UnderManagerForks hist)
    {k n : Nat} (hn : n < hist.runs.length) (fresh : FreshAtBlockEnd hist k) (hkn : k < n) :
    ∀ root ∈ hist.runs[n].body.executions, root.frame.message.context.caller ≠ manager := by
  obtain ⟨hk, freshState⟩ := fresh
  exact ((carryHistoryFromEnd (At := fun state => state.getCode manager = managerCode)
    (Seen := fun root => root.frame.message.context.caller ≠ manager) hist.isHistory
    (fun block recorded => no_manager_root_caller_block block (forks.noStateGas block recorded))
    k hk freshState.1).2 n hn (Nat.le_of_lt hkn)).2 hkn

/-! ## 3. Classification of calls inside `did F.run` (`frame_did_calls_classified`) -/

private theorem isManagerCall_of_matches {role : Sent} {v : Frame.Run.Visit} {sp : Spawn} {made : Call}
    (hcaller : made.caller = some v.node.start.context) (hmsg : made.message = sp.child.message)
    (hm : role.Matches v sp) : IsManagerCall role made := by
  obtain ⟨hrec, hmc, hkind, hrest⟩ := hm
  refine ⟨⟨v.node.start.context, hcaller, hrec, hmsg ▸ hmc, hmsg ▸ hkind⟩, ?_⟩
  unfold IsOfKind IsTransferCall IsBalanceCall IsHookCall IsUnlockCallback IsEtherPayment GoesTo
  cases role with
  | transfer currency recipient amount =>
    obtain ⟨-, ht, hne, hst, hv, hcd⟩ := hrest
    exact ⟨hmsg ▸ ht, hne, hmsg ▸ hst, hmsg ▸ hv, hmsg ▸ hcd⟩
  | balanceOf currency =>
    obtain ⟨-, ht, hne, hst, hv, hcd⟩ := hrest
    exact ⟨hmsg ▸ ht, hne, hmsg ▸ hst, hmsg ▸ hv, hmsg ▸ hcd⟩
  | hook key cb =>
    obtain ⟨-, ht, hv, hsel, hkey⟩ := hrest
    exact ⟨hmsg ▸ ht, hmsg ▸ hv, hmsg ▸ hsel, hmsg ▸ hkey⟩
  | unlockCallback opener =>
    obtain ⟨-, ht, hop, hv, hsel⟩ := hrest
    exact ⟨hmsg ▸ ht, ⟨v.node.start.context, hcaller, hop.symm⟩, hmsg ▸ hv, hmsg ▸ hsel⟩
  | payEther recipient amount =>
    obtain ⟨-, ht, hv, hcd⟩ := hrest
    exact ⟨hmsg ▸ ht, hmsg ▸ hv, hmsg ▸ hcd⟩

/-- A node of a frame's spine is the node of one of the frame's visits. -/
theorem spine_visit_exists {F w : Frame.Run.Node} (found : w ∈ Frame.Run.spine F.run) :
    ∃ v : Frame.Run.Visit, v.node = w ∧ v ∈ Frame.Run.visits F.run := by
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp found
  have inSpine : i < (Frame.Run.spine F.run).length := (List.getElem?_eq_some_iff.mp atIndex).1
  have inOffsets : i < (spinePos F.run).length := by rwa [spinePos_length]
  have atOffset := List.getElem?_eq_getElem inOffsets
  have atEvent := (spine_events F.run [] true true [] 0 i w _ atIndex atOffset).1
  exact ⟨spineVisit w [] true true [] i, rfl,
    List.mem_filterMap.mpr ⟨.visit (spineVisit w [] true true [] i), List.mem_of_getElem? atEvent, rfl⟩⟩

private theorem frame_spine_memPotential {F : Frame.Run.Node} (facts : FrameEntryFacts F) :
    ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63 := by
  intro z hz
  obtain ⟨v, rfl, hv⟩ := spine_visit_exists hz
  exact (Frame.Run.visits_memoryPotential_le F.run facts.noStateGas hv).trans_lt
    (Blanc.Chain.entered_memoryPotential_lt facts.entered)

private theorem node_lt_of_child {F w ch : Frame.Run.Node}
    (wMem : w ∈ Frame.Run.spine F.run) (childOf : Frame.Run.Node.Sub ch w) :
    Frame.Run.Node.lt ch F := by
  by_cases same : w = F
  · exact .single (same ▸ childOf)
  · exact Relation.TransGen.trans (.single childOf)
      (((Frame.Run.Node.prefix_iff_mem_spine F w).mpr wMem).lt same)

private theorem spine_did_calls_classified {F : Frame.Run.Node} (facts : FrameEntryFacts F)
    (descend : ∀ ch : Frame.Run.Node, Frame.Run.Node.lt ch F → FrameEntryFacts ch →
      ∀ made inside after, Item.call made inside after ∈ everywhere (did ch.run) →
        ∃ ctx, made.caller = some ctx ∧
          (made.message.transfersValue = true → made.message.context.caller = ctx.recipient) ∧
          (RunsAs manager ctx = true →
            (∃ role : Sent, IsManagerCall role made) ∨ made.message.context.isStatic = true)) :
    ∀ {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)),
      (⟨r, out, t⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run →
      ∀ made inside after, Item.call made inside after ∈ everywhere (did t) →
        ∃ ctx, made.caller = some ctx ∧
          (made.message.transfersValue = true → made.message.context.caller = ctx.recipient) ∧
          (RunsAs manager ctx = true →
            (∃ role : Sent, IsManagerCall role made) ∨ made.message.context.isStatic = true) := by
  have classifySpawn :
      ∀ {w : Frame.Run.Node} {child : Frame} {p : Pending} {pc : Nat} {sp : Spawn} {made : Call},
        w ∈ Frame.Run.spine F.run →
        step w.start = .ok (.spawn child p pc) →
        spawnOf (bare w) = some sp →
        sp.child = child →
        made.caller = some w.start.context →
        made.message = child.message →
        ∃ ctx, made.caller = some ctx ∧
          (made.message.transfersValue = true → made.message.context.caller = ctx.recipient) ∧
          (RunsAs manager ctx = true →
            (∃ role : Sent, IsManagerCall role made) ∨ made.message.context.isStatic = true) := by
    intro w child p pc sp made wMem hs hsp hspc hcaller hmsg
    have wCtx : w.start.context = F.start.context := spine_context F.run w wMem
    have wNoGas : w.start.context.block.rules.stateGas = none := by rw [wCtx]; exact facts.noStateGas
    obtain ⟨_, _, hroute⟩ := step_spawn_etherRoute hs wNoGas
    refine ⟨w.start.context, hcaller, fun htv => ?_, fun hruns => ?_⟩
    · rw [hmsg] at htv ⊢
      exact hroute.1 htv
    · have wRec : w.start.context.recipient = manager := beq_iff_eq.mp hruns
      have fRec : F.start.context.recipient = manager := by rw [← wCtx]; exact wRec
      have hcls := managerFrame_classified (facts.executes fRec) facts.entered.pc facts.noStateGas fRec
        (frame_spine_memPotential facts) w wMem (bare w) sp rfl hsp
      rcases hcls with ⟨role, hmatch⟩ | hst
      · exact Or.inl ⟨role, isManagerCall_of_matches hcaller (by rw [hmsg, hspc]) hmatch⟩
      · exact Or.inr (by rw [hmsg, ← hspc]; exact hst)
  intro r out t
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
      (out : Except Fault Frame.Exit) (he : e = .exit out),
      (⟨r, out, he ▸ t⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run →
      ∀ made inside after, Item.call made inside after ∈ everywhere (did (he ▸ t)) →
        ∃ ctx, made.caller = some ctx ∧
          (made.message.transfersValue = true → made.message.context.caller = ctx.recipient) ∧
          (RunsAs manager ctx = true →
            (∃ role : Sent, IsManagerCall role made) ∨ made.message.context.isStatic = true) from
    aux t out rfl
  intro r e t
  induction t with
  | stop => intro _ he; cases he
  | halt hs =>
    intro out he _ made inside after hm
    cases he
    rw [did, everywhere] at hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · rw [everywhere] at h; cases h
  | callDoneEnd hs hen hres | callRanEnd hs hen _ hres =>
    intro out he _ made inside after hm
    cases he
    rw [did, everywhere] at hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · rw [everywhere] at h; cases h
  | next hs rest ih =>
    intro out he wMem made inside after hm
    cases he
    let w : Frame.Run.Node := ⟨_, out, .next hs rest⟩
    let w₁ : Frame.Run.Node := ⟨_, out, rest⟩
    have w₁Mem : w₁ ∈ Frame.Run.spine F.run :=
      mem_spine_trans wMem (by
        rw [Blanc.Lift.spine_of_parentNext_some (nd := w) (nx := w₁) rfl]
        exact List.mem_cons_of_mem _ (Blanc.Lift.spine_self_mem w₁))
    rw [did, everywhere] at hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · exact ih out rfl w₁Mem made inside after h
  | @callDone r child pending pc result state _ hs hen hres rest ih =>
    intro out he wMem made inside after hm
    cases he
    let w : Frame.Run.Node := ⟨r, out, .callDone hs hen hres rest⟩
    let w₁ : Frame.Run.Node := ⟨_, out, rest⟩
    have w₁Mem : w₁ ∈ Frame.Run.spine F.run :=
      mem_spine_trans wMem (by
        rw [Blanc.Lift.spine_of_parentNext_some (nd := w) (nx := w₁) rfl]
        exact List.mem_cons_of_mem _ (Blanc.Lift.spine_self_mem w₁))
    rw [did, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rw [everywhere] at hm
      rcases List.mem_cons.mp hm with h | hm
      · cases h
        exact classifySpawn (w := w) (sp := ⟨child, result, true, false⟩)
          wMem hs rfl rfl rfl rfl
      · rcases List.mem_append.mp hm with h | h
        · rw [everywhere] at h; cases h
        · exact ih out rfl w₁Mem made inside after h
  | @callRan r child pending pc cr raw state _ hs hen childRun hres rest _ ihRest =>
    intro out he wMem made inside after hm
    cases he
    let w : Frame.Run.Node := ⟨r, out, .callRan hs hen childRun hres rest⟩
    let w₁ : Frame.Run.Node := ⟨_, out, rest⟩
    let ch : Frame.Run.Node := ⟨cr, raw, childRun⟩
    have w₁Mem : w₁ ∈ Frame.Run.spine F.run :=
      mem_spine_trans wMem (by
        rw [Blanc.Lift.spine_of_parentNext_some (nd := w) (nx := w₁) rfl]
        exact List.mem_cons_of_mem _ (Blanc.Lift.spine_self_mem w₁))
    rw [did, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rw [everywhere] at hm
      rcases List.mem_cons.mp hm with h | hm
      · cases h
        exact classifySpawn (w := w)
          (sp := ⟨child, raw >>= settle child, false, Frame.settlementCommits child raw⟩)
          wMem hs rfl rfl rfl rfl
      · rcases List.mem_append.mp hm with h | h
        · by_cases hsucc : succeeded (raw >>= settle child) = true
          · rw [ite_eq_left hsucc] at h
            have smaller : Frame.Run.Node.lt ch F := node_lt_of_child wMem List.mem_cons_self
            exact descend ch smaller (facts.childAt wMem childRun hs hen) made inside after h
          · rw [ite_eq_right hsucc, everywhere] at h
            cases h
        · exact ihRest out rfl w₁Mem made inside after h

/-- **Every call inside `everywhere (did F.run)` has caller-route semantics and, when sent by
`manager`, matches a classified `Sent` role or is static.** -/
theorem frame_did_calls_classified :
    ∀ F : Frame.Run.Node, FrameEntryFacts F →
      ∀ made inside after, Item.call made inside after ∈ everywhere (did F.run) →
        ∃ ctx, made.caller = some ctx ∧
          (made.message.transfersValue = true → made.message.context.caller = ctx.recipient) ∧
          (RunsAs manager ctx = true →
            (∃ role : Sent, IsManagerCall role made) ∨ made.message.context.isStatic = true) := by
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
    intro facts made inside after hm
    exact spine_did_calls_classified facts ih F.run (Blanc.Lift.spine_self_mem F) made inside after hm

/-! ## 4. Static calls and quiet frames preserve all storage words across `movesFrom` -/

private theorem wordsKept_symm {w w' : World} (h : WordsKept w w') : WordsKept w' w :=
  fun a k => (h a k).symm

private theorem wordsKept_of_storageKept {w w' : World} (h : StorageKept w w') : WordsKept w w' :=
  fun a k => by rw [h.2 a]

/-- Every world appearing in an item list holds the same storage words as `wRef`. -/
def AllWorldsKept (wRef : World) : List Item → Prop
  | [] => True
  | .step before :: rest => WordsKept wRef before.state.world ∧ AllWorldsKept wRef rest
  | .call made inside after :: rest =>
    WordsKept wRef made.start ∧ AllWorldsKept wRef inside ∧
      WordsKept wRef after ∧ AllWorldsKept wRef rest

private theorem allWorldsKept_of_wordsKept {w₁ w₂ : World} (h : WordsKept w₁ w₂) :
    ∀ {items : List Item}, AllWorldsKept w₂ items → AllWorldsKept w₁ items
  | [], _ => by rw [AllWorldsKept]; trivial
  | .step _ :: rest, h' => by
    rw [AllWorldsKept] at h' ⊢
    exact ⟨h.trans h'.1, allWorldsKept_of_wordsKept h h'.2⟩
  | .call _ inside _ :: rest, h' => by
    rw [AllWorldsKept] at h' ⊢
    exact ⟨h.trans h'.1, allWorldsKept_of_wordsKept h h'.2.1, h.trans h'.2.2.1,
      allWorldsKept_of_wordsKept h h'.2.2.2⟩

/-- **If every world in `items` agrees on all storage words with `wRef` (and so does `w`), then
every move produced by `movesFrom` preserves all storage words — in particular every account
in `B.token.reads` and `B.allowanceReads` — and the final world also agrees with `wRef`.** -/
theorem movesFrom_wordsKept (tok : Address) :
    ∀ (items : List Item) (use : Option Call) (wRef w : World),
      WordsKept wRef w → AllWorldsKept wRef items →
      (∀ m ∈ (movesFrom tok use w items).1,
        WordsKept m.before m.after ∧
          ∀ (B : RuleBook), B.token.balance m.after = B.token.balance m.before ∧
            B.allowance m.after = B.allowance m.before) ∧
        WordsKept wRef (movesFrom tok use w items).2
  | [], use, wRef, w, hw, _ => by
    rw [movesFrom]
    exact ⟨(fun _ hm => by cases hm), hw⟩
  | .step before :: rest, use, wRef, w, hw, hall => by
    rw [AllWorldsKept] at hall
    obtain ⟨hb, hr⟩ := hall
    have ⟨ihm, ihl⟩ := movesFrom_wordsKept tok rest use wRef before.state.world hb hr
    rw [movesFrom]
    dsimp only
    refine ⟨fun m hm => ?_, ihl⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · have hk : WordsKept w before.state.world := (wordsKept_symm hw).trans hb
      exact ⟨hk, fun B => ⟨B.token.balance_local _ _ (fun a _ k => hk a k),
        B.allowance_local _ _ (fun a _ k => hk a k)⟩⟩
    · exact ihm m hm
  | .call made inside after :: rest, use, wRef, w, hw, hall => by
    rw [AllWorldsKept] at hall
    obtain ⟨hs, hi, ha, hr⟩ := hall
    have ⟨ihInM, ihInL⟩ := movesFrom_wordsKept tok inside
      (if entersToken tok made then some made else use) wRef made.start hs hi
    have ⟨ihRestM, ihRestL⟩ := movesFrom_wordsKept tok rest use wRef after ha hr
    rw [movesFrom]
    dsimp only
    refine ⟨fun m hm => ?_, ihRestL⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · have hk : WordsKept w made.start := (wordsKept_symm hw).trans hs
      exact ⟨hk, fun B => ⟨B.token.balance_local _ _ (fun a _ k => hk a k),
        B.allowance_local _ _ (fun a _ k => hk a k)⟩⟩
    · rcases List.mem_append.mp hm with hm | hm
      · exact ihInM m hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · have hk : WordsKept (movesFrom tok
              (if entersToken tok made then some made else use) made.start inside).2 after :=
            (wordsKept_symm ihInL).trans ha
          exact ⟨hk, fun B => ⟨B.token.balance_local _ _ (fun a _ k => hk a k),
            B.allowance_local _ _ (fun a _ k => hk a k)⟩⟩
        · exact ihRestM m hm

/-- **A static frame run starting from `StaticStart r` preserves every storage word at every
world in `did t`.** -/
theorem did_static_storage :
    ∀ {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)),
      StaticStart r → AllWorldsKept r.state.world (did t) := by
  intro r out t
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
      (out : Except Fault Frame.Exit) (he : e = .exit out),
      StaticStart r → AllWorldsKept r.state.world (did (he ▸ t)) from
    aux t out rfl
  intro r e t
  induction t with
  | stop => intro _ he; cases he
  | halt hs =>
    intro out he _
    cases he
    rw [did, AllWorldsKept, AllWorldsKept]
    exact ⟨WordsKept.refl _, trivial⟩
  | callDoneEnd hs hen hres | callRanEnd hs hen _ hres =>
    intro out he _
    cases he
    rw [did, AllWorldsKept, AllWorldsKept]
    exact ⟨WordsKept.refl _, trivial⟩
  | @next r pc st _ hs rest ih =>
    intro out he hss
    cases he
    rw [did, AllWorldsKept]
    have h1 := static_step_sk (out := .next pc st) hss.1 hs
    have hss' : StaticStart ⟨pc, r.context, st⟩ :=
      ⟨hss.1, hss.2.elim .inl fun hp => .inr (h1.1.prot hp)⟩
    exact ⟨WordsKept.refl _, allWorldsKept_of_wordsKept (wordsKept_of_storageKept h1) (ih out rfl hss')⟩
  | @callDone r child pending pc result st _ hs hen hres rest ih =>
    intro out he hss
    cases he
    rw [did, AllWorldsKept, AllWorldsKept, AllWorldsKept]
    have hcs := (step_spawn_static hs hss.1).2
    have hk := static_spawn_call hs hcs
    have hcp := static_step_sk (out := .spawn child pending pc) hss.1 hs
    have hent : child.enteredWorld = child.checkpoint.world := by
      unfold Frame.enteredWorld; rw [hk]
    have hmid := static_resumed_sk hs hss.1 hss (.inl hen) hres
    have hss' : StaticStart ⟨pc, r.context, st⟩ :=
      ⟨hss.1, hss.2.elim .inl fun hp => .inr (hmid.1.prot hp)⟩
    refine ⟨WordsKept.refl _, ?_, trivial, wordsKept_of_storageKept hmid,
      allWorldsKept_of_wordsKept (wordsKept_of_storageKept hmid) (ih out rfl hss')⟩
    rw [hent]
    exact wordsKept_of_storageKept hcp
  | @callRan r child pending pc cr raw st _ hs hen childRun hres rest ihc ih =>
    intro out he hss
    cases he
    rw [did, AllWorldsKept, AllWorldsKept]
    have hcs := (step_spawn_static hs hss.1).2
    have hk := static_spawn_call hs hcs
    have hcp := static_step_sk (out := .spawn child pending pc) hss.1 hs
    have hentry := static_entry_sk hs (fun _ => hss) hcs ((enter_call_world hk).1 cr hen)
    have hcr : WordsKept r.state.world cr.state.world := wordsKept_of_storageKept (hcp.trans hentry)
    have hcstart := static_child_start hs (fun _ => hss) hcs hen
    have hmid := static_resumed_sk hs hss.1 hss (.inr ⟨cr, raw, ⟨childRun⟩, hen, rfl⟩) hres
    have hss' : StaticStart ⟨pc, r.context, st⟩ :=
      ⟨hss.1, hss.2.elim .inl fun hp => .inr (hmid.1.prot hp)⟩
    refine ⟨WordsKept.refl _, hcr, ?_, wordsKept_of_storageKept hmid,
      allWorldsKept_of_wordsKept (wordsKept_of_storageKept hmid) (ih out rfl hss')⟩
    split
    · exact allWorldsKept_of_wordsKept hcr (ihc raw rfl hcstart)
    · rw [AllWorldsKept]; trivial

/-- **Call-view twin of `quiet_points_words`**: a quiet frame run (no `SSTORE`, no message ops)
preserves every storage word at every world in `did t`. -/
theorem quiet_did_words :
    ∀ {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)),
      (∀ x ∈ Frame.Run.spine t, QuietNode x) → AllWorldsKept r.state.world (did t) := by
  intro r out t
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
      (out : Except Fault Frame.Exit) (he : e = .exit out),
      (∀ x ∈ Frame.Run.spine (he ▸ t), QuietNode x) → AllWorldsKept r.state.world (did (he ▸ t)) from
    aux t out rfl
  intro r e t
  induction t with
  | stop => intro _ he; cases he
  | halt hs =>
    intro out he _
    cases he
    rw [did, AllWorldsKept, AllWorldsKept]
    exact ⟨WordsKept.refl _, trivial⟩
  | @next r0 pc0 st0 _ hs rest ih =>
    intro out he hq
    cases he
    rw [did, AllWorldsKept]
    have hq0 := hq ⟨r0, out, .next hs rest⟩ (by rw [Frame.Run.spine]; exact List.mem_cons_self)
    have hrest : ∀ x ∈ Frame.Run.spine rest, QuietNode x := fun x hx =>
      hq x (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hx)
    have hstep : WordsKept r0.state.world st0.world := fun a k =>
      next_sload_eq (.inr fun op h => (hq0.1 op h).elim) hs (fun h _ => (hq0.2 h).elim)
    exact ⟨WordsKept.refl _, allWorldsKept_of_wordsKept hstep (ih out rfl hrest)⟩
  | @callDone r0 _ _ _ _ _ _ hs he' hr rest =>
    intro out he hq
    cases he
    obtain ⟨op, hop, -⟩ := spawn_opcode hs
    exact ((hq ⟨r0, out, .callDone hs he' hr rest⟩ (by rw [Frame.Run.spine]; exact List.mem_cons_self)).1 op hop).elim
  | @callRan r0 _ _ _ _ _ _ _ hs he' child hr rest =>
    intro out he hq
    cases he
    obtain ⟨op, hop, -⟩ := spawn_opcode hs
    exact ((hq ⟨r0, out, .callRan hs he' child hr rest⟩ (by rw [Frame.Run.spine]; exact List.mem_cons_self)).1 op hop).elim
  | @callDoneEnd r0 _ _ _ _ _ hs he' hr =>
    intro out he hq
    cases he
    obtain ⟨op, hop, -⟩ := spawn_opcode hs
    exact ((hq ⟨r0, _, .callDoneEnd hs he' hr⟩ (by rw [Frame.Run.spine]; exact List.mem_singleton_self _)).1 op hop).elim
  | @callRanEnd r0 _ _ _ _ _ _ hs he' child hr =>
    intro out he hq
    cases he
    obtain ⟨op, hop, -⟩ := spawn_opcode hs
    exact ((hq ⟨r0, _, .callRanEnd hs he' child hr⟩ (by rw [Frame.Run.spine]; exact List.mem_singleton_self _)).1 op hop).elim

/-- **When `B.token.addr = manager`, a manager `transfer` call to `manager` preserves every
storage word across `movesFrom` of its body `did childRun`.** -/
theorem self_transfer_quiet_call {F : Frame.Run.Node} (facts : FrameEntryFacts F)
    {recipient : Address} {amount : U256}
    (hrec : F.start.context.recipient = manager)
    (hcd : F.start.context.calldata = (wordOf selTransfer).drop 28 ++ addrWord recipient ++ amount.toBytes)
    (tok : Address) (use : Option Call) :
    AllWorldsKept F.start.state.world (did F.run) ∧
      ∀ m ∈ (movesFrom tok use F.start.state.world (did F.run)).1, WordsKept m.before m.after := by
  have hcode : F.start.context.code = managerCode := facts.executes hrec
  have hq : ∀ x ∈ Frame.Run.spine F.run, QuietNode x := by
    intro x hx
    have hqa := transferCalldata_quiet (F := F)
      (hcode.trans code_eq_managerCode.symm) facts.entered.pc facts.entered.stack hcd x hx
    have hxc : x.start.context.code = Lift.UniswapV4.PoolManager.code := by
      rw [spine_context_of_mem (y := F) hx]
      exact hcode.trans code_eq_managerCode.symm
    unfold quietAt at hqa
    rw [← hxc] at hqa
    refine ⟨fun op h => ?_, fun h => ?_⟩ <;> rw [h] at hqa <;> cases hqa
  have hawk : AllWorldsKept F.start.state.world (did F.run) := quiet_did_words F.run hq
  exact ⟨hawk, fun m hm => ((movesFrom_wordsKept tok (did F.run) use F.start.state.world
    F.start.state.world (WordsKept.refl _) hawk).1 m hm).1⟩

/-! ## 5. Combined call-view facts per block -/

/-- **What the rules' reading asks of every call in a stretch of execution**: a call that ran no
code did nothing; a top-level call is not sent by the manager; a call that carries value is sent
by the code that made it; a call the manager's code made is one of the manager's kinds of call or
static; and inside a static call, or a `transfer` the manager sends itself, no world changes a
word. It holds of what a block did (`block_everyCallOK`, `body_everyCallOK`). -/
def EveryCallOK (tok : Address) (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    (made.ranCode = false → inside = []) ∧
    (made.caller = none → sentBy made ≠ manager) ∧
    (∀ ctx, made.caller = some ctx →
      (made.message.transfersValue = true → made.message.context.caller = ctx.recipient) ∧
      (RunsAs manager ctx = true →
        (∃ role : Sent, IsManagerCall role made) ∨ made.message.context.isStatic = true) ∧
      (made.message.context.isStatic = true → AllWorldsKept made.start inside) ∧
      (tok = manager →
        (∃ recipient amount, IsManagerCall (.transfer manager recipient amount) made) →
        AllWorldsKept made.start inside))

private theorem everyCallOK_step {tok : Address} {before : Frame.Running} {rest : List Item}
    (h : EveryCallOK tok (.step before :: rest)) : EveryCallOK tok rest := fun c i a hm =>
  h c i a (by rw [everywhere]; exact List.mem_cons_of_mem _ hm)

private theorem everyCallOK_call {tok : Address} {made : Call} {inside : List Item} {after : World}
    {rest : List Item} (h : EveryCallOK tok (.call made inside after :: rest)) :
    EveryCallOK tok inside ∧ EveryCallOK tok rest :=
  ⟨fun c i a hm => h c i a (by rw [everywhere]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hm)),
   fun c i a hm => h c i a (by rw [everywhere]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hm))⟩

private theorem spine_everyCallOK {tok : Address} {F : Frame.Run.Node}
    (facts : FrameEntryFacts F) (hstOK : StaticOK F.start)
    (descend : ∀ ch : Frame.Run.Node, Frame.Run.Node.lt ch F → FrameEntryFacts ch →
      StaticOK ch.start → EveryCallOK tok (did ch.run)) :
    ∀ {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)),
      (⟨r, out, t⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run →
      EveryCallOK tok (did t) := by
  have classified := frame_did_calls_classified F facts
  intro r out t
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
      (out : Except Fault Frame.Exit) (he : e = .exit out),
      (⟨r, out, he ▸ t⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run →
      EveryCallOK tok (did (he ▸ t)) from
    aux t out rfl
  intro r e t
  induction t with
  | stop => intro _ he; cases he
  | halt hs =>
    intro out he _ c i a hm
    cases he
    rw [did, everywhere] at hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · rw [everywhere] at h; cases h
  | callDoneEnd hs hen hres | callRanEnd hs hen _ hres =>
    intro out he _ c i a hm
    cases he
    rw [did, everywhere] at hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · rw [everywhere] at h; cases h
  | next hs rest ih =>
    intro out he wMem c i a hm
    cases he
    let w : Frame.Run.Node := ⟨_, out, .next hs rest⟩
    let w₁ : Frame.Run.Node := ⟨_, out, rest⟩
    have w₁Mem : w₁ ∈ Frame.Run.spine F.run :=
      mem_spine_trans wMem (by
        rw [Blanc.Lift.spine_of_parentNext_some (nd := w) (nx := w₁) rfl]
        exact List.mem_cons_of_mem _ (Blanc.Lift.spine_self_mem w₁))
    rw [did, everywhere] at hm
    rcases List.mem_cons.mp hm with h | h
    · cases h
    · exact ih out rfl w₁Mem c i a h
  | @callDone r child pending pc result state _ hs hen hres rest ih =>
    intro out he wMem c i a hm
    cases he
    let w : Frame.Run.Node := ⟨r, out, .callDone hs hen hres rest⟩
    let w₁ : Frame.Run.Node := ⟨_, out, rest⟩
    have w₁Mem : w₁ ∈ Frame.Run.spine F.run :=
      mem_spine_trans wMem (by
        rw [Blanc.Lift.spine_of_parentNext_some (nd := w) (nx := w₁) rfl]
        exact List.mem_cons_of_mem _ (Blanc.Lift.spine_self_mem w₁))
    rw [did, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rw [everywhere] at hm
      rcases List.mem_cons.mp hm with h | hm
      · cases h
        have inF : Item.call ⟨some r.context, child.message, false, child.enteredWorld, result⟩ [] state.world ∈
            everywhere (did F.run) :=
          everywhere_of_spine F.run wMem _ (by
            rw [did, everywhere]
            exact List.mem_cons_of_mem _ (by rw [everywhere]; exact List.mem_cons_self))
        obtain ⟨ctx, hctx, hroute, hcls⟩ := classified _ _ _ inF
        refine ⟨fun _ => rfl, (fun h => by cases h), fun ctx' hctx' => ?_⟩
        have heq : ctx' = ctx := Option.some.inj (hctx'.symm.trans hctx)
        subst heq
        exact ⟨hroute, hcls, fun _ => by rw [AllWorldsKept]; trivial,
          fun _ _ => by rw [AllWorldsKept]; trivial⟩
      · rcases List.mem_append.mp hm with h | h
        · rw [everywhere] at h; cases h
        · exact ih out rfl w₁Mem c i a h
  | @callRan r child pending pc cr raw state _ hs hen childRun hres rest _ ihRest =>
    intro out he wMem c i a hm
    cases he
    let w : Frame.Run.Node := ⟨r, out, .callRan hs hen childRun hres rest⟩
    let w₁ : Frame.Run.Node := ⟨_, out, rest⟩
    let ch : Frame.Run.Node := ⟨cr, raw, childRun⟩
    have w₁Mem : w₁ ∈ Frame.Run.spine F.run :=
      mem_spine_trans wMem (by
        rw [Blanc.Lift.spine_of_parentNext_some (nd := w) (nx := w₁) rfl]
        exact List.mem_cons_of_mem _ (Blanc.Lift.spine_self_mem w₁))
    have wStOK : StaticOK r := by
      obtain ⟨v, hv, hvis⟩ := spine_visit_exists wMem
      have h := visits_static_ok F.start F.exit F.run hstOK v hvis
      rw [hv] at h
      exact h
    rw [did, everywhere] at hm
    rcases List.mem_cons.mp hm with h | hm
    · cases h
    · rw [everywhere] at hm
      rcases List.mem_cons.mp hm with h | hm
      · cases h
        have inF : Item.call ⟨some r.context, child.message, true, cr.state.world, raw >>= settle child⟩
            (if succeeded (raw >>= settle child) then did childRun else []) state.world ∈
            everywhere (did F.run) :=
          everywhere_of_spine F.run wMem _ (by
            rw [did, everywhere]
            exact List.mem_cons_of_mem _ (by rw [everywhere]; exact List.mem_cons_self))
        obtain ⟨ctx, hctx, hroute, hcls⟩ := classified _ _ _ inF
        refine ⟨(fun h => by cases h), (fun h => by cases h), fun ctx' hctx' => ?_⟩
        have heq : ctx' = ctx := Option.some.inj (hctx'.symm.trans hctx)
        subst heq
        refine ⟨hroute, hcls, fun hst => ?_, fun htok htr => ?_⟩
        · split
          · exact did_static_storage childRun (static_child_start hs wStOK hst hen)
          · rw [AllWorldsKept]; trivial
        · split
          · obtain ⟨recipient, amount, -, ⟨-, hrec⟩, -, -, -, hcd⟩ := htr
            have chFacts := facts.childAt wMem childRun hs hen
            have hcrCtx := Frame.enter_run_context hen
            exact (self_transfer_quiet_call chFacts (by rw [hcrCtx]; exact hrec)
              (by rw [hcrCtx]; exact hcd) tok none).1
          · rw [AllWorldsKept]; trivial
      · rcases List.mem_append.mp hm with h | h
        · by_cases hsucc : succeeded (raw >>= settle child) = true
          · rw [ite_eq_left hsucc] at h
            have smaller : Frame.Run.Node.lt ch F := node_lt_of_child wMem List.mem_cons_self
            have chStOK : StaticOK cr := fun hcst =>
              static_child_start hs wStOK (by rw [← Frame.enter_run_context hen]; exact hcst) hen
            exact descend ch smaller (facts.childAt wMem childRun hs hen) chStOK c i a h
          · rw [ite_eq_right hsucc, everywhere] at h
            cases h
        · exact ihRest out rfl w₁Mem c i a h

/-- **`EveryCallOK` along what a frame's code did**, whether or not the frame finishes. -/
theorem frame_everyCallOK (tok : Address) :
    ∀ F : Frame.Run.Node, FrameEntryFacts F → StaticOK F.start → EveryCallOK tok (did F.run) := by
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
    intro facts hstOK
    exact spine_everyCallOK facts hstOK ih F.run (Blanc.Lift.spine_self_mem F)

private theorem block_everyCallOK {hist : History} (forks : UnderManagerForks hist)
    {k n : Nat} (hn : n < hist.runs.length) (fresh : FreshAtBlockEnd hist k) (hkn : k < n)
    (tok : Address) : EveryCallOK tok (blockDid hist.runs[n]) := by
  intro made inside after hm
  obtain ⟨root, hroot, hin⟩ := mem_everywhere_blockDid.mp hm
  simp only [executionDid, everywhere, List.append_nil] at hin
  rcases List.mem_cons.mp hin with h | hin
  · cases h
    refine ⟨(fun h => by cases h),
      fun _ => no_manager_root_caller_call forks hn fresh hkn root hroot,
      (fun _ h => by cases h)⟩
  · by_cases hsucc : succeeded root.settled = true
    · rw [ite_eq_left hsucc] at hin
      have hcode := (managerCodeFromFresh forks fresh n hn (Nat.le_of_lt hkn)).2 hkn root hroot
      have hfacts := FrameEntryFacts.ofRoot (List.getElem_mem hn) hroot hcode
      have hstOK : StaticOK root.running := fun hst => by
        rw [roots_dynamic hist.runs[n] root hroot] at hst
        cases hst
      exact frame_everyCallOK tok ⟨root.running, root.outcome, root.run⟩ hfacts hstOK made inside after hin
    · rw [ite_eq_right hsucc, everywhere] at hin
      cases hin

/-- What a list of top-level calls did, anywhere, is in what one of them did. -/
theorem mem_everywhere_executions {item : Item} {roots : List TopLevel.Execution}
    (seen : item ∈ everywhere (roots.map executionDid)) :
    ∃ root ∈ roots, item ∈ everywhere [executionDid root] := by
  induction roots with
  | nil => simp only [List.map_nil, everywhere, List.not_mem_nil] at seen
  | cons head rest ih =>
    have split : item ∈ everywhere ([executionDid head] ++ rest.map executionDid) := seen
    rcases mem_everywhere_append.mp split with inHead | inRest
    · exact ⟨head, List.mem_cons_self, inHead⟩
    · obtain ⟨root, member, inRoot⟩ := ih inRest
      exact ⟨root, List.mem_cons_of_mem _ member, inRoot⟩

/-- **`EveryCallOK` along operations of a block's body, in any block context without state gas**,
in a history or not, from a state that holds the manager's code: the code is still in place when
they end. Each top-level call enters as `RootEntry` says. -/
theorem body_everyCallOK {ctx : BlockContext} (noGas : ctx.rules.stateGas = none)
    {before final : Body.InterimResult} {ops : List BodyOperation}
    {records : List Body.OperationResult}
    (run : Body.runRecorded ctx before ops = .ok ⟨records, final⟩)
    (code : before.state.getCode manager = managerCode)
    (rootsOK : ∀ root ∈ records.filterMap Body.OperationResult.execution?, RootEntry root)
    (tok : Address) :
    final.state.getCode manager = managerCode ∧
      EveryCallOK tok ((records.filterMap Body.OperationResult.execution?).map executionDid) := by
  obtain ⟨finalCode, facts⟩ := carryBody (At := fun state => state.getCode manager = managerCode)
    (Seen := fun root => RootCodeAt root manager managerCode ∧
      root.frame.message.context.caller ≠ manager ∧ root.running.context.isStatic = false)
    (fun accepted held => stepRecorded_rootFacts noGas accepted held) run code
  refine ⟨finalCode, ?_⟩
  intro made inside after hm
  obtain ⟨root, hroot, hin⟩ := mem_everywhere_executions hm
  obtain ⟨hcode, hcaller, hdyn⟩ := facts root hroot
  simp only [executionDid, everywhere, List.append_nil] at hin
  rcases List.mem_cons.mp hin with h | hin
  · cases h
    exact ⟨(fun h => by cases h), fun _ => hcaller, (fun _ h => by cases h)⟩
  · by_cases hsucc : succeeded root.settled = true
    · rw [ite_eq_left hsucc] at hin
      have hfacts := (rootsOK root hroot).facts hcode
      have hstOK : StaticOK root.running := fun hst => by
        rw [hdyn] at hst
        cases hst
      exact frame_everyCallOK tok ⟨root.running, root.outcome, root.run⟩ hfacts hstOK made inside after hin
    · rw [ite_eq_right hsucc, everywhere] at hin
      cases hin

/-! ## 6. Properties of `movesFrom` and `blockMoves` -/

private def MoveChain (w₀ : World) : List Move → World → Prop
  | [], wEnd => w₀ = wEnd
  | m :: ms, wEnd => m.before = w₀ ∧ MoveChain m.after ms wEnd

private theorem moveChain_append {w₀ w₁ w₂ : World} {xs ys : List Move}
    (hx : MoveChain w₀ xs w₁) (hy : MoveChain w₁ ys w₂) : MoveChain w₀ (xs ++ ys) w₂ := by
  induction xs generalizing w₀ with
  | nil => exact hx ▸ hy
  | cons m ms ih => exact ⟨hx.1, ih hx.2⟩

private theorem movesFrom_chain (tok : Address) :
    ∀ (items : List Item) (use : Option Call) (w : World),
      MoveChain w (movesFrom tok use w items).1 (movesFrom tok use w items).2
  | [], _, _ => by rw [movesFrom]; rfl
  | .step before :: rest, use, w => by
    rw [movesFrom]
    dsimp only
    exact ⟨rfl, movesFrom_chain tok rest use before.state.world⟩
  | .call made inside after :: rest, use, w => by
    rw [movesFrom]
    dsimp only
    refine ⟨rfl, moveChain_append (movesFrom_chain tok inside _ made.start) ?_⟩
    exact ⟨rfl, movesFrom_chain tok rest use after⟩

/-- The changes of world in a block, from the world it starts in to the world it ends in. -/
private def blockMoves (tok : Address) {cfg : ChainConfig} (r : Block.Run cfg) : List Move :=
  movesOver tok (stateWorld r.parent.state) (blockDid r) (stateWorld r.post.state)

private theorem blockMoves_chain (tok : Address) {cfg : ChainConfig} (r : Block.Run cfg) :
    MoveChain (stateWorld r.parent.state) (blockMoves tok r) (stateWorld r.post.state) := by
  unfold blockMoves movesOver
  exact moveChain_append (movesFrom_chain tok (blockDid r) none (stateWorld r.parent.state)) ⟨rfl, rfl⟩

private theorem movesFrom_enters_ranCode (tok : Address) :
    ∀ (items : List Item) (use : Option Call) (w : World),
      (∀ c i a, Item.call c i a ∈ everywhere items → c.ranCode = false → i = []) →
      (∀ made, use = some made → entersToken tok made = true ∧ made.ranCode = true) →
      ∀ m ∈ (movesFrom tok use w items).1,
        ∀ made, m.use = some made → entersToken tok made = true ∧ made.ranCode = true
  | [], _, _, _, _, _, hm => by rw [movesFrom] at hm; cases hm
  | .step before :: rest, use, w, hitems, huse, m, hm => by
    rw [movesFrom] at hm
    dsimp only at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact huse
    · exact movesFrom_enters_ranCode tok rest use before.state.world
        (fun c i a h => hitems c i a (by rw [everywhere]; exact List.mem_cons_of_mem _ h)) huse m hm
  | .call made inside after :: rest, use, w, hitems, huse, m, hm => by
    rw [movesFrom] at hm
    dsimp only at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact huse
    · rcases List.mem_append.mp hm with hm | hm
      · by_cases hen : entersToken tok made = true
        · rw [ite_eq_left hen] at hm
          cases inside with
          | nil => rw [movesFrom] at hm; cases hm
          | cons hd tl =>
            have hran : made.ranCode = true := by
              cases hr : made.ranCode
              · have hnil := hitems made (hd :: tl) after
                  (by rw [everywhere]; exact List.mem_cons_self) hr
                cases hnil
              · rfl
            exact movesFrom_enters_ranCode tok (hd :: tl) (some made) made.start
              (fun c i a h => hitems c i a (by
                rw [everywhere]; exact List.mem_cons_of_mem _ (List.mem_append_left _ h)))
              (fun c hc => by cases hc; exact ⟨hen, hran⟩) m hm
        · rw [ite_eq_right hen] at hm
          exact movesFrom_enters_ranCode tok inside use made.start
            (fun c i a h => hitems c i a (by
              rw [everywhere]; exact List.mem_cons_of_mem _ (List.mem_append_left _ h)))
            huse m hm
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact huse
        · exact movesFrom_enters_ranCode tok rest use after
            (fun c i a h => hitems c i a (by
              rw [everywhere]; exact List.mem_cons_of_mem _ (List.mem_append_right _ h)))
            huse m hm

private theorem entersToken_true_iff {tok : Address} {made : Call} :
    entersToken tok made = true ↔
      made.message.kind = .call ∧ made.message.target = some tok ∧
        made.message.context.recipient = tok ∧
        (made.caller.isNone || made.message.transfersValue) = true := by
  unfold entersToken
  cases hk : made.message.kind with
  | create =>
    simp only [Bool.false_eq_true, reduceCtorEq, false_and]
  | call =>
    simp only [decide_eq_true_eq, true_and]

private theorem movesFrom_manager_or_quiet (tok : Address) :
    ∀ (items : List Item) (use : Option Call) (w : World),
      EveryCallOK tok items →
      (∀ made, use = some made → sentBy made = manager →
        (∃ role : Sent, IsManagerCall role made ∧ (tok = manager → role.isTransfer = false)) ∨
        AllWorldsKept w items) →
      ∀ m ∈ (movesFrom tok use w items).1,
        ∀ made, m.use = some made → sentBy made = manager →
          (∃ role : Sent, IsManagerCall role made ∧ (tok = manager → role.isTransfer = false)) ∨
          WordsKept m.before m.after
  | [], _, _, _, _, _, hm => by rw [movesFrom] at hm; cases hm
  | .step before :: rest, use, w, hok, huse, m, hm => by
    rw [movesFrom] at hm
    dsimp only at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · intro made hmu hsent
      rcases huse made hmu hsent with h | h
      · exact Or.inl h
      · rw [AllWorldsKept] at h; exact Or.inr h.1
    · refine movesFrom_manager_or_quiet tok rest use before.state.world (everyCallOK_step hok) ?_ m hm
      intro made hmu hsent
      rcases huse made hmu hsent with h | h
      · exact Or.inl h
      · rw [AllWorldsKept] at h
        exact Or.inr (allWorldsKept_of_wordsKept (wordsKept_symm h.1) h.2)
  | .call made inside after :: rest, use, w, hok, huse, m, hm => by
    have ⟨hokIn, hokRest⟩ := everyCallOK_call hok
    have hthis := hok made inside after (by rw [everywhere]; exact List.mem_cons_self)
    rw [movesFrom] at hm
    dsimp only at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · intro c hmu hsent
      rcases huse c hmu hsent with h | h
      · exact Or.inl h
      · rw [AllWorldsKept] at h; exact Or.inr h.1
    · rcases List.mem_append.mp hm with hm | hm
      · by_cases hen : entersToken tok made = true
        · rw [ite_eq_left hen] at hm
          refine movesFrom_manager_or_quiet tok inside (some made) made.start hokIn ?_ m hm
          intro c hc hsent
          cases hc
          obtain ⟨_, _, hrecip, hor⟩ := entersToken_true_iff.mp hen
          cases hcaller : made.caller with
          | none => exact absurd hsent (hthis.2.1 hcaller)
          | some ctx =>
            obtain ⟨hroute, hcls, hstat, hself⟩ := hthis.2.2 ctx hcaller
            rw [hcaller, Option.isNone_some, Bool.false_or] at hor
            have hruns : RunsAs manager ctx = true := by
              have hrec : ctx.recipient = manager := (hroute hor).symm.trans hsent
              exact beq_iff_eq.mpr hrec
            rcases hcls hruns with ⟨role, hmc⟩ | hst
            · by_cases hcond : tok = manager ∧ role.isTransfer = true
              · rcases hcond with ⟨htok, htr⟩
                cases role with
                | transfer currency recipient amount =>
                  have hmc' := hmc
                  obtain ⟨-, ⟨-, hrc⟩, -⟩ := hmc'
                  have hcur : currency = manager := hrc.symm.trans (hrecip.trans htok)
                  subst hcur
                  exact Or.inr (hself htok ⟨recipient, amount, hmc⟩)
                | _ => cases htr
              · refine Or.inl ⟨role, hmc, fun htok => ?_⟩
                cases htr : role.isTransfer
                · rfl
                · exact absurd ⟨htok, htr⟩ hcond
            · exact Or.inr (hstat hst)
        · rw [ite_eq_right hen] at hm
          refine movesFrom_manager_or_quiet tok inside use made.start hokIn ?_ m hm
          intro c hmu hsent
          rcases huse c hmu hsent with h | h
          · exact Or.inl h
          · rw [AllWorldsKept] at h
            exact Or.inr (allWorldsKept_of_wordsKept (wordsKept_symm h.1) h.2.1)
      · rcases List.mem_cons.mp hm with rfl | hm
        · intro c hmu hsent
          rcases huse c hmu hsent with h | h
          · exact Or.inl h
          · rw [AllWorldsKept] at h
            have hlast := (movesFrom_wordsKept tok inside
              (if entersToken tok made then some made else use) w made.start h.1 h.2.1).2
            exact Or.inr ((wordsKept_symm hlast).trans h.2.2.1)
        · refine movesFrom_manager_or_quiet tok rest use after hokRest ?_ m hm
          intro c hmu hsent
          rcases huse c hmu hsent with h | h
          · exact Or.inl h
          · rw [AllWorldsKept] at h
            exact Or.inr (allWorldsKept_of_wordsKept (wordsKept_symm h.2.2.1) h.2.2.2)

/-! ## 7. Zero allowance and `within` from the rules (`rulesGiveHonesty_native`) -/

private theorem stretch_noAllowRaise {B : RuleBook} {start finish : World} {items : List Item}
    (rules : RulesOver B start items finish) (hok : EveryCallOK B.token.addr items) :
    ∀ m ∈ movesOver B.token.addr start items finish, ∀ spender,
      B.allowance m.after manager spender ≤ B.allowance m.before manager spender := by
  intro m hm spender
  by_contra hlt
  have hgt : B.allowance m.before manager spender < B.allowance m.after manager spender := by omega
  obtain ⟨made, huse, hsent⟩ := rules.approveBy m hm spender hgt
  have hm' := hm
  unfold movesOver at hm'
  rcases List.mem_append.mp hm' with hm' | hm'
  · have hmq := movesFrom_manager_or_quiet B.token.addr items none
      start hok (fun _ h => by cases h) m hm' made huse hsent
    rcases hmq with ⟨role, hmc, -⟩ | hwk
    · exact hlt (rules.noAllowRaise m hm made role spender huse hmc)
    · have heq := B.allowance_local m.before m.after (fun a _ k => (hwk a k).symm)
      rw [heq] at hgt
      exact Nat.lt_irrefl _ hgt
  · rcases List.mem_singleton.mp hm' with rfl
    cases huse

private theorem chain_zero_allowance {B : RuleBook} {w₀ wEnd : World} {moves : List Move}
    (hchain : MoveChain w₀ moves wEnd)
    (hinit : ∀ spender, B.allowance w₀ manager spender = 0)
    (hmono : ∀ m ∈ moves, ∀ spender,
      B.allowance m.after manager spender ≤ B.allowance m.before manager spender) :
    (∀ m ∈ moves, ∀ spender, B.allowance m.before manager spender = 0) ∧
      ∀ spender, B.allowance wEnd manager spender = 0 := by
  induction moves generalizing w₀ with
  | nil =>
    cases hchain
    exact ⟨(fun _ hm => by cases hm), hinit⟩
  | cons m ms ih =>
    obtain ⟨hbm, hrest⟩ := hchain
    have hmb : ∀ spender, B.allowance m.before manager spender = 0 := fun sp => by
      rw [hbm]; exact hinit sp
    have hma : ∀ spender, B.allowance m.after manager spender = 0 := fun sp => by
      have hle := hmono m List.mem_cons_self sp
      rw [hmb sp] at hle
      omega
    obtain ⟨ih1, ih2⟩ := ih hrest hma (fun m' hm' => hmono m' (List.mem_cons_of_mem _ hm'))
    refine ⟨fun m' hm' sp => ?_, ih2⟩
    rcases List.mem_cons.mp hm' with rfl | hm'
    · exact hmb sp
    · exact ih1 m' hm' sp

private theorem stretch_move_no_fall_unless_transfer {B : RuleBook} {start finish : World}
    {items : List Item}
    (rules : RulesOver B start items finish) (hok : EveryCallOK B.token.addr items)
    (hzero : ∀ m ∈ movesOver B.token.addr start items finish, ∀ spender,
      B.allowance m.before manager spender = 0) :
    ∀ m ∈ movesOver B.token.addr start items finish,
      B.token.balance m.after manager < B.token.balance m.before manager →
      ∃ made, m.use = some made ∧ (transferBy? manager B.token.addr made).isSome = true := by
  intro m hm hlt
  obtain ⟨made, huse, hperm⟩ := rules.debitBy m hm hlt
  have hsent : sentBy made = manager := by
    rcases hperm with h | hallow
    · exact h
    · rw [hzero m hm (sentBy made)] at hallow
      cases hallow
  have hm' := hm
  unfold movesOver at hm'
  rcases List.mem_append.mp hm' with hm' | hm'
  · obtain ⟨hent, hran⟩ := movesFrom_enters_ranCode B.token.addr items none
      start (fun c i a h => (hok c i a h).1) (fun _ h => by cases h)
      m hm' made huse
    have hmq := movesFrom_manager_or_quiet B.token.addr items none
      start hok (fun _ h => by cases h) m hm' made huse hsent
    rcases hmq with ⟨role, hmc, hself⟩ | hwk
    · cases htr : role.isTransfer with
      | false =>
        exact absurd (rules.othersSafe m hm made role huse hmc htr) (Nat.not_le_of_lt hlt)
      | true =>
        have hne : B.token.addr ≠ manager := fun heq => by
          rw [hself heq] at htr
          cases htr
        cases role with
        | transfer currency recipient amount =>
          obtain ⟨⟨ctx, hcaller, hrec, _, hkind⟩, ⟨_, hrc⟩, _, hst, _, hcd⟩ := hmc
          obtain ⟨_, _, hrecip, _⟩ := entersToken_true_iff.mp hent
          have hruns : RunsAs manager ctx = true := beq_iff_eq.mpr hrec
          have hsel : calldataSelector made.message.context.calldata = selTransfer := by
            rw [hcd, List.append_assoc]
            exact calldataSelector_transfer _
          refine ⟨made, huse, ?_⟩
          unfold transferBy?
          rw [hcaller, hkind]
          dsimp only
          rw [ite_eq_left ⟨hruns, hran, hst, hrecip, hne, hsel⟩]
          rfl
        | _ => cases htr
    · have heq := B.token.balance_local m.before m.after (fun a _ k => (hwk a k).symm)
      rw [heq] at hlt
      exact absurd hlt (Nat.lt_irrefl _)
  · rcases List.mem_singleton.mp hm' with rfl
    cases huse

private theorem fallTo_zero_of_le {bal : World → Nat} {w w' : World} (h : bal w ≤ bal w') :
    fallTo bal 0 w w' = some 0 := by
  unfold fallTo
  have hsub : bal w - bal w' = 0 := Nat.sub_eq_zero_of_le h
  rw [hsub, ite_eq_left (Nat.le_refl 0)]

private theorem within_zero_of_moves (B : RuleBook) :
    ∀ (items : List Item) (use : Option Call) (w : World),
      (∀ c, use = some c → transferBy? manager B.token.addr c = none) →
      (∀ m ∈ (movesFrom B.token.addr use w items).1,
        B.token.balance m.after manager < B.token.balance m.before manager →
        ∃ made, m.use = some made ∧ (transferBy? manager B.token.addr made).isSome = true) →
      (∀ made inside after, Item.call made inside after ∈ everywhere items →
        ∀ amount, transferBy? manager B.token.addr made = some amount →
          ∃ left last,
            within manager B.token.addr (fun w => B.token.balance w manager) amount made.start inside
              = some (left, last) ∧
            (fallTo (fun w => B.token.balance w manager) left last after).isSome) →
      within manager B.token.addr (fun w => B.token.balance w manager) 0 w items =
        some (0, (movesFrom B.token.addr use w items).2)
  | [], _, _, _, _, _ => by rw [within, movesFrom]
  | .step before :: rest, use, w, huse, hmoves, htr => by
    have hle : B.token.balance w manager ≤ B.token.balance before.state.world manager := by
      by_contra hlt
      obtain ⟨made, hmu, his⟩ := hmoves ⟨w, before.state.world, use⟩
        (by rw [movesFrom]; exact List.mem_cons_self) (Nat.lt_of_not_ge hlt)
      rw [huse made hmu] at his
      cases his
    rw [within, fallTo_zero_of_le hle, movesFrom]
    dsimp only [bind, Option.bind]
    exact within_zero_of_moves B rest use before.state.world huse
      (fun m hm => hmoves m (by rw [movesFrom]; exact List.mem_cons_of_mem _ hm))
      (fun c i a h => htr c i a (by rw [everywhere]; exact List.mem_cons_of_mem _ h))
  | .call made inside after :: rest, use, w, huse, hmoves, htr => by
    have hle0 : B.token.balance w manager ≤ B.token.balance made.start manager := by
      by_contra hlt
      obtain ⟨c, hmu, his⟩ := hmoves ⟨w, made.start, use⟩
        (by rw [movesFrom]; exact List.mem_cons_self) (Nat.lt_of_not_ge hlt)
      rw [huse c hmu] at his
      cases his
    rw [within, fallTo_zero_of_le hle0, movesFrom]
    dsimp only [bind, Option.bind]
    have hrest := within_zero_of_moves B rest use after huse
      (fun m hm => hmoves m (by
        rw [movesFrom]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hm))))
      (fun c i a h => htr c i a (by
        rw [everywhere]; exact List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    cases ht : transferBy? manager B.token.addr made with
    | some amount =>
      obtain ⟨innerL, innerW, hin, hfall⟩ := htr made inside after
        (by rw [everywhere]; exact List.mem_cons_self) amount ht
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hfall
      dsimp only
      rw [hin]
      dsimp only
      rw [hx]
      dsimp only
      exact hrest
    | none =>
      have huseIn : ∀ c, (if entersToken B.token.addr made then some made else use) = some c →
          transferBy? manager B.token.addr c = none := by
        intro c hc
        split at hc
        · cases hc; exact ht
        · exact huse c hc
      have hin := within_zero_of_moves B inside
        (if entersToken B.token.addr made then some made else use) made.start huseIn
        (fun m hm => hmoves m (by
          rw [movesFrom]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ hm)))
        (fun c i a h => htr c i a (by
          rw [everywhere]; exact List.mem_cons_of_mem _ (List.mem_append_left _ h)))
      dsimp only
      rw [hin]
      dsimp only
      have hle1 : B.token.balance
            (movesFrom B.token.addr
              (if entersToken B.token.addr made then some made else use) made.start inside).2
            manager ≤
          B.token.balance after manager := by
        by_contra hlt
        obtain ⟨c, hmu, his⟩ := hmoves
          ⟨(movesFrom B.token.addr
            (if entersToken B.token.addr made then some made else use) made.start inside).2,
            after, use⟩
          (by rw [movesFrom]; exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self))
          (Nat.lt_of_not_ge hlt)
        rw [huse c hmu] at his
        cases his
      rw [fallTo_zero_of_le hle1]
      dsimp only
      exact hrest

/-- **Under the rules the manager gives no allowance**: none stands at the end of any block from
`k` through `n`, nor before any change of world in a block after `k`. -/
theorem rules_allowance_zero {hist : History} (forks : UnderManagerForks hist) {B : RuleBook}
    {k n : Nat} (fresh : FreshAtBlockEnd hist k) (obeys : ObeysRules B hist k n) :
    ∀ m (hm : m < hist.runs.length), k ≤ m → m ≤ n →
      (∀ spender, B.allowance (stateWorld hist.runs[m].post.state) manager spender = 0) ∧
        (k < m → ∀ mv ∈ movesOver B.token.addr (stateWorld hist.runs[m].parent.state)
            (blockDid hist.runs[m]) (stateWorld hist.runs[m].post.state),
          ∀ spender, B.allowance mv.before manager spender = 0) := by
  intro m hm hkm hmn
  induction m, hkm using Nat.le_induction with
  | base =>
    exact ⟨obeys.1 hm, fun hlt => absurd hlt (Nat.lt_irrefl _)⟩
  | succ j hkj ih =>
    have hjIn : j < hist.runs.length := by omega
    obtain ⟨hPrev, -⟩ := ih hjIn (by omega)
    have hBdy := consecutive_block_boundary hist.isHistory j hm
    have hStart : ∀ spender, B.allowance (stateWorld hist.runs[j + 1].parent.state) manager spender = 0 := by
      rw [← hBdy]
      exact hPrev
    have hRules := obeys.2 (j + 1) hm (by omega) hmn
    have hOK := block_everyCallOK forks hm fresh (by omega) B.token.addr
    have hMono := stretch_noAllowRaise hRules hOK
    obtain ⟨hZeroMoves, hZeroEnd⟩ := chain_zero_allowance
      (blockMoves_chain B.token.addr hist.runs[j + 1]) hStart hMono
    exact ⟨hZeroEnd, fun _ => hZeroMoves⟩

/-- **The rules over a stretch of execution give the honesty the induction uses**, in a history or
not. Where the manager has given no allowance when the stretch starts, and its calls are as
`EveryCallOK` says: the manager's balance falls only inside its own transfers, by no more than
their amounts (`within`), from the last world of the stretch to `finish` it does not fall, no
allowance stands at `finish`, and each `balanceOf` the manager asks about itself is answered
truly. -/
theorem rulesGiveHonesty_over {B : RuleBook} {start finish : World} {items : List Item}
    (rules : RulesOver B start items finish) (callsOK : EveryCallOK B.token.addr items)
    (noAllowance : ∀ spender, B.allowance start manager spender = 0) :
    (∃ last, within manager B.token.addr (fun w => B.token.balance w manager) 0 start items =
        some (0, last) ∧ B.token.balance last manager ≤ B.token.balance finish manager) ∧
      (∀ spender, B.allowance finish manager spender = 0) ∧
      ∀ made inside after, Item.call made inside after ∈ everywhere items →
        IsBalanceQueryBy manager B.token.addr made →
          ∀ x, decodedWord? made.result = some x → x = B.token.balance made.start manager := by
  have chain : MoveChain start (movesOver B.token.addr start items finish) finish := by
    unfold movesOver
    exact moveChain_append (movesFrom_chain B.token.addr items none start) ⟨rfl, rfl⟩
  obtain ⟨zeroMoves, zeroEnd⟩ := chain_zero_allowance chain noAllowance
    (stretch_noAllowRaise rules callsOK)
  have noFall := stretch_move_no_fall_unless_transfer rules callsOK zeroMoves
  have followed := within_zero_of_moves B items none start (fun _ h => by cases h)
    (fun m hm => noFall m (by unfold movesOver; exact List.mem_append_left _ hm))
    rules.transferMost
  have endLe : B.token.balance (movesFrom B.token.addr none start items).2 manager ≤
      B.token.balance finish manager := by
    by_contra hlt
    obtain ⟨_, hmu, _⟩ := noFall ⟨(movesFrom B.token.addr none start items).2, finish, none⟩
      (by unfold movesOver; exact List.mem_append_right _ (List.mem_singleton_self _))
      (Nat.lt_of_not_ge hlt)
    cases hmu
  exact ⟨⟨_, followed, endLe⟩, zeroEnd, rules.balanceTrue⟩

/-- **The seven rules imply `TokenHonest` (`RulesGiveHonesty`).** -/
theorem rulesGiveHonesty_native : RulesGiveHonesty := by
  intro hist forks B k n fresh obeys
  have hZeroBlocks := rules_allowance_zero forks fresh obeys
  intro i hi hki hin
  have hRules := obeys.2 i hi (by omega) hin
  have hOK := block_everyCallOK forks hi fresh (by omega) B.token.addr
  have hZero := (hZeroBlocks i hi (by omega) hin).2 (by omega)
  have hNoFall := stretch_move_no_fall_unless_transfer hRules hOK hZero
  have hWithin := within_zero_of_moves B (blockDid hist.runs[i]) none
    (stateWorld hist.runs[i].parent.state)
    (fun _ h => by cases h)
    (fun m hm => hNoFall m (by unfold movesOver; exact List.mem_append_left _ hm))
    hRules.transferMost
  have hEndLe : B.token.balance
        (movesFrom B.token.addr none (stateWorld hist.runs[i].parent.state)
          (blockDid hist.runs[i])).2 manager ≤
      B.token.balance (stateWorld hist.runs[i].post.state) manager := by
    by_contra hlt
    obtain ⟨_, hmu, _⟩ := hNoFall
      ⟨(movesFrom B.token.addr none (stateWorld hist.runs[i].parent.state)
        (blockDid hist.runs[i])).2, stateWorld hist.runs[i].post.state, none⟩
      (by unfold movesOver; exact List.mem_append_right _ (List.mem_singleton_self _))
      (Nat.lt_of_not_ge hlt)
    cases hmu
  exact ⟨⟨0, _, hWithin, hEndLe⟩, hRules.balanceTrue⟩

/-! ## 8. The native by-rules solvency headline (`v4_solvent_by_rules_headline_native`) -/

/-- **Native call-view proof of `v4_solvent_by_rules_headline`**, directly composing
`v4_solvent_given_honesty_native` with `rulesGiveHonesty_native`. -/
theorem v4_solvent_by_rules_headline_native : v4_solvent_by_rules_headline :=
  by_rules_of_solvency v4_solvent_given_honesty_native rulesGiveHonesty_native

end Blanc.V4.Headline
