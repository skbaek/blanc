import Blanc.Composition.Uniswap.V4.Proof.SubscriberHistory
import Blanc.Composition.Uniswap.V4.Proof.IsolationLockerCarry
import Blanc.Composition.Uniswap.V4.Proof.CallTriedCodeFacts
import Blanc.Composition.Uniswap.V4.Proof.CallTriedReached
import Blanc.Composition.Lift.UniswapV4.PositionManager.OpenAncestorWalks
import Blanc.Lift.UniswapV4.PositionManager.ApprovalSites
import Blanc.Lift.UniswapV4.PositionManager.PermitSites
import Blanc.Lift.SpinePred
import Blanc.Chain.CallEntryWarm
import Blanc.Chain.RootSender

/-!
# Per-call subscriber invariant (`subscriber_set_at_call`)

Extends `SubscriberHistory.subOk_landing` through `ReachedOutside manager (rootNode execution)
c.before G` to any withdrawal call `c` tried in the block's next transaction (`TriedInNext`,
non-static `PositionManager` entry `G`, `Lp.NoRequest`), discharging
`SubscriberSetAt c.made.call.start.state held`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PositionManager (code cert cert_check t_0000_c0)
open Blanc.Lift.UniswapV4.PositionManager.CallSites (code_startClosed)
open Blanc.Lift.UniswapV4.PositionManager.OpenAncestorWalks
open Blanc.Lift.UniswapV4.PositionManager.SubscribePairWalk (SubPairOk)
open Blanc.Lift.UniswapV4.PositionManager.SubscribeSites (SubscribeEntry)
open Blanc.Lift.UniswapV4.PositionManager.TransferWalk (TransferEntry)
open Blanc.Lift.UniswapV4.PositionManager.ApprovalSites (ApprovalEntry)
open Blanc.Lift.UniswapV4.PositionManager.PermitSites (PermitEntry)
open Blanc.Lift.UniswapV4.PositionManager.ShellLock (Shell lockOf)
open Blanc.Lift.UniswapV4.PoolManager (calldataWord_shr_of_selector)

/-! ## Selector words (proved once) -/

private theorem selApprove_eq : selApprove = 0x095ea7b3 := by decide +kernel
private theorem selSetApprovalForAll_eq : selSetApprovalForAll = 0xa22cb465 := by decide +kernel
private theorem selRevokeNonce_eq : selRevokeNonce = 0x05c1ee20 := by decide +kernel
private theorem selPermit_eq : selPermit = 0x0f5730f1 := by decide +kernel
private theorem selPermitForAll_eq : selPermitForAll = 0x3aea60f0 := by decide +kernel
private theorem selTransferFrom_eq : selTransferFrom = 0x23b872dd := by decide +kernel
private theorem selSafeTransferFrom_eq : selSafeTransferFrom = 0x42842e0e := by decide +kernel
private theorem selSafeTransferFromData_eq : selSafeTransferFromData = 0xb88d4fde := by decide +kernel
private theorem selSubscribe_eq : selSubscribe = 0x2b9261de := by decide +kernel
private theorem selUnsubscribe_eq : selUnsubscribe = 0xad0b27fb := by decide +kernel
private theorem selModify_eq : selModifyLiquidities = 0xdd46508f := by decide +kernel
private theorem selWithoutUnlock_eq : selModifyLiquiditiesWithoutUnlock = 0x4afe393c := by decide +kernel
private theorem selCallbackEntry_eq : selCallbackEntry = 0x91dd7346 := by decide +kernel
private theorem selMulticall_eq : selMulticall = 0xac9650d8 := by decide +kernel
private theorem lockSlot_eq_key : Posm.lockSlot.toU256 =
    Blanc.Lift.UniswapV4.PositionManager.ShellLock.lockKey := by decide +kernel
private theorem poolManager_eq_manager :
    Blanc.Lift.UniswapV4.PositionManager.ShellReadsWalk.poolManager = manager := by decide +kernel

private theorem selWord_of_eq {F : Frame.Run.Node} {s n : Nat} {w : U256}
    (h : entrySelector F = s) (hs : s = n) (hsmall : n < 2 ^ 32) (hw : n.toU256 = w) :
    Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = w := by
  have word := calldataWord_shr_of_selector (h.trans hs) hsmall
  exact word.trans hw

/-! ## 1. Frame-to-frame decomposition of `ReachedOutside` -/

/-- Minimal per-frame facts carried down a `FrameWalk`. -/
private abbrev WalkFacts (F : Frame.Run.Node) : Prop :=
  TriedFrame F ∧ CodeHeldFrame Posm.addr Posm.code F

private theorem walkFacts_child {F w : Frame.Run.Node} {f : Frame} {p : Pending} {pc : Nat}
    {cr : Frame.Running} {out : Except Fault Frame.Exit} (run : Frame.Run cr (.exit out))
    (h : WalkFacts F) (hw : w ∈ Frame.Run.spine F.run)
    (hs : step w.start = .ok (.spawn f p pc)) (he : enter f = .run cr) :
    WalkFacts ⟨cr, out, run⟩ :=
  ⟨h.1.child run hw hs he,
    h.2.child Posm.code_size_ne Posm.code_not_designator
      (posm_delegatesToSelfAs posmDelegatesToSelf) run hw hs he⟩

/-- A `ReachedOutside a F before G` walk factored into frame-to-frame hops. -/
inductive FrameWalk (a : Address) : Frame.Run.Node → List Item → Frame.Run.Node → Prop
  | here (F : Frame.Run.Node) : FrameWalk a F [] F
  | step_enter {F n C G : Frame.Run.Node} {pre post : List Item} (k : Nat)
      (atK : (Frame.Run.spine F.run)[k]? = some n)
      (other : n.start.context.recipient ≠ a)
      (enters : enteredNode? n = some C)
      (earlier : ∀ j < k, ∀ m, (Frame.Run.spine F.run)[j]? = some m →
        ∀ x ∈ everywhere (headItems m), x ∈ everywhere pre)
      (rest : FrameWalk a C post G) :
      FrameWalk a F (pre ++ [.step n.start] ++ post) G

private theorem spine_getElem?_parentNext {F resumed m : Frame.Run.Node} {k : Nat}
    (resumes : F.parentNext = some resumed)
    (atK : (Frame.Run.spine resumed.run)[k]? = some m) :
    (Frame.Run.spine F.run)[k + 1]? = some m := by
  rw [spine_of_parentNext_some resumes]
  exact atK

private theorem posm_jumpable_zero : jumpable code 0 = false := by
  rw [jumpable_eq_jumpdestOk]
  decide +kernel

/-- No node with `G.start.pc = 0` and `G.start.context.code = Blanc.Lift.UniswapV4.PositionManager.code` can be the `parentNext`
of an earlier node on a `code` spine starting at `pc = 0`. -/
private theorem posm_parentNext_pc_ne_zero {F y G : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.Lift.UniswapV4.PositionManager.code) (hpc : F.start.pc = 0)
    (hy : y ∈ Frame.Run.spine F.run) (hpn : y.parentNext = some G)
    (gpc : G.start.pc = 0) : False := by
  have hyc : y.start.context.code = Blanc.Lift.UniswapV4.PositionManager.code := (frame_spine_startAt code_startClosed hcode hpc y hy).1
  have hyst : StartAt code y.start.pc := (frame_spine_startAt code_startClosed hcode hpc y hy).2
  have hnj : jumpable code G.start.pc = false := by
    rw [gpc]
    exact posm_jumpable_zero
  obtain ⟨_, hpcEq⟩ := parentNext_pc_straight code_startClosed hpn hyc hyst hnj
  omega

/-- A `ReachedOutside a F before G` walk where `G` is a `Posm.code` frame entry (`pc = 0`)
and `F` starts at `pc = 0` factors completely into a `FrameWalk a F before G`. -/
private theorem frameWalk_of_reachedOutside_posm {a : Address} {F G : Frame.Run.Node}
    {before : List Item} (walk : ReachedOutside a F before G)
    (fpc : F.start.pc = 0) (gpc : G.start.pc = 0) (gcode : G.start.context.code = Posm.code) :
    FrameWalk a F before G := by
  suffices aux : ∀ {X Y : Frame.Run.Node} {b : List Item},
      ReachedOutside a X b Y → Y.start.pc = 0 → Y.start.context.code = Posm.code →
      (∃ R : Frame.Run.Node, R.start.pc = 0 ∧ X ∈ Frame.Run.spine R.run) →
      (X = Y ∧ b = []) ∨ FrameWalk a X b Y by
    rcases aux walk gpc gcode ⟨F, fpc, spine_self_mem F⟩ with ⟨rfl, rfl⟩ | fw
    · exact .here F
    · exact fw
  intro X Y b w
  induction w with
  | here n => intro _ _ _; exact .inl ⟨rfl, rfl⟩
  | @next n resumed m before other resumes rest ih =>
    intro mpc mcode ⟨R, rpc, nInR⟩
    have resInR : resumed ∈ Frame.Run.spine R.run :=
      spine_mem_spine_trans nInR (by rw [spine_of_parentNext_some resumes]; exact List.mem_cons_of_mem _ (spine_self_mem _))
    rcases ih mpc mcode ⟨R, rpc, resInR⟩ with ⟨rfl, rfl⟩ | fw
    · have rCode : R.start.context.code = Blanc.Lift.UniswapV4.PositionManager.code :=
        (congrArg CallContext.code (spine_context R.run resumed resInR)).symm.trans mcode
      exact (posm_parentNext_pc_ne_zero rCode rpc nInR resumes mpc).elim
    · cases fw with
      | here _ =>
        have rCode : R.start.context.code = Blanc.Lift.UniswapV4.PositionManager.code :=
          (congrArg CallContext.code (spine_context R.run resumed resInR)).symm.trans mcode
        exact (posm_parentNext_pc_ne_zero rCode rpc nInR resumes mpc).elim
      | @step_enter _ n' C _ pre post k atK other' enters earlier fwRest =>
        right
        have eqBefore : headItems n ++ (pre ++ [.step n'.start] ++ post) =
            (headItems n ++ pre) ++ [.step n'.start] ++ post := by
          simp only [List.append_assoc]
        rw [eqBefore]
        refine .step_enter (k + 1) (spine_getElem?_parentNext resumes atK) other' enters ?_ fwRest
        intro j hj nd atJ x hx
        cases j with
        | zero =>
          rw [spine_zero_self] at atJ
          cases Option.some.inj atJ
          exact mem_everywhere_append.mpr (.inl hx)
        | succ j' =>
          rw [spine_of_parentNext_some resumes] at atJ
          exact mem_everywhere_append.mpr (.inr (earlier j' (Nat.lt_of_succ_lt_succ hj) nd atJ x hx))
  | @enter n callee m before other enters rest ih =>
    intro mpc mcode _
    have cpc : callee.start.pc = 0 := by
      rcases n with ⟨r, out, run⟩
      cases run with
      | callRan _ hen _ _ _ | callRanEnd _ hen _ _ =>
        cases Option.some.inj enters
        exact (Frame.enterWith_run hen).1
      | halt _ | next _ _ | callDone _ _ _ _ | callDoneEnd _ _ _ => cases enters
    have fwRest : FrameWalk a callee before m := by
      rcases ih mpc mcode ⟨callee, cpc, spine_self_mem callee⟩ with ⟨rfl, rfl⟩ | fw
      · exact .here callee
      · exact fw
    right
    have eq : Item.step n.start :: before = [] ++ [.step n.start] ++ before := rfl
    rw [eq]
    exact .step_enter 0 (spine_zero_self _) other enters
      (fun _ hj => absurd hj (Nat.not_lt_zero _)) fwRest

/-! ## 2. Call-stack invariants along `FrameWalk` -/

/-- Unpacking `enteredNode? n = some C` gives the spawn step, entry, and `nodeSpawn`. -/
private theorem enteredNode_spawn {n C : Frame.Run.Node} (enters : enteredNode? n = some C) :
    ∃ (f : Frame) (p : Pending) (pc : Nat) (s : Spawn),
      step n.start = .ok (.spawn f p pc) ∧ enter f = .run C.start ∧
      nodeSpawn n = some s ∧ s.child = f := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | callRan hs hen child _ _ =>
    cases Option.some.inj enters
    exact ⟨_, _, _, _, hs, hen, rfl, rfl⟩
  | callRanEnd hs hen child _ =>
    cases Option.some.inj enters
    exact ⟨_, _, _, _, hs, hen, rfl, rfl⟩
  | halt _ | next _ _ | callDone _ _ _ _ | callDoneEnd _ _ _ => cases enters

/-- Entering a child frame preserves `isStatic = true`, sets `isStatic = true` on `STATICCALL`,
and sets `caller` to either `n.recipient` or `n.caller`. -/
private theorem spawn_enter_static_and_caller {n C : Frame.Run.Node} {f : Frame} {p : Pending}
    {pc : Nat} (hn : n.start.context.block.rules.stateGas = none)
    (hs : step n.start = .ok (.spawn f p pc)) (he : enter f = .run C.start) :
    (n.start.context.isStatic = true → C.start.context.isStatic = true) ∧
    (n.start.context.code.getOp n.start.pc = some (.next (.message .staticcall)) →
      C.start.context.isStatic = true) ∧
    (C.start.context.caller = n.start.context.recipient ∨
      C.start.context.caller = n.start.context.caller) := by
  have cctx : C.start.context = f.message.context := Frame.enter_run_context he
  obtain ⟨op, hop, ho⟩ := spawn_opcode hs
  refine ⟨fun isSt => by rw [cctx]; exact (step_spawn_static hs isSt).2,
    fun isSC => by
      dsimp only [Frame.Running.getOp] at hop
      rw [hop] at isSC
      cases NextOp.message.inj (Op.next.inj (Option.some.inj isSC))
      obtain ⟨_, _, _, _, _, _, _, hst⟩ := staticcall_spawn_stack hn ho
      rw [cctx]
      exact staticcall_spawn_static hst hn ho,
    by rw [cctx]; exact MessageOp.step_spawn_caller ho⟩

/-- Static mode propagates forward along a `FrameWalk`. -/
private theorem frameWalk_static_propagates {a : Address}
    {F G : Frame.Run.Node} {before : List Item} (fw : FrameWalk a F before G)
    (facts : WalkFacts F) (st : F.start.context.isStatic = true) :
    G.start.context.isStatic = true := by
  induction fw with
  | here _ => exact st
  | @step_enter F n C G pre post k atK _ enters _ rest ih =>
    obtain ⟨f, p, pc, _, hs, he, _, _⟩ := enteredNode_spawn enters
    have nMem : n ∈ Frame.Run.spine F.run := List.mem_of_getElem? atK
    have nCtx : n.start.context = F.start.context := spine_context F.run n nMem
    have hn : n.start.context.block.rules.stateGas = none := by rw [nCtx]; exact facts.2.noStateGas
    have cSt : C.start.context.isStatic = true :=
      (spawn_enter_static_and_caller hn hs he).1 (by rw [nCtx]; exact st)
    exact ih (walkFacts_child C.run facts nMem hs he) cSt

/-- A non-static target `G` forces every `step_enter` spawn node to execute a non-static message op
and every child `C` to be non-static. -/
private theorem frameWalk_step_nonStatic {a : Address}
    {F n C G : Frame.Run.Node} {post : List Item}
    (facts : WalkFacts F) (nMem : n ∈ Frame.Run.spine F.run)
    (enters : enteredNode? n = some C) (rest : FrameWalk a C post G)
    (gNS : G.start.context.isStatic = false) :
    C.start.context.isStatic = false ∧
    ∃ op, n.start.context.code.getOp n.start.pc = some (.next op) ∧ isNonStaticMsg op = true := by
  obtain ⟨f, p, pc, _, hs, he, _, _⟩ := enteredNode_spawn enters
  have factsC := walkFacts_child C.run facts nMem hs he
  have cNS : C.start.context.isStatic = false := by
    cases h : C.start.context.isStatic
    · rfl
    · have bad := frameWalk_static_propagates rest factsC h
      rw [bad] at gNS; cases gNS
  obtain ⟨m, hop, _⟩ := spawn_opcode hs
  have nCtx : n.start.context = F.start.context := spine_context F.run n nMem
  have hn : n.start.context.block.rules.stateGas = none := by rw [nCtx]; exact facts.2.noStateGas
  refine ⟨cNS, .message m, hop, ?_⟩
  cases m with
  | staticcall =>
    have bad := (spawn_enter_static_and_caller hn hs he).2.1 hop
    rw [bad] at cNS; cases cNS
  | call | callcode | delegatecall | create | create2 => rfl

/-- `ScopeFrame (did F.run) F` and `PosmCodeRunsIn (did F.run)` directly from `WalkFacts`. -/
private theorem selfScope_of_walkFacts {F : Frame.Run.Node} (facts : WalkFacts F) :
    PosmCodeRunsIn (did F.run) ∧ ScopeFrame (did F.run) F := by
  have held := facts.2
  have runs : PosmCodeRunsIn (did F.run) :=
    held.did_calls_code Posm.code_size_ne Posm.code_not_designator
      (posm_delegatesToSelfAs posmDelegatesToSelf)
  exact ⟨runs, ⟨facts.1.facts, held.stored, held.executes, fun _ h => h⟩⟩

/-- If a `ShellCall` frame of `Posm` spawns anything, its entry lock holder is zero. -/
private theorem shellCall_spawn_locker_zero {F n : Frame.Run.Node} {s : Spawn}
    (frame : PosmFrame F) (sized : FrameSized F)
    (shell : ShellCall F.start.context)
    (nMem : n ∈ Frame.Run.spine F.run) (sp : nodeSpawn n = some s) :
    locker (nodeWorldN F) = 0 := by
  obtain ⟨recip, selMem⟩ := shell
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have hm : F.start.state.memory.ByteEq Memory.empty := frame.entered.memory ▸ Memory.ByteEq.refl _
  simp only [shellSelectors, List.mem_cons, List.not_mem_nil, or_false] at selMem
  have lowZero : (lockOf F.start.state.world F.start.context.recipient).toNat % 2 ^ 160 = 0 := by
    rcases selMem with eqM | eqW
    · have word : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
          Shell.selector .modify := selWord_of_eq eqM selModify_eq (by decide) (by decide)
      have long := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
        (S := [0xdd, 0x46, 0x50, 0x8f]) rfl (by decide) (eqM.trans selModify_eq)
      exact shell_spawn_entryClear .modify word long sized.1 spine rfl frame.entered.stack hm rfl n nMem s sp
    · have word : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
          Shell.selector .withoutUnlock := selWord_of_eq eqW selWithoutUnlock_eq (by decide) (by decide)
      have long := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
        (S := [0x4a, 0xfe, 0x39, 0x3c]) rfl (by decide) (eqW.trans selWithoutUnlock_eq)
      exact shell_spawn_entryClear .withoutUnlock word long sized.1 spine rfl frame.entered.stack hm rfl n nMem s sp
  unfold locker tload wordAddr bits nodeWorldN
  rw [Nat.pow_zero, Nat.div_one]
  unfold lockOf at lowZero
  rw [recip] at lowZero
  rw [lockSlot_eq_key, lowZero]
  rfl

/-- A nonzero `locker` propagates along any `FrameWalk` to the target `G`. -/
private theorem frameWalk_locker_ne_zero {a : Address}
    {F G : Frame.Run.Node} {before : List Item} (fw : FrameWalk a F before G)
    (facts : WalkFacts F) (nz : locker (nodeWorldN F) ≠ 0) :
    locker (nodeWorldN G) ≠ 0 := by
  induction fw with
  | here _ => exact nz
  | @step_enter F n C G pre post k atK _ enters _ rest ih =>
    obtain ⟨f, p, pc, s, hs, he, sp, _⟩ := enteredNode_spawn enters
    have nMem : n ∈ Frame.Run.spine F.run := List.mem_of_getElem? atK
    obtain ⟨runsF, scopeF⟩ := selfScope_of_walkFacts facts
    have notShell : ¬ ShellCall F.start.context := by
      intro sh
      have zero := shellCall_spawn_locker_zero (scopeF.posmFrame sh.1) scopeF.facts.frameSized_core sh nMem sp
      exact nz zero
    have eqAtN : locker (nodeWorldN n) = locker (nodeWorldN F) :=
      locker_held_of_scope runsF scopeF notShell n nMem
    have eqAtC : locker (nodeWorldN C) = locker (nodeWorldN n) := by
      unfold locker nodeWorldN
      rw [(spawn_entry_words hs he (scopeF.posmCoded nMem)).2.1]
    exact ih (walkFacts_child C.run facts nMem hs he) (by rw [eqAtC, eqAtN]; exact nz)

/-! ## 3. Local helpers for `SubOk t` along a spine prefix -/

private theorem subOk_step_other_posm {F : Frame.Run.Node} {t : U256} {j : Nat}
    (c : NextAt F j) (frame : PosmFrame F)
    (posmCoded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    (notInfo : ¬ StoreTo F ⟨c.r, c.out, .next c.stepped c.rest⟩ (tokenSlot t Posm.infoBase))
    (notSub : ¬ StoreTo F ⟨c.r, c.out, .next c.stepped c.rest⟩ (tokenSlot t Posm.subscriberBase))
    (cur : SubOk t c.r.state.world) : SubOk t c.state.world := by
  have sameInfo : sload Posm.addr c.state.world (tokenSlot t Posm.infoBase) =
      sload Posm.addr c.r.state.world (tokenSlot t Posm.infoBase) := by
    rcases PosmFrame.next_word frame posmCoded c (k := tokenSlot t Posm.infoBase) (hashSlot_lt _ _)
      with same | ⟨st, _⟩
    · exact same
    · exact absurd st notInfo
  have sameSub : sload Posm.addr c.state.world (tokenSlot t Posm.subscriberBase) =
      sload Posm.addr c.r.state.world (tokenSlot t Posm.subscriberBase) := by
    rcases PosmFrame.next_word frame posmCoded c (k := tokenSlot t Posm.subscriberBase) (hashSlot_lt _ _)
      with same | ⟨st, _⟩
    · exact same
    · exact absurd st notSub
  intro has
  unfold Lp.subscriber
  change wordAddr (sload Posm.addr c.state.world (tokenSlot t Posm.subscriberBase)) ≠ 0
  rw [sameSub]
  apply cur
  unfold Lp.hasSubscriber Posm.info at has ⊢
  change decide (bits (sload Posm.addr c.state.world (tokenSlot t Posm.infoBase)) 0 8 ≠ 0) = true at has
  rw [sameInfo] at has
  exact has

private theorem subOk_step_posm_rule {F : Frame.Run.Node} {t : U256} {j : Nat}
    (c : NextAt F j) (frame : PosmFrame F)
    (posmCoded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    (rule : IsSStoreNode ⟨c.r, c.out, .next c.stepped c.rest⟩ →
      (StoreTo F ⟨c.r, c.out, .next c.stepped c.rest⟩ (tokenSlot t Posm.infoBase) →
        (SStoreVal ⟨c.r, c.out, .next c.stepped c.rest⟩).toNat % 2 ^ 8 = 0) ∧
      (StoreTo F ⟨c.r, c.out, .next c.stepped c.rest⟩ (tokenSlot t Posm.subscriberBase) →
        Lp.hasSubscriber c.r.state.world t = false))
    (cur : SubOk t c.r.state.world) : SubOk t c.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  by_cases st : IsSStoreNode node
  · obtain ⟨hInfo, hSub⟩ := rule st
    rcases PosmFrame.next_word frame posmCoded c (k := tokenSlot t Posm.infoBase) (hashSlot_lt _ _)
      with sameInfo | ⟨toI, wroteI⟩
    · rcases PosmFrame.next_word frame posmCoded c (k := tokenSlot t Posm.subscriberBase) (hashSlot_lt _ _)
        with sameSub | ⟨toS, _⟩
      · intro has
        unfold Lp.subscriber
        change wordAddr (sload Posm.addr c.state.world (tokenSlot t Posm.subscriberBase)) ≠ 0
        rw [sameSub]
        apply cur
        unfold Lp.hasSubscriber Posm.info at has ⊢
        change decide (bits (sload Posm.addr c.state.world (tokenSlot t Posm.infoBase)) 0 8 ≠ 0) = true at has
        rw [sameInfo] at has
        exact has
      · apply SubOk.of_unsubscribed
        rw [hasSubscriber_iff_mod, sameInfo, ← hasSubscriber_iff_mod]
        exact hSub toS
    · apply SubOk.of_unsubscribed
      rw [hasSubscriber_iff_mod, wroteI]
      exact hInfo toI
  · exact subOk_step_other_posm c frame posmCoded (fun s => st s.2.1) (fun s => st s.2.1) cur

/-- Walking along `F`'s spine from node `m` to target node `target` preserves `SubOk t`,
using `subOk_frame` for every kept returned child call strictly before `target`. -/
private theorem subOk_prefix_upto {L : List Item} {t : U256}
    (hyps : SubHyps L t)
    {F : Frame.Run.Node} (triedF : TriedFrame F)
    (posmStored : F.start.state.world.state.getCode Posm.addr = Posm.code)
    {k : Nat} {n : Frame.Run.Node} (_atK : (Frame.Run.spine F.run)[k]? = some n)
    (earlierInL : ∀ j < k, ∀ m, (Frame.Run.spine F.run)[j]? = some m →
      ∀ x ∈ everywhere (headItems m), x ∈ everywhere L)
    {m target : Frame.Run.Node}
    (mIdx : Nat) (hmIdx : (Frame.Run.spine F.run)[mIdx]? = some m)
    (tIdx : Nat) (htIdx : (Frame.Run.spine F.run)[tIdx]? = some target)
    (htLeK : tIdx ≤ k) (hmLeT : mIdx ≤ tIdx)
    (stepOk : ∀ (j : Nat) (c : NextAt F j),
      mIdx ≤ j → j < tIdx → SubOk t c.r.state.world → SubOk t c.state.world)
    (cur : SubOk t m.start.state.world) : SubOk t target.start.state.world := by
  have posmAt : ∀ w ∈ Frame.Run.spine F.run, (w.start.state.world.state.get Posm.addr).code.size ≠ 0 := by
    intro w hw
    change (w.start.state.world.state.getCode Posm.addr).size ≠ 0
    rw [(spine_keep_code F.run Posm.code_size_ne posmStored).1 w hw]
    exact Posm.code_size_ne
  suffices aux : ∀ (d : Nat) (i : Nat) (u : Frame.Run.Node),
      i + d = tIdx → (Frame.Run.spine F.run)[i]? = some u →
      mIdx ≤ i → SubOk t u.start.state.world → SubOk t target.start.state.world from
    aux (tIdx - mIdx) mIdx m (Nat.add_sub_of_le hmLeT) hmIdx (Nat.le_refl _) cur
  intro d
  induction d with
  | zero =>
    intro i u heq hi _ hcur
    rw [Nat.add_zero] at heq
    subst heq
    rw [hi] at htIdx
    cases Option.some.inj htIdx
    exact hcur
  | succ d ih =>
    intro i u heq hi hmi hcur
    have iLtT : i < tIdx := by omega
    have iLtK : i < k := Nat.lt_of_lt_of_le iLtT htLeK
    have uMem : u ∈ Frame.Run.spine F.run := List.mem_of_getElem? hi
    rcases u with ⟨r, out, run⟩
    cases run with
    | halt stepped =>
      have drop := Blanc.Chain.spine_drop F.run i _ hi
      have hlen : (Frame.Run.spine F.run).length = i + 1 := by
        have := congrArg List.length drop
        simp only [List.length_drop, Frame.Run.spine, List.length_singleton] at this
        have hiLt : i < (Frame.Run.spine F.run).length :=
          (List.getElem?_eq_some_iff.mp hi).1
        omega
      have htLt : tIdx < (Frame.Run.spine F.run).length :=
        (List.getElem?_eq_some_iff.mp htIdx).1
      omega
    | next stepped rest =>
      let nAt : NextAt F i := ⟨r, _, _, out, stepped, rest, hi⟩
      have nextCur := stepOk i nAt hmi iLtT hcur
      have nextIdx : (Frame.Run.spine F.run)[i + 1]? = some ⟨_, out, rest⟩ := by
        have drop := Blanc.Chain.spine_drop F.run i _ hi
        have h1 := congrArg (·[1]?) drop
        rw [List.getElem?_drop] at h1
        rw [← h1]
        rw [Frame.Run.spine]
        exact spine_zero_self ⟨_, out, rest⟩
      exact ih (i + 1) ⟨_, out, rest⟩ (by omega) nextIdx (by omega) nextCur
    | callDone stepped entered returned rest =>
      let dAt : DoneAt F i := ⟨r, _, _, _, _, _, out, stepped, entered, returned, rest, hi⟩
      have keptP := (DoneAt.kept dAt).2 Posm.addr (.inr (posmAt _ uMem))
      have nextIdx : (Frame.Run.spine F.run)[i + 1]? = some ⟨_, out, rest⟩ := by
        have drop := Blanc.Chain.spine_drop F.run i _ hi
        have h1 := congrArg (·[1]?) drop
        rw [List.getElem?_drop] at h1
        rw [← h1]
        rw [Frame.Run.spine]
        exact spine_zero_self ⟨_, out, rest⟩
      exact ih (i + 1) ⟨_, out, rest⟩ (by omega) nextIdx (by omega) (hcur.of_posm keptP.sload_eq)
    | callDoneEnd stepped entered returned =>
      have drop := Blanc.Chain.spine_drop F.run i _ hi
      have hlen : (Frame.Run.spine F.run).length = i + 1 := by
        have := congrArg List.length drop
        simp only [List.length_drop, Frame.Run.spine, List.length_singleton] at this
        have hiLt : i < (Frame.Run.spine F.run).length := (List.getElem?_eq_some_iff.mp hi).1
        omega
      have htLt : tIdx < (Frame.Run.spine F.run).length := (List.getElem?_eq_some_iff.mp htIdx).1
      omega
    | @callRan _ f pending pc cr raw state _ stepped entered childRun returned rest =>
      let rAt : RanAt F i := ⟨r, f, pending, pc, cr, raw, state, out, stepped, entered, childRun, returned, rest, hi⟩
      have nextCur : SubOk t rAt.state.world := by
        by_cases kept : succeeded rAt.made.result = true
        · have wordsP := (callRan_entry_words (n := rAt.node) rfl (posmAt _ uMem)).1
          have childStart : SubOk t rAt.childNode.start.state.world := hcur.of_posm wordsP
          obtain ⟨ec, rawEq, keptP⟩ := rAt.returned_kept (posmAt _ uMem) kept
          have childListed : Listed L rAt.childNode := by
            intro x hx
            apply earlierInL i iLtK rAt.node hi x
            have kept' : succeeded (raw >>= settle f) = true := kept
            change x ∈ everywhere [.step r, .call ⟨some r.context, f.message, true, cr.state.world, raw >>= settle f⟩
              (if succeeded (raw >>= settle f) then did childRun else []) state.world]
            rw [ite_eq_left kept']
            simp only [everywhere, List.append_nil]
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
          have childStored : rAt.childNode.start.state.world.state.getCode Posm.addr = Posm.code := by
            change (cr.state.world.state.get Posm.addr).code = Posm.code
            have atNode : (r.state.world.state.get Posm.addr).code = Posm.code :=
              (spine_keep_code F.run Posm.code_size_ne posmStored).1 rAt.node uMem
            rw [(enter_code stepped (posmAt _ uMem)).1 cr entered]
            exact atNode
          have childExec : rAt.childNode.start.context.recipient = Posm.addr →
              rAt.childNode.start.context.code = Posm.code := by
            intro recip
            have ctxEq : rAt.childNode.start.context = f.message.context := Frame.enter_run_context entered
            have callMem : Item.call ⟨some r.context, f.message, true, cr.state.world, raw >>= settle f⟩
                (if succeeded (raw >>= settle f) then did childRun else []) state.world ∈ everywhere L := by
              apply earlierInL i iLtK rAt.node hi
              change _ ∈ everywhere [.step r, .call ⟨some r.context, f.message, true, cr.state.world, raw >>= settle f⟩
                (if succeeded (raw >>= settle f) then did childRun else []) state.world]
              simp only [everywhere, List.append_nil]
              exact List.mem_cons_of_mem _ List.mem_cons_self
            have hcode := hyps.runs _ _ _ callMem (by rw [← ctxEq]; exact recip)
            rw [ctxEq]
            exact hcode
          have childFacts : FrameEntryFacts rAt.childNode :=
            (triedF.child childRun uMem stepped entered).facts
          have childFin : Frame.rawFinished rAt.childNode.exit = true :=
            Frame.finished_of_settlementCommits ((succeeded_bind_settle f raw).symm.trans kept)
          have frmC : UnlockFrm L rAt.childNode :=
            ⟨⟨childFacts, childStored, childExec, childListed⟩, childFin⟩
          exact (subOk_frame hyps rAt.childNode frmC childStart ec rawEq).of_posm keptP.sload_eq
        · have failed : succeeded rAt.made.result = false := Bool.eq_false_iff.mpr kept
          exact hcur.of_posm fun slot => by unfold sload; rw [((rAt.rollback_words failed).2 Posm.addr).1]
      have nextIdx : (Frame.Run.spine F.run)[i + 1]? = some ⟨_, out, rest⟩ := by
        have drop := Blanc.Chain.spine_drop F.run i _ hi
        have h1 := congrArg (·[1]?) drop
        rw [List.getElem?_drop] at h1
        rw [← h1]
        rw [Frame.Run.spine]
        exact spine_zero_self ⟨_, out, rest⟩
      exact ih (i + 1) ⟨_, out, rest⟩ (by omega) nextIdx (by omega) nextCur
    | callRanEnd stepped entered childRun returned =>
      have drop := Blanc.Chain.spine_drop F.run i _ hi
      have hlen : (Frame.Run.spine F.run).length = i + 1 := by
        have := congrArg List.length drop
        simp only [List.length_drop, Frame.Run.spine, List.length_singleton] at this
        have hiLt : i < (Frame.Run.spine F.run).length := (List.getElem?_eq_some_iff.mp hi).1
        omega
      have htLt : tIdx < (Frame.Run.spine F.run).length := (List.getElem?_eq_some_iff.mp htIdx).1
      omega

/-- No `SSTORE` in `rowB2h`, `OtherEntry`, or `modifyLiquidities`. -/
private theorem posm_quiet_rows_noSStore {F : Frame.Run.Node} (frame : PosmFrame F)
    (h : entrySelector F ∈ rowB2h ∨ OtherEntry (entrySelector F) ∨
      entrySelector F = selModifyLiquidities) :
    ∀ w ∈ Frame.Run.spine F.run, ¬ IsSStoreNode w := by
  rcases h with hh | ho | hm
  · intro w hw st
    have eq : entrySelector F = selMulticall := List.mem_singleton.mp hh
    have selected : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
        Blanc.Lift.UniswapV4.PositionManager.MulticallSites.sel :=
      selWord_of_eq eq selMulticall_eq (by decide) (by decide)
    have perm := Blanc.Lift.UniswapV4.PositionManager.MulticallSites.multicall_spine frame.code
      frame.entered.pc frame.entered.stack selected hw
    rw [st.1] at perm; cases perm
  · intro w hw st
    refine otherEntry_of_parts (P := fun G => PosmFrame G →
        ∀ u ∈ Frame.Run.spine G.run, u.start.context.code.getOp u.start.pc ≠ some (.next (.plain .sstore)))
      ?_ ?_ ?_ ?_ F ho frame w hw st.1
    · intro G mem fr u hu op
      have q := view_quiet mem fr u hu; rw [op] at q; cases q
    · intro G mem fr u hu op
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
      rcases mem with h | h
      · have selected := calldataWord_shr_of_selector h (by decide +kernel)
        have perm := Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites.external_view_spine
          .tokenURI fr.code fr.entered.pc fr.entered.stack selected hu
        rw [op] at perm; cases perm
      · have selected := calldataWord_shr_of_selector h (by decide +kernel)
        have perm := Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites.external_view_spine
          .positionLiquidity fr.code fr.entered.pc fr.entered.stack selected hu
        rw [op] at perm; cases perm
    · refine residual_of_parts (P := fun G => PosmFrame G →
          ∀ u ∈ Frame.Run.spine G.run, u.start.context.code.getOp u.start.pc ≠ some (.next (.plain .sstore))) ?_ ?_
      · intro G mem fr u hu op
        simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
        rcases mem with h | h
        · have selected := calldataWord_shr_of_selector h (by decide +kernel)
          have perm := Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites.residual_entry_spine
            .permit fr.code fr.entered.pc fr.entered.stack selected hu
          rw [op] at perm; cases perm
        · have selected := calldataWord_shr_of_selector h (by decide +kernel)
          have perm := Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites.residual_entry_spine
            .permitBatch fr.code fr.entered.pc fr.entered.stack selected hu
          rw [op] at perm; cases perm
      · intro G h fr u hu op
        have selected := calldataWord_shr_of_selector h (by decide +kernel)
        have perm := Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites.residual_entry_spine
          .initializePool fr.code fr.entered.pc fr.entered.stack selected hu
        rw [op] at perm; cases perm
    · intro G absent fr u hu op
      have q := fallback_quiet absent fr u hu; rw [op] at q; cases q
  · have word : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
        Blanc.Lift.UniswapV4.PositionManager.CallSites.modifyLiquiditiesSel :=
      selWord_of_eq hm selModify_eq (by decide) (by decide)
    exact Blanc.Lift.UniswapV4.PositionManager.ModifyStoreFree.modify_noSStore
      frame.code frame.entered.pc frame.entered.stack word

private theorem step_mem_everywhere_headItems (y : Frame.Run.Node) :
    Item.step y.start ∈ everywhere (headItems y) := by
  rcases y with ⟨r, out, run⟩
  cases run <;> simp only [headItems, everywhere, List.mem_cons, true_or]

/-- If no `KECCAK256` runs at or after spine index `k` (`n`), and every node strictly before `k`
has its `headItems` in `L`, then `HashStepsSeen F L` holds. -/
private theorem hashStepsSeen_of_noHash_after {L : List Item} {F n : Frame.Run.Node} {k : Nat}
    (atK : (Frame.Run.spine F.run)[k]? = some n)
    (earlierInL : ∀ j < k, ∀ m, (Frame.Run.spine F.run)[j]? = some m →
      ∀ x ∈ everywhere (headItems m), x ∈ everywhere L)
    (noHashFromN : ∀ y ∈ Frame.Run.spine n.run, hashedAt? (bare y) = none) :
    HashStepsSeen F L := by
  intro y yMem hb
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp yMem
  by_cases hlt : j < k
  · exact earlierInL j hlt y hj _ (step_mem_everywhere_headItems y)
  · have hge : k ≤ j := Nat.le_of_not_lt hlt
    have drop := Blanc.Chain.spine_drop F.run k n atK
    have yInN : y ∈ Frame.Run.spine n.run := by
      have eq : (Frame.Run.spine n.run)[j - k]? = some y := by
        rw [drop, List.getElem?_drop, Nat.add_sub_of_le hge]
        exact hj
      exact List.mem_of_getElem? eq
    have bad := noHashFromN y yInN
    simp only [bad, Option.isSome_none, Bool.false_eq_true] at hb

private theorem infoSlot_eq' (t : U256) : tokenSlot t Posm.infoBase = hashSlot (pairPre t 9) 0 := by
  unfold tokenSlot
  rw [Posm.tokenPre_eq]
  rfl

private theorem subSlot_eq' (t : U256) : tokenSlot t Posm.subscriberBase = hashSlot (pairPre t 7) 0 := by
  unfold tokenSlot
  rw [Posm.tokenPre_eq]
  rfl

private theorem infoSlot_toU256' (t : U256) : (tokenSlot t Posm.infoBase).toU256 = keccakTwoWords t 9 := by
  rw [infoSlot_eq', pairPre_zero]
  exact U256.toNat_inj _ _ (U256.toNat_toU256_of_lt (U256.toNat_lt _))

private theorem subSlot_toU256' (t : U256) : (tokenSlot t Posm.subscriberBase).toU256 = keccakTwoWords t 7 := by
  rw [subSlot_eq', pairPre_zero]
  exact U256.toNat_inj _ _ (U256.toNat_toU256_of_lt (U256.toNat_lt _))

/-! ## 4. Per-row open-ancestor lemmas -/

private theorem open_rowB2a_false {F n : Frame.Run.Node} {s : Spawn}
    (ha : entrySelector F ∈ rowB2a) (frame : PosmFrame F)
    (nMem : n ∈ Frame.Run.spine F.run) (sp : nodeSpawn n = some s) : False := by
  have free : Blanc.Lift.UniswapV4.PositionManager.ApprovalSites.callAndTransientFree
      (n.start.context.code.getOp n.start.pc) = true := by
    simp only [rowB2a, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h
    · exact Blanc.Lift.UniswapV4.PositionManager.ApprovalSites.entry_spine .approve
        frame.code frame.entered.pc frame.entered.stack
        (selWord_of_eq h selApprove_eq (by decide) (by decide)) nMem
    · exact Blanc.Lift.UniswapV4.PositionManager.ApprovalSites.entry_spine .setApprovalForAll
        frame.code frame.entered.pc frame.entered.stack
        (selWord_of_eq h selSetApprovalForAll_eq (by decide) (by decide)) nMem
    · exact Blanc.Lift.UniswapV4.PositionManager.ApprovalSites.entry_spine .revokeNonce
        frame.code frame.entered.pc frame.entered.stack
        (selWord_of_eq h selRevokeNonce_eq (by decide) (by decide)) nMem
  obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
  rw [hm] at free; cases free

private theorem open_rowB2b_false {F n : Frame.Run.Node} {spawnOp : NextOp}
    (hb : entrySelector F ∈ rowB2b) (frame : PosmFrame F)
    (nMem : n ∈ Frame.Run.spine F.run)
    (hopSpawn : n.start.context.code.getOp n.start.pc = some (.next spawnOp))
    (hNonStatic : isNonStaticMsg spawnOp = true) : False := by
  have allow : Blanc.Lift.UniswapV4.PositionManager.PermitSites.allowed n.start.pc
      (n.start.context.code.getOp n.start.pc) = true := by
    simp only [rowB2b, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with h | h
    · exact Blanc.Lift.UniswapV4.PositionManager.PermitSites.permit_spine .permit
        frame.code frame.entered.pc frame.entered.stack
        (selWord_of_eq h selPermit_eq (by decide) (by decide)) nMem
    · exact Blanc.Lift.UniswapV4.PositionManager.PermitSites.permit_spine .permitForAll
        frame.code frame.entered.pc frame.entered.stack
        (selWord_of_eq h selPermitForAll_eq (by decide) (by decide)) nMem
  rw [hopSpawn] at allow
  cases spawnOp with
  | message m =>
    cases m with
    | staticcall => cases hNonStatic
    | call | callcode | delegatecall | create | create2 => cases allow
  | _ => cases hNonStatic

private theorem open_rowB2c_subOk {hist : History} {read : World} {t : U256} {a : Address}
    {run L : List Item} {F n : Frame.Run.Node} {k : Nat} {spawnOp : NextOp}
    (hyps : SubHyps L t) (posmApart : PosmSlotsApart hist read t a run)
    (inRun : ∀ x ∈ everywhere L, x ∈ everywhere run)
    (triedF : TriedFrame F) (posmStored : F.start.state.world.state.getCode Posm.addr = Posm.code)
    (frame : PosmFrame F) (hc : entrySelector F ∈ rowB2c)
    (atK : (Frame.Run.spine F.run)[k]? = some n)
    (earlierInL : ∀ j < k, ∀ m, (Frame.Run.spine F.run)[j]? = some m →
      ∀ x ∈ everywhere (headItems m), x ∈ everywhere L)
    (hopSpawn : n.start.context.code.getOp n.start.pc = some (.next spawnOp))
    (hNonStatic : isNonStaticMsg spawnOp = true)
    (cur : SubOk t F.start.state.world) : SubOk t n.start.state.world := by
  have nMem : n ∈ Frame.Run.spine F.run := List.mem_of_getElem? atK
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  have posmCoded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0 := by
    change (F.start.state.world.state.getCode Posm.addr).size ≠ 0
    rw [posmStored]; exact Posm.code_size_ne
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have hm : F.start.state.memory.ByteEq Memory.empty := frame.entered.memory ▸ Memory.ByteEq.refl _
  obtain ⟨entry, selWord⟩ : ∃ e : TransferEntry,
      Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = e.selector := by
    simp only [rowB2c, transferSelectors, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h
    · exact ⟨.transferFrom, selWord_of_eq h selTransferFrom_eq (by decide) (by decide)⟩
    · exact ⟨.safeTransferFrom, selWord_of_eq h selSafeTransferFrom_eq (by decide) (by decide)⟩
    · exact ⟨.safeTransferFromData, selWord_of_eq h selSafeTransferFromData_eq (by decide) (by decide)⟩
  have noHashFromN : ∀ y ∈ Frame.Run.spine n.run, hashedAt? (bare y) = none :=
    noHash_after_nonStatic_transfer entry selWord spine frame.entered.stack hm n nMem spawnOp hopSpawn hNonStatic
  have seenF : HashStepsSeen F run := fun y hy hb =>
    inRun _ (hashStepsSeen_of_noHash_after atK earlierInL noHashFromN y hy hb)
  have apart := posmPreApart_subWatched_of_watched (frame.preApart_of_seen posmApart (.inr seenF))
  have steps := Blanc.Lift.UniswapV4.PositionManager.TransferWalk.transfer_frame
    entry frame.noStateGas selWord spine frame.entered.stack hm
  refine subOk_prefix_upto hyps triedF posmStored atK earlierInL
    0 (spine_zero_self _) k atK (Nat.le_refl _) (Nat.zero_le _) (fun j c _ _ cCur => ?_) cur
  refine subOk_step_posm_rule c frame posmCoded (fun st => ?_) cCur
  have align : ∀ {src srcBase dstBase : U256},
      pairPre src srcBase ∈ ownHashes F →
      SStoreKey ⟨c.r, c.out, .next c.stepped c.rest⟩ = keccakTwoWords src srcBase →
      pairPre t dstBase ∈ subWatched t →
      StoreTo F ⟨c.r, c.out, .next c.stepped c.rest⟩ (hashSlot (pairPre t dstBase) 0) →
      src = t ∧ srcBase = dstBase := by
    intro src srcBase dstBase obs key watch store
    have eq := store.2.2; rw [key, ← pairPre_zero] at eq
    exact pairPre_eq (apart.1 _ (List.mem_append_left _ obs) _
      (List.mem_append_right _ watch) 0 zeroOffset 0 zeroOffset eq).1
  rcases (steps _ (List.mem_of_getElem? c.onSpine)).1 st with ⟨k0, seen, key⟩ |
      ⟨g, tok, base, _, _, _, _, seen, key, which⟩
  · refine ⟨fun s => ?_, fun s => ?_⟩
    · rw [infoSlot_eq'] at s
      exact absurd (align seen key List.mem_cons_self s).2 (by decide)
    · rw [subSlot_eq'] at s
      exact absurd (align seen key (List.mem_cons_of_mem _ List.mem_cons_self) s).2 (by decide)
  · rcases which with rfl | rfl | ⟨rfl, low0⟩ | ⟨rfl, val⟩
    · refine ⟨fun s => ?_, fun s => ?_⟩
      · rw [infoSlot_eq'] at s
        exact absurd (align seen key List.mem_cons_self s).2 (by decide)
      · rw [subSlot_eq'] at s
        exact absurd (align seen key (List.mem_cons_of_mem _ List.mem_cons_self) s).2 (by decide)
    · refine ⟨fun s => ?_, fun s => ?_⟩
      · rw [infoSlot_eq'] at s
        exact absurd (align seen key List.mem_cons_self s).2 (by decide)
      · rw [subSlot_eq'] at s
        exact absurd (align seen key (List.mem_cons_of_mem _ List.mem_cons_self) s).2 (by decide)
    · refine ⟨fun s => ?_, fun s => ?_⟩
      · rw [infoSlot_eq'] at s
        exact absurd (align seen key List.mem_cons_self s).2 (by decide)
      · rw [subSlot_eq'] at s
        obtain ⟨rfl, -⟩ := align seen key (List.mem_cons_of_mem _ List.mem_cons_self) s
        rw [hasSubscriber_iff_mod]
        unfold sload
        rw [infoSlot_toU256']
        rw [recipient] at low0
        exact low0
    · refine ⟨fun _ => ?_, fun s => ?_⟩
      · rw [val]
        exact Blanc.Lift.UniswapV4.PositionManager.TransferWalk.and_highBytes_mod _
      · rw [subSlot_eq'] at s
        exact absurd (align seen key (List.mem_cons_of_mem _ List.mem_cons_self) s).2 (by decide)

private theorem open_subscribe_subOk {hist : History} {read : World} {t : U256} {a : Address}
    {run L : List Item} {F n C : Frame.Run.Node} {k : Nat} {spawnOp : NextOp} {f : Frame} {s : Spawn}
    (hyps : SubHyps L t) (posmApart : PosmSlotsApart hist read t a run)
    (inRun : ∀ x ∈ everywhere L, x ∈ everywhere run)
    (triedF : TriedFrame F) (posmStored : F.start.state.world.state.getCode Posm.addr = Posm.code)
    (frame : PosmFrame F) (hsub : entrySelector F = selSubscribe)
    (atK : (Frame.Run.spine F.run)[k]? = some n)
    (earlierInL : ∀ j < k, ∀ m, (Frame.Run.spine F.run)[j]? = some m →
      ∀ x ∈ everywhere (headItems m), x ∈ everywhere L)
    (nStepInL : Item.step n.start ∈ everywhere L)
    (he : enter f = .run C.start) (sp : nodeSpawn n = some s) (hchild : s.child = f)
    (cNS : C.start.context.isStatic = false)
    (hopSpawn : n.start.context.code.getOp n.start.pc = some (.next spawnOp))
    (hNonStatic : isNonStaticMsg spawnOp = true)
    (cur : SubOk t F.start.state.world) : SubOk t n.start.state.world := by
  have nMem : n ∈ Frame.Run.spine F.run := List.mem_of_getElem? atK
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  have posmCoded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0 := by
    change (F.start.state.world.state.getCode Posm.addr).size ≠ 0
    rw [posmStored]; exact Posm.code_size_ne
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have hm : F.start.state.memory.ByteEq Memory.empty := frame.entered.memory ▸ Memory.ByteEq.refl _
  have noHashFromN := noHash_after_nonStatic_subscribe .subscribe
    (selWord_of_eq hsub selSubscribe_eq (by decide) (by decide))
    spine frame.entered.stack hm n nMem spawnOp hopSpawn hNonStatic
  have seenF : HashStepsSeen F run := fun y hy hb =>
    inRun _ (hashStepsSeen_of_noHash_after atK earlierInL noHashFromN y hy hb)
  have apart := posmPreApart_subWatched_of_watched (frame.preApart_of_seen posmApart (.inr seenF))
  rcases posm_subscribe_pair hsub frame with noSt |
    ⟨tok, sub, w1, -, -, w1In, seen9, seen7, preW1, storesW1, zeroReverts, nzCase⟩
  · refine subOk_prefix_upto hyps triedF posmStored atK earlierInL
      0 (spine_zero_self _) k atK (Nat.le_refl _) (Nat.zero_le _) (fun j c _ _ cCur => ?_) cur
    exact subOk_step_other_posm c frame posmCoded
      (fun st => noSt _ (List.mem_of_getElem? c.onSpine) st.2.1)
      (fun st => noSt _ (List.mem_of_getElem? c.onSpine) st.2.1) cCur
  · have nInW1 : n ∈ Frame.Run.spine w1.run := by
      by_contra notW1
      have isSt := (preW1 n nMem notW1).2 _ sp
      rw [hchild] at isSt
      have cSt : C.start.context.isStatic = true := by
        rw [Frame.enter_run_context he]; exact isSt
      rw [cSt] at cNS; cases cNS
    obtain ⟨w1Idx, hw1Idx⟩ := List.mem_iff_getElem?.mp w1In
    have w1LeK : w1Idx ≤ k := by
      have len1 := (spine_suffix_of_mem nInW1).length_le
      have dW1 := congrArg List.length (Blanc.Chain.spine_drop F.run w1Idx w1 hw1Idx)
      have dN := congrArg List.length (Blanc.Chain.spine_drop F.run k n atK)
      simp only [List.length_drop] at dW1 dN
      have hltK := (List.getElem?_eq_some_iff.mp atK).1
      have hltW := (List.getElem?_eq_some_iff.mp hw1Idx).1
      omega
    have atW1 : SubOk t w1.start.state.world :=
      subOk_prefix_upto hyps triedF posmStored atK earlierInL
        0 (spine_zero_self _) w1Idx hw1Idx w1LeK (Nat.zero_le _) (fun j c _ jLt cCur => by
          have notW1 : (⟨c.r, c.out, .next c.stepped c.rest⟩ : Frame.Run.Node) ∉ Frame.Run.spine w1.run := by
            intro mem
            have len1 := (spine_suffix_of_mem mem).length_le
            have dW1 := congrArg List.length (Blanc.Chain.spine_drop F.run w1Idx w1 hw1Idx)
            have dJ := congrArg List.length (Blanc.Chain.spine_drop F.run j _ c.onSpine)
            simp only [List.length_drop] at dW1 dJ
            rw [dW1, dJ] at len1
            have hltW := (List.getElem?_eq_some_iff.mp hw1Idx).1
            have hltJ := (List.getElem?_eq_some_iff.mp c.onSpine).1
            omega
          exact subOk_step_other_posm c frame posmCoded
            (fun st => (preW1 _ (List.mem_of_getElem? c.onSpine) notW1).1 st.2.1)
            (fun st => (preW1 _ (List.mem_of_getElem? c.onSpine) notW1).1 st.2.1) cCur) cur
    by_cases hsz : sub.toAddress = 0
    · have w1StepInL : Item.step w1.start ∈ everywhere L := by
        rcases Nat.eq_or_lt_of_le w1LeK with rfl | w1LtK
        · rw [atK] at hw1Idx; cases Option.some.inj hw1Idx; exact nStepInL
        · exact earlierInL w1Idx w1LtK w1 hw1Idx _ (step_mem_everywhere_headItems w1)
      have runsW1 : Lp.RunsPosm w1.start.context := by
        have ctxW1 := spine_context F.run w1 w1In
        exact ⟨by rw [ctxW1]; exact recipient, by rw [ctxW1]; exact frame.code⟩
      have noCode0 := hyps.zeroCodeless w1.start w1StepInL runsW1
      have bad := (zeroReverts hsz noCode0 n nInW1).1
      rw [sp] at bad; cases bad
    · rcases nzCase hsz with noSp | ⟨nx2, nx2In, preNx2, subAtNx2, noStNx2⟩
      · have bad := (noSp n nInW1).1
        rw [sp] at bad; cases bad
      · have nInNx2 : n ∈ Frame.Run.spine nx2.run := by
          by_contra notNx2
          have bad := (preNx2 n nInW1 notNx2).1
          rw [sp] at bad; cases bad
        have nx2InF : nx2 ∈ Frame.Run.spine F.run := spine_mem_spine_trans w1In nx2In
        obtain ⟨nx2Idx, hnx2Idx⟩ := List.mem_iff_getElem?.mp nx2InF
        have w1LeNx2 : w1Idx ≤ nx2Idx := by
          have len1 := (spine_suffix_of_mem nx2In).length_le
          have dW1 := congrArg List.length (Blanc.Chain.spine_drop F.run w1Idx w1 hw1Idx)
          have dN2 := congrArg List.length (Blanc.Chain.spine_drop F.run nx2Idx nx2 hnx2Idx)
          simp only [List.length_drop] at dW1 dN2
          have hltW := (List.getElem?_eq_some_iff.mp hw1Idx).1
          have hltN2 := (List.getElem?_eq_some_iff.mp hnx2Idx).1
          omega
        have nx2LeK : nx2Idx ≤ k := by
          have len1 := (spine_suffix_of_mem nInNx2).length_le
          have dN2 := congrArg List.length (Blanc.Chain.spine_drop F.run nx2Idx nx2 hnx2Idx)
          have dK := congrArg List.length (Blanc.Chain.spine_drop F.run k n atK)
          simp only [List.length_drop] at dN2 dK
          have hltK := (List.getElem?_eq_some_iff.mp atK).1
          have hltN2 := (List.getElem?_eq_some_iff.mp hnx2Idx).1
          omega
        have atNx2 : SubOk t nx2.start.state.world := by
          by_cases htok : tok = t
          · subst htok
            intro _
            unfold Lp.subscriber sload
            rw [show (hashSlot (Posm.tokenPre tok Posm.subscriberBase) 0).toU256 = keccakTwoWords tok 7
              from subSlot_toU256' tok, wordAddr_of_toNat, ← recipient]
            rw [subAtNx2]; exact hsz
          · refine subOk_prefix_upto hyps triedF posmStored atK earlierInL
              w1Idx hw1Idx nx2Idx hnx2Idx nx2LeK w1LeNx2 (fun j c w1LeJ _ cCur => ?_) atW1
            have cInW1 : (⟨c.r, c.out, .next c.stepped c.rest⟩ : Frame.Run.Node) ∈ Frame.Run.spine w1.run := by
              have drop := Blanc.Chain.spine_drop F.run w1Idx w1 hw1Idx
              have eq : (Frame.Run.spine w1.run)[j - w1Idx]? = some ⟨c.r, c.out, .next c.stepped c.rest⟩ := by
                rw [drop, List.getElem?_drop, Nat.add_sub_of_le w1LeJ]; exact c.onSpine
              exact List.mem_of_getElem? eq
            have notEq : ∀ base : U256, pairPre t base ∈ subWatched t →
                ¬ StoreTo F ⟨c.r, c.out, .next c.stepped c.rest⟩ (hashSlot (pairPre t base) 0) := by
              intro base hbase st
              rcases storesW1 _ cInW1 st.2.1 with h9 | h7
              · have eq := st.2.2
                rw [h9, ← pairPre_zero] at eq
                exact htok (pairPre_eq (apart.1 _ (List.mem_append_left _ seen9) _
                  (List.mem_append_right _ hbase) 0 zeroOffset 0 zeroOffset eq).1).1
              · have eq := st.2.2
                rw [h7, ← pairPre_zero] at eq
                exact htok (pairPre_eq (apart.1 _ (List.mem_append_left _ seen7) _
                  (List.mem_append_right _ hbase) 0 zeroOffset 0 zeroOffset eq).1).1
            exact subOk_step_other_posm c frame posmCoded
              (fun st => notEq 9 List.mem_cons_self (by rw [infoSlot_eq'] at st; exact st))
              (fun st => notEq 7 (List.mem_cons_of_mem _ List.mem_cons_self)
                (by rw [subSlot_eq'] at st; exact st)) cCur
        refine subOk_prefix_upto hyps triedF posmStored atK earlierInL
          nx2Idx hnx2Idx k atK (Nat.le_refl _) nx2LeK (fun j c nx2LeJ _ cCur => ?_) atNx2
        have cInNx2 : (⟨c.r, c.out, .next c.stepped c.rest⟩ : Frame.Run.Node) ∈ Frame.Run.spine nx2.run := by
          have drop := Blanc.Chain.spine_drop F.run nx2Idx nx2 hnx2Idx
          have eq : (Frame.Run.spine nx2.run)[j - nx2Idx]? = some ⟨c.r, c.out, .next c.stepped c.rest⟩ := by
            rw [drop, List.getElem?_drop, Nat.add_sub_of_le nx2LeJ]; exact c.onSpine
          exact List.mem_of_getElem? eq
        exact subOk_step_other_posm c frame posmCoded
          (fun st => noStNx2 _ cInNx2 st.2.1) (fun st => noStNx2 _ cInNx2 st.2.1) cCur

private theorem open_unsubscribe_subOk {hist : History} {read : World} {t : U256} {a : Address}
    {run L : List Item} {F n : Frame.Run.Node} {k : Nat} {spawnOp : NextOp}
    (hyps : SubHyps L t) (posmApart : PosmSlotsApart hist read t a run)
    (inRun : ∀ x ∈ everywhere L, x ∈ everywhere run)
    (triedF : TriedFrame F) (posmStored : F.start.state.world.state.getCode Posm.addr = Posm.code)
    (frame : PosmFrame F) (hunsub : entrySelector F = selUnsubscribe)
    (atK : (Frame.Run.spine F.run)[k]? = some n)
    (earlierInL : ∀ j < k, ∀ m, (Frame.Run.spine F.run)[j]? = some m →
      ∀ x ∈ everywhere (headItems m), x ∈ everywhere L)
    (hopSpawn : n.start.context.code.getOp n.start.pc = some (.next spawnOp))
    (hNonStatic : isNonStaticMsg spawnOp = true)
    (cur : SubOk t F.start.state.world) : SubOk t n.start.state.world := by
  have nMem : n ∈ Frame.Run.spine F.run := List.mem_of_getElem? atK
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  have posmCoded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0 := by
    change (F.start.state.world.state.getCode Posm.addr).size ≠ 0
    rw [posmStored]; exact Posm.code_size_ne
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have hm : F.start.state.memory.ByteEq Memory.empty := frame.entered.memory ▸ Memory.ByteEq.refl _
  have selWord : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      SubscribeEntry.unsubscribe.selector := selWord_of_eq hunsub selUnsubscribe_eq (by decide) (by decide)
  have noHashFromN := noHash_after_nonStatic_subscribe .unsubscribe selWord
    spine frame.entered.stack hm n nMem spawnOp hopSpawn hNonStatic
  have seenF : HashStepsSeen F run := fun y hy hb =>
    inRun _ (hashStepsSeen_of_noHash_after atK earlierInL noHashFromN y hy hb)
  have apart := posmPreApart_subWatched_of_watched (frame.preApart_of_seen posmApart (.inr seenF))
  have unsubWalk := Blanc.Lift.UniswapV4.PositionManager.SubscribePairWalk.unsubscribe_subOk
    selWord spine frame.entered.stack hm
  refine subOk_prefix_upto hyps triedF posmStored atK earlierInL
    0 (spine_zero_self _) k atK (Nat.le_refl _) (Nat.zero_le _) (fun j c _ _ cCur => ?_) cur
  refine subOk_step_posm_rule c frame posmCoded (fun st => ?_) cCur
  obtain ⟨tok, -, seen9, seen7, ⟨key9, low0⟩ | ⟨key7, clearI⟩⟩ :=
    unsubWalk _ (List.mem_of_getElem? c.onSpine) st
  · refine ⟨fun _ => low0, fun toS => ?_⟩
    rw [subSlot_eq'] at toS
    have eq := toS.2.2; rw [key9, ← pairPre_zero] at eq
    have eqB := (pairPre_eq (apart.1 _ (List.mem_append_left _ seen9) _
      (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) 0 zeroOffset 0 zeroOffset eq).1).2
    exact absurd eqB (by decide)
  · refine ⟨fun toI => ?_, fun toS => ?_⟩
    · rw [infoSlot_eq'] at toI
      have eq := toI.2.2; rw [key7, ← pairPre_zero] at eq
      have eqB := (pairPre_eq (apart.1 _ (List.mem_append_left _ seen7) _
        (List.mem_append_right _ List.mem_cons_self) 0 zeroOffset 0 zeroOffset eq).1).2
      exact absurd eqB (by decide)
    · rw [subSlot_eq'] at toS
      have eq := toS.2.2; rw [key7, ← pairPre_zero] at eq
      have eqTok := (pairPre_eq (apart.1 _ (List.mem_append_left _ seen7) _
        (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) 0 zeroOffset 0 zeroOffset eq).1).1
      subst eqTok
      rw [hasSubscriber_iff_mod]
      unfold sload
      rw [infoSlot_toU256', ← recipient]
      exact clearI

private theorem open_callback_false {F n : Frame.Run.Node} {s : Spawn}
    (hCb : entrySelector F = selCallbackEntry) (frame : PosmFrame F) (sized : FrameSized F)
    (nMem : n ∈ Frame.Run.spine F.run) (sp : nodeSpawn n = some s)
    (callerNe : F.start.context.caller ≠ manager) : False := by
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have word : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Bytes.toU256 [0x91, 0xdd, 0x73, 0x46] := selWord_of_eq hCb selCallbackEntry_eq (by decide) (by decide)
  have long := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x91, 0xdd, 0x73, 0x46]) rfl (by decide) (hCb.trans selCallbackEntry_eq)
  have fromMgr := callback_spawn_fromManager word long sized.1 spine rfl frame.code
    frame.entered.stack n nMem _ sp
  rw [poolManager_eq_manager] at fromMgr
  exact callerNe fromMgr

/-! ## 5. Main `FrameWalk` preservation theorem -/

private theorem subOk_frameWalk {hist : History} {read : World} {t : U256} {a : Address}
    {run L : List Item} {F G : Frame.Run.Node} {before : List Item}
    (hyps : SubHyps L t)
    (posmApart : PosmSlotsApart hist read t a run)
    (inRun : ∀ x ∈ everywhere L, x ∈ everywhere run)
    (noZeroStep : NoStepFromZero L)
    (fw : FrameWalk manager F before G)
    (inL : ∀ x ∈ everywhere before, x ∈ everywhere L)
    (facts : WalkFacts F)
    (callerNe : F.start.context.caller ≠ manager)
    (gNS : G.start.context.isStatic = false)
    (noReqG : Lp.NoRequest G.start.state.world)
    (cur : SubOk t F.start.state.world) :
    SubOk t G.start.state.world := by
  induction fw with
  | here _ => exact cur
  | @step_enter F n C G pre post k atK other enters earlier rest ih =>
    obtain ⟨f, p, pc, s, hs, he, sp, hchild⟩ := enteredNode_spawn enters
    have nMem : n ∈ Frame.Run.spine F.run := List.mem_of_getElem? atK
    have earlierInL : ∀ j < k, ∀ m, (Frame.Run.spine F.run)[j]? = some m →
        ∀ x ∈ everywhere (headItems m), x ∈ everywhere L := fun j hj m atJ x hx =>
      inL x (mem_everywhere_append.mpr (.inl (mem_everywhere_append.mpr (.inl (earlier j hj m atJ x hx)))))
    have nStepInL : Item.step n.start ∈ everywhere L :=
      inL _ (mem_everywhere_append.mpr (.inl (mem_everywhere_append.mpr (.inr (mem_everywhere List.mem_cons_self)))))
    have postInL : ∀ x ∈ everywhere post, x ∈ everywhere L := fun x hx =>
      inL x (mem_everywhere_append.mpr (.inr hx))
    have factsC := walkFacts_child C.run facts nMem hs he
    have nCtx : n.start.context = F.start.context := spine_context F.run n nMem
    have hn : n.start.context.block.rules.stateGas = none := by rw [nCtx]; exact facts.2.noStateGas
    have callerNeC : C.start.context.caller ≠ manager := by
      rcases (spawn_enter_static_and_caller hn hs he).2.2 with h | h
      · rw [h]; exact other
      · rw [h, nCtx]; exact callerNe
    obtain ⟨cNS, spawnOp, hopSpawn, hNonStatic⟩ := frameWalk_step_nonStatic facts nMem enters rest gNS
    have posmStored : F.start.state.world.state.getCode Posm.addr = Posm.code := facts.2.stored
    have posmExec : F.start.context.recipient = Posm.addr → F.start.context.code = Posm.code :=
      facts.2.executes
    have posmCodedAt : ∀ w ∈ Frame.Run.spine F.run, (w.start.state.world.state.get Posm.addr).code.size ≠ 0 := by
      intro w hw
      change (w.start.state.world.state.getCode Posm.addr).size ≠ 0
      rw [(spine_keep_code F.run Posm.code_size_ne posmStored).1 w hw]
      exact Posm.code_size_ne
    have atN : SubOk t n.start.state.world := by
      by_cases recipient : F.start.context.recipient = Posm.addr
      · have frame : PosmFrame F :=
          ⟨beq_iff_eq.mpr recipient, posmExec recipient, facts.1.facts.entered, facts.1.facts.noStateGas⟩
        have sized : FrameSized F := facts.1.facts.frameSized_core
        by_cases ha : entrySelector F ∈ rowB2a
        · exact (open_rowB2a_false ha frame nMem sp).elim
        by_cases hb : entrySelector F ∈ rowB2b
        · exact (open_rowB2b_false hb frame nMem hopSpawn hNonStatic).elim
        by_cases hc : entrySelector F ∈ rowB2c
        · exact open_rowB2c_subOk hyps posmApart inRun facts.1 posmStored frame hc atK earlierInL
            hopSpawn hNonStatic cur
        by_cases hd : entrySelector F ∈ rowB2d
        · simp only [rowB2d, List.mem_cons, List.not_mem_nil, or_false] at hd
          rcases hd with hsub | hunsub
          · exact open_subscribe_subOk hyps posmApart inRun facts.1 posmStored frame hsub atK earlierInL
              nStepInL he sp hchild cNS hopSpawn hNonStatic cur
          · exact open_unsubscribe_subOk hyps posmApart inRun facts.1 posmStored frame hunsub atK earlierInL
              hopSpawn hNonStatic cur
        by_cases hef : entrySelector F ∈ rowB2ef
        · simp only [rowB2ef, List.mem_cons, List.not_mem_nil, or_false] at hef
          rcases hef with hMod | hWithout | hCb
          · have noSt := posm_quiet_rows_noSStore frame (.inr (.inr hMod))
            refine subOk_prefix_upto hyps facts.1 posmStored atK earlierInL
              0 (spine_zero_self _) k atK (Nat.le_refl _) (Nat.zero_le _) (fun j c _ _ cCur => ?_) cur
            exact subOk_step_other_posm c frame (posmCodedAt F (spine_self_mem F))
              (fun st => noSt _ (List.mem_of_getElem? c.onSpine) st.2.1)
              (fun st => noSt _ (List.mem_of_getElem? c.onSpine) st.2.1) cCur
          · obtain ⟨runsF, scopeF⟩ := selfScope_of_walkFacts facts
            have kept := lockKept_of_callsRestoreBy scopeF.posmCodedStart
              (scope_lock posmFrameRules runsF F scopeF).2.1
            have lockedN : locker (nodeWorldN n) = senderOf F :=
              withoutUnlock_heldCalls hWithout frame sized kept n _ nMem sp
            have runsN : Lp.RunsPosm n.start.context :=
              ⟨by rw [nCtx]; exact recipient, by rw [nCtx]; exact frame.code⟩
            have senderNZ : senderOf F ≠ 0 := by
              have hnz := noZeroStep n.start nStepInL runsN
              rw [nCtx] at hnz
              exact hnz
            have lockedC : locker (nodeWorldN C) = senderOf F := by
              unfold locker nodeWorldN
              rw [(spawn_entry_words hs he (scopeF.posmCoded nMem)).2.1]
              exact lockedN
            have nzG := frameWalk_locker_ne_zero rest factsC (by rw [lockedC]; exact senderNZ)
            have zeroG : locker (nodeWorldN G) = 0 := by
              unfold locker wordAddr nodeWorldN
              rw [noReqG]
              rfl
            exact absurd zeroG nzG
          · exact (open_callback_false hCb frame sized nMem sp callerNe).elim
        · have noSt : ∀ w ∈ Frame.Run.spine F.run, ¬ IsSStoreNode w := by
            by_cases hh : entrySelector F ∈ rowB2h
            · exact posm_quiet_rows_noSStore frame (.inl hh)
            · exact posm_quiet_rows_noSStore frame (.inr (.inl ⟨ha, hb, hc, hd, hef, hh⟩))
          refine subOk_prefix_upto hyps facts.1 posmStored atK earlierInL
            0 (spine_zero_self _) k atK (Nat.le_refl _) (Nat.zero_le _) (fun j c _ _ cCur => ?_) cur
          exact subOk_step_other_posm c frame (posmCodedAt F (spine_self_mem F))
            (fun st => noSt _ (List.mem_of_getElem? c.onSpine) st.2.1)
            (fun st => noSt _ (List.mem_of_getElem? c.onSpine) st.2.1) cCur
      · refine subOk_prefix_upto hyps facts.1 posmStored atK earlierInL
          0 (spine_zero_self _) k atK (Nat.le_refl _) (Nat.zero_le _) (fun j c _ _ cCur => ?_) cur
        have cMem : (⟨c.r, c.out, .next c.stepped c.rest⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run :=
          List.mem_of_getElem? c.onSpine
        have ctx : c.r.context = F.start.context := spine_context F.run _ cMem
        exact cCur.of_posm (c.sload_other (posmCodedAt _ cMem) (by rw [ctx]; exact recipient))
    have atC : SubOk t C.start.state.world :=
      atN.of_posm (spawn_entry_words hs he (posmCodedAt n nMem)).1
    exact ih postInL factsC callerNeC gNS noReqG atC

/-! ## 6. Transaction root caller is never `manager` -/

private theorem root_caller_ne_manager {hist : History} {freshAt posmFreshAt : Nat}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution}
    (forks : UnderManagerForks hist) (placed : ContractsInPlace hist freshAt posmFreshAt)
    (admits : AdmittedNext landing tx admitted) (isRun : IsRunAs landing tx admitted execution) :
    (rootNode execution).start.context.caller ≠ manager := by
  have mgrCode : landing.state.getCode manager = managerCode :=
    (landing_rootCode forks placed.1 landing).1
  obtain ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩ := isRun
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  obtain ⟨-, block, -, -⟩ := transaction_prepare_start hp
  obtain ⟨hcaller0, -, -, -⟩ := transaction_prepare_etherCuts hp
  obtain ⟨k1, -⟩ := topLevel_prepare_designator (by rw [block]; exact noGas) framed
  obtain ⟨running, he, rfl⟩ := Frame.topLevelExecution?_eq_some entry
  have hcaller : running.context.caller = admitted.sender := by
    rw [(Frame.enterWith_run he).2.1, k1, hcaller0]
  change running.context.caller ≠ manager
  rw [hcaller]
  exact sender_ne_of_code managerCode_size_gt_designator mgrCode (transaction_admitted_sender_code admits)

/-! ## 7. Exported Upgrade A theorem for calls (`v4_withdraws_in_call_headline` & `ALMProxy`) -/

/-- **Upgrade A (call headline): `SubscriberSetAt` proved from chain history and open-ancestor
analysis**, discharging `ReadyAt`'s `SubscriberSetAt` premise given a `ReachedOutside manager`
walk to the call's frame `G`. -/
theorem subscriber_set_at_call {hist : History}
    {freshAt posmFreshAt : Nat} {held : Holding}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {c : CallTried} {G : Frame.Run.Node}
    (forks : UnderManagerForks hist) (placed : ContractsInPlace hist freshAt posmFreshAt)
    (order : freshAt ≤ posmFreshAt)
    (triedIn : TriedInNext landing tx admitted execution c)
    (reached : ReachedOutside manager (rootNode execution) c.before G)
    (gPC : G.start.pc = 0)
    (gCode : G.start.context.code = Posm.code)
    (gNS : G.start.context.isStatic = false)
    (startW : c.made.call.start = G.start.state.world)
    (heldAs : HeldAs c.made.call.start.state held)
    (noReq : Lp.NoRequest c.made.call.start)
    (apart : WithdrawalSlotsApart hist c.made.call.start held.t (sentBy c.made.call) (callHashed landing c))
    (zcHist : ∀ blk ∈ hist.runs.drop (posmFreshAt + 1), ZeroCodelessIn (blockDid blk))
    (zcLanding : ZeroCodelessIn (didSoFar landing))
    (zcBefore : ZeroCodelessIn c.before)
    (noZeroBefore : NoStepFromZero c.before) :
    SubscriberSetAt c.made.call.start.state held := by
  intro sub
  have runsAll := posmCodeRunsIn_callHashed posmDelegatesToSelf forks placed triedIn
  have runsLanding : PosmCodeRunsIn (didSoFar landing) := fun m i a hm =>
    runsAll m i a (mem_everywhere_append.mpr (.inl (mem_everywhere_append.mpr (.inl hm))))
  have runsBefore : PosmCodeRunsIn c.before := fun m i a hm =>
    runsAll m i a (mem_everywhere_append.mpr (.inl (mem_everywhere_append.mpr (.inr hm))))
  have inRunLanding : ∀ x ∈ everywhere (didSoFar landing), x ∈ everywhere (callHashed landing c) :=
    fun x hx => mem_everywhere_append.mpr (.inl (mem_everywhere_append.mpr (.inl hx)))
  have inRunBefore : ∀ x ∈ everywhere c.before, x ∈ everywhere (callHashed landing c) :=
    fun x hx => mem_everywhere_append.mpr (.inl (mem_everywhere_append.mpr (.inr hx)))
  obtain ⟨-, -, subRoot⟩ := subOk_landing (read := c.made.call.start) forks placed order
    triedIn.2.1 runsLanding apart.1 apart.2 inRunLanding zcHist zcLanding
  have heldRoot := execution_posmHeld triedIn.1 (posmLanding_rootCode forks placed.2 landing).1 triedIn.2.1
  have factsRoot := execution_rootFacts forks placed.1 triedIn.1 triedIn.2.1
  have rootWalkFacts : WalkFacts (rootNode execution) :=
    ⟨⟨factsRoot, heldRoot.stored⟩, heldRoot⟩
  have gNoReq : Lp.NoRequest G.start.state.world := by rw [← startW]; exact noReq
  have fw := frameWalk_of_reachedOutside_posm reached factsRoot.entered.pc gPC gCode
  have hypsBefore : SubHyps c.before held.t := by
    refine ⟨runsBefore, ?_, ?_, zcBefore⟩
    · intro F listed frame _ _
      have hashed : ∀ b ∈ frameHashes F,
          b ∈ (hist.runs.flatMap fun r => hashedBy manager (blockDid r)) ++
            hashedBy manager (callHashed landing c) := by
        intro b member
        obtain ⟨node, inSpine, hashedAt⟩ := List.mem_filterMap.mp member
        apply List.mem_append_right
        refine List.mem_filterMap.mpr ⟨Item.step node.start,
          inRunBefore _ (listed _ (mem_everywhere (spine_step_mem_did F.run node inSpine))), ?_⟩
        have ctx := spine_context F.run node inSpine
        have runsM : RunsAs manager node.start.context = true := by
          unfold RunsAs; rw [ctx]; exact frame.runsAs
        change (if RunsAs manager node.start.context = true then hashInput? node.start else none) = some b
        simp only [runsM, ite_true]
        exact hashedAt
      have hMgr := apart.1
      unfold ManagerSlotsApart ManagerSlotsApartState managerPositionWords AccountSlotsApart at hMgr
      apply hashSlotsApart_of_spacing hMgr.1 hMgr.2
      intro b member
      rcases List.mem_append.mp member with own | const
      · exact List.mem_append_left _ (hashed b own)
      · exact List.mem_append_right _ (List.mem_append_right _ const)
    · intro F listed frame
      exact posmPreApart_subWatched_of_watched
        (frame.preApart_of_seen apart.2 (.inr (hashStepsSeen_of_listed listed inRunBefore)))
  have subG : SubOk held.t G.start.state.world :=
    subOk_frameWalk hypsBefore apart.2 inRunBefore noZeroBefore fw (fun _ h => h)
      rootWalkFacts (root_caller_ne_manager forks placed triedIn.1 triedIn.2.1) gNS gNoReq subRoot
  have subStart : SubOk held.t c.made.call.start := by
    rw [startW]
    exact subG
  have has : Lp.hasSubscriber c.made.call.start held.t = true := heldAs.2.2.2.2.trans sub
  exact subStart has

end Blanc.V4.Proof
