import Blanc.Composition.Uniswap.V4.Proof.AsAskedReach
import Blanc.Composition.Uniswap.V4.Proof.LiquidityCallRequest
import Blanc.Composition.Uniswap.V4.Proof.IsolationUntouched
import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanCarry
import Blanc.Composition.Uniswap.V4.Proof.IntegrityHandlerRules
import Blanc.Uniswap.V4.Proof.OwedStatic

/-!
# The shared spine of the addition and removal statements

Goal `blanc-uniswap-line-v1`, the spine both assemblies call (`request_spine`): from either
statement's premises and the kept request call, the action frame, its one liquidity call `c`, and
`liquidityCallsIn` of the request equal to `[c]` (the H6 `ownCalls` piece).

1. **Node by node.** `ownLiq N`, what `liquidityCallsIn` reads of a frame `N`, is the concatenation
   over `N`'s spine of what each node contributes (`ownLiq_eq_spine`); a frame's spine has no
   repeated node (`spine_nodup`), so a frame in which one node alone contributes reads that node's
   contribution (`ownLiq_of_single`).
2. **Quiet frames.** Below the untouched carry's frames (`QuietFrm`) no call, whether or not it ran
   code, is a `modifyLiquidity` of the position manager (`quiet_noLiq`).
3. **The action frame** (`modifyLiquiditiesWithoutUnlock`, or `unlockCallback` called back) calls out
   as the position manager and sends no `unlock`, so every kept call it makes is quiet; with its
   `modifyLiquidity` spawns all one node (`request_modifyOnce`) it reads that call alone
   (`action_ownLiq`).
4. **The hops.** A `modifyLiquidities` frame and the manager's `unlock` frame each have one spawning
   node (`modify_onlySpawn`, from `ModifyCallHead.modifyFrameOnce`; `unlock_onlySpawn`, from
   `manager_unlock_callback`), so each reads what its one child reads (`liqHere_hop`).
5. **The spine** (`request_spine`), with the liquidity round's walk fact `LiquidityRoundCalls` (that a
   finished action frame does make its `modifyLiquidity` call, successfully) as a named antecedent.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

open Classical in
/-- **The position manager's `modifyLiquidity` calls among a list of calls.** -/
noncomputable def liqFilter (cs : List CallMade) : List CallMade :=
  cs.filter fun c => decide (ByPosmToManager selModifyLiquidity c.call)

/-- What `ownCalls` lists at one spine node: the node's own call, if it is one, with what its
child's own code did when the callee is one of the two contracts. -/
noncomputable def ownHead (n : Frame.Run.Node) : List Item :=
  ownCalls ((did n.run).take
    (match n.head with
     | .callDone .. | .callRan .. => 2
     | _ => 1))

/-- `ownCalls` of a list's concatenation. -/
theorem ownCalls_cat (left right : List Item) :
    ownCalls (left ++ right) = ownCalls left ++ ownCalls right := by
  induction left with
  | nil => simp only [List.nil_append, ownCalls]
  | cons item rest ih =>
    cases item with
    | step b => simp only [List.cons_append, ownCalls, ih]
    | call c i a => simp only [List.cons_append, ownCalls, ih, List.cons_append, List.append_assoc]

/-- **`ownCalls` of what a frame did is the concatenation of what its spine nodes list.** -/
theorem ownCalls_did_eq_spine {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) :
    ownCalls (did t) = (Frame.Run.spine t).flatMap ownHead := by
  suffices aux : ∀ {r e} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (exited : e = .exit out), ownCalls (did t) = (Frame.Run.spine (exited ▸ t)).flatMap ownHead
    from aux t out rfl
  intro r e t
  induction t with
  | stop => intro out exited; cases exited
  | halt stepped | callDoneEnd stepped entered returned | callRanEnd stepped entered child returned ihChild =>
    intro out exited
    cases exited
    simp only [Frame.Run.spine, List.flatMap_cons, List.flatMap_nil, List.append_nil, ownHead,
      Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero]
  | next stepped rest ih =>
    intro out exited
    cases exited
    simp only [Frame.Run.spine, List.flatMap_cons, ownHead, Frame.Run.Node.head, did,
      List.take_succ_cons, List.take_zero, ownCalls]
    exact ih out rfl
  | callDone stepped entered returned rest ih =>
    intro out exited
    cases exited
    simp only [Frame.Run.spine, List.flatMap_cons, ownHead, Frame.Run.Node.head, did,
      List.take_succ_cons, List.take_zero, ownCalls, List.append_nil, List.cons_append]
    rw [← ih out rfl]
  | callRan stepped entered child returned rest ihChild ihRest =>
    intro out exited
    cases exited
    simp only [Frame.Run.spine, List.flatMap_cons, ownHead, Frame.Run.Node.head, did,
      List.take_succ_cons, List.take_zero, ownCalls, List.append_nil, List.cons_append]
    rw [← ihRest out rfl]

/-- **What `liquidityCallsIn` reads of a frame**. -/
noncomputable def ownLiq (N : Frame.Run.Node) : List CallMade := liqFilter (callsAmong (ownCalls (did N.run)))

/-- What one spine node contributes to `ownLiq`. -/
noncomputable def liqHere (n : Frame.Run.Node) : List CallMade := liqFilter (callsAmong (ownHead n))

theorem callsAmong_flatMap {α : Type} (l : List α) (g : α → List Item) :
    callsAmong (l.flatMap g) = l.flatMap fun a => callsAmong (g a) := by
  unfold callsAmong
  exact List.filterMap_flatMap

theorem liqFilter_flatMap {α : Type} (l : List α) (g : α → List CallMade) :
    liqFilter (l.flatMap g) = l.flatMap fun a => liqFilter (g a) := by
  unfold liqFilter
  exact List.filter_flatMap

/-- `ownLiq` node by node. -/
theorem ownLiq_eq_spine (N : Frame.Run.Node) : ownLiq N = (Frame.Run.spine N.run).flatMap liqHere := by
  unfold ownLiq liqHere
  rw [ownCalls_did_eq_spine, callsAmong_flatMap, liqFilter_flatMap]

/-- **A frame's spine has no repeated node.** -/
theorem spine_nodup {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) :
    (Frame.Run.spine t).Nodup := by
  rw [List.nodup_iff_injective_get]
  intro a b h
  apply Fin.ext
  exact spine_index_unique t (List.getElem?_eq_getElem a.2 ▸ congrArg some h)
    (List.getElem?_eq_getElem b.2)

/-- A concatenation over a list without repeats in which every entry but `x` contributes nothing. -/
theorem flatMap_eq_of_others {α β : Type} {l : List α} (nd : l.Nodup) {g : α → List β} {x : α}
    (mem : x ∈ l) (others : ∀ y ∈ l, y ≠ x → g y = []) : l.flatMap g = g x := by
  induction l with
  | nil => cases mem
  | cons y rest ih =>
    rw [List.flatMap_cons]
    obtain ⟨notIn, nd'⟩ := List.nodup_cons.mp nd
    by_cases e : y = x
    · subst e
      rw [List.flatMap_eq_nil_iff.mpr (fun z hz => others z (List.mem_cons_of_mem _ hz)
        (fun h => notIn (h ▸ hz))), List.append_nil]
    · rw [others y List.mem_cons_self e, List.nil_append]
      exact ih nd' ((List.mem_cons.mp mem).resolve_left (Ne.symm e))
        (fun z hz => others z (List.mem_cons_of_mem _ hz))

/-- **`ownLiq` of a frame in which one node alone contributes.** -/
theorem ownLiq_of_single {N x : Frame.Run.Node} (mem : x ∈ Frame.Run.spine N.run)
    (others : ∀ n ∈ Frame.Run.spine N.run, n ≠ x → liqHere n = []) : ownLiq N = liqHere x := by
  rw [ownLiq_eq_spine]
  exact flatMap_eq_of_others (spine_nodup N.run) mem others

open Classical in
/-- What a call that ran code lists. -/
theorem ownHead_ran {N : Frame.Run.Node} {i : Nat} (c : RanAt N i) :
    ownHead c.node = c.item ::
      (if Lp.Ours c.f.message.context then
        ownCalls (if succeeded c.made.result then did c.child else []) else []) := by
  unfold ownHead
  simp only [RanAt.node, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero, RanAt.item,
    RanAt.made, ownCalls, List.append_nil]
  rfl

/-- **The item is no call of the position manager to the manager's `modifyLiquidity`.** -/
def NoLiq : Item → Prop
  | .step _ => True
  | .call made _ _ => ¬ ByPosmToManager selModifyLiquidity made

/-- A list none of whose items, nested ones included, is such a call lists none in `ownCalls`. -/
theorem liqFilter_nil_of_everywhere {items : List Item} (h : ∀ x ∈ everywhere items, NoLiq x) :
    liqFilter (callsAmong (ownCalls items)) = [] := by
  unfold liqFilter
  rw [List.filter_eq_nil_iff]
  intro c mem
  obtain ⟨item, itemMem, found⟩ := List.mem_filterMap.mp mem
  cases item with
  | step _ => cases found
  | call made inside after =>
    cases Option.some.inj found
    have := h _ (mem_everywhere_of_ownCalls items itemMem)
    simpa only [NoLiq, decide_eq_true_eq] using this

/-- The call a node of `N`'s spine makes is the position manager's only if `N` runs it. -/
theorem byPosm_runs {N : Frame.Run.Node} {r : Frame.Running} {made : Call}
    (ctx : r.context = N.start.context) (caller : made.caller = some r.context)
    (h : ByPosmToManager selModifyLiquidity made) : Lp.RunsPosm N.start.context := by
  obtain ⟨⟨c, hc, runs⟩, -, -⟩ := h
  rw [caller] at hc
  cases hc
  exact ctx ▸ runs

open Classical in
/-- **A spine node contributes nothing** if its own call is no `modifyLiquidity` of the position
manager to the manager, and nothing below a kept call of one of the two contracts is. -/
theorem liqHere_nil {N n : Frame.Run.Node} (hn : n ∈ Frame.Run.spine N.run)
    (top : ∀ s, nodeSpawn n = some s → s.child.message.context.recipient = manager →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity → ¬ Lp.RunsPosm N.start.context)
    (below : ∀ i (c : RanAt N i), c.node = n → succeeded c.made.result = true →
      Lp.Ours c.f.message.context → ∀ x ∈ everywhere (did c.child), NoLiq x) : liqHere n = [] := by
  obtain ⟨j, at_⟩ := List.mem_iff_getElem?.mp hn
  have ctx : n.start.context = N.start.context := spine_context N.run n hn
  rcases n with ⟨r, out, run⟩
  cases run with
  | halt | next | callDoneEnd | callRanEnd =>
    simp only [liqHere, ownHead, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero,
      ownCalls, callsAmong, List.filterMap_nil, liqFilter, List.filter_nil]
  | @callDone _ f pending pc res state _ hs he hres rest =>
    have np : ¬ ByPosmToManager selModifyLiquidity ⟨some r.context, f.message, false, f.enteredWorld, res⟩ :=
      fun h => top _ rfl h.2.1 h.2.2 (byPosm_runs ctx rfl h)
    simp only [liqHere, ownHead, Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero, ownCalls,
      List.append_nil, callsAmong, List.filterMap_cons, List.filterMap_nil, liqFilter, List.filter_cons,
      List.filter_nil, np, decide_false, Bool.false_eq_true, ite_false, ite_self, List.filterMap_nil]
  | @callRan _ f pending pc cr raw state _ hs he child hres rest =>
    let c : RanAt N j := ⟨r, f, pending, pc, cr, raw, state, out, hs, he, child, hres, rest, at_⟩
    change liqHere c.node = []
    unfold liqHere
    rw [ownHead_ran c]
    have np : ¬ ByPosmToManager selModifyLiquidity c.made := fun h =>
      top _ rfl h.2.1 h.2.2 (byPosm_runs ctx rfl h)
    simp only [RanAt.item, callsAmong, List.filterMap_cons, liqFilter, List.filter_cons, np,
      decide_false, Bool.false_eq_true, ite_false]
    split
    · rename_i ours
      split
      · rename_i kept
        exact liqFilter_nil_of_everywhere (below j c rfl kept ours)
      · simp only [ownCalls, List.filterMap_nil, List.filter_nil]
    · simp only [List.filterMap_nil, List.filter_nil]

/-! ## 2. Below a quiet frame, no liquidity call of the position manager

The untouched carry's frames (`QuietFrm`) make no call that `liquidityCallsIn` counts, at any
depth, whether or not the call ran code (`quiet_noLiq`). -/

section quiet

variable {L : List Item}

/-- **The quiet carry**: `untouchedCarry`'s frames, seeing every call as no `modifyLiquidity` of the
position manager. -/
theorem quietLiqCarry (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {s : Address} (nonzero : s ≠ 0) :
    SpineCarry (QuietFrm L s) (fun _ => False) (fun _ => True) NoLiq where
  instruction _ _ _ := trivial
  next _ _ _ := trivial
  halt _ _ _ _ _ _ := trivial
  callDone {F} {i} c frm _ := by
    refine ⟨trivial, fun h => ?_⟩
    have member : (⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩ : Frame.Run.Node) ∈
        Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
    have runsP := byPosm_runs (spine_context F.run _ member) rfl h
    exact ((frm.posm_quiet runsP.1 member rfl).2 _ _ member rfl h.2.1).1 h.2.2
  enter _ _ _ := trivial
  rollback _ _ _ _ := trivial
  jumped _ _ jumped := jumped.elim
  descend c frm upTo inv kept notJumped :=
    (untouchedCarry runs callsBack nonzero).descend c frm upTo inv kept notJumped
  returned _ _ _ _ _ _ := trivial
  callSeen {F} {i} c frm _ _ _ := by
    intro h
    have runsP := byPosm_runs (spine_context F.run _ c.node_mem) rfl h
    exact ((frm.posm_quiet runsP.1 c.node_mem c.nodeSpawn).2 _ _ c.node_mem c.nodeSpawn h.2.1).1 h.2.2

/-- **Below a quiet frame, no call is a `modifyLiquidity` of the position manager.** -/
theorem quiet_noLiq (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {s : Address} (nonzero : s ≠ 0) {N : Frame.Run.Node} (frm : QuietFrm L s N) :
    ∀ x ∈ everywhere (did N.run), NoLiq x :=
  ((quietLiqCarry runs callsBack nonzero).frame N frm trivial).2.2

end quiet

/-! ## 3. The action frame

The frame that runs the actions (`modifyLiquiditiesWithoutUnlock`, or `unlockCallback` as the
manager calls it back) calls out only as the position manager (`action_child_caller`), sends no
`unlock`, and every kept call it makes is a quiet frame (`action_child_quiet`), so the only call
`liquidityCallsIn` counts in it is its own `modifyLiquidity` (`action_ownLiq`). -/

section action

variable {L : List Item}

/-- The action frame's entry points. -/
def ActionEntry (A : Frame.Run.Node) : Prop :=
  entrySelector A = selModifyLiquiditiesWithoutUnlock ∨ entrySelector A = selCallbackEntry

/-- **The action frame calls out as the position manager**: it runs no `multicall`, so it makes no
`DELEGATECALL`. -/
theorem action_child_caller {A : Frame.Run.Node} (frame : PosmFrame A) (entry : ActionEntry A)
    {i : Nat} (c : RanAt A i) : c.f.message.context.caller = Posm.addr := by
  have ctx : c.r.context = A.start.context := spine_context A.run _ c.node_mem
  obtain ⟨op, hop, route⟩ := step_spawn_callerRoute c.stepped (by rw [ctx]; exact frame.noStateGas)
  rcases route with same | ⟨delegate, -, -⟩
  · rw [same, ctx]
    exact beq_iff_eq.mp frame.runsAs
  · subst delegate
    have multi := (Blanc.Lift.UniswapV4.PositionManager.DelegateSite.delegatecall_entrySelector frame.code
      frame.entered.pc frame.entered.stack c.node_mem hop).2
    change entrySelector A = _ at multi
    rcases entry with e | e <;> rw [e] at multi <;> exact absurd multi (by decide +kernel)

/-- **Every kept call of the action frame runs a quiet frame**, under a lock holder `s` that holds the
lock at every call below (`HeldSeen`). -/
theorem action_child_quiet (runs : PosmCodeRunsIn L) {A : Frame.Run.Node} (scope : ScopeFrame L A)
    (frame : PosmFrame A) (entry : ActionEntry A) {s : Address}
    {i : Nat} (c : RanAt A i) (kept : succeeded c.made.result = true) (held : HeldSeen s c.item) :
    QuietFrm L s c.childNode := by
  have ctxC : c.cr.context = c.f.message.context := enter_run_context c.entered
  have caller := action_child_caller frame entry c
  have sender : senderOf c.childNode = Posm.addr := by
    change c.cr.context.caller = _
    rw [ctxC, caller]
  obtain ⟨entered, notShell⟩ := held rfl
  refine ⟨scope.child runs c kept, entered, ?_, ?_, ?_, ?_⟩
  · change ¬ ShellCall c.cr.context
    rw [ctxC]
    exact notShell kept
  · intro _ _ mgr
    exact CarryFrm.manager_ne_posm (mgr.symm.trans sender)
  · intro _ mgr
    exact absurd (mgr.symm.trans sender) CarryFrm.manager_ne_posm
  · intro toManager sel _
    have recipient : c.f.message.context.recipient = manager := by rw [← ctxC]; exact toManager
    have selC : calldataSelector c.f.message.context.calldata = selUnlockSent := by
      rw [← ctxC]; exact sel
    exact handlersSendNoUnlock A entry frame (allStaticProtectedKept A) scope.facts.frameSized_core
      c.node _ c.node_mem c.nodeSpawn recipient selC

/-- **What `liquidityCallsIn` reads of the action frame is its `modifyLiquidity` call.** In an action
frame whose `modifyLiquidity` spawns are all one node (`once`), with a nonzero holder at every call
below, the kept call `c` from it to the manager's `modifyLiquidity` is all of `ownLiq`. -/
theorem action_ownLiq (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {A : Frame.Run.Node} (scope : ScopeFrame L A) (frame : PosmFrame A) (entry : ActionEntry A)
    {s : Address} (nonzero : s ≠ 0) (heldAll : ∀ x ∈ everywhere (did A.run), HeldSeen s x)
    (once : ∀ x ∈ Frame.Run.spine A.run, ∀ x' ∈ Frame.Run.spine A.run, ∀ s s',
      nodeSpawn x = some s → nodeSpawn x' = some s' →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      calldataSelector s'.child.message.context.calldata = selModifyLiquidity → x = x')
    {i : Nat} (c : RanAt A i) (toManager : c.f.message.context.recipient = manager)
    (sel : calldataSelector c.f.message.context.calldata = selModifyLiquidity)
    (kept : succeeded c.made.result = true) :
    ownLiq A = [⟨c.made, did c.child, c.state.world⟩] := by
  have below : ∀ j (c' : RanAt A j), succeeded c'.made.result = true →
      ∀ x ∈ everywhere (did c'.child), NoLiq x := fun j c' kept' =>
    quiet_noLiq runs callsBack nonzero
      (action_child_quiet runs scope frame entry c' kept' (heldAll _ c'.item_mem))
  rw [ownLiq_of_single c.node_mem (fun n hn ne => liqHere_nil hn
    (fun s' sp' _ sel' _ => ne (once n hn c.node c.node_mem s' _ sp' c.nodeSpawn sel' sel))
    (fun j c' _ kept' _ => below j c' kept'))]
  have ctx : c.r.context = A.start.context := spine_context A.run _ c.node_mem
  have mine : ByPosmToManager selModifyLiquidity c.made :=
    ⟨⟨c.r.context, rfl, by rw [ctx]; exact ⟨beq_iff_eq.mp frame.runsAs, frame.code⟩⟩, toManager, sel⟩
  unfold liqHere
  rw [ownHead_ran c]
  simp only [RanAt.item, callsAmong, List.filterMap_cons, liqFilter, List.filter_cons, mine,
    decide_true, ite_true, kept]
  congr 1
  split
  · exact liqFilter_nil_of_everywhere (below i c kept)
  · simp only [List.filterMap_nil, List.filter_nil]

end action

/-! ## 4. Frames that make one call -/

section hops

variable {L : List Item}

/-- **`ownLiq` of a frame whose one spawning node is a call `c` that ran code.** -/
theorem ownLiq_of_onlySpawn {N : Frame.Run.Node} {i : Nat} (c : RanAt N i)
    (only : ∀ n ∈ Frame.Run.spine N.run, ∀ s, nodeSpawn n = some s → n = c.node) :
    ownLiq N = liqHere c.node :=
  ownLiq_of_single c.node_mem fun n hn ne => liqHere_nil hn
    (fun s sp _ _ _ => ne (only n hn s sp))
    (fun _ c' same _ _ => (ne (only n hn _ (same ▸ c'.nodeSpawn))).elim)

open Classical in
/-- **A hop**: a kept call to one of the two contracts that is no `modifyLiquidity` of the position
manager contributes what its child frame does. -/
theorem liqHere_hop {N : Frame.Run.Node} {i : Nat} (c : RanAt N i)
    (notMine : ¬ ByPosmToManager selModifyLiquidity c.made) (ours : Lp.Ours c.f.message.context)
    (kept : succeeded c.made.result = true) : liqHere c.node = ownLiq c.childNode := by
  unfold liqHere ownLiq
  rw [ownHead_ran c]
  simp only [RanAt.item, callsAmong, List.filterMap_cons, liqFilter, List.filter_cons, notMine,
    decide_false, Bool.false_eq_true, ite_false, ours, ite_true, kept]
  rfl

/-- Two spawning nodes of a frame, each followed by no spawn, are the same node. -/
theorem eq_of_tailNoSpawn {F x x' : Frame.Run.Node} {s s' : Spawn}
    (hx : x ∈ Frame.Run.spine F.run) (hx' : x' ∈ Frame.Run.spine F.run)
    (tx : Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead.TailNoSpawn x)
    (tx' : Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead.TailNoSpawn x')
    (sp : nodeSpawn x = some s) (sp' : nodeSpawn x' = some s') : x = x' := by
  have later : ∀ {y y' : Frame.Run.Node} {t' : Spawn},
      Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead.TailNoSpawn y →
      y' ∈ Frame.Run.spine y.run → nodeSpawn y' = some t' → y = y' := by
    intro y y' t' ty mem spy'
    by_contra ne
    cases h : y.parentNext with
    | none =>
      rw [Blanc.Lift.spine_of_parentNext_none h] at mem
      exact ne (List.mem_singleton.mp mem).symm
    | some ny =>
      rw [Blanc.Lift.spine_of_parentNext_some h] at mem
      have m := (List.mem_cons.mp mem).resolve_left (Ne.symm ne)
      rw [ty ny h y' m] at spy'
      cases spy'
  rcases List.suffix_or_suffix_of_suffix (Blanc.Lift.spine_suffix_of_mem hx)
    (Blanc.Lift.spine_suffix_of_mem hx') with h | h
  · exact (later tx' (h.subset (Blanc.Lift.spine_self_mem x)) sp).symm
  · exact later tx (h.subset (Blanc.Lift.spine_self_mem x')) sp'

/-- **A `modifyLiquidities` frame has one spawning node.** -/
theorem modify_onlySpawn {F : Frame.Run.Node} (e : entrySelector F = selModifyLiquidities)
    (frame : PosmFrame F) (sized : FrameSized F) {x : Frame.Run.Node} {s : Spawn}
    (hx : x ∈ Frame.Run.spine F.run) (sp : nodeSpawn x = some s) :
    ∀ n ∈ Frame.Run.spine F.run, ∀ s', nodeSpawn n = some s' → n = x := fun n hn s' sp' =>
  eq_of_tailNoSpawn hn hx (modify_spawn_last e frame sized n hn s' sp').2
    (modify_spawn_last e frame sized x hx s sp).2 sp' sp

/-- **The manager's `unlock` frame has one spawning node**: the callback. -/
theorem unlock_onlySpawn {M : Frame.Run.Node} (frame : ManagerFrame M)
    (finished : Frame.rawFinished M.exit = true) (sized : FrameSized M) {acts : List PosmAction}
    (request : M.start.context.calldata = unlockRequest acts) {x : Frame.Run.Node} {s : Spawn}
    (hx : x ∈ Frame.Run.spine M.run) (sp : nodeSpawn x = some s) :
    ∀ n ∈ Frame.Run.spine M.run, ∀ s', nodeSpawn n = some s' → n = x := by
  have entry : Blanc.Lift.UniswapV4.PoolManager.managerSelectorWord M.start.context =
      Nat.toU256 0x48c89491 := by
    have sel : calldataSelector M.start.context.calldata = 0x48c89491 := by
      rw [request, unlockRequest, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    exact Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  obtain ⟨-, -, site, -, resumed, ⟨pre, eq, quiet⟩, -, -, -, -, -, -, -, -, next, tail, -⟩ :=
    Blanc.Lift.UniswapV4.PoolManager.manager_unlock_callback frame finished sized entry
  have atSite : ∀ n ∈ Frame.Run.spine M.run, ∀ s', nodeSpawn n = some s' → n = site := by
    intro n hn s' sp'
    have call : IsCallNode n ≠ false := fun h => by
      rw [nodeSpawn_eq_none_of_not_call h] at sp'
      cases sp'
    rw [← eq, Blanc.Lift.spine_of_parentNext_some next] at hn
    rcases List.mem_append.mp hn with m | m
    · have q := quiet n m
      simp only [Bool.or_eq_false_iff] at q
      exact (call q.1).elim
    · rcases List.mem_cons.mp m with e | m
      · exact e
      · exact (call (Blanc.Lift.UniswapV4.PoolManager.unlock_resume_no_call tail n m).1).elim
  intro n hn s' sp'
  rw [atSite n hn s' sp', atSite x hx s sp]

/-- **A child the action frame sends to the manager runs the manager's code**, unless precompiles are
disabled: the action frame runs as the position manager, so a `CALLCODE` or `DELEGATECALL` child
runs at the position manager, and a creation is not sent to an address holding code. -/
theorem ScopeFrame.posm_manager_spawn_route {F x : Frame.Run.Node} (scope : ScopeFrame L F)
    (recipient : F.start.context.recipient = Posm.addr) (hx : x ∈ Frame.Run.spine F.run)
    {f : Frame} {p : Pending} {pc : Nat} (hs : step x.start = .ok (.spawn f p pc))
    (toManager : f.message.context.recipient = manager) :
    f.message.disablePrecompiles = false → f.message.codeAddress = some f.message.context.recipient := by
  have hctx : x.start.context = F.start.context := spine_context F.run x hx
  have hn : x.start.context.block.rules.stateGas = none := by rw [hctx]; exact scope.facts.noStateGas
  have self : x.start.context.recipient ≠ manager := by
    rw [hctx, recipient]; exact fun h => CarryFrm.manager_ne_posm h.symm
  obtain ⟨op, -, ho⟩ := spawn_opcode hs
  cases op with
  | call => exact call_spawn_codeAddress hn ho
  | staticcall => exact staticcall_spawn_codeAddress hn ho
  | callcode => exact (self ((callcode_spawn_recipient hn ho).symm.trans toManager)).elim
  | delegatecall => exact (self ((delegatecall_spawn_recipient hn ho).symm.trans toManager)).elim
  | create =>
    have kind := message_create_kind x.start.context x.start.state
    rw [ho] at kind
    rcases create_recipient_ne hs (scope.managerCoded hx) with k | ne
    · cases kind.symm.trans k
    · exact (ne toManager).elim
  | create2 =>
    have kind := message_create2_kind x.start.context x.start.state
    rw [ho] at kind
    rcases create_recipient_ne hs (scope.managerCoded hx) with k | ne
    · cases kind.symm.trans k
    · exact (ne toManager).elim

end hops

/-! ## 5. The spine -/

/-- **A finished action frame of a request with one liquidity action calls the manager's
`modifyLiquidity`, and the call succeeded.** A frame of the position manager entered with a request
`pay.before ++ a :: pay.after` (as `modifyLiquiditiesWithoutUnlock`, or as `unlockCallback`
called back with it), whose payment only settles and whose action `a` is an increase, a decrease or
a mint, with its call data shorter than `2^32` bytes, that finished, has a node of its spine that
sends the manager `modifyLiquidity` with a successful result.

`[antecedent]`: the walk of the liquidity round gives it (the handler's call is reached in every run
that finishes, and its failure reverts); owed from the handler side. -/
def LiquidityRoundCalls : Prop :=
  ∀ (F : Frame.Run.Node) (pay : Payment) (a : PosmAction), PosmFrame F → FrameSized F → pay.Settles →
    a.code.toNat ≤ 0x02 →
    (F.start.context.calldata = actionsRequest .withoutUnlock (pay.before ++ a :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after)) →
    F.start.context.calldata.length < 2 ^ 32 → Frame.rawFinished F.exit = true →
    ∃ x ∈ Frame.Run.spine F.run, ∃ s, nodeSpawn x = some s ∧
      s.child.message.context.recipient = manager ∧
      calldataSelector s.child.message.context.calldata = selModifyLiquidity ∧
      ∃ out gl sg w sub tr, s.result = .ok (.success out gl sg w sub tr)

section spine

variable {L : List Item}

/-- **The action frame's one liquidity call**: the call `c` of the action frame to the manager's
`modifyLiquidity`, kept, with a reply, whose child finished; it is all `ownLiq` reads, and every
`modifyLiquidity` spawn of the frame is its node. -/
theorem action_spine (rounds : LiquidityRoundCalls) (runs : PosmCodeRunsIn L)
    (callsBack : ManagerCallsBackToUnlocker L) {A : Frame.Run.Node} (scope : ScopeFrame L A)
    (frame : PosmFrame A) (finished : Frame.rawFinished A.exit = true) {pay : Payment}
    (settles : pay.Settles) {a : PosmAction} (low : a.code.toNat ≤ 0x02)
    (data : A.start.context.calldata = actionsRequest .withoutUnlock (pay.before ++ a :: pay.after) ∨
      A.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after))
    (short : A.start.context.calldata.length < 2 ^ 32) {s : Address} (nonzero : s ≠ 0)
    (heldAll : ∀ x ∈ everywhere (did A.run), HeldSeen s x) :
    ∃ (i : Nat) (c : RanAt A i), c.childNode.start.context.recipient = manager ∧
      calldataSelector c.made.message.context.calldata = selModifyLiquidity ∧
      succeeded c.made.result = true ∧ (∃ out, replyBytes? c.made.result = some out) ∧
      Frame.rawFinished c.childNode.exit = true ∧
      ownLiq A = [⟨c.made, did c.child, c.state.world⟩] ∧
      ∀ x ∈ Frame.Run.spine A.run, ∀ sx, nodeSpawn x = some sx →
        calldataSelector sx.child.message.context.calldata = selModifyLiquidity → x = c.node := by
  have sized := scope.facts.frameSized_core
  have entry : ActionEntry A := by
    unfold ActionEntry entrySelector
    rcases data with e | e
    · left
      rw [e, actionsRequest,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    · right
      rw [e, callbackRequest, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
  have once := LiquidityCallRequest.request_modifyOnce frame sized .withoutUnlock settles low data short
  obtain ⟨x, hx, sp, hsp, toManager, sel, ok⟩ :=
    rounds A pay a frame sized settles low data short finished
  obtain ⟨pending, pc, hstep⟩ := Blanc.Lift.nodeSpawn_step hsp
  obtain ⟨i, c, node, childEq, res, kept, done⟩ := spawn_ranAt hx hsp finished
    (enter_not_done_of_big (scope.posm_manager_spawn_route (beq_iff_eq.mp frame.runsAs) hx hstep toManager)
      (toManager ▸ manager_big)) ok
  rw [← childEq] at toManager sel
  subst node
  have ctxC : c.cr.context = c.f.message.context := enter_run_context c.entered
  obtain ⟨out, gl, sg, w, sub, tr, success⟩ := ok
  refine ⟨i, c, by change c.cr.context.recipient = _; rw [ctxC]; exact toManager, sel, kept,
    ⟨out, by rw [res, success]; rfl⟩, done,
    action_ownLiq runs callsBack scope frame entry nonzero heldAll once c toManager sel kept, ?_⟩
  intro y hy sy spy sely
  exact once y hy c.node c.node_mem sy _ spy c.nodeSpawn sely sel

open Classical in
/-- `liquidityCallsIn` of a call that runs the position manager reads what its code did. -/
theorem liquidityCallsIn_posm {made : Call} {inside : List Item} {after : World}
    (posm : Lp.RunsPosm made.message.context) :
    liquidityCallsIn (.call made inside after) = liqFilter (callsAmong (ownCalls inside)) := by
  have notMine : ¬ ByPosmToManager selModifyLiquidity made := fun h =>
    CarryFrm.manager_ne_posm (h.2.1.symm.trans posm.1)
  have ours : Lp.Ours made.message.context := .inr posm
  rw [liquidityCallsIn, contractCalls_eq, liqFilter]
  simp only [ownCalls, ours, ite_true, List.append_nil, callsAmong, List.filterMap_cons, List.filter_cons,
    notMine, decide_false, Bool.false_eq_true, ite_false]

end spine

/-- **The shared spine of the addition and removal statements.** From either statement's premises
(the forks, the contracts in place, the payment that only settles, the request shorter than `2^32`
bytes, a kept call of a later block that runs the position manager's code with the request and
succeeded, sent from a nonzero address) for a request `pay.before ++ a :: pay.after` whose action
`a` is an increase, a decrease or a mint, with the liquidity round's walk fact
(`LiquidityRoundCalls`): there is the action frame `A` of the block's scope, finished, entered with
the request (`modifyLiquiditiesWithoutUnlock`: the request's own frame) or with its callback data
(`modifyLiquidities`: the frame the manager calls back), with call data shorter than `2^32` bytes;
and the call `c` of `A` to the manager's `modifyLiquidity`, kept, with a reply, whose manager frame
finished, such that

* the position manager's liquidity calls in the request (`liquidityCallsIn`) are `c` alone;
* every `modifyLiquidity` spawn of `A` is `c`'s node.

The conclusion's other parts are the manager-side summaries' premises: `A`'s entry facts, `c`'s item
in what the block did, and the manager's code at `c`'s node. -/
theorem request_spine {hist : History} {freshAt posmFreshAt readAt : Nat}
    (forks : UnderManagerForks hist) (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (rounds : LiquidityRoundCalls) {pay : Payment} (settles : pay.Settles) {a : PosmAction}
    (low : a.code.toNat ≤ 0x02) (entry : Entry)
    (short : (actionsRequest entry (pay.before ++ a :: pay.after)).length < 2 ^ 32)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (readAt + 1))
    {made : Call} {inside : List Item} {after : World}
    (hm : Item.call made inside after ∈ everywhere (blockDid blk))
    (posm : Lp.RunsPosm made.message.context)
    (request : made.message.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after))
    (kept : succeeded made.result = true) (nonzero : sentBy made ≠ 0) :
    ∃ A : Frame.Run.Node, ScopeFrame (blockDid blk) A ∧ PosmFrame A ∧
      Frame.rawFinished A.exit = true ∧
      (A.start.context.calldata = actionsRequest .withoutUnlock (pay.before ++ a :: pay.after) ∨
        A.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after)) ∧
      A.start.context.calldata.length < 2 ^ 32 ∧
      ∃ (i : Nat) (c : RanAt A i), FrameEntryFacts A ∧ c.item ∈ everywhere (blockDid blk) ∧
        ((nodeWorldN c.node).state.get manager).code.size ≠ 0 ∧
        c.childNode.start.context.recipient = manager ∧
        calldataSelector c.made.message.context.calldata = selModifyLiquidity ∧
        succeeded c.made.result = true ∧ (∃ out, replyBytes? c.made.result = some out) ∧
        Frame.rawFinished c.childNode.exit = true ∧
        liquidityCallsIn (.call made inside after) = [⟨c.made, did c.child, c.state.world⟩] ∧
        ∀ x ∈ Frame.Run.spine A.run, ∀ sx, nodeSpawn x = some sx →
          calldataSelector sx.child.message.context.calldata = selModifyLiquidity → x = c.node := by
  obtain ⟨runs, -, reach⟩ := call_reached forks placed member
  have callsBack : ManagerCallsBackToUnlocker (blockDid blk) := by
    refine managerCallbackStatement hist freshAt posmFreshAt readAt forks placed blk ?_
    have split : hist.runs.drop (readAt + 1) = (hist.runs.drop (freshAt + 1)).drop (readAt - freshAt) := by
      rw [List.drop_drop]
      congr 1
      have := placed.2.1
      omega
    rw [split] at member
    exact List.mem_of_mem_drop member
  have common : ∀ G, ReachedFrame (blockDid blk) made inside after G →
      G.start.context.recipient = Posm.addr ∧ senderOf G ≠ 0 ∧
      G.start.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after) ∧
      liquidityCallsIn (.call made inside after) = ownLiq G := by
    intro G reached
    refine ⟨by rw [← reached.context]; exact posm.1, by unfold senderOf; rw [← reached.context]; exact nonzero,
      by rw [← reached.context]; exact request, ?_⟩
    rw [liquidityCallsIn_posm posm, reached.insideEq]
    rfl
  cases entry with
  | withoutUnlock =>
    obtain ⟨G, reached⟩ := reach made inside after hm (.inr posm.1) kept
    obtain ⟨recipient, nonzeroG, requestG, liqG⟩ := common G reached
    have frame := reached.scope.posmFrame recipient
    have sel : entrySelector G = selModifyLiquiditiesWithoutUnlock := by
      unfold entrySelector
      rw [requestG, actionsRequest,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    have heldAll := shell_lockHeld runs reached.scope recipient
      (by rw [sel]; exact List.mem_cons_of_mem _ List.mem_cons_self) nonzeroG
    obtain ⟨i, c, toManager, selC, keptC, reply, done, own, only⟩ :=
      action_spine rounds runs callsBack reached.scope frame reached.finished settles low (.inl requestG)
        (by rw [requestG]; exact short) nonzeroG heldAll
    exact ⟨G, reached.scope, frame, reached.finished, .inl requestG, by rw [requestG]; exact short,
      i, c, reached.scope.facts, reached.scope.item_mem c, reached.scope.managerCoded c.node_mem,
      toManager, selC, keptC, reply, done, liqG.trans own, only⟩
  | unlocking deadline =>
    obtain ⟨G, reached, frame, i, u, uRecipient, uCaller, uData, uKept, uDone, uScope, uFrame, j, cb,
      cbRecipient, -, -, cbData, cbKept, cbDone, cbScope, cbFrame⟩ :=
      request_reached forks placed member hm posm kept request
    obtain ⟨recipient, nonzeroG, requestG, liqG⟩ := common G reached
    have sel : entrySelector G = selModifyLiquidities := by
      unfold entrySelector
      rw [requestG, actionsRequest, List.append_assoc, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    have ctxU : u.childNode.start.context = u.f.message.context := enter_run_context u.entered
    have ctxA : cb.childNode.start.context = cb.f.message.context := enter_run_context cb.entered
    have dataA : cb.childNode.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after) := by
      rw [ctxA]; exact cbData
    have shortA : cb.childNode.start.context.calldata.length < 2 ^ 32 := by
      rw [dataA]
      simp only [actionsRequest, callbackRequest, List.length_append, List.length_drop, wordOf,
        U256.length_toBytes] at short ⊢
      omega
    have held := shell_lockHeld runs reached.scope recipient (by rw [sel]; exact List.mem_cons_self) nonzeroG
    have heldAll : ∀ x ∈ everywhere (did cb.childNode.run), HeldSeen (senderOf G) x := fun x mem =>
      held x (u.child_mem uKept x (cb.child_mem cbKept x mem))
    obtain ⟨k, c, toManager, selC, keptC, reply, done, own, only⟩ :=
      action_spine rounds runs callsBack cbScope cbFrame cbDone settles low (.inr dataA) shortA nonzeroG heldAll
    have uNotMine : ¬ ByPosmToManager selModifyLiquidity u.made := by
      intro h
      have h2 : calldataSelector (unlockRequest (pay.before ++ a :: pay.after)) = selModifyLiquidity := by
        rw [← uData]; exact h.2.2
      rw [unlockRequest, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])] at h2
      exact absurd h2 (by decide +kernel)
    have uOurs : Lp.Ours u.f.message.context := .inl ⟨uRecipient, by rw [← ctxU]; exact uFrame.code⟩
    have cbNotMine : ¬ ByPosmToManager selModifyLiquidity cb.made := fun h =>
      CarryFrm.manager_ne_posm (h.2.1.symm.trans cbRecipient)
    have cbOurs : Lp.Ours cb.f.message.context := .inr ⟨cbRecipient, by rw [← ctxA]; exact cbFrame.code⟩
    have dataU : u.childNode.start.context.calldata = unlockRequest (pay.before ++ a :: pay.after) := by
      rw [ctxU]; exact uData
    have liq : ownLiq G = ownLiq cb.childNode := by
      rw [ownLiq_of_onlySpawn u (modify_onlySpawn sel frame reached.scope.facts.frameSized_core u.node_mem
          u.nodeSpawn), liqHere_hop u uNotMine uOurs uKept,
        ownLiq_of_onlySpawn cb (unlock_onlySpawn uFrame uDone uScope.facts.frameSized_core dataU cb.node_mem
          cb.nodeSpawn), liqHere_hop cb cbNotMine cbOurs cbKept]
    exact ⟨cb.childNode, cbScope, cbFrame, cbDone, .inr dataA, shortA, k, c, cbScope.facts,
      cbScope.item_mem c, cbScope.managerCoded c.node_mem, toManager, selC, keptC, reply, done,
      liqG.trans (liq.trans own), only⟩

end Blanc.V4.Proof
