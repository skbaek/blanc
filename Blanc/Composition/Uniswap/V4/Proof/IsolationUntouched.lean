import Blanc.Chain.EverywhereByMem
import Blanc.Composition.Uniswap.V4.Proof.IsolationLockerCarry
import Blanc.Composition.Uniswap.V4.Proof.IsolationCallbackSender
import Blanc.Uniswap.V4.Proof.FeesOwedMoments

/-!
# Below a request's liquidity call, the position manager makes no liquidity call (WP5, untouched)

Goal `blanc-uniswap-line-v1`, WP5 (request isolation), part (ii). While a nonzero holder holds the
position manager's lock, a frame of it that runs code at any depth below a frame that is neither
the position manager's nor the manager's `unlock` sent by it sends the manager no
`modifyLiquidity`:

* a frame of the position manager there runs no shell (`RanAt.not_shell`), and is no
  `unlockCallback` the manager sent: the manager calls back only the sender of an `unlock` it
  serves (`ManagerCallsBackToUnlocker`), and no frame there is the manager's `unlock` sent by the
  position manager, since only a shell or a callback sends one (`posm_quiet_off_requests`,
  `HandlersSendNoUnlock`);
* an `unlockCallback` frame any other account sent makes no call at all
  (`callback_spawnsFromManager`);
* so every frame of the position manager there is quiet: it sends the manager neither
  `modifyLiquidity` nor `unlock`.

`untouched_below` is the carry's conclusion; `untouched_ops` puts it in the shape the fee chain
asks for: no operation of the after-hook's subtree is a liquidity call on a position the position
manager owns. `shell_untouched_liquidityCall` gives it for a request shell's liquidity call, either
shell (`untouched_liquidityCall`, `withoutUnlock_untouched_liquidityCall` its cases).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **What the untouched carry sees of an item**: a call to the manager selecting
`modifyLiquidity` that ran code is not sent by the position manager. -/
def NoPosmLiquidity : Item → Prop
  | .step _ => True
  | .call made _ _ => made.ranCode = true → made.message.context.recipient = manager →
      calldataSelector made.message.context.calldata = selModifyLiquidity →
      made.message.context.caller ≠ Posm.addr

/-- **The frames the untouched carry walks**, for a lock holder `s`: frames of the scope entered
with `s` holding the lock, running no shell; of the position manager, entered with
`unlockCallback` only by an account other than the manager, and not entered with `multicall` when
the manager sends them; of the manager, not entered with `unlock` by the position manager. -/
structure QuietFrm (L : List Item) (s : Address) (F : Frame.Run.Node) : Prop where
  scope : ScopeFrame L F
  entered : locker (nodeWorldN F) = s
  notShell : ¬ ShellCall F.start.context
  callback : F.start.context.recipient = Posm.addr → entrySelector F = selCallbackEntry →
    senderOf F ≠ manager
  notMulticall : F.start.context.recipient = Posm.addr → senderOf F = manager →
    entrySelector F ≠ selector "multicall(bytes[])"
  notUnlock : F.start.context.recipient = manager → entrySelector F = selUnlockSent →
    senderOf F ≠ Posm.addr

section
variable {L : List Item}

/-- A frame of the position manager the carry walks is quiet, or makes no call at all. -/
theorem QuietFrm.posm_quiet {s : Address} {F : Frame.Run.Node} (frm : QuietFrm L s F)
    (recipient : F.start.context.recipient = Posm.addr) {c : Frame.Run.Node} {sp : Spawn}
    (member : c ∈ Frame.Run.spine F.run) (spawn : nodeSpawn c = some sp) :
    NoTStore F ∧ SendsNoLiquidityAction F := by
  have frame := frm.scope.posmFrame recipient
  by_cases callback : entrySelector F = selCallbackEntry
  · exact absurd (callback_spawnsFromManager callback frame frm.scope.facts.frameSized_core c sp
      member spawn) (frm.callback recipient callback)
  · refine posm_quiet_off_requests F ?_ frame
    intro row
    simp only [rowB2ef, List.mem_cons, List.not_mem_nil, or_false] at row
    rcases row with entry | entry | entry
    · exact frm.notShell ⟨recipient, by
        change entrySelector F ∈ shellSelectors
        simp only [shellSelectors, List.mem_cons, List.not_mem_nil, or_false]
        exact .inl entry⟩
    · exact frm.notShell ⟨recipient, by
        change entrySelector F ∈ shellSelectors
        simp only [shellSelectors, List.mem_cons, List.not_mem_nil, or_false]
        exact .inr entry⟩
    · exact callback entry

/-- Every call of a walked frame is made with `s` holding the lock. -/
theorem QuietFrm.locker_call (runs : PosmCodeRunsIn L) {s : Address} {F : Frame.Run.Node} {i : Nat}
    (frm : QuietFrm L s F) (c : RanAt F i) : locker (nodeWorldN c.node) = s :=
  (locker_held_of_scope runs frm.scope frm.notShell c.node c.node_mem).trans frm.entered

/-- Who sends a walked frame's child, and to whom: the facts `descend` and `callSeen` share. -/
private theorem route_facts {s : Address} {F : Frame.Run.Node} {i : Nat} (frm : QuietFrm L s F)
    (c : RanAt F i) :
    (c.f.message.context.recipient = Posm.addr → c.f.message.context.caller = manager →
        F.start.context.recipient = manager) ∧
      (c.f.message.context.recipient = manager → c.f.message.context.caller = Posm.addr →
        F.start.context.recipient = Posm.addr) := by
  have member := c.node_mem
  have ctxP : c.r.context = F.start.context := spine_context F.run c.node member
  have noGas : c.r.context.block.rules.stateGas = none := by
    rw [ctxP]
    exact frm.scope.facts.noStateGas
  obtain ⟨op, hop, route⟩ := step_spawn_callerRoute c.stepped noGas
  rw [ctxP] at route
  have delegateMulticall : op = .delegatecall → F.start.context.recipient = Posm.addr →
      entrySelector F = selector "multicall(bytes[])" := by
    intro hd recipient
    subst hd
    exact (Blanc.Lift.UniswapV4.PositionManager.DelegateSite.delegatecall_entrySelector
      (frm.scope.posmFrame recipient).code frm.scope.facts.entered.pc frm.scope.facts.entered.stack
      member hop).2
  have delegateManager : op = .delegatecall → F.start.context.recipient ≠ manager := by
    intro hd mgr
    subst hd
    exact (code_spine_safe (a := manager) (code := managerCode) frm.scope.facts.entered.pc
      frm.scope.facts.executes c.node member (by change c.r.context.recipient = manager; rw [ctxP]; exact mgr)).2.1 hop
  refine ⟨fun recipient sender => ?_, fun recipient sender => ?_⟩
  · rcases route with callerEq | ⟨hd, callerEq, recipEq⟩
    · rw [← callerEq]
      exact sender
    · have posm : F.start.context.recipient = Posm.addr := recipEq.symm.trans recipient
      exact absurd (delegateMulticall hd posm) (frm.notMulticall posm (callerEq.symm.trans sender))
  · rcases route with callerEq | ⟨hd, -, recipEq⟩
    · rw [← callerEq]
      exact sender
    · exact absurd (recipEq.symm.trans recipient) (delegateManager hd)

/-- **The untouched carry**: walked frames stay walked across kept calls, and no call they make
to the manager's `modifyLiquidity` is sent by the position manager. -/
theorem untouchedCarry (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {s : Address} (nonzero : s ≠ 0) :
    SpineCarry (QuietFrm L s) (fun _ => False) (fun _ => True) NoPosmLiquidity where
  instruction _ _ _ := trivial
  next _ _ _ := trivial
  halt _ _ _ _ _ _ := trivial
  callDone _ _ _ := ⟨trivial, fun ran => by cases ran⟩
  enter _ _ _ := trivial
  rollback _ _ _ _ := trivial
  jumped _ _ jumped := jumped.elim
  descend {F} {i} c frm _ _ kept _ := by
    have member := c.node_mem
    have ctxChild : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
    have ctxP : c.r.context = F.start.context := spine_context F.run c.node member
    obtain ⟨managerParent, posmParent⟩ := route_facts frm c
    have entered := (c.locker_entered frm.scope).trans (frm.locker_call runs c)
    have senderC : senderOf c.childNode = c.f.message.context.caller := by
      change c.cr.context.caller = _
      rw [ctxChild]
    have recipientC : c.childNode.start.context.recipient = c.f.message.context.recipient := by
      change c.cr.context.recipient = _
      rw [ctxChild]
    have selC : entrySelector c.childNode = calldataSelector c.f.message.context.calldata := by
      change calldataSelector c.cr.context.calldata = _
      rw [ctxChild]
    refine ⟨frm.scope.child runs c kept, entered, ?_, ?_, ?_, ?_⟩
    · change ¬ ShellCall c.cr.context
      rw [ctxChild]
      exact c.not_shell runs frm.scope kept (entered ▸ nonzero)
    · intro recipient sel sender
      rw [recipientC] at recipient
      rw [senderC] at sender
      rw [selC] at sel
      have mgr := managerParent recipient sender
      obtain ⟨unlockSel, recipEq⟩ := callsBack c.made _ _ (frm.scope.item_mem c) c.r.context rfl
        (by rw [ctxP]; exact mgr) (by rw [ctxP]; exact frm.scope.facts.executes mgr) sel
      rw [ctxP] at unlockSel recipEq
      exact frm.notUnlock mgr unlockSel (recipEq.symm.trans recipient)
    · intro recipient sender
      rw [recipientC] at recipient
      rw [senderC] at sender
      have mgr := managerParent recipient sender
      rw [selC]
      have ne := Blanc.Lift.UniswapV4.PoolManager.managerFrame_spawn_ne_multicall
        (frm.scope.facts.executes mgr) frm.scope.facts.entered.pc frm.scope.facts.noStateGas
        (entryFacts_spine_memPotential frm.scope.facts) member c.nodeSpawn
      exact ne
    · intro recipient sel sender
      rw [recipientC] at recipient
      rw [senderC] at sender
      rw [selC] at sel
      have posm := posmParent recipient sender
      exact ((frm.posm_quiet posm member c.nodeSpawn).2 c.node _ member c.nodeSpawn recipient).2 sel
  returned _ _ _ _ _ _ := trivial
  callSeen {F} {i} c frm _ _ _ := by
    obtain ⟨-, posmParent⟩ := route_facts frm c
    intro _ recipient sel sender
    have posm := posmParent recipient sender
    exact ((frm.posm_quiet posm c.node_mem c.nodeSpawn).2 c.node _ c.node_mem c.nodeSpawn
      recipient).1 sel

/-- **Below a frame the carry walks, the position manager sends no `modifyLiquidity`.** For a
frame of the scope that is not the position manager's, entered with a nonzero holder, and not the
manager's `unlock` sent by the position manager: every call to the manager selecting
`modifyLiquidity` that ran code, at any depth of what the frame did, has a sender other than the
position manager. -/
theorem untouched_below (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {G : Frame.Run.Node} (scope : ScopeFrame L G) (notPosm : G.start.context.recipient ≠ Posm.addr)
    (nonzero : locker (nodeWorldN G) ≠ 0)
    (notUnlock : G.start.context.recipient = manager → entrySelector G = selUnlockSent →
      senderOf G ≠ Posm.addr) :
    ∀ x ∈ everywhere (did G.run), NoPosmLiquidity x :=
  ((untouchedCarry runs callsBack nonzero).frame G
    ⟨scope, rfl, fun shell => notPosm shell.1, fun posm => absurd posm notPosm,
      fun posm => absurd posm notPosm, notUnlock⟩ trivial).2.2

/-- **The fee chain's `untouched`, at one node of the frame's spine**: no operation among what the
node did is a liquidity call on a position the position manager owns. -/
theorem untouched_ops (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {G : Frame.Run.Node} (scope : ScopeFrame L G) (notPosm : G.start.context.recipient ≠ Posm.addr)
    (nonzero : locker (nodeWorldN G) ≠ 0)
    (notUnlock : G.start.context.recipient = manager → entrySelector G = selUnlockSent →
      senderOf G ≠ Posm.addr)
    {m : Frame.Run.Node} (member : m ∈ Frame.Run.spine G.run) (key : PoolKey) {x : Pos}
    (owner : x.owner = Posm.addr) :
    ∀ op ∈ opsOf key (nodeRawItems m), ¬ op.IsLiquidityCallOn x := by
  intro op mem ⟨sel, named⟩
  obtain ⟨item, itemMem, found⟩ := List.mem_filterMap.mp mem
  cases item with
  | step _ => cases found
  | call made inside after =>
    simp only at found
    split at found
    · rename_i isOp
      cases Option.some.inj found
      have everywhereMem : Item.call made inside after ∈ everywhere (did G.run) :=
        mem_everywhere_did_of_node G.run member
          (mem_everywhere_of_everywhereBy takesEffectLate _ itemMem)
      have op := of_decide_eq_true isOp
      have runsAs : made.message.context.recipient = manager := beq_iff_eq.mp op.1
      apply untouched_below runs callsBack scope notPosm nonzero notUnlock _ everywhereMem op.2.1
        runsAs sel
      have := congrArg Pos.owner named
      exact this.trans owner
    · cases found

/-- **`untouched` for a request shell's liquidity call.** In a frame `R` of the position manager in
the scope entered with either request shell (`modifyLiquidities`,
`modifyLiquiditiesWithoutUnlock`), sent by a nonzero sender, take a kept call `c` (made by a frame
of the scope, listed among what `R` did) from the position manager to the manager's
`modifyLiquidity`. At every node of the manager frame it runs, no operation among what the node
did (the after-hook's subtree included) is a liquidity call on the position the call names. -/
theorem shell_untouched_liquidityCall (runs : PosmCodeRunsIn L)
    (callsBack : ManagerCallsBackToUnlocker L)
    {R : Frame.Run.Node} (scopeR : ScopeFrame L R) (recipientR : R.start.context.recipient = Posm.addr)
    (entry : entrySelector R ∈ shellSelectors) (nonzero : senderOf R ≠ 0)
    {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) (scope : ScopeFrame L F)
    (kept : succeeded c.made.result = true) (listed : c.item ∈ everywhere (did R.run))
    (toManager : c.f.message.context.recipient = manager)
    (sel : calldataSelector c.f.message.context.calldata = selModifyLiquidity)
    (sender : c.f.message.context.caller = Posm.addr) (key : PoolKey) :
    ∀ m ∈ Frame.Run.spine c.childNode.run, ∀ op ∈ opsOf key (nodeRawItems m),
      ¬ op.IsLiquidityCallOn (positionNamed c.made) := by
  have ctxChild : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
  have held := shell_lockHeld runs scopeR recipientR entry nonzero _ listed
  have entered : locker c.cr.state.world = senderOf R := (held rfl).1
  have recipientC : c.childNode.start.context.recipient = manager := by
    change c.cr.context.recipient = _
    rw [ctxChild]
    exact toManager
  intro m member
  refine untouched_ops runs callsBack (scope.child runs c kept)
    (by rw [recipientC]; exact CarryFrm.manager_ne_posm)
    (by change locker c.cr.state.world ≠ 0; rw [entered]; exact nonzero)
    (fun _ unlock => by
      have same : selModifyLiquidity = selUnlockSent := sel.symm.trans (by rw [← ctxChild]; exact unlock)
      exact absurd same (by decide +kernel)) member key sender

/-- **`untouched` for a request's liquidity call**: `shell_untouched_liquidityCall` for a
`modifyLiquidities` frame `R`. -/
theorem untouched_liquidityCall (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    {R : Frame.Run.Node} (scopeR : ScopeFrame L R) (recipientR : R.start.context.recipient = Posm.addr)
    (entry : entrySelector R = selModifyLiquidities) (nonzero : senderOf R ≠ 0)
    {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) (scope : ScopeFrame L F)
    (kept : succeeded c.made.result = true) (listed : c.item ∈ everywhere (did R.run))
    (toManager : c.f.message.context.recipient = manager)
    (sel : calldataSelector c.f.message.context.calldata = selModifyLiquidity)
    (sender : c.f.message.context.caller = Posm.addr) (key : PoolKey) :
    ∀ m ∈ Frame.Run.spine c.childNode.run, ∀ op ∈ opsOf key (nodeRawItems m),
      ¬ op.IsLiquidityCallOn (positionNamed c.made) :=
  shell_untouched_liquidityCall runs callsBack scopeR recipientR
    (by rw [entry]; exact List.mem_cons_self) nonzero c scope kept listed toManager sel sender key

/-- **`untouched` for a `modifyLiquiditiesWithoutUnlock` request's liquidity call**, as
`untouched_liquidityCall`. -/
theorem withoutUnlock_untouched_liquidityCall (runs : PosmCodeRunsIn L)
    (callsBack : ManagerCallsBackToUnlocker L)
    {R : Frame.Run.Node} (scopeR : ScopeFrame L R) (recipientR : R.start.context.recipient = Posm.addr)
    (entry : entrySelector R = selModifyLiquiditiesWithoutUnlock) (nonzero : senderOf R ≠ 0)
    {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) (scope : ScopeFrame L F)
    (kept : succeeded c.made.result = true) (listed : c.item ∈ everywhere (did R.run))
    (toManager : c.f.message.context.recipient = manager)
    (sel : calldataSelector c.f.message.context.calldata = selModifyLiquidity)
    (sender : c.f.message.context.caller = Posm.addr) (key : PoolKey) :
    ∀ m ∈ Frame.Run.spine c.childNode.run, ∀ op ∈ opsOf key (nodeRawItems m),
      ¬ op.IsLiquidityCallOn (positionNamed c.made) :=
  shell_untouched_liquidityCall runs callsBack scopeR recipientR
    (by rw [entry]; exact List.mem_cons_of_mem _ List.mem_cons_self) nonzero c scope kept listed
    toManager sel sender key

end

end Blanc.V4.Proof
