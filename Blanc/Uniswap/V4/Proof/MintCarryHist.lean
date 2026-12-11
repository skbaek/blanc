import Blanc.Uniswap.V4.Proof.MintCarry
import Blanc.Uniswap.V4.Proof.IntegrityBlockCarry
import Blanc.Uniswap.V4.Proof.IsolationLockerCarry
import Blanc.Uniswap.V4.Proof.IsolationCallbackSender

/-!
# The history carry of the single-token mint invariant: the skeleton

Goal `blanc-uniswap-line-v1`, brief `v4-mac-mintinvcarried2-20261212`. `MintInvCarried`
(`Proof/MintCarry.lean`) by a block carry of `MintInv t P` (`P = ⟨key, Posm.addr, lo, hi, t⟩`) in the
integrity carry's machinery (`block_books`, `SpineCarry`), **jumping every kept request shell** of
the position manager (`ShellCall`: `modifyLiquidities` or `modifyLiquiditiesWithoutUnlock`, also
when `multicall` delegates to one).

The carry starts at the end of block `max freshAt posmFreshAt`, where `P` holds no liquidity
(`ManagerEmptyForPosmAt` when `freshAt ≤ posmFreshAt`; the manager fresh at `freshAt` otherwise).

Every frame the carry examines (`MintFrm`) is of the scope, finishes, runs no shell, and is neither
a position-manager callback sent by the manager nor a manager frame sent `modifyLiquidity` or
`unlock` by the position manager. Such frames reach `P`'s manager words only as
`manager_next_posWords` allows, and the position manager's words only as frames of the position
manager.

**The obligations** (`MintCarryObligations`), each over a block after `max freshAt posmFreshAt`:

* (a) `request`: a kept request shell carries `MintInv t P` from its start to its end.
* (e) `posmNext`: a plain step of an examined frame of the position manager entered by neither a
  shell nor `unlockCallback` (transfers, approvals, permits, subscriptions, `multicall`, the rest)
  keeps `MintInv t P`.

Proved here: (b) `mint_nested`, inside a kept request shell no kept call runs a request shell
(`shell_lockHeld` under `NoCallFromZero`); (c) the steps of frames of other code and of the manager
(`MintFrm.next_other`, `MintFrm.halt_other`); (d) `MintInv` where every kept request starts
(`MintSeen`, `mintSeen_history`); and of (e) the halt (`MintFrm.halt_posm`) and a stranger's
callback (`MintFrm.next_strangerCallback`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## 1. The carry's predicates -/

/-- **The single-token invariant, with the record's id bits** (master decision (i), 2026-12-12):
`MintInv t p`, and, while the manager records liquidity for `p`, token `t`'s record above its flag
byte is as in the reading world `read`, so the hash premise for `read`'s words covers the key filed
under the record's id prefix. `MintInvCarried` is its first part. -/
def MintInv' (t : U256) (p : Pos) (read w : World) : Prop :=
  MintInv t p w ∧ (positionLiquidity w p ≠ 0 → Posm.info w t / 2 ^ 8 = Posm.info read t / 2 ^ 8)

/-- **The strengthened invariant reads only the two contracts' storage.** -/
theorem mintInv'_respect (t : U256) (p : Pos) (read : World) : BooksRespect (MintInv' t p read) := by
  intro w w' same inv
  refine ⟨mintInv_respect t p w w' same inv.1, fun nonzero => ?_⟩
  have liq : positionLiquidity w' p = positionLiquidity w p := by
    unfold positionLiquidity
    rw [same.2]
  rw [liq] at nonzero
  rw [same.info]
  exact inv.2 nonzero

/-- **The calls the mint carry jumps**: the request shells of the position manager. -/
def MintJumped (made : Call) : Prop := ShellCall made.message.context

/-- **What the mint carry sees**: a kept call that runs a request shell starts where the
invariant holds. -/
def MintSeen (t : U256) (p : Pos) (read : World) : Item → Prop
  | .step _ => True
  | .call made _ _ => succeeded made.result = true → ShellCall made.message.context → MintInv' t p read made.start

/-- **The frames the mint carry examines**: frames of the scope that finish and run no request
shell; of the position manager, not entered with `multicall` when the manager sends them and not a
callback the manager sends; of the manager, not sent `modifyLiquidity` or `unlock` by the position
manager. -/
structure MintFrm (L : List Item) (F : Frame.Run.Node) : Prop where
  scope : ScopeFrame L F
  finished : Frame.rawFinished F.exit = true
  notShell : ¬ ShellCall F.start.context
  notMulticall : F.start.context.recipient = Posm.addr → senderOf F = manager →
    entrySelector F ≠ selector "multicall(bytes[])"
  notCallback : F.start.context.recipient = Posm.addr → entrySelector F = selCallbackEntry →
    senderOf F ≠ manager
  notAction : F.start.context.recipient = manager → senderOf F = Posm.addr →
    entrySelector F ≠ selModifyLiquidity ∧ entrySelector F ≠ selUnlockSent

/-- **What the mint carry assumes of the items `L` lists**, for the invariant of token `t` and
position `p`: the code facts (`PosmCodeRunsIn`, the manager's callback fact), `p` a position of the
position manager under the manager's hash premise, and the obligations (a), (b) and (e). -/
structure MintHyps (t : U256) (p : Pos) (read : World) (L : List Item) : Prop where
  runs : PosmCodeRunsIn L
  callsBack : ManagerCallsBackToUnlocker L
  owner : p.owner = Posm.addr
  apartM : ManagerApartIn L p
  /-- (a) A kept request shell carries the invariant. -/
  request : ∀ made inside after, Item.call made inside after ∈ everywhere L →
    ShellCall made.message.context → succeeded made.result = true → MintInv' t p read made.start →
    MintInv' t p read after
  /-- (b) Inside a kept request shell, no kept call runs a request shell. -/
  nested : ∀ made inside after, Item.call made inside after ∈ everywhere L →
    ShellCall made.message.context → succeeded made.result = true →
    ∀ x ∈ everywhere inside, MintSeen t p read x
  /-- (e) An examined frame of the position manager keeps the invariant at each step. -/
  posmNext : ∀ {F : Frame.Run.Node} {i : Nat} (c : NextAt F i), MintFrm L F →
    F.start.context.recipient = Posm.addr → SpineUpTo (MintInv' t p read) F i → MintInv' t p read c.state.world
  posmHalt : ∀ {F : Frame.Run.Node} {i : Nat} (c : HaltAt F i), MintFrm L F →
    F.start.context.recipient = Posm.addr → SpineUpTo (MintInv' t p read) F i →
    ∀ e, c.out = .ok e → Frame.rawFinished c.out = true → MintInv' t p read e.state.world

/-! ## 2. The invariant across words -/

/-- **The invariant reads the position manager's words and `p`'s liquidity word.** -/
theorem MintInv.of_words {t : U256} {p : Pos} {w w' : World} (inv : MintInv t p w)
    (posm : ∀ k, sload Posm.addr w' k = sload Posm.addr w k) (words : PosWordsAs p w w') :
    MintInv t p w' := by
  intro nonzero
  have liq : positionLiquidity w' p = positionLiquidity w p := by
    unfold positionLiquidity
    rw [words 0 (by decide)]
  have hOwner : Lp.owner w' t = Lp.owner w t := by
    unfold Lp.owner
    rw [posm]
  have hPos : Lp.position w' t = Lp.position w t := by
    unfold Lp.position Lp.poolKey Posm.info Blanc.V4.filedUnder
    simp only [posm]
  rw [liq] at nonzero
  rw [hOwner, hPos]
  exact inv nonzero

/-- **The strengthened invariant reads the position manager's words and `p`'s liquidity word.** -/
theorem MintInv'.of_words {t : U256} {p : Pos} {read w w' : World} (inv : MintInv' t p read w)
    (posm : ∀ k, sload Posm.addr w' k = sload Posm.addr w k) (words : PosWordsAs p w w') :
    MintInv' t p read w' := by
  have liq : positionLiquidity w' p = positionLiquidity w p := by
    unfold positionLiquidity
    rw [words 0 (by decide)]
  refine ⟨inv.1.of_words posm words, fun nonzero => ?_⟩
  rw [liq] at nonzero
  have info : Posm.info w' t = Posm.info w t := posm _
  rw [info]
  exact inv.2 nonzero

/-- **The invariant reads only words**, so the carry's `rollback` rule holds of it. -/
theorem mintInv_readsWords (t : U256) (p : Pos) (read : World) : ReadsWords (MintInv' t p read) :=
  fun _ _ _ accounts inv => mintInv'_respect t p read _ _ (.of_storage (accounts _) (accounts _)) inv

/-! ## 3. The rules for a frame of the scope -/

namespace MintFrm

variable {t : U256} {p : Pos} {read : World} {L : List Item} {F : Frame.Run.Node}

/-- **`next`, in a frame not of the position manager** (c): the position manager's words are
kept; of the manager's, `p`'s are kept by `manager_next_posWords`, since the frame is no
`modifyLiquidity` the position manager sends. -/
theorem next_other (h : MintHyps t p read L) (frm : MintFrm L F)
    (recipient : F.start.context.recipient ≠ Posm.addr) {i : Nat} (c : NextAt F i)
    (upTo : SpineUpTo (MintInv' t p read) F i) : MintInv' t p read c.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have at_ : (Frame.Run.spine F.run)[i]? = some node := c.onSpine
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? at_
  have inv : MintInv' t p read c.r.state.world := upTo i (Nat.le_refl i) node at_
  have ctx : c.r.context = F.start.context := spine_context F.run node member
  refine inv.of_words (c.sload_other (frm.scope.posmCoded member) (by rw [ctx]; exact recipient)) ?_
  by_cases mgr : F.start.context.recipient = manager
  · exact manager_next_posWords h.owner h.apartM frm.scope mgr frm.finished
      (fun sel posm => (frm.notAction mgr posm).1 sel) c
  · exact fun _ _ => c.sload_other (frm.scope.managerCoded member) (by rw [ctx]; exact mgr) _

/-- **`halt`, in a frame not of the position manager** (c): the last instruction keeps both
contracts' storage. -/
theorem halt_other (frm : MintFrm L F) (recipient : F.start.context.recipient ≠ Posm.addr)
    {i : Nat} (c : HaltAt F i) (upTo : SpineUpTo (MintInv' t p read) F i) :
    ∀ e, c.out = .ok e → Frame.rawFinished c.out = true → MintInv' t p read e.state.world := by
  intro e out finished
  let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have inv : MintInv' t p read c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
  have ctx : c.r.context = F.start.context := spine_context F.run node member
  have posmS := c.storage_kept (protected_of_code (frm.scope.posmCoded member))
    (.inl (by rw [ctx]; exact recipient)) e out finished
  have safe : c.r.context.recipient ≠ manager ∨ c.r.getOp ≠ some (.halt .selfdestruct) := by
    by_cases mgr : F.start.context.recipient = manager
    · exact .inr (code_spine_safe (a := manager) (code := managerCode) frm.scope.facts.entered.pc
        frm.scope.facts.executes node member (by rw [ctx]; exact mgr)).1
    · exact .inl (by rw [ctx]; exact mgr)
  have mgrS := c.storage_kept (protected_of_code (frm.scope.managerCoded member)) safe e out finished
  exact mintInv'_respect t p read _ _ (.of_storage posmS mgrS) inv

/-- **`next`, in a callback a stranger sent** (e's callback case): the `onlyPoolManager` check comes
before every store (`callback_noSStore_of_notManager`), so the step keeps both contracts' words. -/
theorem next_strangerCallback (frm : MintFrm L F) (recipient : F.start.context.recipient = Posm.addr)
    (callback : entrySelector F = selCallbackEntry) {i : Nat} (c : NextAt F i)
    (upTo : SpineUpTo (MintInv' t p read) F i) : MintInv' t p read c.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have at_ : (Frame.Run.spine F.run)[i]? = some node := c.onSpine
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? at_
  have inv : MintInv' t p read c.r.state.world := upTo i (Nat.le_refl i) node at_
  have ctx : c.r.context = F.start.context := spine_context F.run node member
  have frame := frm.scope.posmFrame recipient
  have none := callback_noSStore_of_notManager callback frame frm.scope.facts.frameSized_core
    (frm.notCallback recipient callback)
  refine inv.of_words (fun k => ?_) (fun _ _ => c.sload_other (frm.scope.managerCoded member)
    (by rw [ctx, recipient]; exact CarryFrm.manager_ne_posm.symm) _)
  unfold sload
  exact congrArg U256.toNat (Blanc.Lift.next_sload_eq (.inl (frm.scope.posmCoded member)) c.stepped
    fun op _ _ => none node member ⟨op, _, _, rfl⟩)

/-- **`halt`, in a frame of the position manager** (e's halt): its code has no `SELFDESTRUCT`, so
a finished exit keeps the world's state (`finished_step_state`). -/
theorem halt_posm (frm : MintFrm L F) (recipient : F.start.context.recipient = Posm.addr)
    {i : Nat} (c : HaltAt F i) (upTo : SpineUpTo (MintInv' t p read) F i) :
    ∀ e, c.out = .ok e → Frame.rawFinished c.out = true → MintInv' t p read e.state.world := by
  intro e out finished
  let node : Frame.Run.Node := ⟨c.r, c.out, .halt c.stepped⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have inv : MintInv' t p read c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
  have frame := frm.scope.posmFrame recipient
  rcases e with ⟨o, s⟩ | ⟨o, s⟩ | ⟨o, s⟩
  · have stepped : step c.r = .ok (.exit (.finished o s)) := by
      have h0 := c.stepped
      rw [out] at h0
      exact h0
    have state : s.world.state = c.r.state.world.state :=
      (finished_step_state (frame.not_selfdestruct member) stepped).1
    refine mintInv'_respect t p read _ _ (SameBooks.of_storage ?_ ?_) inv <;>
      exact congrArg (fun st : State => (st.get _).storage) state
  · rw [out] at finished
    cases finished
  · rw [out] at finished
    cases finished

/-- **`callDone`**: a call that finished at entry keeps the two contracts' storage, and starts
where the invariant holds. -/
theorem callDone (frm : MintFrm L F) {i : Nat} (c : DoneAt F i) (upTo : SpineUpTo (MintInv' t p read) F i) :
    MintInv' t p read c.state.world ∧ MintSeen t p read c.item := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
  have member : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have inv : MintInv' t p read c.r.state.world := upTo i (Nat.le_refl i) node c.onSpine
  obtain ⟨-, kept⟩ := c.kept
  have kp := kept Posm.addr (.inr (frm.scope.posmCoded member))
  have km := kept manager (.inr (frm.scope.managerCoded member))
  refine ⟨mintInv'_respect t p read _ _ (.of_storage kp.storage km.storage) inv, ?_⟩
  have same : SameBooks c.r.state.world c.f.enteredWorld :=
    ⟨callDone_entry_words (a := Posm.addr) (n := node) rfl,
      callDone_entry_words (a := manager) (n := node) rfl⟩
  exact fun _ _ => mintInv'_respect t p read _ _ same inv

/-- **`enter`**: a call's child starts where the invariant holds. -/
theorem enter (frm : MintFrm L F) {i : Nat} (c : RanAt F i) (upTo : SpineUpTo (MintInv' t p read) F i) :
    MintInv' t p read c.cr.state.world :=
  mintInv'_respect t p read _ _
    ⟨(callRan_entry_words (n := c.node) rfl (frm.scope.posmCoded c.node_mem)).1,
      (callRan_entry_words (n := c.node) rfl (frm.scope.managerCoded c.node_mem)).1⟩
    (upTo i (Nat.le_refl i) c.node c.onSpine)

/-- **`returned`**: a kept call returns its child's exit world's storage of the two contracts. -/
theorem returned (frm : MintFrm L F) {i : Nat} (c : RanAt F i) (kept : succeeded c.made.result = true)
    (exits : ∀ e, c.raw = .ok e → MintInv' t p read e.state.world) : MintInv' t p read c.state.world := by
  obtain ⟨e, rawEq, keptP⟩ := c.returned_kept (frm.scope.posmCoded c.node_mem) kept
  obtain ⟨e', rawEq', keptM⟩ := c.returned_kept (frm.scope.managerCoded c.node_mem) kept
  rw [rawEq] at rawEq'
  cases rawEq'
  exact mintInv'_respect t p read _ _ (.of_storage keptP.storage keptM.storage) (exits e rawEq)

/-- **`descend`**: the child of a kept call that runs no request shell is a frame the carry
examines. A position-manager child sent by the manager has a manager parent (`multicall` is never
sent by the manager); a callback that parent sends makes it a manager frame entered with `unlock`
by the position manager, which the parent is not. A manager child sent by the position manager has
a position-manager parent, which runs no shell and is no callback from the manager: a stranger's
callback calls nothing (`callback_spawnsFromManager`), and every other entry sends neither
`modifyLiquidity` nor `unlock` (`posm_quiet_off_requests`). -/
theorem descend (h : MintHyps t p read L) (frm : MintFrm L F) {i : Nat} (c : RanAt F i)
    (kept : succeeded c.made.result = true) (notJumped : ¬ MintJumped c.made) :
    MintFrm L c.childNode := by
  have member := c.node_mem
  have ctxChild : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
  have ctxP : c.r.context = F.start.context := spine_context F.run c.node member
  have scopeC := frm.scope.child h.runs c kept
  have noGas : c.r.context.block.rules.stateGas = none := by
    rw [ctxP]
    exact frm.scope.facts.noStateGas
  obtain ⟨op, hop, route⟩ := step_spawn_callerRoute c.stepped noGas
  rw [ctxP] at route
  have senderC : senderOf c.childNode = c.f.message.context.caller := by
    change c.cr.context.caller = _
    rw [ctxChild]
  have recipientC : c.childNode.start.context.recipient = c.f.message.context.recipient := by
    change c.cr.context.recipient = _
    rw [ctxChild]
  have selC : entrySelector c.childNode = calldataSelector c.f.message.context.calldata := by
    change calldataSelector c.cr.context.calldata = _
    rw [ctxChild]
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
  have managerParent : c.f.message.context.recipient = Posm.addr →
      c.f.message.context.caller = manager → F.start.context.recipient = manager := by
    intro recipient sender
    rcases route with callerEq | ⟨hd, callerEq, recipEq⟩
    · rw [← callerEq]
      exact sender
    · have posm : F.start.context.recipient = Posm.addr := recipEq.symm.trans recipient
      exact absurd (delegateMulticall hd posm) (frm.notMulticall posm (callerEq.symm.trans sender))
  have posmParent : c.f.message.context.recipient = manager →
      c.f.message.context.caller = Posm.addr → F.start.context.recipient = Posm.addr := by
    intro recipient sender
    rcases route with callerEq | ⟨hd, -, recipEq⟩
    · rw [← callerEq]
      exact sender
    · exact absurd (recipEq.symm.trans recipient) (delegateManager hd)
  refine ⟨scopeC, Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept),
    ?_, ?_, ?_, ?_⟩
  · change ¬ ShellCall c.cr.context
    rw [ctxChild]
    exact notJumped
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
    have mgr := managerParent recipient sender
    obtain ⟨unlockSel, recipEq⟩ := h.callsBack c.made _ _ (frm.scope.item_mem c) c.r.context rfl
      (by rw [ctxP]; exact mgr) (by rw [ctxP]; exact frm.scope.facts.executes mgr) sel
    rw [ctxP] at unlockSel recipEq
    exact (frm.notAction mgr (recipEq.symm.trans recipient)).2 unlockSel
  · intro recipient sender
    rw [recipientC] at recipient
    rw [senderC] at sender
    have posm := posmParent recipient sender
    have frame := frm.scope.posmFrame posm
    rw [selC]
    by_cases callback : entrySelector F = selCallbackEntry
    · exact absurd (callback_spawnsFromManager callback frame frm.scope.facts.frameSized_core c.node _
        member c.nodeSpawn) (frm.notCallback posm callback)
    · have notRow : entrySelector F ∉ rowB2ef := by
        simp only [rowB2ef, List.mem_cons, List.not_mem_nil, or_false]
        rintro (sel | sel | sel)
        · exact frm.notShell ⟨posm, show entrySelector F ∈ shellSelectors by
            rw [sel]; exact List.mem_cons_self⟩
        · exact frm.notShell ⟨posm, show entrySelector F ∈ shellSelectors by
            rw [sel]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
        · exact callback sel
      have quiet := (posm_quiet_off_requests F notRow frame).2 c.node _ member c.nodeSpawn recipient
      exact quiet

end MintFrm

/-- **The mint carry** (the frame-level lemma): the `SpineCarry` rules for `MintInv' t p read` over the
frames `MintFrm` admits, jumping the request shells. -/
theorem mintCarry {t : U256} {p : Pos} {read : World} {L : List Item} (h : MintHyps t p read L) :
    SpineCarry (MintFrm L) MintJumped (MintInv' t p read) (MintSeen t p read) where
  instruction := fun _ _ _ => trivial
  next := by
    intro F i c frm upTo
    by_cases recipient : F.start.context.recipient = Posm.addr
    · exact h.posmNext c frm recipient upTo
    · exact frm.next_other h recipient c upTo
  halt := by
    intro F i c frm upTo
    by_cases recipient : F.start.context.recipient = Posm.addr
    · exact h.posmHalt c frm recipient upTo
    · exact frm.halt_other recipient c upTo
  callDone := fun c frm upTo => frm.callDone c upTo
  enter := fun c frm upTo => frm.enter c upTo
  rollback := fun c _ upTo failed =>
    c.rollback_of_words (mintInv_readsWords t p read) failed (upTo _ (Nat.le_refl _) c.node c.onSpine)
  jumped := fun frm mem jump kept inv =>
    ⟨h.request _ _ _ (frm.scope.listed _ mem) jump kept inv,
      h.nested _ _ _ (frm.scope.listed _ mem) jump kept⟩
  descend := fun c frm _ _ kept notJumped => frm.descend h c kept notJumped
  returned := fun c frm _ kept _ exits => frm.returned c kept exits
  callSeen := fun _ _ _ entry _ => fun _ _ => entry

/-! ## 4. A recorded root and a block -/

/-- **The mint carry over a recorded root.** A kept root running a request shell is jumped; any
other root's frame, if kept, is one the carry examines: its sender is neither contract. -/
theorem mintRootRule {hist : History} {t : U256} {p : Pos} {read : World} {block : Block.Run hist.cfg}
    (inHistory : block ∈ hist.runs) (h : MintHyps t p read (blockDid block)) :
    RootRule block (MintInv' t p read) fun root => ∀ x ∈ everywhere [executionDid root], MintSeen t p read x := by
  intro root inBlock codeP codeM entry notP notM atCheckpoint
  obtain ⟨atEntry, settles⟩ := root_books codeP codeM entry
  have started : MintInv' t p read root.running.state.world := mintInv'_respect t p read _ _ atEntry atCheckpoint
  have ctx : root.running.context = root.frame.message.context := (Frame.enterWith_run entry).2.1
  have seenRoot : MintSeen t p read (executionDid root) := fun _ _ => started
  by_cases jump : succeeded root.settled = true ∧ ShellCall root.frame.message.context
  · obtain ⟨kept, shell⟩ := jump
    have mem := root_mem_blockDid inBlock kept
    refine ⟨h.request _ _ _ mem shell kept started, fun x member => ?_⟩
    rcases (mem_everywhere_executionDid_kept kept).mp member with rfl | inner
    · exact seenRoot
    · exact h.nested _ _ _ mem shell kept x inner
  · have sender : senderOf (rootNode root) = root.frame.message.context.caller := by
      change root.running.context.caller = _
      rw [ctx]
    refine (mintCarry h).rootKept root (fun kept => ?_) atCheckpoint
      (fun inv => mintInv'_respect t p read _ _ atEntry inv)
      (fun kept exits => by
        obtain ⟨e, out, same⟩ := settles kept
        exact mintInv'_respect t p read _ _ same (exits e out))
      (fun _ _ => seenRoot)
    refine ⟨ScopeFrame.ofRoot inHistory inBlock codeP codeM kept, root_finished kept, ?_, ?_, ?_, ?_⟩
    · change ¬ ShellCall root.running.context
      rw [ctx]
      exact fun shell => jump ⟨kept, shell⟩
    · intro _ isManager
      exact absurd (sender.symm.trans isManager) notM
    · intro _ _ isManager
      exact absurd (sender.symm.trans isManager) notM
    · intro _ isPosm
      exact absurd (sender.symm.trans isPosm) notP

/-- **The mint carry over one block**: from the invariant where block `n` ends, the invariant
where block `n + 1` ends, and every item block `n + 1` did is seen. -/
theorem mintBlock {hist : History} {t : U256} {p : Pos} {read : World} (n : Nat) (inHist : n + 1 < hist.runs.length)
    (forks : UnderManagerForks hist) (codes : CodesAt (hist.runs[n]'(Nat.lt_of_succ_lt inHist)).post.state)
    (h : MintHyps t p read (blockDid hist.runs[n + 1]))
    (inv : MintInv' t p read (stateWorld (hist.runs[n]'(Nat.lt_of_succ_lt inHist)).post.state)) :
    MintInv' t p read (stateWorld hist.runs[n + 1].post.state) ∧
      ∀ x ∈ everywhere (blockDid hist.runs[n + 1]), MintSeen t p read x := by
  have inHistory : hist.runs[n + 1] ∈ hist.runs := List.getElem_mem _
  have fork := codePersistsFork_of_mem (forks _ inHistory)
  have parent := consecutive_block_boundary hist.isHistory n inHist
  rw [parent] at codes inv
  obtain ⟨⟨-, after⟩, roots⟩ := block_books fork (mintInv'_respect t p read) (mintRootRule inHistory h)
    ⟨codes, inv⟩
  exact ⟨after, seen_blockDid roots⟩

/-! ## 5. The obligations and the history carry -/

/-- **The context the obligations are read in**: `MintInvCarried`'s premises, for token `t` and
the position `p` its record names at `read`, a position of the position manager at salt `t`. -/
structure MintCtx (hist : History) (freshAt posmFreshAt readAt : Nat) (read : World) (t : U256)
    (p : Pos) : Prop where
  forks : UnderManagerForks hist
  placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt
  empty : ManagerEmptyForPosmAt hist posmFreshAt
  noZero : ∀ blk ∈ hist.runs.drop (posmFreshAt + 1), NoCallFromZero (blockDid blk)
  apart : PositionSlotsApart hist read t (Lp.owner read t)
  record : Lp.position read t = p
  owner : p.owner = Posm.addr
  salt : p.salt = t

/-- **The obligations of the mint carry**, over every block after `max freshAt posmFreshAt`:
(a) `request` and (e) `posmNext`, in `MintHyps`' forms. ((b) is `mint_nested`; (e)'s halt is
`MintFrm.halt_posm`.) -/
structure MintCarryObligations : Prop where
  request : ∀ (hist : History) (freshAt posmFreshAt readAt : Nat) (read : World) (t : U256) (p : Pos),
    MintCtx hist freshAt posmFreshAt readAt read t p →
    ∀ blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1), ∀ made inside after,
    Item.call made inside after ∈ everywhere (blockDid blk) → ShellCall made.message.context →
    succeeded made.result = true → MintInv' t p read made.start → MintInv' t p read after
  posmNext : ∀ (hist : History) (freshAt posmFreshAt readAt : Nat) (read : World) (t : U256) (p : Pos),
    MintCtx hist freshAt posmFreshAt readAt read t p →
    ∀ blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1),
    ∀ {F : Frame.Run.Node} {i : Nat} (c : NextAt F i), MintFrm (blockDid blk) F →
    F.start.context.recipient = Posm.addr → entrySelector F ≠ selCallbackEntry →
    SpineUpTo (MintInv' t p read) F i → MintInv' t p read c.state.world

/-- **At the end of block `freshAt`, the manager records no liquidity for a position under its
hash premise**: the fee statement's first part at the block's end, the first moment, before which
nothing is replayed. -/
theorem positionLiquidity_freshAt {hist : History} (forks : UnderManagerForks hist) {freshAt : Nat}
    (fresh : FreshAtBlockEnd hist freshAt) {p : Pos} (noCollision : NoSlotCollision hist p.readPre.toFinset)
    (inHist : freshAt < hist.runs.length) :
    positionLiquidity (stateWorld hist.runs[freshAt].post.state) p = 0 := by
  obtain ⟨liquidity, -, -⟩ := v4_fees_owed_headline_native hist forks p .token0 freshAt fresh noCollision
  have atBase := liquidity _ _ (momentsOnPool_blockEndPlace hist p.key freshAt freshAt (Nat.le_refl _) inHist)
  have first : blockEndPlace hist p.key freshAt freshAt = 0 := by
    unfold blockEndPlace
    rw [Nat.sub_self, List.take_zero, List.map_nil, List.sum_nil]
  rw [first] at atBase
  unfold replayedLiquidity at atBase
  rw [List.take_zero, List.map_nil, List.sum_nil] at atBase
  exact Int.ofNat_eq_zero.mp atBase

/-- **The base of the carry**: the invariant holds at the end of block `max freshAt posmFreshAt`. -/
theorem mintInv_base_max {hist : History} {freshAt posmFreshAt readAt : Nat} {read : World} {t : U256}
    {p : Pos} (ctx : MintCtx hist freshAt posmFreshAt readAt read t p) :
    ∃ inHist : max freshAt posmFreshAt < hist.runs.length,
      MintInv' t p read (stateWorld hist.runs[max freshAt posmFreshAt].post.state) := by
  obtain ⟨⟨⟨freshIn, -⟩, ⟨posmIn, -⟩⟩, -, -⟩ := ctx.placed
  refine ⟨Nat.max_lt.mpr ⟨freshIn, posmIn⟩, ?_⟩
  suffices zero : positionLiquidity (stateWorld (hist.runs[max freshAt posmFreshAt]'
      (Nat.max_lt.mpr ⟨freshIn, posmIn⟩)).post.state) p = 0 from
    ⟨fun nonzero => absurd zero nonzero, fun nonzero => absurd zero nonzero⟩
  by_cases le : freshAt ≤ posmFreshAt
  · obtain ⟨_, zero⟩ := ctx.empty
    have pEq : p = ⟨p.key, Posm.addr, p.lo, p.hi, p.salt⟩ := by
      have o := ctx.owner
      cases p
      simp only at o ⊢
      rw [o]
    simp only [Nat.max_eq_right le]
    rw [pEq]
    exact zero _ _ _ _
  · have noCollision : NoSlotCollision hist p.readPre.toFinset := by
      rw [← ctx.record]
      exact noSlotCollision_of_positionSlotsApart ctx.apart
    simp only [Nat.max_eq_left (Nat.le_of_lt (Nat.lt_of_not_le le))]
    exact positionLiquidity_freshAt ctx.forks ctx.placed.1.1 noCollision freshIn

/-- A kept call that ran a frame of the scope ran code. -/
theorem ReachedFrame.ranCode {L : List Item} {made : Call} {inside : List Item} {after : World}
    {G : Frame.Run.Node} (reached : ReachedFrame L made inside after G) : made.ranCode = true := by
  rcases reached.via with ⟨F, i, c, -, -, item⟩ | ⟨root, -, rfl, -⟩
  · simp only [RanAt.item, Item.call.injEq] at item
    rw [← item.1]
    rfl
  · rfl

/-- **(b): inside a kept request shell of a block after `max freshAt posmFreshAt`, no kept call
runs a request shell**, so every item there is seen. The shell's sender is nonzero
(`NoCallFromZero`), so it holds the lock below the shell (`shell_lockHeld`), and a kept call
entered under a nonzero holder runs no shell; every kept call to the position manager there ran
code (`call_reached`, `ReachedFrame.ranCode`). -/
theorem mint_nested {hist : History} {freshAt posmFreshAt readAt : Nat} {read : World} {t : U256}
    {p : Pos} (ctx : MintCtx hist freshAt posmFreshAt readAt read t p) {blk : Block.Run hist.cfg}
    (member : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1)) {made : Call} {inside : List Item}
    {after : World} (hm : Item.call made inside after ∈ everywhere (blockDid blk))
    (shell : ShellCall made.message.context) (kept : succeeded made.result = true) :
    ∀ x ∈ everywhere inside, MintSeen t p read x := by
  have placedMax : ContractsInPlaceBy hist freshAt posmFreshAt (max freshAt posmFreshAt) :=
    ⟨ctx.placed.1, Nat.le_max_left _ _, Nat.le_max_right _ _⟩
  have memberP : blk ∈ hist.runs.drop (posmFreshAt + 1) := by
    obtain ⟨j, hj, later, rfl⟩ := exists_getElem_of_mem_drop member
    exact getElem_mem_drop hj (by omega)
  obtain ⟨runs, -, reach⟩ := call_reached ctx.forks placedMax member
  obtain ⟨G, reached⟩ := reach made inside after hm (.inr shell.1) kept
  have recipient : G.start.context.recipient = Posm.addr := by rw [← reached.context]; exact shell.1
  have entry : entrySelector G ∈ shellSelectors := by
    unfold entrySelector
    rw [← reached.context]
    exact shell.2
  have nonzero : senderOf G ≠ 0 := by
    have runsPosm : Lp.RunsPosm made.message.context :=
      ⟨shell.1, by rw [reached.context]; exact reached.scope.posmExec recipient⟩
    unfold senderOf
    rw [← reached.context]
    exact ctx.noZero blk memberP made inside after hm runsPosm
  have held := shell_lockHeld runs reached.scope recipient entry nonzero
  intro x mem
  rw [reached.insideEq] at mem
  rcases x with _ | ⟨made', inside', after'⟩
  · trivial
  · intro kept' shell'
    have listed := reached.scope.listed _ mem
    obtain ⟨G', reached'⟩ := reach made' inside' after' listed (.inr shell'.1) kept'
    exact absurd shell' ((held _ mem reached'.ranCode).2 kept')

/-- **The block hypotheses**, for a block after `max freshAt posmFreshAt`, from the context and the
obligations. -/
theorem mintHyps_of {hist : History} {freshAt posmFreshAt readAt : Nat} {read : World} {t : U256}
    {p : Pos} (obl : MintCarryObligations) (ctx : MintCtx hist freshAt posmFreshAt readAt read t p)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1)) :
    MintHyps t p read (blockDid blk) := by
  have inHist : blk ∈ hist.runs := List.mem_of_mem_drop member
  obtain ⟨j, hj, later, rfl⟩ := exists_getElem_of_mem_drop member
  have memP : hist.runs[j] ∈ hist.runs.drop (posmFreshAt + 1) := getElem_mem_drop hj (by omega)
  have memF : hist.runs[j] ∈ hist.runs.drop (freshAt + 1) := getElem_mem_drop hj (by omega)
  have apartM : ManagerApartIn (blockDid hist.runs[j]) p := by
    rw [← ctx.record]
    exact managerApart_of_block inHist ctx.apart.1
  exact
    { runs := codeStaysStatement posmDelegatesToSelf hist freshAt posmFreshAt readAt ctx.forks ctx.placed
        (posmCodeHeldStatement hist freshAt posmFreshAt readAt ctx.forks ctx.placed) _ memP
      callsBack := managerCallbackStatement hist freshAt posmFreshAt readAt ctx.forks ctx.placed _ memF
      owner := ctx.owner
      apartM := apartM
      request := obl.request hist freshAt posmFreshAt readAt read t p ctx _ member
      nested := fun _ _ _ hm shell kept => mint_nested ctx member hm shell kept
      posmNext := fun {F} {_} c frm recipient upTo => by
        by_cases callback : entrySelector F = selCallbackEntry
        · exact frm.next_strangerCallback recipient callback c upTo
        · exact obl.posmNext hist freshAt posmFreshAt readAt read t p ctx _ member c frm recipient callback
            upTo
      posmHalt := fun c frm recipient upTo => frm.halt_posm recipient c upTo }

/-- **The history carry**: from the base, the invariant holds at the end of every later block, and
every item such a block did is seen. -/
theorem mintInv_history {hist : History} {freshAt posmFreshAt readAt : Nat} {read : World} {t : U256}
    {p : Pos} (obl : MintCarryObligations) (ctx : MintCtx hist freshAt posmFreshAt readAt read t p) :
    ∀ k (inHist : max freshAt posmFreshAt + k < hist.runs.length),
      MintInv' t p read (stateWorld hist.runs[max freshAt posmFreshAt + k].post.state) := by
  have persists : ∀ r ∈ hist.runs, CodePersistsFork r.fork :=
    fun r member => codePersistsFork_of_mem (ctx.forks r member)
  obtain ⟨⟨⟨freshIn, freshM⟩, ⟨posmIn, freshP⟩⟩, -, -⟩ := ctx.placed
  intro k
  induction k with
  | zero =>
    intro inHist
    obtain ⟨_, base⟩ := mintInv_base_max ctx
    exact base
  | succ k ih =>
    intro inHist
    have lt : max freshAt posmFreshAt + k < hist.runs.length := by omega
    have codes : CodesAt (hist.runs[max freshAt posmFreshAt + k]'lt).post.state :=
      ⟨(isHistory_code_cancun hist.isHistory persists Posm.code_size_ne Posm.code_not_designator
          posmFreshAt posmIn freshP.1).1 _ _ (by omega),
        (isHistory_code_cancun hist.isHistory persists managerCode_size_ne Owed.managerCode_not_designator
          freshAt freshIn freshM.1).1 _ _ (by omega)⟩
    have member : hist.runs[max freshAt posmFreshAt + k + 1] ∈ hist.runs.drop (max freshAt posmFreshAt + 1) :=
      getElem_mem_drop inHist (by omega)
    exact (mintBlock (max freshAt posmFreshAt + k) inHist ctx.forks codes (mintHyps_of obl ctx member)
      (ih lt)).1

/-- **Every kept request shell of a block after `max freshAt posmFreshAt` starts where the invariant
holds.** -/
theorem mintSeen_history {hist : History} {freshAt posmFreshAt readAt : Nat} {read : World} {t : U256}
    {p : Pos} (obl : MintCarryObligations) (ctx : MintCtx hist freshAt posmFreshAt readAt read t p)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1)) :
    ∀ x ∈ everywhere (blockDid blk), MintSeen t p read x := by
  have persists : ∀ r ∈ hist.runs, CodePersistsFork r.fork :=
    fun r member => codePersistsFork_of_mem (ctx.forks r member)
  obtain ⟨j, hj, later, rfl⟩ := exists_getElem_of_mem_drop member
  obtain ⟨k, rfl⟩ : ∃ k, j = max freshAt posmFreshAt + k + 1 := ⟨j - (max freshAt posmFreshAt + 1), by omega⟩
  have lt : max freshAt posmFreshAt + k < hist.runs.length := by omega
  obtain ⟨⟨⟨freshIn, freshM⟩, ⟨posmIn, freshP⟩⟩, -, -⟩ := ctx.placed
  have codes : CodesAt (hist.runs[max freshAt posmFreshAt + k]'lt).post.state :=
    ⟨(isHistory_code_cancun hist.isHistory persists Posm.code_size_ne Posm.code_not_designator
        posmFreshAt posmIn freshP.1).1 _ _ (by omega),
      (isHistory_code_cancun hist.isHistory persists managerCode_size_ne Owed.managerCode_not_designator
        freshAt freshIn freshM.1).1 _ _ (by omega)⟩
  exact (mintBlock (max freshAt posmFreshAt + k) hj ctx.forks codes (mintHyps_of obl ctx member)
    (mintInv_history obl ctx k lt)).2

/-- An action request's selector is a request shell's. -/
theorem actionsRequest_shell (entry : Entry) (acts : List PosmAction) :
    calldataSelector (actionsRequest entry acts) ∈ shellSelectors := by
  cases entry with
  | withoutUnlock =>
    rw [actionsRequest, calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    exact List.mem_cons_of_mem _ (List.mem_singleton.mpr (by decide +kernel))
  | unlocking deadline =>
    rw [actionsRequest, List.append_assoc, List.append_assoc,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    exact List.mem_cons.mpr (.inl (by decide +kernel))

/-- **`MintInvCarried` from the obligations.** -/
theorem mintInvCarried_of_obligations (obl : MintCarryObligations) : MintInvCarried := by
  intro hist freshAt posmFreshAt readAt forks placed empty noZero read t apart key lo hi record blk member
    made inside after hm posm entry acts request kept _
  have ctx : MintCtx hist freshAt posmFreshAt readAt read t ⟨key, Posm.addr, lo, hi, t⟩ :=
    ⟨forks, placed, empty, noZero, apart, record, rfl, rfl⟩
  have memberMax : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1) := by
    obtain ⟨j, hj, later, rfl⟩ := exists_getElem_of_mem_drop member
    exact getElem_mem_drop hj (by have := placed.2; omega)
  have shell : ShellCall made.message.context := ⟨posm.1, by rw [request]; exact actionsRequest_shell entry acts⟩
  exact (mintSeen_history obl ctx memberMax _ hm kept shell).1

end Blanc.V4.Proof
