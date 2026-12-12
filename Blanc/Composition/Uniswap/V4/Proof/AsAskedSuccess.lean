import Blanc.Chain.SpawnFinished
import Blanc.Uniswap.V4.Proof.F7BeforeHook
import Blanc.Composition.Uniswap.V4.Proof.IntegrityBlockCarryFrame
import Blanc.Composition.Uniswap.V4.Proof.IntegrityUnlockForwards
import Blanc.Composition.Uniswap.V4.Proof.IntegrityManagerForwards
import Blanc.Lift.UniswapV4.PoolManager.UnlockEntry
import Blanc.Lift.UniswapV4.PositionManager.CallSites

/-!
# The success chain of an addition or removal request (WP1, lemma (ii) and the chain)

Goal `blanc-uniswap-line-v1`, WP1 of the additions/removals proof plan (§3). A finished frame of the
position manager entered with `modifyLiquidities` whose `unlock` call succeeded
(`UnlockSucceeds`) reaches, by two successful calls that ran code, a finished frame of the position
manager entered with the callback request:

* `enter_not_done_of_big`: a child whose code address is its recipient, at or above `0x200`, is
  not entered to a success at once (`enter_done_small`);
* `modifyFrame_spawn_route`: the request frame's one call (`0x21ba`) is a `CALL`;
* `unlockHop` (H4 and the success links): the `unlock` call is a `RanAt` of the request frame whose
  child, a frame of the manager in the scope, finished with `unlockRequest acts`; within it, the
  `unlockCallback` call is a `RanAt` whose child, a frame of the position manager in the scope sent
  by the manager with no value, finished with `callbackRequest acts` (`lemma (i)`,
  `spawn_ranAt`, twice, with `manager_unlock_callback` and `ManagerForwardsTo`).

`UnlockSucceeds` is the walk fact from `0x21bb` (a failed `unlock` reverts the request frame); it is
proved for a finished request frame by `modifyLiquidities_unlock_ok` (`Proof/AsAskedUnlockWalk.lean`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.Lift

/-! ## Children entered at once -/

/-- A child whose code address is its recipient unless precompiles are disabled, with a recipient at
or above `0x200`, is not entered to a successful result at once. -/
theorem enter_not_done_of_big {f : Frame}
    (route : f.message.disablePrecompiles = false → f.message.codeAddress = some f.message.context.recipient)
    (big : 0x200 ≤ f.message.context.recipient.toU256.toNat) : ∀ res, enter f ≠ .done (.ok res) :=
  fun _ he => absurd (enter_done_small route he) (by omega)

theorem manager_big : 0x200 ≤ manager.toU256.toNat := by decide +kernel

theorem posm_big : 0x200 ≤ Posm.addr.toU256.toNat := by decide +kernel

/-! ## The request frame's call -/

theorem selModifyLiquidities_eq : selModifyLiquidities = 0xdd46508f := by decide +kernel

/-- The request frame's selector word, as the call-site walk reads it. -/
theorem modifyFrame_word {F : Frame.Run.Node} (sel : entrySelector F = selModifyLiquidities) :
    Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      UniswapV4.PositionManager.CallSites.modifyLiquiditiesSel := by
  rw [selModifyLiquidities_eq] at sel
  have word := UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0xdd46508f : Nat).toU256 = UniswapV4.PositionManager.CallSites.modifyLiquiditiesSel by
    decide +kernel] at word
  exact word

/-- **The request frame's one call is a `CALL`** (at `0x21ba`), so its child runs its recipient's code
unless precompiles are disabled. -/
theorem modifyFrame_spawn_route {F x : Frame.Run.Node} {sp : Spawn} (frame : PosmFrame F)
    (sel : entrySelector F = selModifyLiquidities) (hx : x ∈ Frame.Run.spine F.run)
    (hsp : nodeSpawn x = some sp) :
    sp.child.message.disablePrecompiles = false →
      sp.child.message.codeAddress = some sp.child.message.context.recipient := by
  have pc := UniswapV4.PositionManager.CallSites.modifyLiquidities_spawn_at_unlock frame.code
    frame.entered.pc frame.entered.stack (modifyFrame_word sel) hx hsp
  have hctx : x.start.context = F.start.context := spine_context_of_mem hx
  have hop : x.start.context.code.getOp x.start.pc = some (.next (.message .call)) := by
    rw [hctx, frame.code, pc]
    exact UniswapV4.PositionManager.CallSites.op_next (by decide +kernel)
  obtain ⟨_, step⟩ := message_spawn_of_nodeSpawn hop hsp
  exact call_spawn_codeAddress (by rw [hctx]; exact frame.noStateGas) step

/-! ## The chain -/

/-- **The `unlock` call of the request frame succeeded**: a node of the frame's spine sends the
manager `unlock` and its result is a success. The walk from `0x21bb` gives it for a finished
`modifyLiquidities` frame (lemma (ii)). -/
def UnlockSucceeds (F : Frame.Run.Node) : Prop :=
  ∃ x ∈ Frame.Run.spine F.run, ∃ sp, nodeSpawn x = some sp ∧
    sp.child.message.context.recipient = manager ∧
    calldataSelector sp.child.message.context.calldata = selUnlockSent ∧
    ∃ out gl sg w sub tr, sp.result = .ok (.success out gl sg w sub tr)

/-- A frame of the scope running as the manager is a manager frame. -/
theorem ScopeFrame.managerFrame {L : List Item} {F : Frame.Run.Node} (h : ScopeFrame L F)
    (recipient : F.start.context.recipient = manager) : ManagerFrame F :=
  ⟨beq_iff_eq.mpr recipient, h.facts.executes recipient, h.facts.entered, h.facts.noStateGas⟩

/-- **The callback hop**: within a manager frame `M` of the scope, entered with `unlockRequest acts`
by the position manager, that finished, the `unlockCallback` call is a call `cb` of `M` whose child
ran code and finished: a frame of the scope running the position manager, sent by the manager with
no value and with `callbackRequest acts`, its result kept. -/
theorem callbackHop {L : List Item} {M : Frame.Run.Node} (scope : ScopeFrame L M)
    (runs : PosmCodeRunsIn L) (forwards : ManagerForwardsTo L)
    (recipient : M.start.context.recipient = manager) (sender : M.start.context.caller = Posm.addr)
    (finished : Frame.rawFinished M.exit = true) {acts : List PosmAction}
    (request : M.start.context.calldata = unlockRequest acts) :
    ∃ (j : Nat) (cb : RanAt M j), cb.f.message.context.recipient = Posm.addr ∧
      cb.f.message.context.caller = manager ∧ cb.f.message.context.value = 0 ∧
      cb.f.message.context.calldata = callbackRequest acts ∧ succeeded cb.made.result = true ∧
      Frame.rawFinished cb.childNode.exit = true ∧ ScopeFrame L cb.childNode ∧ PosmFrame cb.childNode := by
  have frame := scope.managerFrame recipient
  have sized := scope.facts.frameSized_core
  have entry : UniswapV4.PoolManager.managerSelectorWord M.start.context = Nat.toU256 0x48c89491 := by
    have sel : calldataSelector M.start.context.calldata = 0x48c89491 := by
      rw [request, unlockRequest, List.append_assoc,
        calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
      decide +kernel
    exact UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  obtain ⟨-, -, site, sp, resumed, pre, spawn, kind, caller, target, value, cd, -, -, -, -, gas, meter, sub, trail, result⟩ :=
    UniswapV4.PoolManager.manager_unlock_callback frame finished sized entry
  have member : site ∈ Frame.Run.spine M.run :=
    pre.suffix.subset (List.mem_of_getElem? (spine_zero site.run))
  have toPosm : sp.child.message.context.recipient = Posm.addr := target.trans sender
  obtain ⟨j, cb, node, f, res, kept, done⟩ := spawn_ranAt member spawn finished
    (enter_not_done_of_big (managerFrame_spawn_route frame member spawn) (toPosm ▸ posm_big))
    ⟨_, _, _, _, _, _, result⟩
  rw [← f] at toPosm caller value cd
  have child := scope.child runs cb kept
  have ctx : cb.childNode.start.context = cb.f.message.context := Frame.enter_run_context cb.entered
  have childRecipient : cb.childNode.start.context.recipient = Posm.addr := by rw [ctx]; exact toPosm
  have callerCtx : cb.r.context = M.start.context := by
    exact spine_context_of_mem cb.node_mem
  have fwd := (forwards cb.made (if succeeded cb.made.result then did cb.child else []) cb.state.world
    (scope.item_mem cb) cb.r.context rfl (by rw [callerCtx]; exact recipient)
    (by rw [callerCtx]; exact frame.code)).1 acts (by rw [callerCtx]; exact request)
    (by change calldataSelector cb.f.message.context.calldata = selCallbackEntry; rw [cd]; decide +kernel)
  refine ⟨j, cb, toPosm, ?_, value, fwd, kept, done, child, child.posmFrame childRecipient⟩
  rw [caller, recipient]

/-- **The unlocking hop** (H4 with the success links): a finished frame of the scope running the
position manager, entered with the plain request `actionsRequest (.unlocking deadline) acts`, whose
`unlock` succeeded, has a call `u` whose child ran code and finished: a manager frame of the scope,
sent by the position manager with `unlockRequest acts`; and within it the `unlockCallback` call `cb`
(`callbackHop`). -/
theorem unlockHop {L : List Item} {F : Frame.Run.Node} (scope : ScopeFrame L F)
    (runs : PosmCodeRunsIn L) (forwards : ManagerForwardsTo L)
    (recipient : F.start.context.recipient = Posm.addr) (finished : Frame.rawFinished F.exit = true)
    {deadline : Nat} {acts : List PosmAction}
    (request : F.start.context.calldata = actionsRequest (.unlocking deadline) acts)
    (unlockOk : UnlockSucceeds F) :
    ∃ (i : Nat) (u : RanAt F i), u.f.message.context.recipient = manager ∧
      u.f.message.context.caller = Posm.addr ∧ u.f.message.context.calldata = unlockRequest acts ∧
      succeeded u.made.result = true ∧ Frame.rawFinished u.childNode.exit = true ∧
      ScopeFrame L u.childNode ∧ ManagerFrame u.childNode ∧
      ∃ (j : Nat) (cb : RanAt u.childNode j), cb.f.message.context.recipient = Posm.addr ∧
        cb.f.message.context.caller = manager ∧ cb.f.message.context.value = 0 ∧
        cb.f.message.context.calldata = callbackRequest acts ∧ succeeded cb.made.result = true ∧
        Frame.rawFinished cb.childNode.exit = true ∧ ScopeFrame L cb.childNode ∧
        PosmFrame cb.childNode := by
  have frame := scope.posmFrame recipient
  have sel : entrySelector F = selModifyLiquidities := by
    unfold entrySelector
    rw [request, actionsRequest, List.append_assoc, List.append_assoc,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  obtain ⟨x, hx, sp, hsp, toManager, unlockSel, ok⟩ := unlockOk
  obtain ⟨i, u, node, f, res, kept, done⟩ := spawn_ranAt hx hsp finished
    (enter_not_done_of_big (modifyFrame_spawn_route frame sel hx hsp) (toManager ▸ manager_big)) ok
  have sent : sp.child.message.context.calldata = unlockRequest acts :=
    posmUnlockForwards F frame (allStaticProtectedKept F) scope.facts.frameSized_core deadline acts request
      x sp hx hsp toManager unlockSel
  rw [← f] at toManager sent
  have callerRoute : u.f.message.context.caller = Posm.addr := by
    have hctx : u.r.context = F.start.context := spine_context_of_mem u.node_mem
    obtain ⟨op, hop, route⟩ := step_spawn_callerRoute u.stepped (by rw [hctx]; exact frame.noStateGas)
    have pc := UniswapV4.PositionManager.CallSites.modifyLiquidities_spawn_at_unlock frame.code
      frame.entered.pc frame.entered.stack (modifyFrame_word sel) hx hsp
    rcases route with same | ⟨delegate, -, -⟩
    · rw [same, hctx, recipient]
    · have hpc : u.r.pc = 0x21ba := by
        have : x.start = u.r := by rw [← node]; rfl
        rw [← this]; exact pc
      have code : u.r.context.code = Posm.code := by rw [hctx]; exact frame.code
      unfold Frame.Running.getOp at hop
      rw [code, hpc, delegate] at hop
      have callOp := UniswapV4.PositionManager.CallSites.op_next (pc := 0x21ba) (n := .message .call)
        (by decide +kernel)
      cases hop.symm.trans callOp
  have child := scope.child runs u kept
  have ctx : u.childNode.start.context = u.f.message.context := Frame.enter_run_context u.entered
  have childRecipient : u.childNode.start.context.recipient = manager := by rw [ctx]; exact toManager
  refine ⟨i, u, toManager, callerRoute, sent, kept, done, child, child.managerFrame childRecipient, ?_⟩
  exact callbackHop child runs forwards childRecipient (by rw [ctx]; exact callerRoute) done
    (by rw [ctx]; exact sent)

end Blanc.V4.Proof
