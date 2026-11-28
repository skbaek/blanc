import Blanc.Lift.UniswapV4.PoolManager.SwapInputPool
import Blanc.Lift.UniswapV4.PoolManager.SwapTailStorage
import Blanc.Lift.UniswapV4.PoolManager.SwapHookUpdate
import Blanc.Uniswap.V4.Proof.SegmentCollectProtocolFees

/-! # Agreement of the actual swap update endpoint with the internal pool result -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

private theorem segPreN_subset {F n m : Frame.Run.Node} (hn : n ∈ Frame.Run.spine F.run)
    (hm : m ∈ Frame.Run.spine n.run) : segPreN n m ⊆ segPreN F m := by
  obtain ⟨pre, eq⟩ := Keys.spine_split_of_mem hn
  obtain ⟨tail, eqM⟩ := Keys.spine_split_of_mem hm
  have le : (Frame.Run.spine m.run).length ≤ (Frame.Run.spine n.run).length := by
    rw [eqM, List.length_append]; omega
  unfold segPreN segNodes
  rw [eq, List.length_append, show pre.length + (Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1 =
    pre.length + ((Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1) by omega,
    List.take_length_add_append, List.filterMap_append]
  exact List.subset_append_right _ _

private theorem swapCredit_view {S seg : List Bytes} {ctx : CallContext} {currency amount : U256}
    {w w' : World} {key : V4.PoolKey} (credit : SwapProtocolCredit ctx currency amount w w')
    (recipient : ctx.recipient = manager) (apart : PreApart (S ++ seg ++ constantPres))
    (base : poolPre key ∈ S ++ seg) (hashed : amount ≠ 0 → feesPre currency.toAddress ∈ S ++ seg) :
    viewOn (S ++ seg) w' key = viewOn (S ++ seg) w key := by
  by_cases zero : amount = 0
  · rw [credit.unchanged zero]
  · refine collectFees_viewOn_eq apart (hashed zero) ?_ base
    intro k lt ne
    have kept := credit.frame.storage k.toU256 (by
      intro hit
      have eq := congrArg U256.toNat (List.mem_singleton.mp hit)
      rw [U256.toNat_toU256_of_lt lt, feesSlot_eq] at eq
      exact ne eq)
    rw [recipient] at kept
    exact congrArg U256.toNat kept

private theorem viewAgrees_of_mask_eq {S : List Bytes} {w w' : World} {key : V4.PoolKey}
    {v : Blanc.CL.PoolView} (base : poolPre key ∈ S) (eq : viewOn S w' key = viewOn S w key)
    (prior : ViewAgreesOn S key (poolView w key) v) : ViewAgreesOn S key (poolView w' key) v := by
  have records (t : Int) (seen : tickPre key t ∈ S) : tickInfo w' key t = tickInfo w key t := by
    have te := congrArg (fun v : Blanc.CL.PoolView => v.ticks t) eq
    change (viewOn S w' key).ticks t = (viewOn S w key).ticks t at te
    rwa [viewOn_ticks seen, viewOn_ticks seen] at te
  simp only [viewOn, base, ↓reduceIte, Blanc.CL.PoolView.mk.injEq] at eq
  obtain ⟨price, tick, _, _, liq, g0, g1, _, _, _⟩ := eq
  simp only [ViewAgreesOn, poolView] at prior ⊢
  obtain ⟨p, t, l, f0, f1, ts⟩ := prior
  exact ⟨price.trans p, tick.trans t, liq.trans l, g0.trans f0, g1.trans f1,
    fun i bound seen => (records i seen).trans (ts i bound seen)⟩

/-- The actual caller return either skips or posts its protocol share, then reaches the
specified segment boundary with the model's pool view on every required word and tick. -/
theorem swapReturn_viewAtEnd {F n mid m : Frame.Run.Node} {S : List Bytes} {a : SwapCallerResult}
    {ctx : CallContext} {key : V4.PoolKey} {v : Blanc.CL.PoolView}
    (hs : SFunc.RunSpine cert mid t_06db_c236 none) (hc : mid.start.context = ctx)
    (stack : mid.start.state.stack = a.stack) (recipient : ctx.recipient = manager)
    (nInFrame : n ∈ Frame.Run.spine F.run) (start : mid ∈ Frame.Run.spine n.run)
    (seg : SegEndN n m) (ahead : m ∈ Frame.Run.spine mid.run)
    (apart : PreApart (S ++ segPreN F m ++ constantPres)) (base : poolPre key ∈ S ++ segPreN F m)
    (view : ViewAgreesOn (S ++ segPreN F m) key (poolView mid.start.state.world key) v) :
    ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) v := by
  obtain ⟨pre, eq⟩ := Keys.spine_split_of_mem start
  refine swapProtocol_record (F := n) (m := m) hs hc stack (Memory.ByteEq.refl _) rfl ?_
    ⟨pre, eq.symm⟩ ahead seg.2.1
  intro event _ _ _ run _ _ _ _ credit hash pos later _
  have atEvent := pos.subset (spine_self_mem event)
  have equal := swapCredit_view credit recipient apart base (fun nz =>
    List.mem_append_right _ (segPreN_subset nInFrame seg.1 (hash nz)))
  change ViewAgreesOn _ _ (poolView m.start.state.world key) _
  rw [swapTail_poolView seg atEvent later run]
  exact viewAgrees_of_mask_eq base equal view

/-- From the manager's return from beforeSwap, the decoded parameters drive the internal
swap and its persistent pool view agrees with the model at the actual end of the update. -/
theorem swapAfterBeforeHook_refinesEnd {F n nd m : Frame.Run.Node} {S : List Bytes} {ctx : CallContext}
    {M : Memory} {W : World} {fee w1 amount off len limitPtr keyPtr pid hookPtr original : U256} {rest : List U256}
    (hF : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (sel : calldataSelector F.start.context.calldata = selSwap)
    (inside : n ∈ Frame.Run.spine F.run) (seg : SegEndN n m)
    (hs : SFunc.RunSpine cert nd t_064e_c236 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = fee :: w1 :: amount :: off :: len :: liftBase (frameKey F) ::
      limitPtr :: keyPtr :: pid :: hookPtr :: original :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (recipient : ctx.recipient = manager) (lo : 96 ≤ (M.wordAt 64).toNat)
    (sp : Blanc.CL.wrapI 24 (U256.signextend 2 (M.wordAt (keyPtr + Bytes.toU256 [96]).toNat)).toNat =
      (frameKey F).tickSpacing)
    (sane : ViewSane (poolView W (frameKey F))) (apart : PreApart (S ++ segPreN F m ++ constantPres)) :
    let key := frameKey F
    let applied : Blanc.CL.SwapParams := ⟨amount.toInt, decide (M.wordAt original.toNat ≠ 0),
      (M.wordAt limitPtr.toNat).toNat % 2^160, fee.toNat % 2^24⟩
    BeforeBoundary n m (∃ res, Blanc.CL.swap (poolView W key) applied = .ok res ∧
      ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) res.view ∧
      ∀ t, res.view.ticks t ≠ (poolView W key).ticks t → tickPre key t ∈ S ++ segPreN F m) nd none := by
  intro key applied loc ahead boundary
  refine outerSwap_afterHookBoundary (F := n) (m := m) hs hc hst hm hw ?_ loc ahead boundary
  dsimp only
  intro atParams run cx st mem world fit pos later bound
  let ptr := M.wordAt 64
  have free := Memory.wordAt_write_self M 64 (ptr + Nat.toU256 160)
  obtain ⟨mid, input, cont, midCtx, afterMid, midHere, _, paramsEq, result⟩ :=
    manager_outerSwap_prepared_located hF finished sel inside run cx st mem world recipient lo fit free sp sane apart pos later bound
  obtain ⟨res, feeWord, protocol, swapEq, stack, _, _, view, changed, _⟩ := result
  have qEq : swapEntryParams input ptr = applied :=
    paramsEq.trans (beforeSwapWords amount (M.wordAt original.toNat) (M.wordAt limitPtr.toNat) fee)
  rw [qEq] at swapEq
  let args (currency : U256) : SwapCallerResult := ⟨ptr + Nat.toU256 160, feeWord, protocol, swapDeltaWord res.delta,
    pid, original, currency, off, len, w1, keyPtr, hookPtr, rest⟩
  obtain ⟨currency, hstack⟩ : ∃ c, mid.start.state.stack = (args c).stack := ⟨_, stack⟩
  have base := managerFrame_swapPool_hashed hF finished sel (mem_spine_trans inside seg.1) seg.2.1
  refine ⟨res, swapEq, ?_, changed⟩
  exact swapReturn_viewAtEnd (a := args currency) cont midCtx hstack recipient inside midHere seg afterMid apart (List.mem_append_right _ base) view

/-- Both paths that skip beforeSwap carry the original calldata swap to the segment endpoint. -/
theorem swapSkippedHook_refinesEnd {F n nd m : Frame.Run.Node}
    {S : List Bytes} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {len limitPtr keyPtr pid off original : U256} {rest : List U256}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : Blanc.Chain.calldataSelector F.start.context.calldata = V4.selSwap)
    (inside : n ∈ Frame.Run.spine F.run) (seg : SegEndN n m)
    (hs : SFunc.RunSpine cert nd t_0623_c236 none) (hc : nd.start.context = ctx)
    (stack : nd.start.state.stack = len :: liftBase (V4.Proof.frameKey F) :: limitPtr :: keyPtr :: pid :: off ::
      original :: rest) (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (disabled : let hook := mask160W.and (M.wordAt (keyPtr + Bytes.toU256 [128]).toNat)
      hook.and mask160W = ctx.caller.toU256 ∨ hook.and 128 = 0)
    (direction : (M.wordAt original.toNat).toNat = Blanc.Chain.calldataWord F.start.context.calldata 5)
    (amount : (M.wordAt (original + Bytes.toU256 [32]).toNat).toNat =
      Blanc.Chain.calldataWord F.start.context.calldata 6)
    (limit : (M.wordAt limitPtr.toNat).toNat = Blanc.Chain.calldataWord F.start.context.calldata 7)
    (ha : ctx.recipient = V4.manager) (lo : 96 ≤ (M.wordAt 64).toNat)
    (sp : Blanc.CL.wrapI 24 (U256.signextend 2 (M.wordAt (keyPtr + Bytes.toU256 [96]).toNat)).toNat =
      (V4.Proof.frameKey F).tickSpacing)
    (sane : V4.Proof.ViewSane (V4.poolView W (V4.Proof.frameKey F)))
    (apart : V4.Proof.PreApart (S ++ V4.Proof.segPreN F m ++ V4.constantPres)) :
    let key := frameKey F
    BeforeBoundary n m (∃ q res, V4.swapParams F.start.context.calldata key none = some q ∧
      Blanc.CL.swap (poolView W key) q = .ok res ∧
      ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) res.view ∧
      ∀ t, res.view.ticks t ≠ (poolView W key).ticks t → tickPre key t ∈ S ++ segPreN F m) nd none := by
  intro key loc ahead bound
  refine outerSwap_toHookStep (R := BeforeBoundary n m _) hs hc stack hm hw ?_ loc ahead bound
  intro call run cx st mem world pos later boundary
  refine beforeSwap_skipped_call (F := n) (m := m) run cx st mem world disabled ?_ pos later boundary
  intro fin cont finCtx finStack finMem finWorld atFin afterFin isBoundary
  obtain ⟨res, swapped, view, changed⟩ := swapAfterBeforeHook_refinesEnd hF hfin hsel inside seg
    cont finCtx finStack finMem finWorld ha lo sp sane apart atFin afterFin isBoundary
  exact ⟨_, res, swapParams_noHook direction amount limit, swapped, view, changed⟩

/-- With beforeSwap enabled, the observed child determines both the update world and
its effective parameters. The modeled swap matches storage at this segment's end. -/
theorem swapEnabledHook_refinesEnd {F nd n m u : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {M : Memory} {W : World}
    {len off pid : U256} {rest : List U256}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : Blanc.Chain.calldataSelector F.start.context.calldata = V4.selSwap)
    (hs : SFunc.RunSpine cert nd t_0623_c236 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = len :: liftBase (V4.Proof.frameKey F) :: Nat.toU256 0x180 ::
      Nat.toU256 0xa0 :: pid :: off :: Nat.toU256 0x140 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hook : mask160W.and (M.wordAt 0x120) = (V4.Proof.frameKey F).hooks.toU256)
    (other : (V4.Proof.frameKey F).hooks.toU256.and mask160W ≠ F.start.context.caller.toU256)
    (enabled : (V4.Proof.frameKey F).hooks.toU256.and 128 ≠ 0)
    (free : M.wordAt 64 = Nat.toU256 0x1a0) (length : len.toNat < 2^64)
    (feeIn : (M.wordAt 0xe0).toNat % 2^24 = (V4.Proof.frameKey F).fee.val)
    (direction : (M.wordAt 0x140).toNat = Blanc.Chain.calldataWord F.start.context.calldata 5)
    (amount : (M.wordAt 0x160).toNat = Blanc.Chain.calldataWord F.start.context.calldata 6)
    (limit : (M.wordAt 0x180).toNat = Blanc.Chain.calldataWord F.start.context.calldata 7)
    (spacing : Blanc.CL.wrapI 24 (U256.signextend 2 (M.wordAt 0x100)).toNat = (V4.Proof.frameKey F).tickSpacing)
    (start : V4.Proof.IsUpdateStart F V4.selBeforeSwap prev n) (endSeg : V4.Proof.SegEndN n m)
    (update : V4.Proof.updateNode F V4.selBeforeSwap = some u)
    (sane : V4.Proof.ViewSane (V4.poolView (V4.Proof.nodeWorldN u) (V4.Proof.frameKey F)))
    (apart : V4.Proof.PreApart (S ++ V4.Proof.segPreN F m ++ V4.constantPres)) :
    let key := frameKey F
    QuietPrefix F nd → ∃ q res,
      V4.swapParams F.start.context.calldata key (beforeSpawn F V4.selBeforeSwap) = some q ∧
      Blanc.CL.swap (poolView (nodeWorldN u) key) q = .ok res ∧
      ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) res.view ∧
      ∀ t, res.view.ticks t ≠ (poolView (nodeWorldN u) key).ticks t → tickPre key t ∈ S ++ segPreN F m := by
  intro key pre
  obtain ⟨fin, fee, delta, adj, cont, cx, st, settled, freeFin, spFine, qeq, _, finLoc, afterFin⟩ :=
    manager_beforeSwap_update hF hfin hs hc hst hm hw hook other enabled free length feeIn direction amount limit spacing start endSeg update pre
  obtain ⟨res, model, view, changed⟩ := swapAfterBeforeHook_refinesEnd hF hfin hsel
    (isUpdateStart_mem start) endSeg cont cx st (Memory.ByteEq.refl _) settled (eq_of_beq hF.runsAs)
    (by omega) spFine sane apart finLoc afterFin endSeg.2.1
  exact ⟨_, res, qeq, model, view, changed⟩

/-- The public entry discharges the ABI, world and initialization premises on skipped
beforeSwap paths. A first-call selector observation identifies this frame's update place. -/
theorem swapRefines_skipped {F n m u : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    (frame : ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : calldataSelector F.start.context.calldata = selSwap)
    (start : IsUpdateStart F selBeforeSwap prev n) (seg : SegEndN n m) (update : updateNode F selBeforeSwap = some u)
    (apart : PreApart (S ++ segPreN F m ++ constantPres))
    (sane : (poolView (nodeWorldN n) (frameKey F)).sqrtPrice ≠ 0 → ViewSane (poolView (nodeWorldN n) (frameKey F)))
    (skip : (frameKey F).hooks.toU256.and mask160W = F.start.context.caller.toU256 ∨ (frameKey F).hooks.toU256.and 128 = 0)
    (absent : beforeCall F selBeforeSwap = none) :
    let key := frameKey F
    ∃ q, V4.swapParams F.start.context.calldata key (beforeSpawn F selBeforeSwap) = some q ∧
      ∃ res, Blanc.CL.swap (poolView (nodeWorldN u) key) q = .ok res ∧
        ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) res.view ∧
        ∀ t, res.view.ticks t ≠ (poolView (nodeWorldN u) key).ticks t → tickPre key t ∈ S ++ segPreN F m := by
  intro key
  simp only [IsUpdateStart, absent] at start
  obtain ⟨_, same⟩ := start
  subst n
  simp only [updateNode, absent] at update
  have initial := managerFrame_entry_world frame update
  obtain ⟨nd, len, off, run, cx, st, words, _, world, price, pre⟩ :=
    manager_swap_input frame finish sized sel seg.1 seg.2.1
  obtain ⟨hook, _, spacing⟩ := words.modelFields
  have offHook : let h := mask160W.and (nd.start.state.memory.wordAt 0x120)
      h.and mask160W = F.start.context.caller.toU256 ∨ h.and 128 = 0 := by
    change mask160W.and _ = _ at hook
    dsimp only
    rw [hook]
    exact skip
  obtain ⟨q, res, params, model, view, changed⟩ := swapSkippedHook_refinesEnd frame finish sel (spine_self_mem F)
    seg run cx st (Memory.ByteEq.refl _) world offHook words.direction words.amount words.limit (eq_of_beq frame.runsAs)
    (by rw [words.free]; decide) spacing (sane price) apart pre.suffix (pre.boundary seg.1 seg.2.1) seg.2.1
  simp only [beforeSpawn, absent, Option.bind_none, nodeWorldN, initial]
  exact ⟨q, params, res, model, view, changed⟩

/-- The full public frame supplies the enabled beforeSwap packet and identifies which
update segment contains the model's result. -/
theorem swapRefines_enabled {F n m u : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    (frame : ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : calldataSelector F.start.context.calldata = selSwap)
    (start : IsUpdateStart F selBeforeSwap prev n) (seg : SegEndN n m) (update : updateNode F selBeforeSwap = some u)
    (apart : PreApart (S ++ segPreN F m ++ constantPres))
    (sane : ViewSane (poolView (nodeWorldN u) (frameKey F)))
    (other : (frameKey F).hooks.toU256.and mask160W ≠ F.start.context.caller.toU256)
    (enabled : (frameKey F).hooks.toU256.and 128 ≠ 0) :
    let key := frameKey F
    ∃ q, V4.swapParams F.start.context.calldata key (beforeSpawn F selBeforeSwap) = some q ∧
      ∃ res, Blanc.CL.swap (poolView (nodeWorldN u) key) q = .ok res ∧
        ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) res.view ∧
        ∀ t, res.view.ticks t ≠ (poolView (nodeWorldN u) key).ticks t → tickPre key t ∈ S ++ segPreN F m := by
  intro key
  obtain ⟨nd, len, off, run, cx, st, words, small, world, _, pre⟩ :=
    manager_swap_input frame finish sized sel (mem_spine_trans (isUpdateStart_mem start) seg.1) seg.2.1
  obtain ⟨hook, fee, spacing⟩ := words.modelFields
  obtain ⟨q, res, input, model, view, changed⟩ := swapEnabledHook_refinesEnd frame finish sel run cx st
    (Memory.ByteEq.refl _) world hook other enabled words.free small fee words.direction words.amount words.limit
    spacing start seg update sane apart pre
  exact ⟨q, input, res, model, view, changed⟩

end Blanc.V4.Proof
