import Blanc.Lift.UniswapV4.PoolManager.SwapHookPacket

/-! # The beforeSwap child and the manager's update segment -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def beforeSwapCallees (i : Nat) : Bool := [44, 54, 55, 56, 57, 62, 138, 139, 173, 195, 196, 202].contains i

/-- When the manager finishes and the hook is enabled, the actual internal call to
beforeSwap returns to the manager's continuation with the observed callback parameters. -/
theorem beforeSwap_enabled_call {origin F m nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {key : V4.PoolKey} {M : Memory} {W : World}
    {d params off len ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.callNext 152 t_064e_c236) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: key.hooks.toU256 :: Nat.toU256 0xa0 :: params :: off :: len :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (finished : Frame.rawFinished nd.exit = true) (other : key.hooks.toU256.and mask160W ≠ ctx.caller.toU256)
    (enabled : key.hooks.toU256.and 128 ≠ 0) (rules : ctx.block.rules.stateGas = none)
    (free : M.wordAt 64 = Nat.toU256 0x1a0) (length : len.toNat < 2^64)
    (feeIn : (M.wordAt 0xe0).toNat % 2^24 = key.fee.val)
    (amtIn : (M.wordAt (params + Bytes.toU256 [32]).toNat).toNat = Blanc.Chain.calldataWord ctx.calldata 6) :
    WithQuietPrefix origin (BeforeBoundary F m (∃ fin, SFunc.RunSpine cert fin t_064e_c236 endN ∧
      fin.start.context = ctx ∧ BeforeSwapObservation origin fin ctx key M W rest)) nd endN := by
  intro pre
  have quiet : OpQuiet nd.start.getOp = true := by
    change OpQuiet (nd.start.context.code.getOp nd.start.pc) = true
    cases hs with
    | callHalt _ _ hop _ _ _ | callRet _ _ _ hop _ _ _ _ _ => rw [hop]; rfl
  refine BeforeBoundary.enterCall (F := F) (m := m) (g := t_3b44_c152) rfl hs ?_
  intro nx dest ek hn pb subrun resume loc ahead boundary
  have closed := SFunc.returnTree_closed (c := cert) (entry := beforeSwapCallees) (messages := true) (by decide +kernel)
  obtain ⟨fin, rfl⟩ := subrun.return_of_finished closed (by decide +kernel)
    ((Blanc.Lift.parentNext_context hn).2 ▸ finished)
  have cx := (Blanc.Lift.parentNext_context hn).1.trans hc
  have stack := pb.stack_eq
  rw [hst, List.singleton_append] at stack
  refine beforeSwap_dispatchStep (R := WithQuietPrefix origin (BeforeBoundary F m _)) subrun cx
    (List.cons.inj stack).2.symm (fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hm j))
    (pb.world_eq.trans hw) ?_ ?_ (pre.trans (.step hn quiet)) loc ahead boundary
  · intro _ _ skip
    exact False.elim (skip.elim other enabled)
  · intro encoder _ _ run ctxEq stackEq mem world walked pos later bound
    exact ⟨fin, resume fin rfl, subrun.end_context.1.trans cx,
      beforeSwap_invoked_params (origin := origin) (F := F) (m := m) run ctxEq stackEq mem world
        rules free length feeIn amtIn walked pos later bound⟩



/-- In the update segment of the enclosing manager frame, the specification selects
this callback, the update world is its settled world, and the end lies after the decoder. -/
theorem BeforeSwapObservation.at_update_located {F fin n m u : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {ctx : CallContext} {key : V4.PoolKey} {M : Memory} {W : World} {rest : List U256}
    (obs : BeforeSwapObservation F fin ctx key M W rest)
    (start : V4.Proof.IsUpdateStart F V4.selBeforeSwap prev n) (endSeg : V4.Proof.SegEndN n m)
    (update : V4.Proof.updateNode F V4.selBeforeSwap = some u) :
    ∃ sp out fee delta adjusted,
      V4.Proof.beforeSpawn F V4.selBeforeSwap = some sp ∧
      Frame.Run.spine fin.run <:+ Frame.Run.spine F.run ∧
      Frame.Run.spine fin.run <:+ Frame.Run.spine n.run ∧
      fin.start.state.world = V4.Proof.nodeWorldN u ∧ m ∈ Frame.Run.spine fin.run ∧
      (∃ g meter sub trail, sp.result = .ok (.success out g meter (V4.Proof.nodeWorldN u) sub trail)) ∧
      V4.swapParams ctx.calldata key (some sp.result) = some ⟨adjusted.toInt,
        decide (Blanc.Chain.calldataWord ctx.calldata 5 ≠ 0), Blanc.Chain.bits (Blanc.Chain.calldataWord ctx.calldata 7) 0 160,
        fee.toNat % 2^24⟩ ∧
      delta.toNat = (if V4.hookHas key.hooks V4.beforeSwapReturnsDeltaBit then Blanc.Chain.replyWord out 1 else 0) ∧
      fin.start.state.stack = fee :: delta :: adjusted :: rest ∧ fin.start.state.memory.AgreeOn 0x80 0x1a0 M ∧
      0x1c0 ≤ (fin.start.state.memory.wordAt 64).toNat := by
  obtain ⟨site, sp, out, fee, delta, adjusted, pre, spawn, _, _, _, _, selector,
    ⟨resumed, next, world, post⟩, result, _, params, deltaEq, stack, mem, free, _⟩ := obs
  obtain ⟨call, kind⟩ := callNode_resumed_kind spawn next
  have first : V4.Proof.firstCallNode F = some site := by
    unfold V4.Proof.firstCallNode
    rw [pre.findCall, spine_of_parentNext_some next, List.find?_cons_of_pos call]
  have before : V4.Proof.beforeCall F V4.selBeforeSwap = some site := by
    simp only [V4.Proof.beforeCall, first, spawn, selector, ite_true]
  simp only [V4.Proof.updateNode, before, next, Option.some.injEq] at update
  subst u
  have position : Frame.Run.spine resumed.run <:+ Frame.Run.spine n.run ∧ m ∈ Frame.Run.spine resumed.run := by
    simp only [V4.Proof.IsUpdateStart, before] at start
    by_cases ran : Blanc.Chain.IsRanCall site = true
    · rw [if_pos ran] at start
      cases Option.some.inj (next.symm.trans start.2)
      exact ⟨List.suffix_rfl, endSeg.1⟩
    · rw [if_neg ran] at start
      obtain ⟨_, rfl⟩ := start
      refine ⟨by rw [spine_of_parentNext_some next]; exact List.suffix_cons _ _, ?_⟩
      have here := endSeg.1
      rw [spine_of_parentNext_some next, List.mem_cons] at here
      exact here.resolve_left (fun eq => by
        have done := kind.resolve_left ran
        cases eq
        rw [endSeg.2.2.1 rfl] at done
        cases done)
  have suffix := pre.suffix
  rw [spine_of_parentNext_some next] at suffix
  refine ⟨sp, out, fee, delta, adjusted, ?_, post.suffix.trans ((List.suffix_cons _ _).trans suffix), post.suffix.trans position.1, world.symm, post.boundary position.2 endSeg.2.1, ?_,
    params, deltaEq, stack, mem, free⟩
  · simp only [V4.Proof.beforeSpawn, before, Option.bind_some, spawn]
  · simpa only [V4.Proof.nodeWorldN, world] using result

/-- Project the located update to the frame-level callback observation. -/
theorem BeforeSwapObservation.at_update {F fin n m u : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {ctx : CallContext} {key : V4.PoolKey} {M : Memory} {W : World} {rest : List U256}
    (obs : BeforeSwapObservation F fin ctx key M W rest)
    (start : V4.Proof.IsUpdateStart F V4.selBeforeSwap prev n) (endSeg : V4.Proof.SegEndN n m)
    (update : V4.Proof.updateNode F V4.selBeforeSwap = some u) :
    ∃ sp out fee delta adjusted,
      V4.Proof.beforeSpawn F V4.selBeforeSwap = some sp ∧
      Frame.Run.spine fin.run <:+ Frame.Run.spine F.run ∧
      fin.start.state.world = V4.Proof.nodeWorldN u ∧ m ∈ Frame.Run.spine fin.run ∧
      (∃ g meter sub trail, sp.result = .ok (.success out g meter (V4.Proof.nodeWorldN u) sub trail)) ∧
      V4.swapParams ctx.calldata key (some sp.result) = some ⟨adjusted.toInt,
        decide (Blanc.Chain.calldataWord ctx.calldata 5 ≠ 0), Blanc.Chain.bits (Blanc.Chain.calldataWord ctx.calldata 7) 0 160,
        fee.toNat % 2^24⟩ ∧
      delta.toNat = (if V4.hookHas key.hooks V4.beforeSwapReturnsDeltaBit then Blanc.Chain.replyWord out 1 else 0) ∧
      fin.start.state.stack = fee :: delta :: adjusted :: rest ∧ fin.start.state.memory.AgreeOn 0x80 0x1a0 M ∧
      0x1c0 ≤ (fin.start.state.memory.wordAt 64).toNat := by
  obtain ⟨sp, out, fee, delta, adjusted, spawn, frame, _, result⟩ := obs.at_update_located start endSeg update
  exact ⟨sp, out, fee, delta, adjusted, spawn, frame, result⟩



/-- The decoded actual beforeSwap reply, caller state, and the update segment that contains it. -/
theorem manager_beforeSwap_update {F nd n m u : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {endN : Option Frame.Run.Node} {M : Memory} {W : World}
    {len off pid : U256} {rest : List U256}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hs : SFunc.RunSpine cert nd t_0623_c236 endN) (hc : nd.start.context = F.start.context)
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
    : let key := V4.Proof.frameKey F
      QuietPrefix F nd → ∃ (fin : Frame.Run.Node) (fee delta adj : U256),
        SFunc.RunSpine cert fin t_064e_c236 endN ∧ fin.start.context = F.start.context ∧
        fin.start.state.stack = fee :: delta :: adj :: off :: len :: liftBase key :: Nat.toU256 0x180 ::
          Nat.toU256 0xa0 :: pid :: Nat.toU256 0x120 :: Nat.toU256 0x140 :: rest ∧
        fin.start.state.world = V4.Proof.nodeWorldN u ∧ 0x1c0 ≤ (fin.start.state.memory.wordAt 64).toNat ∧
        Blanc.CL.wrapI 24 (U256.signextend 2 (fin.start.state.memory.wordAt 0x100)).toNat = key.tickSpacing ∧
        V4.swapParams F.start.context.calldata key ((V4.Proof.beforeSpawn F V4.selBeforeSwap).map (·.result)) =
          some ⟨adj.toInt, decide (fin.start.state.memory.wordAt 0x140 ≠ 0),
            (fin.start.state.memory.wordAt 0x180).toNat % 2^160, fee.toNat % 2^24⟩ ∧
        Frame.Run.spine fin.run <:+ Frame.Run.spine F.run ∧ Frame.Run.spine fin.run <:+ Frame.Run.spine n.run ∧
        m ∈ Frame.Run.spine fin.run := by
  intro key pre
  have boundary := endSeg.2.1
  have ahead := pre.boundary (mem_spine_trans (isUpdateStart_mem start) endSeg.1) boundary
  have loc := pre.suffix
  refine outerSwap_toHookStep (R := WithQuietPrefix F (BeforeBoundary F m _)) hs hc hst hm hw ?_
    pre loc ahead boundary
  intro site call ctx stack mem world walked atSite later bound
  change site.start.state.stack = _ :: mask160W.and (M.wordAt 0x120) :: _ at stack
  rw [hook] at stack
  have member : site ∈ Frame.Run.spine F.run := atSite.subset (List.mem_of_getElem? (Blanc.Chain.spine_zero site.run))
  obtain ⟨_, exitEq, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F site).mpr member
  obtain ⟨fin, cont, cx, observation⟩ := beforeSwap_enabled_call (origin := F) (F := F) (m := m) call ctx stack
    mem world (exitEq ▸ hfin) other enabled hF.noStateGas free length feeIn amount walked atSite later bound
  obtain ⟨sp, _, fee, delta, adj, spawn, finLoc, finOnN, settled, afterFin, _, model, _, st, kept, freeFin⟩ :=
    observation.at_update_located start endSeg update
  have word (i : Nat) (lo : 0x80 ≤ i) (hi : i + 32 ≤ 0x1a0) :
      fin.start.state.memory.wordAt i = M.wordAt i := Memory.wordAt_eq_of_agreeOn (kept.mono lo hi)
  have spWord := word 0x100 (by decide) (by decide)
  have spFine : Blanc.CL.wrapI 24 (U256.signextend 2 (fin.start.state.memory.wordAt 0x100)).toNat = key.tickSpacing := by
    rw [spWord]; exact spacing
  have d0 : (M.wordAt 0x140).toNat ≠ 0 ↔ M.wordAt 0x140 ≠ 0 :=
    ⟨fun h eq => h (eq ▸ rfl), U256.toNat_ne_zero⟩
  have qeq : V4.swapParams F.start.context.calldata key ((V4.Proof.beforeSpawn F V4.selBeforeSwap).map (·.result)) =
      some ⟨adj.toInt, decide (fin.start.state.memory.wordAt 0x140 ≠ 0),
        (fin.start.state.memory.wordAt 0x180).toNat % 2^160, fee.toNat % 2^24⟩ := by
    rw [spawn, Option.map_some, word 0x140 (by decide) (by decide), word 0x180 (by decide) (by decide)]
    simpa only [← direction, ← limit, Blanc.Chain.bits, Nat.pow_zero, Nat.div_one, d0] using model
  exact ⟨fin, fee, delta, adj, cont, cx, st, settled, freeFin, spFine, qeq, finLoc, finOnN, afterFin⟩

/-- Run the model swap using the parameters of the first actual callback and its settled world. -/
theorem manager_swap_withHook {F nd n m u : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {endN : Option Frame.Run.Node} {S : List Bytes} {M : Memory} {W : World}
    {len off pid : U256} {rest : List U256}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : Blanc.Chain.calldataSelector F.start.context.calldata = V4.selSwap)
    (hs : SFunc.RunSpine cert nd t_0623_c236 endN) (hc : nd.start.context = F.start.context)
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
    let key := V4.Proof.frameKey F
    let allPre := S ++ V4.Proof.segPreN F m
    QuietPrefix F nd → ∃ mid q res,
      V4.swapParams F.start.context.calldata key ((V4.Proof.beforeSpawn F V4.selBeforeSwap).map (·.result)) = some q ∧
      SFunc.RunSpine cert mid t_06db_c236 endN ∧ mid.start.context = F.start.context ∧ m ∈ Frame.Run.spine mid.run ∧
      Blanc.CL.swap (V4.poolView (V4.Proof.nodeWorldN u) key) q = .ok res ∧
      V4.Proof.ViewAgreesOn allPre key (V4.poolView mid.start.state.world key) res.view ∧
      (∀ t, res.view.ticks t ≠ (V4.poolView (V4.Proof.nodeWorldN u) key).ticks t → V4.tickPre key t ∈ allPre) ∧
      SwapCoreFrame allPre key q (V4.Proof.nodeWorldN u) mid.start.state.world := by
  intro key allPre pre
  obtain ⟨fin, fee, delta, adj, cont, cx, st, settled, freeFin, spFine, qeq, finLoc, _, afterFin⟩ :=
    manager_beforeSwap_update hF hfin hs hc hst hm hw hook other enabled free length feeIn direction amount limit spacing start endSeg update pre
  obtain ⟨mid, res, run, midCtx, mAhead, swapped, view, changed, frame⟩ :=
    manager_swap_after_beforeHook hF hfin hsel cont cx st (Memory.ByteEq.refl _) settled
      (eq_of_beq hF.runsAs) (by omega) spFine sane apart finLoc afterFin endSeg.2.1
  exact ⟨mid, _, res, qeq, run, midCtx, mAhead, swapped, view, changed, frame⟩


end Blanc.Lift.UniswapV4.PoolManager
