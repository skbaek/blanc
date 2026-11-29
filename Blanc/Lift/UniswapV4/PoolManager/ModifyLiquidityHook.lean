import Blanc.Lift.UniswapV4.PoolManager.SwapHookPacket
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityEntry

/-!
# The deployed before-liquidity hook call of `modifyLiquidity`

* `manager_modifyLiquidity_firstChild`: on an enabled before-liquidity path the first physical
  call is the hook child (`LiquidityHookChild`) with the add/remove selector and the encoded packet;
* `manager_modifyLiquidity_before_segment`: that call as a statement segment.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

private def liquiditySelectorBytes (add : Bool) : Bytes :=
  if add then [0x25, 0x99, 0x82, 0xe5] else [0x21, 0xd0, 0xee, 0x70]

/-- The first physical call on an enabled before-liquidity path. -/
def LiquidityHookChild (F : Frame.Run.Node) (ctx : CallContext) (W : World)
    (target : Address) (add : Bool) : Prop :=
  ∃ site sp, V4.Proof.firstCallNode F = some site ∧ QuietPrefix F site ∧ IsCallNode site = true ∧ site.start.state.world = W ∧
    nodeSpawn site = some sp ∧
    sp.child.enteredWorld = W ∧ sp.child.message.context.caller = ctx.recipient ∧
    sp.child.message.context.recipient = target ∧ sp.child.message.context.value = 0 ∧
    Blanc.Chain.calldataSelector sp.child.message.context.calldata =
      (bif add then V4.HookCallback.beforeAddLiquidity else .beforeRemoveLiquidity).selector

private theorem liquidity_call_child {F call : Frame.Run.Node} {f : SFunc} {ctx : CallContext}
    {W : World} {M : Memory} {d ret target : U256} {rest : List U256} {add : Bool}
    (run : SFunc.RunSpine cert call (.callNext 139 f) none) (cx : call.start.context = ctx)
    (stack : call.start.state.stack = d :: target :: Nat.toU256 0x1c0 :: ret :: rest)
    (mem : call.start.state.memory.ByteEq M) (world : call.start.state.world = W)
    (finish : Frame.rawFinished F.exit = true) (rules : ctx.block.rules.stateGas = none)
    (sz : (M.wordAt 0x1c0).toNat < 2^160) (lo : 0x1c0 ≤ (M.wordAt 64).toNat) (hi : (M.wordAt 64).toNat < 2^64)
    (sel : Blanc.Chain.calldataSelector (M.read 0x1e0 (M.wordAt 0x1c0).toNat).1 =
      (Bytes.toU256 (liquiditySelectorBytes add)).toNat) (pre : QuietPrefix F call) :
    LiquidityHookChild F ctx W target.toAddress add := by
  have enter {inner : Frame.Run.Node} {ek : Option Frame.Run.Node} {dest : U256}
      (next : call.parentNext = some inner) (pop : PopBurn [dest] call.start.state inner.start.state)
      (op : call.start.getOp = some (.jump .jump)) (body : SFunc.RunSpine cert inner t_3f25_c139 ek) :
      LiquidityHookChild F ctx W target.toAddress add := by
    have path := pre.trans (QuietPrefix.step next ((congrArg OpQuiet op).trans rfl))
    have inFrame := path.suffix.subset (List.mem_of_getElem? (spine_zero inner.run))
    obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F inner).mpr inFrame
    obtain ⟨mid, rfl⟩ := body.return_of_finished
      (SFunc.returnTree_closed (entry := fun i => [62, 195].contains i) (messages := true) (by decide +kernel))
      (by decide +kernel) (sameExit ▸ finish)
    have st := pop.stack_eq
    rw [stack, List.singleton_append] at st
    obtain ⟨site, walk, atWorld, sp, out, spawn, sender, recipient, value, packet, entered,
        ⟨resumed, back, _, _⟩, _⟩ := c139_returned_child body
      ((Blanc.Lift.parentNext_context next).1.trans cx) (List.cons.inj st).2.symm
      (fun j => (congrArg (fun m => m.byteAt j) pop.memory_eq).trans (mem j))
      (pop.world_eq.trans world) rules sz lo (by omega)
    refine ⟨site, sp, ?_, path.trans walk, (callNode_resumed_kind spawn back).1, atWorld, spawn, entered.trans atWorld, sender, recipient, value, ?_⟩
    · unfold V4.Proof.firstCallNode
      rw [(path.trans walk).findCall, spine_of_parentNext_some back,
        List.find?_cons_of_pos (callNode_resumed_kind spawn back).1]
    rw [packet]
    exact sel.trans (by cases add <;> decide +kernel)
  cases run with
  | callHalt _ found op next pop body =>
    cases Option.some.inj (found.symm.trans (show cert.prog[139]? = some t_3f25_c139 from rfl))
    exact enter next pop op body
  | callRet _ _ found op next pop body _ _ =>
    cases Option.some.inj (found.symm.trans (show cert.prog[139]? = some t_3f25_c139 from rfl))
    exact enter next pop op body

private abbrev liquidityHeader (add : Bool) := bif add then t_1f36_c31 else t_1f36_c33
private abbrev liquidityRouter (add : Bool) := bif add then t_12aa_c31 else t_12aa_c33

private theorem liquidity_packet_header {F m nd : Frame.Run.Node} {ctx : CallContext} {W : World} {M : Memory}
    {target ret p : U256} {rest : List U256} {add : Bool}
    (hs : SFunc.RunSpine cert nd (liquidityHeader add) none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: Nat.toU256 0x1c0 :: Bytes.toU256 [0x12,0xaa] :: target ::
      Nat.toU256 0x1c0 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (finish : Frame.rawFinished F.exit = true) (rules : ctx.block.rules.stateGas = none)
    (low : 0x1e4 ≤ p.toNat) (high : p.toNat < 2^100) (selector : (M.read 0x1e0 4).1 = liquiditySelectorBytes add) :
    WithQuietPrefix F (BeforeBoundary F m (LiquidityHookChild F ctx W target.toAddress add)) nd none := by
  let size := (p - Nat.toU256 0x1c0) + Nat.toU256 (2^256 - 32)
  let newFree := Nat.toU256 0x1c0 + (((p - Nat.toU256 0x1c0) + 0x1f) &&& Nat.toU256 (2^256 - 32))
  let N := (M.write 0x1c0 size.toBytes).write 64 newFree.toBytes
  have base : (Nat.toU256 0x1c0).toNat = 0x1c0 := by decide
  have diff : (p - Nat.toU256 0x1c0).toNat = p.toNat - 0x1c0 := by
    rw [U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr (by rw [base]; omega)), base]
  have sizeEq : size.toNat = p.toNat - 0x1e0 := by
    unfold size
    rw [Blanc.Lift.WordBits.toNat_add_lt, U256.toNat_toU256_of_lt (by decide), diff]
    omega
  have stored : N.wordAt 0x1c0 = size :=
    (Memory.wordAt_write_disjoint _ _ _ _ (.inl (by rw [U256.length_toBytes]; decide))).trans (Memory.wordAt_write_self _ _ _)
  have free : N.wordAt 64 = newFree := Memory.wordAt_write_self _ _ _
  have packet : Blanc.Chain.calldataSelector (N.read 0x1e0 (N.wordAt 0x1c0).toNat).1 =
      (Bytes.toU256 (liquiditySelectorBytes add)).toNat := by
    apply donate_hook_packet_selector (by rw [stored, sizeEq]; omega)
    unfold N
    rw [Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_lt _ _ _ 64 _
      (by rw [U256.length_toBytes]; decide)), Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_lt _ _ _ 0x1c0 _
      (by rw [U256.length_toBytes]))]
    exact selector
  have allocate {call : Frame.Run.Node}
      (hs : SFunc.RunSpine cert call (.callNext 138 (liquidityRouter add)) none) (hc : call.start.context = ctx)
      (hst : call.start.state.stack = Bytes.toU256 [0x2e,0x2e] :: Nat.toU256 0x1c0 :: (p - Nat.toU256 0x1c0) ::
        Bytes.toU256 [0x12,0xaa] :: target :: Nat.toU256 0x1c0 :: ret :: rest)
      (hm : call.start.state.memory.ByteEq (M.write 0x1c0 size.toBytes)) (hw : call.start.state.world = W) :
      WithQuietPrefix F (BeforeBoundary F m (LiquidityHookChild F ctx W target.toAddress add)) call none := by
    refine WithQuietPrefix.readCall (g := t_2e2e_c138) (entry := fun _ => false) (fun _ _ h _ => by cases h)
      rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
      (Q := fun nx => nx.start.state.stack = target :: Nat.toU256 0x1c0 :: ret :: rest ∧
        nx.start.state.memory.ByteEq N ∧ 0x1c0 ≤ newFree.toNat ∧ newFree.toNat < 2^64)
      (fun _ _ body cx st mem _ => (c138_spec (P := fun _ => True) body cx st mem).2 _ rfl) ?_
    intro nx hs hc post hw
    obtain ⟨hst, hm, lo, hi⟩ := post
    cases add <;> dsimp only [liquidityRouter, cond, t_12aa_c31, t_12aa_c33] at hs <;> step_spine_all
    all_goals
      intro pre _ _ _
      exact liquidity_call_child hs hc hst hm hw finish rules (by rw [stored, sizeEq]; omega)
        (by rw [free]; exact lo) (by rw [free]; exact hi) packet pre
  cases add <;> dsimp only [liquidityHeader, cond, t_1f36_c31, t_1f36_c33] at hs <;> step_spine_all <;>
    exact allocate hs hc hst hm hw

private theorem liquidity_arguments {F m nd : Frame.Run.Node} {ctx : CallContext} {W : World} {M : Memory}
    {target ret dest back len off : U256} {rest : List U256} {add : Bool}
    (hs : SFunc.RunSpine cert nd (.callNext 171 (liquidityHeader add)) none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = dest :: Nat.toU256 0x1e4 :: ctx.caller.toU256 :: Nat.toU256 0xa0 ::
      Nat.toU256 0x140 :: off :: len :: back :: Nat.toU256 0x1c0 :: Bytes.toU256 [0x12,0xaa] ::
      target :: Nat.toU256 0x1c0 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (finish : Frame.rawFinished F.exit = true) (rules : ctx.block.rules.stateGas = none)
    (length : len.toNat < 2^64) (selector : (M.read 0x1e0 4).1 = liquiditySelectorBytes add) :
    WithQuietPrefix F (BeforeBoundary F m (LiquidityHookChild F ctx W target.toAddress add)) nd none := by
  let internal := fun i : Nat => [44, 200, 205].contains i
  have closed : ∀ j t, internal j = true → cert.prog[j]? = some t → t.internalOnly internal = true :=
    SFunc.returnTree_closed (messages := false) (by decide +kernel)
  refine WithQuietPrefix.readCall (g := t_36cb_c171) closed rfl (by decide +kernel)
    (mask := maskOfList cert.prog.length [44, 200, 205]) (by decide +kernel) (by decide +kernel) hs hc hst hm hw
    (Q := fun nx => ∃ p : U256, nx.start.state.stack = p :: Nat.toU256 0x1c0 :: Bytes.toU256 [0x12,0xaa] ::
      target :: Nat.toU256 0x1c0 :: ret :: rest ∧ 0x1e4 ≤ p.toNat ∧
      p.toNat ≤ 0x1e4 + 0x160 + len.toNat + 0x40 ∧ nx.start.state.memory.AgreeOn 0x40 0x1e4 M)
    (fun _ _ body cx st mem _ => (c171_prefix_spec (P := fun _ => True) body cx st mem
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) length 0x1e4 (by decide)).2 _ rfl) ?_
  intro nx run cx result world
  obtain ⟨p, stack, low, high, agree⟩ := result
  exact liquidity_packet_header run cx stack (Memory.ByteEq.refl _) world finish rules low (by omega)
    ((Memory.read_eq_of_agreeOn (agree.mono (by decide) (by decide))).trans selector)

private abbrev liquidityEncoder (add : Bool) := bif add then t_1ef3_c31 else t_1f7f_c33

/-- Both deployed before-liquidity encoders pass the selected packet to the first physical
hook call. The signed change selects the encoder before this point. -/
theorem liquidity_encoder_child {F m nd : Frame.Run.Node} {ctx : CallContext} {W : World} {M : Memory}
    {target len off x y pid sel : U256} {rest : List U256} {add : Bool}
    (hs : SFunc.RunSpine cert nd (liquidityEncoder add) none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = (bif add then [x, y] else []) ++ target :: off :: Nat.toU256 0x140 ::
      len :: Nat.toU256 0xa0 :: pid :: sel :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (finish : Frame.rawFinished F.exit = true) (rules : ctx.block.rules.stateGas = none)
    (free : M.wordAt 64 = Nat.toU256 0x1c0) (length : len.toNat < 2^64) :
    WithQuietPrefix F (BeforeBoundary F m (LiquidityHookChild F ctx W target.toAddress add)) nd none := by
  cases add <;> dsimp only [liquidityEncoder, cond, t_1ef3_c31, t_1f7f_c33] at hs <;>
    dsimp only [cond, List.nil_append, List.cons_append] at hst <;> step_spine_all <;> try norm_stack hst
  all_goals
    rw [show (Bytes.toU256 [64]).toNat = 64 by decide, free] at hst hm
    apply liquidity_arguments hs hc hst hm hw finish rules length
    exact (hookSelector_write _ _ _).trans (by decide)

/-- On a successful public liquidity change, either the position body is reached
without a call, or the first actual child is the enabled before-add or before-remove
hook, as selected by the signed calldata amount. -/
theorem manager_modifyLiquidity_firstChild {F m : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true)
    (sized : V4.Proof.FrameSized F) (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (member : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true) :
    let ctx := F.start.context
    let key := V4.Proof.frameKey F
    let raw := calldataWord ctx.calldata 132
    let amount := (liquidityInputParams ctx.calldata).liquidityDelta
    key.idPre ∈ V4.Proof.segPreN F m ∧ V4.poolPre key ∈ V4.Proof.segPreN F m ∧
      V4.sqrtPrice F.start.state.world key ≠ 0 ∧
      (((key.hooks = ctx.caller ∨ raw.and (liquidityBeforeFlag amount) = 0) ∧
        ∃ nd len off x y keyMem, QuietPrefix F nd ∧ SFunc.RunSpine cert nd t_1587_c16 none ∧
          nd.start.context = ctx ∧ nd.start.state.world = F.start.state.world ∧ len.toNat < 2^64 ∧
          nd.start.state.stack = [x, y, off, Nat.toU256 0x140, len, Nat.toU256 0xa0, keccakBytes key.idPre,
            Nat.toU256 0x5a6bcfda] ∧ SwapInputKey ctx.calldata keyMem ∧
          nd.start.state.memory.ByteEq (liquidityPoolMemory keyMem ctx.calldata)) ∨
       (key.hooks ≠ ctx.caller ∧ raw.and (liquidityBeforeFlag amount) ≠ 0 ∧
        LiquidityHookChild F ctx F.start.state.world key.hooks (decide (0 < amount.toInt)))) := by
  intro ctx key raw amount
  obtain ⟨addr, hash, base, price, nd, f, len, off, keyMem, pre, run, cx, world, small, route, decoded, mem⟩ :=
    manager_modifyLiquidity_before frame finish sized entry member bound
  refine ⟨hash, base, price, ?_⟩
  generalize hst : nd.start.state.stack = st at route
  cases route with
  | body x y skip =>
    exact Or.inl ⟨skip.imp_left (fun eq => addr.symm.trans eq), nd, len, off, x, y, keyMem,
      pre, run, cx, world, small, hst, decoded, mem⟩
  | add x other pos enabled =>
    change 0 < amount.toInt at pos
    refine Or.inr ⟨fun eq => other (addr.trans eq), ?_, ?_⟩
    · rwa [liquidityBeforeFlag, ite_eq_left pos]
    · rw [show decide (0 < amount.toInt) = true from decide_eq_true pos, ← addr, ← toAddress_toU256 raw.toAddress]
      exact liquidity_encoder_child (add := true) run cx hst mem world finish frame.noStateGas
        (liquidityPoolMemory_free _ _) small pre pre.suffix (pre.boundary member bound) bound
  | remove other nonpos enabled =>
    have no : ¬ 0 < amount.toInt := Int.not_lt.mpr nonpos
    refine Or.inr ⟨fun eq => other (addr.trans eq), ?_, ?_⟩
    · rwa [liquidityBeforeFlag, ite_eq_right no]
    · rw [show decide (0 < amount.toInt) = false from decide_eq_false no, ← addr, ← toAddress_toU256 raw.toAddress]
      exact liquidity_encoder_child (add := false) (x := 0) (y := 0) run cx hst mem world finish frame.noStateGas
        (liquidityPoolMemory_free _ _) small pre pre.suffix (pre.boundary member bound) bound

private theorem beforeLiquidity_selectors (add : Bool) :
    let cb := bif add then V4.HookCallback.beforeAddLiquidity else .beforeRemoveLiquidity
    cb.selector ≠ V4.selAfterSwap ∧ cb.selector ≠ V4.selAfterAdd ∧
      cb.selector ≠ V4.selAfterRemove ∧ cb.selector ≠ Blanc.Chain.selTransfer := by
  cases add <;> decide +kernel

open Blanc.V4.Proof in
/-- On either enabled before-liquidity hook, the entry segment leaves the book unchanged,
extends it for the newly observed preimages, and incurs no pending delta or transfer allowance. -/
theorem manager_modifyLiquidity_before_segment {F m : Frame.Run.Node} {S : List Bytes} {G : Ghost}
    (frame : ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) (edge : SegEndN F m)
    (other : (frameKey F).hooks ≠ F.start.context.caller)
    (enabled : (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) ≠ 0)
    (fresh : FreshZero S (segPreN F m) (nodeWorldN F))
    (parse : ParseZero S (S ++ segPreN F m) (nodeWorldN F)) (related : RelOn S (nodeWorldN F) G) :
    ∃ G', RelOn (S ++ segPreN F m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S none F m G G' := by
  obtain ⟨_, _, _, skipped | ⟨_, _, child⟩⟩ :=
    manager_modifyLiquidity_firstChild frame finish sized entry edge.1 edge.2.1
  · exact (skipped.1.elim other enabled).elim
  obtain ⟨site, sp, _, path, call, atWorld, spawn, _, _, _, value, selector⟩ := child
  have ends : site = m := by
    by_contra ne
    have casesAt := edge.2.2.2 site (path.suffix.subset (spine_self_mem site))
      (path.boundary edge.1 edge.2.1) ne
    rcases casesAt with quiet | ⟨rfl, _⟩
    · rw [call, Bool.true_or] at quiet
      cases quiet
    · rw [managerFrame_entry_not_call frame] at call
      cases call
  subst site
  let add := decide (0 < (liquidityInputParams F.start.context.calldata).liquidityDelta.toInt)
  let cb := bif add then V4.HookCallback.beforeAddLiquidity else .beforeRemoveLiquidity
  change Blanc.Chain.calldataSelector sp.child.message.context.calldata = cb.selector at selector
  have distinct := beforeLiquidity_selectors add
  have noSwap := fun eq => distinct.1 (selector.symm.trans eq)
  have noAdd := fun eq => distinct.2.1 (selector.symm.trans eq)
  have noRemove := fun eq => distinct.2.2.1 (selector.symm.trans eq)
  have noTransfer := fun eq => distinct.2.2.2 (selector.symm.trans eq)
  refine quiet_segment_effect (show WordsEq (nodeWorldN F) (nodeWorldN m) by
    unfold nodeWorldN
    rw [atWorld]
    exact WordsEq.refl _) (fun _ => le_refl (0 : Int)) ?_ ?_ fresh parse related
  · intro c
    rw [spawn]
    unfold pendingOf V4.pendingAmount
    dsimp only
    by_cases foreign : RunsAs V4.manager F.start.context = false
    · simp only [ite_eq_left foreign]
    · simp only [ite_eq_right foreign, ite_eq_right noSwap, ite_eq_right (not_or_intro noAdd noRemove)]
  · intro c
    rw [spawn]
    unfold openedAllow
    dsimp only
    by_cases ether : c = 0
    · rw [ite_eq_left ether, value, U256.toNat_zero, ite_self]
    · rw [ite_eq_right ether]
      unfold Blanc.Chain.transferAmount?
      dsimp only
      cases kind : sp.child.message.kind with
      | create => rfl
      | call =>
        dsimp only
        rw [ite_eq_right (fun h => noTransfer h.2.2.2.2)]
        rfl

end Blanc.Lift.UniswapV4.PoolManager
