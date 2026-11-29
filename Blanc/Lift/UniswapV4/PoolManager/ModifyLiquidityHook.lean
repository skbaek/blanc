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

/-- Every node of a frame's spine runs in the frame's context. -/
theorem context_of_mem_spine {F w : Frame.Run.Node} (hw : w ∈ Frame.Run.spine F.run) :
    w.start.context = F.start.context := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hw
  clear hw
  induction k generalizing F with
  | zero =>
    rw [spine_zero] at hk
    obtain ⟨rfl⟩ := Option.some.inj hk
    rfl
  | succ k ih =>
    cases hpn : F.parentNext with
    | none =>
      rw [spine_of_parentNext_none hpn, List.getElem?_cons_succ, List.getElem?_nil] at hk
      cases hk
    | some nx =>
      rw [spine_of_parentNext_some hpn, List.getElem?_cons_succ] at hk
      exact (ih hk).trans (parentNext_context hpn)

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

/-- What the before hook's return hands the manager's continuation `f`: the node `mid` that
resumes quietly after the frame's first call, in the world the child left, with the reply's
free pointer on the stack and memory still agreeing with `P0` on `0x80 .. 0x1c0`. -/
private def LiquidityResumeK (F : Frame.Run.Node) (ctx : CallContext) (P0 : Memory) (f : SFunc)
    (rest : List U256) (Q : Prop) : Prop :=
  ∀ site resumed mid w, V4.Proof.firstCallNode F = some site → site.parentNext = some resumed →
    QuietPrefix resumed mid → resumed.start.state.world = mid.start.state.world →
    SFunc.RunSpine cert mid f none → mid.start.context = ctx → mid.start.state.stack = w :: rest →
    mid.start.state.memory.AgreeOn 0x80 0x1c0 P0 → 0x1c0 ≤ (mid.start.state.memory.wordAt 64).toNat → Q

private theorem liquidity_call_child {F call : Frame.Run.Node} {f : SFunc} {ctx : CallContext}
    {W : World} {M P0 : Memory} {Q : Prop} {d ret target : U256} {rest : List U256} {add : Bool}
    (run : SFunc.RunSpine cert call (.callNext 139 f) none) (cx : call.start.context = ctx)
    (stack : call.start.state.stack = d :: target :: Nat.toU256 0x1c0 :: ret :: rest)
    (mem : call.start.state.memory.ByteEq M) (world : call.start.state.world = W)
    (finish : Frame.rawFinished F.exit = true) (rules : ctx.block.rules.stateGas = none)
    (sz : (M.wordAt 0x1c0).toNat < 2^160) (lo : 0x1c0 ≤ (M.wordAt 64).toNat) (hi : (M.wordAt 64).toNat < 2^64)
    (sel : Blanc.Chain.calldataSelector (M.read 0x1e0 (M.wordAt 0x1c0).toNat).1 =
      (Bytes.toU256 (liquiditySelectorBytes add)).toNat) (pre : QuietPrefix F call)
    (pool : M.AgreeOn 0x80 0x1c0 P0) (after : LiquidityResumeK F ctx P0 f rest Q) :
    LiquidityHookChild F ctx W target.toAddress add ∧ Q := by
  have enter {inner : Frame.Run.Node} {ek : Option Frame.Run.Node} {dest : U256}
      (next : call.parentNext = some inner) (pop : PopBurn [dest] call.start.state inner.start.state)
      (op : call.start.getOp = some (.jump .jump)) (body : SFunc.RunSpine cert inner t_3f25_c139 ek)
      (cont : ∀ mid, ek = some mid → SFunc.RunSpine cert mid f none) :
      LiquidityHookChild F ctx W target.toAddress add ∧ Q := by
    have path := pre.trans (QuietPrefix.step next ((congrArg OpQuiet op).trans rfl))
    have inFrame := path.suffix.subset (List.mem_of_getElem? (spine_zero inner.run))
    obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F inner).mpr inFrame
    obtain ⟨mid, rfl⟩ := body.return_of_finished
      (SFunc.returnTree_closed (entry := fun i => [62, 195].contains i) (messages := true) (by decide +kernel))
      (by decide +kernel) (sameExit ▸ finish)
    have st := pop.stack_eq
    rw [stack, List.singleton_append] at st
    have innerCx := (Blanc.Lift.parentNext_context next).1.trans cx
    obtain ⟨site, walk, atWorld, sp, out, spawn, sender, recipient, value, packet, entered,
        ⟨resumed, back, resumedWorld, tail⟩, _, midStack, midMem, midFree, _⟩ := c139_returned_child body
      innerCx (List.cons.inj st).2.symm
      (fun j => (congrArg (fun m => m.byteAt j) pop.memory_eq).trans (mem j))
      (pop.world_eq.trans world) rules sz lo (by omega)
    have first : V4.Proof.firstCallNode F = some site := by
      unfold V4.Proof.firstCallNode
      rw [(path.trans walk).findCall, spine_of_parentNext_some back,
        List.find?_cons_of_pos (callNode_resumed_kind spawn back).1]
    refine ⟨⟨site, sp, first, path.trans walk, (callNode_resumed_kind spawn back).1, atWorld, spawn,
      entered.trans atWorld, sender, recipient, value, ?_⟩,
      after site resumed mid _ first back tail resumedWorld (cont mid rfl) (body.end_context.1.trans innerCx)
        midStack (midMem.trans pool) midFree⟩
    rw [packet]
    exact sel.trans (by cases add <;> decide +kernel)
  cases run with
  | callHalt _ found op next pop body =>
    cases Option.some.inj (found.symm.trans (show cert.prog[139]? = some t_3f25_c139 from rfl))
    exact enter next pop op body (fun _ h => by cases h)
  | callRet _ _ found op next pop body _ cont =>
    cases Option.some.inj (found.symm.trans (show cert.prog[139]? = some t_3f25_c139 from rfl))
    exact enter next pop op body (fun _ h => by cases Option.some.inj h; exact cont)

private abbrev liquidityHeader (add : Bool) := bif add then t_1f36_c31 else t_1f36_c33
private abbrev liquidityRouter (add : Bool) := bif add then t_12aa_c31 else t_12aa_c33
private abbrev liquidityResume (add : Bool) := bif add then t_1f62_c31 else t_1fc1_c33

private theorem liquidity_packet_header {F m nd : Frame.Run.Node} {ctx : CallContext} {W : World}
    {M P0 : Memory} {Q : Prop} {target ret p : U256} {rest : List U256} {add : Bool}
    (hs : SFunc.RunSpine cert nd (liquidityHeader add) none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: Nat.toU256 0x1c0 :: Bytes.toU256 [0x12,0xaa] :: target ::
      Nat.toU256 0x1c0 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (finish : Frame.rawFinished F.exit = true) (rules : ctx.block.rules.stateGas = none)
    (low : 0x1e4 ≤ p.toNat) (high : p.toNat < 2^100) (selector : (M.read 0x1e0 4).1 = liquiditySelectorBytes add)
    (pool : M.AgreeOn 0x80 0x1c0 P0) (after : LiquidityResumeK F ctx P0 (liquidityResume add) rest Q) :
    WithQuietPrefix F (BeforeBoundary F m (LiquidityHookChild F ctx W target.toAddress add ∧ Q)) nd none := by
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
  have poolN : N.AgreeOn 0x80 0x1c0 P0 :=
    ((Memory.agreeOn_write_of_lt _ _ _ 64 _ (by rw [U256.length_toBytes]; decide)).trans
      (Memory.agreeOn_write_of_ge _ _ _ 0x1c0 _ (le_refl _))).trans pool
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
      WithQuietPrefix F (BeforeBoundary F m (LiquidityHookChild F ctx W target.toAddress add ∧ Q)) call none := by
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
        (by rw [free]; exact lo) (by rw [free]; exact hi) packet pre poolN after
  cases add <;> dsimp only [liquidityHeader, cond, t_1f36_c31, t_1f36_c33] at hs <;> step_spine_all <;>
    exact allocate hs hc hst hm hw

private theorem liquidity_arguments {F m nd : Frame.Run.Node} {ctx : CallContext} {W : World}
    {M P0 : Memory} {Q : Prop} {target ret dest back len off : U256} {rest : List U256} {add : Bool}
    (hs : SFunc.RunSpine cert nd (.callNext 171 (liquidityHeader add)) none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = dest :: Nat.toU256 0x1e4 :: ctx.caller.toU256 :: Nat.toU256 0xa0 ::
      Nat.toU256 0x140 :: off :: len :: back :: Nat.toU256 0x1c0 :: Bytes.toU256 [0x12,0xaa] ::
      target :: Nat.toU256 0x1c0 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (finish : Frame.rawFinished F.exit = true) (rules : ctx.block.rules.stateGas = none)
    (length : len.toNat < 2^64) (selector : (M.read 0x1e0 4).1 = liquiditySelectorBytes add)
    (pool : M.AgreeOn 0x80 0x1c0 P0) (after : LiquidityResumeK F ctx P0 (liquidityResume add) rest Q) :
    WithQuietPrefix F (BeforeBoundary F m (LiquidityHookChild F ctx W target.toAddress add ∧ Q)) nd none := by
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
    ((agree.mono (by decide) (by decide)).trans pool) after

private abbrev liquidityEncoder (add : Bool) := bif add then t_1ef3_c31 else t_1f7f_c33

/-- Both deployed before-liquidity encoders pass the selected packet to the first physical
hook call, and hand the call's return to the continuation after it. The signed change selects
the encoder before this point. -/
private theorem liquidity_encoder_resume {F m nd : Frame.Run.Node} {ctx : CallContext} {W : World}
    {M P0 : Memory} {Q : Prop} {target len off x y pid sel : U256} {rest : List U256} {add : Bool}
    (hs : SFunc.RunSpine cert nd (liquidityEncoder add) none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = (bif add then [x, y] else []) ++ target :: off :: Nat.toU256 0x140 ::
      len :: Nat.toU256 0xa0 :: pid :: sel :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (finish : Frame.rawFinished F.exit = true) (rules : ctx.block.rules.stateGas = none)
    (free : M.wordAt 64 = Nat.toU256 0x1c0) (length : len.toNat < 2^64)
    (pool : M.AgreeOn 0x80 0x1c0 P0)
    (after : LiquidityResumeK F ctx P0 (liquidityResume add)
      (off :: Nat.toU256 0x140 :: len :: Nat.toU256 0xa0 :: pid :: sel :: rest) Q) :
    WithQuietPrefix F (BeforeBoundary F m (LiquidityHookChild F ctx W target.toAddress add ∧ Q)) nd none := by
  cases add <;> dsimp only [liquidityEncoder, cond, t_1ef3_c31, t_1f7f_c33] at hs <;>
    dsimp only [cond, List.nil_append, List.cons_append] at hst <;> step_spine_all <;> try norm_stack hst
  all_goals
    rw [show (Bytes.toU256 [64]).toNat = 64 by decide, free] at hst hm
    apply liquidity_arguments hs hc hst hm hw finish rules length
    · exact (hookSelector_write _ _ _).trans (by decide)
    · exact (Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)).trans pool
    · exact after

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
    WithQuietPrefix F (BeforeBoundary F m (LiquidityHookChild F ctx W target.toAddress add)) nd none :=
  fun pre loc ahead bound => (liquidity_encoder_resume (P0 := M) (Q := True) hs hc hst hm hw finish rules free
    length (fun _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial) pre loc ahead bound).1

/-- After the before hook returns, either continuation reaches the position body's entry
`t_1587_c16` with no call or finish, keeping memory and world. -/
private theorem liquidity_resume_walk {mid : Frame.Run.Node} {ctx : CallContext} {W : World} {M : Memory}
    {w off len pid sel : U256} {add : Bool}
    (hs : SFunc.RunSpine cert mid (liquidityResume add) none) (hc : mid.start.context = ctx)
    (hst : mid.start.state.stack = [w, off, Nat.toU256 0x140, len, Nat.toU256 0xa0, pid, sel])
    (hm : mid.start.state.memory.ByteEq M) (hw : mid.start.state.world = W) :
    ∃ n1 x y, QuietPrefix mid n1 ∧ SFunc.RunSpine cert n1 t_1587_c16 none ∧ n1.start.context = ctx ∧
      n1.start.state.stack = [x, y, off, Nat.toU256 0x140, len, Nat.toU256 0xa0, pid, sel] ∧
      n1.start.state.memory.ByteEq M ∧ n1.start.state.world = W := by
  let G := ∃ n1 x y, QuietPrefix mid n1 ∧ SFunc.RunSpine cert n1 t_1587_c16 none ∧ n1.start.context = ctx ∧
      n1.start.state.stack = [x, y, off, Nat.toU256 0x140, len, Nat.toU256 0xa0, pid, sel] ∧
      n1.start.state.memory.ByteEq M ∧ n1.start.state.world = W
  let : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  have body {n : Frame.Run.Node} (hs : SFunc.RunSpine cert n t_1f64_c32 none) (hc : n.start.context = ctx)
      (hst : n.start.state.stack = [off, Nat.toU256 0x140, len, Nat.toU256 0xa0, pid, sel])
      (hm : n.start.state.memory.ByteEq M) (hw : n.start.state.world = W) :
      WithQuietPrefix mid (fun _ _ => G) n none := by
    dsimp only [t_1f64_c32] at hs
    step_spine_all
    apply cpsStep_jump (f := t_1587_c16) rfl hs hc hst hm hw
    intro nx hs hc hst hm hw pre
    exact ⟨nx, _, _, pre, hs, hc, hst, hm, hw⟩
  have walk {n : Frame.Run.Node} (hs : SFunc.RunSpine cert n (liquidityResume add) none)
      (hc : n.start.context = ctx)
      (hst : n.start.state.stack = [w, off, Nat.toU256 0x140, len, Nat.toU256 0xa0, pid, sel])
      (hm : n.start.state.memory.ByteEq M) (hw : n.start.state.world = W) :
      WithQuietPrefix mid (fun _ _ => G) n none := by
    cases add <;> dsimp only [liquidityResume, cond, t_1f62_c31, t_1fc1_c33] at hs <;> step_spine_all
    · apply cpsStep_jump (f := t_1f79_c34) rfl hs hc hst hm hw
      intro nx hs hc hst hm hw
      dsimp only [t_1f79_c34] at hs
      step_spine_all
      exact cpsStep_jump (f := t_1f64_c32) rfl hs hc hst hm hw (fun _ hs hc hst hm hw => body hs hc hst hm hw)
    · apply cpsStep_jump (f := t_1587_c16) rfl hs hc hst hm hw
      intro nx hs hc hst hm hw pre
      exact ⟨nx, _, _, pre, hs, hc, hst, hm, hw⟩
  exact walk hs hc hst hm hw (.refl mid)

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

/-- **The resumption after an enabled before-liquidity hook.** When the frame's first call `site`
is the before hook (its hook is not the caller and has the before flag for the change), the frame
resumes after it at a node `resumed` that runs in the frame's context and reaches the position body's entry `t_1587_c16`
with no call or finish, in the world the child left: the stack holds the ABI offsets and the pool
id as on the path that skips the hook, memory still holds the decoded key and parameters on
`0x80 .. 0x1c0`, and the free pointer is above them. This is what `LiquidityBodyAt.ofEntry` takes
with `resumed` as its start node. -/
theorem manager_modifyLiquidity_resume {F site : Frame.Run.Node}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true)
    (sized : V4.Proof.FrameSized F) (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (other : (V4.Proof.frameKey F).hooks ≠ F.start.context.caller)
    (enabled : (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) ≠ 0)
    (first : V4.Proof.firstCallNode F = some site) :
    ∃ resumed, site.parentNext = some resumed ∧ resumed.start.context = F.start.context ∧
    ∃ n1 x y len off keyMem, QuietPrefix resumed n1 ∧ SFunc.RunSpine cert n1 t_1587_c16 none ∧
      n1.start.context = F.start.context ∧ n1.start.state.world = resumed.start.state.world ∧
      len.toNat < 2 ^ 64 ∧
      n1.start.state.stack = [x, y, off, Nat.toU256 0x140, len, Nat.toU256 0xa0,
        keccakBytes (V4.Proof.frameKey F).idPre, Nat.toU256 0x5a6bcfda] ∧
      SwapInputKey F.start.context.calldata keyMem ∧
      n1.start.state.memory.AgreeOn 0x80 0x1c0 (liquidityPoolMemory keyMem F.start.context.calldata) ∧
      0x1c0 ≤ (n1.start.state.memory.wordAt 0x40).toNat := by
  have siteIn : site ∈ Frame.Run.spine F.run := List.mem_of_find?_eq_some first
  have siteCall : IsCallNode site = true := List.find?_some first
  have siteBound : (IsCallNode site || IsFinishNode site) = true := by rw [siteCall, Bool.true_or]
  obtain ⟨addr, -, -, -, nd, f, len, off, keyMem, pre, run, cx, world, small, route, decoded, mem⟩ :=
    manager_modifyLiquidity_before frame finish sized entry siteIn siteBound
  let G := ∃ resumed, site.parentNext = some resumed ∧ resumed.start.context = F.start.context ∧
    ∃ n1 x y len off keyMem, QuietPrefix resumed n1 ∧ SFunc.RunSpine cert n1 t_1587_c16 none ∧
      n1.start.context = F.start.context ∧ n1.start.state.world = resumed.start.state.world ∧
      len.toNat < 2 ^ 64 ∧
      n1.start.state.stack = [x, y, off, Nat.toU256 0x140, len, Nat.toU256 0xa0,
        keccakBytes (V4.Proof.frameKey F).idPre, Nat.toU256 0x5a6bcfda] ∧
      SwapInputKey F.start.context.calldata keyMem ∧
      n1.start.state.memory.AgreeOn 0x80 0x1c0 (liquidityPoolMemory keyMem F.start.context.calldata) ∧
      0x1c0 ≤ (n1.start.state.memory.wordAt 0x40).toNat
  have after (add : Bool) : LiquidityResumeK F F.start.context (liquidityPoolMemory keyMem F.start.context.calldata)
      (liquidityResume add) [off, Nat.toU256 0x140, len, Nat.toU256 0xa0,
        keccakBytes (V4.Proof.frameKey F).idPre, Nat.toU256 0x5a6bcfda] G := by
    intro site' resumed' mid w first' next' tail resumedWorld run' cx' st' agree free'
    cases Option.some.inj (first'.symm.trans first)
    obtain ⟨n1, x, y, q, run1, cx1, st1, mem1, w1⟩ :=
      liquidity_resume_walk run' cx' st' (Memory.ByteEq.refl _) rfl
    exact ⟨resumed', next', (parentNext_context next').trans (context_of_mem_spine siteIn), n1, x, y, len, off, keyMem, tail.trans q, run1, cx1, w1.trans resumedWorld.symm, small, st1, decoded,
      Memory.agreeOn_of_byteEq_left mem1 agree, by rw [Memory.wordAt_eq_of_byteEq mem1]; exact free'⟩
  generalize hst : nd.start.state.stack = st at route
  cases route with
  | body x y skip =>
    exact (skip.elim (fun eq => other (addr.symm.trans eq)) enabled).elim
  | add x _ _ _ =>
    exact (liquidity_encoder_resume (add := true) run cx hst mem world finish frame.noStateGas
      (liquidityPoolMemory_free _ _) small (fun _ _ _ => rfl) (after true) pre pre.suffix
      (pre.boundary siteIn siteBound) siteBound).2
  | remove _ _ _ =>
    exact (liquidity_encoder_resume (add := false) (x := 0) (y := 0) run cx hst mem world finish
      frame.noStateGas (liquidityPoolMemory_free _ _) small (fun _ _ _ => rfl) (after false) pre pre.suffix
      (pre.boundary siteIn siteBound) siteBound).2

private theorem beforeLiquidity_selectors (add : Bool) :
    let cb := bif add then V4.HookCallback.beforeAddLiquidity else .beforeRemoveLiquidity
    cb.selector ≠ V4.selAfterSwap ∧ cb.selector ≠ V4.selAfterAdd ∧
      cb.selector ≠ V4.selAfterRemove ∧ cb.selector ≠ Blanc.Chain.selTransfer := by
  cases add <;> decide +kernel

open Blanc.V4.Proof in
/-- A before-liquidity hook call leaves nothing pending. -/
theorem beforeLiquidity_pending_zero {sp : Spawn} {add : Bool}
    (selector : Blanc.Chain.calldataSelector sp.child.message.context.calldata =
      (bif add then V4.HookCallback.beforeAddLiquidity else .beforeRemoveLiquidity).selector)
    (c : Address) (ctx : CallContext) : pendingOf c ctx (some sp) = 0 := by
  have distinct := beforeLiquidity_selectors add
  have noSwap := fun eq => distinct.1 (selector.symm.trans eq)
  have noAdd := fun eq => distinct.2.1 (selector.symm.trans eq)
  have noRemove := fun eq => distinct.2.2.1 (selector.symm.trans eq)
  unfold pendingOf V4.pendingAmount
  dsimp only
  by_cases foreign : RunsAs V4.manager ctx = false
  · simp only [ite_eq_left foreign]
  · simp only [ite_eq_right foreign, ite_eq_right noSwap, ite_eq_right (not_or_intro noAdd noRemove)]

open Blanc.V4.Proof in
/-- A before-liquidity hook call with no value opens no allowance. -/
theorem beforeLiquidity_openedAllow_zero {sp : Spawn} {add : Bool}
    (selector : Blanc.Chain.calldataSelector sp.child.message.context.calldata =
      (bif add then V4.HookCallback.beforeAddLiquidity else .beforeRemoveLiquidity).selector)
    (value : sp.child.message.context.value = 0) (c : Address) (ctx : CallContext) :
    openedAllow c ctx (some sp) = 0 := by
  have noTransfer := fun eq => (beforeLiquidity_selectors add).2.2.2 (selector.symm.trans eq)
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
  refine quiet_segment_effect (show WordsEq (nodeWorldN F) (nodeWorldN m) by
    unfold nodeWorldN
    rw [atWorld]
    exact WordsEq.refl _) (fun _ => le_refl (0 : Int)) ?_ ?_ fresh parse related
  · intro c
    rw [spawn]
    exact beforeLiquidity_pending_zero selector c _
  · intro c
    rw [spawn]
    exact beforeLiquidity_openedAllow_zero selector value c _

end Blanc.Lift.UniswapV4.PoolManager
