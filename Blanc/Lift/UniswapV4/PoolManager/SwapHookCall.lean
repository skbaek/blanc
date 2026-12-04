import Blanc.Lift.UniswapV4.PoolManager.SwapHookReply
import Blanc.Lift.SpineCall

/-! # Return from the physical hook CALL on the manager's execution spine -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- Instructions immediately after the shared hook helper's CALL. -/
abbrev hookCallTail : SFunc :=
  .next (.plain .iszero) (.next (.push [0x3f, 0xc3] (by decide)) (.branch t_3f3d_c139 t_3fc3_c139))

private def replyInternal (i : Nat) : Bool := [54, 55, 56, 57, 62, 173, 195].contains i

private theorem replyInternal_closed (i : Nat) (g : SFunc) (active : replyInternal i = true)
    (found : cert.prog[i]? = some g) : g.internalOnly replyInternal = true :=
  SFunc.returnTree_closed (messages := false) (by decide +kernel) i g active found

/-- The observed message, returned buffer, and settled world of one hook call. -/
def HookCallReturn (site mid : Frame.Run.Node) (ctx : CallContext) (M : Memory)
    (target input size : U256) (rest : List U256) : Prop :=
    ∃ sp out, nodeSpawn site = some sp ∧
      sp.child.message.context.caller = ctx.recipient ∧ sp.child.message.context.recipient = target.toAddress ∧
      sp.child.message.context.value = 0 ∧ sp.child.message.context.calldata = (M.read input.toNat size.toNat).1 ∧
      sp.child.enteredWorld = site.start.state.world ∧
      (∃ resumed, site.parentNext = some resumed ∧ resumed.start.state.world = mid.start.state.world ∧
        QuietPrefix resumed mid) ∧
      (∃ g meter sub trail, sp.result = .ok (.success out g meter mid.start.state.world sub trail)) ∧
      mid.start.state.stack = M.wordAt 64 :: rest ∧ mid.start.state.memory.AgreeOn 0x80 0x1c0 M ∧
      0x1c0 ≤ (mid.start.state.memory.wordAt 64).toNat ∧
      HookReplyImage mid.start.state.memory (M.wordAt 64).toNat out

/-- A returning hook helper used the child at its own CALL instruction. The returned
buffer and resumed world come from that same child, including when it finished at entry. -/
theorem hookCall_reply {site mid : Frame.Run.Node} {M : Memory} {ctx : CallContext}
    {gas target size input dataPtr ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert site (.next (.message .call) hookCallTail) (some mid))
    (hc : site.start.context = ctx)
    (hst : site.start.state.stack = gas :: target :: 0 :: input :: size :: 0 :: 0 ::
      dataPtr :: target :: ret :: input :: rest)
    (hm : site.start.state.memory.ByteEq M) (rules : ctx.block.rules.stateGas = none)
    (sz : size.toNat < 2^160) (lo : 0x1c0 ≤ (M.wordAt 64).toNat) (hi : (M.wordAt 64).toNat < 2^200) :
    HookCallReturn site mid ctx M target input size rest := by
  cases hs with
  | @next _ resumed _ _ _ op run hn _ tail =>
    have noGas : site.start.context.block.rules.stateGas = none := hc ▸ rules
    obtain ⟨⟨flag, stack⟩, _, bytes⟩ := step_call hst run
    have mem : resumed.start.state.memory.ByteEq M := fun j =>
      (bytes j (by change 0 + 0 ≤ j; omega)).trans (hm j)
    have len := step_call_returnData_lt hst noGas sz run
    have ctxEq := (Blanc.Lift.parentNext_context hn).1.trans hc
    have world := tail.world_eq_of_tree entriesNoWorldWrite_ok (by decide +kernel)
    have good : SpineSeg (fun _ => True) (fun n => flag ≠ 0 ∧
        n.start.state.stack = M.wordAt 64 :: rest ∧ n.start.state.memory.AgreeOn 0x80 0x1c0 M ∧
        0x1c0 ≤ (n.start.state.memory.wordAt 64).toNat ∧
        HookReplyImage n.start.state.memory (M.wordAt 64).toNat resumed.start.state.machine.returnData)
        resumed (some mid) := by
      apply cps_unary_rd (by decide) rfl tail ctxEq stack mem
      intro a ha ca sa ma rd1
      apply cps_push_rd ha ca sa ma
      intro b hb cb sb mb rd2
      apply cps_branch_rd hb cb sb mb
      · intro c ok hr cr sr mr rd3
        have rd := rd3.trans (rd2.trans rd1)
        obtain ⟨stores, post⟩ := c139_success_reply (P := fun _ => True) hr cr sr mr
          (by rw [rd]; exact len) lo hi
        exact ⟨stores, fun n he => ⟨U256.eqCheck_eq_zero_iff.mp ok, by rw [← rd]; exact post n he⟩⟩
      · intro c _ hr cr sr mr _
        exact c139_revert_spec hr cr sr mr
    obtain ⟨flagOk, image⟩ := good.2 mid rfl
    obtain ⟨sp, spawn, _, caller, recipient, val, cd, entered, g, meter, sub, trail, result⟩ :=
      callNode_success op hn noGas hst stack flagOk
    refine ⟨sp, _, spawn, hc ▸ caller, recipient, val, ?_, entered, ⟨resumed, hn, world.symm, tail.quietPrefix replyInternal_closed (by decide +kernel)⟩, ⟨g, meter, sub, trail, ?_⟩, image⟩
    · rw [cd, Memory.read_eq_of_byteEq hm]
    · rw [world]; exact result


/-- Prior to dispatch, the common helper reads the packet size, takes the current gas
and passes the packet unchanged to its CALL. -/
theorem hookCall_toSite {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {M : Memory} {ctx : CallContext} {W : World}
    {target dataPtr ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3f25_c139 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = target :: dataPtr :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ site gas, SFunc.RunSpine cert site (.next (.message .call) hookCallTail) endN →
      site.start.context = ctx → site.start.state.stack = gas :: target :: 0 :: (dataPtr + Bytes.toU256 [32]) ::
        M.wordAt dataPtr.toNat :: 0 :: 0 :: dataPtr :: target :: ret :: (dataPtr + Bytes.toU256 [32]) :: rest →
      site.start.state.memory.ByteEq M → site.start.state.world = W → R site endN) : R nd endN := by
  dsimp only [t_3f25_c139] at hs
  step_spine_all
  norm_stack hst
  cases hs with
  | next op run hn _ tail =>
    obtain ⟨stack, mem, world⟩ := step_gas run
    rw [hst] at stack
    exact walk.step op rfl (by intro h; cases h) hn (k _ _ tail
      ((Blanc.Lift.parentNext_context hn).1.trans hc) stack
      (fun j => (congrArg (fun m => m.byteAt j) mem).trans (hm j)) (world.trans hw))

/-- A returning c139 contains the call site that supplied the callback. The suffix
locates it in the helper's original frame so its result can be used in history rules. -/
theorem c139_returned_child {nd mid : Frame.Run.Node} {M : Memory} {ctx : CallContext} {W : World}
    {target dataPtr ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3f25_c139 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = target :: dataPtr :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (rules : ctx.block.rules.stateGas = none) (sz : (M.wordAt dataPtr.toNat).toNat < 2^160)
    (lo : 0x1c0 ≤ (M.wordAt 64).toNat) (hi : (M.wordAt 64).toNat < 2^200) :
    ∃ site, QuietPrefix nd site ∧ site.start.state.world = W ∧
      HookCallReturn site mid ctx M target (dataPtr + Bytes.toU256 [32]) (M.wordAt dataPtr.toNat) rest := by
  letI origin : SpineOrigin := ⟨some nd⟩
  let post (n : Frame.Run.Node) := ∃ site, QuietPrefix nd site ∧
    site.start.state.world = W ∧
    HookCallReturn site n ctx M target (dataPtr + Bytes.toU256 [32]) (M.wordAt dataPtr.toNat) rest
  have reach : WithQuietPrefix nd (SpineSegAt (fun _ => True) post) nd (some mid) := by
    apply hookCall_toSite (R := WithQuietPrefix nd (SpineSegAt (fun _ => True) post)) hs hc hst hm hw
    intro site gas tail ctxEq stack mem world pre
    apply SpineSegAt.of_at
    intro _
    refine ⟨fun _ _ _ _ => trivial, fun n he => ?_⟩
    cases Option.some.inj he
    exact ⟨site, pre, world, hookCall_reply tail ctxEq stack mem rules sz lo hi⟩
  exact (SpineSegAt.run (reach (.refl nd)) (fun root hr => by cases Option.some.inj hr; exact List.suffix_rfl)).2 mid rfl



/-- From the internal call to c139, every return of the beforeSwap decoder carries the
parameters of the child actually called and the world settled by that child. -/
theorem beforeSwap_call_params {nd fin : Frame.Run.Node} {M : Memory} {ctx : CallContext} {W : World}
    {key : V4.PoolKey} {dest dataPtr innerRet keyPtr ret amount : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.callNext 139 t_3c66_c202) (some fin)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = dest :: key.hooks.toU256 :: dataPtr :: innerRet :: key.hooks.toU256 ::
      keyPtr :: ret :: 0 :: 0 :: amount :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (rules : ctx.block.rules.stateGas = none) (sz : (M.wordAt dataPtr.toNat).toNat < 2^160)
    (lo : 0x1c0 ≤ (M.wordAt 64).toNat) (hi : (M.wordAt 64).toNat < 2^200)
    (keyLo : 0x80 ≤ (Bytes.toU256 [64] + keyPtr).toNat)
    (keyHi : (Bytes.toU256 [64] + keyPtr).toNat + 32 ≤ 0x1c0)
    (keyFee : (M.wordAt (Bytes.toU256 [64] + keyPtr).toNat).toNat % 2^24 = key.fee.val)
    (original : amount.toNat = Blanc.Chain.calldataWord ctx.calldata 6) :
    ∃ site sp out fee delta adjusted, QuietPrefix nd site ∧
      nodeSpawn site = some sp ∧ sp.child.enteredWorld = W ∧
      sp.child.message.context.caller = ctx.recipient ∧ sp.child.message.context.recipient = key.hooks.toU256.toAddress ∧
      sp.child.message.context.value = 0 ∧ sp.child.message.context.calldata =
        (M.read (dataPtr + Bytes.toU256 [32]).toNat (M.wordAt dataPtr.toNat).toNat).1 ∧
      (∃ resumed, site.parentNext = some resumed ∧ resumed.start.state.world = fin.start.state.world ∧
        QuietPrefix resumed fin) ∧
      (∃ g meter sub trail, sp.result = .ok (.success out g meter fin.start.state.world sub trail)) ∧
      out.length = 96 ∧ V4.swapParams ctx.calldata key (some sp.result) = some ⟨adjusted.toInt,
        decide (Blanc.Chain.calldataWord ctx.calldata 5 ≠ 0), bits (Blanc.Chain.calldataWord ctx.calldata 7) 0 160, fee.toNat % 2^24⟩ ∧
      delta.toNat = (if V4.hookHas key.hooks V4.beforeSwapReturnsDeltaBit then replyWord out 1 else 0) ∧
      fin.start.state.stack = fee :: delta :: adjusted :: rest ∧ fin.start.state.memory.AgreeOn 0x80 0x1c0 M ∧
      0x1c0 ≤ (fin.start.state.memory.wordAt 64).toNat ∧ site.start.state.world = W := by
  cases hs with
  | @callRet _ nx mid _ _ _ _ _ d _ body op next pop subrun _ decode =>
    rw [show cert.prog[139]? = some t_3f25_c139 from rfl] at body
    obtain ⟨rfl⟩ := Option.some.inj body
    have st := pop.stack_eq
    rw [hst, List.singleton_append] at st
    have cx := (Blanc.Lift.parentNext_context next).1.trans hc
    obtain ⟨site, suffix, entryWorld, sp, out, spawn, caller, recipient, value, packet, enter, ⟨resumed, nextSite, resumedWorld, quietTail⟩,
        ⟨g, meter, sub, trail, result⟩, stack, kept, free, image⟩ :=
      c139_returned_child subrun cx (List.cons.inj st).2.symm
        (fun j => (congrArg (fun m => m.byteAt j) pop.memory_eq).trans (hm j))
        (pop.world_eq.trans hw) rules sz lo hi
    have feeAt := Memory.wordAt_eq_of_agreeOn (kept.mono keyLo keyHi)
    have response : replyBytes? sp.result = some out := by rw [result]; rfl
    have bound : (M.wordAt 64).toNat + 96 < 2^256 := by omega
    obtain ⟨_, params⟩ := beforeSwap_reply_params (P := fun _ => True) decode (subrun.end_context.1.trans cx)
      stack (Memory.ByteEq.refl _) image response bound (by rw [feeAt]; exact keyFee) original
    obtain ⟨size, fee, delta, adj, model, deltaEq, finalStack, finalMem⟩ := params fin rfl
    have world := decode.world_eq_of_tree entriesNoWorldWrite_ok (by decide +kernel)
    have first := QuietPrefix.step next (by change OpQuiet (nd.start.context.code.getOp nd.start.pc) = true; rw [op]; rfl)
    exact ⟨site, sp, out, fee, delta, adj, first.trans suffix, spawn, enter.trans entryWorld,
      caller, recipient, value, packet, ⟨resumed, nextSite, resumedWorld.trans world.symm,
        quietTail.trans (decode.quietPrefix replyInternal_closed (by decide +kernel))⟩,
      ⟨g, meter, sub, trail, world ▸ result⟩, size, model, deltaEq,
      finalStack, (finalMem.agreeOn _ _).trans kept, by rw [Memory.wordAt_eq_of_byteEq finalMem]; exact free,
      entryWorld⟩


end Blanc.Lift.UniswapV4.PoolManager
