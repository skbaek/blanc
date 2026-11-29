import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityAfterHook

/-!
# The deployed `modifyLiquidity` from the delta join to its return, when the after hook runs

`LiquidityJoinAt.afterHook_call` composes the caller delta and event (`liquidity_delta_toAfter`),
the called after hook (`liquidity_afterCall_returns`) and the posting tail
(`liquidityTail_posted`): from the delta join, a frame whose hook is not the caller and has the
after flag for the change makes exactly one call, the after-liquidity hook call `site` with the
packet `LiquidityAfterPacket`, and after it resumes, posts the hook's delta and the caller's, and
returns. `LiquidityJoinAt.afterHook_site` reads the call ahead of the join as that site, and
`LiquidityJoinAt.afterHook_resume_finish` reads the finish ahead of it as the return after the
postings. The output is stated when the hook's reply is below `2^63` bytes (the producer condition):
the reply moves the free pointer by at most its length and `0x40`, which leaves room for the return.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

private def afterModifyCallees (i : Nat) : Bool :=
  [44, 46, 52, 62, 138, 139, 160, 174, 195, 198, 199, 204, 206].contains i

/-- A node running `RETURN` is not a call node. -/
private theorem runSpine_last_not_call {nd : Frame.Run.Node} {l : HaltOp}
    (hs : SFunc.RunSpine cert nd (.last l) none) : IsCallNode nd = false := by
  cases call : IsCallNode nd with
  | false => rfl
  | true =>
    obtain ⟨x, hx⟩ := isCallNode_getOp call
    cases hs with
    | last hat _ _ =>
      have op : nd.start.context.code.getOp nd.start.pc = some (.halt l) := hat
      rw [op] at hx
      cases hx

/-- A call node is not a finish node. -/
private theorem callNode_not_finish {nd : Frame.Run.Node} (call : IsCallNode nd = true) :
    IsFinishNode nd = false := by
  cases fin : IsFinishNode nd with
  | false => rfl
  | true =>
    obtain ⟨x, hx⟩ := isCallNode_getOp call
    obtain ⟨l, hl⟩ := isFinishNode_getOp fin
    rw [hx] at hl
    cases hl

/-- **From the delta join to the return, with the after hook called.** For a call or finish `m`
ahead of the join `nj`, when the hook word the frame holds at `0x120` is not the caller and has
the after flag for the change at `0x180`, the frame's first call from the join is the hook call
`site`: the manager calls the hook with no value and the after-liquidity packet of the joined
delta, in the world of the join. The child succeeds; the frame resumes at `resumed`, reaches its
`RETURN` at `last` with no further call, and between them posts the hook's delta and the caller's,
whose halves add up to the joined delta's, starting from the world the child left. `m` is `site`
or `last`. -/
theorem liquidity_join_afterHook_call {F nf nj m : Frame.Run.Node} {pool : V4.PoolKey}
    {off len c0 c1 x y z pd : U256} {f : Nat}
    (path : QuietPrefix F nj) (run : SFunc.RunSpine cert nj t_179e_c21 none)
    (context : nj.start.context = F.start.context)
    (stack : nj.start.state.stack = x :: y :: z :: pd :: amountsTail (keccakBytes pool.idPre) (feesDeltaWord c0 c1) off len)
    (memory : ∀ hi, nj.start.state.memory.AgreeOn 0x40 hi nf.start.state.memory)
    (freeF : nf.start.state.memory.wordAt 0x40 = Nat.toU256 f) (flo : 0x1e0 ≤ f) (fhi : f < 2 ^ 64)
    (small : len.toNat < 2 ^ 64)
    (finish : Frame.rawFinished F.exit = true) (ahead : m ∈ Frame.Run.spine nj.run)
    (bound : (IsCallNode m || IsFinishNode m) = true)
    (rules : F.start.context.block.rules.stateGas = none)
    (called : let Mf := nf.start.state.memory
      F.start.context.caller.toU256 ≠ (Mf.wordAt 0x120).and mask160W ∧
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) ≠ 0) :
    let Mf := nf.start.state.memory
    let fees := feesDeltaWord c0 c1
    let hooks := (Mf.wordAt 0x120).and mask160W
    ∃ site sp out hookDelta callerDelta resumed last,
      QuietPrefix nj site ∧ site.start.state.world = nj.start.state.world ∧ nodeSpawn site = some sp ∧
      sp.child.message.context.caller = F.start.context.recipient ∧
      sp.child.message.context.recipient = hooks.toAddress ∧ sp.child.message.context.value = 0 ∧
      sp.child.enteredWorld = nj.start.state.world ∧
      LiquidityAfterPacket sp.child.message.context.calldata F.start.context.caller Mf (joinDeltaWord pd fees) ∧
      site.parentNext = some resumed ∧
      (∃ g meter sub trail, sp.result = .ok (.success out g meter resumed.start.state.world sub trail)) ∧
      QuietPrefix resumed last ∧ SFunc.RunSpine cert last (.last .return_) none ∧
      LiquidityPosted F.start.context resumed last resumed.start.state.world (Mf.wordAt 0x120).toAddress
        (Mf.wordAt 0xa0) (Mf.wordAt 0xc0) hookDelta callerDelta fees (out.length < 2 ^ 63) ∧
      (hooks.and (liquidityReturnFlag (Mf.wordAt 0x180)) = 0 → hookDelta = 0) ∧
      (hooks.and (liquidityReturnFlag (Mf.wordAt 0x180)) ≠ 0 →
        out.length = 64 ∧ hookDelta.toNat = replyWord out 1) ∧
      (∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i + V4.balanceDeltaPart callerDelta.toNat i =
        V4.balanceDeltaPart (joinDeltaWord pd fees).toNat i) ∧
      Blanc.CL.toInt128 (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt =
        some (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt ∧
      Blanc.CL.toInt128 ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt =
        some ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt ∧
      (m = site ∨ m = last) := by
  intro Mf fees hooks
  let M := nj.start.state.memory
  have joinMem : M.AgreeOn 0x40 f Mf := memory f
  have free : M.wordAt 0x40 = Nat.toU256 f := by
    rw [Memory.wordAt_eq_of_agreeOn_off joinMem (by decide) (by omega)]
    exact freeF
  obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F nj).mpr
    (path.suffix.subset (spine_self_mem nj))
  have finishJ : Frame.rawFinished nj.exit = true := sameExit ▸ finish
  let G := ∃ site sp out hookDelta callerDelta resumed last,
      QuietPrefix nj site ∧ site.start.state.world = nj.start.state.world ∧ nodeSpawn site = some sp ∧
      sp.child.message.context.caller = F.start.context.recipient ∧
      sp.child.message.context.recipient = hooks.toAddress ∧ sp.child.message.context.value = 0 ∧
      sp.child.enteredWorld = nj.start.state.world ∧
      LiquidityAfterPacket sp.child.message.context.calldata F.start.context.caller Mf (joinDeltaWord pd fees) ∧
      site.parentNext = some resumed ∧
      (∃ g meter sub trail, sp.result = .ok (.success out g meter resumed.start.state.world sub trail)) ∧
      QuietPrefix resumed last ∧ SFunc.RunSpine cert last (.last .return_) none ∧
      LiquidityPosted F.start.context resumed last resumed.start.state.world (Mf.wordAt 0x120).toAddress
        (Mf.wordAt 0xa0) (Mf.wordAt 0xc0) hookDelta callerDelta fees (out.length < 2 ^ 63) ∧
      (hooks.and (liquidityReturnFlag (Mf.wordAt 0x180)) = 0 → hookDelta = 0) ∧
      (hooks.and (liquidityReturnFlag (Mf.wordAt 0x180)) ≠ 0 →
        out.length = 64 ∧ hookDelta.toNat = replyWord out 1) ∧
      (∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i + V4.balanceDeltaPart callerDelta.toNat i =
        V4.balanceDeltaPart (joinDeltaWord pd fees).toNat i) ∧
      Blanc.CL.toInt128 (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt =
        some (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt ∧
      Blanc.CL.toInt128 ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt =
        some ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt ∧
      (m = site ∨ m = last)
  have walk : SwapInputWalk nj m G nj none := by
    refine liquidity_delta_toAfterB run context stack (Memory.ByteEq.refl M) rfl free (by omega) fhi ?_
    intro nx N hs hc hst hm agree hw cast0 cast1 pre _ aheadX boundX
    have word (k : Nat) (lo : 0x40 ≤ k) (hi : k + 32 ≤ f) : N.wordAt k = Mf.wordAt k := by
      rw [Memory.wordAt_eq_of_agreeOn_off agree (by omega) hi,
        Memory.wordAt_eq_of_agreeOn_off joinMem lo hi]
    have byteN (j : Nat) (lo : 0x40 ≤ j) (hi : j < f) : N.byteAt j = Mf.byteAt j :=
      (agree j (by omega) hi).trans (joinMem j lo hi)
    rw [show M.wordAt 0x120 = Mf.wordAt 0x120 from Memory.wordAt_eq_of_agreeOn_off joinMem (by decide) (by omega)]
      at hst
    have exitX : nx.exit = nj.exit := by
      obtain ⟨_, same, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine nj nx).mpr (pre.suffix.subset (spine_self_mem nx))
      exact same
    have quietX : OpQuiet nx.start.getOp = true := by
      change OpQuiet (nx.start.context.code.getOp nx.start.pc) = true
      cases hs with
      | callHalt _ _ hop _ _ _ | callRet _ _ _ hop _ _ _ _ _ => rw [hop]; rfl
    have closed := SFunc.returnTree_closed (c := cert) (entry := afterModifyCallees) (messages := true)
      (by decide +kernel)
    cases hs with
    | callHalt _ found _ hn pb body =>
      cases Option.some.inj (found.symm.trans (show cert.prog[167]? = some t_385b_c167 from rfl))
      obtain ⟨_, impossible⟩ := body.return_of_finished closed (by decide +kernel)
        (by rw [(Blanc.Lift.parentNext_context hn).2, exitX]; exact finishJ)
      cases impossible
    | @callRet _ inner mid _ _ _ _ _ _ _ found _ hn pb body _ cont =>
      cases Option.some.inj (found.symm.trans (show cert.prog[167]? = some t_385b_c167 from rfl))
      have st := pb.stack_eq
      rw [hst, List.singleton_append] at st
      have N180 := word 0x180 (by decide) (by omega)
      obtain ⟨site, sp, out, hookDelta, callerDelta, toSite, atWorld, spawn, caller, recipient, value, entered,
          shape, ⟨resumed, nextSite, resumedWorld, quietTail⟩, ⟨g, meter, sub, trail, result⟩, midStack, midMem,
          midFree, zero, reply, sum⟩ :=
        liquidity_afterCall_returnsB body ((Blanc.Lift.parentNext_context hn).1.trans hc) (List.cons.inj st).2.symm
          (fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hm j)) (pb.world_eq.trans hw)
          ((word 0x40 (by decide) (by omega)).trans (by rw [← free]; exact
            (Memory.wordAt_eq_of_agreeOn_off joinMem (by decide) (by omega)).symm))
          (by omega) fhi small rules called.1 (by rw [N180]; exact called.2)
      obtain ⟨out', sf', fin'⟩ := exit_of_spine_finished (F := nj) (nd := nj) finishJ List.suffix_rfl
      have midExit : mid.exit = .ok (.finished out' sf') :=
        ((body.end_context.2.trans (Blanc.Lift.parentNext_context hn).2).trans exitX).trans fin'
      have midCtx : mid.start.context = F.start.context :=
        body.end_context.1.trans ((Blanc.Lift.parentNext_context hn).1.trans hc)
      obtain ⟨last, tailQ, ret, posted⟩ :=
        liquidityTail_posted cont midCtx midStack (Memory.ByteEq.refl _) rfl midExit
      have midWord (k : Nat) (lo : 0x80 ≤ k) (hi : k + 32 ≤ 0x1c0) :
          mid.start.state.memory.wordAt k = Mf.wordAt k := by
        rw [Memory.wordAt_eq_of_agreeOn_off midMem lo hi]
        exact word k (by omega) (by omega)
      rw [midWord 0x120 (by decide) (by omega), midWord 0xa0 (by decide) (by omega),
        midWord 0xc0 (by decide) (by omega)] at posted
      obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩ := shape
      rw [N180] at s0 zero reply
      rw [word 0xa0 (by decide) (by omega)] at s2
      rw [word 0xc0 (by decide) (by omega)] at s3
      rw [word 0xe0 (by decide) (by omega)] at s4
      rw [word 0x100 (by decide) (by omega)] at s5
      rw [word 0x120 (by decide) (by omega)] at s6
      have toSite' : QuietPrefix nx site := (QuietPrefix.step hn quietX).trans toSite
      have which : m = site ∨ m = last := by
        have atSite := toSite'.boundary aheadX boundX
        rw [spine_of_parentNext_some nextSite] at atSite
        rcases List.mem_cons.mp atSite with here | later
        · exact .inl here
        · have atLast := tailQ.boundary (quietTail.boundary later boundX) boundX
          rw [spine_of_runSpine_last ret] at atLast
          exact .inr (List.mem_singleton.mp atLast)
      refine ⟨site, sp, out, hookDelta, callerDelta, resumed, last, pre.trans toSite', atWorld, spawn,
        caller, recipient, value, entered, ⟨s0, s1, s2, s3, s4, s5, s6, s7⟩, nextSite,
        ⟨g, meter, sub, trail, resumedWorld ▸ result⟩, quietTail.trans tailQ, ret,
        ⟨fun n inFrame b => posted.hashed n
          (mem_spine_trans inFrame (quietTail.suffix.subset (spine_self_mem mid))) b,
          resumedWorld ▸ posted.steps,
          by obtain ⟨pn, q1, rest⟩ := posted.post; exact ⟨pn, quietTail.trans q1, resumedWorld ▸ rest⟩,
          fun small => posted.returns ⟨_, (toU256_toNat _).symm, by
            have : (2 : Nat) ^ 200 + 2 ^ 63 + 0x40 + 64 < 2 ^ 256 := by decide
            omega⟩⟩, zero, reply, sum, cast0, cast1, which⟩
  exact walk (.refl nj) List.suffix_rfl ahead bound

/-- `liquidity_join_afterHook_call` at the join of a frame that skips the before hook. -/
theorem LiquidityJoinAt.afterHook_call {F ne nf nj m : Frame.Run.Node} {pool : V4.PoolKey}
    {p : ModifyLiquidityParams} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (J : LiquidityJoinAt F ne nf nj pool p off len liq c0 c1 x y z pd Wf Wc)
    (finish : Frame.rawFinished F.exit = true) (ahead : m ∈ Frame.Run.spine nj.run)
    (bound : (IsCallNode m || IsFinishNode m) = true)
    (rules : F.start.context.block.rules.stateGas = none)
    (called : let Mf := nf.start.state.memory
      F.start.context.caller.toU256 ≠ (Mf.wordAt 0x120).and mask160W ∧
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) ≠ 0) :
    let Mf := nf.start.state.memory
    let fees := feesDeltaWord c0 c1
    let hooks := (Mf.wordAt 0x120).and mask160W
    ∃ site sp out hookDelta callerDelta resumed last,
      QuietPrefix nj site ∧ site.start.state.world = nj.start.state.world ∧ nodeSpawn site = some sp ∧
      sp.child.message.context.caller = F.start.context.recipient ∧
      sp.child.message.context.recipient = hooks.toAddress ∧ sp.child.message.context.value = 0 ∧
      sp.child.enteredWorld = nj.start.state.world ∧
      LiquidityAfterPacket sp.child.message.context.calldata F.start.context.caller Mf (joinDeltaWord pd fees) ∧
      site.parentNext = some resumed ∧
      (∃ g meter sub trail, sp.result = .ok (.success out g meter resumed.start.state.world sub trail)) ∧
      QuietPrefix resumed last ∧ SFunc.RunSpine cert last (.last .return_) none ∧
      LiquidityPosted F.start.context resumed last resumed.start.state.world (Mf.wordAt 0x120).toAddress
        (Mf.wordAt 0xa0) (Mf.wordAt 0xc0) hookDelta callerDelta fees (out.length < 2 ^ 63) ∧
      (hooks.and (liquidityReturnFlag (Mf.wordAt 0x180)) = 0 → hookDelta = 0) ∧
      (hooks.and (liquidityReturnFlag (Mf.wordAt 0x180)) ≠ 0 →
        out.length = 64 ∧ hookDelta.toNat = replyWord out 1) ∧
      (∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i + V4.balanceDeltaPart callerDelta.toNat i =
        V4.balanceDeltaPart (joinDeltaWord pd fees).toNat i) ∧
      Blanc.CL.toInt128 (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt =
        some (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt ∧
      Blanc.CL.toInt128 ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt =
        some ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt ∧
      (m = site ∨ m = last) :=
  liquidity_join_afterHook_call J.path J.run J.context J.stack J.memory
    ((Memory.wordAt_eq_of_agreeOn_off J.record.memory (by decide) (by decide)).trans J.record.entry.free)
    (by decide) (by decide) J.record.entry.length finish ahead bound rules called

/-- `liquidity_join_afterHook_call` at a join with its record at base `r`. -/
theorem LiquidityJoinAtB.afterHook_call {F ne nf nj m : Frame.Run.Node} {pool : V4.PoolKey}
    {p : ModifyLiquidityParams} {r : Nat} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (J : LiquidityJoinAtB F ne nf nj pool p r off len liq c0 c1 x y z pd Wf Wc)
    (finish : Frame.rawFinished F.exit = true) (ahead : m ∈ Frame.Run.spine nj.run)
    (bound : (IsCallNode m || IsFinishNode m) = true)
    (rules : F.start.context.block.rules.stateGas = none)
    (called : let Mf := nf.start.state.memory
      F.start.context.caller.toU256 ≠ (Mf.wordAt 0x120).and mask160W ∧
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) ≠ 0) :
    let Mf := nf.start.state.memory
    let fees := feesDeltaWord c0 c1
    let hooks := (Mf.wordAt 0x120).and mask160W
    ∃ site sp out hookDelta callerDelta resumed last,
      QuietPrefix nj site ∧ site.start.state.world = nj.start.state.world ∧ nodeSpawn site = some sp ∧
      sp.child.message.context.caller = F.start.context.recipient ∧
      sp.child.message.context.recipient = hooks.toAddress ∧ sp.child.message.context.value = 0 ∧
      sp.child.enteredWorld = nj.start.state.world ∧
      LiquidityAfterPacket sp.child.message.context.calldata F.start.context.caller Mf (joinDeltaWord pd fees) ∧
      site.parentNext = some resumed ∧
      (∃ g meter sub trail, sp.result = .ok (.success out g meter resumed.start.state.world sub trail)) ∧
      QuietPrefix resumed last ∧ SFunc.RunSpine cert last (.last .return_) none ∧
      LiquidityPosted F.start.context resumed last resumed.start.state.world (Mf.wordAt 0x120).toAddress
        (Mf.wordAt 0xa0) (Mf.wordAt 0xc0) hookDelta callerDelta fees (out.length < 2 ^ 63) ∧
      (hooks.and (liquidityReturnFlag (Mf.wordAt 0x180)) = 0 → hookDelta = 0) ∧
      (hooks.and (liquidityReturnFlag (Mf.wordAt 0x180)) ≠ 0 →
        out.length = 64 ∧ hookDelta.toNat = replyWord out 1) ∧
      (∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i + V4.balanceDeltaPart callerDelta.toNat i =
        V4.balanceDeltaPart (joinDeltaWord pd fees).toNat i) ∧
      Blanc.CL.toInt128 (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt =
        some (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt ∧
      Blanc.CL.toInt128 ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt =
        some ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt ∧
      (m = site ∨ m = last) :=
  liquidity_join_afterHook_call J.path J.run J.context J.stack J.memory
    ((Memory.wordAt_eq_of_agreeOn_off J.record.memory (by decide) (by have := J.record.entry.fits; omega)).trans
      J.record.entry.free) (by have := J.record.entry.positionMemory.low; omega) J.record.entry.fits
    J.record.entry.length finish ahead bound rules called

/-- **The pending amount of an after-liquidity hook call.** A call whose packet is an
after-liquidity packet of `delta` leaves pending, in a currency of the key it names, that side of
`delta` (`Blanc.V4.pendingAmount` reads ABI word 10 for both after-liquidity selectors), and
nothing in any other currency. -/
theorem LiquidityAfterPacket.pending {sp : Spawn} {caller : Address} {M : Memory} {delta : U256}
    (h : LiquidityAfterPacket sp.child.message.context.calldata caller M delta) (c : Address) (ctx : CallContext) :
    V4.Proof.pendingOf c ctx (some sp) =
      if RunsAs V4.manager ctx = false then 0
      else match (V4.calldataKey sp.child.message.context.calldata 1).side c with
        | some i => V4.balanceDeltaPart delta.toNat i
        | none => 0 := by
  have sel := h.selector
  unfold liquidityAfterSelector at sel
  have notSwap : Blanc.Chain.calldataSelector sp.child.message.context.calldata ≠ V4.selAfterSwap := by
    rw [sel]
    split <;> decide +kernel
  have liq : Blanc.Chain.calldataSelector sp.child.message.context.calldata = V4.selAfterAdd ∨
      Blanc.Chain.calldataSelector sp.child.message.context.calldata = V4.selAfterRemove := by
    rw [sel]
    split
    · exact .inl rfl
    · exact .inr rfl
  unfold V4.Proof.pendingOf V4.pendingAmount
  dsimp only
  rw [ite_eq_right notSwap, ite_eq_left liq, h.delta]
  rfl

/-- **The call ahead of the join is the after-liquidity hook call.** Under the hypotheses of
`LiquidityJoinAt.afterHook_call`, a call node `m` ahead of the join is reached from it with no call
or finish in between, in the world of the join; its child is the hook, called by the manager with
no value and the after-liquidity packet of the joined delta, and the amount it leaves pending in a
currency of the key is that side of the joined delta. -/
theorem LiquidityJoinAt.afterHook_site {F ne nf nj m : Frame.Run.Node} {pool : V4.PoolKey}
    {p : ModifyLiquidityParams} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (J : LiquidityJoinAt F ne nf nj pool p off len liq c0 c1 x y z pd Wf Wc)
    (finish : Frame.rawFinished F.exit = true) (ahead : m ∈ Frame.Run.spine nj.run)
    (call : IsCallNode m = true)
    (rules : F.start.context.block.rules.stateGas = none)
    (called : let Mf := nf.start.state.memory
      F.start.context.caller.toU256 ≠ (Mf.wordAt 0x120).and mask160W ∧
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) ≠ 0) :
    let Mf := nf.start.state.memory
    let fees := feesDeltaWord c0 c1
    QuietPrefix nj m ∧ m.start.state.world = nj.start.state.world ∧
      ∃ sp, nodeSpawn m = some sp ∧ sp.child.message.context.caller = F.start.context.recipient ∧
        sp.child.message.context.recipient = ((Mf.wordAt 0x120).and mask160W).toAddress ∧
        sp.child.message.context.value = 0 ∧ sp.child.enteredWorld = nj.start.state.world ∧
        LiquidityAfterPacket sp.child.message.context.calldata F.start.context.caller Mf (joinDeltaWord pd fees) ∧
        ∀ c, V4.Proof.pendingOf c F.start.context (nodeSpawn m) =
          if RunsAs V4.manager F.start.context = false then 0
          else match (V4.calldataKey sp.child.message.context.calldata 1).side c with
            | some i => V4.balanceDeltaPart (joinDeltaWord pd fees).toNat i
            | none => 0 := by
  intro Mf fees
  obtain ⟨site, sp, _, _, _, _, _, toSite, atWorld, spawn, caller, recipient, value, entered, shape, _, _, _, ret,
      _, _, _, _, _, _, which⟩ :=
    J.afterHook_call finish ahead (by rw [call, Bool.true_or]) rules called
  rcases which with rfl | rfl
  · exact ⟨toSite, atWorld, sp, spawn, caller, recipient, value, entered, shape,
      fun c => by rw [spawn]; exact shape.pending c _⟩
  · rw [runSpine_last_not_call ret] at call
    cases call

/-- **The finish ahead of the join is the return after the after hook.** Under the hypotheses of
`LiquidityJoinAt.afterHook_call`, a finish node `m` ahead of the join is the frame's `RETURN`: it
is reached with no call from the node `resumed` after the hook call `site`, whose child succeeded
with the reply `out`, and between them the frame posts the hook's delta and the caller's, starting
from the world the child left. The two deltas' halves add up to the joined delta's; the hook's is
zero unless the hook has the return-delta flag, and then is the second word of a 64-byte reply. -/
theorem LiquidityJoinAt.afterHook_resume_finish {F ne nf nj m : Frame.Run.Node} {pool : V4.PoolKey}
    {p : ModifyLiquidityParams} {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (J : LiquidityJoinAt F ne nf nj pool p off len liq c0 c1 x y z pd Wf Wc)
    (finish : Frame.rawFinished F.exit = true) (ahead : m ∈ Frame.Run.spine nj.run)
    (fin : IsFinishNode m = true)
    (rules : F.start.context.block.rules.stateGas = none)
    (called : let Mf := nf.start.state.memory
      F.start.context.caller.toU256 ≠ (Mf.wordAt 0x120).and mask160W ∧
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) ≠ 0) :
    let Mf := nf.start.state.memory
    let fees := feesDeltaWord c0 c1
    let hooks := (Mf.wordAt 0x120).and mask160W
    ∃ site sp out hookDelta callerDelta resumed,
      QuietPrefix nj site ∧ nodeSpawn site = some sp ∧ site.parentNext = some resumed ∧
      (∃ g meter sub trail, sp.result = .ok (.success out g meter resumed.start.state.world sub trail)) ∧
      QuietPrefix resumed m ∧ SFunc.RunSpine cert m (.last .return_) none ∧
      LiquidityPosted F.start.context resumed m resumed.start.state.world (Mf.wordAt 0x120).toAddress
        (Mf.wordAt 0xa0) (Mf.wordAt 0xc0) hookDelta callerDelta fees (out.length < 2 ^ 63) ∧
      (hooks.and (liquidityReturnFlag (Mf.wordAt 0x180)) = 0 → hookDelta = 0) ∧
      (hooks.and (liquidityReturnFlag (Mf.wordAt 0x180)) ≠ 0 →
        out.length = 64 ∧ hookDelta.toNat = replyWord out 1) ∧
      (∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i + V4.balanceDeltaPart callerDelta.toNat i =
        V4.balanceDeltaPart (joinDeltaWord pd fees).toNat i) ∧
      Blanc.CL.toInt128 (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt =
        some (pd.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt ∧
      Blanc.CL.toInt128 ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt =
        some ((Bytes.toU256 [15]).signextend pd + (Bytes.toU256 [15]).signextend fees).toInt := by
  intro Mf fees hooks
  obtain ⟨site, sp, out, hookDelta, callerDelta, resumed, last, toSite, _, spawn, _, _, _, _, _, nextSite,
      result, tail, ret, posted, zero, reply, sum, cast0, cast1, which⟩ :=
    J.afterHook_call finish ahead (by rw [fin, Bool.or_true]) rules called
  rcases which with rfl | rfl
  · rw [callNode_not_finish (callNode_resumed_kind spawn nextSite).1] at fin
    cases fin
  · exact ⟨site, sp, out, hookDelta, callerDelta, resumed, toSite, spawn, nextSite, result, tail, ret, posted,
      zero, reply, sum, cast0, cast1⟩

end Blanc.Lift.UniswapV4.PoolManager
