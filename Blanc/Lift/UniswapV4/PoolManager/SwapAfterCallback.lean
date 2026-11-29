import Blanc.Lift.UniswapV4.PoolManager.SwapAfterHook

/-!
# A swap's tail when the `afterSwap` callback runs

The other half of `swapTail_noCallback`. When the hook is not the caller and its address carries
the `afterSwap` flag, `Hooks.afterSwap` encodes the callback (`t_3e40_c156`), calls the hook
through the shared helper (`c199`, `c139`), reads the hook's returned delta when the address asks
for it (`t_45a9_c199`), adds it to the before-callback's unspecified half (`c160`, `c169`), and
joins at `t_3db8_c58`. This module follows those blocks on the actual spine: the call site with
its packet, at the world the event left, and from the node the frame resumes at the postings of
both deltas up to the `RETURN`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- **The `afterSwap` call of a swap**, as the ledger reads it: the call `site` runs at the world
`W` and enters its child there, with no value, the `afterSwap` selector, the key's two currencies
as the first two words after the sender and the swap's delta as the ninth; the child succeeded
and left the world the frame resumes with at `resumed`. -/
structure AfterSwapCall (ctx : CallContext) (W : World) (M : Memory) (hook key delta : U256)
    (site resumed : Frame.Run.Node) (sp : Spawn) : Prop where
  atWorld : site.start.state.world = W
  spawn : nodeSpawn site = some sp
  entered : sp.child.enteredWorld = W
  caller : sp.child.message.context.caller = ctx.recipient
  recipient : sp.child.message.context.recipient = hook.toAddress
  value : sp.child.message.context.value = 0
  selector : calldataSelector sp.child.message.context.calldata = V4.selAfterSwap
  currency0 : Blanc.Chain.calldataWord sp.child.message.context.calldata 1 =
    ((M.wordAt key.toNat).and mask160W).toNat
  currency1 : Blanc.Chain.calldataWord sp.child.message.context.calldata 2 =
    ((M.wordAt (key.toNat + 32)).and mask160W).toNat
  amount : Blanc.Chain.calldataWord sp.child.message.context.calldata 9 = delta.toNat
  next : site.parentNext = some resumed
  result : ∃ out g meter sub trail,
    sp.result = .ok (.success out g meter resumed.start.state.world sub trail)

/-- **From the enabled encoder to the hook's return.** On a finished frame the encoder's packet
reaches the hook: the call site carries the packet at the encoder's world, and the helper returns
to the reply decoder `t_45a9_c199` with the reply's address above the two halves of the
before-callback's delta and the swap's own, the memory of the key region kept. -/
theorem AfterSwapEncoderAt.returned_child {origin encoder mid : Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : World} {hook key params delta off len unspec spec ret : U256}
    {rest : List U256}
    (enc : AfterSwapEncoderAt origin encoder (some mid) ctx M W hook key params delta off len unspec spec ret rest)
    (finish : Frame.rawFinished origin.exit = true) (rules : ctx.block.rules.stateGas = none)
    (baseLo : 0x1c0 ≤ (M.wordAt 64).toNat) (baseHi : (M.wordAt 64).toNat < 2^64) (length : len.toNat < 2^64)
    (keyLo : 0x80 ≤ key.toNat) (keyHi : key.toNat + 64 ≤ 0x1c0) :
    ∃ site sp resumed back joined reply, QuietPrefix origin site ∧
      AfterSwapCall ctx W M hook key delta site resumed sp ∧ QuietPrefix resumed back ∧
      back.start.state.world = resumed.start.state.world ∧
      SFunc.RunSpine cert back t_45a9_c199 (some joined) ∧ SFunc.RunSpine cert joined t_18ed_c203 (some mid) ∧
      back.start.context = ctx ∧
      back.start.state.stack = reply :: ((hook.and (Bytes.toU256 [4])).eqCheck 0).eqCheck 0 :: Bytes.toU256 [0x18,0xed] ::
        Bytes.toU256 [0x3f,0x08] :: unspec :: Bytes.toU256 [0x3f,0x0e] :: spec :: delta :: ret :: params :: rest ∧
      back.start.state.memory.AgreeOn 0x80 0x1c0 M := by
  obtain ⟨last, atLast, final⟩ := spine_last_finish origin.run finish
  have member : last ∈ Frame.Run.spine origin.run := List.mem_of_getElem? (by rwa [← List.getLast?_eq_getElem?])
  have bound : (IsCallNode last || IsFinishNode last) = true := by rw [final, Bool.or_true]
  let G := ∃ site sp resumed back joined reply, QuietPrefix origin site ∧
      AfterSwapCall ctx W M hook key delta site resumed sp ∧ QuietPrefix resumed back ∧
      back.start.state.world = resumed.start.state.world ∧
      SFunc.RunSpine cert back t_45a9_c199 (some joined) ∧ SFunc.RunSpine cert joined t_18ed_c203 (some mid) ∧
      back.start.context = ctx ∧
      back.start.state.stack = reply :: ((hook.and (Bytes.toU256 [4])).eqCheck 0).eqCheck 0 :: Bytes.toU256 [0x18,0xed] ::
        Bytes.toU256 [0x3f,0x08] :: unspec :: Bytes.toU256 [0x3f,0x0e] :: spec :: delta :: ret :: params :: rest ∧
      back.start.state.memory.AgreeOn 0x80 0x1c0 M
  let R := WithQuietPrefix origin (BeforeBoundary origin last G)
  let _ : SpineStep R := inferInstanceAs (SpineStep (WithQuietPrefix origin (BeforeBoundary origin last G)))
  have finishedAt {x : Frame.Run.Node} (path : QuietPrefix origin x) : Frame.rawFinished x.exit = true := by
    obtain ⟨_, same, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine origin x).mpr (path.suffix.subset (spine_self_mem x))
    exact same ▸ finish
  have enter {call : Frame.Run.Node} {ek : Option Frame.Run.Node} {i : Nat} {f g : SFunc} {d : U256}
      {args : List U256} {N : Memory}
      (found : cert.prog[i]? = some g) (run : SFunc.RunSpine cert call (.callNext i f) ek)
      (cx : call.start.context = ctx) (stack : call.start.state.stack = d :: args)
      (mem : call.start.state.memory.ByteEq N) (world : call.start.state.world = W)
      (k : ∀ inner subEnd, SFunc.RunSpine cert inner g subEnd →
        (∀ after, subEnd = some after → SFunc.RunSpine cert after f ek) → inner.start.context = ctx →
        inner.start.state.stack = args → inner.start.state.memory.ByteEq N → inner.start.state.world = W →
        R inner subEnd) : R call ek := by
    intro pre
    have quiet : OpQuiet call.start.getOp = true := by
      change OpQuiet (call.start.context.code.getOp call.start.pc) = true
      cases run with
      | callHalt _ _ hop _ _ _ | callRet _ _ _ hop _ _ _ _ _ => rw [hop]; rfl
    exact BeforeBoundary.enterCall (F := origin) (m := last) (G := G) found run (by
      intro inner dest subEnd hn pop subrun cont
      have st := pop.stack_eq
      rw [stack, List.singleton_append] at st
      exact k inner subEnd subrun cont ((Blanc.Lift.parentNext_context hn).1.trans cx) (List.cons.inj st).2.symm
        (fun j => (congrArg (fun m => m.byteAt j) pop.memory_eq).trans (mem j)) (pop.world_eq.trans world)
        (pre.trans (.step hn quiet)))
  refine afterSwap_complete_packet (F := origin) (m := last) (G := G) enc.run enc.context enc.stack enc.memory enc.world
    rfl baseLo baseHi length ?_ enc.path enc.path.suffix (enc.path.boundary member bound) bound
  intro call N run cx stack mem world packet size sizeHi fLo fHi
  apply enter (g := t_459f_c199) rfl run cx stack mem world
  intro router subEnd hs afterRouter hc hst hm hw
  dsimp only [t_459f_c199] at hs
  step_spine_all
  try norm_stack hst
  apply enter (g := t_3f25_c139) rfl hs hc hst hm hw
  intro inner ek body afterHelper cx stack mem world pre _ _ _
  obtain ⟨back, rfl⟩ := body.return_of_finished
    (SFunc.returnTree_closed (entry := fun i => [62, 195].contains i) (messages := true) (by decide +kernel))
    (by decide +kernel) (finishedAt pre)
  obtain ⟨site, walk, atWorld, sp, out, spawn, sender, target, value, input, entered,
      ⟨resumed, next, sameWorld, quiet⟩, ⟨g, meter, sub, trail, result⟩, backStack, kept, _, _⟩ :=
    c139_returned_child body cx stack mem world rules sizeHi fLo (by omega)
  have decode := afterHelper back rfl
  have backExit : Frame.rawFinished back.exit = true := by rw [body.end_context.2]; exact finishedAt pre
  obtain ⟨joined, rfl⟩ := decode.return_of_finished
    (SFunc.returnTree_closed (entry := fun i => [52].contains i) (messages := true) (by decide +kernel))
    (by decide +kernel) backExit
  have at32 : (M.wordAt 64 + Bytes.toU256 [32]).toNat = (M.wordAt 64).toNat + 32 := by
    rw [WordBits.toNat_add_lt, show (Bytes.toU256 [32]).toNat = 32 by decide, Nat.mod_eq_of_lt (by omega)]
  rw [at32] at input
  obtain ⟨selector, amount, currencies⟩ := packet.calldata size
  obtain ⟨currency0, currency1⟩ := currencies keyLo (by omega)
  exact ⟨site, sp, resumed, back, joined, _, pre.trans walk,
    ⟨atWorld, spawn, entered.trans atWorld, sender, target, value, input ▸ selector, input ▸ currency0,
      input ▸ currency1, input ▸ amount, next, out, g, meter, sub, trail, sameWorld ▸ result⟩,
    quiet, sameWorld.symm, decode, afterRouter joined rfl, body.end_context.1.trans cx, backStack,
    kept.trans ((packet.under.mono (Nat.le_refl _) baseLo))⟩

private def replyHelpers (i : Nat) : Bool := [52, 58, 59, 60, 61, 160, 169, 174].contains i

/-- `c169` (the checked `int128` addition) by shape: a returning run leaves one word in place of
its two operands, with context, memory and world kept and no call in between. -/
private theorem int128Add_returns {nd mid : Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {a b ret : U256} {rest : List U256} (run : SFunc.RunSpine cert nd t_3d3a_c169 (some mid))
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = a :: b :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) :
    ∃ sum : U256, mid.start.context = ctx ∧ mid.start.state.stack = sum :: rest ∧
      mid.start.state.memory.ByteEq M ∧ mid.start.state.world = W ∧ QuietPrefix nd mid := by
  let G := ∃ sum : U256, mid.start.context = ctx ∧ mid.start.state.stack = sum :: rest ∧
      mid.start.state.memory.ByteEq M ∧ mid.start.state.world = W ∧ QuietPrefix nd mid
  let : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  let R := WithQuietPrefix nd (fun _ _ => G)
  have reach : R nd (some mid) := by
    have hs := run
    dsimp only [t_3d3a_c169] at hs
    step_spine_all
    try norm_stack hst
    apply cpsStep_branch hs hc hst hm hw
    · intro x _ hs hc hst hm hw
      dsimp only [t_3d80_c169] at hs
      apply cpsStep_ret hs hc hst hm hw
      intro n eq hc hst hm hw path
      cases Option.some.inj eq
      exact ⟨_, hc, hst, hm, hw, path⟩
    · intro x _ hs _ _ _ _ _
      exact (hs.false_of_alwaysHalts (by decide)).elim
  exact reach (.refl nd)

/-- **After the hook returns.** From the reply decoder `t_45a9_c199`, a finished frame reads the
hook's returned delta when the hook's address asks for it (and zero otherwise), adds it to the
before-callback's unspecified half, and joins: `Hooks.afterSwap` returns the hook's delta and the
caller's, whose halves add up to the swap's, with memory and world unchanged and no call in
between. -/
theorem afterSwap_reply_join {back joined mid : Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {reply flag unspec spec delta ret params : U256} {rest : List U256} {out : Bytes} {sf : Frame.State}
    (decode : SFunc.RunSpine cert back t_45a9_c199 (some joined))
    (tail : SFunc.RunSpine cert joined t_18ed_c203 (some mid)) (hc : back.start.context = ctx)
    (hst : back.start.state.stack = reply :: flag :: Bytes.toU256 [0x18,0xed] :: Bytes.toU256 [0x3f,0x08] ::
      unspec :: Bytes.toU256 [0x3f,0x0e] :: spec :: delta :: ret :: params :: rest)
    (hm : back.start.state.memory.ByteEq M) (hw : back.start.state.world = W)
    (finished : back.exit = .ok (.finished out sf)) :
    ∃ hookDelta callerDelta, mid.start.context = ctx ∧
      mid.start.state.stack = hookDelta :: callerDelta :: rest ∧ mid.start.state.memory.ByteEq M ∧
      mid.start.state.world = W ∧ QuietPrefix back mid ∧
      ∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i + V4.balanceDeltaPart callerDelta.toNat i =
        V4.balanceDeltaPart delta.toNat i := by
  have exitAt {x : Frame.Run.Node} (path : QuietPrefix back x) : x.exit = .ok (.finished out sf) := by
    obtain ⟨_, same, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine back x).mpr (path.suffix.subset (spine_self_mem x))
    exact same.trans finished
  -- the reply decoder leaves the hook's returned word, or zero
  have decoded : ∃ r : U256, joined.start.context = ctx ∧
      joined.start.state.stack = r :: Bytes.toU256 [0x3f,0x08] :: unspec :: Bytes.toU256 [0x3f,0x0e] :: spec ::
        delta :: ret :: params :: rest ∧
      joined.start.state.memory.ByteEq M ∧ joined.start.state.world = W ∧ QuietPrefix back joined := by
    let G := ∃ r : U256, joined.start.context = ctx ∧
      joined.start.state.stack = r :: Bytes.toU256 [0x3f,0x08] :: unspec :: Bytes.toU256 [0x3f,0x0e] :: spec ::
        delta :: ret :: params :: rest ∧
      joined.start.state.memory.ByteEq M ∧ joined.start.state.world = W ∧ QuietPrefix back joined
    let : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
    let R := WithQuietPrefix back (fun _ _ => G)
    have reach : R back (some joined) := by
      have hs := decode
      dsimp only [t_45a9_c199] at hs
      step_spine_all
      try norm_stack hst
      apply cpsStep_branchTo hs hc hst hm hw
      · intro x _ hs hc hst hm hw
        dsimp only [t_45b0_c199] at hs
        step_spine_all
        apply cpsStep_branch hs hc hst hm hw
        · intro y _ hs hc hst hm hw
          dsimp only [t_45b9_c199] at hs
          step_spine_all
          try norm_stack hst
          apply cpsStep_ret hs hc hst hm hw
          intro n eq hc hst hm hw path
          cases Option.some.inj eq
          exact ⟨_, hc, hst, hm, hw, path⟩
        · intro y _ hs _ _ _ _ _
          exact (hs.false_of_alwaysHalts (by decide)).elim
      · intro x g _ found hs hc hst hm hw
        cases Option.some.inj (found.symm.trans (show cert.prog[52]? = some t_3a8d_c52 from rfl))
        dsimp only [t_3a8d_c52] at hs
        step_spine_all
        try norm_stack hst
        apply cpsStep_ret hs hc hst hm hw
        intro n eq hc hst hm hw path
        cases Option.some.inj eq
        exact ⟨_, hc, hst, hm, hw, path⟩
    exact reach (.refl back)
  obtain ⟨r, joinedCtx, joinedStack, joinedMem, joinedWorld, toJoined⟩ := decoded
  clear hc hst hm hw
  let G := ∃ hookDelta callerDelta, mid.start.context = ctx ∧
      mid.start.state.stack = hookDelta :: callerDelta :: rest ∧ mid.start.state.memory.ByteEq M ∧
      mid.start.state.world = W ∧ QuietPrefix back mid ∧
      ∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i + V4.balanceDeltaPart callerDelta.toNat i =
        V4.balanceDeltaPart delta.toNat i
  let : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  let R := WithQuietPrefix joined (fun _ _ => G)
  have reach : R joined (some mid) := by
    have hs := tail
    have hc := joinedCtx
    have hst := joinedStack
    have hm := joinedMem
    have hw := joinedWorld
    dsimp only [t_18ed_c203] at hs
    step_spine_all
    intro toCast
    -- the hook's word as an `int128`
    obtain ⟨inner, cast, body, cont, enter, cx, args, mem1, world1, _⟩ :=
      returning_callee (g := t_3785_c160) rfl hs hc hst hm hw (exitAt (toJoined.trans toCast))
    obtain ⟨word, _, st, memB⟩ := (c160_spec (P := fun _ => True) body cx args mem1).2 cast rfl
    have through := body.quietPrefix
      (SFunc.returnTree_closed (entry := replyHelpers) (messages := false) (by decide +kernel)) (by decide +kernel)
    have worldB := (body.world_eq_of_tree entriesNoWorldWrite_ok (by decide +kernel)).trans world1
    clear hs hc hst hm hw
    have hs := cont
    have hc := body.end_context.1.trans cx
    have hst := st
    have hm := memB
    have hw := worldB
    refine (show R cast (some mid) from ?_) ((toCast.trans enter).trans through)
    dsimp only [t_3f08_c203] at hs
    step_spine_all
    try norm_stack hst
    intro toAdd
    -- added to the before-callback's unspecified half
    obtain ⟨inner2, added, body2, cont2, enter2, cx2, args2, mem2, world2, _⟩ :=
      returning_callee (g := t_3d3a_c169) rfl hs hc hst hm hw (exitAt (toJoined.trans toAdd))
    obtain ⟨sum, sumCtx, sumStack, sumMem, sumWorld, through2⟩ := int128Add_returns body2 cx2 args2 mem2 world2
    clear hs hc hst hm hw
    have hs := cont2
    have hc := sumCtx
    have hst := sumStack
    have hm := sumMem
    have hw := sumWorld
    refine (show R added (some mid) from ?_) ((toAdd.trans enter2).trans through2)
    dsimp only [t_3f0e_c203] at hs
    step_spine_all
    apply cpsStep_jump (f := t_3db8_c58) rfl hs hc hst hm hw
    intro y hs hc hst hm hw toY
    obtain ⟨hookDelta, callerDelta, a, b, c, e, through3, halves⟩ :=
      afterSwap_join hs hc hst hm hw (exitAt (toJoined.trans toY))
    exact ⟨hookDelta, callerDelta, a, b, c, e, toJoined.trans (toY.trans through3), halves⟩
  exact reach (.refl joined)

private def callbackCallees (i : Nat) : Bool :=
  [44, 52, 58, 59, 60, 61, 62, 138, 139, 160, 169, 173, 174, 195, 197, 199, 203].contains i

/-- **A swap's tail when the `afterSwap` callback runs**: the hook is not the caller and its
address carries the `afterSwap` flag. From the internal call to `Hooks.afterSwap`, a finished frame
reaches the callback's call site with no call before it, at the world `W` the event left, with the
packet the ledger reads (`AfterSwapCall`). From the node the frame resumes at, with the world the
hook left, it makes no further call: the hook's delta and the caller's add up to the swap's, both
are posted, and the frame returns. -/
theorem swapTail_callback {call : Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {d hookW keyPtr params delta off len before hookPtr r0 : U256} {rest : List U256} {out : Bytes}
    {sf : Frame.State}
    (run : SFunc.RunSpine cert call (.callNext 156 t_078f_c7) none) (hc : call.start.context = ctx)
    (hst : call.start.state.stack = d :: hookW :: keyPtr :: params :: delta :: off :: len :: before ::
      Bytes.toU256 [0x07,0x8f] :: keyPtr :: Bytes.toU256 [0x07,0xa2] :: hookPtr :: Bytes.toU256 [32] :: r0 :: rest)
    (hm : call.start.state.memory.ByteEq M) (hw : call.start.state.world = W)
    (finished : call.exit = .ok (.finished out sf)) (rules : ctx.block.rules.stateGas = none)
    (other : hookW.and mask160W ≠ ctx.caller.toU256) (enabled : hookW.and 64 ≠ 0)
    (freeLo : 0x1c0 ≤ (M.wordAt 64).toNat) (freeHi : (M.wordAt 64).toNat < 2 ^ 64) (length : len.toNat < 2 ^ 64)
    (keyLo : 0x80 ≤ keyPtr.toNat) (keyHi : keyPtr.toNat + 64 ≤ 0x1c0)
    (hookLo : 0x80 ≤ hookPtr.toNat) (hookHi : hookPtr.toNat + 32 ≤ 0x1c0) :
    ∃ site sp resumed first last hookDelta callerDelta, QuietPrefix call site ∧
      AfterSwapCall ctx W M hookW keyPtr delta site resumed sp ∧
      QuietPrefix resumed first ∧ QuietPrefix first last ∧
      SFunc.RunSpine cert last (.last .return_) none ∧
      (∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i + V4.balanceDeltaPart callerDelta.toNat i =
        V4.balanceDeltaPart delta.toNat i) ∧
      SwapPosted ctx first last resumed.start.state.world (M.wordAt hookPtr.toNat).toAddress
        (M.wordAt keyPtr.toNat) (M.wordAt (keyPtr.toNat + 32)) hookDelta callerDelta := by
  have enter {inner : Frame.Run.Node} {dest : U256} (hn : call.parentNext = some inner)
      (pop : PopBurn [dest] call.start.state inner.start.state) (op : call.start.getOp = some (.jump .jump)) :
      QuietPrefix call inner ∧ inner.start.context = ctx ∧
        inner.start.state.stack = hookW :: keyPtr :: params :: delta :: off :: len :: before ::
          Bytes.toU256 [0x07,0x8f] :: keyPtr :: Bytes.toU256 [0x07,0xa2] :: hookPtr :: Bytes.toU256 [32] :: r0 :: rest ∧
        inner.start.state.memory.ByteEq M ∧ inner.start.state.world = W ∧
        inner.exit = .ok (.finished out sf) := by
    have stack := pop.stack_eq
    rw [hst, List.singleton_append] at stack
    exact ⟨QuietPrefix.step hn ((congrArg OpQuiet op).trans rfl), (Blanc.Lift.parentNext_context hn).1.trans hc,
      (List.cons.inj stack).2.symm, fun j => (congrArg (fun m => m.byteAt j) pop.memory_eq).trans (hm j),
      pop.world_eq.trans hw, (Blanc.Lift.parentNext_context hn).2.trans finished⟩
  have exitOf {a x : Frame.Run.Node} (path : QuietPrefix a x) : x.exit = a.exit := by
    obtain ⟨_, same, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine a x).mpr (path.suffix.subset (spine_self_mem x))
    exact same
  have closed := SFunc.returnTree_closed (c := cert) (entry := callbackCallees) (messages := true) (by decide +kernel)
  cases run with
  | callHalt _ found op hn pop body =>
    cases Option.some.inj (found.symm.trans (show cert.prog[156]? = some t_3d81_c156 from rfl))
    obtain ⟨_, impossible⟩ := body.return_of_finished closed (by decide +kernel)
      (by rw [(enter hn pop op).2.2.2.2.2]; rfl)
    cases impossible
  | @callRet _ inner mid _ _ _ _ _ _ _ found op hn pop body _ cont =>
    cases Option.some.inj (found.symm.trans (show cert.prog[156]? = some t_3d81_c156 from rfl))
    obtain ⟨toInner, cx, st, mem, world, fin⟩ := enter hn pop op
    -- the two tests select the encoder
    let G := ∃ encoder, AfterSwapEncoderAt inner encoder (some mid) ctx M W hookW keyPtr params delta off len
      ((Bytes.toU256 [15]).signextend before) (before.arithmeticShiftRight (Bytes.toU256 [128]).toNat)
      (Bytes.toU256 [0x07,0x8f]) (keyPtr :: Bytes.toU256 [0x07,0xa2] :: hookPtr :: Bytes.toU256 [32] :: r0 :: rest)
    let : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
    let R := WithQuietPrefix inner (fun _ _ => G)
    have reach : R inner (some mid) := by
      have hs := body
      have hc := cx
      have hst := st
      have hm := mem
      have hw := world
      dsimp only [t_3d81_c156] at hs
      step_spine_all
      try norm_stack hst
      refine cpsStep_branch hs hc hst hm hw ?_
        (fun _ same _ _ _ _ _ _ => (other (U256.eqCheck_ne_zero_iff.mp same).symm).elim)
      intro nx _ hs hc hst hm hw
      dsimp only [t_3da6_c156] at hs
      step_spine_all
      try norm_stack hst
      refine cpsStep_branch hs hc hst hm hw (fun _ disabled _ _ _ _ _ _ => (enabled disabled).elim) ?_
      intro nx _ hs hc hst hm hw path
      exact ⟨_, path, other, enabled, hs, hc, hst, hm, hw⟩
    obtain ⟨encoder, enc⟩ := reach (.refl inner)
    obtain ⟨site, sp, resumed, back, joined, reply, toSite, theCall, toBack, backWorld, decode, tail, backCtx,
        backStack, backMem⟩ := enc.returned_child (by rw [fin]; rfl) rules freeLo freeHi length keyLo keyHi
    have backExit : back.exit = .ok (.finished out sf) :=
      (exitOf toBack).trans ((Blanc.Lift.parentNext_context theCall.next).2.trans ((exitOf toSite).trans fin))
    obtain ⟨hookDelta, callerDelta, midCtx, midStack, midMem, midWorld, toMid, halves⟩ :=
      afterSwap_reply_join decode tail backCtx backStack (Memory.ByteEq.refl _) rfl backExit
    obtain ⟨last, toLast, halt, posted⟩ := swapTail_posted cont midCtx midStack midMem midWorld
      (body.end_context.2.trans fin) (by omega) (by omega)
    rw [Memory.wordAt_eq_of_agreeOn (backMem.mono hookLo hookHi),
      Memory.wordAt_eq_of_agreeOn (backMem.mono keyLo (by omega)),
      Memory.wordAt_eq_of_agreeOn (backMem.mono (by omega) (by omega)), backWorld] at posted
    exact ⟨site, sp, resumed, mid, last, hookDelta, callerDelta, toInner.trans toSite, theCall,
      toBack.trans toMid, toLast, halt, halves, posted⟩

end Blanc.Lift.UniswapV4.PoolManager
