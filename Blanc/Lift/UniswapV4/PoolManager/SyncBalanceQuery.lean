import Blanc.Lift.SpineCall
import Blanc.Lift.UniswapV4.PoolManager.SyncSpine

/-! The exact balanceOf child and returned reserve on the ERC-20 sync path. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

private def queryCallees (i : Nat) : Bool := [53, 138].contains i

/-- A successful static balance query at one concrete site on the manager's spine. -/
structure SyncQuery (site resumed mid : Frame.Run.Node) (ctx : CallContext)
    (tok balance : U256) (sp : Spawn) : Prop where
  spawn : nodeSpawn site = some sp
  next : site.parentNext = some resumed
  tail : QuietPrefix resumed mid
  world : mid.start.state.world = resumed.start.state.world
  kind : sp.child.message.kind = .call
  static : sp.child.message.context.isStatic = true
  value : sp.child.message.context.value = 0
  token : sp.child.message.context.recipient = tok.toAddress
  selector : calldataSelector sp.child.message.context.calldata = selBalanceOf
  account : Blanc.Chain.calldataWord sp.child.message.context.calldata 0 = ctx.recipient.toU256.toNat
  entered : sp.child.enteredWorld = site.start.state.world
  result : ∃ out gas meter sub trail, sp.result = .ok (.success out gas meter resumed.start.state.world sub trail)
  decoded : decodedWord? sp.result = some balance.toNat

private theorem sync_query_return {site mid : Frame.Run.Node} {tok gas ptr ret : U256} {rest : List U256}
    {ctx : CallContext}
    (run : SFunc.RunSpine cert site (.next (.message .staticcall) balanceQueryTail) (some mid))
    (cx : site.start.context = ctx) (rules : ctx.block.rules.stateGas = none)
    (stack : site.start.state.stack = gas :: tok :: ptr :: 36 :: ptr :: 32 :: ptr :: ret :: rest)
    (packet : let cd := (site.start.state.memory.read ptr.toNat 36).1
      calldataSelector cd = selBalanceOf ∧ Blanc.Chain.calldataWord cd 0 = ctx.recipient.toU256.toNat)
    (lo : 0x60 ≤ ptr.toNat) :
    ∃ resumed bal sp, SyncQuery site resumed mid ctx tok bal sp ∧ mid.start.state.stack = bal :: rest := by
  cases run with
  | @next _ resumed _ _ _ hop _ next _ tail =>
    have rp := tail.toRunP (ex := .reverted [] resumed.start.state) (VisitOf.self resumed.run) (fun h => by cases h)
    rcases staticCallNode_effects hop next (cx ▸ rules) stack with ⟨flag, _⟩ |
        ⟨sp, spawn, kind, static, value, token, cd, entered, flag, mem, g, meter, sub, trail, result⟩
    · exact (balanceQuery_refused rp flag).elim
    · obtain ⟨len, st, _, world⟩ := balanceQuery_decode rp flag rfl lo
      let out := resumed.start.state.machine.returnData
      let bal := Bytes.toU256 (out.take 32)
      have output : resumed.start.state.memory.wordAt ptr.toNat = bal := by
        rw [mem]
        exact Memory.wordAt_write_take32 _ _ out len
      have decoded : decodedWord? sp.result = some bal.toNat := by
        rw [result]
        unfold decodedWord? replyWord
        simp only [len, ↓reduceIte, Nat.mul_zero, List.drop_zero, List.take_append_of_le_length len]
        rfl
      rw [show (36 : U256).toNat = 36 by decide] at cd
      exact ⟨resumed, bal, sp, ⟨spawn, next, tail.quietPrefix
        (SFunc.returnTree_closed (entry := queryCallees) (messages := false) (by decide +kernel)) (by decide +kernel),
        world, kind, static, value, token, (by rw [cd]; exact packet.1), (by rw [cd]; exact packet.2), entered, ⟨out, g, meter, sub, trail, result⟩, decoded⟩,
        by rwa [output] at st⟩

/-- A returning balanceOfSelf with nonzero currency reaches STATICCALL with the
ABI encoding of balanceOf on the frame's recipient. -/
private theorem balanceQuery_site {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {tok ret : U256} {rest : List U256}
    {ctx : CallContext} {M : Memory} {W : World}
    (hs : SFunc.RunSpine cert nd t_3a92_c149 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = tok :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) (nz : tok &&& mask160 ≠ 0)
    (free : (M.wordAt 64).toNat + 36 < 2^256)
    (k : ∀ site gas, SFunc.RunSpine cert site (.next (.message .staticcall) balanceQueryTail) endN →
      site.start.context = ctx → site.start.state.stack =
        gas :: (tok &&& mask160) :: M.wordAt 64 :: 36 :: M.wordAt 64 :: 32 :: M.wordAt 64 :: ret :: rest →
      (let cd := (site.start.state.memory.read (M.wordAt 64).toNat 36).1
       calldataSelector cd = selBalanceOf ∧ Blanc.Chain.calldataWord cd 0 = ctx.recipient.toU256.toNat) →
      site.start.state.world = W → R site endN) : R nd endN := by
  dsimp only [t_3a92_c149] at hs
  step_spine_all
  try norm_stack hst
  change _ = _ :: (mask160 &&& tok) :: (mask160 &&& tok) :: ret :: rest at hst
  rw [WordBits.U256.and_comm mask160 tok] at hst
  refine cpsStep_branch hs hc hst hm hw (fun _ zero _ _ _ _ _ => (nz zero).elim) ?_
  intro nx _ hs hc hst hm hw
  dsimp only [t_3ab2_c149] at hs
  step_spine_all
  refine cpsStep_contextWord (word := fun c => c.recipient.toU256) (by decide) step_address hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  try norm_stack hst
  cases hs with
  | next op run hn _ tail =>
    obtain ⟨stack, mem, world⟩ := step_gas run
    rw [hst] at stack
    refine walk.step op rfl (by intro h; cases h) hn (k _ _ tail ((Blanc.Lift.parentNext_context hn).1.trans hc) stack ?_ (world.trans hw))
    rw [mem, Memory.read_eq_of_byteEq hm]
    change calldataSelector _ = selBalanceOf ∧ Blanc.Chain.calldataWord _ 0 = ctx.recipient.toU256.toNat
    have eq := U256.toNat_add_toU256_of_lt (x := M.wordAt 64) (n := 4) (by omega)
    change ((M.wordAt 64) + Bytes.toU256 [4]).toNat = (M.wordAt 64).toNat + 4 at eq
    rw [show (Bytes.toU256 [64]).toNat = 64 by decide, eq]
    exact (balanceOf_calldata_decode M (M.wordAt 64).toNat ctx.recipient).2

/-- Locate the static child on the actual execution spine and decode its reply. -/
theorem balanceQuery_returned_masked {nd mid : Frame.Run.Node} {tok ret : U256} {rest : List U256}
    {ctx : CallContext} {M : Memory} {W : World}
    (hs : SFunc.RunSpine cert nd t_3a92_c149 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = tok :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) (rules : ctx.block.rules.stateGas = none)
    (nz : tok &&& mask160 ≠ 0)
    (lo : 0x60 ≤ (M.wordAt 64).toNat) (hi : (M.wordAt 64).toNat + 36 < 2^256) :
    ∃ site resumed bal sp, QuietPrefix nd site ∧ site.start.state.world = W ∧
      SyncQuery site resumed mid ctx tok bal sp ∧ mid.start.state.stack = bal :: rest := by
  letI origin : SpineOrigin := ⟨some nd⟩
  let post (n : Frame.Run.Node) := ∃ site resumed bal sp, QuietPrefix nd site ∧ site.start.state.world = W ∧
    SyncQuery site resumed n ctx tok bal sp ∧ n.start.state.stack = bal :: rest
  have reach : WithQuietPrefix nd (SpineSegAt (fun _ => True) post) nd (some mid) := by
    apply balanceQuery_site (R := WithQuietPrefix nd (SpineSegAt (fun _ => True) post)) hs hc hst hm hw nz hi
    intro site gas tail ctxEq stack packet world pre
    apply SpineSegAt.of_at
    intro _
    refine ⟨fun _ _ _ _ => trivial, fun n he => ?_⟩
    cases Option.some.inj he
    obtain ⟨resumed, bal, sp, query, returned⟩ := sync_query_return tail ctxEq rules stack packet lo
    exact ⟨site, resumed, bal, sp, pre, world, {query with token := query.token.trans (mask160_and_toAddress tok)}, returned⟩
  exact (SpineSegAt.run (reach (.refl nd)) (fun root h => by cases Option.some.inj h; exact List.suffix_rfl)).2 mid rfl

/-- Locate the static child on the actual execution spine and decode its reply. -/
theorem balanceQuery_returned_child {nd mid : Frame.Run.Node} {tok ret : U256} {rest : List U256}
    {ctx : CallContext} {M : Memory} {W : World}
    (hs : SFunc.RunSpine cert nd t_3a92_c149 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = tok :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) (rules : ctx.block.rules.stateGas = none)
    (clean : tok = tok &&& mask160) (nz : tok ≠ 0)
    (lo : 0x60 ≤ (M.wordAt 64).toNat) (hi : (M.wordAt 64).toNat + 36 < 2^256) :
    ∃ site resumed bal sp, QuietPrefix nd site ∧ site.start.state.world = W ∧
      SyncQuery site resumed mid ctx tok bal sp ∧ mid.start.state.stack = bal :: rest := balanceQuery_returned_masked hs hc hst hm hw rules (by rwa [← clean]) lo hi

/-- Follow the internal call to balanceOfSelf and identify the continuation that consumes its reply. -/
theorem balanceQuery_call {call : Frame.Run.Node} {endN : Option Frame.Run.Node} {f : SFunc}
    {ctx : CallContext} {d tok ret : U256} {rest : List U256} {M : Memory} {W : World}
    (run : SFunc.RunSpine cert call (.callNext 149 f) endN) (hc : call.start.context = ctx)
    (hst : call.start.state.stack = d :: tok :: ret :: rest) (hm : call.start.state.memory.ByteEq M)
    (hw : call.start.state.world = W) (rules : ctx.block.rules.stateGas = none)
    (nz : tok &&& mask160 ≠ 0) (lo : 0x60 ≤ (M.wordAt 64).toNat) (hi : (M.wordAt 64).toNat + 36 < 2^256)
    (finish : Frame.rawFinished call.exit = true) :
    ∃ site resumed mid bal sp, QuietPrefix call site ∧ site.start.state.world = W ∧
      SyncQuery site resumed mid ctx tok bal sp ∧ SFunc.RunSpine cert mid f endN ∧
      mid.start.context = ctx ∧ mid.start.state.stack = bal :: rest := by
  have closed := SFunc.returnTree_closed (c := cert) (entry := queryCallees) (messages := true) (by decide +kernel)
  cases run with
  | callHalt _ found _ hn _ body =>
    rw [show cert.prog[149]? = some t_3a92_c149 from rfl] at found
    cases Option.some.inj found
    obtain ⟨_, h⟩ := body.return_of_finished closed (by decide +kernel)
      ((Blanc.Lift.parentNext_context hn).2 ▸ finish)
    cases h
  | @callRet _ nx mid _ _ _ _ _ d _ found op hn pop body _ cont =>
    rw [show cert.prog[149]? = some t_3a92_c149 from rfl] at found
    cases Option.some.inj found
    have stack := pop.stack_eq
    rw [hst, List.singleton_append] at stack
    have cx := (Blanc.Lift.parentNext_context hn).1.trans hc
    obtain ⟨site, resumed, bal, sp, walkedToSite, world, query, returned⟩ := balanceQuery_returned_masked body cx
      (List.cons.inj stack).2.symm (fun j => (congrArg (fun m => m.byteAt j) pop.memory_eq).trans (hm j))
      (pop.world_eq.trans hw) rules nz lo hi
    have first := (QuietPrefix.step hn (by change OpQuiet (call.start.context.code.getOp call.start.pc) = true; rw [op]; rfl)).trans walkedToSite
    exact ⟨site, resumed, mid, bal, sp, first, world, query, cont, body.end_context.1.trans cx, returned⟩

/-- The ERC-20 sync reads the balance on its sole external boundary, then saves its
currency and balance before STOP. -/
theorem sync_query_path {F call : Frame.Run.Node} {tok sel : U256}
    (frame : V4.Proof.ManagerFrame F) (finish : Frame.rawFinished F.exit = true)
    (nz : tok ≠ 0) (clean : tok = tok &&& mask160) (pre : QuietPrefix F call)
    (run : SFunc.RunSpine cert call (.callNext 149 t_0aea_c230) none) (hc : call.start.context = F.start.context)
    (hst : call.start.state.stack = [Bytes.toU256 [0x3a,0x92], tok, Bytes.toU256 [0x0a,0xea], tok, sel])
    (hm : call.start.state.memory.ByteEq c0InitMem) (hw : call.start.state.world = F.start.state.world) :
    ∃ site resumed mid stop bal sp w, QuietPrefix F site ∧ site.start.state.world = F.start.state.world ∧
      SyncQuery site resumed mid F.start.context tok bal sp ∧ QuietPrefix mid stop ∧
      SFunc.RunSpine cert stop (.last .stop) none ∧
      SyncStore V4.manager syncedCurrencySlotU256 tok mid.start.state.world w ∧
      SyncStore V4.manager syncedReserveSlotU256 bal w stop.start.state.world := by
  have member := pre.suffix.subset (List.mem_of_getElem? (Blanc.Chain.spine_zero call.run))
  obtain ⟨_, exitEq, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F call).mpr member
  have bound := c0InitMem_fmp.2
  obtain ⟨site, resumed, mid, bal, sp, first, world, query, cont, midContext, returned⟩ :=
    balanceQuery_call run hc hst hm hw frame.noStateGas (by rwa [← clean]) c0InitMem_fmp.1 (by omega) (exitEq ▸ finish)
  let G := ∃ stop w, QuietPrefix mid stop ∧ SFunc.RunSpine cert stop (.last .stop) none ∧
    SyncStore V4.manager syncedCurrencySlotU256 tok mid.start.state.world w ∧
    SyncStore V4.manager syncedReserveSlotU256 bal w stop.start.state.world
  letI : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  have endData : G := sync_token_stop (R := WithQuietPrefix mid (fun _ _ => G)) cont
    midContext returned (fun stop w halt currency reserve walked =>
      ⟨stop, w, walked, halt, (eq_of_beq frame.runsAs) ▸ currency, (eq_of_beq frame.runsAs) ▸ reserve⟩) (.refl mid)
  obtain ⟨stop, w, walked, halt, currency, reserve⟩ := endData
  exact ⟨site, resumed, mid, stop, bal, sp, w, pre.trans first, world, query, walked, halt, currency, reserve⟩

end Blanc.Lift.UniswapV4.PoolManager
