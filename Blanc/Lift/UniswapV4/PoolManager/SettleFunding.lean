import Blanc.Lift.UniswapV4.PoolManager.SettleEntry
import Blanc.Lift.UniswapV4.PoolManager.SyncBalanceQuery

/-! Settlement funding at the deployed entry to the common delta-posting routine. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- The funds a settlement posts come either from the frame's attached ether, or from
the difference between the token's static balance reply and the saved reserve. -/
def SettleFunding (root post : Frame.Run.Node) (ctx : CallContext) (tok paid : U256) : Prop :=
  (tok &&& mask160 = 0 ∧ paid = ctx.value ∧ QuietPrefix root post ∧
    post.start.state.world = root.start.state.world) ∨
  (tok &&& mask160 ≠ 0 ∧ ctx.value = 0 ∧ ∃ site resumed mid bal sp,
    QuietPrefix root site ∧ site.start.state.world = root.start.state.world ∧
    SyncQuery site resumed mid ctx tok bal sp ∧ QuietPrefix mid post ∧
    SyncStore ctx.recipient syncedCurrencySlotU256 0 mid.start.state.world post.start.state.world ∧
    let reserve := (root.start.state.world.transientStorage.getD ctx.recipient .empty).get syncedReserveSlotU256
    reserve.toNat ≤ bal.toNat ∧ paid = bal - reserve)

private theorem settle_after_query {mid fin : Frame.Run.Node} {ctx : CallContext} {bal reserve target ret tok : U256}
    {rest : List U256} (hs : SFunc.RunSpine cert mid t_34b9_c131 (some fin)) (hc : mid.start.context = ctx)
    (hst : mid.start.state.stack = bal :: reserve :: Bytes.toU256 [0x34,0xbe] :: target :: Bytes.toU256 [0x31,0xa1] :: ret :: tok :: rest) :
    ∃ post, SFunc.RunSpine cert post t_3473_c45 (some fin) ∧ post.start.context = ctx ∧
      post.start.state.stack = tok :: target :: Bytes.toU256 [0x31,0xa1] :: ret :: (bal - reserve) :: rest ∧
      QuietPrefix mid post ∧ SyncStore ctx.recipient syncedCurrencySlotU256 0 mid.start.state.world post.start.state.world ∧
      reserve.toNat ≤ bal.toNat := by
  let G := ∃ post, SFunc.RunSpine cert post t_3473_c45 (some fin) ∧ post.start.context = ctx ∧
    post.start.state.stack = tok :: target :: Bytes.toU256 [0x31,0xa1] :: ret :: (bal - reserve) :: rest ∧
    QuietPrefix mid post ∧ SyncStore ctx.recipient syncedCurrencySlotU256 0 mid.start.state.world post.start.state.world ∧
    reserve.toNat ≤ bal.toNat
  letI : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  let R := WithQuietPrefix mid (fun _ _ => G)
  have reach : R mid (some fin) := by
    have hm := Memory.ByteEq.refl mid.start.state.memory
    have hw : mid.start.state.world = mid.start.state.world := rfl
    dsimp only [t_34b9_c131] at hs
    step_spine_all
    intro pre
    cases hs with
    | @callRet _ nx checked _ _ _ _ _ d _ found op next pop body _ cont =>
      rw [show cert.prog[123]? = some t_2fed_c123 from rfl] at found
      cases Option.some.inj found
      have stack := pop.stack_eq
      rw [hst, List.singleton_append] at stack
      have rp := body.toRunP (ex := .reverted [] nx.start.state) (VisitOf.self nx.run) (fun h => by cases h)
      obtain ⟨le, hst, hm, hw⟩ := c123_spec rp (List.cons.inj stack).2.symm
        (fun j => (congrArg (fun m => m.byteAt j) pop.memory_eq).trans (hm j)) (pop.world_eq.trans hw)
      have hc := body.end_context.1.trans ((Blanc.Lift.parentNext_context next).1.trans hc)
      have before := pre.trans ((QuietPrefix.step next ((congrArg OpQuiet op).trans rfl)).trans
        (body.quietPrefix (entry := fun _ => false) (fun _ _ h _ => by cases h) (by decide +kernel)))
      have later : R checked (some fin) := by
        have hs := cont
        dsimp only [t_34be_c131] at hs
        step_spine_all
        refine syncStore_step hs hc hst hm hw ?_
        intro nx hs hc hst hm store
        have hw : nx.start.state.world = nx.start.state.world := rfl
        step_spine_all
        apply cpsStep_jump (f := t_3473_c45) rfl hs hc hst hm hw
        intro post run cx st _ world path
        exact ⟨post, run, cx, st, path, world ▸ store, le⟩
      exact later before
  exact reach (.refl _)

/-- Follow a returning settlement through the native/token branch to the common posting code. -/
theorem settle_funding {root fin : Frame.Run.Node} {ctx : CallContext} {M : Memory} {target ret : U256}
    {rest : List U256} (hs : SFunc.RunSpine cert root t_342d_c131 (some fin)) (hc : root.start.context = ctx)
    (hst : root.start.state.stack = target :: ret :: rest) (hm : root.start.state.memory.ByteEq M)
    (rules : ctx.block.rules.stateGas = none) (finish : Frame.rawFinished root.exit = true)
    (lo : 0x60 ≤ (M.wordAt 64).toNat) (hi : (M.wordAt 64).toNat + 36 < 2^256) :
    let tok := (root.start.state.world.transientStorage.getD ctx.recipient .empty).get syncedCurrencySlotU256
    ∃ post paid, SFunc.RunSpine cert post t_3473_c45 (some fin) ∧ post.start.context = ctx ∧
      post.start.state.stack = tok :: target :: Bytes.toU256 [0x31,0xa1] :: ret :: paid :: rest ∧
      SettleFunding root post ctx tok paid := by
  intro tok
  let G := ∃ post paid, SFunc.RunSpine cert post t_3473_c45 (some fin) ∧ post.start.context = ctx ∧
    post.start.state.stack = tok :: target :: Bytes.toU256 [0x31,0xa1] :: ret :: paid :: rest ∧
    SettleFunding root post ctx tok paid
  letI : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  let R := WithQuietPrefix root (fun _ _ => G)
  have reach : R root (some fin) := by
    have hw : root.start.state.world = root.start.state.world := rfl
    dsimp only [t_342d_c131] at hs
    repeat step_spine_input
    try norm_stack hst
    change _ = _ :: (tok &&& mask160) :: target :: ret :: tok :: rest at hst
    apply cpsStep_branch hs hc hst hm hw
    · intro nx zero hs hc hst hm hw
      dsimp only [t_346d_c131] at hs
      iterate 4 step_spine_input
      try norm_stack hst
      intro pre
      exact ⟨_, ctx.value, hs, hc, hst, Or.inl ⟨zero, rfl, pre, hw⟩⟩
    · intro nx nz hs hc hst hm hw
      dsimp only [t_3482_c131] at hs
      repeat step_spine_input
      refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide)).elim)
      intro nx zero hs hc hst hm hw
      dsimp only [t_3488_c131] at hs
      repeat step_spine_input
      try norm_stack hst
      intro pre
      have member := pre.suffix.subset (List.mem_of_getElem? (spine_zero _))
      obtain ⟨_, exitEq, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine root nx).mpr member
      obtain ⟨site, resumed, mid, bal, sp, first, world, query, cont, cx, stack⟩ :=
        balanceQuery_call hs hc hst hm hw rules nz lo hi (exitEq ▸ finish)
      obtain ⟨post, run, ctxEq, returned, later, store, le⟩ := settle_after_query cont cx stack
      exact ⟨post, _, run, ctxEq, returned,
        Or.inr ⟨nz, zero, site, resumed, mid, bal, sp, pre.trans first, world, query, later, store, le, rfl⟩⟩
  exact reach (.refl _)

private def settlementCallees (i : Nat) : Bool := [45, 53, 123, 128, 129, 138, 149, 173, 193].contains i

/-- A successful public settlement reaches the common posting routine with its decoded
beneficiary, its measured payment, and the continuation that returns to the ABI. -/
theorem manager_settle_funding {F : Frame.Run.Node} (frame : V4.Proof.ManagerFrame F)
    (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x11da60b4 ∨
      managerSelectorWord F.start.context = Nat.toU256 0x3dd45adb) :
    let ctx := F.start.context
    let sel := managerSelectorWord ctx
    let tgt := if sel = Nat.toU256 0x11da60b4 then ctx.caller else (Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).toAddress
    let tok := (F.start.state.world.transientStorage.getD ctx.recipient .empty).get syncedCurrencySlotU256
    V4.Unlocked F.start.state.world ∧ ∃ post fin paid, SFunc.RunSpine cert post t_3473_c45 (some fin) ∧
      SFunc.RunSpine cert fin t_07a2_c210 none ∧ post.start.context = ctx ∧
      post.start.state.stack = [tok, tgt.toU256, Bytes.toU256 [0x31,0xa1], Bytes.toU256 [0x07,0xa2], paid, Bytes.toU256 [32], sel] ∧
      SettleFunding F post ctx tok paid := by
  intro ctx sel tgt tok
  obtain ⟨call, pre, run, hc, hst, hm, hw, unlocked⟩ := manager_settle_entry frame finish sized entry
  refine ⟨unlocked, ?_⟩
  have member := pre.suffix.subset (List.mem_of_getElem? (spine_zero call.run))
  obtain ⟨_, exitEq, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F call).mpr member
  have callFinish : Frame.rawFinished call.exit = true := exitEq ▸ finish
  cases run with
  | callHalt _ found _ hn _ body =>
    rw [show cert.prog[131]? = some t_342d_c131 from rfl] at found
    cases Option.some.inj found
    obtain ⟨_, h⟩ := body.return_of_finished
      (SFunc.returnTree_closed (entry := settlementCallees) (messages := true) (by decide +kernel))
      (by decide +kernel) ((Blanc.Lift.parentNext_context hn).2 ▸ callFinish)
    cases h
  | @callRet _ inner fin _ _ _ _ _ d _ found op hn pop body _ cont =>
    rw [show cert.prog[131]? = some t_342d_c131 from rfl] at found
    cases Option.some.inj found
    have stack := pop.stack_eq
    rw [hst, List.singleton_append] at stack
    have world := pop.world_eq.trans hw
    have first := pre.trans (QuietPrefix.step hn ((congrArg OpQuiet op).trans rfl))
    have bound := c0InitMem_fmp.2
    obtain ⟨post, paid, run, cx, st, funding⟩ := settle_funding body
      ((Blanc.Lift.parentNext_context hn).1.trans hc) (List.cons.inj stack).2.symm
      (fun j => (congrArg (fun m => m.byteAt j) pop.memory_eq).trans (hm j)) frame.noStateGas
      ((Blanc.Lift.parentNext_context hn).2 ▸ callFinish) c0InitMem_fmp.1 (by omega)
    rw [world] at st funding
    refine ⟨post, fin, paid, run, cont, cx, st, ?_⟩
    rcases funding with ⟨zero, val, quiet, same⟩ | ⟨nz, zero, site, resumed, mid, bal, sp, quiet, same, query, tail, store, le, val⟩
    · exact Or.inl ⟨zero, val, first.trans quiet, same.trans world⟩
    · exact Or.inr ⟨nz, zero, site, resumed, mid, bal, sp, first.trans quiet, same.trans world, query, tail, store, world ▸ le, world ▸ val⟩

end Blanc.Lift.UniswapV4.PoolManager
