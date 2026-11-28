import Blanc.Lift.UniswapV4.PoolManager.SwapOuterParams

/-! # Hook selection and the unadjusted swap return on the manager's execution spine -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- The hook helper skips its callback for a self-call or when the beforeSwap permission is
clear. Both routes return the original amount, zero delta, and zero override. The other
route reaches the callback encoder with the five original arguments. -/
theorem beforeSwap_dispatchStep {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {hook key params dataOff dataLen ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3b44_c152 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = hook :: key :: params :: dataOff :: dataLen :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (skip : ∀ nx, endN = some nx → (hook.and mask160W = ctx.caller.toU256 ∨ hook.and 128 = 0) →
      nx.start.context = ctx → nx.start.state.stack = 0 :: 0 :: M.wordAt (params + Bytes.toU256 [32]).toNat :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → R nx endN)
    (invoke : ∀ nx, hook.and mask160W ≠ ctx.caller.toU256 → hook.and 128 ≠ 0 →
      SFunc.RunSpine cert nx t_3b7e_c152 endN → nx.start.context = ctx →
      nx.start.state.stack = dataOff :: dataLen :: params :: hook :: key :: ret :: 0 :: 0 ::
        M.wordAt (params + Bytes.toU256 [32]).toNat :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → R nx endN) : R nd endN := by
  dsimp only [t_3b44_c152] at hs
  step_spine_all
  norm_stack hst
  apply cpsStep_branch hs hc hst hm hw
  · intro nx other hs hc hst hm hw
    dsimp only [t_3b6f_c152] at hs
    step_spine_all
    apply cpsStep_branch hs hc hst hm hw
    · intro nx off hs hc hst hm hw
      dsimp only [t_3b77_c54] at hs
      step_spine_all
      apply cpsStep_ret hs hc hst hm hw
      intro mid he hc hst hm hw
      exact skip mid he (Or.inr off) hc hst hm hw
    · intro nx on hs hc hst hm hw
      exact invoke nx (U256.eqCheck_eq_zero_iff.mp other) on hs hc hst hm hw
  · intro nx self hs hc hst hm hw
    dsimp only [t_3d2d_c152] at hs
    step_spine_all
    norm_stack hst
    apply cpsStep_ret hs hc hst hm hw
    intro mid he hc hst hm hw
    exact skip mid he (Or.inl (U256.eqCheck_ne_zero_iff.mp self)) hc hst hm hw


/-- At the actual beforeSwap call site, either skip condition forces the ordinary
three-word return and resumes the outer swap before the selected call or finish. -/
theorem beforeSwap_skipped_call {F nd m : Frame.Run.Node} {endN : Option Frame.Run.Node} {G : Prop}
    {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {dest hook key params dataOff dataLen ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd (.callNext 152 t_064e_c236) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = dest :: hook :: key :: params :: dataOff :: dataLen :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (disabled : hook.and mask160W = ctx.caller.toU256 ∨ hook.and 128 = 0)
    (k : ∀ mid, SFunc.RunSpine cert mid t_064e_c236 endN → mid.start.context = ctx →
      mid.start.state.stack = 0 :: 0 :: M.wordAt (params + Bytes.toU256 [32]).toNat :: rest →
      mid.start.state.memory.ByteEq M → mid.start.state.world = W → BeforeBoundary F m G mid endN) :
    BeforeBoundary F m G nd endN := by
  refine BeforeBoundary.enterCall (F := F) (m := m) (G := G) (g := t_3b44_c152) rfl hs ?_
  intro nx d ek hn pb subrun resume
  have stack := pb.stack_eq
  rw [hst, List.singleton_append] at stack
  refine beforeSwap_dispatchStep (R := BeforeBoundary F m G) subrun ((parentNext_context hn).trans hc)
    (List.cons.inj stack).2.symm (fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hm j))
    (pb.world_eq.trans hw) ?_ ?_
  · intro mid he _ ctxEq stackEq memEq worldEq
    exact k mid (resume mid he) ctxEq stackEq memEq worldEq
  · intro _ other flagged
    exact False.elim (disabled.elim other flagged)



/-- The original three swap parameter words give the no-callback specification's exact input. -/
private theorem swapParams_noHook {cd : Bytes} {key : V4.PoolKey} {d a l : U256}
    (direction : d.toNat = Blanc.Chain.calldataWord cd 5)
    (amount : a.toNat = Blanc.Chain.calldataWord cd 6) (limit : l.toNat = Blanc.Chain.calldataWord cd 7) :
    V4.swapParams cd key none = some ⟨a.toInt, decide (d ≠ 0), l.toNat % 2^160, 0⟩ := by
  have d0 : d.toNat ≠ 0 ↔ d ≠ 0 := by
    constructor
    · intro h he
      exact h (he ▸ rfl)
    · intro h he
      exact h (U256.toNat_inj d 0 he)
  have aI : Blanc.CL.wrapI 256 a.toNat = a.toInt := by
    rw [wrapI_eq_bmod (by decide), Blanc.Lift.WordBits.toInt_eq_encode,
      BitVec.toInt_eq_toNat_bmod, Jaune.WordRepresentation.encode_toNat]
  simp only [V4.swapParams, ← direction, ← amount, ← limit, d0, aI, Blanc.Chain.bits, Nat.pow_zero, Nat.div_one]

/-- Arguments at the actual call to beforeSwap after the pool initialization check. -/
theorem outerSwap_toHookStep {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {len base limitPtr keyPtr pid off original : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_0623_c236 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = len :: base :: limitPtr :: keyPtr :: pid :: off :: original :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine cert nx (.callNext 152 t_064e_c236) endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 [0x3b,0x44] ::
        mask160W.and (M.wordAt (keyPtr + Bytes.toU256 [128]).toNat) :: keyPtr :: original :: off :: len ::
        Bytes.toU256 [0x06,0x4e] :: off :: len :: base :: limitPtr :: keyPtr :: pid ::
        (keyPtr + Bytes.toU256 [128]) :: original :: rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → R nx endN) : R nd endN := by
  dsimp only [t_0623_c236] at hs
  step_spine_all
  norm_stack hst
  exact k _ hs hc hst hm hw

/-- On the two paths that skip beforeSwap, the model input is the original calldata.
Starting at the initialized-pool continuation, the actual manager resumes at 0x06db
with the model's result and its bounded post-view. -/
theorem manager_swap_noHook {F nd m : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {S : List Bytes} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {len limitPtr keyPtr pid off original : U256} {rest : List U256}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : Blanc.Chain.calldataSelector F.start.context.calldata = V4.selSwap)
    (hs : SFunc.RunSpine cert nd t_0623_c236 endN) (hc : nd.start.context = ctx)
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
    let key := V4.Proof.frameKey F
    let allPre := S ++ V4.Proof.segPreN F m
    BeforeBoundary F m (∃ (mid : Frame.Run.Node) (q : Blanc.CL.SwapParams) (res : Blanc.CL.SwapResult),
      V4.swapParams F.start.context.calldata key none = some q ∧
      SFunc.RunSpine cert mid t_06db_c236 endN ∧ mid.start.context = ctx ∧ m ∈ Frame.Run.spine mid.run ∧
      Blanc.CL.swap (V4.poolView W key) q = .ok res ∧
      V4.Proof.ViewAgreesOn allPre key (V4.poolView mid.start.state.world key) res.view ∧
      (∀ t, res.view.ticks t ≠ (V4.poolView W key).ticks t → V4.tickPre key t ∈ allPre) ∧
      SwapCoreFrame allPre key q W mid.start.state.world) nd endN := by
  intro key allPre loc0 m0 boundary0
  refine outerSwap_toHookStep (R := BeforeBoundary F m _) hs hc stack hm hw ?_ loc0 m0 boundary0
  intro nx hs hc hst hm hw start ahead bound
  refine beforeSwap_skipped_call (F := F) (m := m) hs hc hst hm hw disabled ?_ start ahead bound
  intro nx run ctxEq stackEq mem world loc later boundary
  obtain ⟨mid, res, got⟩ := manager_swap_after_beforeHook hF hfin hsel run ctxEq stackEq mem world
    ha lo sp sane apart loc later boundary
  exact ⟨mid, _, res, swapParams_noHook direction amount limit, got⟩


end Blanc.Lift.UniswapV4.PoolManager
