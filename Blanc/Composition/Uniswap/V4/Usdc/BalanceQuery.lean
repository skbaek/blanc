import Blanc.Lift.DelegateCallBoundary
import Blanc.Lift.DispatchEffects
import Blanc.Lift.ReturnDataStep
import Blanc.Lift.SpineEnds
import Blanc.Uniswap.V4.Usdc.BalanceQueryTail
import Blanc.Composition.Uniswap.V4.Usdc.PackedBalance
import Blanc.Composition.Uniswap.V4.Usdc.V2BoolFrame
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed

/-! # The committed V2.2 USDC balance answer -/

namespace Blanc.V4.Usdc.BalanceQuery

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl
open Blanc.Lift.UniswapV4.PoolManager (calldataWord_shr_of_selector mask160 mask160_and_toAddress_toU256)

variable {F x y : Frame.Run.Node} {e : Option Frame.Run.Node} {m : Memory}
  {a : Address} {d : U256} {rest : List U256}

private def queryHelpers : List Bool :=
  (List.range cert.prog.length).map fun i => i == 46 || i == 96

private theorem queryHelpers_checked : entriesNoFinish false cert.prog queryHelpers = true := by
  decide +kernel

/-- The external getter's body passes the decoded address into the packed reader. -/
private theorem body (hs : SFunc.RunSpine cert x t_2adf_c46 (some y))
    (hc : x.start.context = F.start.context) (hst : x.start.state.stack = a.toU256 :: d :: rest)
    (hm : x.start.state.memory.ByteEq m) (hw : x.start.state.world = F.start.state.world)
    (recipient : F.start.context.recipient = usdc) (loc : (⟨some F⟩ : SpineOrigin).At x) :
    ∃ value, y.start.state.stack = value :: rest ∧ y.start.state.world = F.start.state.world ∧
      y.start.state.memory.ByteEq ((m.write 0 a.toU256.toBytes).write 32 (9 : U256).toBytes) ∧
      value.toNat = usdcToken.balance F.start.state.world a := by
  let Q := fun r : Frame.Run.Node =>
    ∃ value, r.start.state.stack = value :: rest ∧ r.start.state.world = F.start.state.world ∧
      r.start.state.memory.ByteEq ((m.write 0 a.toU256.toBytes).write 32 (9 : U256).toBytes) ∧
      value.toNat = usdcToken.balance F.start.state.world a
  have : SpineStep (fun r endN => LocatedReturn F Q r endN) :=
    inferInstanceAs (SpineStep (LocatedReturn F Q))
  suffices walked : LocatedReturn F Q x (some y) from walked loc y rfl
  unfold t_2adf_c46 at hs
  repeat step_spine_input
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro g inner mid found run ctx stack mem world _ hs hc
  obtain ⟨value, hst, hw, hm, answer⟩ :=
    Packed.readWordMemory found run ((congrArg CallContext.recipient ctx).trans recipient) stack mem world
  rw [toAddress_toU256] at hm answer
  unfold t_2aea_c46 at hs
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ out mem world _ same eq
  cases Option.some.inj (ended.symm.trans eq)
  exact ⟨value, out, world, mem, answer⟩

private theorem returnSlice {c : Cert} {off size : U256} {out : Bytes}
    (hs : SFunc.RunPrefix c x (.last .return_) e)
    (stack : x.start.state.stack = off :: size :: rest)
    (read : (x.start.state.memory.read off.toNat size.toNat).1 = out) :
    Ends F (F.exit.map Frame.Exit.output = .ok out) x e := by
  intro loc committed
  have rootExit := CallView.spine_exit_eq (F := F) (loc.subset (spine_self_mem x))
  have finished : Frame.rawFinished x.exit = true := rootExit ▸ committed
  obtain ⟨bytes, state, hexit⟩ := rawFinished_form finished
  have hop := hs.headOp_eq
  rcases x with ⟨r, result, run⟩
  have stepEq : step r = (HaltOp.step r.context r.state .return_).map Step.exit := by
    unfold step
    rw [show r.getOp = some (.halt .return_) from hop]
  have actual := (prefix_of_halt run stepEq).2
  change result = .ok (.finished bytes state) at hexit
  change result = F.exit at rootExit
  rw [hexit] at actual rootExit
  rw [← rootExit, Except.map, Frame.Exit.output,
    (UniswapV4.PoolManager.HaltOp.run_return_finished stack actual.symm).1, read]

private theorem encode {value : U256} {W : World}
    (hs : SFunc.RunPrefix cert x t_0444_c154 e) (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = value :: rest) (hm : x.start.state.memory.ByteEq m)
    (hw : x.start.state.world = W) (pointer : m.wordAt 64 = 128) :
    Ends F (F.exit.map Frame.Exit.output = .ok value.toBytes) x e := by
  have : SpineStep (fun r ek => Ends F (F.exit.map Frame.Exit.output = .ok value.toBytes) r ek) :=
    inferInstanceAs (SpineStep (Ends F (F.exit.map Frame.Exit.output = .ok value.toBytes)))
  have : SpineCut (fun r ek => Ends F (F.exit.map Frame.Exit.output = .ok value.toBytes) r ek) :=
    inferInstanceAs (SpineCut (Ends F (F.exit.map Frame.Exit.output = .ok value.toBytes)))
  unfold t_0444_c154 at hs
  iterate 4 step_spine_input
  rw [show Bytes.toU256 [64] = 64 by decide,
    show (64 : U256).toNat = 64 by decide, pointer] at hst
  iterate 4 step_spine_input
  have kept : (m.write 128 value.toBytes).wordAt 64 = 128 :=
    (Memory.wordAt_write_disjoint _ _ _ _ (.inr (by decide))).trans pointer
  change _ = (m.write 128 value.toBytes).wordAt 64 :: 128 :: rest at hst
  rw [kept] at hst
  repeat step_spine_input
  apply returnSlice hs (off := 128) (size := 32) hst
  change (nx.start.state.memory.read 128 32).1 = value.toBytes
  change Memory.ByteEq _ (m.write 128 value.toBytes) at hm
  rw [Memory.read_eq_of_agreeOn (hm.agreeOn 128 (128 + 32))]
  simpa only [U256.length_toBytes] using Memory.read_write_exact m 128 value.toBytes

/-- A committed V2.2 delegated frame answers with the requested account's entry balance. -/
theorem implementation {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcFrame codes .v22 fork F) (runtime : codes.code .v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : calldataSelector F.start.context.calldata = selBalanceOf) :
    F.exit.map Frame.Exit.output =
      .ok (wordOf (usdcToken.balance F.start.state.world (BoolFrame.account F))) := by
  let answer := wordOf (usdcToken.balance F.start.state.world (BoolFrame.account F))
  let R := Ends F (F.exit.map Frame.Exit.output = .ok answer)
  have : SpineStep (fun r ek => R r ek) := inferInstanceAs (SpineStep R)
  have : SpineCut (fun r ek => R r ek) := inferInstanceAs (SpineCut R)
  suffices walked : R F none from walked (List.suffix_refl _) frame.committed
  have selected : calldataSelector F.start.context.calldata = 0x70a08231 :=
    selector.trans (show selBalanceOf = 0x70a08231 by decide +kernel)
  have sel : word F.start.context.calldata = 0x70a08231 :=
    calldataWord_shr_of_selector selected (by decide)
  refine v22Routes.enter frame.toUsdcRuns runtime cert_check sel
    (show cert.prog[v22Routes.search.index 0x70a08231]? = some t_09dd_c154 from rfl)
    (fun _ hs => Ends.of_finishAhead (C := fun _ _ => False) (FinishAhead.revert hs)) ?_
  intro x hs hc hst hm hw
  unfold t_09dd_c154 at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro x _ hs hc hst hm hw
    unfold t_09ef_c154 at hs
    repeat step_spine_input
    exact Ends.of_finishAhead (C := fun _ _ => False) (FinishAhead.revert hs)
  intro x _ hs hc hst hm hw
  unfold t_09f3_c154 at hs
  repeat step_spine_input
  change _ = _ :: (mask160 &&& Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0)) :: _ at hst
  rw [WordBits.U256.and_comm mask160, mask160_and_toAddress_toU256] at hst
  refine cpsPre_enterCall (fun _ _ _ h => Ends.irr h)
    (show cert.prog[46]? = some t_2adf_c46 from rfl) hs hc hst hm hw ?_
  intro inner ek hs hc hst hm hw cont loc committed
  have member := loc.subset (spine_self_mem inner)
  have finished : Frame.rawFinished inner.exit = true :=
    CallView.spine_exit_eq (F := F) member ▸ committed
  obtain ⟨mid, returned, run⟩ := return_of_noFinish (i := 46) queryHelpers_checked
    (show queryHelpers.getD 46 false = true by decide +kernel) rfl hs finished
  have innerLoc : (⟨some F⟩ : SpineOrigin).At inner := fun _ eq => by
    cases Option.some.inj eq
    exact loc
  obtain ⟨value, stack, world, memory, exactAnswer⟩ :=
    body run hc hst hm hw (beq_iff_eq.mp frame.runsAs) innerLoc
  have ptr : (((initial.write 0 (BoolFrame.account F).toU256.toBytes).write 32
      (9 : U256).toBytes)).wordAt 64 = 128 := by
    rw [Memory.wordAt_write_disjoint _ _ _ _ (.inl (Nat.le_refl 64)),
      Memory.wordAt_write_disjoint _ _ _ _ (.inl (show 32 ≤ 64 by decide))]
    exact Memory.wordAt_write_self _ _ _
  have midLoc := run.returnAt innerLoc
  have bytes := encode (cont mid returned) (run.end_context.1.trans hc) stack memory world ptr
    (midLoc F rfl) committed
  change value.toNat = usdcToken.balance F.start.state.world (BoolFrame.account F) at exactAnswer
  change F.exit.map Frame.Exit.output = .ok (wordOf _)
  rw [← exactAnswer, wordOf, toU256_toNat]
  exact bytes

section Proxy

open Blanc.Lift.Usdc.Proxy (t_069f_c23 t_06a3_c23)

private theorem forwardTail {flag : U256} {out : Bytes}
    (hs : SFunc.RunPrefix Blanc.Lift.Usdc.Proxy.cert x proxyTail e)
    (hst : x.start.state.stack = flag :: rest) (success : flag ≠ 0)
    (size : out.length < 2 ^ 256) :
    WithReply out (Ends F (F.exit.map Frame.Exit.output = .ok out)) x e := by
  let R := WithReply out (Ends F (F.exit.map Frame.Exit.output = .ok out))
  have : SpineStep (fun r ek => R r ek) := inferInstanceAs (SpineStep R)
  have : SpineCut (fun r ek => R r ek) := inferInstanceAs (SpineCut R)
  have hc : x.start.context = x.start.context := rfl
  let M := x.start.state.memory
  have hm : x.start.state.memory.ByteEq M := Memory.ByteEq.refl _
  have hw : x.start.state.world = x.start.state.world := rfl
  have length : out.length.toU256.toNat = out.length := U256.toNat_toU256_of_lt size
  have whole : out.sliceD 0 out.length 0 = out := by
    rw [List.sliceD, List.drop_zero, List.takeD_eq_self _ rfl]
  unfold proxyTail at hs
  refine cpsPre_returndatasize_reply hs hc hst hm hw ?_
  intro x hs hc hst hm hw
  iterate 2 step_spine_input
  refine cpsPre_returndatacopy_reply hs hc hst hm hw ?_
  intro x hs hc hst _ hm hw
  iterate 5 step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro x _ hs hc hst hm hw
    unfold t_069f_c23 at hs
    refine cpsPre_returndatasize_reply hs hc hst hm hw ?_
    intro x hs hc hst hm hw
    step_spine_input
    apply WithReply.drop
    apply returnSlice hs (off := 0) (size := out.length.toU256) hst
    change Memory.ByteEq _ (M.write 0 (out.sliceD 0 out.length.toU256.toNat 0)) at hm
    rw [length, whole] at hm
    rw [show (0 : U256).toNat = 0 by decide, length,
      Memory.read_eq_of_agreeOn (hm.agreeOn 0 (0 + out.length)), Memory.read_write_exact]
  · intro x taken _ _ _ _ _
    exact (taken (U256.eqCheck_eq_zero_iff.mpr success)).elim

/-- A committed proxy returns the successful delegate's bytes after executing its return tail. -/
theorem proxy_reply {site resumed : Frame.Run.Node} {sp : Spawn} {gas target ii size oi os flag : U256}
    {out : Bytes} {left : Nat} {meter : StateGasMeter} {world : World} {sub : Substate} {trail : Trail}
    (walk : SFunc.RunPrefix Blanc.Lift.Usdc.Proxy.cert site (.next (.message .delegatecall) proxyTail) e)
    (listed : site ∈ Frame.Run.spine F.run) (next : site.parentNext = some resumed)
    (spawned : nodeSpawn site = some sp) (result : sp.result = .ok (.success out left meter world sub trail))
    (rules : site.start.context.block.rules.stateGas = none)
    (args : site.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (stack : resumed.start.state.stack = flag :: rest) (success : flag ≠ 0)
    (committed : Frame.rawFinished F.exit = true) (length : out.length < 2 ^ 256) :
    F.exit.map Frame.Exit.output = .ok out := by
  have hop := walk.headOp_eq
  rcases messageNode_resume hop next with ⟨absent, _⟩ | ⟨s, p, found, call, resume⟩
  · rw [spawned] at absent
    cases absent
  cases Option.some.inj (found.symm.trans spawned)
  obtain ⟨r, exactResult, resumedResult⟩ := resumeCaller_ok resume
  rw [result] at exactResult
  cases Except.ok.inj exactResult
  rcases delegatecall_step_shape args rules with ⟨_, fault⟩ | ⟨_, _, _, _, _, _, _, step⟩
  · rw [fault] at call
    cases call
  rw [step] at call
  have pending := (prepareCall.step_spawn_call call).2.2
  have reply := resume_returnData resumedResult
  rw [pending] at reply
  change resumed.start.state.machine.returnData = out at reply
  have tailRun : SFunc.RunPrefix Blanc.Lift.Usdc.Proxy.cert resumed proxyTail e := by
    cases walk with
    | cut _ last => rw [last] at next; cases next
    | next _ _ next' _ tail =>
      cases Option.some.inj (next'.symm.trans next)
      exact tail
  have suffix := spine_suffix_of_mem listed
  rw [spine_of_parentNext_some next] at suffix
  exact forwardTail tailRun stack success length reply ((List.suffix_cons _ _).trans suffix) committed

end Proxy

end Blanc.V4.Usdc.BalanceQuery
