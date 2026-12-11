import Blanc.Uniswap.V4.Usdc.V1TransferBody
import Blanc.Uniswap.V4.Usdc.V1BalancePreservation
import Blanc.Lift.SpineFinish
import Blanc.Chain.SegmentBridgeEnd
import Blanc.Chain.SpawnFinished
import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice

/-! The certified V1 transfer selector preserves the balance-to-supply invariant. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline

private def FinishesTransfer (F : Frame.Run.Node) (before : World) (source : Address)
    (nd : Frame.Run.Node) (_ : Option Frame.Run.Node) : Prop :=
  (⟨some F⟩ : SpineOrigin).At nd →
    FinishAhead (fun fin => ∀ w, exitWorld? fin.exit = some w →
      ∃ target amount, V1TransferEffect F before w source target amount)
      (fun _ _ => False) nd none ∧ StoresToReturn (UsdcStoreKind F) nd none

private instance {F : Frame.Run.Node} {before : World} {source : Address} :
    SpineStep (FinishesTransfer F before source) where
  step op quiet notStore next k loc :=
    let pair := k (loc.next next)
    ⟨SpineStep.step op quiet notStore next pair.1, SpineStep.step op quiet notStore next pair.2⟩

private instance {F : Frame.Run.Node} {before : World} {source : Address} :
    SpineCut (FinishesTransfer F before source) where
  cut op quiet notStore last _ :=
    ⟨SpineCut.cut op quiet notStore last, SpineCut.cut op quiet notStore last⟩

private theorem transfer_revert_endpoint {F nd : Frame.Run.Node} {before : World}
    {source : Address} (hs : SFunc.RunPrefix cert nd (.last .revert) none) :
    FinishesTransfer F before source nd none :=
  fun _ => ⟨FinishAhead.revert hs, StoresToReturn.halt hs⟩

private def internalMask : List Bool :=
  (List.range cert.prog.length).map fun i => i == 31 || i == 44 || i == 45

private theorem internalChecked : entriesNoFinish false cert.prog internalMask = true := by
  decide +kernel

private theorem transfer_terminal {F nd : Frame.Run.Node} {before post : World}
    {source target : Address} {amount : Nat} {ctx : CallContext}
    {result selectorWord : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunPrefix cert nd t_09ab_c74 none)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = result :: selectorWord :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = post)
    (effect : V1TransferEffect F before post source target amount) :
    FinishesTransfer F before source nd none := by
  dsimp only [t_09ab_c74] at hs
  step_spine_all
  intro _
  refine ⟨?_, StoresToReturn.halt hs⟩
  apply FinishAhead.last hs
  intro fin w out
  have hop : nx.start.getOp = some (.halt .return_) := by
    cases hs with
    | last hop _ _ _ => exact hop
    | cut hop _ => exact hop
  obtain ⟨bytes, st, finished⟩ := isFinishNode_exit fin
  rcases nx with ⟨r, outcome, t⟩
  have stepEq : step r = (HaltOp.step r.context r.state .return_).map Step.exit := by
    unfold step
    rw [show r.getOp = some (.halt .return_) from hop]
  have stepOut := (prefix_of_halt t stepEq).2
  change exitWorld? outcome = some w at out
  rw [show outcome = .ok (.finished bytes st) from finished] at stepOut out
  change some st.world = some w at out
  have world := (Blanc.Lift.UniswapV4.PoolManager.HaltOp.run_return_finished hst stepOut.symm).2
  have eq : post = w := (world.trans hw).symm.trans (Option.some.inj out)
  exact ⟨target, amount, eq ▸ effect⟩

private theorem transfer_wrapper_call {F nd : Frame.Run.Node} {before : World}
    {ctx : CallContext} {amount ret selectorWord jump : U256} {target : Address}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunPrefix cert nd (.callNext 31 t_09ab_c74) none)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = jump :: amount :: target.toU256 :: ret :: selectorWord :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = before) :
    FinishesTransfer F before ctx.caller nd none := by
  intro loc
  have found : cert.prog[31]? = some t_24ab_c31 := rfl
  have quiet := entry_noFinish internalChecked (show internalMask.getD 31 false = true from rfl) found
  cases hs with
  | cut hop last =>
    exact ⟨SpineCut.cut hop rfl (by intro h; cases h) last, SpineCut.cut hop rfl (by intro h; cases h) last⟩
  | callHalt _ got hop next burn inner =>
    cases Option.some.inj (got.symm.trans found)
    have stack := burn.stack_eq
    rw [hst, List.singleton_append] at stack
    have walk := v1Transfer_prefix inner (loc.next next) ((parentNext_context next).1.trans hc)
      asUsdc (List.cons.inj stack).2.symm
      (fun j => (congrArg (fun m => m.byteAt j) burn.memory_eq).trans (hm j)) (burn.world_eq.trans hw)
    exact ⟨SpineStep.step hop rfl (by intro h; cases h) next
      (inner.finishAhead_of_tree internalChecked (fun h => by cases h) quiet (fun _ eq => by cases eq)),
      SpineStep.step hop rfl (by intro h; cases h) next walk.1⟩
  | callRet _ ent got hop next burn inner returned cont =>
    cases Option.some.inj (got.symm.trans found)
    have entEq : cert.entries[31]? = some ⟨0x24ab, [.unk, .unk, .ret], 1⟩ := rfl
    cases Option.some.inj (ent.symm.trans entEq)
    have stack := burn.stack_eq
    rw [hst, List.singleton_append] at stack
    have input := (List.cons.inj stack).2.symm
    have innerCtx := (parentNext_context next).1.trans hc
    have beforeInner := burn.world_eq.trans hw
    have innerMem := fun j => (congrArg (fun m => m.byteAt j) burn.memory_eq).trans (hm j)
    have innerLoc := loc.next next
    obtain ⟨stores, effectAt⟩ := v1Transfer_prefix inner innerLoc innerCtx asUsdc input innerMem beforeInner
    have effect := effectAt _ rfl
    obtain ⟨values, len, outStack⟩ := returned
    obtain ⟨result, rfl⟩ := List.length_eq_one_iff.mp len
    rw [input] at outStack
    have outCtx := inner.end_context.1.trans innerCtx
    have resumedLoc := inner.toSpine.returnAt (loc.next next)
    have after := transfer_terminal cont outCtx outStack (fun _ => rfl) rfl effect resumedLoc
    have through := inner.finishAhead_of_tree
      (Q := fun fin => ∀ w, exitWorld? fin.exit = some w →
        ∃ target amount, V1TransferEffect F before w ctx.caller target amount)
      (C := fun _ _ => False) internalChecked (fun h => by cases h) quiet (fun _ eq => by
        cases Option.some.inj eq
        exact after.1)
    refine ⟨SpineStep.step hop rfl (by intro h; cases h) next through,
      SpineStep.step hop rfl (by intro h; cases h) next ?_⟩
    intro _
    apply stores
    intro mid same
    cases Option.some.inj same
    exact after.2.done

private theorem transfer_wrapper {F nd : Frame.Run.Node} {before : World} {ctx : CallContext}
    {selectorWord : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunPrefix cert nd t_0960_c74 none)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = selectorWord :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = before) :
    FinishesTransfer F before ctx.caller nd none := by
  dsimp only [t_0960_c74] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0968_c74] at hs
    step_spine_all
    exact transfer_revert_endpoint hs
  · intro nx _ hs hc hst hm hw
    dsimp only [t_096c_c74, t_09ab_c74] at hs
    repeat step_spine_input
    change _ = _ :: _ :: (Nat.toU256 (2 ^ 160 - 1) &&&
      Bytes.toU256 (ctx.calldata.sliceD 4 32 0)) :: _ :: selectorWord :: rest at hst
    rw [WordBits.U256.and_comm (Nat.toU256 (2 ^ 160 - 1)),
      show Nat.toU256 (2 ^ 160 - 1) = Blanc.Lift.UniswapV4.PoolManager.mask160 from rfl,
      Blanc.Lift.UniswapV4.PoolManager.mask160_and_toAddress_toU256] at hst
    exact transfer_wrapper_call hs hc asUsdc hst hm hw

/-- The word computed from calldata by the V1 dispatcher. -/
def v1SelectorWord (cd : Bytes) : U256 :=
  U256.and (Bytes.toU256 (cd.sliceD 0 32 0) / Nat.toU256 (2 ^ 224)) (Nat.toU256 (2 ^ 32 - 1))

private def transferSelectorWord : U256 := Bytes.toU256 [0xa9, 0x05, 0x9c, 0xbb]

private theorem transfer_dispatch_miss {F nd : Frame.Run.Node} {before : World}
    {ctx : CallContext} {bs dest : Bytes} {hbs : bs.length ≤ 32} {hds : dest.length ≤ 32}
    {tail : SFunc} {idx : Nat} {rest : List U256} {mem : Memory}
    (ne : Bytes.toU256 bs ≠ transferSelectorWord)
    (hs : SFunc.RunPrefix cert nd
      (.next (.plain (.dup 0)) (.next (.push bs hbs) (.next (.plain .eq)
        (.next (.push dest hds) (.branchTo tail idx))))) none)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = transferSelectorWord :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = before)
    (k : ∀ n, SFunc.RunPrefix cert n tail none → n.start.context = ctx →
      n.start.state.stack = transferSelectorWord :: rest → n.start.state.memory.ByteEq mem →
      n.start.state.world = before → FinishesTransfer F before ctx.caller n none) :
    FinishesTransfer F before ctx.caller nd none := by
  step_spine_all
  apply cpsPre_branchTo hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    exact k nx hs hc hst hm hw
  · intro _ _ hit _ _ _ _ _ _
    exact (ne (U256.eqCheck_ne_zero_iff.mp hit)).elim

private theorem transfer_dispatch {F nd : Frame.Run.Node} {before : World} {ctx : CallContext}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (selectorIs : v1SelectorWord ctx.calldata = transferSelectorWord)
    (hst : nd.start.state.stack = rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = before) :
    FinishesTransfer F before ctx.caller nd none := by
  dsimp only [t_0000_c0] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_000d_c0] at hs
    iterate 7 step_spine_input
    change _ = (Nat.toU256 (2 ^ 32 - 1) &&& (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) / Nat.toU256 (2 ^ 224))) :: rest at hst
    rw [WordBits.U256.and_comm] at hst
    change _ = v1SelectorWord ctx.calldata :: rest at hst
    rw [selectorIs] at hst
    iterate 21
      apply transfer_dispatch_miss (by decide) hs hc hst hm hw
      intro nx hs hc hst hm hw
    dsimp only [t_011d_c0] at hs
    step_spine_all
    apply cpsPre_branchTo hs hc hst hm hw
    · intro _ missed _ _ _ _ _
      exact (U256.eqCheck_eq_zero_iff.mp missed rfl).elim
    · intro nx g _ found hs hc hst hm hw
      rw [show cert.prog[74]? = some t_0960_c74 from rfl] at found
      cases Option.some.inj found
      exact transfer_wrapper hs hc asUsdc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_018b_c0] at hs
    step_spine_all
    exact transfer_revert_endpoint hs

/-- Selector dispatch for every entered V1 transfer, including exits that throw or revert. -/
private theorem transfer_route {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0xa9059cbb) :
    FinishesTransfer F F.start.state.world F.start.context.caller F none := by
  have bytes : F.start.context.code = Blanc.Lift.Usdc.ImplV1.code := frame.code.trans runtime
  obtain ⟨f, entry, run⟩ := lift_prefix_node cert_check bytes frame.entered.pc
  rw [show cert.prog[0]? = some t_0000_c0 from rfl] at entry
  cases Option.some.inj entry
  have asUsdc : F.start.context.recipient = usdc := beq_iff_eq.mp frame.runsAs
  have route := transfer_dispatch (F := F) run rfl asUsdc selectorIs rfl (fun _ => rfl) rfl
  exact route

private theorem initialAt (F : Frame.Run.Node) : (⟨some F⟩ : SpineOrigin).At F := by
  intro root eq
  cases Option.some.inj eq
  exact List.suffix_rfl

/-- The two balance writes are classified individually, even on a later revert. -/
theorem v1Transfer_stores {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0xa9059cbb) :
    SpineSStoreP F (UsdcStoreKind F) :=
  (transfer_route frame runtime selectorIs (initialAt F)).2.done

/-- A committed V1 transfer makes the two balance writes of its internal transfer body. -/
theorem v1Transfer_effect {F : Frame.Run.Node} {w : World} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcFrame codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0xa9059cbb)
    (exit : exitWorld? F.exit = some w) :
    ∃ target amount, V1TransferEffect F F.start.state.world w F.start.context.caller target amount := by
  have route := (transfer_route frame.toUsdcRuns runtime selectorIs (initialAt F)).1
  obtain ⟨last, listed, finished⟩ := spine_last_finish F.run frame.committed
  have member := List.mem_of_getLast? listed
  have lastExit := Blanc.Chain.CallView.spine_exit_eq (F := F) member
  exact (route last member).1 finished w (lastExit ▸ exit)

/-- A committed frame of the certified V1 bytes selecting `transfer(address,uint256)` preserves
coverage of the raw balance mapping by slot 11. The selector premise is the value computed by
the actual dispatcher. -/
theorem v1Transfer_frame {F : Frame.Run.Node} {w : World} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcFrame codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0xa9059cbb)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin (usdcTokenOf .v1) F.start.state.world
      (sload usdc F.start.state.world 11))
    (exit : exitWorld? F.exit = some w) :
    BalancesWithin (usdcTokenOf .v1) w (sload usdc w 11) := by
  obtain ⟨_, _, effect⟩ := v1Transfer_effect frame runtime selectorIs exit
  exact effect.preserves apart covered

/-- A direct V1 transfer leaves every watched allowance unchanged, including a zero allowance. -/
theorem v1Transfer_allowance {F : Frame.Run.Node} {w : World} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcFrame codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0xa9059cbb)
    {owner spender : Address}
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)])
    (exit : exitWorld? F.exit = some w) :
    usdcBook.allowance w owner spender = usdcBook.allowance F.start.state.world owner spender := by
  obtain ⟨_, _, effect⟩ := v1Transfer_effect frame runtime selectorIs exit
  obtain ⟨_, _, _, debit, credit, _, _⟩ := effect.writes
  exact (credit.keeps_allowance effect.targetHash apart).trans
    (debit.keeps_allowance effect.sourceHash apart)

/-- The transfer branch of the implementation's proxy and well-formedness invariant. -/
theorem v1Transfer_wiring {F : Frame.Run.Node} {w : World} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcFrame codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0xa9059cbb)
    (formed : UsdcFrameWellFormed F.start.state.world)
    (apart : UsdcFrameApart F [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)])
    (exit : exitWorld? F.exit = some w) :
    UsdcFrameWellFormed w ∧
      sload usdc w usdcImplSlot = sload usdc F.start.state.world usdcImplSlot ∧
      sload usdc w usdcAdminSlot = sload usdc F.start.state.world usdcAdminSlot := by
  obtain ⟨_, _, effect⟩ := v1Transfer_effect frame runtime selectorIs exit
  obtain ⟨_, _, _, debit, credit, _, _⟩ := effect.writes
  obtain ⟨mid, impl, admin⟩ := debit.keeps_wiring effect.sourceHash apart formed
  obtain ⟨post, impl', admin'⟩ := credit.keeps_wiring effect.targetHash apart mid
  exact ⟨post, impl'.trans impl, admin'.trans admin⟩

end Blanc.V4.Usdc
