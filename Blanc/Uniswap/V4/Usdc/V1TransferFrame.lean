import Blanc.Uniswap.V4.Usdc.V1WriteFrame
import Blanc.Uniswap.V4.Usdc.V1TransferBody
import Blanc.Uniswap.V4.Usdc.V1BalancePreservation

/-! The certified V1 transfer selector preserves the balance-to-supply invariant. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline V1Walk

private theorem transfer_wrapper {F nd : Frame.Run.Node} {before : World} {ctx : CallContext}
    {selectorWord : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunPrefix cert nd t_0960_c74 none)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = selectorWord :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = before) :
    Finishes F (fun w => ∃ target amount, V1TransferEffect F before w ctx.caller target amount) nd none := by
  dsimp only [t_0960_c74] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0968_c74] at hs
    step_spine_all
    exact revertAt hs
  · intro nx _ hs hc hst hm hw
    dsimp only [t_096c_c74, t_09ab_c74] at hs
    repeat step_spine_input
    change _ = _ :: _ :: (Nat.toU256 (2 ^ 160 - 1) &&&
      Bytes.toU256 (ctx.calldata.sliceD 4 32 0)) :: _ :: selectorWord :: rest at hst
    rw [WordBits.U256.and_comm (Nat.toU256 (2 ^ 160 - 1)),
      show Nat.toU256 (2 ^ 160 - 1) = Blanc.Lift.UniswapV4.PoolManager.mask160 from rfl,
      Blanc.Lift.UniswapV4.PoolManager.mask160_and_toAddress_toU256] at hst
    refine boolCall (show cert.prog[31]? = some t_24ab_c31 from rfl)
      (pc := 0x24ab) rfl rfl hs hc asUsdc hst hm hw ?_
    intro x e sub loc hctx rec stack memory world
    obtain ⟨stores, effect⟩ := v1Transfer_prefix sub loc hctx rec stack memory world
    exact ⟨stores, fun mid done => ⟨_, _, effect mid done⟩⟩

/-- Selector dispatch for every entered V1 transfer, including exits that throw or revert. -/
private theorem transfer_route {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0xa9059cbb) :
    Finishes F (fun w => ∃ target amount, V1TransferEffect F F.start.state.world w F.start.context.caller target amount) F none := by
  refine v1DispatchTo (index := 74) (target := t_0960_c74) frame runtime selectorIs
    (by decide +kernel) rfl (fun _ h => revertAt h) ?_
  intro x hs hc hst hw
  exact transfer_wrapper hs hc (beq_iff_eq.mp frame.runsAs) hst (fun _ => rfl) hw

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
  exact (transfer_route frame.toUsdcRuns runtime selectorIs).effect frame exit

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
