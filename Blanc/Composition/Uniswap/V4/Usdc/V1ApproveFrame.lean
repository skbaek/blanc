import Blanc.Composition.Uniswap.V4.Usdc.V1WriteFrame
import Blanc.Composition.Uniswap.V4.Usdc.V1ApproveBody
import Blanc.Composition.Uniswap.V4.Usdc.V1BalancePreservation

/-! The certified V1 approval selector preserves the balance-to-supply invariant. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline V1Walk

private theorem approve_wrapper {F nd : Frame.Run.Node} {before : World} {ctx : CallContext}
    {selectorWord : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunPrefix cert nd t_0220_c54 none)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = selectorWord :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = before) :
    Finishes F (fun w => ∃ target amount, AllowanceStore F ctx.caller target amount before w) nd none := by
  dsimp only [t_0220_c54] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0228_c54] at hs
    step_spine_all
    exact revertAt hs
  · intro nx _ hs hc hst hm hw
    dsimp only [t_022c_c54, t_026b_c54] at hs
    repeat step_spine_input
    change _ = _ :: _ :: (Nat.toU256 (2 ^ 160 - 1) &&&
      Bytes.toU256 (ctx.calldata.sliceD 4 32 0)) :: _ :: selectorWord :: rest at hst
    rw [WordBits.U256.and_comm (Nat.toU256 (2 ^ 160 - 1)),
      show Nat.toU256 (2 ^ 160 - 1) = Blanc.Lift.UniswapV4.PoolManager.mask160 from rfl,
      Blanc.Lift.UniswapV4.PoolManager.mask160_and_toAddress_toU256] at hst
    refine boolCall (show cert.prog[10]? = some t_0d83_c10 from rfl)
      (pc := 0xd83) rfl rfl hs hc asUsdc hst hm hw ?_
    intro x e sub loc hctx rec stack memory world
    obtain ⟨stores, effect⟩ := v1Approve_prefix sub loc hctx rec stack memory world
    exact ⟨stores, fun mid done => ⟨_, _, effect mid done⟩⟩

/-- Selector dispatch for every entered V1 approval, including exits that throw or revert. -/
private theorem approve_route {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0x095ea7b3) :
    Finishes F (fun w => ∃ target amount, AllowanceStore F F.start.context.caller target amount F.start.state.world w) F none := by
  refine v1DispatchTo (index := 54) (target := t_0220_c54) frame runtime selectorIs
    (by decide +kernel) rfl (fun _ h => revertAt h) ?_
  intro x hs hc hst hw
  exact approve_wrapper hs hc (beq_iff_eq.mp frame.runsAs) hst (fun _ => rfl) hw

/-- The nested allowance write is classified even on a later revert. -/
theorem v1Approve_stores {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0x095ea7b3) :
    SpineSStoreP F (UsdcStoreKind F) :=
  (approve_route frame runtime selectorIs (initialAt F)).2.done

/-- A committed V1 approval writes the caller's allowance for the selected spender. -/
theorem v1Approve_effect {F : Frame.Run.Node} {w : World} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcFrame codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0x095ea7b3)
    (exit : exitWorld? F.exit = some w) :
    ∃ target amount, AllowanceStore F F.start.context.caller target amount F.start.state.world w := by
  exact (approve_route frame.toUsdcRuns runtime selectorIs).effect frame exit

/-- A committed frame of the certified V1 bytes selecting `approve(address,uint256)` preserves
coverage of the raw balance mapping by slot 11. The selector premise is the value computed by
the actual dispatcher. -/
theorem v1Approve_frame {F : Frame.Run.Node} {w : World} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcFrame codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0x095ea7b3)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin (usdcTokenOf .v1) F.start.state.world
      (sload usdc F.start.state.world 11))
    (exit : exitWorld? F.exit = some w) :
    BalancesWithin (usdcTokenOf .v1) w (sload usdc w 11) := by
  obtain ⟨_, _, effect⟩ := v1Approve_effect frame runtime selectorIs exit
  exact effect.ledger apart covered

/-- Any changed allowance in the approval branch belongs to the frame's caller. -/
theorem v1Approve_allowance {F : Frame.Run.Node} {w : World} {codes : UsdcCodes} {fork : Fork}
    {owner spender : Address}
    (frame : UsdcFrame codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0x095ea7b3)
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)])
    (exit : exitWorld? F.exit = some w)
    (changed : usdcBook.allowance w owner spender ≠ usdcBook.allowance F.start.state.world owner spender) :
    owner = F.start.context.caller := by
  obtain ⟨_, _, effect⟩ := v1Approve_effect frame runtime selectorIs exit
  exact (effect.changed apart changed).1

/-- The approval branch of the implementation's proxy and well-formedness invariant. -/
theorem v1Approve_wiring {F : Frame.Run.Node} {w : World} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcFrame codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0x095ea7b3)
    (formed : UsdcFrameWellFormed F.start.state.world)
    (apart : UsdcFrameApart F [(usdcImplSlotName, 0), (usdcAdminSlotName, 0)])
    (exit : exitWorld? F.exit = some w) :
    UsdcFrameWellFormed w ∧
      sload usdc w usdcImplSlot = sload usdc F.start.state.world usdcImplSlot ∧
      sload usdc w usdcAdminSlot = sload usdc F.start.state.world usdcAdminSlot := by
  obtain ⟨_, _, effect⟩ := v1Approve_effect frame runtime selectorIs exit
  refine mappingKeepsWiring effect.written.other ?_ effect.slotSeen apart formed
  exact mapPre_length _ _

end Blanc.V4.Usdc
