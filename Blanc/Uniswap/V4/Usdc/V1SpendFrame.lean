import Blanc.Uniswap.V4.Usdc.V1WriteFrame
import Blanc.Uniswap.V4.Usdc.V1SpendBody

/-! # USDC V1 transferFrom preserves balance coverage and zero allowances -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline V1Walk

private theorem spend_wrapper {F nd : Frame.Run.Node} {before : World} {ctx : CallContext}
    {selectorWord : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunPrefix cert nd t_02f3_c57 none)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = selectorWord :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = before) :
    Finishes F (fun w => ∃ source target amount,
      V1SpendEffect F before w source target ctx.caller amount) nd none := by
  dsimp only [t_02f3_c57] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_02fb_c57] at hs
    step_spine_all
    exact revertAt hs
  · intro nx _ hs hc hst hm hw
    dsimp only [t_02ff_c57, t_035e_c57] at hs
    repeat step_spine_input
    change _ = _ :: _ :: (Nat.toU256 (2 ^ 160 - 1) &&&
      Bytes.toU256 (ctx.calldata.sliceD 36 32 0)) :: (Nat.toU256 (2 ^ 160 - 1) &&&
      Bytes.toU256 (ctx.calldata.sliceD 4 32 0)) :: _ :: selectorWord :: rest at hst
    rw [WordBits.U256.and_comm (Nat.toU256 (2 ^ 160 - 1)),
      WordBits.U256.and_comm (Nat.toU256 (2 ^ 160 - 1)),
      show Nat.toU256 (2 ^ 160 - 1) = Blanc.Lift.UniswapV4.PoolManager.mask160 from rfl,
      Blanc.Lift.UniswapV4.PoolManager.mask160_and_toAddress_toU256,
      Blanc.Lift.UniswapV4.PoolManager.mask160_and_toAddress_toU256] at hst
    refine boolCallStack (shape := [.unk, .unk, .unk, .ret]) (selectorWord := selectorWord)
      (rest := rest) (show cert.prog[13]? = some t_1057_c13 from rfl)
      (pc := 0x1057) rfl rfl hs hc asUsdc hst hm hw rfl ?_
    intro x e sub loc hctx rec stack memory world
    obtain ⟨stores, effect⟩ := v1Spend_prefix sub hctx rec stack memory world loc
    exact ⟨stores, fun mid done => ⟨_, _, _, effect mid done⟩⟩

/-- Selector dispatch for every entered V1 transfer, including exits that throw or revert. -/
private theorem spend_route {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0x23b872dd) :
    Finishes F (fun w => ∃ source target amount,
      V1SpendEffect F F.start.state.world w source target F.start.context.caller amount) F none := by
  refine v1DispatchTo (index := 57) (target := t_02f3_c57) frame runtime selectorIs
    (by decide +kernel) rfl (fun _ h => revertAt h) ?_
  intro x hs hc hst hw
  exact spend_wrapper hs hc (beq_iff_eq.mp frame.runsAs) hst (fun _ => rfl) hw

/-- Classify both balance writes and the allowance write, even on a later revert. -/
theorem v1Spend_stores {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0x23b872dd) :
    SpineSStoreP F (UsdcStoreKind F) :=
  (spend_route frame runtime selectorIs (initialAt F)).2.done

/-- A committed transferFrom finishes with the nested allowance debit. -/
theorem v1Spend_effect {F : Frame.Run.Node} {w : World} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcFrame codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0x23b872dd)
    (exit : exitWorld? F.exit = some w) :
    ∃ source target amount,
      V1SpendEffect F F.start.state.world w source target F.start.context.caller amount := by
  exact (spend_route frame.toUsdcRuns runtime selectorIs).effect frame exit

theorem v1Spend_frame {F : Frame.Run.Node} {w : World} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcFrame codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0x23b872dd)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin (usdcTokenOf .v1) F.start.state.world
      (sload usdc F.start.state.world 11))
    (exit : exitWorld? F.exit = some w) :
    BalancesWithin (usdcTokenOf .v1) w (sload usdc w 11) := by
  obtain ⟨_, _, _, _, _, transfer, allowance, _⟩ := v1Spend_effect frame runtime selectorIs exit
  exact allowance.ledger apart (transfer.preserves apart covered)

/-- A zero watched allowance remains zero. The subtraction uses the state
after the two writes, so this also covers transfers back to the same holder. -/
theorem v1Spend_allowance {F : Frame.Run.Node} {w : World} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcFrame codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0x23b872dd)
    {owner spender : Address}
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)])
    (zero : usdcBook.allowance F.start.state.world owner spender = 0)
    (exit : exitWorld? F.exit = some w) :
    usdcBook.allowance w owner spender = 0 := by
  obtain ⟨_, _, _, _, _, transfer, allowance, less⟩ := v1Spend_effect frame runtime selectorIs exit
  exact allowance.keeps_zero apart (Nat.le.intro less)
    ((transfer.keeps_allowance apart).trans zero)

end Blanc.V4.Usdc
