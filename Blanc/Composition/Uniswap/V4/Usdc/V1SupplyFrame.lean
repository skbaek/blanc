import Blanc.Composition.Uniswap.V4.Usdc.V1WriteFrame
import Blanc.Composition.Uniswap.V4.Usdc.V1MintBody
import Blanc.Composition.Uniswap.V4.Usdc.V1BurnBody

/-! # Public mint and burn selectors for the V1 implementation -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline V1Walk

private theorem mint_wrapper {F nd : Frame.Run.Node} {before : World} {ctx : CallContext}
    {selectorWord : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunPrefix cert nd t_05f4_c63 none)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = selectorWord :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = before) :
    Finishes F (fun w => ∃ target, V1MintEffect F target ctx.caller before w) nd none := by
  dsimp only [t_05f4_c63] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_05fc_c63] at hs
    step_spine_all
    exact revertAt hs
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0600_c63, t_063f_c63] at hs
    repeat step_spine_input
    change _ = _ :: _ :: (Nat.toU256 (2 ^ 160 - 1) &&&
      Bytes.toU256 (ctx.calldata.sliceD 4 32 0)) :: _ :: selectorWord :: rest at hst
    rw [WordBits.U256.and_comm (Nat.toU256 (2 ^ 160 - 1)),
      show Nat.toU256 (2 ^ 160 - 1) = Blanc.Lift.UniswapV4.PoolManager.mask160 from rfl,
      Blanc.Lift.UniswapV4.PoolManager.mask160_and_toAddress_toU256] at hst
    refine boolCall (show cert.prog[19]? = some t_19d8_c19 from rfl)
      (pc := 0x19d8) rfl rfl hs hc asUsdc hst hm hw ?_
    intro x e sub loc hctx rec stack memory world
    obtain ⟨stores, effect⟩ := v1Mint_prefix sub hctx rec stack memory world loc
    exact ⟨stores, fun mid done => ⟨_, effect mid done⟩⟩

/-- Selector dispatch for every entered V1 mint, including exits that throw or revert. -/
theorem v1Mint_route {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0x40c10f19) :
    Finishes F (fun w => ∃ target, V1MintEffect F target F.start.context.caller F.start.state.world w) F none := by
  refine v1DispatchTo (index := 63) (target := t_05f4_c63) frame runtime selectorIs
    (by decide +kernel) rfl (fun _ h => revertAt h) ?_
  intro x hs hc hst hw
  exact mint_wrapper hs hc (beq_iff_eq.mp frame.runsAs) hst (fun _ => rfl) hw

private theorem burn_wrapper {F nd : Frame.Run.Node} {before : World} {ctx : CallContext}
    {selectorWord : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunPrefix cert nd t_0659_c64 none)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = selectorWord :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = before) :
    Finishes F (fun w => V1SupplyEffect F ctx.caller before w) nd none := by
  dsimp only [t_0659_c64] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0661_c64] at hs
    step_spine_all
    exact revertAt hs
  · intro nx _ hs hc hst hm hw
    dsimp only [t_0665_c64, t_0684_c64] at hs
    repeat step_spine_input
    refine callStack (shape := [.unk, .ret]) (count := 0)
      (show cert.prog[20]? = some t_1d7a_c20 from rfl)
      (pc := 0x1d7a) rfl rfl hs hc asUsdc hst hm hw ?_ ?_
    · intro x e sub loc hctx rec stack memory world
      exact v1Burn_prefix sub hctx rec stack memory world loc
    · intro mid _ _ _ _ run effect
      exact stopAfter run effect

/-- Selector dispatch for every entered V1 burn, including exits that throw or revert. -/
theorem v1Burn_route {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = 0x42966c68) :
    Finishes F (fun w => V1SupplyEffect F F.start.context.caller F.start.state.world w) F none := by
  refine v1DispatchTo (index := 64) (target := t_0659_c64) frame runtime selectorIs
    (by decide +kernel) rfl (fun _ h => revertAt h) ?_
  intro x hs hc hst hw
  exact burn_wrapper hs hc (beq_iff_eq.mp frame.runsAs) hst (fun _ => rfl) hw

end Blanc.V4.Usdc
