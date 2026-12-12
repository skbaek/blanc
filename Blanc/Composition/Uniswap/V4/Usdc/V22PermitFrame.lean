import Blanc.Composition.Uniswap.V4.Usdc.V22PermitRoute
import Blanc.Composition.Uniswap.V4.Usdc.V2GrantFrame

/-! # Signed allowance updates in all four mainnet USDC implementations -/

namespace Blanc.V4.Usdc.Authorization.Permit22

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline Signature
open Blanc.Lift.Usdc.Impl
open Blanc.Lift.UniswapV4.PoolManager (mask160 mask160_and_toAddress_toU256)

variable {fork : Fork} {F : Frame.Run.Node}

private def quiet : List Bool :=
  (List.range cert.prog.length).map fun i =>
    [6, 8, 9, 24, 41, 76, 77, 78, 79, 80, 81, 88, 94, 106, 107].contains i

private theorem internal : entriesNoFinish true cert.prog quiet = true := by decide +kernel

private theorem splitPermit (scope : fork.ruleSet.stateGas = none)
    (frame : UsdcFrame mainnetCodes .v22 fork F) (guard : Guard F .v22 .grant)
    (sel : word F.start.context.calldata = 0xd505accf) :
    Accepted F (Grant.owner F) := by
  apply LocatedClaim.committed frame.committed
  refine v22Routes.enter frame.toUsdcRuns rfl cert_check sel
    (show cert.prog[v22Routes.search.index 0xd505accf]? = some t_0f64_c132 from rfl)
    (fun _ hs _ => FinishAhead.revert hs) ?_
  intro x hs hc hst hm hw
  unfold t_0f64_c132 at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_0f76_c132 at hs
    step_spine_all
    exact fun _ => FinishAhead.revert hs
  intro nx _ hs hc hst hm hw
  unfold t_0f7a_c132 at hs
  repeat step_spine_input
  change _ = _ :: _ :: _ :: _ :: _ :: _ :: _ ::
    (mask160 &&& calldataWord F.start.context 4) :: _ at hst
  rw [WordBits.U256.and_comm mask160, mask160_and_toAddress_toU256] at hst
  refine LocatedClaim.call internal (by decide +kernel) hs hc hst hm ?_
  intro inner start z got run ctx stack mem loc
  have ptr : initial.wordAt 64 = 128 := by
    unfold initial
    rw [Memory.wordAt_write_self]
    rfl
  have ok := fixed scope frame guard got run ctx stack mem ptr loc z rfl
  rw [toAddress_toU256] at ok
  exact ok

private theorem bytesPermit (scope : fork.ruleSet.stateGas = none)
    (frame : UsdcFrame mainnetCodes .v22 fork F) (guard : Guard F .v22 .grant)
    (sel : word F.start.context.calldata = 0x9fd5a6cf) :
    Accepted F (Grant.owner F) := by
  apply LocatedClaim.committed frame.committed
  refine v22Routes.enter frame.toUsdcRuns rfl cert_check sel
    (show cert.prog[v22Routes.search.index 0x9fd5a6cf]? = some t_0b82_c149 from rfl)
    (fun _ hs _ => FinishAhead.revert hs) ?_
  intro x hs hc hst hm hw
  unfold t_0b82_c149 at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_0b94_c149 at hs
    step_spine_all
    exact fun _ => FinishAhead.revert hs
  intro nx _ hs hc hst hm hw
  unfold t_0b98_c149 at hs
  repeat step_spine_input
  change _ = _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ ::
    (mask160 &&& calldataWord F.start.context 4) :: _ at hst
  rw [WordBits.U256.and_comm mask160, mask160_and_toAddress_toU256] at hst
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_0be1_c149 at hs
    step_spine_all
    exact fun _ => FinishAhead.revert hs
  intro nx _ hs hc hst hm hw
  unfold t_0be5_c149 at hs
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_0bf3_c149 at hs
    step_spine_all
    exact fun _ => FinishAhead.revert hs
  intro nx _ hs hc hst hm hw
  unfold t_0bf7_c149 at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_0c15_c149 at hs
    step_spine_all
    exact fun _ => FinishAhead.revert hs
  intro nx ok run context stack memory _
  refine decodeAt (target := (0x2e, 0x53)) (i := 41) (f := t_0489_c149)
    run context stack memory (SolcStringDecode.boundedLength ok) ?_
  intro y d top m hs hc hst hm base low high size
  refine LocatedClaim.call internal (by decide +kernel) hs hc hst hm ?_
  intro inner start z got run ctx stack mem loc
  have signed := dynamic scope frame guard got run ctx stack mem
    ⟨by decide, low, size, base.ptr⟩ high loc z rfl
  rw [toAddress_toU256] at signed
  exact signed

theorem authorized (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (which : word F.start.context.calldata ∈ selectors .v22 .grant) : Accepted F (Grant.owner F) := by
  have guard := v22Grant frame.toUsdcRuns rfl which
  simp only [selectors, List.mem_cons, List.not_mem_nil, or_false] at which
  exact which.elim (bytesPermit scope frame guard) (splitPermit scope frame guard)

end Blanc.V4.Usdc.Authorization.Permit22

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline Authorization

/-- A new allowance requires caller or signature authority unless the frame
uses the store-free rescue path. The history induction handles that path. -/
theorem mainnetAllowanceOrRescue {F : Frame.Run.Node} {fork : Fork} {v : UsdcVersion}
    {a b : Address} {w : World} (scope : UsdcForkScope fork)
    (frame : UsdcFrame mainnetCodes v fork F) (formed : UsdcFrameWellFormed F.start.state.world)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)])
    (zero : usdcBook.allowance F.start.state.world a b = 0)
    (exit : exitWorld? F.exit = some w) (pos : usdcBook.allowance w a b ≠ 0) :
    (word F.start.context.calldata = 0xb2118a8d ∧ SpineSStoreP F (fun _ => False)) ∨
    (a = F.start.context.caller ∨ RecoveredTo F a ∨ Approved1271 F a) := by
  rcases mainnetAllowanceCases scope frame formed apart zero exit pos with h | h | ⟨rfl, signed, rfl⟩
  · exact .inl h
  · exact .inr h
  refine .inr (.inr ?_)
  rcases Permit22.authorized (usdcScope_noStateGas scope) frame signed with ⟨_, early⟩ | ok
  · exact .inl (early (by rw [frame.fork]; exact scope))
  exact .inr ok

end Blanc.V4.Usdc
