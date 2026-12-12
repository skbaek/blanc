import Blanc.Lift.SolcStringDecode
import Blanc.Lift.CalldataKeys
import Blanc.Lift.Usdc.Lib.Check
import Blanc.Lift.UniswapV4.PositionManager.ActionKit
import Blanc.Uniswap.V4.Usdc.V22SignatureBuffer

/-! # Positive return from the mainnet V2.2 signature library

Follow the library from its initial state. A successful positive reply
requires authorization for the address in the first argument. -/

namespace Blanc.V4.Usdc.Authorization.Signature

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.Usdc.Lib
open Blanc.Lift.UniswapV4.PositionManager.ActionKit (cpsPre_address)
open Blanc.Lift.UniswapV4.PoolManager (mask160 mask160_and_toAddress)

variable {F x : Frame.Run.Node}

private theorem arguments {sel addr : U256} (scope : UsdcForkScope F.start.context.block.fork)
    (legacy : F.start.context.block.rules.stateGas = none) (asUsdc : RunsAs usdc F.start.context = true)
    (positive : Positive F) (hs : SFunc.RunPrefix cert x t_003a_c13 none)
    (hc : x.start.context = F.start.context) (hst : x.start.state.stack = [sel, addr])
    (hm : x.start.state.memory.ByteEq initial) :
    LocatedClaim F (Accepted F (calldataWord F.start.context 4).toAddress) x none := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_003a_c13 at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_004c_c13 at hs
    step_spine_all
    exact fun _ => FinishAhead.revert hs
  intro nx _ hs hc hst hm hw
  unfold t_0050_c13 at hs
  repeat step_spine_input
  change _ = _ :: _ :: _ :: _ :: _ :: _ :: _ :: (calldataWord F.start.context 4 &&& mask160) :: _ at hst
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_0089_c13 at hs
    step_spine_all
    exact fun _ => FinishAhead.revert hs
  intro nx _ hs hc hst hm hw
  unfold t_008d_c13 at hs
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_009b_c13 at hs
    step_spine_all
    exact fun _ => FinishAhead.revert hs
  intro nx _ hs hc hst hm hw
  unfold t_009f_c13 at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_00bd_c13 at hs
    step_spine_all
    exact fun _ => FinishAhead.revert hs
  intro nx ok run context stack memory _
  have claim := decode scope legacy asUsdc positive run context stack memory
    (SolcStringDecode.boundedLength ok)
  rw [mask160_and_toAddress] at claim
  exact claim

/-- Both rejection branches halt without a successful reply. -/
private theorem rejected {Q : Prop} {st : List U256} {m : Memory}
    (hs : SFunc.RunPrefix cert x t_0035_c0 none)
    (hc : x.start.context = F.start.context) (hst : x.start.state.stack = st)
    (hm : x.start.state.memory.ByteEq m) : LocatedClaim F Q x none := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_0035_c0 at hs
  step_spine_all
  exact fun _ => FinishAhead.revert hs

theorem library (scope : UsdcForkScope F.start.context.block.fork)
    (legacy : F.start.context.block.rules.stateGas = none) (asUsdc : RunsAs usdc F.start.context = true)
    (positive : Positive F) (runtime : F.start.context.code = code) (entered : F.start.Entered) :
    Accepted F (calldataWord F.start.context 4).toAddress := by
  have done : Frame.rawFinished F.exit = true := by
    obtain ⟨out, s, exit, _⟩ := positive
    rw [exit]
    rfl
  apply LocatedClaim.committed done
  obtain ⟨f, found, hs⟩ := lift_prefix_node cert_check runtime entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have hc : F.start.context = F.start.context := rfl
  have hst := entered.stack
  have hm : F.start.state.memory.ByteEq Memory.empty := by
    rw [show F.start.state.memory = Memory.empty from entered.memory]
    exact fun _ => rfl
  have hw : F.start.state.world = F.start.state.world := rfl
  unfold t_0000_c0 at hs
  refine cpsPre_push (R := LocatedClaim F (Accepted F (calldataWord F.start.context 4).toAddress))
    hs hc hst hm hw ?_
  intro start hs hc hst hm hw
  refine cpsPre_address hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw ?_ (fun _ _ hs hc hst hm _ => rejected hs hc hst hm)
  intro nx _ hs hc hst hm hw
  unfold t_0024_c0 at hs
  repeat step_spine_input
  refine cpsPre_branchTo hs hc hst hm hw (fun _ _ hs hc hst hm _ => rejected hs hc hst hm) ?_
  intro y g _ got run context stack memory _
  cases Option.some.inj (got.symm.trans (show cert.prog[13]? = some t_003a_c13 from rfl))
  exact arguments scope legacy asUsdc positive run context stack memory

end Blanc.V4.Usdc.Authorization.Signature
