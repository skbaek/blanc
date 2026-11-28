import Blanc.Lift.UniswapV4.PoolManager.ClearDispatchSpine

/-! The deployed ERC-6909 approval decoder and its native return stack. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- The permission spender word, read by both ERC-6909 permission decoders. -/
def permissionAddressWord (ctx : CallContext) : U256 := calldataWord ctx.calldata 4

/-- The address in the first argument of either permission selector. -/
def permissionSpender (ctx : CallContext) : Address := (permissionAddressWord ctx).toAddress

/-- The full 256-bit id accepted by the approval selector. -/
def approveIdWord (ctx : CallContext) : U256 := calldataWord ctx.calldata 0x24

private theorem c122_approve_decode {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {sz ret : U256} {rest : List U256} {mem : Memory} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2d85_c122 o)
    (hst : s.stack = sz :: ret :: rest) (hm : s.memory.ByteEq mem) :
    ReturnsPred (fun s' => s'.stack =
      calldataWord ctx.calldata 0x44 :: approveIdWord ctx :: permissionAddressWord ctx :: rest ∧
      s'.memory.ByteEq mem) o := by
  have hw : s.world = s.world := rfl
  dsimp only [t_2d85_c122] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    dsimp only [t_2db0_c122] at hs
    step_runp_all
    apply runp_branch hs hst hm hw
    · intro s _ hs hst hm hw
      dsimp only [t_2dd0_c122] at hs
      step_runp_all
      apply runp_ret hs hst hm hw
      intro next hst hm _
      exact ⟨hst, hm⟩
    · intro s _ hs hst hm hw
      dsimp only [t_0330_c122] at hs
      step_runp_all
      exact runp_last_revert_ret hs
  · intro s _ hs hst hm hw
    dsimp only [t_0330_c122] at hs
    step_runp_all
    exact runp_last_revert_ret hs

/-- Returning from the approval decoder puts amount, id, and spender on the caller's stack. -/
theorem approve_decode_rest {nd mid : Frame.Run.Node} {ctx : CallContext} {sz ret : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_2d85_c122 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = sz :: ret :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    mid.start.state.stack =
      calldataWord ctx.calldata 0x44 :: approveIdWord ctx :: permissionAddressWord ctx :: rest ∧
      mid.start.state.memory.ByteEq mem := by
  have visit : VisitOf nd nd := by rcases nd with ⟨r, out, run⟩; exact VisitOf.self run
  have run : SFunc.RunP (StepIn nd) cert.prog nd.start.context nd.start.state t_2d85_c122
      (.returned mid.start.state) :=
    hs.toRunP (ex := .reverted [] nd.start.state) visit (fun h => by cases h)
  rw [hc] at run
  exact c122_approve_decode run hst hm

/-- Returning from the operator decoder puts the spender's address word on the caller's stack. -/
theorem operator_decode_rest {nd mid : Frame.Run.Node} {ctx : CallContext} {ret : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_2d3f_c126 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = ret :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    mid.start.state.stack = permissionAddressWord ctx :: rest ∧ mid.start.state.memory.ByteEq mem := by
  have visit : VisitOf nd nd := by rcases nd with ⟨r, out, run⟩; exact VisitOf.self run
  have run : SFunc.RunP (StepIn nd) cert.prog nd.start.context nd.start.state t_2d3f_c126
      (.returned mid.start.state) :=
    hs.toRunP (ex := .reverted [] nd.start.state) visit (fun h => by cases h)
  rw [hc] at run
  obtain ⟨_, stack, memory, _⟩ := c126_spec run hst hm (w0 := nd.start.state.world) rfl
  exact ⟨stack, memory⟩

end Blanc.Lift.UniswapV4.PoolManager
