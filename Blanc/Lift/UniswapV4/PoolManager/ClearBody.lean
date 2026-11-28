import Blanc.Lift.UniswapV4.PoolManager.ClearDelta

/-! Checked straight-line body of the deployed clear selector, including both zero crossings. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- The decoded currency word used in the clear arm. -/
def clearTokenWord (ctx : CallContext) : U256 :=
  Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0)

/-- The clear arm addresses the caller's delta of the decoded currency. -/
def clearDeltaSlot (ctx : CallContext) : U256 :=
  deltaSlotU256 ctx.caller.toU256 (clearTokenWord ctx)

/-- What the deployed clear body establishes if it reaches `STOP`. -/
structure ClearBodyEffect (ctx : CallContext) (w w' : World) : Prop where
  unlocked : (w.transientStorage.getD ctx.recipient .empty).get unlockedSlotU256 ≠ 0
  amount : ∃ x : U256, x.toNat < 2 ^ 127 ∧
    (w.transientStorage.getD ctx.recipient .empty).get (clearDeltaSlot ctx) = x ∧
    ClearDeltaWords ctx (clearDeltaSlot ctx) x w w'

private theorem clear_revert_0330 {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {mem : Memory} {w : World} {o : Outcome} {P : Bytes → Frame.State → Prop} {rest : List U256}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0330_c225 o)
    (hst : s.stack = rest) (hm : s.memory.ByteEq mem) (hw : s.world = w) : FinishedPred P o := by
  dsimp only [t_0330_c225] at hs
  step_runp_all
  exact runp_last_revert_fin hs

private theorem clear_compare_and_write {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (offCount : clearDeltaSlot ctx ≠ countSlotU256)
    (unlocked : (w0.transientStorage.getD ctx.recipient .empty).get unlockedSlotU256 ≠ 0)
    (fits : (Bytes.toU256 (ctx.calldata.sliceD 0x24 32 0)).toNat < 2 ^ 127)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0e14_c225 o)
    (hst : s.stack = U256.signextend 15 (Bytes.toU256 (ctx.calldata.sliceD 0x24 32 0)) ::
      (w0.transientStorage.getD ctx.recipient .empty).get (clearDeltaSlot ctx) ::
      Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0) :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    FinishedPred (fun out st => out = [] ∧ ClearBodyEffect ctx w0 st.world) o := by
  rw [clear_amount_signextend fits] at hst
  dsimp only [t_0e14_c225] at hs
  step_runp_all
  norm_stack_runp hst
  have byte : Bytes.toU256 [0x0f] = (15 : U256) := by decide
  rw [byte, clear_amount_signextend fits] at hst
  apply runp_branch hs hst hm hw
  · intro s exactMatch hs hst hm hw
    have exactDelta :
        (w0.transientStorage.getD ctx.recipient .empty).get (clearDeltaSlot ctx) =
          Bytes.toU256 (ctx.calldata.sliceD 0x24 32 0) :=
      (u256_sub_eq_zero_iff_eq.mp exactMatch).symm
    dsimp only [t_0e1f_c225] at hs
    step_runp_all
    norm_stack_runp hst
    rw [byte, show Bytes.toU256 [] = (0 : U256) from rfl, clear_neg_signextend fits] at hst
    apply runp_callNext_fin hs hst hm hw
    · intro s g o' hg hst hm hw hs
      have callee : cert.prog[129]? = some t_30f0_c129 := rfl
      rw [callee] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c129_clear_delta fits offCount exactDelta hs hst hm hw
    · intro _ s _ _ _ ⟨hst, effect⟩ hs
      have hm : s.memory.ByteEq s.memory := Memory.ByteEq.refl _
      have hw : s.world = s.world := rfl
      dsimp only [t_0e2f_c225] at hs
      step_runp_all
      exact runp_last_stop (by rw [hw]; exact ⟨rfl, unlocked, _, fits, exactDelta, effect⟩) hs
  · intro s _ hs hst hm hw
    dsimp only [t_0e31_c225] at hs
    step_runp_all
    exact runp_last_revert_fin hs

private theorem clear_after_currency_decode {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (offCount : clearDeltaSlot ctx ≠ countSlotU256)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0dbe_c225 o)
    (hst : s.stack = Bytes.toU256 (ctx.calldata.sliceD 0x04 32 0) :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    FinishedPred (fun out st => out = [] ∧ ClearBodyEffect ctx w0 st.world) o := by
  dsimp only [t_0dbe_c225] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s unlock hs hst hm hw
    have unlocked : (w0.transientStorage.getD ctx.recipient .empty).get unlockedSlotU256 ≠ 0 :=
      U256.eqCheck_eq_zero_iff.mp unlock
    dsimp only [t_0de6_c225] at hs
    step_runp_all
    have h0 : (Bytes.toU256 []).toNat = 0 := by decide
    have h20 : (Bytes.toU256 [0x20]).toNat = 0x20 := by decide
    have h40 : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
    have h24 : (Bytes.toU256 [0x24]).toNat = 0x24 := by decide
    have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
    rw [h0, h20, h40, h24, hmask, clear_delta_preimage] at hst
    have callerMask : ctx.caller.toU256 &&& mask160 = ctx.caller.toU256 := by
      rw [mask160_and_toAddress_toU256, toAddress_toU256]
    have hslot : (ctx.caller.toU256.toBytes ++
        ((Bytes.toU256 (ctx.calldata.sliceD 4 32 0)).and mask160).toBytes).keccak = clearDeltaSlot ctx := by
      unfold clearDeltaSlot deltaSlotU256
      rw [callerMask]
      rfl
    rw [hslot] at hst
    apply runp_callNext_fin hs hst hm hw
    · intro s g o' hg hst hm hw hs
      have callee : cert.prog[128]? = some t_30aa_c128 := rfl
      rw [callee] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c128_spec hs hst hm hw
    · intro _ s _ _ _ ⟨fits, hst, hm, hw⟩ hs
      exact clear_compare_and_write offCount unlocked fits hs hst hm hw
  · intro s _ hs hst hm hw
    dsimp only [t_04d7_c225] at hs
    step_runp_all
    exact runp_last_revert_fin hs

/-- The checked clear body reads the caller's exact delta, admits an exact
nonnegative `int128` match, and delegates both word writes to `_accountDelta`. -/
theorem c225_clear_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (offCount : clearDeltaSlot ctx ≠ countSlotU256)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0d87_c225 o)
    (hst : s.stack = rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    FinishedPred (fun out s' => out = [] ∧ ClearBodyEffect ctx w0 s'.world) o := by
  dsimp only [t_0d87_c225] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    dsimp only [t_0d8d_c225] at hs
    step_runp_all
    apply runp_branch hs hst hm hw
    · intro s _ hs hst hm hw
      dsimp only [t_0db7_c225] at hs
      step_runp_all
      apply runp_callNext_fin hs hst hm hw
      · intro s g o' hg hst hm hw hs
        have callee : cert.prog[126]? = some t_2d3f_c126 := rfl
        rw [callee] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact c126_spec hs hst hm hw
      · intro _ s _ _ _ ⟨clean, hst, hm, hw⟩ hs
        exact clear_after_currency_decode offCount hs hst hm hw
    · intro s _ hs hst hm hw
      exact clear_revert_0330 hs hst hm hw
  · intro s _ hs hst hm hw
    exact clear_revert_0330 hs hst hm hw

end Blanc.Lift.UniswapV4.PoolManager
