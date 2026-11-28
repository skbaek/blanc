import Blanc.Lift.UniswapV4.PoolManager.SwapInputKey
import Blanc.Lift.UniswapV4.PoolManager.SyncSpine

/-! The public settle and settleFor entries share the same unlocked accounting routine. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- At the common settlement call, the target word is the recipient whose delta is credited. -/
def SettleCallAt (F : Frame.Run.Node) (target : Address) (sel : U256) : Prop :=
  ∃ call, QuietPrefix F call ∧
    SFunc.RunSpine cert call (.callNext 131 t_07a2_c210) none ∧ call.start.context = F.start.context ∧
    call.start.state.stack = [Bytes.toU256 [0x34,0x2d], target.toU256, Bytes.toU256 [0x07,0xa2], Bytes.toU256 [32], sel] ∧
    call.start.state.memory.ByteEq c0InitMem ∧ call.start.state.world = F.start.state.world ∧ V4.Unlocked F.start.state.world

private theorem settle_call {F m nd : Frame.Run.Node} {sel : U256} (frame : V4.Proof.ManagerFrame F)
    (hs : SFunc.RunSpine cert nd t_2a85_c210 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq c0InitMem)
    (hw : nd.start.state.world = F.start.state.world) :
    SwapInputWalk F m (SettleCallAt F F.start.context.caller sel) nd none := by
  dsimp only [t_2a85_c210] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_2aaf_c210] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx openLock hs hc hst hm hw
  dsimp only [t_2ad6_c210] at hs
  repeat step_spine_input
  intro reached _ _ _
  refine ⟨_, reached, hs, hc, hst, hm, hw, (v4_unlocked_eq_tload _).2 ?_⟩
  have raw := U256.eqCheck_eq_zero_iff.mp openLock
  exact (eq_of_beq frame.runsAs) ▸ raw

private theorem settleFor_call {F m nd : Frame.Run.Node} {sel : U256} (frame : V4.Proof.ManagerFrame F)
    (hs : SFunc.RunSpine cert nd t_2579_c216 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq c0InitMem)
    (hw : nd.start.state.world = F.start.state.world) :
    let tgt := Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0)
    SwapInputWalk F m (SettleCallAt F tgt.toAddress sel) nd none := by
  intro tgt
  dsimp only [t_2579_c216] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_25a4_c216] at hs
  step_spine_all
  refine WithQuietPrefix.readCall (g := t_2d3f_c126) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (Q := fun mid => mid.start.state.stack = [tgt.toAddress.toU256, sel] ∧ mid.start.state.memory.ByteEq c0InitMem) ?_ ?_
  · intro inner mid run cx st mem world
    have rp := run.toRunP (ex := .reverted [] inner.start.state) (VisitOf.self inner.run) (fun h => by cases h)
    rw [cx] at rp
    obtain ⟨clean, stack, memory, _⟩ := c126_spec rp st mem world
    exact ⟨by rw [u256_toAddress_of_and_mask160 clean]; exact stack, memory⟩
  · intro mid hs hc facts hw
    obtain ⟨hst, hm⟩ := facts
    dsimp only [t_25ab_c216] at hs
    repeat step_spine_input
    refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
    intro nx openLock hs hc hst hm hw
    dsimp only [t_25d3_c216] at hs
    step_spine_all
    try norm_stack hst
    intro reached _ _ _
    refine ⟨_, reached, hs, hc, hst, hm, hw, (v4_unlocked_eq_tload _).2 ?_⟩
    exact (eq_of_beq frame.runsAs) ▸ U256.eqCheck_eq_zero_iff.mp openLock

/-- Both settlement selectors enter the same routine, with the caller or the decoded
address as delta recipient. The manager's lock has been checked in either case. -/
theorem manager_settle_entry {F : Frame.Run.Node} (frame : V4.Proof.ManagerFrame F)
    (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x11da60b4 ∨
      managerSelectorWord F.start.context = Nat.toU256 0x3dd45adb) :
    let sel := managerSelectorWord F.start.context
    let tgt := if sel = Nat.toU256 0x11da60b4 then F.start.context.caller
      else (Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0)).toAddress
    SettleCallAt F tgt sel := by
  intro sel tgt
  obtain ⟨last, atLast, final⟩ := spine_last_finish F.run finish
  have member : last ∈ Frame.Run.spine F.run := List.mem_of_getElem? (by rwa [← List.getLast?_eq_getElem?])
  have bound : (IsCallNode last || IsFinishNode last) = true := by rw [final, Bool.or_true]
  rcases entry with self | other
  · have eq : sel = Nat.toU256 0x11da60b4 := self
    dsimp only [tgt]
    rw [eq, if_pos rfl]
    exact manager_frame_selectSpine (R := SwapInputWalk F last _) (idx := 210) (fuel := 32)
      frame finish sized self (by decide) (by decide +kernel) rfl (fun _ => settle_call frame)
      (.refl F) List.suffix_rfl member bound
  · have eq : sel = Nat.toU256 0x3dd45adb := other
    dsimp only [tgt]
    rw [eq, ite_eq_right (by decide : Nat.toU256 0x3dd45adb ≠ Nat.toU256 0x11da60b4)]
    exact manager_frame_selectSpine (R := SwapInputWalk F last _) (idx := 216) (fuel := 32)
      frame finish sized other (by decide) (by decide +kernel) rfl (fun _ => settleFor_call frame)
      (.refl F) List.suffix_rfl member bound

end Blanc.Lift.UniswapV4.PoolManager
