import Blanc.Lift.UniswapV4.PoolManager.SwapInputKey
import Blanc.Lift.UniswapV4.PoolManager.UnlockReturn
import Blanc.Lift.SpineCall
import Blanc.Lift.UniswapV4.PoolManager.SwapHookPacket
import Blanc.Lift.UniswapV4.PoolManager.ClearSpineTail

/-! The deployed unlock entry checks and raises the transient lock before calling the caller. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- Successful public unlock checks that the caller sent no value and the lock was clear
before entering the code that raises it and encodes the callback packet. -/
theorem manager_unlock_guard {F : Frame.Run.Node} (frame : V4.Proof.ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x48c89491) :
    F.start.context.value = 0 ∧
    (F.start.state.world.transientStorage.getD F.start.context.recipient .empty).get unlockedSlotU256 = 0 ∧
    ∃ nd len off, QuietPrefix F nd ∧ SFunc.RunSpine cert nd t_22e0_c218 none ∧
      nd.start.context = F.start.context ∧ nd.start.state.world = F.start.state.world ∧
      nd.start.state.stack = [len, off, Nat.toU256 0x48c89491] ∧
      nd.start.state.memory.ByteEq c0InitMem ∧ len.toNat < 2^64 := by
  obtain ⟨last, lastAt, flag⟩ := spine_last_finish F.run finished
  have member : last ∈ Frame.Run.spine F.run := List.mem_of_getElem? (by rwa [← List.getLast?_eq_getElem?])
  have bound : (IsCallNode last || IsFinishNode last) = true := by rw [flag, Bool.or_true]
  refine manager_frame_selectSpine (R := SwapInputWalk F last _) (idx := 218) (fuel := 32)
    frame finished sized entry (by decide) (by decide +kernel) rfl ?_ (.refl _) List.suffix_rfl member bound
  intro nd hs hc hst hm hw
  dsimp only [t_226a_c218] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx value hs hc hst hm hw
  dsimp only [t_2270_c218] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_229a_c218] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_22ac_c218] at hs
  repeat step_spine_input
  refine WithQuietPrefix.readCall (g := t_2f4d_c134) swapDecoder_closed rfl (by decide +kernel)
    swapDecoder_world (by decide +kernel) hs hc hst hm hw
    (fun _ _ run cx st mem _ => (c134_spec (P := fun _ => True) run cx st mem).2 _ rfl) ?_
  intro mid hs hc facts hw
  obtain ⟨hst, hm, lenSmall⟩ := facts
  dsimp only [t_22b9_c218] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx lock hs hc hst hm hw pre _ _ _
  exact ⟨value, lock, nx, _, _, pre, hs, hc, hw, hst, hm, lenSmall⟩

/-- Storage after the lock write and before the callback. -/
structure UnlockRaised (ctx : CallContext) (before after : World) : Prop where
  persistent : after.state = before.state
  lock : (after.transientStorage.getD ctx.recipient .empty).get unlockedSlotU256 = 1
  otherKey : ∀ k, k ≠ unlockedSlotU256 → (after.transientStorage.getD ctx.recipient .empty).get k =
    (before.transientStorage.getD ctx.recipient .empty).get k
  otherAccount : ∀ a, a ≠ ctx.recipient →
    after.transientStorage.getD a .empty = before.transientStorage.getD a .empty

private theorem unlock_packet {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext}
    {W : World} {len off sel : U256} (hs : SFunc.RunSpine cert nd t_22e0_c218 none)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = [len, off, sel])
    (hm : nd.start.state.memory.ByteEq c0InitMem) (hw : nd.start.state.world = W)
    (small : len.toNat < 2^64)
    (k : ∀ mid (endPtr : U256), SFunc.RunSpine cert mid t_2345_c218 none →
      mid.start.context = ctx → mid.start.state.stack = [endPtr, 0xa0, 0xa0, 0, 0xa0, sel] →
      (mid.start.state.memory.read 0xa0 4).1 = [0x91, 0xdd, 0x73, 0x46] →
      0xc4 ≤ endPtr.toNat → UnlockRaised ctx W mid.start.state.world → SwapInputWalk F m G mid none) :
    SwapInputWalk F m G nd none := by
  dsimp only [t_22e0_c218] at hs
  step_spine_all
  cases hs with
  | @next store raised _ _ _ op write next _ hs =>
    obtain ⟨stack, mem, persistent, written, otherKey, otherAccount⟩ := step_tstore_world hst write
    have raisedLock : UnlockRaised ctx W raised.start.state.world := by
      rw [hw] at persistent otherKey otherAccount
      rw [hc] at written otherKey otherAccount
      exact ⟨persistent, written, otherKey, otherAccount⟩
    apply SpineStep.step op rfl (by intro h; cases h) next
    replace hc := (Blanc.Lift.parentNext_context next).1.trans hc
    replace hm : raised.start.state.memory.ByteEq c0InitMem := mem ▸ hm
    have hst := stack
    have hw : raised.start.state.world = raised.start.state.world := rfl
    step_spine_all
    have free : c0InitMem.wordAt (Bytes.toU256 [64]).toNat = Nat.toU256 0xa0 := by
      change c0InitMem.wordAt 64 = Nat.toU256 0xa0
      rw [c0InitMem, Memory.wordAt_write_self]
      decide
    rw [free] at hst hm
    try norm_stack hst
    refine WithQuietPrefix.readCall (g := t_306c_c44) swapDecoder_closed rfl (by decide +kernel)
      swapDecoder_world (by decide +kernel) hs hc hst hm hw
      (fun _ _ run cx st mem _ => (c44_prefix_spec (P := fun _ => True) run cx st mem (by decide) (by omega)).2 _ rfl) ?_
    intro mid run cx facts world
    obtain ⟨endPtr, stk, lo, _, keep⟩ := facts
    apply k mid endPtr run cx ?_ ?_ lo (world ▸ raisedLock)
    · exact stk
    · rw [Memory.read_eq_of_agreeOn (keep.mono (by decide) (by decide)),
        Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide)),
        show (Nat.toU256 160).toNat = 160 by decide, hookSelector_write]
      decide

/-- The continuation of the deployed unlock callback. -/
abbrev unlockResume : SFunc :=
  .next (.plain (.swap 0)) (.next (.plain (.dup 1)) (.next (.plain .iszero)
    (.next (.push [0x24, 0xc2] (by decide)) (.branch t_2353_c218 t_24c2_c218))))

private theorem unlock_callback_succeeded {nd : Frame.Run.Node} {flag ptr : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd unlockResume none) (finished : Frame.rawFinished nd.exit = true)
    (stack : nd.start.state.stack = flag :: ptr :: rest) : flag ≠ 0 := by
  obtain ⟨last, lastAt, fin⟩ := spine_last_finish nd.run finished
  have member : last ∈ Frame.Run.spine nd.run := List.mem_of_getElem? (by rwa [← List.getLast?_eq_getElem?])
  have walk (F : Frame.Run.Node) : SwapInputWalk F last (flag ≠ 0) nd none := by
    have hc : nd.start.context = nd.start.context := rfl
    have hw : nd.start.state.world = nd.start.state.world := rfl
    have hm := Memory.ByteEq.refl nd.start.state.memory
    have hst := stack
    unfold unlockResume at hs
    step_spine_all
    refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
    intro _ good _ _ _ _ _ _ _ _ _
    exact U256.eqCheck_eq_zero_iff.mp good
  exact walk nd (.refl _) List.suffix_rfl member (by rw [fin, Bool.or_true])

/-- Once the callback returns the manager executes no further external call. -/
theorem unlock_resume_no_call {nd : Frame.Run.Node} (hs : SFunc.RunSpine cert nd unlockResume none) :
    ∀ m ∈ Frame.Run.spine nd.run, NoMessagePoint .return_ m := by
  let entries := fun i : Nat => [36, 138].contains i
  apply noMessage_spine_ops (entries := entries) _ hs (by decide +kernel) (fun _ h => by cases h)
  intro i g included found
  have all : (List.range cert.prog.length).all (fun j => !entries j ||
    cert.prog[j]?.elim false (noMessageTree .return_ entries)) = true := by decide +kernel
  have pass := List.all_eq_true.mp all i (List.mem_range.mpr (List.getElem?_eq_some_iff.mp found).1)
  simpa only [included, Bool.not_true, Bool.false_or, found, Option.elim_some] using pass

/-- The physical child and resumption of a successful unlock. -/
def UnlockCallback (F : Frame.Run.Node) : Prop :=
  ∃ site sp resumed, QuietPrefix F site ∧ nodeSpawn site = some sp ∧
    sp.child.message.kind = .call ∧ sp.child.message.context.caller = F.start.context.recipient ∧
    sp.child.message.context.recipient = F.start.context.caller ∧ sp.child.message.context.value = 0 ∧
    calldataSelector sp.child.message.context.calldata = 0x91dd7346 ∧
    sp.child.enteredWorld = site.start.state.world ∧ UnlockRaised F.start.context F.start.state.world site.start.state.world ∧
    site.parentNext = some resumed ∧ SFunc.RunSpine cert resumed unlockResume none ∧
    ∃ gas meter sub trail, sp.result = .ok (.success resumed.start.state.machine.returnData gas meter
      resumed.start.state.world sub trail)

private theorem unlock_call {F m nd : Frame.Run.Node} {endPtr sel : U256}
    (hs : SFunc.RunSpine cert nd t_2345_c218 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [endPtr, 0xa0, 0xa0, 0, 0xa0, sel])
    (header : (nd.start.state.memory.read 0xa0 4).1 = [0x91, 0xdd, 0x73, 0x46])
    (low : 0xc4 ≤ endPtr.toNat) (raised : UnlockRaised F.start.context F.start.state.world nd.start.state.world)
    (finished : Frame.rawFinished F.exit = true) (rules : F.start.context.block.rules.stateGas = none) :
    SwapInputWalk F m (UnlockCallback F) nd none := by
  have hm := Memory.ByteEq.refl nd.start.state.memory
  have hw : nd.start.state.world = nd.start.state.world := rfl
  dsimp only [t_2345_c218] at hs
  step_spine_all
  try norm_stack hst
  cases hs with
  | @next gasOp site _ _ _ op run before _ hs =>
    obtain ⟨stack, mem, world⟩ := step_gas run
    rw [hst] at stack
    apply SpineStep.step op rfl (by intro h; cases h) before
    intro pre _ _ _
    have ctx := (Blanc.Lift.parentNext_context before).1.trans hc
    obtain ⟨_, exitEq, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F site).mpr
      (pre.suffix.subset (List.mem_of_getElem? (Blanc.Chain.spine_zero site.run)))
    cases hs with
    | @next _ resumed _ _ _ op call next _ tail =>
      obtain ⟨⟨flag, returned⟩, _, _⟩ := step_call stack call
      have good := unlock_callback_succeeded tail (by rwa [(Blanc.Lift.parentNext_context next).2, exitEq]) returned
      obtain ⟨sp, spawn, kind, sender, target, val, cd, entered, result⟩ :=
        callNode_success op next (ctx ▸ rules) stack returned good
      refine ⟨site, sp, resumed, pre, spawn, kind, ctx ▸ sender, ?_, val, ?_, entered,
        (world.trans hw) ▸ raised, next, tail, result⟩
      · exact target.trans (toAddress_toU256 _)
      · rw [cd, mem, Memory.read_eq_of_byteEq hm]
        apply (donate_hook_packet_selector (sel := [0x91, 0xdd, 0x73, 0x46]) ?_ header).trans (by decide)
        rw [U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr (by change 0xa0 ≤ endPtr.toNat; omega))]
        change 4 ≤ endPtr.toNat - 0xa0
        omega

/-- The selector dispatch and public ABI checks lead to a zero-value unlock callback to the caller,
with the lock raised, and resume the manager from the child's returned world. -/
theorem manager_unlock_callback {F : Frame.Run.Node} (frame : V4.Proof.ManagerFrame F)
    (finished : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x48c89491) :
    F.start.context.value = 0 ∧
    (F.start.state.world.transientStorage.getD F.start.context.recipient .empty).get unlockedSlotU256 = 0 ∧
    UnlockCallback F := by
  obtain ⟨value, lock, nd, len, off, pre, hs, hc, hw, hst, hm, small⟩ :=
    manager_unlock_guard frame finished sized entry
  refine ⟨value, lock, ?_⟩
  obtain ⟨last, lastAt, flag⟩ := spine_last_finish F.run finished
  have member : last ∈ Frame.Run.spine F.run := List.mem_of_getElem? (by rwa [← List.getLast?_eq_getElem?])
  have bound : (IsCallNode last || IsFinishNode last) = true := by rw [flag, Bool.or_true]
  exact unlock_packet (m := last) hs hc hst hm hw small
    (fun _ _ run ctx stack header lo raised => unlock_call run ctx stack header lo raised finished frame.noStateGas)
    pre pre.suffix (pre.boundary member bound) bound

end Blanc.Lift.UniswapV4.PoolManager
