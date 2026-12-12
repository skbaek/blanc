import Blanc.Composition.Lift.UniswapV4.PositionManager.CallbackActions
import Blanc.Composition.Lift.UniswapV4.PositionManager.ShellReadsWalk
import Blanc.Composition.Uniswap.V4.Proof.IntegrityShellReadsHeld

/-!
# `unlockCallback` makes no call unless the manager sent it (WP5, untouched)

Goal `blanc-uniswap-line-v1`, WP5 (request isolation). In a frame of the position manager entered
with `unlockCallback`, the `onlyPoolManager` check (`0x18b5`) comes before every message
instruction, and its failing side reverts. So every spawn on the frame's own spine is made with the
pool manager as the frame's sender (`callback_spawnsFromManager`), and a frame another account
sent stores nothing (`callback_noSStore_of_notManager`).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.CallbackActions

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerEntry ShellLoop ModifyCallHead

variable {F : Frame.Run.Node}

/-- **The `unlockCallback` arm, from its wrapper**: every store and every spawn is made with the pool
manager as the frame's sender. -/
theorem callbackArm_fromManager {nd : Frame.Run.Node} {M : Memory} {W : World} {s0 : U256}
    {st : List U256}
    (hs : SFunc.RunPrefix cert nd t_0209_c358 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = s0 :: st) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) :
    Ahead F (fun _ => F.start.context.caller = ShellReadsWalk.poolManager)
      (fun _ _ => F.start.context.caller = ShellReadsWalk.poolManager)
      nd none := by
  dsimp only [t_0209_c358] at hs
  step_spine_all
  refine cpsPre_jump (R := Ahead F _ _) (show cert.prog[99]? = some t_1884_c99 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_1884_c99] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F _ _) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  dsimp only [t_188a_c99] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F _ _) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  dsimp only [t_1896_c99] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F _ _) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  clear * - hs hc hst hm hw
  dsimp only [t_18a8_c99] at hs
  repeat step_spine_input
  simp only [List.set] at hst
  refine Ahead.enterCall prog157 hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  dsimp only [t_02b7_c157] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F _ _) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  dsimp only [t_02c4_c157] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F _ _) hs hc hst hm hw ?_ (by cb_close)
  intro nx short hs hc hst hm hw
  dsimp only [t_02d6_c157] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F _ _) hs hc hst hm hw ?_ (by cb_close)
  intro nx _ hs hc hst hm hw
  dsimp only [t_02e4_c157] at hs
  refine cpsPre_ret (R := Ahead F _ _) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show Ahead F _ _ mid none
  clear * - hs hc hst hm hw
  dsimp only [t_18b5_c99] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := Ahead F _ _) hs hc hst hm hw ?_ (by cb_close)
  intro nx pass _ _ _ _ _
  have same : F.start.context.caller = ShellReadsWalk.poolManager :=
    Address.toU256_inj ((WordBits.U256.sub_eq_zero_iff'.mp pass).trans (by decide +kernel))
  exact fun _ _ _ => ⟨fun _ => same, fun _ _ => same⟩

/-- **`unlockCallback`, from the frame's first instruction**: every store and every spawn on the
frame's spine is made with the pool manager as the frame's sender. -/
theorem callbackFrame_fromManager
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      Bytes.toU256 [0x91, 0xdd, 0x73, 0x46])
    (long : 4 ≤ F.start.context.calldata.length) (sized : F.start.context.calldata.length < 2 ^ 128)
    {nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = []) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) :
    Ahead F (fun _ => F.start.context.caller = ShellReadsWalk.poolManager)
      (fun _ _ => F.start.context.caller = ShellReadsWalk.poolManager)
      nd none :=
  fromStart (idx := 358) (by decide +kernel) rfl (by decide) selector long sized hs hc hst hm hw
    fun _ _ _ _ hs hc hst hm hw => callbackArm_fromManager hs hc hst hm hw

end Blanc.Lift.UniswapV4.PositionManager.CallbackActions

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager (cert cert_check t_0000_c0)

/-- **A frame of the position manager entered with `unlockCallback` makes a call only if the
manager sent it**, at every node of its own spine, whatever its exit. -/
theorem callback_spawnsFromManager {F : Frame.Run.Node} (entry : entrySelector F = selCallbackEntry)
    (frame : PosmFrame F) (sized : FrameSized F) :
    ∀ c s, c ∈ Frame.Run.spine F.run → nodeSpawn c = some s → senderOf F = manager := by
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector entry
    (by decide +kernel)
  rw [show selCallbackEntry.toU256 = Bytes.toU256 [0x91, 0xdd, 0x73, 0x46] by decide +kernel] at word
  have long := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x91, 0xdd, 0x73, 0x46]) rfl (by decide) (entry.trans (by decide +kernel))
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  have ahead := Blanc.Lift.UniswapV4.PositionManager.CallbackActions.callbackFrame_fromManager
    word long sized.1 spine rfl frame.entered.stack memory rfl List.suffix_rfl
  intro c s member spawn
  exact ((ahead c member).2 s spawn).trans (by decide +kernel)

/-- **A frame of the position manager entered with `unlockCallback` by an account other than the
manager stores nothing**, at every node of its own spine, whatever its exit: the `onlyPoolManager`
check comes before every store. -/
theorem callback_noSStore_of_notManager {F : Frame.Run.Node}
    (entry : entrySelector F = selCallbackEntry) (frame : PosmFrame F) (sized : FrameSized F)
    (other : senderOf F ≠ manager) : ∀ w ∈ Frame.Run.spine F.run, ¬ IsSStoreNode w := by
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector entry
    (by decide +kernel)
  rw [show selCallbackEntry.toU256 = Bytes.toU256 [0x91, 0xdd, 0x73, 0x46] by decide +kernel] at word
  have long := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x91, 0xdd, 0x73, 0x46]) rfl (by decide) (entry.trans (by decide +kernel))
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  have ahead := Blanc.Lift.UniswapV4.PositionManager.CallbackActions.callbackFrame_fromManager
    word long sized.1 spine rfl frame.entered.stack memory rfl List.suffix_rfl
  intro w member store
  exact other (((ahead w member).1 store).trans (by decide +kernel))

end Blanc.V4.Proof
