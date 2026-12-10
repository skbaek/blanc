import Blanc.Uniswap.V4.Proof.IntegrityModifyCalls
import Blanc.Uniswap.V4.Proof.WithdrawalEntryGas
import Blanc.Lift.CallKeepSite

/-!
# Row B2e (H-unlock): `modifyLiquidities` forwards exactly its request to the manager

Goal `blanc-uniswap-line-v1`, row B2e. A frame of the position manager entered with the plain
request `actionsRequest (.unlocking deadline) acts` sends, at its one call (`unlock` at `0x21ba`),
exactly `unlockRequest acts`: `unlock`'s selector, the offset `0x20`, and the request's `bytes`
argument `encodeActions acts` as an ABI `bytes` (`Lp.abiBytes`: its length word, its bytes, zeros to
the next word).

* `ModifyCallHead.modifyFrameSends`: every spawn of the frame sends `unlockWindow` of the frame's
  call data (the walk, with memory, from the frame's first instruction to the `CALL`);
* `unlockWindow_actionsRequest`: on the plain request, `unlockWindow` is `unlockRequest acts`
  (the offset word reads `0x40`, the length word reads the length of `encodeActions acts`, the
  bytes after it are `encodeActions acts`; the padding is `Lp.abiBytes`');
* `posmUnlockForwards`: `PosmUnlockForwards`, for every spawn (the recipient and selector premises
  are not needed).

`unlockRequest` and `PosmUnlockForwards` are copies of the agreed interface; they move to
`Proof/IntegrityInterface.lean` on merge, and these copies are then deleted.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager (cert cert_check t_0000_c0)
open Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead (unlockWindow modifyFrameSends)

/-- The data `modifyLiquidities` sends the manager's `unlock` for a request whose actions are
`acts`: the request's `bytes` argument, as an ABI `bytes`. (Copy of the agreed interface; delete
on merge with `Proof/IntegrityInterface.lean`.) -/
def unlockRequest (acts : List PosmAction) : Bytes := (wordOf selUnlockSent).drop 28 ++ wordOf 32 ++ Lp.abiBytes (encodeActions acts)

/-- **H-unlock: `modifyLiquidities` forwards exactly its request.** A frame of the position
manager entered with `actionsRequest (.unlocking deadline) acts`, under the antecedents of the
frame rules, sends the manager's `unlock` exactly `unlockRequest acts`. (Copy of the agreed
interface; delete on merge with `Proof/IntegrityInterface.lean`.) -/
def PosmUnlockForwards : Prop := ∀ F, PosmFrame F → AllStaticProtectedKept F → FrameSized F → ∀ deadline acts,
    F.start.context.calldata = actionsRequest (.unlocking deadline) acts → ∀ c s, c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
    s.child.message.context.recipient = manager → calldataSelector s.child.message.context.calldata = selUnlockSent →
    s.child.message.context.calldata = unlockRequest acts

/-- **On the plain request, the window `modifyLiquidities` sends is `unlockRequest`.** -/
theorem unlockWindow_actionsRequest (deadline : Nat) (acts : List PosmAction)
    (sized : (actionsRequest (.unlocking deadline) acts).length < 2 ^ 128) :
    unlockWindow (actionsRequest (.unlocking deadline) acts) = unlockRequest acts := by
  generalize hE : encodeActions acts = E
  have hcd : actionsRequest (.unlocking deadline) acts =
      ((wordOf selModifyLiquidities).drop 28 ++ wordOf 64 ++ wordOf deadline) ++
        (wordOf E.length ++ (E ++ List.replicate ((32 - E.length % 32) % 32) 0)) := by
    rw [← hE]
    simp only [actionsRequest, Lp.abiBytes, List.append_assoc]
  have hH : ((wordOf selModifyLiquidities).drop 28 ++ wordOf 64 ++ wordOf deadline).length = 68 := by
    simp only [List.length_append, List.length_drop, wordOf, U256.length_toBytes]
  have hlen := Lp.abiBytes_length E
  have hn : E.length < 2 ^ 128 := by
    rw [actionsRequest, List.length_append, hE, hlen] at sized
    omega
  rw [hcd] at sized ⊢
  generalize hH' : (wordOf selModifyLiquidities).drop 28 ++ wordOf 64 ++ wordOf deadline = H at hH sized
  generalize hpad : List.replicate ((32 - E.length % 32) % 32) (0 : UInt8) = pad
  have hw : ∀ x, (wordOf x).length = 32 := fun _ => U256.length_toBytes _
  have hs4 : ((wordOf selModifyLiquidities).drop 28).length = 4 := by
    simp only [List.length_drop, wordOf, U256.length_toBytes]
  have hoff : Bytes.toU256 ((H ++ (wordOf E.length ++ (E ++ pad))).sliceD (Bytes.toU256 [4]).toNat 32 0) =
      Nat.toU256 64 := by
    have h36 : 4 + 32 ≤ ((wordOf selModifyLiquidities).drop 28 ++ wordOf 64).length := by
      rw [List.length_append, hs4, hw]
    rw [show (Bytes.toU256 [4]).toNat = 4 by decide, bytes_window_left (by omega), ← hH',
      bytes_window_left h36, sliceD_append_right hs4 (hw _), wordOf, U256.toU256_toBytes]
  have hL : Bytes.toU256 ((H ++ (wordOf E.length ++ (E ++ pad))).sliceD
      (Bytes.toU256 [4] + Nat.toU256 64).toNat 32 0) = Nat.toU256 E.length := by
    rw [show (Bytes.toU256 [4] + Nat.toU256 64).toNat = 68 by decide, ← List.append_assoc,
      bytes_window_left (by simp only [List.length_append, hH, hw]; omega),
      sliceD_append_right hH (hw _), wordOf, U256.toU256_toBytes]
  have hLn : (Nat.toU256 E.length).toNat = E.length := U256.toNat_toU256_of_lt (by omega)
  have hD : (H ++ (wordOf E.length ++ (E ++ pad))).sliceD
      (Bytes.toU256 [4] + Nat.toU256 64 + Bytes.toU256 [32]).toNat E.length 0 = E := by
    rw [show (Bytes.toU256 [4] + Nat.toU256 64 + Bytes.toU256 [32]).toNat = 100 by decide,
      ← List.append_assoc, ← List.append_assoc,
      bytes_window_left (by simp only [List.length_append, hH, hw]; omega),
      sliceD_append_right (by simp only [List.length_append, hH, hw]) rfl]
  unfold unlockWindow unlockRequest
  dsimp only
  rw [hoff, hL, hLn, hD, Lp.abiBytes, hE, hpad,
    show (wordOf selUnlockSent).drop 28 = [0x48, 0xc8, 0x94, 0x91] by decide +kernel,
    show wordOf 32 = (Bytes.toU256 [32]).toBytes by decide]
  simp only [wordOf, List.append_assoc]

/-- **H-unlock** (row B2e): `modifyLiquidities` on the plain request forwards exactly
`unlockRequest acts` to the manager; in fact every spawn of the frame sends it. -/
theorem posmUnlockForwards : PosmUnlockForwards := by
  intro F frame _ sized deadline acts e c s hc spawn _ _
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  have sel : entrySelector F = 0xdd46508f := by
    unfold entrySelector
    rw [e, actionsRequest, List.append_assoc, List.append_assoc,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0xdd46508f : Nat).toU256 =
    Blanc.Lift.UniswapV4.PositionManager.ShellLock.Shell.selector .modify by decide +kernel] at word
  have long := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0xdd, 0x46, 0x50, 0x8f]) rfl (by decide) (sel.trans (by decide +kernel))
  have ahead := modifyFrameSends (S := fun _ => True)
    frame.noStateGas word long sized.1 spine rfl frame.entered.stack memory rfl List.suffix_rfl
  have sent : s.child.message.context.calldata = unlockWindow F.start.context.calldata :=
    (ahead c hc).2 s spawn
  rw [sent, e]
  exact unlockWindow_actionsRequest deadline acts (e ▸ sized.1)

end Blanc.V4.Proof
