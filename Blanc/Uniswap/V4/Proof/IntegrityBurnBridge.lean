import Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall
import Blanc.Uniswap.V4.Proof.IntegrityShellStatement
import Blanc.Uniswap.V4.Proof.WithdrawalCallbackGas

/-!
# Row B2f: from the burn's walk to the interface's clauses

Goal `blanc-uniswap-line-v1`, D14, row B2f. The burn's walk (`HandlerBurn.burnFront`,
`HandlerBurnCall.burnLiquidity`) proves, of its call to the manager, an obligation `C` at the call's
node `x` given the check's node `g` (`GuardAt`: the `onlyIfApproved` check passed there for the lock's
holder and the token `x0`, and a handler's read of the lock, `LockReadAt`, lies before it in its
world), and only static calls from `g` to `x` (`StaticPrefix`). This module turns those into the interface's
terms:

* `quietUpto_of_staticPrefix`: a static prefix is `QuietUpto`.
* `guardPasses`: the deployed check's pass (`GuardPass`) is `Passes`, with the lock word's address
  as `locker` (`locker_eq_lockWord`).
* `burn_checked`: with B2e's `LockerIsAtHandlerReads` (taken as a hypothesis here), the call is
  `CheckedBefore F x (LockerPasses F x0)`.
* `HandlerCallRule`: the `C` the handler walks carry, which gives `PosmHandlerRulesOn`'s
  `liquidityCalls` clause and `HandlersSendNoUnlock`'s conclusion for every call that is not static;
  `burn_hCall` is burn's `hCall` for it, `HandlerCallRule.static` its `hC`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager (code)
open Blanc.Lift.UniswapV4.PositionManager.CallSites (code_startClosed)
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (StaticPrefix GuardPass)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurn (GuardAt)
open Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk (loadedOwner)
open Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk (word)
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (lockKey lockWord)

/-- **A static prefix is quiet**: from `g` to `w` the frame's own calls are static. -/
theorem quietUpto_of_staticPrefix {g w : Frame.Run.Node} (h : StaticPrefix g w) : QuietUpto g w := by
  obtain ⟨pre, eq, hp⟩ := h
  intro x hx hw ne s sp
  rw [← eq] at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hp x hx s sp
  · exact (ne (spine_mem_antisymm hx hw)).elim

private theorem recipient_eq {F : Frame.Run.Node} (frame : PosmFrame F) :
    F.start.context.recipient = Posm.addr :=
  beq_iff_eq.mp frame.runsAs

private theorem posmWord {F : Frame.Run.Node} (frame : PosmFrame F) (W : World) (k : U256) :
    Posm.word W k = word F.start.context W k := by
  unfold Posm.word word
  rw [recipient_eq frame]

private theorem lockSlot_key : Posm.lockSlot.toU256 = lockKey := by
  decide +kernel

/-- **The holder of the lock is the address of the lock word the code reads.** -/
theorem locker_eq_lockWord {F : Frame.Run.Node} (frame : PosmFrame F) (W : World) :
    locker W = (lockWord W F.start.context).toAddress := by
  unfold locker tload lockWord
  rw [lockSlot_key, recipient_eq frame, Blanc.Lift.UniswapV4.PoolManager.wordAddr_eq_toAddress]

/-- **The deployed check's pass is the interface's**: `GuardPass` read in `W` for `sp` and `t` is
`Passes W sp t`. -/
theorem guardPasses {F : Frame.Run.Node} {W : World} {sp : Address} {t : U256} (frame : PosmFrame F)
    (pass : GuardPass F W sp t) : Passes W sp t := by
  have owner : Lp.owner W t = loadedOwner F.start.context W t := by
    rw [Lp.owner_eq, posmWord frame]
    rfl
  obtain ⟨-, h | ⟨-, h⟩ | ⟨-, -, h⟩⟩ := pass
  · exact Or.inl (h.trans owner.symm)
  · refine Or.inr (Or.inl ?_)
    rw [Lp.approved_eq, posmWord frame]
    exact h
  · refine Or.inr (Or.inr ((Lp.isOperator_iff W _ _).mpr ?_))
    rw [owner, posmWord frame]
    exact h

/-- **The burn's call is checked before**: at the check's node `g` the lock's holder passes for the
token `x0`, and, if the frame's calls keep the lock, the holder is who `LockerIs` says (B2e's
`LockerIsAtHandlerReads` at the lock's read, whose world is `g`'s); from `g` to `x` only static calls
lie. -/
theorem burn_checked {F g x : Frame.Run.Node} {x0 : U256} (frame : PosmFrame F)
    (reads : LockerIsAtHandlerReads) (entry : entrySelector F ∈ rowB2ef)
    (static : AllStaticProtectedKept F) (sized : FrameSized F)
    (guard : GuardAt F g x0)
    (loc : Frame.Run.spine g.run <:+ Frame.Run.spine F.run) (pre : StaticPrefix g x) :
    CheckedBefore F x (LockerPasses F x0) := by
  refine ⟨g, ⟨loc.subset (spine_self_mem g), pre.mem⟩, quietUpto_of_staticPrefix pre, ?_, ?_⟩
  · show Passes (nodeWorldN g) (locker (nodeWorldN g)) x0
    rw [locker_eq_lockWord frame]
    exact guardPasses frame guard.2.2.1
  · intro kept
    obtain ⟨r, hr, pc, hw⟩ := guard.2.2.2
    obtain ⟨hcode, hstart⟩ :=
      frame_spine_startAt code_startClosed (by exact frame.code) frame.entered.pc r hr
    have holds := reads F entry frame static sized kept r hr (pc hcode hstart)
    unfold nodeWorldN at holds ⊢
    rw [← hw]
    exact holds

/-- **What a handler walk proves of each spawn**: it is static; or it does not send `unlock`, and a
`modifyLiquidity` with salt `t` follows the locker's check for `t` or a minting's check that `t` has
no owner. -/
def HandlerCallRule (F x : Frame.Run.Node) (s : Spawn) : Prop :=
  s.child.message.context.isStatic = true ∨
    (calldataSelector s.child.message.context.calldata ≠ selUnlockSent ∧
      ∀ t : U256, calldataSelector s.child.message.context.calldata = selModifyLiquidity →
        calldataWord s.child.message.context.calldata 8 = t.toNat →
          CheckedBefore F x (LockerPasses F t) ∨ CheckedBefore F x (Unminted t))

/-- A static spawn meets the rule (the walks' `hC`). -/
theorem HandlerCallRule.static {F x : Frame.Run.Node} {s : Spawn}
    (h : s.child.message.context.isStatic = true) : HandlerCallRule F x s :=
  Or.inl h

/-- **The rule gives `liquidityCalls`** for a call that is not static. -/
theorem HandlerCallRule.liquidityCalls {F x : Frame.Run.Node} {s : Spawn} {t : U256}
    (rule : HandlerCallRule F x s) (notStatic : s.child.message.context.isStatic = false)
    (sel : calldataSelector s.child.message.context.calldata = selModifyLiquidity)
    (salt : calldataWord s.child.message.context.calldata 8 = t.toNat) :
    CheckedBefore F x (LockerPasses F t) ∨ CheckedBefore F x (Unminted t) := by
  rcases rule with h | ⟨-, h⟩
  · rw [notStatic] at h
    cases h
  · exact h t sel salt

/-- **The rule gives `HandlersSendNoUnlock`'s conclusion** for a call that is not static. -/
theorem HandlerCallRule.noUnlock {F x : Frame.Run.Node} {s : Spawn}
    (rule : HandlerCallRule F x s) (notStatic : s.child.message.context.isStatic = false) :
    calldataSelector s.child.message.context.calldata ≠ selUnlockSent := by
  rcases rule with h | ⟨h, -⟩
  · rw [notStatic] at h
    cases h
  · exact h

theorem selModifyLiquidity_ne_unlock : selModifyLiquidity ≠ selUnlockSent := by
  decide +kernel

/-- **Burn's `hCall` for the rule** (`HandlerBurnCall.burnLiquidity`'s obligation at the call to the
manager): a spawn after the check's node with only static calls between, with the selector of
`modifyLiquidity` and the token as word 8, meets `HandlerCallRule`. -/
theorem burn_hCall {F g : Frame.Run.Node} {x0 : U256} (frame : PosmFrame F)
    (reads : LockerIsAtHandlerReads) (entry : entrySelector F ∈ rowB2ef)
    (static : AllStaticProtectedKept F) (sized : FrameSized F)
    (guard : GuardAt F g x0) :
    ∀ x s, Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g x →
      nodeSpawn x = some s → calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat → HandlerCallRule F x s := by
  intro x s loc pre _ sel salt
  refine Or.inr ⟨by rw [sel]; exact selModifyLiquidity_ne_unlock, fun t _ salt' => Or.inl ?_⟩
  have same : t = x0 := U256.toNat_inj _ _ (salt'.symm.trans salt)
  subst same
  exact burn_checked frame reads entry static sized guard loc pre

end Blanc.V4.Proof
