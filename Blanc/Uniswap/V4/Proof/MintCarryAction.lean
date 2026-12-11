import Blanc.Uniswap.V4.Proof.MintCarryWalks

/-!
# Route Y: the mint invariant over an action frame

Goal `blanc-uniswap-line-v1`, brief `v4-mac-mintcarry10-20261212` (master decision (a), route Y).
Inside a kept request shell the action frame (the callback frame, or the frame of
`modifyLiquiditiesWithoutUnlock`) is carried by direct induction over its spine with

  `J i := MintInv (world at i) ∨ InWindow A t p i`,

where `InWindow A t p i` says the first state-changing call at or after index `i` is the burn's
call to the manager naming `p` (`BurnCallAt`). The window opens at the burn's record clear
(`BurnStoreOrder`), carries over every step before its call (`InWindow.succ`,
`InWindow.of_noSpawn`), and closes where the call returns (`InWindow.close`): the call removes all
of `p`'s liquidity (`BurnRemovesAll`), so the invariant holds there for want of liquidity.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **The burn window at index `i`** of frame `A`'s spine: the first state-changing call at or
after `i` is the burn's call naming `p` (`BurnCallAt`), with only static calls before it. -/
def InWindow (A : Frame.Run.Node) (t : U256) (p : Pos) (i : Nat) : Prop :=
  ∃ k, i ≤ k ∧ StaticFromTo A i k ∧ BurnCallAt A t p k

/-- **The window carries over a step that changes no state by a call**: a step at index `i` that
makes no call, or a static one, is not the window's call, so the window is open after it. -/
theorem InWindow.succ {A : Frame.Run.Node} {t : U256} {p : Pos} {i : Nat} {x : Frame.Run.Node}
    (h : InWindow A t p i) (at_ : (Frame.Run.spine A.run)[i]? = some x)
    (quiet : ∀ s, nodeSpawn x = some s → s.child.message.context.isStatic = true) :
    InWindow A t p (i + 1) := by
  obtain ⟨k, le, static, y, s, atK, spawn, nonStatic, rest⟩ := h
  have ne : i ≠ k := by
    rintro rfl
    obtain rfl := Option.some.inj (at_.symm.trans atK)
    rw [quiet s spawn] at nonStatic
    exact Bool.noConfusion nonStatic
  exact ⟨k, by omega, fun m lo hi => static m (by omega) hi, y, s, atK, spawn, nonStatic, rest⟩

/-- **The window carries over a stretch with no call**: open at `i'`, with no call at the indices
`i'` to `i`, it is open after `i`. -/
theorem InWindow.of_noSpawn {A : Frame.Run.Node} {t : U256} {p : Pos} {i' i : Nat}
    (h : InWindow A t p i') (le : i' ≤ i) (none : NoSpawnFromTo A i' (i + 1)) :
    InWindow A t p (i + 1) := by
  obtain ⟨k, lek, static, y, s, atK, spawn, rest⟩ := h
  have gt : i < k := by
    refine Nat.lt_of_not_le fun hk => ?_
    have e := (none k lek (by omega) y atK).symm.trans spawn
    exact nomatch e
  exact ⟨k, gt, fun m lo hi => static m (by omega) hi, y, s, atK, spawn, rest⟩

/-- **A call of a frame of the position manager is sent by the position manager**, when it goes to
the manager (a `DELEGATECALL` keeps the frame's own account as recipient, which is not the
manager). -/
theorem posm_spawn_caller {F x : Frame.Run.Node} {s : Spawn}
    (frame : PosmFrame F) (hx : x ∈ Frame.Run.spine F.run) (spawn : nodeSpawn x = some s)
    (target : s.child.message.context.recipient = manager) :
    s.child.message.context.caller = Posm.addr := by
  have ctx := spine_context F.run x hx
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  obtain ⟨_, _, step⟩ := Blanc.Lift.nodeSpawn_step spawn
  obtain ⟨_, _, route⟩ := step_spawn_callerRoute step (by rw [ctx]; exact frame.noStateGas)
  rcases route with caller | ⟨_, _, delegate⟩
  · exact caller.trans ((congrArg CallContext.recipient ctx).trans recipient)
  · exact (CarryFrm.manager_ne_posm (target.symm.trans
      (delegate.trans ((congrArg CallContext.recipient ctx).trans recipient)))).elim

/-- **The burn's call removes all of `p`'s liquidity**, in the consumer form of an action frame
`A`: every kept call listed in what `A` did, sent by the position manager to the manager's
`modifyLiquidity` with salt `t` while `t` is unowned, leaves the position it names empty.
`BurnRemovesAll` gives it for an action frame inside a kept request shell. -/
def BurnRemovesIn (A : Frame.Run.Node) (t : U256) : Prop :=
  ∀ (m : Call) (mInside : List Item) (mAfter : World), Item.call m mInside mAfter ∈ everywhere (did A.run) →
    succeeded m.result = true → m.message.context.recipient = manager →
    m.message.context.caller = Posm.addr →
    calldataSelector m.message.context.calldata = selModifyLiquidity →
    calldataWord m.message.context.calldata 8 = t.toNat → Lp.owner m.start t = 0 →
      positionLiquidity mAfter (positionNamed m) = 0

/-- **At a call that ran code, the window either carries over the call or closes there**: a static
call is not the window's call, so the window is open after it; the window's call removes all of
`p`'s liquidity (`BurnRemovesIn`), so where it returns the invariant holds for want of
liquidity. -/
theorem InWindow.ran {hist : History} {A : Frame.Run.Node} {t : U256} {p : Pos} {i : Nat}
    (h : InWindow A t p i) (frame : PosmFrame A) (c : RanAt A i)
    (posmCoded : ((nodeWorldN c.node).state.get Posm.addr).code.size ≠ 0)
    (removes : BurnRemovesIn A t) :
    InWindow A t p (i + 1) ∨ MintInv hist t p c.state.world := by
  obtain ⟨k, le, static, y, s, atK, spawn, nonStatic, recipient, sel, salt, names, kept, unowned⟩ := h
  rcases Nat.lt_or_eq_of_le le with lt | rfl
  · exact .inl ⟨k, lt, fun m lo hi => static m (by omega) hi, y, s, atK, spawn, nonStatic, recipient,
      sel, salt, names, kept, unowned⟩
  · right
    obtain rfl := Option.some.inj (c.onSpine.symm.trans atK)
    obtain rfl := Option.some.inj (c.nodeSpawn.symm.trans spawn)
    have caller := posm_spawn_caller frame c.node_mem c.nodeSpawn recipient
    have ownerStart : Lp.owner c.made.start t = 0 := by
      have words := (callRan_entry_words (n := c.node) rfl posmCoded).1
      change wordAddr (sload Posm.addr c.cr.state.world _) = 0
      rw [words]
      exact unowned
    have empty := removes c.made _ c.state.world c.item_mem kept recipient caller sel salt ownerStart
    rw [names c.made rfl] at empty
    intro nonzero
    exact absurd empty nonzero

end Blanc.V4.Proof
