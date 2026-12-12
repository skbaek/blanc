import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRun
import Blanc.Composition.Uniswap.V4.Headline.Withdrawal
import Blanc.Lift.CallKeepSite

/-!
# The token's limit where the withdrawal starts, from the limit where its removal starts

`BelowLimit` (part 4 of `TokenBehaves`) bounds the manager's holding of the token where each
removal the position manager calls in what the withdrawal tried starts. The books ask the same
bound where the withdrawal's request starts (`Lp.owed_lt_of_covered`). The removal a request opens
(`Lp.RemovalOpens`, which any run of the request tried, with no premise on the books) is among
those removals and starts in the callback's world, whose accounts are those where the request
starts. So the bound at the removal's start is the bound at the request's start.

* `Lp.mem_ownCalls_of_mem`, `Lp.ownCalls_sub_of_ours`, `Lp.mem_keeping_of_ours`: a call among the
  items, its own calls when it runs one of the two contracts, and the same through `keeping`.
* `Lp.removal_mem_liquidityCallsIn`: the removal a request opens is a removal of what a call
  enclosing the request tried.
* `Lp.balance_lt_of_belowLimit`: the token's limit where the request starts.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Headline

/-- A call among the items is among the calls the two contracts made in them. -/
theorem Lp.mem_ownCalls_of_mem {made : Call} {inside : List Item} {after : World} :
    ∀ {items : List Item}, Item.call made inside after ∈ items →
      Item.call made inside after ∈ ownCalls items
  | [], member => (List.not_mem_nil member).elim
  | .step _ :: rest, member => by
    rw [ownCalls]
    rcases List.mem_cons.mp member with same | later
    · cases same
    · exact Lp.mem_ownCalls_of_mem later
  | .call _ _ _ :: rest, member => by
    rw [ownCalls]
    rcases List.mem_cons.mp member with same | later
    · rw [← same]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (Lp.mem_ownCalls_of_mem later))

/-- The calls the two contracts made inside a call of theirs among the items are among those
they made in the items. -/
theorem Lp.ownCalls_sub_of_ours {made : Call} {inside : List Item} {after : World}
    (ours : Lp.Ours made.message.context) :
    ∀ {items : List Item}, Item.call made inside after ∈ items →
      ∀ item ∈ ownCalls inside, item ∈ ownCalls items
  | [], member => (List.not_mem_nil member).elim
  | .step _ :: rest, member => by
    rw [ownCalls]
    rcases List.mem_cons.mp member with same | later
    · cases same
    · exact Lp.ownCalls_sub_of_ours ours later
  | .call made' inside' after' :: rest, member => by
    intro item seen
    rw [ownCalls]
    rcases List.mem_cons.mp member with same | later
    · cases same
      exact List.mem_cons_of_mem _ (List.mem_append_left _ (by rw [ite_eq_left ours]; exact seen))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _
        (Lp.ownCalls_sub_of_ours ours later item seen))

/-- A call of the two contracts among the items is, with what its code tried kept, among the
items kept. -/
theorem Lp.mem_keeping_of_ours {made : Call} {inside : List Item} {after : World}
    (ours : Lp.Ours made.message.context) :
    ∀ {items : List Item}, Item.call made inside after ∈ items →
      Item.call made (keeping Lp.Ours inside) after ∈ keeping Lp.Ours items
  | [], member => (List.not_mem_nil member).elim
  | .step _ :: rest, member => by
    rw [keeping]
    rcases List.mem_cons.mp member with same | later
    · cases same
    · exact List.mem_cons_of_mem _ (Lp.mem_keeping_of_ours ours later)
  | .call _ _ _ :: rest, member => by
    rw [keeping]
    rcases List.mem_cons.mp member with same | later
    · cases same
      rw [ite_eq_left ours]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (Lp.mem_keeping_of_ours ours later)

/-- The call `Lp.CallAt` names is among the items. -/
theorem Lp.CallAt.member {items : List Item} {caller : CallContext} {pc : Nat}
    {P : Call → List Item → Prop} (h : Lp.CallAt items caller pc P) :
    ∃ made inside after, Item.call made inside after ∈ items ∧ made.caller = some caller ∧
      P made inside := by
  obtain ⟨pre, before, made, inside, after, post, he, -, -, hcaller, -, hP⟩ := h
  refine ⟨made, inside, after, ?_, hcaller, hP⟩
  rw [he]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- `modifyLiquidity`'s call data selects `modifyLiquidity`. -/
theorem Lp.modifyCalldata_selector (W : World) (t : U256) (x : Nat) :
    calldataSelector (Lp.modifyCalldata W t x) = selModifyLiquidity := by
  unfold Lp.modifyCalldata PositionManager.GasCallback.modifyCalldata
  simp only [List.append_assoc]
  rw [calldataSelector_append_four (by rfl : ([0x5a, 0x6b, 0xcf, 0xda] : Bytes).length = 4)]
  decide +kernel

/-- **The removal a request opens is a removal of what an enclosing call tried.** A call `root`
of one of the two contracts whose code tried `items`, among which a request opens its three calls
(`Lp.RemovalOpens`): among the position manager's `modifyLiquidity` calls of the call with what it
tried kept is one that starts in the callback's world. -/
theorem Lp.removal_mem_liquidityCallsIn {root : Call} {items : List Item} {after W : World}
    {ctx : CallContext} {t : U256} {x min0 min1 : Nat} {c0 c1 r : Address}
    (ours : Lp.Ours root.message.context) (opens : Lp.RemovalOpens W ctx t x min0 min1 c0 c1 r items) :
    ∃ c ∈ liquidityCallsIn (.call root (keeping Lp.Ours items) after),
      c.call.start = Lp.callbackWorld W ctx.caller := by
  classical
  obtain ⟨unlock, inside, unlockAfter, unlockIn, -, -, -, unlockTarget, unlockCode, -, -, -, -, -,
    -, opensCallback⟩ := opens.member
  obtain ⟨callback, inside', callbackAfter, callbackIn, -, -, -, callbackTarget, callbackCode, -, -,
    -, -, -, -, opensRemoval⟩ := opensCallback.member
  obtain ⟨removal, inside'', removalAfter, removalIn, removalCaller, -, -, removalTarget,
    removalCode, -, -, -, -, removalPacket, removalStart⟩ := opensRemoval.member
  have unlockOurs : Lp.Ours unlock.message.context := .inl ⟨unlockTarget, unlockCode⟩
  have callbackOurs : Lp.Ours callback.message.context := .inr ⟨callbackTarget, callbackCode⟩
  have removalSeen : Item.call removal (keeping Lp.Ours inside'') removalAfter ∈
      ownCalls [.call root (keeping Lp.Ours items) after] := by
    have inRoot := Lp.mem_keeping_of_ours unlockOurs unlockIn
    have inUnlock := Lp.mem_keeping_of_ours callbackOurs callbackIn
    have inCallback := Lp.mem_ownCalls_of_mem (Lp.mem_keeping_of_ours
      (.inl ⟨removalTarget, removalCode⟩) removalIn)
    have viaCallback := Lp.ownCalls_sub_of_ours callbackOurs inUnlock _ inCallback
    have viaUnlock := Lp.ownCalls_sub_of_ours unlockOurs inRoot _ viaCallback
    exact Lp.ownCalls_sub_of_ours ours List.mem_cons_self _ viaUnlock
  refine ⟨⟨removal, keeping Lp.Ours inside'', removalAfter⟩, ?_, removalStart⟩
  rw [liquidityCallsIn, contractCalls_eq]
  refine List.mem_filter.mpr ⟨List.mem_filterMap.mpr ⟨_, removalSeen, rfl⟩, ?_⟩
  refine decide_eq_true ⟨⟨_, removalCaller, callbackTarget, callbackCode⟩, removalTarget, ?_⟩
  rw [removalPacket]
  exact Lp.modifyCalldata_selector W t x

/-- **The token's limit where a request starts, from its limit where the removal starts.** A call
of one of the two contracts whose code tried `items`, among which a request from world `W` opens
its three calls: if the manager holds less than `2^127` of the token where each removal of what
the call tried starts (`BelowLimit`), it does so in `W`. -/
theorem Lp.balance_lt_of_belowLimit {B : RuleBook} {root : Call} {items : List Item}
    {after W : World} {ctx : CallContext} {t : U256} {x min0 min1 : Nat} {c0 c1 r : Address}
    (ours : Lp.Ours root.message.context) (opens : Lp.RemovalOpens W ctx t x min0 min1 c0 c1 r items)
    (limit : BelowLimit B (.call root (keeping Lp.Ours items) after)) :
    B.token.balance W manager < 2 ^ 127 := by
  obtain ⟨c, member, start⟩ := Lp.removal_mem_liquidityCallsIn ours opens
  have bound := limit c member
  rw [start] at bound
  rwa [show B.token.balance (Lp.callbackWorld W ctx.caller) = B.token.balance W from
    B.token.balance_local _ _ fun _ _ _ => by rw [Lp.callbackWorld_state]] at bound

end Blanc.V4
