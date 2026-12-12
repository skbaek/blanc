import Blanc.Chain.FrameInProgress
import Blanc.Composition.Uniswap.V4.Headline.WithdrawalCall
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCommittedTakes
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRun
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTakeSolvencySites

/-! # The successful withdrawal request's enclosing calls -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback

private theorem ownCalls_keeping_calls (follow : CallContext → Prop) (items : List Item) :
    ownCalls (keeping follow (calls items)) = ownCalls (keeping follow items) := by
  induction items with
  | nil => rfl
  | cons item rest ih =>
    cases item with
    | step => simp only [calls, keeping, ownCalls, ih]
    | call => simp only [calls, keeping, ownCalls, ih]

private theorem committedBy_of_single (selector : Nat) {items inside : List Item} {made : Call}
    {after : World} (only : calls items = [.call made inside after])
    (ours : Lp.Ours made.message.context) (success : succeeded made.result = true)
    (skip : ¬ ByPosmToManager selector made) :
    committedBy selector items = committedBy selector inside := by
  classical
  unfold committedBy
  rw [← ownCalls_keeping_calls _ items, only]
  simp only [keeping, success, ↓reduceIte, ownCalls, ours, List.append_nil,
    callsAmong, List.filterMap_cons, List.filter_cons, skip, decide_false, Bool.false_eq_true]

open Classical in
private theorem selected_kept_of_posm (selector : Nat) (root : CallMade)
    (posm : Lp.RunsPosm root.call.message.context) :
    ((contractCalls [root.kept]).filter fun c => decide (ByPosmToManager selector c.call)) =
      committedBy selector root.inside := by
  classical
  have skip : ¬ ByPosmToManager selector root.call := fun role =>
    (by decide +kernel : Posm.addr ≠ manager) (posm.1.symm.trans role.2.1)
  rw [contractCalls_eq]
  unfold CallMade.kept committedBy
  simp only [ownCalls, show Lp.Ours root.call.message.context from .inr posm, ↓reduceIte,
    List.append_nil, callsAmong, List.filterMap_cons, List.filter_cons, skip, decide_false,
    Bool.false_eq_true]

private theorem unlock_selector (t : U256) (x min0 min1 : Nat) (c0 c1 recipient : Address) :
    calldataSelector (Lp.unlockCalldata t x min0 min1 c0 c1 recipient) = 0x48c89491 := by
  have header : (wordOf selUnlock).drop 28 = [0x48, 0xc8, 0x94, 0x91] := by decide +kernel
  simp only [Lp.unlockCalldata, header, List.append_assoc, calldataSelector_append_four (by rfl : ([0x48, 0xc8, 0x94, 0x91] : Bytes).length = 4)]
  decide +kernel

private theorem removal_selector (W : World) (t : U256) (x : Nat) :
    calldataSelector (Lp.modifyCalldata W t x) = selModifyLiquidity := by
  simp only [Lp.modifyCalldata, PositionManager.GasCallback.modifyCalldata, List.append_assoc,
    calldataSelector_append_four (by rfl : ([0x5a, 0x6b, 0xcf, 0xda] : Bytes).length = 4)]
  decide +kernel

private theorem take_row_not_removal {ctx : CallContext} {cur selected amount : U256} {w : World}
    {row : Call → List Item → Prop} (member : row ∈ takeCalls ctx cur selected amount w)
    {made : Call} {inside : List Item} (observed : row made inside) :
    ¬ ByPosmToManager selModifyLiquidity made := by
  by_cases zero : amount = 0
  · rw [takeCalls, ite_eq_left zero] at member
    exact (List.not_mem_nil member).elim
  · rw [takeCalls, ite_eq_right zero, List.mem_singleton] at member
    subst row
    intro role
    have packet := observed.2.2.2.2.2.2.1
    have sel := role.2.2
    simp only [packet, PoolManager.GasUnlock.takePacket, List.append_assoc,
      calldataSelector_append_four (by rfl : ([0x0b, 0x0d, 0x9c, 0x09] : Bytes).length = 4)] at sel
    exact (by decide +kernel : (0x0b0d9c09 : Nat) ≠ selModifyLiquidity) sel

private theorem query_row_not_removal {ctx : CallContext} {cur : U256}
    {made : Call} {inside : List Item} (observed : ExttloadLeaf ctx cur made inside) :
    ¬ ByPosmToManager selModifyLiquidity made := by
  intro role
  have sel := role.2.2
  rw [observed.1.2.2.2,
    calldataSelector_append_four (by rfl : ([0xf1, 0x35, 0xba, 0xaa] : Bytes).length = 4)] at sel
  exact (by decide +kernel : (0xf135baaa : Nat) ≠ selModifyLiquidity) sel

private theorem take_pair_row_not_removal
    {ctx : CallContext} {c0 c1 selected high low : U256} {before middle : World}
    {row : Call → List Item → Prop}
    (member : row ∈ takePairObservedCalls .leaf ctx c0 c1 selected high low before middle)
    {made : Call} {inside : List Item} (observed : row made inside) :
    ¬ ByPosmToManager selModifyLiquidity made := by
  simp only [takePairObservedCalls, QueryObservation.leaf, List.append_assoc, List.mem_append,
    List.mem_singleton] at member
  rcases member with rfl | hi | rfl | lo
  · exact query_row_not_removal observed
  · exact take_row_not_removal hi observed
  · exact query_row_not_removal observed
  · exact take_row_not_removal lo observed

/-- Among the callback's own calls, at most one is a position-manager modification.
The delta queries and both conditional takes carry their own distinct selectors. -/
theorem withdrawalCallback_removal_unique {W : World} {a recipient : Address} {t : U256}
    {x min0 min1 : Nat} {items : List Item} (recorded : Lp.WithdrawalCallbackCalls W a t x min0 min1 recipient items)
    {first second : CallMade}
    (seenFirst : Item.call first.call first.inside first.after ∈ items)
    (seenSecond : Item.call second.call second.inside second.after ∈ items)
    (roleFirst : ByPosmToManager selModifyLiquidity first.call)
    (roleSecond : ByPosmToManager selModifyLiquidity second.call) :
    first = second := by
  obtain ⟨site, access, before, middle, delta, fees, packet, observed⟩ := recorded
  cases items with
  | nil => exact (List.not_mem_nil seenFirst).elim
  | cons item items =>
    cases item with
    | step => exact observed.elim
    | call made inside after =>
      have head (c : CallMade) (member : Item.call c.call c.inside c.after ∈
          Item.call made inside after :: items) (role : ByPosmToManager selModifyLiquidity c.call) :
          c = ⟨made, inside, after⟩ := by
        rcases List.mem_cons.mp member with same | later
        · obtain ⟨a, b, w⟩ := c
          cases same
          rfl
        · obtain ⟨row, inTail, holds⟩ := CallsAre.row_of_mem observed.2 later
          exact (take_pair_row_not_removal inTail holds role).elim
      exact (head first seenFirst roleFirst).trans (head second seenSecond roleSecond).symm

/-- **The callback's removal, as a call**: the position manager's one `modifyLiquidity` among the
callback's own calls ran the manager's code, succeeded, made no call of its own, and carried the
call data for the token's position and the amount (`Lp.modifyCalldata`), sent by the position
manager. -/
theorem withdrawalCallback_removal_call {W : World} {a recipient : Address} {t : U256}
    {x min0 min1 : Nat} {items : List Item}
    (recorded : Lp.WithdrawalCallbackCalls W a t x min0 min1 recipient items) {c : CallMade}
    (seen : Item.call c.call c.inside c.after ∈ items)
    (role : ByPosmToManager selModifyLiquidity c.call) :
    c.call.ranCode = true ∧ succeeded c.call.result = true ∧ calls c.inside = [] ∧
      c.call.message.context.calldata = Lp.modifyCalldata W t x ∧
      c.call.message.context.caller = Posm.addr := by
  obtain ⟨site, access, before, middle, delta, fees, -, observed⟩ := recorded
  cases items with
  | nil => exact (List.not_mem_nil seen).elim
  | cons item items =>
    cases item with
    | step => exact observed.elim
    | call made inside after =>
      rcases List.mem_cons.mp seen with same | later
      · obtain ⟨⟨callerC, message, -⟩, ran, quiet, gas, meter, sub, trail, returned⟩ := observed.1
        obtain ⟨cm, ci, ca⟩ := c
        cases same
        refine ⟨ran, by rw [returned]; rfl, ?_, ?_, ?_⟩
        · change calls ci = []
          change CallsAre (calls ci) [] at quiet
          cases shape : calls ci with
          | nil => rfl
          | cons i rest =>
            rw [shape] at quiet
            cases i <;> exact quiet.elim
        · change cm.message.context.calldata = _
          rw [message]
          exact Lp.modifyCalldata_vals W a t x
        · obtain ⟨ctx, sent, posm⟩ := role.1
          change cm.caller = some ctx at sent
          rw [callerC] at sent
          cases sent
          change cm.message.context.caller = _
          rw [message]
          exact posm.1
      · obtain ⟨row, inTail, holds⟩ := CallsAre.row_of_mem observed.2 later
        exact (take_pair_row_not_removal inTail holds role).elim

/-- The position a token names depends on the world only through its state. -/
theorem Lp.position_of_state {w w' : World} (h : w.state = w'.state) {t : U256} :
    Lp.position w t = Lp.position w' t := by
  simp only [Lp.position, Lp.poolKey, filedUnder, Posm.info, sload, h]

/-- The liquidity of a token depends on the world only through its state. -/
theorem Lp.liquidity_of_state {w w' : World} (h : w.state = w'.state) {t : U256} :
    Lp.liquidity w t = Lp.liquidity w' t := by
  simp only [Lp.liquidity, positionLiquidity, Lp.position_of_state h, sload, h]

/-- **The withdrawal's removal, as a call**, in a call with what it kept (`kept`): its only
liquidity call ran the manager's code, succeeded, made no call of its own, and carried the call
data for the token's position and the amount, in a world where the token's pool is the pool as
read, sent by the position manager; and where it starts, the token names the position it names in
`W0`, with the liquidity it has there. -/
def Lp.RemovalCallIs (held : Holding) (ask : Ask) (W0 : World) (kept : Item) : Prop :=
  ∀ r : CallMade, liquidityCallsIn kept = [r] →
    r.call.ranCode = true ∧ succeeded r.call.result = true ∧ calls r.inside = [] ∧
      r.call.message.context.caller = Posm.addr ∧
      (∃ W, r.call.message.context.calldata = Lp.modifyCalldata W held.t ask.amount ∧
        Lp.poolKey W held.t = held.pool) ∧
      Lp.position r.call.start held.t = Lp.position W0 held.t ∧
      Lp.liquidity r.call.start held.t = Lp.liquidity W0 held.t

/-- `Lp.RemovalCallIs` depends on the kept item only through its liquidity calls. -/
theorem Lp.RemovalCallIs.of_liquidityCalls {held : Holding} {ask : Ask} {W0 : World}
    {kept kept' : Item}
    (h : Lp.RemovalCallIs held ask W0 kept') (same : liquidityCallsIn kept = liquidityCallsIn kept') :
    Lp.RemovalCallIs held ask W0 kept :=
  fun r only => h r (same ▸ only)

/-- `Lp.RemovalCallIs` moves to a world where the token names the same position, with the same
liquidity. -/
theorem Lp.RemovalCallIs.of_world {held : Holding} {ask : Ask} {W0 W1 : World} {kept : Item}
    (h : Lp.RemovalCallIs held ask W0 kept) (position : Lp.position W0 held.t = Lp.position W1 held.t)
    (liquidity : Lp.liquidity W0 held.t = Lp.liquidity W1 held.t) :
    Lp.RemovalCallIs held ask W1 kept := fun r only =>
  let ⟨a, b, c, d, e, f, g⟩ := h r only
  ⟨a, b, c, d, e, f.trans position, g.trans liquidity⟩

/-- The actual removal, callback and unlocking call are read together from the same request.
The committed takes are exactly the callback's, and its raw own calls remain available for the
payout premises. `Then` carries the removal receipt from the reached modification instruction. -/
theorem withdrawalRequest_encloses_callbackWith {Qc : List Item → Prop} {root : CallMade} {W : World} {t : U256} {x min0 min1 : Nat}
    {recipient : Address} {Then : Call → List Item → Prop}
    (posm : Lp.RunsPosm root.call.message.context)
    (recorded : Lp.WithdrawalEnvelopeCalls root.call.message.context Qc (calls root.inside))
    (opens : Lp.RemovalOpensThen W root.call.message.context t x min0 min1 (Lp.currency W t 0)
      (Lp.currency W t 1) recipient Then root.inside) :
    ∃ (callback removal : CallMade) (running : Frame.Running) (raw : Except Fault Frame.Exit),
      ∃ run : Frame.Run running (.exit raw),
        tried run = callback.inside ∧ Lp.RunsPosm running.context ∧
        Qc (calls (tried run)) ∧
        takesIn root.kept = committedTakes (tried run) ∧
        liquidityCallsIn root.kept = committedBy selModifyLiquidity (tried run) ∧
        (∀ item ∈ ownCalls (tried run), item ∈ ownCalls root.inside) ∧
        Item.call removal.call removal.inside removal.after ∈ calls (tried run) ∧
        ByPosmToManager selModifyLiquidity removal.call ∧
        removal.call.start = Lp.callbackWorld W root.call.message.context.caller ∧
        Then removal.call removal.inside := by
  obtain ⟨pre, site, unlock, unlocked, toRoot, post, atUnlock, _, _, _, _,
    _, _, unlockTarget, unlockCode, _, _, _, _, unlockPacket, _, opensCallback⟩ := opens
  obtain ⟨pre', site', callback, nested, toUnlock, post', atCallback, _, _, _, _,
    _, _, callbackTarget, callbackCode, _, _, _, _, _, _, opensRemoval⟩ := opensCallback
  obtain ⟨pre'', site'', made, inside, after, post'', atRemoval, _, _, removalCaller, _,
    _, _, removalTarget, _, _, _, _, _, removalPacket, removalStart, receipt⟩ := opensRemoval
  have unlockMember := mem_calls_of_at atUnlock
  have callbackMember := mem_calls_of_at atCallback
  obtain ⟨singleUnlock, _, _, unlockSuccess, callbacks⟩ := CallsAre.single_at recorded unlockMember
  obtain ⟨singleCallback, _, callbackSuccess, ⟨running, raw, run, context, contents⟩, callbackCalls⟩ :=
    CallsAre.single_at callbacks callbackMember
  have unlockOurs : Lp.Ours unlock.message.context := .inl ⟨unlockTarget, unlockCode⟩
  have callbackPosm : Lp.RunsPosm callback.message.context := ⟨callbackTarget, callbackCode⟩
  classical
  have selection (selector : Nat) (different : (0x48c89491 : Nat) ≠ selector) :
      ((contractCalls [root.kept]).filter (fun c => decide (ByPosmToManager selector c.call))) =
        committedBy selector (tried run) := by
    have unlockSkip : ¬ ByPosmToManager selector unlock := by
      intro role
      have sel := role.2.2
      rw [unlockPacket, unlock_selector] at sel
      exact different sel
    have callbackSkip : ¬ ByPosmToManager selector callback := fun role =>
      (by decide +kernel : Posm.addr ≠ manager) (callbackTarget.symm.trans role.2.1)
    rw [selected_kept_of_posm selector root posm, committedBy_of_single selector singleUnlock unlockOurs unlockSuccess unlockSkip,
      committedBy_of_single selector singleCallback (.inr callbackPosm) callbackSuccess callbackSkip, contents]
  have removalRole : ByPosmToManager selModifyLiquidity made :=
    ⟨⟨_, removalCaller, callbackPosm⟩, removalTarget,
      (congrArg calldataSelector removalPacket).trans (removal_selector W t x)⟩
  refine ⟨⟨callback, nested, toUnlock⟩, ⟨made, inside, after⟩, running, raw, run, contents.symm,
    context ▸ callbackPosm, contents ▸ callbackCalls, selection selTake (by decide +kernel),
    selection selModifyLiquidity (by decide +kernel), ?_, contents ▸ mem_calls_of_at atRemoval,
    removalRole, removalStart, receipt⟩
  · intro item mem
    rw [← contents] at mem
    have inUnlock : item ∈ ownCalls unlocked :=
      payment_in_parent (pre := pre' ++ [.step site'])
        (by simpa only [List.append_assoc, List.singleton_append] using atCallback) (.inr callbackPosm) mem
    exact payment_in_parent (pre := pre ++ [.step site])
      (by simpa only [List.append_assoc, List.singleton_append] using atUnlock) unlockOurs inUnlock

/-- Recover the callback call list and the matching reached removal in the successful request. -/
theorem withdrawalRequest_encloses_callback {root : CallMade} {W : World} {t : U256} {x min0 min1 : Nat}
    {recipient : Address} {Then : Call → List Item → Prop}
    (posm : Lp.RunsPosm root.call.message.context)
    (recorded : Lp.WithdrawalCalls W root.call.message.context t x min0 min1 recipient (calls root.inside))
    (opens : Lp.RemovalOpensThen W root.call.message.context t x min0 min1 (Lp.currency W t 0)
      (Lp.currency W t 1) recipient Then root.inside) :
    ∃ (callback removal : CallMade) (running : Frame.Running) (raw : Except Fault Frame.Exit),
      ∃ run : Frame.Run running (.exit raw),
        tried run = callback.inside ∧ Lp.RunsPosm running.context ∧
        Lp.WithdrawalCallbackCalls W root.call.message.context.caller t x min0 min1 recipient (calls (tried run)) ∧
        takesIn root.kept = committedTakes (tried run) ∧
        (∀ item ∈ ownCalls (tried run), item ∈ ownCalls root.inside) ∧
        Item.call removal.call removal.inside removal.after ∈ calls (tried run) ∧
        ByPosmToManager selModifyLiquidity removal.call ∧
        removal.call.start = Lp.callbackWorld W root.call.message.context.caller ∧
        Then removal.call removal.inside := by
  obtain ⟨callback, removal, running, raw, run, inside, who, rows, takes, _, scope, found, role, start, receipt⟩ :=
    withdrawalRequest_encloses_callbackWith posm recorded opens
  exact ⟨callback, removal, running, raw, run, inside, who, rows, takes, scope, found, role, start, receipt⟩

/-- The call-based projection and the transaction projection read the same committed request
when the transaction succeeded. -/
theorem withdrawal_ownCall_kept_eq_executionDid (execution : TopLevel.Execution)
    (success : succeeded execution.settled = true) :
    (ownCall execution).made.kept = executionDid execution := by
  have committed : Frame.settlementCommits execution.frame execution.outcome = true := by
    change (match execution.settled with
      | .ok (.success ..) => true
      | _ => false) = true
    exact success
  have finished := Frame.finished_of_settlementCommits committed
  have kept := keeping_never_tried execution.run (fun _ h => by cases h; exact finished)
  simp only [ownCall, topCall, CallMade.kept, executionDid, kept, success, ↓reduceIte]

end Blanc.V4.Headline
