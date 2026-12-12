import Blanc.Lift.CallKeepWorld
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallbackReceipts
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCommittedRemoval
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRequestEnvelope

/-! # The LP payment in the successful withdrawal request -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback (TakeCall)

/-- The callback resumed after the removal and queried both deltas. Its call item therefore
records the same world as the successful liquidity removal returned. -/
theorem withdrawalCallback_removal_after {min0 min1 : Nat} {r : Frame.Running} {e : Frame.Run.End} (run : Frame.Run r e)
    {W : World} {a recipient : Address} {t : U256} {x : Nat} {removal : CallMade}
    {output : Bytes} {gas : Nat} {meter : StateGasMeter} {world : World} {sub : Substate} {trail : Trail}
    (posm : Lp.RunsPosm r.context)
    (recorded : Lp.WithdrawalCallbackCalls W a t x min0 min1 recipient (calls (tried run)))
    (found : Item.call removal.call removal.inside removal.after ∈ calls (tried run))
    (role : ByPosmToManager selModifyLiquidity removal.call)
    (success : removal.call.result = .ok (.success output gas meter world sub trail)) :
    removal.after = world := by
  have saved := recorded
  obtain ⟨site, access, after, middle, delta, fees, _, rows⟩ := saved
  generalize shape : calls (tried run) = items at rows
  cases items with
  | nil => exact rows.elim
  | cons item tail =>
    cases item with
    | step => exact rows.elim
    | call c inner resumed =>
      have head : Item.call c inner resumed ∈ calls (tried run) := by rw [shape]; exact List.mem_cons_self
      have atManager := rows.1.1.2.1
      have headRole : ByPosmToManager selModifyLiquidity c := by
        refine ⟨⟨r.context, caller_of_mem_calls_tried run head, posm⟩, ?_, ?_⟩
        · rw [atManager]; exact managerWord_toAddress
        · rw [atManager]
          change calldataSelector (PositionManager.GasCallback.modifyCalldata _) = selModifyLiquidity
          simp only [PositionManager.GasCallback.modifyCalldata, List.append_assoc,
            calldataSelector_append_four (by rfl : ([0x5a, 0x6b, 0xcf, 0xda] : Bytes).length = 4)]
          decide +kernel
      have same : removal = ⟨c, inner, resumed⟩ := withdrawalCallback_removal_unique recorded found head role headRole
      rw [same] at success ⊢
      cases tail with
      | nil => exact rows.2.elim
      | cons next tail => exact first_success_world run shape success

/-- **The first take's checkpoint holds where the removal resumes the callback**: the rows'
`firstOK` is recorded at the world the removal returned in, which is where the callback's item
for it resumed. -/
theorem withdrawalCallback_firstOK_after {firstOK middleOK : World → Prop} {min0 min1 : Nat}
    {r : Frame.Running} {e : Frame.Run.End} (run : Frame.Run r e)
    {W : World} {a recipient : Address} {t : U256} {x : Nat} {removal : CallMade}
    (posm : Lp.RunsPosm r.context)
    (recorded : Lp.WithdrawalCallbackCallsWith firstOK middleOK W a t x min0 min1 recipient
      (calls (tried run)))
    (found : Item.call removal.call removal.inside removal.after ∈ calls (tried run))
    (role : ByPosmToManager selModifyLiquidity removal.call) :
    firstOK removal.after := by
  have saved := recorded
  obtain ⟨site, access, after, middle, delta, fees, firstChecked, _, _, rows⟩ := saved
  generalize shape : calls (tried run) = items at rows
  cases items with
  | nil => exact rows.elim
  | cons item tail =>
    cases item with
    | step => exact rows.elim
    | call c inner resumed =>
      have head : Item.call c inner resumed ∈ calls (tried run) := by rw [shape]; exact List.mem_cons_self
      have atManager := rows.1.1.2.1
      have headRole : ByPosmToManager selModifyLiquidity c := by
        refine ⟨⟨r.context, caller_of_mem_calls_tried run head, posm⟩, ?_, ?_⟩
        · rw [atManager]; exact managerWord_toAddress
        · rw [atManager]
          change calldataSelector (PositionManager.GasCallback.modifyCalldata _) = selModifyLiquidity
          simp only [PositionManager.GasCallback.modifyCalldata, List.append_assoc,
            calldataSelector_append_four (by rfl : ([0x5a, 0x6b, 0xcf, 0xda] : Bytes).length = 4)]
          decide +kernel
      have same : removal = ⟨c, inner, resumed⟩ :=
        withdrawalCallback_removal_unique recorded.forget found head role headRole
      obtain ⟨_, _, _, g, meter, sub, trail, result⟩ := rows.1
      subst same
      rw [withdrawalCallback_removal_after run posm recorded.forget found role result]
      exact firstChecked

/-- The callback's singleton committed removal returned a two-word reply in some world, and
the callback's recorded call item for it resumed in exactly that world. -/
theorem withdrawalCallback_committedRemoval_after {min0 min1 : Nat} {r : Frame.Running} {e : Frame.Run.End}
    (run : Frame.Run r e) {W : World} {a rword recipient token : Address} {t : U256} {x : Nat}
    (posm : Lp.RunsPosm r.context)
    (paid : Lp.RecipientResolves (Lp.LockedForRemovals (calls (tried run))) rword recipient)
    (native : Lp.currency W t 0 = 0) (currency : Lp.currency W t 1 = token) (erc20 : token ≠ 0)
    (apart : token ≠ manager ∧ token ≠ Posm.addr)
    (recorded : Lp.WithdrawalCallbackCalls W a t x min0 min1 rword (calls (tried run))) :
    ∃ (removal : CallMade) (after : World) (delta fees : U256),
      committedBy selModifyLiquidity (tried run) = [removal] ∧
      Item.call removal.call removal.inside removal.after ∈ calls (tried run) ∧
      (∃ g meter sub trail, removal.call.result =
        .ok (.success (delta.toBytes ++ fees.toBytes) g meter after sub trail)) ∧
      removal.after = after := by
  obtain ⟨removal, after, _, delta, fees, present, _, role, ⟨g, meter, sub, trail, result⟩, _⟩ :=
    withdrawalCallback_removalAndTakes run posm paid native currency erc20 apart recorded
  exact ⟨removal, after, delta, fees,
    withdrawalCallback_committedRemoval run paid native currency (fun h => (h rfl).elim) erc20 apart recorded
      present role,
    present, ⟨g, meter, sub, trail, result⟩,
    withdrawalCallback_removal_after run posm recorded present role result⟩

/-- **The lock holds the request's sender at its removals**: if the request's word resolves to
`recipient` with the sender `a` named as the lock holder, the position manager protected at `W`,
and every removal among `items` is `actual`, which starts in the callback's world, then the lock
holds `recipient` where each removal starts. -/
theorem Lp.lockedForRemovals_of_unique {items : List Item} {W : World} {a rword recipient : Address}
    {actual : CallMade}
    (paid : Lp.RecipientResolves (fun r => r = a ∧ W.state.Protected Posm.addr) rword recipient)
    (unique : ∀ c : CallMade, Item.call c.call c.inside c.after ∈ items →
      ByPosmToManager selModifyLiquidity c.call → c = actual)
    (start : actual.call.start = Lp.callbackWorld W a) :
    Lp.RecipientResolves (Lp.LockedForRemovals items) rword recipient := by
  refine paid.mono fun ⟨sender, prot⟩ c seen sel => ?_
  rw [unique c seen sel, start, sender]
  refine ⟨?_, by rw [Lp.callbackWorld_state]; exact prot⟩
  unfold Lp.callbackWorld Lp.unlockedWorld tstoreWorld
  dsimp only
  rw [TransientStorage.getD_setStorageValue_ne _ (by decide +kernel : manager ≠ Posm.addr)]
  exact getD_setStorageValue_self _ _ _ _

/-- The two positive payments of a request, omitting either zero lane, are read at the removal
reached in that very request. The reserves and open counts come from the funded callback, and
each token payment's gas and depth from the grant its take records. Currency 0 is ether or the
token of `books.forCurrency0` (`Lp.FirstPaysOut`). -/
theorem withdrawalRequest_paidAsOwedAt {min0 min1 : Nat} {W : World} {root : CallMade} {books : RuleBooks}
    {held : Holding} {ask : Ask} {seeds : List Bytes} {U U0 : Int} {K K0 g0 d0 gas depth : Nat} {rword : Address}
    (posm : Lp.RunsPosm root.call.message.context)
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (pool : Lp.poolKey W held.t = held.pool)
    (paid : Lp.RecipientResolves
      (fun r => r = root.call.message.context.caller ∧ W.state.Protected Posm.addr) rword ask.recipient)
    (apart : books.forCurrency1.token.addr ≠ manager ∧ books.forCurrency1.token.addr ≠ Posm.addr)
    (recorded : Lp.WithdrawalEnvelopeCalls root.call.message.context
      (Lp.WithdrawalFundedCalls
        (Lp.FirstOK held.pool.currency0 books.forCurrency0 books.forCurrency1 seeds U0 K0 Posm.addr)
        (fun w => TokenState seeds books.forCurrency1.token U w K ∧ deltaCount w ≤ 1) g0 d0 gas depth
        W root.call.message.context.caller held.t ask.amount min0 min1 rword)
      (calls root.inside))
    (opens : Lp.RemovalOpensThen W root.call.message.context held.t ask.amount min0 min1
      (Lp.currency W held.t 0) (Lp.currency W held.t 1) rword
      (fun c _ => Lp.RemovalExact W held.t ask.amount c) root.inside)
    (pending : 0 ≤ U) (member : deltaPre Posm.addr books.forCurrency1.token.addr ∈ seeds)
    (pays : TokenPaysOut books.forCurrency1 ask.recipient gas depth root.attempt)
    (pending0 : 0 ≤ U0) (member0 : deltaPre Posm.addr held.pool.currency0 ∈ seeds)
    (firstPays : held.pool.currency0 ≠ 0 → Lp.FirstPaysOut held.pool.currency0 books.forCurrency0 books.forCurrency1 ask.recipient g0 d0
      root.attempt) :
    ∃ (removal : CallMade) (after : World) (delta fees : U256),
      Item.call removal.call removal.inside removal.after ∈ ownCalls root.inside ∧
      liquidityCallsIn root.kept = [removal] ∧ ByPosmToManager selModifyLiquidity removal.call ∧
      removal.call.start = Lp.callbackWorld W root.call.message.context.caller ∧
      (∃ g meter sub trail, removal.call.result =
        .ok (.success (delta.toBytes ++ fees.toBytes) g meter after sub trail)) ∧
      removal.after = after ∧ Lp.RemovedExactly removal.call.start held.t ask.amount after ∧
      PaidAsOwedAt books held ask removal.call.start root.kept ∧
      (∃ (running : Frame.Running) (raw : Except Fault Frame.Exit) (run : Frame.Run running (.exit raw)),
        Lp.RunsPosm running.context ∧
        Lp.WithdrawalCallbackCalls W root.call.message.context.caller held.t ask.amount min0 min1 rword
          (calls (tried run)) ∧
        Item.call removal.call removal.inside removal.after ∈ calls (tried run)) ∧
      ∃ G, Proof.RelOn seeds removal.after G := by
  obtain ⟨callback, actual, running, raw, run, _, who, rows, enclosed, modifies, scope, found, role, start, exactRemoval⟩ :=
    withdrawalRequest_encloses_callbackWith posm recorded opens
  have unique (c : CallMade) (seen : Item.call c.call c.inside c.after ∈ calls (tried run))
      (sel : ByPosmToManager selModifyLiquidity c.call) : c = actual :=
    withdrawalCallback_removal_unique rows.forgetFloors.forget seen found sel role
  have exactAt (c : CallMade) (seen : Item.call c.call c.inside c.after ∈ calls (tried run))
      (sel : ByPosmToManager selModifyLiquidity c.call) :
      Lp.RemovalExact W held.t ask.amount c.call ∧ W.state = c.call.start.state := by
    cases unique c seen sel
    exact ⟨exactRemoval, by rw [start, Lp.callbackWorld_state]⟩
  have locked : Lp.RecipientResolves (Lp.LockedForRemovals (calls (tried run))) rword ask.recipient :=
    Lp.lockedForRemovals_of_unique paid unique start
  obtain ⟨removal, after, delta, fees, seen, sel, reply, removed, owed⟩ :=
    withdrawalCallback_paidAsOwedAt_of_funded run who token pool locked apart rows enclosed
      scope exactAt pending member (.inr posm) pays pending0 member0 firstPays
  have rawMember := (CallView.call_mem_calls _).mp seen
  obtain ⟨g, meter, sub, trail, result⟩ := reply
  have resumed := withdrawalCallback_removal_after run who rows.forgetFloors.forget seen sel result
  have c0 : Lp.currency W held.t 0 = held.pool.currency0 := by
    change (Lp.poolKey W held.t).currency0 = _; rw [pool]
  have c1 : Lp.currency W held.t 1 = books.forCurrency1.token.addr := by
    change (Lp.poolKey W held.t).currency1 = _; rw [pool, token]
  have only := modifies.trans (withdrawalCallback_committedRemoval run locked c0 c1
    (Lp.FirstPaysOut.apart firstPays root.call.message.context) books.forCurrency1.token.addr_ne_zero apart
    rows.forgetFloors.forget seen sel)
  exact ⟨removal, after, delta, fees, scope _ (mem_ownCalls_of_immediate rawMember), only, sel,
    (congrArg (fun c : CallMade => c.call.start) (unique removal seen sel)).trans start, ⟨g, meter, sub, trail, result⟩, resumed, removed, owed,
    ⟨running, raw, run, who, rows.forgetFloors.forget, seen⟩,
    (withdrawalCallback_firstOK_after run who rows.forgetFloors seen sel).2.2⟩

end Blanc.V4.Headline
