import Blanc.Lift.CallKeepWorld
import Blanc.Uniswap.V4.Proof.WithdrawalCallbackReceipts
import Blanc.Uniswap.V4.Proof.WithdrawalCommittedRemoval
import Blanc.Uniswap.V4.Proof.WithdrawalRequestEnvelope

/-! # The LP payment in the successful withdrawal request -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback (TakeCall)

/-- The callback resumed after the removal and queried both deltas. Its call item therefore
records the same world as the successful liquidity removal returned. -/
theorem withdrawalCallback_removal_after {r : Frame.Running} {e : Frame.Run.End} (run : Frame.Run r e)
    {W : World} {a recipient : Address} {t : U256} {x : Nat} {removal : CallMade}
    {output : Bytes} {gas : Nat} {meter : StateGasMeter} {world : World} {sub : Substate} {trail : Trail}
    (posm : Lp.RunsPosm r.context)
    (recorded : Lp.WithdrawalCallbackCalls W a t x recipient (calls (tried run)))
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

/-- The callback's singleton committed removal returned a two-word reply in some world, and
the callback's recorded call item for it resumed in exactly that world. -/
theorem withdrawalCallback_committedRemoval_after {r : Frame.Running} {e : Frame.Run.End}
    (run : Frame.Run r e) {W : World} {a recipient token : Address} {t : U256} {x : Nat}
    (posm : Lp.RunsPosm r.context) (admitted : Lp.Admits recipient)
    (native : Lp.currency W t 0 = 0) (currency : Lp.currency W t 1 = token) (erc20 : token ≠ 0)
    (apart : token ≠ manager ∧ token ≠ Posm.addr)
    (recorded : Lp.WithdrawalCallbackCalls W a t x recipient (calls (tried run))) :
    ∃ (removal : CallMade) (after : World) (delta fees : U256),
      committedBy selModifyLiquidity (tried run) = [removal] ∧
      Item.call removal.call removal.inside removal.after ∈ calls (tried run) ∧
      (∃ g meter sub trail, removal.call.result =
        .ok (.success (delta.toBytes ++ fees.toBytes) g meter after sub trail)) ∧
      removal.after = after := by
  obtain ⟨removal, after, _, delta, fees, present, _, role, ⟨g, meter, sub, trail, result⟩, _⟩ :=
    withdrawalCallback_removalAndTakes run posm admitted native currency erc20 apart recorded
  exact ⟨removal, after, delta, fees,
    withdrawalCallback_committedRemoval run admitted native currency erc20 apart recorded present role,
    present, ⟨g, meter, sub, trail, result⟩,
    withdrawalCallback_removal_after run posm recorded present role result⟩

/-- The two positive payments of a request, omitting either zero lane, are read at the removal
reached in that very request. Its reserve and open count come from the funded callback. -/
theorem withdrawalRequest_paidAsOwedAt {W : World} {root : CallMade} {books : RuleBooks}
    {held : Holding} {ask : Ask} {seeds : List Bytes} {U : Int} {K gas depth : Nat}
    (posm : Lp.RunsPosm root.call.message.context)
    (native : held.pool.currency0 = 0) (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (pool : Lp.poolKey W held.t = held.pool) (admitted : Lp.Admits ask.recipient)
    (apart : books.forCurrency1.token.addr ≠ manager ∧ books.forCurrency1.token.addr ≠ Posm.addr)
    (recorded : Lp.WithdrawalEnvelopeCalls root.call.message.context
      (Lp.WithdrawalCallbackCallsWith (fun w => TokenState seeds books.forCurrency1.token U w K ∧
        deltaCount w ≤ 1) W root.call.message.context.caller held.t ask.amount ask.recipient)
      (calls root.inside))
    (opens : Lp.RemovalOpensThen W root.call.message.context held.t ask.amount
      (Lp.currency W held.t 0) (Lp.currency W held.t 1) ask.recipient
      (fun c _ => Lp.RemovalExact W held.t ask.amount c) root.inside)
    (pending : 0 ≤ U) (member : deltaPre Posm.addr books.forCurrency1.token.addr ∈ seeds)
    (pays : TokenPaysOut books.forCurrency1 ask.recipient gas depth root.attempt)
    (floors : ∀ (ctx : CallContext) (arm : CallMade) (amount : U256),
      Item.call arm.call arm.inside arm.after ∈ ownCalls root.inside → Lp.RunsPosm ctx → amount ≠ 0 →
      TakeCall ctx books.forCurrency1.token.addr.toU256 ask.recipient.toU256 amount arm.call.start
        arm.call arm.inside → ∀ made inside after, Item.call made inside after ∈ arm.inside →
        gas ≤ made.message.gas ∧ depth ≤ made.message.context.depthLeft) :
    ∃ (removal : CallMade) (after : World) (delta fees : U256),
      Item.call removal.call removal.inside removal.after ∈ ownCalls root.inside ∧
      liquidityCallsIn root.kept = [removal] ∧ ByPosmToManager selModifyLiquidity removal.call ∧
      removal.call.start = Lp.callbackWorld W root.call.message.context.caller ∧
      (∃ g meter sub trail, removal.call.result =
        .ok (.success (delta.toBytes ++ fees.toBytes) g meter after sub trail)) ∧
      removal.after = after ∧ Lp.RemovedExactly removal.call.start held.t ask.amount after ∧
      PaidAsOwedAt books held ask removal.call.start root.kept := by
  obtain ⟨callback, actual, running, raw, run, _, who, rows, enclosed, modifies, scope, found, role, start, exactRemoval⟩ :=
    withdrawalRequest_encloses_callbackWith posm recorded opens
  have unique (c : CallMade) (seen : Item.call c.call c.inside c.after ∈ calls (tried run))
      (sel : ByPosmToManager selModifyLiquidity c.call) : c = actual :=
    withdrawalCallback_removal_unique rows.forget seen found sel role
  have exactAt (c : CallMade) (seen : Item.call c.call c.inside c.after ∈ calls (tried run))
      (sel : ByPosmToManager selModifyLiquidity c.call) :
      Lp.RemovalExact W held.t ask.amount c.call ∧ W.state = c.call.start.state := by
    cases unique c seen sel
    exact ⟨exactRemoval, by rw [start, Lp.callbackWorld_state]⟩
  obtain ⟨removal, after, delta, fees, seen, sel, reply, removed, paid⟩ :=
    withdrawalCallback_paidAsOwedAt_of_funded run who native token pool admitted apart rows enclosed
      scope exactAt pending member (.inr posm) pays
      (fun arm amount atArm live take =>
        floors _ arm amount (scope _ (mem_ownCalls_of_immediate atArm)) who live take)
  have rawMember := (CallView.call_mem_calls _).mp seen
  obtain ⟨g, meter, sub, trail, result⟩ := reply
  have resumed := withdrawalCallback_removal_after run who rows.forget seen sel result
  have c0 : Lp.currency W held.t 0 = 0 := by change (Lp.poolKey W held.t).currency0 = _; rw [pool, native]
  have c1 : Lp.currency W held.t 1 = books.forCurrency1.token.addr := by
    change (Lp.poolKey W held.t).currency1 = _; rw [pool, token]
  have only := modifies.trans (withdrawalCallback_committedRemoval run admitted c0 c1
    books.forCurrency1.token.addr_ne_zero apart rows.forget seen sel)
  exact ⟨removal, after, delta, fees, scope _ (mem_ownCalls_of_immediate rawMember), only, sel,
    (congrArg (fun c : CallMade => c.call.start) (unique removal seen sel)).trans start, ⟨g, meter, sub, trail, result⟩, resumed, removed, paid⟩

end Blanc.V4.Headline
