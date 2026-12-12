import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinTx
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinSubscribed

/-!
# The withdrawal join, for a call

`withdrawal_join_of_execution_books` (`WithdrawalJoinTx.lean`) is the join for a transaction's own
call. `withdrawal_join_of_call_frame` is the same join for any call `root` whose code ran a frame
`f` from its first instruction, as the call statement (`v4_withdraws_in_call_headline`) needs it:
the call's result and what it tried are the frame's (`Lp.ReturnsBack`, which a spawned child gives
by `Lp.returnsBack_of_spawn` and a transaction's own call by `Lp.returnsBack_of_execution`), the
minima and the token limits are read off what the call tried (`MinimaMet`, `BelowLimit` at
`root.attempt`), and T3 comes from the position the same across the outside calls of what the call
tried (`outsideKept`), as `v4_withdrawn_of_sendsAt` gets it.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback (modifyChild NegativeModifyCallbackReceipt)

/-- **A call whose code ran a spawned child returns where the child's run does**
(`Lp.ReturnsBack`): the call's message and result are the child's, settled, and what it tried is
what the child's run tried; a run of the child that finishes with the position manager's lock
clear and the manager locked is the child's own run. -/
theorem Lp.returnsBack_of_spawn {f : Frame} {made : CallMade} {G : Frame.Run.Node}
    {s : Frame.State} (result : made.call.result = G.exit >>= settle f)
    (inside : made.inside = tried G.run) (start : G.start = ⟨0, f.message.context, s⟩)
    (kind : f.message.kind = .call) (hrec : f.message.context.recipient = Posm.addr) :
    Lp.ReturnsBack made f.message.context s := by
  intro out run cleared locked
  rcases G with ⟨st, ex, grun⟩
  dsimp only at start result inside
  subst start
  cases Frame.Run.exit_unique grun run
  have settled := MessageExecution.settle_ok_call f [] out kind
  refine ⟨⟨⟨_, _, _, _, _, result.trans settled⟩, locked, Lp.noRequest_of_lockWord hrec cleared⟩, ?_⟩
  rw [inside, Subsingleton.elim grun run]

/-- **The withdrawal join for a call whose code ran a frame**, on the books route, for every amount
up to the position's liquidity, the position holding liquidity, with no subscriber, in the world
`s.world` the frame starts in: `withdrawal_join_of_frame_books_any` with the walk's start shape
read off the frame's entry, the minima and the token limits read off `MinimaMet` and `BelowLimit`
at the removal the request opens in what the call tried (`Lp.withdrawalUntil_tried_opensThen`), and
T3 from `outsideKept` (`withdrawal_payout_samePosition_any`, `withdrawalEndpoints_of_samePosition`,
`Lp.ticksLive_of_relOn`). -/
theorem withdrawal_join_of_call_frame {f : Frame} {s : Frame.State} {root : CallMade}
    {books : RuleBooks} {held : Holding} {ask : Ask} {S : List Bytes}
    {Gh : Proof.Ghost} {K K0 g0 d0 gas depth : Nat} {rword : Address} (deadline : Nat)
    (message : root.call.message = f.message) (back : Lp.ReturnsBack root f.message.context s)
    (inside : root.inside = tried (Frame.Run.canonical ⟨0, f.message.context, s⟩))
    (entered : (⟨0, f.message.context, s⟩ : Frame.Running).Entered)
    (hcode : f.message.context.code = Posm.code) (hfork : f.message.context.block.fork ∈ managerForks)
    (hcd : f.message.context.calldata =
      Lp.withdrawalWith s.world held.t ask.amount deadline ask.min0.val ask.min1.val rword)
    (hlive : f.message.context.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : f.message.context.isStatic = false)
    (hdepth : 4 + max d0 depth ≤ f.message.context.depthLeft)
    (hrec : f.message.context.recipient = Posm.addr)
    (hlock : Lp.NoRequest s.world) (hlocked : Locked s.world)
    (hmgr : s.world.state.getCode manager = managerCode)
    (hposm : s.world.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner s.world f.message.context.caller held.t)
    (holds : 0 < Lp.liquidity s.world held.t)
    (hpart : ask.amount ≤ Lp.liquidity s.world held.t)
    (unsubscribed : Lp.hasSubscriber s.world held.t = false)
    (quiet : Lp.NoRemovalHook (Lp.poolKey s.world held.t))
    (hwarm : Posm.addr ∈ s.accessedAddresses)
    (minimaMet : MinimaMet held ask root.attempt)
    {M T0 : Nat} (within : Lp.ModifyWithin s.world f.message.context.caller held.t ask.amount M)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey s.world held.t).currency0 T0 g0 gas) ≤
      s.machine.gasLeft)
    (related : Proof.RelOn S s.world Gh)
    (positionListed : ∀ pre ∈ (Lp.position s.world held.t).readPre, pre ∈ S)
    (owed : books.forCurrency1.token.balance s.world manager < 2 ^ 127 →
      (held.pool.currency0 ≠ 0 → books.forCurrency0.token.balance s.world manager < 2 ^ 127) →
      ∀ i : Fin 2, Lp.owed s.world held.t ask.amount i < 2 ^ 127)
    (below1 : BelowLimit books.forCurrency1 root.attempt)
    (below0 : held.pool.currency0 ≠ 0 → BelowLimit books.forCurrency0 root.attempt)
    (facts : LockFactsOn S s.world) (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre Posm.addr (Lp.poolKey s.world held.t).currency0 ∈ S)
    (tracked1 : deltaPre Posm.addr (Lp.poolKey s.world held.t).currency1 ∈ S)
    (lowerBitmap : bitmapPre (Lp.poolKey s.world held.t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position s.world held.t).lo.val)
        (PoolManager.intW (Lp.poolKey s.world held.t).tickSpacing.val)).toInt ∈ S)
    (upperBitmap : bitmapPre (Lp.poolKey s.world held.t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position s.world held.t).hi.val)
        (PoolManager.intW (Lp.poolKey s.world held.t).tickSpacing.val)).toInt ∈ S)
    (seedsApart : Proof.PreApart (S ++
      [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr] ++
        constantPres))
    (layout : ∀ b ∈ books.forCurrency1.token.reads ++ books.forCurrency1.allowanceReads,
      manager ≠ b ∧ (Lp.callbackWorld s.world f.message.context.caller).state.Protected b)
    (covered : TokenState (S ++
      [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr])
      books.forCurrency1.token 0 (Lp.callbackWorld s.world f.message.context.caller) K)
    (zero : ∀ s', books.forCurrency1.allowance (Lp.callbackWorld s.world f.message.context.caller)
      manager s' = 0)
    (code : ((Lp.callbackWorld s.world f.message.context.caller).state.get
      books.forCurrency1.token.addr).code.size ≠ 0)
    (firstAt : Lp.FirstAt held.pool.currency0 books.forCurrency0
      (S ++ [deltaPre Posm.addr held.pool.currency0,
        deltaPre Posm.addr books.forCurrency1.token.addr]) 0 K0
      (Lp.callbackWorld s.world f.message.context.caller))
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (pool : Lp.poolKey s.world held.t = held.pool)
    (paid : Lp.RecipientResolves (· = f.message.context.caller) rword ask.recipient)
    (apart : books.forCurrency1.token.addr ≠ manager ∧ books.forCurrency1.token.addr ≠ Posm.addr)
    (firstPays : Lp.FirstPaysOut held.pool.currency0 books.forCurrency0 books.forCurrency1
      ask.recipient g0 d0 root.attempt)
    (pays : TokenPaysOut books.forCurrency1 ask.recipient gas depth root.attempt)
    (rules : KeepsRulesInside books.forCurrency1 root.attempt)
    (payments : ∀ callback state site access after,
      Lp.NegativeRemovalSite s.world f.message.context s.machine.gasLeft held.t ask.amount
        ask.min0.val ask.min1.val rword callback state site access →
      Lp.ActualCallback ⟨0, f.message.context, s⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld s.world f.message.context.caller) site.state
          (Lp.valsWith s.world f.message.context.caller held.t ask.amount ask.min0.val ask.min1.val)
          site.state.machine.gasLeft access)
        delta fees after charge) →
      Lp.RemovalPaymentSiteAt T0 root s.world f.message.context.caller held.t ask.amount
        ask.min0.val ask.min1.val ask.recipient books.forCurrency0 books.forCurrency1 S site
        access after)
    (outsideKept : ∀ c ∈ callsAmong (ownCalls [root.attempt]), ¬ Lp.Ours c.call.message.context →
      SamePosition held.t c.call.start c.after) :
    WithdrawnIn books held ask root.call.result root.kept ∧
      ∃ out, Nonempty (Frame.Run ⟨0, f.message.context, s⟩ (.exit (.ok (.finished [] out)))) := by
  have hfresh : Sh s.world s [] Memory.empty s.machine.gasLeft 0 :=
    ⟨entered.stack, entered.memory, (Nat.sub_zero _).symm, Nat.zero_le _, rfl⟩
  have hG : s.machine.gasLeft + 351900 < 2 ^ 256 := by
    have := entered.gasLeft_lt
    dsimp only at this
    omega
  have hg : 32744 ≤ s.machine.gasLeft := by
    have floor := (within.floor_bounds hgas).1
    omega
  -- The removal the request opens in what the call tried.
  have opens := (Lp.withdrawalUntil_tried_opensThen (min0 := ask.min0.val) (min1 := ask.min1.val)
    (fun _ _ => True) s.world held.t ask.amount rword deadline hcode hfork hcd hlive hdl hstatic
    (by omega) hrec hlock hlocked hmgr hposm hside hpart hfresh hwarm hg (by omega)
    (by intros; trivial) (Frame.Run.canonical _)).opens
  have ours : Lp.Ours root.call.message.context := by
    rw [message]
    exact .inr ⟨hrec, hcode⟩
  have attemptEq : root.attempt = .call root.call
      (keeping Lp.Ours (tried (Frame.Run.canonical ⟨0, f.message.context, s⟩))) root.after := by
    rw [CallMade.attempt, inside]
  obtain ⟨removal, mem, startAt⟩ := Lp.removal_mem_liquidityCallsIn ours opens
  rw [← attemptEq] at mem
  have minima := minima_of_minimaMet minimaMet mem startAt
  have owedFits := owed (Lp.balance_lt_of_belowLimit ours opens (attemptEq ▸ below1))
    fun token0 => Lp.balance_lt_of_belowLimit ours opens (attemptEq ▸ below0 token0)
  refine And.imp (fun h => h.1) id (withdrawal_join_of_frame_books_any deadline message back hcode hfork hcd hlive hdl hstatic
    hdepth hrec hlock hlocked hmgr hposm hside holds hpart unsubscribed quiet minima hfresh hwarm hG within
    hgas related positionListed owedFits facts preApart tracked0 tracked1 lowerBitmap upperBitmap
    seedsApart layout covered zero code firstAt token pool paid apart firstPays pays rules payments ?_)
  intro removal w' only startAt' removed kept relatedAfter returns
  have payout := withdrawal_payout_samePosition_any deadline message back hcode hfork hcd hlive hdl
    hstatic hdepth hrec hlock hlocked hmgr hposm hside holds hpart unsubscribed quiet minima hfresh hwarm hG
    within hgas related positionListed owedFits facts preApart tracked0 tracked1 lowerBitmap
    upperBitmap seedsApart layout covered zero code firstAt token pool paid apart firstPays pays rules
    payments outsideKept removal w' only returns
  have callerEq : root.call.message.context.caller = f.message.context.caller := by rw [message]
  rw [callerEq] at startAt'
  obtain ⟨_, relatedAfter⟩ := relatedAfter
  refine withdrawalEndpoints_of_samePosition removed
    (by rw [startAt', Lp.hasSubscriber_callbackWorld]; exact unsubscribed) kept payout
    (Lp.ticksLive_of_relOn removed relatedAfter ?_)
  rw [startAt']
  exact fun pre listed => List.mem_append_left _ (positionListed pre listed)

end Blanc.V4.Headline
