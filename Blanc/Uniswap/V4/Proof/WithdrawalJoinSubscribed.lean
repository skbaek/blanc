import Blanc.Uniswap.V4.Proof.WithdrawalSubscribedWorld
import Blanc.Uniswap.V4.Proof.WithdrawalSubscribedLeg
import Blanc.Uniswap.V4.Proof.WithdrawalSubscribedRequest
import Blanc.Uniswap.V4.Proof.WithdrawalJoinTx

/-!
# A subscribed position's withdrawal is withdrawn

The subscribed request is `multicall([unsubscribe(t), removal])` (`Lp.subscribed_run`). Its second
leg, the removal request, starts in the world `W1` the first leg leaves, at one level less of depth.
This module runs the join of the unsubscribed case (`withdrawal_join_of_frame_books_any`) on that
leg:

* `withdrawal_run_of_frame_books_any`: the request's frame, from the join's premises, has a run that
  finishes (no `ReturnsBack`, no endpoints): the leg's run, handed to the bundle's walk.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback (modifyChild NegativeModifyCallbackReceipt)

/-- **The request's frame finishes, from the join's premises**, for any amount up to the position's
liquidity, the position holding liquidity: the premises of `withdrawal_join_of_frame_books_any`
but the call's return (`back`) and the endpoints, read at the frame's context `ctx`, with `root`
any call of the two contracts the conduct premises are read in. The run is
`Lp.withdrawalUntil_negative_fundedExactOfBooks`'s for a positive amount and
`Lp.withdrawalUntil_zero_fundedExactOfBooks`'s for `0`. -/
theorem withdrawal_run_of_frame_books_any {min0 min1 : Nat} {ctx : CallContext} {root : CallMade}
    {s : Frame.State} {G : Nat} {W : World} {books : RuleBooks} {held : Holding} {ask : Ask}
    {S seeds : List Bytes} {Gh : Proof.Ghost} {K K0 g0 d0 gas depth : Nat} {rword : Address}
    (deadline : Nat) (ours : Lp.Ours root.call.message.context)
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalWith W held.t ask.amount deadline min0 min1 rword)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 depth ≤ ctx.depthLeft)
    (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller held.t)
    (holds : 0 < Lp.liquidity W held.t)
    (hpart : ask.amount ≤ Lp.liquidity W held.t) (unsubscribed : Lp.hasSubscriber W held.t = false)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W held.t))
    (minima : min0 ≤ Lp.principal W held.t ask.amount 0 ∧ min1 ≤ Lp.principal W held.t ask.amount 1)
    (hfresh : Sh W s [] Memory.empty G 0) (hG : G + 351900 < 2 ^ 256)
    (hgas : Lp.withdrawGasFloor false g0 gas 0 ≤ G)
    (related : Proof.RelOn S W Gh)
    (positionListed : ∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S)
    (owedFits : ∀ i : Fin 2, Lp.owed W held.t ask.amount i < 2 ^ 127)
    (facts : LockFactsOn S W) (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre Posm.addr (Lp.poolKey W held.t).currency0 ∈ S)
    (tracked1 : deltaPre Posm.addr (Lp.poolKey W held.t).currency1 ∈ S)
    (lowerBitmap : bitmapPre (Lp.poolKey W held.t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W held.t).lo.val)
        (PoolManager.intW (Lp.poolKey W held.t).tickSpacing.val)).toInt ∈ S)
    (upperBitmap : bitmapPre (Lp.poolKey W held.t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W held.t).hi.val)
        (PoolManager.intW (Lp.poolKey W held.t).tickSpacing.val)).toInt ∈ S)
    (seedsApart : Proof.PreApart (seeds ++
      [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr] ++ constantPres))
    (layout : ∀ b ∈ books.forCurrency1.token.reads ++ books.forCurrency1.allowanceReads,
      manager ≠ b ∧ (Lp.callbackWorld W ctx.caller).state.Protected b)
    (covered : TokenState (seeds ++
      [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr])
      books.forCurrency1.token 0 (Lp.callbackWorld W ctx.caller) K)
    (zero : ∀ s, books.forCurrency1.allowance (Lp.callbackWorld W ctx.caller) manager s = 0)
    (code : ((Lp.callbackWorld W ctx.caller).state.get books.forCurrency1.token.addr).code.size ≠ 0)
    (firstAt : Lp.FirstAt held.pool.currency0 books.forCurrency0
      (seeds ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr]) 0 K0
      (Lp.callbackWorld W ctx.caller))
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (pool : Lp.poolKey W held.t = held.pool)
    (paid : Lp.RecipientResolves (· = ctx.caller) rword ask.recipient)
    (apart : books.forCurrency1.token.addr ≠ manager ∧ books.forCurrency1.token.addr ≠ Posm.addr)
    (firstPays : Lp.FirstPaysOut held.pool.currency0 books.forCurrency0 books.forCurrency1 ask.recipient g0 d0
      root.attempt)
    (pays : TokenPaysOut books.forCurrency1 ask.recipient gas depth root.attempt)
    (rules : KeepsRulesInside books.forCurrency1 root.attempt)
    (payments : ∀ callback state site access after,
      Lp.NegativeRemovalSite W ctx G held.t ask.amount min0 min1 rword callback state site access →
      Lp.ActualCallback ⟨0, ctx, s⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
          (Lp.valsWith W ctx.caller held.t ask.amount min0 min1) site.state.machine.gasLeft access)
        delta fees after charge) →
      Lp.RemovalPaymentSite root W ctx.caller held.t ask.amount min0 min1 ask.recipient
        books.forCurrency0 books.forCurrency1 seeds site access after) :
    ∃ out, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out)))) := by
  have tokenMember : deltaPre Posm.addr books.forCurrency1.token.addr ∈
      seeds ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr] :=
    List.mem_append_right _ (.tail _ (.head _))
  have tokenOutside : ∀ c : CallContext, c.recipient = books.forCurrency1.token.addr → ¬ Lp.Ours c :=
    fun c hc mine => by
      rcases mine with ⟨h, _⟩ | ⟨h, _⟩
      · exact apart.1 (hc.symm.trans h)
      · exact apart.2 (hc.symm.trans h)
  rcases Nat.eq_zero_or_pos ask.amount with hzero | hx
  · obtain ⟨rfl, rfl⟩ := Lp.minima_zero hzero minima
    rcases ask with ⟨amount, recipient, payGas⟩
    dsimp only at hzero
    subst hzero
    obtain ⟨out, run, -⟩ :=
      Lp.withdrawalUntil_zero_fundedExactOfBooks (g1 := gas) (d1 := depth) (U := 0) (U0 := 0) (K0 := K0)
        (B0 := books.forCurrency0)
        held.t recipient deadline hcode hfork hcd hlive hdl hstatic hdepth hrec hlock
        hlocked hmgr hposm hside holds quiet hfresh hG hgas related positionListed
        (fun i => by rw [← Lp.owed_zero]; exact owedFits i) facts
        preApart tracked0 tracked1 lowerBitmap upperBitmap (Lp.flag_of_hasSubscriber unsubscribed)
        (by rw [pool]; exact token) seedsApart
        (by rw [pool]; exact List.mem_append_right _ (.head _)) tokenMember (le_refl 0) (le_refl 0)
        ours paid.1 tokenOutside (by rw [pool]; exact firstPays) pays rules layout covered
        zero code (by rw [pool]; exact firstAt) payments
    exact ⟨out, ⟨run⟩⟩
  · obtain ⟨out, run, -⟩ :=
      Lp.withdrawalUntil_negative_fundedExactOfBooks (g1 := gas) (d1 := depth) (U := 0) (U0 := 0) (K0 := K0)
        (B0 := books.forCurrency0)
        held.t ask.amount ask.recipient deadline hcode hfork hcd hlive hdl hstatic hdepth hrec hlock
        hlocked hmgr hposm hside hx hpart quiet minima hfresh hG hgas related positionListed owedFits facts
        preApart tracked0 tracked1 lowerBitmap upperBitmap (Lp.flag_of_hasSubscriber unsubscribed)
        (by rw [pool]; exact token) seedsApart
        (by rw [pool]; exact List.mem_append_right _ (.head _)) tokenMember (le_refl 0) (le_refl 0)
        ours paid.1 tokenOutside (by rw [pool]; exact firstPays) pays rules layout covered
        zero code (by rw [pool]; exact firstAt) payments
    exact ⟨out, ⟨run⟩⟩

end Blanc.V4.Headline
