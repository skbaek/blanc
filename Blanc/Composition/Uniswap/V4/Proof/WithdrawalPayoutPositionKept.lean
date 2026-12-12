import Blanc.Composition.Uniswap.V4.Proof.WithdrawalPayoutKeeps
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalLiquidityKept

/-! # T3 part 3: the payout keeps the position

`withdrawal_payout_keeps_any` at `carry := Lp.PositionKept removal.after t`: the manager's own steps
are discharged by `Lp.PositionKept.takePosted` and `Lp.PositionKept.of_state`; what remains is the
per-transfer-child premise `kept`, that each positive take's transfer frame keeps the position's
words (as kept from any reference world).
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback (modifyChild NegativeModifyCallbackReceipt)

/-- **T3 part 3, for any amount**: under the join's premises and the per-transfer-child premise,
the position the token names at the removal's return is kept to the world the request returns in
(`Lp.PositionKept removal.after t w'`). -/
theorem withdrawal_payout_positionKept_any {min0 min1 : Nat} {f : Frame} {root : CallMade} {s : Frame.State}
    {G : Nat} {W : World} {books : RuleBooks} {held : Holding} {ask : Ask} {S seeds : List Bytes}
    {Gh : Proof.Ghost} {K K0 g0 d0 gas depth : Nat} {rword : Address} (deadline : Nat)
    (item : CallItemOf f root.call root.inside) (message : root.call.message = f.message)
    (entered : enter f = .run ⟨0, f.message.context, s⟩) (kind : f.message.kind = .call)
    (hcode : f.message.context.code = Posm.code) (hfork : f.message.context.block.fork ∈ managerForks)
    (hcd : f.message.context.calldata = Lp.withdrawalWith W held.t ask.amount deadline min0 min1 rword)
    (hlive : f.message.context.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : f.message.context.isStatic = false)
    (hdepth : 4 + max d0 depth ≤ f.message.context.depthLeft)
    (hrec : f.message.context.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W f.message.context.caller held.t)
    (holds : 0 < Lp.liquidity W held.t)
    (hpart : ask.amount ≤ Lp.liquidity W held.t) (unsubscribed : Lp.hasSubscriber W held.t = false)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W held.t))
    (minima : min0 ≤ Lp.principal W held.t ask.amount 0 ∧ min1 ≤ Lp.principal W held.t ask.amount 1)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} {T0 : Nat} (within : Lp.ModifyWithin W f.message.context.caller held.t ask.amount M)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W held.t).currency0 T0 g0 gas) ≤ G)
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
      manager ≠ b ∧ (Lp.callbackWorld W f.message.context.caller).state.Protected b)
    (covered : TokenState (seeds ++
      [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr])
      books.forCurrency1.token 0 (Lp.callbackWorld W f.message.context.caller) K)
    (zero : ∀ s, books.forCurrency1.allowance (Lp.callbackWorld W f.message.context.caller)
      manager s = 0)
    (code : ((Lp.callbackWorld W f.message.context.caller).state.get
      books.forCurrency1.token.addr).code.size ≠ 0)
    (firstAt : Lp.FirstAt held.pool.currency0 books.forCurrency0
      (seeds ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr]) 0 K0
      (Lp.callbackWorld W f.message.context.caller))
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (pool : Lp.poolKey W held.t = held.pool) (paid : Lp.RecipientResolves (· = f.message.context.caller) rword ask.recipient)
    (apart : books.forCurrency1.token.addr ≠ manager ∧ books.forCurrency1.token.addr ≠ Posm.addr)
    (firstPays : Lp.FirstPaysOut held.pool.currency0 books.forCurrency0 books.forCurrency1 ask.recipient g0 d0
      root.attempt)
    (pays : TokenPaysOut books.forCurrency1 ask.recipient gas depth root.attempt)
    (rules : KeepsRulesInside books.forCurrency1 root.attempt)
    (payments : ∀ callback state site access after,
      Lp.NegativeRemovalSite W f.message.context G held.t ask.amount min0 min1 rword callback state
        site access →
      Lp.ActualCallback ⟨0, f.message.context, s⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W f.message.context.caller) site.state
          (Lp.valsWith W f.message.context.caller held.t ask.amount min0 min1) site.state.machine.gasLeft access)
        delta fees after charge) →
      Lp.RemovalPaymentSiteAt T0 root W f.message.context.caller held.t ask.amount min0 min1 ask.recipient
        books.forCurrency0 books.forCurrency1 seeds site access after)
    (kept : ∀ ref callback state site access after,
      Lp.NegativeRemovalSite W f.message.context G held.t ask.amount min0 min1 rword callback state
        site access →
      Lp.ActualCallback ⟨0, f.message.context, s⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W f.message.context.caller) site.state
          (Lp.valsWith W f.message.context.caller held.t ask.amount min0 min1) site.state.machine.gasLeft access)
        delta fees after charge) →
      Lp.EtherTokenKeepSites site 0x280 after (Lp.PositionKept ref held.t)) :
    ∀ (removal : CallMade) (w' : World), liquidityCallsIn root.kept = [removal] →
      ReturnsTo root.call.result w' → Lp.PositionKept removal.after held.t w' := by
  intro removal w' only returned
  exact withdrawal_payout_keeps_any (carry := Lp.PositionKept removal.after held.t) deadline message
    (Lp.returnsBack_of_item item entered kind hrec) hcode hfork hcd hlive hdl hstatic hdepth hrec hlock hlocked hmgr hposm hside holds hpart unsubscribed quiet minima hfresh hwarm hG within hgas related positionListed owedFits facts preApart tracked0 tracked1 lowerBitmap upperBitmap seedsApart layout covered zero code firstAt token pool paid apart firstPays pays rules payments
    (fun _ _ k => k.takePosted) (fun _ _ same k => k.of_state same) (kept removal.after) removal w' only
    returned (Lp.PositionKept.refl _ _)

end Blanc.V4.Headline
