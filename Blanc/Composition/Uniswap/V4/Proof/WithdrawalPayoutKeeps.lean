import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinZero
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRequestReceipts

/-!
# The payout keeps a carry from the removal to the world the withdrawal returns in

T3's third part (WSL's `Lp.WithdrawalEndpoints` consumes `Lp.PositionKept removal.after t w'`) is a
fact carried from `removal.after`, the world the manager's `modifyLiquidity` returns in, to `w'`,
the world the withdrawal's top-level call returns in. Between the two, the code runs:

* the callback's TAKE_PAIR: at each positive credit the manager's `take` posts its debit and count
  (`PoolManager.GasUnlock.takePostedWorld`, transient words of the manager) and makes one nested
  call, the transfer (to the recipient, or the token's `transfer`);
* the callback's, the manager's `unlock`'s and the request's exits, which write only transient
  words (the manager's lock, the position manager's lock).

For a generic `carry : World → Prop` this module proves `carry removal.after → carry w'`
(`withdrawal_payout_keeps`, `_zero`, `_any`, beside the three joins), from three obligations:

* `posted`: `carry` survives a take's posting (`takePostedWorld`);
* `ofState`: `carry` depends only on the state (`w'.state = w.state`), for the exits;
* `kept`, per child: at each actual removal site, each positive take's transfer frame keeps
  `carry` (`Lp.EtherTokenKeepSites`, of `Lp.TransferKeeps`), entered on the posted world at the
  take's `CALL`.

The walk threads `carry after → carry w` through both takes
(`Lp.pair_finishTakePairKept`), records it with the callback's rows against the world the
callback finishes in (`Lp.WithdrawalFundedCallsKept`), and carries that world's state to the
request's (`Lp.withdrawalUntil_finishesWithCallbackKeepsTo`). The rows' `after` is the removal's
(`withdrawalCallback_removal_after`), and the removal is the request's only liquidity call
(`withdrawalCallback_committedRemoval`).
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback (modifyChild NegativeModifyCallbackReceipt)
open PositionManager.GasToCall (managerWord)

/-- A call's result names at most one world it returns to at rest. -/
theorem ReturnsTo.world_unique {result : Except Fault Frame.Result} {w w' : World}
    (h : ReturnsTo result w) (h' : ReturnsTo result w') : w = w' := by
  obtain ⟨⟨_, _, _, _, _, e⟩, _⟩ := h
  obtain ⟨⟨_, _, _, _, _, e'⟩, _⟩ := h'
  rw [e] at e'
  cases e'
  rfl

/-- **The removal in the callback's rows returned in the rows' `after`.** In rows recorded at
`after`, a call of the position manager to the manager's `modifyLiquidity` is the rows' first
call, which returned successfully in `after`; the callback resumed in that world. -/
theorem withdrawalCallback_rows_after {min0 min1 : Nat} {r : Frame.Running} {e : Frame.Run.End} (run : Frame.Run r e)
    {W : World} {a recipient : Address} {t : U256} {x : Nat} {site : Frame.Running} {access : Nat}
    {after middle : World} {delta fees : U256} {removal : CallMade}
    (posm : Lp.RunsPosm r.context)
    (rows : Lp.WithdrawalCallbackRows W a t x min0 min1 recipient site access after middle delta fees
      (calls (tried run)))
    (found : Item.call removal.call removal.inside removal.after ∈ calls (tried run))
    (role : ByPosmToManager selModifyLiquidity removal.call) :
    removal.after = after := by
  have recorded : Lp.WithdrawalCallbackCalls W a t x min0 min1 recipient (calls (tried run)) :=
    ⟨site, access, after, middle, delta, fees, rows⟩
  obtain ⟨_, observed⟩ := rows
  generalize shape : calls (tried run) = items at observed found recorded
  cases items with
  | nil => exact (List.not_mem_nil found).elim
  | cons item tail =>
    cases item with
    | step => exact observed.elim
    | call c inner resumed =>
      have head : Item.call c inner resumed ∈ Item.call c inner resumed :: tail := List.mem_cons_self
      have atManager := observed.1.1.2.1
      have headRole : ByPosmToManager selModifyLiquidity c := by
        refine ⟨⟨r.context, caller_of_mem_calls_tried run (by rw [shape]; exact head), posm⟩, ?_, ?_⟩
        · rw [atManager]; exact managerWord_toAddress
        · rw [atManager]
          change calldataSelector (PositionManager.GasCallback.modifyCalldata _) = selModifyLiquidity
          simp only [PositionManager.GasCallback.modifyCalldata, List.append_assoc,
            calldataSelector_append_four (by rfl : ([0x5a, 0x6b, 0xcf, 0xda] : Bytes).length = 4)]
          decide +kernel
      have same : removal = ⟨c, inner, resumed⟩ :=
        withdrawalCallback_removal_unique recorded found head role headRole
      obtain ⟨g, meter, sub, trail, result⟩ := observed.1.2.2.2
      rw [← shape] at recorded found
      have success : removal.call.result =
          .ok (.success (delta.toBytes ++ fees.toBytes) g meter after sub trail) := by
        rw [same]; exact result
      exact withdrawalCallback_removal_after run posm recorded found role success

/-- **The carry, read off the request's records.** If the request's envelope records, for the
callback, rows whose removal returned in `after` and whose callback finished in a world `wc` with
`carry after → carry wc`, and `w` has `wc`'s state, then the request's only liquidity call keeps
`carry` from the world it returned in to `w`, for `carry` that depends only on the state. -/
theorem withdrawal_payout_keeps_of_records {min0 min1 : Nat} {W w : World} {root : CallMade} {books : RuleBooks}
    {held : Holding} {ask : Ask} {F P carry : World → Prop} {g0 d0 gas depth : Nat} {rword : Address}
    {Then : Call → List Item → Prop}
    (posm : Lp.RunsPosm root.call.message.context)
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (pool : Lp.poolKey W held.t = held.pool) (paid : Lp.RecipientResolves
      (fun r => r = root.call.message.context.caller ∧ W.state.Protected Posm.addr) rword ask.recipient)
    (apart : books.forCurrency1.token.addr ≠ manager ∧ books.forCurrency1.token.addr ≠ Posm.addr)
    (apart0 : held.pool.currency0 ≠ 0 → held.pool.currency0 ≠ manager ∧ held.pool.currency0 ≠ Posm.addr)
    (recorded : Lp.WithdrawalEnvelopeCalls root.call.message.context (fun items => ∃ wc,
      w.state = wc.state ∧ Lp.WithdrawalFundedCallsKept carry F P g0 d0 gas depth W
        root.call.message.context.caller held.t ask.amount min0 min1 rword wc items)
      (calls root.inside))
    (opens : Lp.RemovalOpensThen W root.call.message.context held.t ask.amount min0 min1
      (Lp.currency W held.t 0) (Lp.currency W held.t 1) rword Then root.inside)
    (ofState : ∀ w w', w'.state = w.state → carry w → carry w')
    (removal : CallMade) (only : liquidityCallsIn root.kept = [removal]) :
    carry removal.after → carry w := by
  obtain ⟨_, actual, _, _, run, _, who, ⟨wc, same, site, access, after, middle, delta, fees, _, _,
      kept, rows⟩, _, modifies, _, found, role, start, _⟩ :=
    withdrawalRequest_encloses_callbackWith posm recorded opens
  have c0 : Lp.currency W held.t 0 = held.pool.currency0 := by
    change (Lp.poolKey W held.t).currency0 = _; rw [pool]
  have c1 : Lp.currency W held.t 1 = books.forCurrency1.token.addr := by
    change (Lp.poolKey W held.t).currency1 = _; rw [pool, token]
  have plain : Lp.WithdrawalCallbackRows W root.call.message.context.caller held.t ask.amount min0 min1
      rword site access after middle delta fees (calls (tried run)) := by
    obtain ⟨packet, observed⟩ := rows
    refine ⟨packet, ?_⟩
    generalize calls (tried run) = items at observed ⊢
    cases items with
    | nil => exact observed.elim
    | cons item rest =>
      cases item with
      | step => exact observed.elim
      | call => exact ⟨observed.1, PositionManager.GasCallback.takePairObservedCalls_forgetFloors .leaf observed.2⟩
  have recordedCB : Lp.WithdrawalCallbackCalls W root.call.message.context.caller held.t ask.amount min0 min1
      rword (calls (tried run)) := ⟨site, access, after, middle, delta, fees, plain⟩
  have locked := Lp.lockedForRemovals_of_unique paid
    (fun _ seen sel => withdrawalCallback_removal_unique recordedCB seen found sel role) start
  have single := modifies.trans (withdrawalCallback_committedRemoval run locked c0 c1 apart0
    books.forCurrency1.token.addr_ne_zero apart recordedCB found role)
  rw [only] at single
  cases List.cons.inj single |>.1
  have resumed := withdrawalCallback_rows_after run who plain found role
  intro start
  rw [resumed] at start
  exact ofState _ _ same (kept start)

/-- **The payout keeps `carry`** (a positive amount, no subscriber): under the premises of
`withdrawal_join_of_frame_books` (T3 aside) and the three carry obligations, `carry` holds in the
world the request's call returns in whenever it holds in the world its only removal returned in. -/
theorem withdrawal_payout_keeps {min0 min1 : Nat} {f : Frame} {root : CallMade} {s : Frame.State} {G : Nat}
    {W : World} {books : RuleBooks} {held : Holding} {ask : Ask} {S seeds : List Bytes}
    {Gh : Proof.Ghost} {K K0 g0 d0 gas depth : Nat}
    {carry : World → Prop} {rword : Address} (deadline : Nat)
    (message : root.call.message = f.message) (back : Lp.ReturnsBack root f.message.context s)
    (hcode : f.message.context.code = Posm.code) (hfork : f.message.context.block.fork ∈ managerForks)
    (hcd : f.message.context.calldata = Lp.withdrawalWith W held.t ask.amount deadline min0 min1 rword)
    (hlive : f.message.context.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : f.message.context.isStatic = false)
    (hdepth : 4 + max d0 depth ≤ f.message.context.depthLeft)
    (hrec : f.message.context.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W f.message.context.caller held.t) (hx : 0 < ask.amount)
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
    (posted : ∀ w key, carry w → carry (PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key))
    (ofState : ∀ w w', w'.state = w.state → carry w → carry w')
    (kept : ∀ callback state site access after,
      Lp.NegativeRemovalSite W f.message.context G held.t ask.amount min0 min1 rword callback state
        site access →
      Lp.ActualCallback ⟨0, f.message.context, s⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W f.message.context.caller) site.state
          (Lp.valsWith W f.message.context.caller held.t ask.amount min0 min1) site.state.machine.gasLeft access)
        delta fees after charge) →
      Lp.EtherTokenKeepSites site 0x280 after carry) :
    ∀ (removal : CallMade) (w' : World), liquidityCallsIn root.kept = [removal] →
      ReturnsTo root.call.result w' → carry removal.after → carry w' := by
  have ctxEq : root.call.message.context = f.message.context := by rw [message]
  have tokenMember : deltaPre Posm.addr books.forCurrency1.token.addr ∈
      seeds ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr] :=
    List.mem_append_right _ (.tail _ (.head _))
  obtain ⟨out, run, _, cleared, locked, opens, recorded⟩ :=
    Lp.withdrawalUntil_negative_fundedExactOfBooksKept (g1 := gas) (d1 := depth) (U := 0) (U0 := 0) (K0 := K0)
      (B0 := books.forCurrency0)
      held.t ask.amount ask.recipient deadline hcode hfork hcd hlive hdl hstatic hdepth hrec hlock
      hlocked hmgr hposm hside hx hpart quiet minima hfresh hwarm hG within hgas related positionListed owedFits facts
      preApart tracked0 tracked1 lowerBitmap upperBitmap (Lp.flag_of_hasSubscriber unsubscribed)
      (by rw [pool]; exact token) seedsApart
      (by rw [pool]; exact List.mem_append_right _ (.head _)) tokenMember (le_refl 0) (le_refl 0)
      (Or.inr ⟨by rw [ctxEq]; exact hrec, by rw [ctxEq]; exact hcode⟩) paid.1
      (fun c hc mine => by
        rcases mine with ⟨h, _⟩ | ⟨h, _⟩
        · exact apart.1 (hc.symm.trans h)
        · exact apart.2 (hc.symm.trans h))
      (by rw [pool]; exact firstPays) pays rules layout covered
      zero code (by rw [pool]; exact firstAt) payments posted kept
  have prot : W.state.Protected Posm.addr := by
    refine .inr ?_
    change (W.state.getCode Posm.addr).size ≠ 0
    rw [hposm]
    decide +kernel
  obtain ⟨returns, inside⟩ := back out run cleared locked
  rw [← inside, ← ctxEq] at opens recorded
  intro removal w' only returned
  rw [ReturnsTo.world_unique returned returns]
  rw [pool] at recorded
  exact withdrawal_payout_keeps_of_records (by rw [ctxEq]; exact ⟨hrec, hcode⟩) token pool
    (paid.mono fun sender => ⟨sender.trans (by rw [ctxEq]), prot⟩) apart (Lp.FirstPaysOut.apart (fun _ => firstPays) root.call.message.context) recorded opens ofState removal only

/-- **The payout keeps `carry` at the amount zero** (fee collection): as `withdrawal_payout_keeps`,
under the premises of `withdrawal_join_of_frame_books_zero`. -/
theorem withdrawal_payout_keeps_zero {f : Frame} {root : CallMade} {s : Frame.State}
    {G : Nat} {W : World} {books : RuleBooks} {held : Holding} {ask : Ask} {S seeds : List Bytes}
    {Gh : Proof.Ghost} {K K0 g0 d0 gas depth : Nat}
    {carry : World → Prop} {rword : Address} (deadline : Nat)
    (message : root.call.message = f.message) (back : Lp.ReturnsBack root f.message.context s)
    (hcode : f.message.context.code = Posm.code) (hfork : f.message.context.block.fork ∈ managerForks)
    (hcd : f.message.context.calldata = Lp.withdrawalUntil W held.t ask.amount rword deadline)
    (hlive : f.message.context.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : f.message.context.isStatic = false)
    (hdepth : 4 + max d0 depth ≤ f.message.context.depthLeft)
    (hrec : f.message.context.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W f.message.context.caller held.t) (hzero : ask.amount = 0)
    (holds : 0 < Lp.liquidity W held.t) (unsubscribed : Lp.hasSubscriber W held.t = false)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W held.t))
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} {T0 : Nat} (within : Lp.ModifyWithin W f.message.context.caller held.t ask.amount M)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W held.t).currency0 T0 g0 gas) ≤ G)
    (related : Proof.RelOn S W Gh)
    (positionListed : ∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S)
    (feesFit : ∀ i : Fin 2, Lp.feesOwed W held.t i < 2 ^ 127)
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
      Lp.NegativeRemovalSite W f.message.context G held.t ask.amount 0 0 rword callback state
        site access →
      Lp.ActualCallback ⟨0, f.message.context, s⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W f.message.context.caller) site.state
          (Lp.vals W f.message.context.caller held.t ask.amount) site.state.machine.gasLeft access)
        delta fees after charge) →
      Lp.RemovalPaymentSiteAt T0 root W f.message.context.caller held.t ask.amount 0 0 ask.recipient
        books.forCurrency0 books.forCurrency1 seeds site access after)
    (posted : ∀ w key, carry w → carry (PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key))
    (ofState : ∀ w w', w'.state = w.state → carry w → carry w')
    (kept : ∀ callback state site access after,
      Lp.NegativeRemovalSite W f.message.context G held.t ask.amount 0 0 rword callback state
        site access →
      Lp.ActualCallback ⟨0, f.message.context, s⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W f.message.context.caller) site.state
          (Lp.vals W f.message.context.caller held.t ask.amount) site.state.machine.gasLeft access)
        delta fees after charge) →
      Lp.EtherTokenKeepSites site 0x280 after carry) :
    ∀ (removal : CallMade) (w' : World), liquidityCallsIn root.kept = [removal] →
      ReturnsTo root.call.result w' → carry removal.after → carry w' := by
  rcases ask with ⟨amount, recipient, payGas⟩
  dsimp only at hzero
  subst hzero
  have ctxEq : root.call.message.context = f.message.context := by rw [message]
  have tokenMember : deltaPre Posm.addr books.forCurrency1.token.addr ∈
      seeds ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr] :=
    List.mem_append_right _ (.tail _ (.head _))
  obtain ⟨out, run, _, cleared, locked, opens, recorded⟩ :=
    Lp.withdrawalUntil_zero_fundedExactOfBooksKept (g1 := gas) (d1 := depth) (U := 0) (U0 := 0) (K0 := K0)
      (B0 := books.forCurrency0)
      held.t recipient deadline hcode hfork hcd hlive hdl hstatic hdepth hrec hlock
      hlocked hmgr hposm hside holds quiet hfresh hwarm hG within hgas related positionListed feesFit facts
      preApart tracked0 tracked1 lowerBitmap upperBitmap (Lp.flag_of_hasSubscriber unsubscribed)
      (by rw [pool]; exact token) seedsApart
      (by rw [pool]; exact List.mem_append_right _ (.head _)) tokenMember (le_refl 0) (le_refl 0)
      (Or.inr ⟨by rw [ctxEq]; exact hrec, by rw [ctxEq]; exact hcode⟩) paid.1
      (fun c hc mine => by
        rcases mine with ⟨h, _⟩ | ⟨h, _⟩
        · exact apart.1 (hc.symm.trans h)
        · exact apart.2 (hc.symm.trans h))
      (by rw [pool]; exact firstPays) pays rules layout covered
      zero code (by rw [pool]; exact firstAt) payments posted kept
  have prot : W.state.Protected Posm.addr := by
    refine .inr ?_
    change (W.state.getCode Posm.addr).size ≠ 0
    rw [hposm]
    decide +kernel
  obtain ⟨returns, inside⟩ := back out run cleared locked
  rw [← inside, ← ctxEq] at opens recorded
  intro removal w' only returned
  rw [ReturnsTo.world_unique returned returns]
  rw [pool] at recorded
  exact withdrawal_payout_keeps_of_records (by rw [ctxEq]; exact ⟨hrec, hcode⟩) token pool
    (paid.mono fun sender => ⟨sender.trans (by rw [ctxEq]), prot⟩) apart (Lp.FirstPaysOut.apart (fun _ => firstPays) root.call.message.context) recorded opens ofState removal only

/-- **The payout keeps `carry` for any amount** up to the position's liquidity:
`withdrawal_payout_keeps` for a positive amount and `withdrawal_payout_keeps_zero` for `0`. -/
theorem withdrawal_payout_keeps_any {min0 min1 : Nat} {f : Frame} {root : CallMade} {s : Frame.State}
    {G : Nat} {W : World} {books : RuleBooks} {held : Holding} {ask : Ask} {S seeds : List Bytes}
    {Gh : Proof.Ghost} {K K0 g0 d0 gas depth : Nat}
    {carry : World → Prop} {rword : Address} (deadline : Nat)
    (message : root.call.message = f.message) (back : Lp.ReturnsBack root f.message.context s)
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
    (posted : ∀ w key, carry w → carry (PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key))
    (ofState : ∀ w w', w'.state = w.state → carry w → carry w')
    (kept : ∀ callback state site access after,
      Lp.NegativeRemovalSite W f.message.context G held.t ask.amount min0 min1 rword callback state
        site access →
      Lp.ActualCallback ⟨0, f.message.context, s⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W f.message.context.caller) site.state
          (Lp.valsWith W f.message.context.caller held.t ask.amount min0 min1) site.state.machine.gasLeft access)
        delta fees after charge) →
      Lp.EtherTokenKeepSites site 0x280 after carry) :
    ∀ (removal : CallMade) (w' : World), liquidityCallsIn root.kept = [removal] →
      ReturnsTo root.call.result w' → carry removal.after → carry w' := by
  rcases Nat.eq_zero_or_pos ask.amount with hzero | hx
  · obtain ⟨rfl, rfl⟩ := Lp.minima_zero hzero minima
    refine withdrawal_payout_keeps_zero deadline message back hcode hfork hcd
      hlive hdl hstatic hdepth hrec hlock hlocked hmgr hposm hside hzero holds unsubscribed quiet
      hfresh hwarm hG within hgas related positionListed (fun i => ?_) facts preApart tracked0 tracked1
      lowerBitmap upperBitmap seedsApart layout covered zero code firstAt token pool paid
      apart firstPays pays rules payments posted ofState kept
    rw [← Lp.owed_zero, ← hzero]
    exact owedFits i
  · exact withdrawal_payout_keeps deadline message back hcode hfork hcd hlive
      hdl hstatic hdepth hrec hlock hlocked hmgr hposm hside hx hpart unsubscribed quiet minima hfresh hwarm hG
      within hgas related positionListed owedFits facts preApart tracked0 tracked1 lowerBitmap upperBitmap
      seedsApart layout covered zero code firstAt token pool paid apart firstPays pays
      rules payments posted ofState kept

end Blanc.V4.Headline
