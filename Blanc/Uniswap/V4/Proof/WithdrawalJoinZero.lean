import Blanc.Uniswap.V4.Proof.WithdrawalJoinSites
import Blanc.Uniswap.V4.Proof.WithdrawalBooksZero
import Blanc.Uniswap.V4.Proof.WithdrawalZeroFinishRemoval

/-!
# The withdrawal join at the amount zero (fee collection)

A withdrawal of amount `0` collects the token's fees. As `WithdrawalJoinSites.lean` does for a
positive amount, the request's frame is walked once, and at the callback's actual removal site:

* the walk's book conditions (`Lp.ZeroModifyBooks`) come from the books at the world the request
  starts in (`Lp.zeroModifyBooks_of_books`), and the hash premise `Lp.WordsApart` from the same
  preimages (`Lp.wordsApart_of_books`);
* the callback's funded finish comes from `Lp.pair_finishZeroRemovalFunded`, fed by the
  removal's receipt (`Lp.callback_zeroModify_settleQuiet`), the walk's site facts and gas
  arithmetic, the token's state at the callback's world, the payout rules, and what the site still
  owes the two takes (`Lp.RemovalPaymentSite`, the same as for a positive amount);
* the removal returns as `Lp.RemovalExact` says for the amount `0` (`Lp.ZeroModifyBooks.exact`,
  `Lp.zeroModifyBooks_returns`).

`withdrawal_join_of_frame_books_zero` is the join at `0`; `withdrawal_join_of_frame_books_any`
covers every amount up to the position's liquidity, for a position that holds liquidity.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4 Headline
open PositionManager.GasCallback
open PositionManager.GasToCall (managerWord)
open PoolManager.GasModify (cw)

/-- At the amount `0` the token is owed exactly its fees. -/
theorem Lp.owed_zero (W : World) (t : U256) (i : Fin 2) : Lp.owed W t 0 i = Lp.feesOwed W t i := by
  unfold Lp.owed
  dsimp only
  rw [Blanc.CL.principalDown_zero_liquidity, Nat.zero_add]

/-- At the amount `0` the principal is `0` on both sides. -/
theorem Lp.principal_zero (W : World) (t : U256) (i : Fin 2) : Lp.principal W t 0 i = 0 := by
  unfold Lp.principal
  dsimp only
  rw [Blanc.CL.principalDown_zero_liquidity]

/-- The callback's world reads the same principal as the world the request starts in: raising the
two locks writes transient words only. -/
theorem Lp.principal_callbackWorld (W : World) (a : Address) (t : U256) (x : Nat) (i : Fin 2) :
    Lp.principal (Lp.callbackWorld W a) t x i = Lp.principal W t x i :=
  rfl

/-- Minima met by the principal of the amount `0` are both `0`. -/
theorem Lp.minima_zero {W : World} {t : U256} {x min0 min1 : Nat} (hzero : x = 0)
    (minima : min0 ≤ Lp.principal W t x 0 ∧ min1 ≤ Lp.principal W t x 1) : min0 = 0 ∧ min1 = 0 := by
  subst hzero
  rw [Lp.principal_zero, Lp.principal_zero] at minima
  omega

/-- **The callback's funded finish at the actual zero-amount removal site.** As
`Lp.negativeRemoval_fundedAt` at the amount `0`, with the walk's book conditions
(`Lp.ZeroModifyBooks`) in place of the positive removal's accounting conditions: the callback
finishes with the manager's count zero, its calls being funded rows. -/
theorem Lp.zeroRemoval_fundedAtKept {seenAt : CallMade → Prop} {W : World} {a o r rword : Address} {t : U256}
    {site : Frame.Running} {access cbGas G g0 g1 d0 d1 : Nat}
    {B0 B : RuleBook} {seeds listed : List Bytes} {U U0 : Int} {K K0 : Nat} {carry : World → Prop}
    (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (notHook : o ≠ (Lp.poolKey W t).hooks)
    {M : Nat} {T0 : Nat} (within : Lp.ModifyWithin W a t 0 M o)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1) ≤ G) (hG : G + 351900 < 2 ^ 256)
    (callbackFloor : except64th (except64th (G - 4258) - 1190) ≤ cbGas) (callbackLe : cbGas ≤ G)
    (siteLo : cbGas - 21371 ≤ site.state.machine.gasLeft)
    (siteHi : site.state.machine.gasLeft ≤ cbGas) (accessBound : access ≤ 100)
    (packet : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) rword)
    (fork : WalkRules site.context.block.fork) (notStatic : site.context.isStatic = false)
    (script : Lp.TakesAfterRemoval site (Lp.vals W a t 0)
      (modifyChild site.context (Lp.callbackWorld W a o) site.state
        (Lp.vals W a t 0) site.state.machine.gasLeft access) T0 g0 g1 d0 d1)
    (token : (Lp.poolKey W t).currency1 = B.token.addr)
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member0 : deltaPre site.context.recipient (Lp.poolKey W t).currency0 ∈ seeds ++ listed)
    (tokenMember : deltaPre site.context.recipient B.token.addr ∈ seeds ++ listed)
    (pending : 0 ≤ U) (pending0 : 0 ≤ U0) (admitted : Lp.Admits r)
    (tokenOutside : ∀ ctx : CallContext, ctx.recipient = B.token.addr → ¬ Lp.Ours ctx)
    (firstPays : Lp.FirstAnswersAt seenAt (Lp.poolKey W t).currency0 B0 B r g0 d0)
    (tokenPays : ∀ c, seenAt c → ¬ Lp.Ours c.call.message.context → TransferAnswers B r g1 d1 c)
    (rules : Lp.PaymentRulesAt seenAt B)
    (layout : ∀ b ∈ B.token.reads ++ B.allowanceReads,
      manager ≠ b ∧ (Lp.callbackWorld W a o).state.Protected b)
    (covered : TokenState (seeds ++ listed) B.token U (Lp.callbackWorld W a o) K)
    (zero : ∀ s, B.allowance (Lp.callbackWorld W a o) manager s = 0)
    (code : ((Lp.callbackWorld W a o).state.get B.token.addr).code.size ≠ 0)
    (firstAt : Lp.FirstAt (Lp.poolKey W t).currency0 B0 (seeds ++ listed) U0 K0 (Lp.callbackWorld W a o))
    (posted : ∀ w key, carry w → carry (PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key)) :
    let child := modifyChild site.context (Lp.callbackWorld W a o) site.state (Lp.vals W a t 0)
      site.state.machine.gasLeft access
    child.message.context.caller = o → child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t 0 →
    child.checkpoint.world = Lp.callbackWorld W a o →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    except64th (cbGas - 21471) ≤ child.message.gas →
    Lp.ZeroModifyBooks W a t site access o →
    (∀ after, (∃ delta fees charge, NegativeModifyCallbackReceipt site child delta fees after charge) →
      Lp.OwnerPaymentSiteAt T0 seenAt o W a t 0 0 0 r B0 B seeds site access after) →
    (∀ after, (∃ delta fees charge, NegativeModifyCallbackReceipt site child delta fees after charge) →
      Lp.EtherTokenKeepSites site 0x280 after carry) →
    ∃ out, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Lp.OwnerFundedCallsKept o carry (Lp.CreditedTo W t o 0
        (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0 site.context.recipient))
        (fun w => TokenState (seeds ++ listed) B.token U w K ∧
        deltaCount w ≤ 1) g0 d0 g1 d1 W a t 0 0 0 rword out.world) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get
        PoolManager.countSlotU256 = 0 := by
  intro child childCaller childRec childPacket childWorld spawned childFloor books payments keepsAt
  obtain ⟨_, floorBound, _⟩ := within.floor_bounds hgas
  have prefixM := within.1
  have floorBound' :
      21471 + M + (841 + (650 + Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1)) ≤ except64th (except64th (G - 4258) - 1190) := by
    exact floorBound
  have enough : 75573 ≤ child.message.gas := by
    have grant := (Lp.removalGrant within hgas callbackFloor).trans childFloor
    omega
  obtain ⟨receipt, noCalls, same, bounded⟩ := Lp.callback_zeroModify_settleQuiet (o := o) (access := access) hmgr quiet
    notStatic packet fork (fun e => notHook (childCaller.symm.trans e)) childRec childPacket childWorld spawned enough books
  obtain ⟨⟨siteGas, tracked, stage0, stage1, sites⟩, tariffs⟩ := payments _ ⟨_, _, _, receipt⟩
  have keeps := keepsAt _ ⟨_, _, _, receipt⟩
  have split := except64th_le (site.state.machine.gasLeft - access)
  have sum : child.checkpoint.gasLeft + child.message.gas =
      (site.state.machine.gasLeft - (except64th (site.state.machine.gasLeft - access) + access)) +
        except64th (site.state.machine.gasLeft - access) := rfl
  have reserve : 841 + 650 + Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1 + 75573 ≤
      child.checkpoint.gasLeft + child.message.gas := by
    rw [sum]
    omega
  have width : child.checkpoint.gasLeft + child.message.gas + 347400 < 2 ^ 256 := by
    rw [sum]
    omega
  obtain ⟨upperFits, lowerFits, upperOK, lowerOK⟩ := zeroModifyReply_checks same
  refine Lp.pair_finishRemovalKeptOfSeen (o := o) (record := Lp.CreditedTo W t o 0
        (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0 site.context.recipient))
    packet token fork siteGas apart
    member0 tokenMember pending pending0 admitted tokenOutside firstPays tokenPays rules posted
    (fun first => ⟨first, childCaller, ?_⟩)
    script receipt noCalls upperFits lowerFits upperOK lowerOK (lanesMeet_zero _)
    ((Nat.add_le_add_left bounded _).trans reserve) width tracked
    (by rw [childWorld]; exact layout) (by rw [childWorld]; exact covered)
    (by rw [childWorld]; exact zero) (by rw [childWorld]; exact code) (by rw [childWorld]; exact firstAt)
    stage0 stage1 sites keeps tariffs
  rw [same]
  have R := Lp.modifyWords (W := W) (t := t) (x := 0) childCaller childRec childPacket
  have state : child.checkpoint.world.state = W.state :=
    (congrArg World.state childWorld).trans (Lp.callbackWorld_state W a o)
  have F := R.feeReads_at state
  obtain ⟨_, _, fits0, fits1, _⟩ := books
  obtain ⟨high, low, _⟩ := F.word fits0 fits1 rfl
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [Lp.owedFor, Lp.principal_zero, Nat.zero_add]
    exact (balanceDeltaPart_word _).1.trans high
  · rw [Lp.owedFor, Lp.principal_zero, Nat.zero_add]
    exact (balanceDeltaPart_word _).2.trans low

/-- `Lp.zeroRemoval_fundedAtKept` with no carry. -/
theorem Lp.zeroRemoval_fundedAt {root : CallMade} {W : World} {a r rword : Address} {t : U256}
    {site : Frame.Running} {access cbGas G g0 g1 d0 d1 : Nat}
    {B0 B : RuleBook} {seeds listed : List Bytes} {U U0 : Int} {K K0 : Nat}
    (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    {M : Nat} {T0 : Nat} (within : Lp.ModifyWithin W a t 0 M)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1) ≤ G) (hG : G + 351900 < 2 ^ 256)
    (callbackFloor : except64th (except64th (G - 4258) - 1190) ≤ cbGas) (callbackLe : cbGas ≤ G)
    (siteLo : cbGas - 21371 ≤ site.state.machine.gasLeft)
    (siteHi : site.state.machine.gasLeft ≤ cbGas) (accessBound : access ≤ 100)
    (packet : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) rword)
    (req : Req site.context (Lp.vals W a t 0)) (flag : U256.and 0xff (Lp.vals W a t 0).info = 0)
    (paid : site.state.memory.size = 992) (notStatic : site.context.isStatic = false)
    (depth : 2 + max d0 d1 ≤ site.context.depthLeft)
    (token : (Lp.poolKey W t).currency1 = B.token.addr)
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member0 : deltaPre site.context.recipient (Lp.poolKey W t).currency0 ∈ seeds ++ listed)
    (tokenMember : deltaPre site.context.recipient B.token.addr ∈ seeds ++ listed)
    (pending : 0 ≤ U) (pending0 : 0 ≤ U0) (ours : Lp.Ours root.call.message.context) (admitted : Lp.Admits r)
    (tokenOutside : ∀ ctx : CallContext, ctx.recipient = B.token.addr → ¬ Lp.Ours ctx)
    (firstPays : Lp.FirstPaysOut (Lp.poolKey W t).currency0 B0 B r g0 d0 root.attempt) (tokenPays : TokenPaysOut B r g1 d1 root.attempt)
    (rules : KeepsRulesInside B root.attempt)
    (layout : ∀ b ∈ B.token.reads ++ B.allowanceReads,
      manager ≠ b ∧ (Lp.callbackWorld W a).state.Protected b)
    (covered : TokenState (seeds ++ listed) B.token U (Lp.callbackWorld W a) K)
    (zero : ∀ s, B.allowance (Lp.callbackWorld W a) manager s = 0)
    (code : ((Lp.callbackWorld W a).state.get B.token.addr).code.size ≠ 0)
    (firstAt : Lp.FirstAt (Lp.poolKey W t).currency0 B0 (seeds ++ listed) U0 K0 (Lp.callbackWorld W a)) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state (Lp.vals W a t 0)
      site.state.machine.gasLeft access
    child.message.context.caller = Posm.addr → child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t 0 →
    child.checkpoint.world = Lp.callbackWorld W a →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    except64th (cbGas - 21471) ≤ child.message.gas →
    Lp.ZeroModifyBooks W a t site access →
    (∀ after, (∃ delta fees charge, NegativeModifyCallbackReceipt site child delta fees after charge) →
      Lp.RemovalPaymentSiteAt T0 root W a t 0 0 0 r B0 B seeds site access after) →
    ∃ out, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Lp.WithdrawalFundedCalls (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0
        site.context.recipient) (fun w => TokenState (seeds ++ listed) B.token U w K ∧
        deltaCount w ≤ 1) g0 d0 g1 d1 W a t 0 0 0 rword) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get
        PoolManager.countSlotU256 = 0 := by
  intro child childCaller childRec childPacket childWorld spawned childFloor books payments
  obtain ⟨out, run, countZero⟩ := Lp.zeroRemoval_fundedAtKept (carry := fun _ => True) hmgr quiet
      (quiet.caller_ne rfl)
    within hgas hG callbackFloor callbackLe siteLo siteHi accessBound packet req.fork notStatic
    (Lp.posm_takesAfterRemoval req flag paid notStatic depth) token apart member0 tokenMember
      pending pending0 admitted tokenOutside
      (firstPays.answersAt ours) (fun _ found outside => tokenPays.at_raw_payment ours outside found)
      (rules.at_payment ours)
    layout covered zero code firstAt (fun _ _ _ => trivial) childCaller childRec childPacket childWorld spawned
    childFloor books payments (fun after _ => Lp.EtherTokenKeepSites.trivial site 0x280 after)
  exact ⟨out, run.mono fun _ kept => kept.posm.funded, countZero⟩

/-- **The funded, exact run of a zero-amount removal (fee collection), from the books.** As
`Lp.withdrawalUntil_negative_fundedExactOfBooks` at the amount `0`: the request's frame has one
run; on it the removal it opens returned as `Lp.RemovalExact` says for the amount `0`, and the
callback's own calls are funded rows. The walk's book conditions come from
`Lp.zeroModifyBooks_of_books`, the hash premise from `Lp.wordsApart_of_books`, and the funded
finish from `Lp.zeroRemoval_fundedAt`; the position holds liquidity (`holds`) and its fees owed
fit `int128` (`feesFit`). -/
theorem Lp.withdrawalUntil_zero_fundedExactOfBooksKept {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (recipient : Address)
    (deadline : Nat) {rword : Address} {g0 g1 d0 d1 : Nat}
    {S : List Bytes} {Gh : Proof.Ghost} {root : CallMade} {B0 B : RuleBook} {seeds listed : List Bytes}
    {U U0 : Int} {K K0 : Nat} {carry : World → Prop}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalUntil W t 0 rword deadline)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 d1 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (holds : 0 < Lp.liquidity W t)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} {T0 : Nat} (within : Lp.ModifyWithin W ctx.caller t 0 M)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1) ≤ G)
    (related : Proof.RelOn S W Gh) (positionListed : ∀ pre ∈ (Lp.position W t).readPre, pre ∈ S)
    (feesFit : ∀ i : Fin 2, Lp.feesOwed W t i < 2 ^ 127) (facts : Headline.LockFactsOn S W)
    (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre Posm.addr (Lp.poolKey W t).currency0 ∈ S)
    (tracked1 : deltaPre Posm.addr (Lp.poolKey W t).currency1 ∈ S)
    (lowerBitmap : bitmapPre (Lp.poolKey W t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W t).lo.val)
        (PoolManager.intW (Lp.poolKey W t).tickSpacing.val)).toInt ∈ S)
    (upperBitmap : bitmapPre (Lp.poolKey W t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W t).hi.val)
        (PoolManager.intW (Lp.poolKey W t).tickSpacing.val)).toInt ∈ S)
    (flag : U256.and 0xff (Lp.vals W ctx.caller t 0).info = 0)
    (token : (Lp.poolKey W t).currency1 = B.token.addr)
    (seedsApart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member0 : deltaPre Posm.addr (Lp.poolKey W t).currency0 ∈ seeds ++ listed)
    (tokenMember : deltaPre Posm.addr B.token.addr ∈ seeds ++ listed)
    (pending : 0 ≤ U) (pending0 : 0 ≤ U0) (ours : Lp.Ours root.call.message.context) (admitted : Lp.Admits recipient)
    (tokenOutside : ∀ c : CallContext, c.recipient = B.token.addr → ¬ Lp.Ours c)
    (firstPays : Lp.FirstPaysOut (Lp.poolKey W t).currency0 B0 B recipient g0 d0 root.attempt)
    (tokenPays : TokenPaysOut B recipient g1 d1 root.attempt)
    (rules : KeepsRulesInside B root.attempt)
    (layout : ∀ b ∈ B.token.reads ++ B.allowanceReads,
      manager ≠ b ∧ (Lp.callbackWorld W ctx.caller).state.Protected b)
    (covered : TokenState (seeds ++ listed) B.token U (Lp.callbackWorld W ctx.caller) K)
    (zero : ∀ s, B.allowance (Lp.callbackWorld W ctx.caller) manager s = 0)
    (code : ((Lp.callbackWorld W ctx.caller).state.get B.token.addr).code.size ≠ 0)
    (firstAt : Lp.FirstAt (Lp.poolKey W t).currency0 B0 (seeds ++ listed) U0 K0 (Lp.callbackWorld W ctx.caller))
    (payments : ∀ callback state site access after,
      Lp.NegativeRemovalSite W ctx G t 0 0 0 rword callback state site access →
      Lp.ActualCallback ⟨0, ctx, s⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
          (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access) delta fees after charge) →
      Lp.RemovalPaymentSiteAt T0 root W ctx.caller t 0 0 0 recipient B0 B seeds site access after)
    (posted : ∀ w key, carry w → carry (PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key))
    (kept : ∀ callback state site access after,
      Lp.NegativeRemovalSite W ctx G t 0 0 0 rword callback state site access →
      Lp.ActualCallback ⟨0, ctx, s⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
          (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access) delta fees after charge) →
      Lp.EtherTokenKeepSites site 0x280 after carry) :
    ∃ out, ∃ run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out))),
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world ∧
      Lp.RemovalOpensThen W ctx t 0 0 0 (Lp.currency W t 0) (Lp.currency W t 1) rword
        (fun removal _ => Lp.RemovalExact W t 0 removal) (CallView.tried run) ∧
      Lp.WithdrawalEnvelopeCalls ctx (fun items => ∃ wc, out.world.state = wc.state ∧
        Lp.WithdrawalFundedCallsKept carry (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0
        Posm.addr) (fun w =>
        TokenState (seeds ++ listed) B.token U w K ∧ deltaCount w ≤ 1) g0 d0 g1 d1 W ctx.caller t 0 0 0
        rword wc items) (CallView.calls (CallView.tried run)) := by
  have apart : Lp.WordsApart W t :=
    Lp.wordsApart_of_books related positionListed holds preApart lowerBitmap upperBitmap
  obtain ⟨outerMinimum, floorBound, _⟩ := within.floor_bounds hgas
  have prefixM := within.1
  have floorBound' :
      21471 + M + (841 + (650 + Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1)) ≤
        except64th (except64th (G - 4258) - 1190) := by
    exact floorBound
  have callbackMinimum : 21471 ≤ except64th (except64th (G - 4258) - 1190) := by omega
  have keeps : ∃ out, RunKeeps ⟨0, ctx, s⟩ (.ok (.finished [] out))
      (Lp.WithdrawalEnvelopeCalls ctx (fun items => ∃ wc, out.world.state = wc.state ∧
        Lp.WithdrawalFundedCallsKept carry (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0
        Posm.addr) (fun w =>
        TokenState (seeds ++ listed) B.token U w K ∧ deltaCount w ≤ 1) g0 d0 g1 d1 W ctx.caller t 0 0 0
        rword wc items)) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world := by
    refine Lp.withdrawalUntil_finishesWithCallbackKeepsTo W t 0 rword deadline
      hcode hfork hcd hlive hdl hstatic (by omega) hrec hlock hlocked hmgr hposm hfresh hwarm outerMinimum
      (by omega) ?_
    intro callback state rec code' caller value static depth block packet saved callbackFloor
      callbackLe width fresh mgrWarm actual
    have cbFork : callback.message.context.block.fork ∈ managerForks := by rwa [block]
    have cbMin : 21471 ≤ callback.message.gas := callbackMinimum.trans callbackFloor
    obtain ⟨site, callbackWalk, atCall, context, siteLo, siteHi, access, accessBound,
        spawned, childFloor, childRec, childPacket, childWorld, script⟩ :=
      Lp.posm_ownerRemoves (W := W) (T0 := T0) (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1)
        ctx.caller t 0 rword code' cbFork packet value static (by omega) rec caller hside (Nat.zero_le _)
        hmgr fresh mgrWarm cbMin width flag
    change site.context = callback.message.context at context
    have sitePacket : site.context.calldata =
        Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) rword := by
      rw [context]
      exact packet
    have fork : WalkRules site.context.block.fork := by
      rw [context]
      exact managerForks_walkRules cbFork
    have siteRec : site.context.recipient = Posm.addr := by rw [context]; exact rec
    have books := Lp.zeroModifyBooks_of_books (a := ctx.caller) (access := access)
      (by decide +kernel : Posm.addr ≠ manager) holds related
      positionListed feesFit facts hlocked preApart tracked0 tracked1 sitePacket
      siteRec childRec childPacket childWorld
    have atSite : Lp.NegativeRemovalSite W ctx G t 0 0 0 rword callback state site access :=
      ⟨rec, code', caller, value, static, depth, block, packet, saved, callbackFloor, callbackLe, fresh,
        callbackWalk.map Subtype.val, atCall, context, siteLo, siteHi.trans callbackLe, accessBound,
        spawned, childWorld⟩
    obtain ⟨out, tail, countZero⟩ := Lp.zeroRemoval_fundedAtKept hmgr quiet
      (quiet.caller_ne rfl) within hgas hG callbackFloor
      callbackLe siteLo siteHi accessBound sitePacket fork (by rw [context]; exact static)
      script token seedsApart (by rw [siteRec]; exact member0)
      (by rw [siteRec]; exact tokenMember) pending pending0 admitted tokenOutside
      (firstPays.answersAt ours) (fun _ found outside => tokenPays.at_raw_payment ours outside found)
      (rules.at_payment ours) layout covered zero code firstAt posted siteRec childRec childPacket childWorld spawned
      childFloor books (fun after receipt => payments callback state site access after atSite actual receipt)
      (fun after receipt => kept callback state site access after atSite actual receipt)
    obtain ⟨walk⟩ := callbackWalk
    rw [siteRec] at tail
    exact ⟨out, RunKeeps.prefix walk (tail.mono fun _ h => h.posm),
      by simpa only [managerWord_toAddress] using countZero⟩
  obtain ⟨out, ⟨run, calls⟩, size, cleared, locked⟩ := keeps
  have hg : 32744 ≤ G := by
    have floor := (within.floor_bounds hgas).1
    omega
  refine ⟨out, run, size, cleared, locked, ?_, calls⟩
  refine Lp.withdrawalUntil_tried_opensThen _ W t 0 rword deadline hcode hfork hcd hlive hdl
    hstatic (by omega) hrec hlock hlocked hmgr hposm hside (Nat.zero_le _) hfresh hwarm hg (by omega) ?_
    run
  intro callback state site access cr raw C before child rec code' caller value static depth block
    packet saved callbackFloor callbackLe fresh walk atCall context siteLo siteHi accessBound spawned
    childFloor childCaller childRec childPacket childWorld entered c
  have sitePacket : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) rword := by
    rw [context]
    exact packet
  have request : PositionManager.GasCallback.Req site.context (Lp.vals W ctx.caller t 0) := by
    rw [context]
    exact Lp.callback_req W ctx.caller t 0 _ _ rword code' (by rw [block]; exact hfork) packet
      value caller
  have books := Lp.zeroModifyBooks_of_books (a := ctx.caller) (access := access)
      (by decide +kernel : Posm.addr ≠ manager) holds related
    positionListed feesFit facts hlocked preApart tracked0 tracked1 sitePacket
    childCaller childRec childPacket childWorld
  obtain ⟨delta, fees, gas, meter, after, sub, trail, res, exactly, tie, _⟩ :=
    Lp.ZeroModifyBooks.exact apart sitePacket childCaller childRec childPacket childWorld books
      (Lp.zeroModifyBooks_returns hmgr quiet within hgas callbackFloor (by rw [context]; exact static)
        sitePacket request childFloor childCaller childRec childPacket childWorld books entered c)
  exact ⟨delta, fees, gas, meter, after, sub, trail, res, exactly, tie⟩

/-- `Lp.withdrawalUntil_zero_fundedExactOfBooksKept` with no carry. -/
theorem Lp.withdrawalUntil_zero_fundedExactOfBooks {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (recipient : Address)
    (deadline : Nat) {rword : Address} {g0 g1 d0 d1 : Nat}
    {S : List Bytes} {Gh : Proof.Ghost} {root : CallMade} {B0 B : RuleBook} {seeds listed : List Bytes}
    {U U0 : Int} {K K0 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalUntil W t 0 rword deadline)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 d1 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (holds : 0 < Lp.liquidity W t)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} {T0 : Nat} (within : Lp.ModifyWithin W ctx.caller t 0 M)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1) ≤ G)
    (related : Proof.RelOn S W Gh) (positionListed : ∀ pre ∈ (Lp.position W t).readPre, pre ∈ S)
    (feesFit : ∀ i : Fin 2, Lp.feesOwed W t i < 2 ^ 127) (facts : Headline.LockFactsOn S W)
    (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre Posm.addr (Lp.poolKey W t).currency0 ∈ S)
    (tracked1 : deltaPre Posm.addr (Lp.poolKey W t).currency1 ∈ S)
    (lowerBitmap : bitmapPre (Lp.poolKey W t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W t).lo.val)
        (PoolManager.intW (Lp.poolKey W t).tickSpacing.val)).toInt ∈ S)
    (upperBitmap : bitmapPre (Lp.poolKey W t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W t).hi.val)
        (PoolManager.intW (Lp.poolKey W t).tickSpacing.val)).toInt ∈ S)
    (flag : U256.and 0xff (Lp.vals W ctx.caller t 0).info = 0)
    (token : (Lp.poolKey W t).currency1 = B.token.addr)
    (seedsApart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member0 : deltaPre Posm.addr (Lp.poolKey W t).currency0 ∈ seeds ++ listed)
    (tokenMember : deltaPre Posm.addr B.token.addr ∈ seeds ++ listed)
    (pending : 0 ≤ U) (pending0 : 0 ≤ U0) (ours : Lp.Ours root.call.message.context) (admitted : Lp.Admits recipient)
    (tokenOutside : ∀ c : CallContext, c.recipient = B.token.addr → ¬ Lp.Ours c)
    (firstPays : Lp.FirstPaysOut (Lp.poolKey W t).currency0 B0 B recipient g0 d0 root.attempt)
    (tokenPays : TokenPaysOut B recipient g1 d1 root.attempt)
    (rules : KeepsRulesInside B root.attempt)
    (layout : ∀ b ∈ B.token.reads ++ B.allowanceReads,
      manager ≠ b ∧ (Lp.callbackWorld W ctx.caller).state.Protected b)
    (covered : TokenState (seeds ++ listed) B.token U (Lp.callbackWorld W ctx.caller) K)
    (zero : ∀ s, B.allowance (Lp.callbackWorld W ctx.caller) manager s = 0)
    (code : ((Lp.callbackWorld W ctx.caller).state.get B.token.addr).code.size ≠ 0)
    (firstAt : Lp.FirstAt (Lp.poolKey W t).currency0 B0 (seeds ++ listed) U0 K0 (Lp.callbackWorld W ctx.caller))
    (payments : ∀ callback state site access after,
      Lp.NegativeRemovalSite W ctx G t 0 0 0 rword callback state site access →
      Lp.ActualCallback ⟨0, ctx, s⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
          (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access) delta fees after charge) →
      Lp.RemovalPaymentSiteAt T0 root W ctx.caller t 0 0 0 recipient B0 B seeds site access after) :
    ∃ out, ∃ run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out))),
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world ∧
      Lp.RemovalOpensThen W ctx t 0 0 0 (Lp.currency W t 0) (Lp.currency W t 1) rword
        (fun removal _ => Lp.RemovalExact W t 0 removal) (CallView.tried run) ∧
      Lp.WithdrawalEnvelopeCalls ctx (Lp.WithdrawalFundedCalls
        (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0 Posm.addr) (fun w =>
        TokenState (seeds ++ listed) B.token U w K ∧ deltaCount w ≤ 1) g0 d0 g1 d1 W ctx.caller t 0 0 0
        rword) (CallView.calls (CallView.tried run)) := by
  obtain ⟨out, run, size, cleared, locked, opens, calls⟩ :=
    Lp.withdrawalUntil_zero_fundedExactOfBooksKept (carry := fun _ => True) t recipient deadline
      hcode hfork hcd hlive hdl hstatic hdepth hrec hlock hlocked hmgr hposm hside holds quiet hfresh hwarm hG
      within hgas related positionListed feesFit facts preApart tracked0 tracked1 lowerBitmap upperBitmap flag
      token seedsApart member0 tokenMember pending pending0 ours admitted tokenOutside firstPays
      tokenPays rules layout covered zero code firstAt payments (fun _ _ _ => trivial)
      (fun _ _ site _ after _ _ _ => Lp.EtherTokenKeepSites.trivial site 0x280 after)
  refine ⟨out, run, size, cleared, locked, opens, ?_⟩
  exact CallView.CallsAre.mono (.cons (fun _ _ ⟨a1, a2, a3, inner⟩ =>
    ⟨a1, a2, a3, CallView.CallsAre.mono (.cons (fun _ _ ⟨b1, b2, b3, _, _, q⟩ =>
      ⟨b1, b2, b3, q.funded⟩) .nil) inner⟩) .nil) calls

end Blanc.V4

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback (modifyChild NegativeModifyCallbackReceipt)

/-- **The withdrawal join from the request's frame at the amount zero (fee collection)**, with
the per-site premises discharged. As `withdrawal_join_of_frame_books` for `ask.amount = 0`: the
funded envelope and the exact removal come from `Lp.withdrawalUntil_zero_fundedExactOfBooks`;
in place of the positive amount's `hx`, `hpart` and `owedFits` it takes that the position holds
liquidity (`holds`) and that its fees owed fit `int128` (`feesFit`). Every other premise is the
positive join's, read at the amount `0`. -/
theorem withdrawal_join_of_frame_books_zero {f : Frame} {root : CallMade} {s : Frame.State}
    {G : Nat} {W : World} {books : RuleBooks} {held : Holding} {ask : Ask} {S seeds : List Bytes}
    {Gh : Proof.Ghost} {K K0 g0 d0 gas depth : Nat} {rword : Address} (deadline : Nat)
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
    (endpoints : ∀ (removal : CallMade) (w' : World), liquidityCallsIn root.kept = [removal] →
      removal.call.start = Lp.callbackWorld W root.call.message.context.caller →
      Lp.RemovedExactly removal.call.start held.t ask.amount removal.after →
      Lp.RecordFlagKept removal.call.start held.t removal.after →
      (∃ G, Proof.RelOn (seeds ++ [deltaPre Posm.addr held.pool.currency0,
        deltaPre Posm.addr books.forCurrency1.token.addr]) removal.after G) →
      ReturnsTo root.call.result w' → Lp.WithdrawalEndpoints held ask removal w') :
    (WithdrawnIn books held ask root.call.result root.kept ∧ Lp.RemovalCallIs held ask W root.kept) ∧
      ∃ out, Nonempty (Frame.Run ⟨0, f.message.context, s⟩ (.exit (.ok (.finished [] out)))) := by
  rcases ask with ⟨amount, recipient, payGas⟩
  dsimp only at hzero
  subst hzero
  have ctxEq : root.call.message.context = f.message.context := by rw [message]
  have tokenMember : deltaPre Posm.addr books.forCurrency1.token.addr ∈
      seeds ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr] :=
    List.mem_append_right _ (.tail _ (.head _))
  obtain ⟨out, run, _, cleared, locked, opens, recorded⟩ :=
    Lp.withdrawalUntil_zero_fundedExactOfBooks (g1 := gas) (d1 := depth) (U := 0) (U0 := 0) (K0 := K0)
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
      zero code (by rw [pool]; exact firstAt) payments
  have prot : W.state.Protected Posm.addr := by
    refine .inr ?_
    change (W.state.getCode Posm.addr).size ≠ 0
    rw [hposm]
    decide +kernel
  -- Keep the exact exit so a forwarding caller can resume with the actual reply.
  refine ⟨?_, out, ⟨run⟩⟩
  obtain ⟨returns, inside⟩ := back out run cleared locked
  rw [← inside, ← ctxEq] at opens recorded
  rw [pool] at recorded
  exact withdrawal_join (by rw [ctxEq]; exact ⟨hrec, hcode⟩) token pool
    (paid.mono fun sender => ⟨sender.trans (by rw [ctxEq]), prot⟩) apart
    recorded opens (le_refl 0) tokenMember pays (le_refl 0) (List.mem_append_right _ (.head _)) (fun _ => firstPays)
    returns prot fun removal only start removed kept related =>
      endpoints removal out.world only start removed kept related returns

/-- **The minima where the request starts, from `MinimaMet`.** A removal among what was tried
that starts in the callback's world for a request starting in `W` reads the ask's minima against
the principal at `W`, the form the request walk takes. -/
theorem minima_of_minimaMet {held : Holding} {ask : Ask} {run : Item} (met : MinimaMet held ask run)
    {c : CallMade} (mem : c ∈ liquidityCallsIn run) {W : World} {a : Address}
    (start : c.call.start = Lp.callbackWorld W a) :
    ask.min0.val ≤ Lp.principal W held.t ask.amount 0 ∧
      ask.min1.val ≤ Lp.principal W held.t ask.amount 1 := by
  have h := met c mem
  rw [start, Lp.principal_callbackWorld, Lp.principal_callbackWorld] at h
  exact h

/-- **The withdrawal join from the request's frame, for any amount** up to the position's
liquidity, the position holding liquidity, with the per-site premises discharged:
`withdrawal_join_of_frame_books` for a positive amount and `withdrawal_join_of_frame_books_zero`
for the amount `0` (where what is owed is the fees owed, `Lp.owed_zero`). -/
theorem withdrawal_join_of_frame_books_any {min0 min1 : Nat} {f : Frame} {root : CallMade} {s : Frame.State}
    {G : Nat} {W : World} {books : RuleBooks} {held : Holding} {ask : Ask} {S seeds : List Bytes}
    {Gh : Proof.Ghost} {K K0 g0 d0 gas depth : Nat} {rword : Address} (deadline : Nat)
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
    (endpoints : ∀ (removal : CallMade) (w' : World), liquidityCallsIn root.kept = [removal] →
      removal.call.start = Lp.callbackWorld W root.call.message.context.caller →
      Lp.RemovedExactly removal.call.start held.t ask.amount removal.after →
      Lp.RecordFlagKept removal.call.start held.t removal.after →
      (∃ G, Proof.RelOn (seeds ++ [deltaPre Posm.addr held.pool.currency0,
        deltaPre Posm.addr books.forCurrency1.token.addr]) removal.after G) →
      ReturnsTo root.call.result w' → Lp.WithdrawalEndpoints held ask removal w') :
    (WithdrawnIn books held ask root.call.result root.kept ∧ Lp.RemovalCallIs held ask W root.kept) ∧
      ∃ out, Nonempty (Frame.Run ⟨0, f.message.context, s⟩ (.exit (.ok (.finished [] out)))) := by
  rcases Nat.eq_zero_or_pos ask.amount with hzero | hx
  · obtain ⟨rfl, rfl⟩ := Lp.minima_zero hzero minima
    refine withdrawal_join_of_frame_books_zero deadline message back hcode hfork hcd
      hlive hdl hstatic hdepth hrec hlock hlocked hmgr hposm hside hzero holds unsubscribed quiet
      hfresh hwarm hG within hgas related positionListed (fun i => ?_) facts preApart tracked0 tracked1
      lowerBitmap upperBitmap seedsApart layout covered zero code firstAt token pool paid
      apart firstPays pays rules payments endpoints
    rw [← Lp.owed_zero, ← hzero]
    exact owedFits i
  · exact withdrawal_join_of_frame_books deadline message back hcode hfork hcd hlive
      hdl hstatic hdepth hrec hlock hlocked hmgr hposm hside hx hpart unsubscribed quiet minima hfresh hwarm hG
      within hgas related positionListed owedFits facts preApart tracked0 tracked1 lowerBitmap upperBitmap
      seedsApart layout covered zero code firstAt token pool paid apart firstPays pays
      rules payments endpoints

end Blanc.V4.Headline
