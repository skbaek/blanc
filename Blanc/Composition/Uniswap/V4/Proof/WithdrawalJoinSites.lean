import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoin
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRemovalCallback
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalBooksZero
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalZeroCallbackReceipt
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalExactSlots

/-!
# The withdrawal join with the per-site premises discharged

The request walk (`Lp.withdrawalUntil_negative_fundedExact`) takes, at each actual modification
site of the request's callback, the removal's accounting conditions (`core`) and the callback's
funded finish (`funded`). Here both are produced at the site the walk reaches:

* `core` by `Lp.negativeModifyCore_of_books`, from the books' facts at the world the request
  starts in (a ghost related to it over preimages `S` that list the position's, the lock facts,
  apartness of `S` with the constants, the two deltas of the position manager tracked);
* the hash premise `Lp.WordsApart` by `Lp.wordsApart_of_preApart`, over the same `S` with the two
  bitmap words' preimages;
* `funded` by `Lp.pair_finishRemoval`, fed by the removal's receipt
  (`Lp.callback_negativeModify_settleKeepFeesQuiet`), the walk's site facts and gas arithmetic,
  the token's state at the callback's world, the payout rules, and what the site still owes the
  two takes (`Lp.RemovalPaymentSite`).
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4 Headline
open PositionManager.GasCallback
open PositionManager.GasToCall (managerWord)
open PoolManager.GasModify (cw)

/-- The calls from this point of the owner's callback are in the scope of
the outside-code assumptions. Only the manager's own calls need to be followed. -/
def Lp.OwnerScope (seenAt : CallMade → Prop) (site : Frame.Running) : Prop :=
  ∀ e (run : Frame.Run site (.exit e)) (c : CallMade),
    CallView.Item.call c.call c.inside c.after ∈ ownCalls (CallView.tried run) → seenAt c

/-- **What the actual removal site still owes the callback's two takes**, for the world `after`
the removal returns in: the site's gas measure fits 63 bits, the removal child's frames are
tracked by the seeds, each take's stage holds at `after`, and the two positive takes are the
payments recorded at the reached transfers. -/
def Lp.OwnerPaymentSite (seenAt : CallMade → Prop) (o : Address)
    (W : World) (a : Address) (t : U256) (x min0 min1 : Nat)
    (r : Address) (B0 B : RuleBook) (seeds : List Bytes) (site : Frame.Running) (access : Nat)
    (after : World) : Prop :=
  let ctx := site.context
  let selected := takePairRecipient ctx after (cw ctx 0x264)
  (site.state.machine.gasMeasure < 2 ^ 63 ∧ selected = r.toU256 ∧ Lp.OwnerScope seenAt site) ∧
    Lp.TransferTracked seeds (modifyChild ctx (Lp.callbackWorld W a o) site.state
      (Lp.valsWith W a t x min0 min1)
      site.state.machine.gasLeft access) ∧
    TakePairStage ctx after (cw ctx 0x224) selected ∧ TakePairStage ctx after (cw ctx 0x244) selected ∧
    Lp.EtherTokenPaymentSitesAt seenAt site 0x280 after seeds B0 B r

/-- The payment sites in a position manager withdrawal. -/
abbrev Lp.RemovalPaymentSite (root : CallMade) :=
  Lp.OwnerPaymentSite (Lp.inWithdrawal root) Posm.addr

/-- **What the removal site owes the two takes, with the first take's send charged at most
`T0`**: `Lp.RemovalPaymentSite`, and the pair's tariffs (`PairTariffs`) at the world the removal
returned in. -/
def Lp.OwnerPaymentSiteAt (T0 : Nat) (seenAt : CallMade → Prop) (o : Address)
    (W : World) (a : Address) (t : U256)
    (x min0 min1 : Nat) (r : Address) (B0 B : RuleBook) (seeds : List Bytes) (site : Frame.Running)
    (access : Nat) (after : World) : Prop :=
  Lp.OwnerPaymentSite seenAt o W a t x min0 min1 r B0 B seeds site access after ∧
    PairTariffs site 0x280 (cw site.context 0x224) (cw site.context 0x244)
      (takePairRecipient site.context after (cw site.context 0x264)) after T0 36600

/-- The deployed position manager's two payment sites with the first tariff fixed. -/
abbrev Lp.RemovalPaymentSiteAt (T0 : Nat) (root : CallMade) :=
  Lp.OwnerPaymentSiteAt T0 (Lp.inWithdrawal root) Posm.addr

/-- The owner who reached the removal, the two signed amounts in its reply
and the funding facts at the world in which they were credited. -/
def Lp.CreditedTo (W : World) (t : U256) (o r : Address) (x : Nat) (F : World → Prop)
    (site : Frame.Running) (delta : U256) (after : World) : Prop :=
  F after ∧ site.context.recipient = o ∧
    takePairRecipient site.context after (cw site.context 0x264) = r.toU256 ∧
    ∀ i : Fin 2, balanceDeltaPart delta.toNat i = (Lp.owedFor W t o x i : Int)

/-- Retain the funding information for the position manager's outer call. -/
theorem Lp.OwnerFundedCallsKept.posm {W : World} {a r recipient : Address} {t : U256} {x min0 min1 : Nat}
    {carry F P : World → Prop} {g0 d0 g1 d1 : Nat} {final : World} {items : List CallView.Item}
    (record : Lp.OwnerFundedCallsKept Posm.addr carry (Lp.CreditedTo W t Posm.addr recipient x F) P
      g0 d0 g1 d1 W a t x min0 min1 r final items) :
    Lp.WithdrawalFundedCallsKept carry F P g0 d0 g1 d1 W a t x min0 min1 r final items :=
  let ⟨site, access, after, middle, delta, fees, first, rest⟩ := record
  ⟨site, access, after, middle, delta, fees, first.1, rest⟩

private theorem ownerPaid_of_funded {W : World} {a o r rword : Address} {t : U256}
    {x min0 min1 g0 d0 g1 d1 K0 K : Nat} {U0 U : Int} {B0 B : RuleBook} {S : List Bytes}
    {carry : World → Prop} {final : World} {seenAt : CallMade → Prop}
    {start : Frame.Running} {e : Except Fault Frame.Exit}
    (token : (Lp.poolKey W t).currency1 = B.token.addr)
    (pending : 0 ≤ U) (pending0 : 0 ≤ U0)
    (member : deltaPre o B.token.addr ∈ S)
    (member0 : deltaPre o (Lp.poolKey W t).currency0 ∈ S)
    (outside : ∀ c : CallContext, c.recipient = B.token.addr → ¬ Lp.Ours c)
    (answers : Lp.FirstAnswersAt seenAt (Lp.poolKey W t).currency0 B0 B r g0 d0)
    (pays : ∀ c, seenAt c → ¬ Lp.Ours c.call.message.context → TransferAnswers B r g1 d1 c)
    (scope : Lp.OwnerScope seenAt start)
    (run : RunKeeps start e
      (Lp.OwnerFundedCallsKept o carry (Lp.CreditedTo W t o r x
        (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B S U0 K0 o))
        (fun w => TokenState S B.token U w K ∧ deltaCount w ≤ 1)
        g0 d0 g1 d1 W a t x min0 min1 rword final)) :
    RunKeeps start e (fun items =>
      Lp.OwnerFundedCallsKept o carry (Lp.CreditedTo W t o r x
        (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B S U0 K0 o))
        (fun w => TokenState S B.token U w K ∧ deltaCount w ≤ 1)
        g0 d0 g1 d1 W a t x min0 min1 rword final items ∧
      OwnerPaid ⟨B0, B⟩ (Lp.poolKey W t) r (Lp.owedFor W t o x) items) := by
  obtain ⟨actual, record⟩ := run
  refine ⟨actual, record, ?_⟩
  obtain ⟨_, _, _, _, _, _, ⟨first, owner, chosen, amounts⟩, second, _, rows⟩ := record
  exact ownerRows_paid (books := ⟨B0, B⟩) rows owner chosen amounts (scope e actual)
    token first second pending pending0 member member0 outside answers pays

/-- Every site's sends are within the worst tariff. -/
theorem Lp.RemovalPaymentSite.worst {root : CallMade} {W : World} {a : Address} {t : U256}
    {x min0 min1 : Nat} {r : Address} {B0 B : RuleBook} {seeds : List Bytes} {site : Frame.Running}
    {access : Nat} {after : World}
    (h : Lp.RemovalPaymentSite root W a t x min0 min1 r B0 B seeds site access after) :
    Lp.RemovalPaymentSiteAt 36600 root W a t x min0 min1 r B0 B seeds site access after :=
  ⟨h, PairTariffs.worst _ _ _ _ _ _⟩

/-- **The removal's principal meets minima at most the principal.** When the two lanes of a
packed difference hold the principal of the amount on each side (`Lp.principal`), minima at most
those principals pass the deployed slippage check. -/
theorem Lp.lanesMeet_of_principal {packed : U256} {W : World} {t : U256} {x min0 min1 : Nat}
    (lanes : (packed.arithmeticShiftRight 128).toNat % 2 ^ 128 = Lp.principal W t x 0 ∧
      (U256.signextend 0xf packed).toNat % 2 ^ 128 = Lp.principal W t x 1)
    (minima : min0 ≤ Lp.principal W t x 0 ∧ min1 ≤ Lp.principal W t x 1) :
    LanesMeet packed min0.toU256 min1.toU256 := by
  refine lanesMeet_of_le ?_ ?_
  · rw [lanes.1, U256.toNat_toU256, Nat.lowBits_eq]
    exact (Nat.mod_le _ _).trans ((Nat.mod_le _ _).trans minima.1)
  · rw [lanes.2, U256.toNat_toU256, Nat.lowBits_eq]
    exact (Nat.mod_le _ _).trans ((Nat.mod_le _ _).trans minima.2)

/-- **The callback's funded finish at the actual removal site.** At the removal `CALL` of a
withdrawal's callback (its request, its call data, memory, depth and gas window, the child's
caller, recipient, call data and checkpoint world, the child's grant), with the removal's
accounting conditions (`core`), the token's state at the callback's world, the payout rules, and
what the site owes the two takes (`payments`): the callback finishes with the manager's count
zero, its calls being funded rows. -/
theorem Lp.negativeRemoval_fundedAtKept {seenAt : CallMade → Prop} {W : World} {a o r rword : Address} {t : U256}
    {x min0 min1 : Nat} {site : Frame.Running} {access cbGas G g0 g1 d0 d1 : Nat}
    {B0 B : RuleBook} {seeds listed : List Bytes} {U U0 : Int} {K K0 : Nat} {carry : World → Prop}
    (hx : 0 < x) (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (notHook : o ≠ (Lp.poolKey W t).hooks) (wordsApart : Lp.WordsApart W t o)
    (minima : min0 ≤ Lp.principal W t x 0 ∧ min1 ≤ Lp.principal W t x 1)
    {M : Nat} {T0 : Nat} (within : Lp.ModifyWithin W a t x M o)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1) ≤ G) (hG : G + 351900 < 2 ^ 256)
    (callbackFloor : except64th (except64th (G - 4258) - 1190) ≤ cbGas) (callbackLe : cbGas ≤ G)
    (siteLo : cbGas - 21371 ≤ site.state.machine.gasLeft)
    (siteHi : site.state.machine.gasLeft ≤ cbGas) (accessBound : access ≤ 100)
    (packet : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) rword)
    (fork : WalkRules site.context.block.fork) (notStatic : site.context.isStatic = false)
    (script : Lp.TakesAfterRemoval site (Lp.valsWith W a t x min0 min1)
      (modifyChild site.context (Lp.callbackWorld W a o) site.state
        (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access) T0 g0 g1 d0 d1)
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
    let child := modifyChild site.context (Lp.callbackWorld W a o) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    child.message.context.caller = o → child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t x →
    child.checkpoint.world = Lp.callbackWorld W a o →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    except64th (cbGas - 21471) ≤ child.message.gas →
    Lp.NegativeModifyCore (o := o) W a t x min0 min1 site access (fun _ _ _ _ => True) →
    (∀ after, (∃ delta fees charge, NegativeModifyCallbackReceipt site child delta fees after charge) →
      Lp.OwnerPaymentSiteAt T0 seenAt o W a t x min0 min1 r B0 B seeds site access after) →
    (∀ after, (∃ delta fees charge, NegativeModifyCallbackReceipt site child delta fees after charge) →
      Lp.EtherTokenKeepSites site 0x280 after carry) →
    Lp.OwnerScope seenAt site ∧
    ∃ out, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Lp.OwnerFundedCallsKept o carry (Lp.CreditedTo W t o r x
        (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0 site.context.recipient))
        (fun w => TokenState (seeds ++ listed) B.token U w K ∧
        deltaCount w ≤ 1) g0 d0 g1 d1 W a t x min0 min1 rword out.world) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get
        PoolManager.countSlotU256 = 0 := by
  intro child childCaller childRec childPacket childWorld spawned childFloor core payments keepsAt
  obtain ⟨_, floorBound, _⟩ := within.floor_bounds hgas
  have prefixM := within.1
  have floorBound' :
      21471 + M + (841 + (650 + Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1)) ≤ except64th (except64th (G - 4258) - 1190) := by
    exact floorBound
  have enough : M ≤ child.message.gas := (Lp.removalGrant within hgas callbackFloor).trans childFloor
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, delta, fees, _, accrued, receipt,
      quietCalls, upperFits, lowerFits, upperOK, lowerOK, _, _, _, _, _, _, ⟨⟨_, amounts, principal⟩, _⟩⟩ :=
    Lp.callback_negativeModify_settleKeepFeesQuietKept (o := o) hx hmgr quiet notStatic packet fork
      (fun e => notHook (childCaller.symm.trans e)) childRec childPacket childWorld spawned
      within.1 enough (within.budget childCaller childRec childPacket childWorld)
      (Lp.NegativeModifyCore.exact hx wordsApart packet childCaller childRec childPacket childWorld core)
  have paid := amounts delta receipt.2.1 receipt.2.2.1
  have meet := Lp.lanesMeet_of_principal (principal delta fees receipt.2.1 receipt.2.2.1 accrued) minima
  obtain ⟨after, charge, receipt⟩ :
      ∃ after charge, Blanc.Lift.UniswapV4.PositionManager.GasCallback.NegativeModifyCallbackReceiptAt
        M site child delta fees after charge :=
    ⟨_, _, receipt⟩
  have receipt' := receipt.receipt within.2.1
  obtain ⟨⟨⟨siteGas, chosen, scope⟩, tracked, stage0, stage1, sites⟩, tariffs⟩ := payments after ⟨delta, fees, charge, receipt'⟩
  have keeps := keepsAt after ⟨delta, fees, charge, receipt'⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, chargeBound⟩ := id receipt
  have split := except64th_le (site.state.machine.gasLeft - access)
  have sum : child.checkpoint.gasLeft + child.message.gas =
      (site.state.machine.gasLeft - (except64th (site.state.machine.gasLeft - access) + access)) +
        except64th (site.state.machine.gasLeft - access) := rfl
  have reserve : 841 + 650 + Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1 + charge ≤
      child.checkpoint.gasLeft + child.message.gas := by
    rw [sum]
    omega
  have width : child.checkpoint.gasLeft + child.message.gas + 347400 < 2 ^ 256 := by
    rw [sum]
    omega
  refine ⟨scope, ?_⟩
  refine Lp.pair_finishRemovalKeptOfSeen (o := o) (record := Lp.CreditedTo W t o r x
        (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0 site.context.recipient))
    packet token fork siteGas apart
    member0 tokenMember pending pending0 admitted tokenOutside firstPays tokenPays rules posted
    (fun first => ⟨first, childCaller, chosen, paid⟩)
    script receipt' quietCalls upperFits lowerFits upperOK lowerOK meet reserve width tracked
    (by rw [childWorld]; exact layout) (by rw [childWorld]; exact covered)
    (by rw [childWorld]; exact zero) (by rw [childWorld]; exact code) (by rw [childWorld]; exact firstAt)
    stage0 stage1 sites keeps tariffs

/-- `Lp.negativeRemoval_fundedAtKept` with no carry. -/
theorem Lp.negativeRemoval_fundedAt {root : CallMade} {W : World} {a r rword : Address} {t : U256}
    {x min0 min1 : Nat} {site : Frame.Running} {access cbGas G g0 g1 d0 d1 : Nat}
    {B0 B : RuleBook} {seeds listed : List Bytes} {U U0 : Int} {K K0 : Nat}
    (hx : 0 < x) (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t)) (wordsApart : Lp.WordsApart W t)
    (minima : min0 ≤ Lp.principal W t x 0 ∧ min1 ≤ Lp.principal W t x 1)
    {M : Nat} {T0 : Nat} (within : Lp.ModifyWithin W a t x M)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1) ≤ G) (hG : G + 351900 < 2 ^ 256)
    (callbackFloor : except64th (except64th (G - 4258) - 1190) ≤ cbGas) (callbackLe : cbGas ≤ G)
    (siteLo : cbGas - 21371 ≤ site.state.machine.gasLeft)
    (siteHi : site.state.machine.gasLeft ≤ cbGas) (accessBound : access ≤ 100)
    (packet : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) rword)
    (req : Req site.context (Lp.valsWith W a t x min0 min1))
    (flag : U256.and 0xff (Lp.valsWith W a t x min0 min1).info = 0)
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
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    child.message.context.caller = Posm.addr → child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t x →
    child.checkpoint.world = Lp.callbackWorld W a →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    except64th (cbGas - 21471) ≤ child.message.gas →
    Lp.NegativeModifyCore W a t x min0 min1 site access (fun _ _ _ _ => True) →
    (∀ after, (∃ delta fees charge, NegativeModifyCallbackReceipt site child delta fees after charge) →
      Lp.RemovalPaymentSiteAt T0 root W a t x min0 min1 r B0 B seeds site access after) →
    ∃ out, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Lp.WithdrawalFundedCalls (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0
        site.context.recipient) (fun w => TokenState (seeds ++ listed) B.token U w K ∧
        deltaCount w ≤ 1) g0 d0 g1 d1 W a t x min0 min1 rword) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get
        PoolManager.countSlotU256 = 0 := by
  intro child childCaller childRec childPacket childWorld spawned childFloor core payments
  obtain ⟨_, out, run, countZero⟩ := Lp.negativeRemoval_fundedAtKept (carry := fun _ => True) hx hmgr quiet
      (quiet.caller_ne rfl)
    wordsApart minima within hgas hG callbackFloor callbackLe siteLo siteHi accessBound packet req.fork notStatic
    (Lp.posm_takesAfterRemoval req flag paid notStatic depth) token apart member0 tokenMember
      pending pending0 admitted tokenOutside
      (firstPays.answersAt ours) (fun _ found outside => tokenPays.at_raw_payment ours outside found)
      (rules.at_payment ours)
    layout covered zero code firstAt (fun _ _ _ => trivial) childCaller childRec childPacket childWorld spawned
    childFloor core payments (fun after _ => Lp.EtherTokenKeepSites.trivial site 0x280 after)
  exact ⟨out, run.mono fun _ kept => kept.posm.funded, countZero⟩

/-- **`Lp.WordsApart` from the books' preimages.** Over preimages `S` that list the position's
and the two bitmap words' its range's ticks flip, apart with the constants, the removal's words
are apart; the range's ticks differ because the books hold the position with liquidity. -/
theorem Lp.wordsApart_of_books {S : List Bytes} {Gh : Proof.Ghost} {W : World} {t : U256} {o : Address}
    (related : Proof.RelOn S W Gh) (listed : ∀ pre ∈ (Lp.positionFor W t o).readPre, pre ∈ S)
    (holds : 0 < positionLiquidity W (Lp.positionFor W t o)) (preApart : Proof.PreApart (S ++ constantPres))
    (lowerBitmap : bitmapPre (Lp.poolKey W t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W t).lo.val)
        (PoolManager.intW (Lp.poolKey W t).tickSpacing.val)).toInt ∈ S)
    (upperBitmap : bitmapPre (Lp.poolKey W t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W t).hi.val)
        (PoolManager.intW (Lp.poolKey W t).tickSpacing.val)).toInt ∈ S) :
    Lp.WordsApart W t o := by
  have booked := positionBooked_of_relOn related listed holds
  have inS : ∀ pre ∈ (Lp.positionFor W t o).readPre, pre ∈ S ++ constantPres :=
    fun pre h => List.mem_append_left _ (listed pre h)
  refine Lp.wordsApart_of_preApart (o := o) preApart
    (inS _ (.tail _ (.head _))) (inS _ (.tail _ (.tail _ (.head _))))
    (inS _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (inS _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (List.mem_append_left _ lowerBitmap) (List.mem_append_left _ upperBitmap) ?_
  intro same
  have order := booked.range.1
  rw [same] at order
  exact Int.lt_irrefl _ order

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
    Lp.OwnerScope seenAt site ∧
    ∃ out, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Lp.OwnerFundedCallsKept o carry (Lp.CreditedTo W t o r 0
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
  obtain ⟨⟨⟨siteGas, chosen, scope⟩, tracked, stage0, stage1, sites⟩, tariffs⟩ := payments _ ⟨_, _, _, receipt⟩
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
  refine ⟨scope, ?_⟩
  refine Lp.pair_finishRemovalKeptOfSeen (o := o) (record := Lp.CreditedTo W t o r 0
        (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0 site.context.recipient))
    packet token fork siteGas apart
    member0 tokenMember pending pending0 admitted tokenOutside firstPays tokenPays rules posted
    (fun first => ⟨first, childCaller, chosen, ?_⟩)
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

/-- At the actual callback entry the owner first offers the removal and
continues on any admissible reply. The manager proves what that reply is,
funds the two payments and obtains an encoded return with a zero count. -/
theorem Lp.ownerRemoval_funded {ctx : CallContext} {callback : Frame} {state : Frame.State}
    {ownerCode : ByteArray} {o : Address} {seenAt : CallMade → Prop}
    {G : Nat} {W : World} {t : U256} {x : Nat} {recipient rword : Address}
    {min0 min1 g0 g1 d0 d1 : Nat}
    {S : List Bytes} {Gh : Proof.Ghost} {B0 B : RuleBook} {seeds listed : List Bytes}
    {U U0 : Int} {K K0 : Nat} {carry : World → Prop}
    (hfork : ctx.block.fork ∈ managerForks) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (separate : o ≠ manager)
    (holds : 0 < positionLiquidity W (Lp.positionFor W t o))
    (hpart : x ≤ positionLiquidity W (Lp.positionFor W t o))
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t)) (notHook : o ≠ (Lp.poolKey W t).hooks)
    (minima : min0 ≤ Lp.principal W t x 0 ∧ min1 ≤ Lp.principal W t x 1)
    (hG : G + 351900 < 2 ^ 256)
    {M : Nat} {T0 : Nat} (within : Lp.ModifyWithin W ctx.caller t x M o)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1) ≤ G)
    (related : Proof.RelOn S W Gh) (positionListed : ∀ pre ∈ (Lp.positionFor W t o).readPre, pre ∈ S)
    (owedFits : ∀ i : Fin 2, Lp.owedFor W t o x i < 2 ^ 127) (facts : Headline.LockFactsOn S W)
    (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre o (Lp.poolKey W t).currency0 ∈ S)
    (tracked1 : deltaPre o (Lp.poolKey W t).currency1 ∈ S)
    (apart : Lp.WordsApart W t o)
    (token : (Lp.poolKey W t).currency1 = B.token.addr)
    (seedsApart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member0 : deltaPre o (Lp.poolKey W t).currency0 ∈ seeds ++ listed)
    (tokenMember : deltaPre o B.token.addr ∈ seeds ++ listed)
    (pending : 0 ≤ U) (pending0 : 0 ≤ U0) (admitted : Lp.Admits recipient)
    (tokenOutside : ∀ c : CallContext, c.recipient = B.token.addr → ¬ Lp.Ours c)
    (firstPays : Lp.FirstAnswersAt seenAt (Lp.poolKey W t).currency0 B0 B recipient g0 d0)
    (tokenPays : ∀ c, seenAt c → ¬ Lp.Ours c.call.message.context → TransferAnswers B recipient g1 d1 c)
    (rules : Lp.PaymentRulesAt seenAt B)
    (layout : ∀ b ∈ B.token.reads ++ B.allowanceReads,
      manager ≠ b ∧ (Lp.callbackWorld W ctx.caller o).state.Protected b)
    (covered : TokenState (seeds ++ listed) B.token U (Lp.callbackWorld W ctx.caller o) K)
    (zero : ∀ s, B.allowance (Lp.callbackWorld W ctx.caller o) manager s = 0)
    (code : ((Lp.callbackWorld W ctx.caller o).state.get B.token.addr).code.size ≠ 0)
    (firstAt : Lp.FirstAt (Lp.poolKey W t).currency0 B0 (seeds ++ listed) U0 K0 (Lp.callbackWorld W ctx.caller o))
    (rec : callback.message.context.recipient = o)
    (installed : callback.message.context.code = ownerCode)
    (caller : callback.message.context.caller = manager)
    (value : callback.message.context.value = 0)
    (static : callback.message.context.isStatic = false)
    (depth : callback.message.context.depthLeft = ctx.depthLeft - 2)
    (block : callback.message.context.block = ctx.block)
    (packet : callback.message.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) rword)
    (saved : callback.checkpoint.world = Lp.callbackWorld W ctx.caller o)
    (callbackFloor : except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas)
    (callbackLe : callback.message.gas ≤ G)
    (fresh : Sh (Lp.callbackWorld W ctx.caller o) state [] Memory.empty callback.message.gas 0)
    (owner : Lp.OwnerRemoves ⟨0, callback.message.context, state⟩ (Lp.callbackWorld W ctx.caller o)
      (Lp.valsWith W ctx.caller t x min0 min1) (Lp.modifyCalldata W t x)
      callback.message.gas T0 g0 g1 d0 d1)
    (payments : ∀ site access after,
      Lp.NegativeRemovalSite W ctx G t x min0 min1 rword callback state site access o ownerCode →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W ctx.caller o) site.state
          (Lp.valsWith W ctx.caller t x min0 min1) site.state.machine.gasLeft access) delta fees after charge) →
      Lp.OwnerPaymentSiteAt T0 seenAt o W ctx.caller t x min0 min1 recipient B0 B seeds site access after)
    (posted : ∀ w key, carry w → carry (PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key))
    (kept : ∀ site access after,
      Lp.NegativeRemovalSite W ctx G t x min0 min1 rword callback state site access o ownerCode →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W ctx.caller o) site.state
          (Lp.valsWith W ctx.caller t x min0 min1) site.state.machine.gasLeft access) delta fees after charge) →
      Lp.EtherTokenKeepSites site 0x280 after carry) :
    ∃ out, RunKeeps ⟨0, callback.message.context, state⟩
      (.ok (.finished PositionManager.GasCallback.modifyLiquiditiesUnlockReply out))
      (fun items => Lp.OwnerFundedCallsKept o carry (Lp.CreditedTo W t o recipient x
        (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0 o))
        (fun w => TokenState (seeds ++ listed) B.token U w K ∧ deltaCount w ≤ 1)
        g0 d0 g1 d1 W ctx.caller t x min0 min1 rword out.world items ∧
        OwnerPaid ⟨B0, B⟩ (Lp.poolKey W t) recipient (Lp.owedFor W t o x) items) ∧
      (out.world.transientStorage.getD manager .empty).get PoolManager.countSlotU256 = 0 := by
  have cbFork : callback.message.context.block.fork ∈ managerForks := by rwa [block]
  obtain ⟨site, callbackWalk, atCall, context, siteLo, siteHi, access, accessBound,
    spawned, childFloor, childRec, childPacket, childWorld, script⟩ := owner
  change site.context = callback.message.context at context
  have sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) rword := by
    rw [context]
    exact packet
  have fork : WalkRules site.context.block.fork := by
    rw [context]
    exact managerForks_walkRules cbFork
  have siteRec : site.context.recipient = o := by rw [context]; exact rec
  have atSite : Lp.NegativeRemovalSite W ctx G t x min0 min1 rword callback state site access o ownerCode :=
    ⟨rec, installed, caller, value, static, depth, block, packet, saved, callbackFloor, callbackLe, fresh,
      callbackWalk.map Subtype.val, atCall, context, siteLo, siteHi.trans callbackLe, accessBound,
      spawned, childWorld⟩
  obtain ⟨walk⟩ := callbackWalk
  have paymentSites := fun after => payments site access after atSite
  have keptSites := fun after => kept site access after atSite
  have notStatic : site.context.isStatic = false := by rw [context]; exact static
  have member : deltaPre site.context.recipient (Lp.poolKey W t).currency0 ∈ seeds ++ listed := by
    rw [siteRec]
    exact member0
  by_cases hzero : x = 0
  · obtain ⟨rfl, rfl⟩ := Lp.minima_zero hzero minima
    subst x
    have feesFit : ∀ i, Lp.feesFor W t o i < 2 ^ 127 := by
      intro i
      have fit := owedFits i
      rwa [Lp.owedFor, Lp.principal_zero, Nat.zero_add] at fit
    have books := Lp.zeroModifyBooks_of_books (a := ctx.caller) (access := access)
      separate holds related positionListed feesFit facts hlocked preApart tracked0 tracked1 sitePacket
      siteRec childRec childPacket childWorld
    obtain ⟨scope, out, tail, countZero⟩ := Lp.zeroRemoval_fundedAtKept hmgr quiet notHook
      within hgas hG callbackFloor callbackLe siteLo siteHi accessBound sitePacket fork notStatic
      script token seedsApart member (by rw [siteRec]; exact tokenMember) pending pending0 admitted
      tokenOutside firstPays tokenPays rules layout covered zero code firstAt posted siteRec childRec
      childPacket childWorld spawned childFloor books paymentSites keptSites
    rw [siteRec] at tail
    have paid := ownerPaid_of_funded token pending pending0 tokenMember member0 tokenOutside
      firstPays tokenPays scope tail
    exact ⟨out, RunKeeps.prefix walk paid, by simpa only [managerWord_toAddress] using countZero⟩
  · have hx := Nat.pos_of_ne_zero hzero
    have core := Lp.negativeModifyCore_of_books (a := ctx.caller) (access := access)
      separate hx hpart related positionListed owedFits facts hlocked preApart tracked0 tracked1
      apart sitePacket siteRec childRec childPacket childWorld
    obtain ⟨scope, out, tail, countZero⟩ := Lp.negativeRemoval_fundedAtKept hx hmgr quiet notHook
      apart minima within hgas hG callbackFloor callbackLe siteLo siteHi accessBound sitePacket fork notStatic
      script token seedsApart member (by rw [siteRec]; exact tokenMember) pending pending0 admitted
      tokenOutside firstPays tokenPays rules layout covered zero code firstAt posted siteRec childRec
      childPacket childWorld spawned childFloor core paymentSites keptSites
    rw [siteRec] at tail
    have paid := ownerPaid_of_funded token pending pending0 tokenMember member0 tokenOutside
      firstPays tokenPays scope tail
    exact ⟨out, RunKeeps.prefix walk paid, by simpa only [managerWord_toAddress] using countZero⟩

/-- **Manager withdrawal for the owner who called unlock.** At actual entry the
owner offers the removal and follows the two conditional takes. The manager
executes that callback and returns locked, retaining its ordered payments.
Any liquidity change after the removal is outside this conclusion. -/
theorem Lp.manager_withdrawal {ctx : CallContext} {f : Frame}
    {ownerCode : ByteArray} {o : Address} {seenAt : CallMade → Prop}
    {G : Nat} {W : World} {t : U256} {x : Nat} {recipient rword : Address}
    {min0 min1 g0 g1 d0 d1 : Nat}
    {S : List Bytes} {Gh : Proof.Ghost} {B0 B : RuleBook} {seeds listed : List Bytes}
    {U U0 : Int} {K K0 : Nat} {carry : World → Prop}
    (hfork : ctx.block.fork ∈ managerForks) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (separate : o ≠ manager)
    (holds : 0 < positionLiquidity W (Lp.positionFor W t o))
    (hpart : x ≤ positionLiquidity W (Lp.positionFor W t o))
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t)) (notHook : o ≠ (Lp.poolKey W t).hooks)
    (minima : min0 ≤ Lp.principal W t x 0 ∧ min1 ≤ Lp.principal W t x 1)
    (hG : G + 351900 < 2 ^ 256)
    {M : Nat} {T0 : Nat} (within : Lp.ModifyWithin W ctx.caller t x M o)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1) ≤ G)
    (related : Proof.RelOn S W Gh) (positionListed : ∀ pre ∈ (Lp.positionFor W t o).readPre, pre ∈ S)
    (owedFits : ∀ i : Fin 2, Lp.owedFor W t o x i < 2 ^ 127) (facts : Headline.LockFactsOn S W)
    (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre o (Lp.poolKey W t).currency0 ∈ S)
    (tracked1 : deltaPre o (Lp.poolKey W t).currency1 ∈ S)
    (apart : Lp.WordsApart W t o)
    (token : (Lp.poolKey W t).currency1 = B.token.addr)
    (seedsApart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member0 : deltaPre o (Lp.poolKey W t).currency0 ∈ seeds ++ listed)
    (tokenMember : deltaPre o B.token.addr ∈ seeds ++ listed)
    (pending : 0 ≤ U) (pending0 : 0 ≤ U0) (admitted : Lp.Admits recipient)
    (tokenOutside : ∀ c : CallContext, c.recipient = B.token.addr → ¬ Lp.Ours c)
    (firstPays : Lp.FirstAnswersAt seenAt (Lp.poolKey W t).currency0 B0 B recipient g0 d0)
    (tokenPays : ∀ c, seenAt c → ¬ Lp.Ours c.call.message.context → TransferAnswers B recipient g1 d1 c)
    (rules : Lp.PaymentRulesAt seenAt B)
    (layout : ∀ b ∈ B.token.reads ++ B.allowanceReads,
      manager ≠ b ∧ (Lp.callbackWorld W ctx.caller o).state.Protected b)
    (covered : TokenState (seeds ++ listed) B.token U (Lp.callbackWorld W ctx.caller o) K)
    (zero : ∀ s, B.allowance (Lp.callbackWorld W ctx.caller o) manager s = 0)
    (code : ((Lp.callbackWorld W ctx.caller o).state.get B.token.addr).code.size ≠ 0)
    (firstAt : Lp.FirstAt (Lp.poolKey W t).currency0 B0 (seeds ++ listed) U0 K0 (Lp.callbackWorld W ctx.caller o))
    (unlock : Lp.OwnerUnlock f ctx G W o ownerCode t x min0 min1
      (Lp.currency W t 0) (Lp.currency W t 1) rword)
    (owner : ∀ (callback : Frame) (state : Frame.State),
      callback.message.context.recipient = o →
      callback.message.context.code = ownerCode →
      callback.message.context.caller = manager →
      callback.message.context.value = 0 →
      callback.message.context.isStatic = false →
      callback.message.context.depthLeft = ctx.depthLeft - 2 →
      callback.message.context.block = ctx.block →
      callback.message.context.calldata =
        Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) rword →
      callback.checkpoint.world = Lp.callbackWorld W ctx.caller o →
      except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas →
      callback.message.gas ≤ G →
      callback.message.gas < 2 ^ 256 →
      Sh (Lp.callbackWorld W ctx.caller o) state [] Memory.empty callback.message.gas 0 →
      manager ∈ state.accessedAddresses →
      Lp.OwnerEntry f callback state →
      Lp.OwnerRemoves ⟨0, callback.message.context, state⟩ (Lp.callbackWorld W ctx.caller o)
        (Lp.valsWith W ctx.caller t x min0 min1) (Lp.modifyCalldata W t x)
        callback.message.gas T0 g0 g1 d0 d1)
    (payments : ∀ callback state, Lp.OwnerEntry f callback state → ∀ site access after,
      Lp.NegativeRemovalSite W ctx G t x min0 min1 rword callback state site access o ownerCode →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W ctx.caller o) site.state
          (Lp.valsWith W ctx.caller t x min0 min1) site.state.machine.gasLeft access) delta fees after charge) →
      Lp.OwnerPaymentSiteAt T0 seenAt o W ctx.caller t x min0 min1 recipient B0 B seeds site access after)
    (posted : ∀ w key, carry w → carry (PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key))
    (kept : ∀ callback state, Lp.OwnerEntry f callback state → ∀ site access after,
      Lp.NegativeRemovalSite W ctx G t x min0 min1 rword callback state site access o ownerCode →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W ctx.caller o) site.state
          (Lp.valsWith W ctx.caller t x min0 min1) site.state.machine.gasLeft access) delta fees after charge) →
      Lp.EtherTokenKeepSites site 0x280 after carry) :
    ∃ running out, enter f = .run running ∧
      RunKeeps running (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
        (Lp.OwnerCallbackKept (fun wc items => Lp.OwnerFundedCallsKept o carry (Lp.CreditedTo W t o recipient x
        (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0 o))
        (fun w => TokenState (seeds ++ listed) B.token U w K ∧ deltaCount w ≤ 1)
        g0 d0 g1 d1 W ctx.caller t x min0 min1 rword wc items ∧
        OwnerPaid ⟨B0, B⟩ (Lp.poolKey W t) recipient (Lp.owedFor W t o x) items) out.world) ∧
      Locked out.world := by
  refine unlock.finish ?_
  intro callback state rec installed caller value static depth block packet saved lower upper width
    fresh warm actual
  have script := owner callback state rec installed caller value static depth block packet saved lower upper
    width fresh warm actual
  exact Lp.ownerRemoval_funded (ctx := ctx) (callback := callback) (state := state)
    hfork hlocked hmgr separate holds hpart quiet notHook minima hG within hgas related positionListed
    owedFits facts preApart tracked0 tracked1 apart token seedsApart member0 tokenMember pending pending0
    admitted tokenOutside firstPays tokenPays rules layout covered zero code firstAt rec installed caller
    value static depth block packet saved lower upper fresh script (payments callback state actual) posted
    (kept callback state actual)

/-- **The funded, exact run of a removal of a positive amount, from the books.** As
`Lp.withdrawalUntil_negative_fundedExact`, with its per-site `core` produced by
`Lp.negativeModifyCore_of_books`, its hash premise `Lp.WordsApart` by `Lp.wordsApart_of_books`,
and its per-site `funded` by `Lp.negativeRemoval_fundedAt`: from the books at `W`, the token's
state at the callback's world, the payout rules under `root`, and what each actual removal site
owes the two takes (`payments`). -/
theorem Lp.withdrawalUntil_negative_fundedExactOfBooksKept {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (x : Nat) (recipient : Address)
    (deadline : Nat) {rword : Address} {min0 min1 g0 g1 d0 d1 : Nat}
    {S : List Bytes} {Gh : Proof.Ghost} {root : CallMade} {B0 B : RuleBook} {seeds listed : List Bytes}
    {U U0 : Int} {K K0 : Nat} {carry : World → Prop}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalWith W t x deadline min0 min1 rword)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 d1 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (hx : 0 < x) (hpart : x ≤ Lp.liquidity W t)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (minima : min0 ≤ Lp.principal W t x 0 ∧ min1 ≤ Lp.principal W t x 1)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} {T0 : Nat} (within : Lp.ModifyWithin W ctx.caller t x M)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1) ≤ G)
    (related : Proof.RelOn S W Gh) (positionListed : ∀ pre ∈ (Lp.position W t).readPre, pre ∈ S)
    (owedFits : ∀ i : Fin 2, Lp.owed W t x i < 2 ^ 127) (facts : Headline.LockFactsOn S W)
    (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre Posm.addr (Lp.poolKey W t).currency0 ∈ S)
    (tracked1 : deltaPre Posm.addr (Lp.poolKey W t).currency1 ∈ S)
    (lowerBitmap : bitmapPre (Lp.poolKey W t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W t).lo.val)
        (PoolManager.intW (Lp.poolKey W t).tickSpacing.val)).toInt ∈ S)
    (upperBitmap : bitmapPre (Lp.poolKey W t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W t).hi.val)
        (PoolManager.intW (Lp.poolKey W t).tickSpacing.val)).toInt ∈ S)
    (flag : U256.and 0xff (Lp.valsWith W ctx.caller t x min0 min1).info = 0)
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
      Lp.NegativeRemovalSite W ctx G t x min0 min1 rword callback state site access →
      Lp.ActualCallback ⟨0, ctx, s⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
          (Lp.valsWith W ctx.caller t x min0 min1) site.state.machine.gasLeft access) delta fees after charge) →
      Lp.RemovalPaymentSiteAt T0 root W ctx.caller t x min0 min1 recipient B0 B seeds site access after)
    (posted : ∀ w key, carry w → carry (PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key))
    (kept : ∀ callback state site access after,
      Lp.NegativeRemovalSite W ctx G t x min0 min1 rword callback state site access →
      Lp.ActualCallback ⟨0, ctx, s⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
          (Lp.valsWith W ctx.caller t x min0 min1) site.state.machine.gasLeft access) delta fees after charge) →
      Lp.EtherTokenKeepSites site 0x280 after carry) :
    ∃ out, ∃ run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out))),
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world ∧
      Lp.RemovalOpensThen W ctx t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) rword
        (fun removal _ => Lp.RemovalExact W t x removal) (CallView.tried run) ∧
      Lp.WithdrawalEnvelopeCalls ctx (fun items => ∃ wc, out.world.state = wc.state ∧
        Lp.WithdrawalFundedCallsKept carry (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0
        Posm.addr) (fun w =>
        TokenState (seeds ++ listed) B.token U w K ∧ deltaCount w ≤ 1) g0 d0 g1 d1 W ctx.caller t x min0 min1
        rword wc items) (CallView.calls (CallView.tried run)) := by
  have apart : Lp.WordsApart W t := Lp.wordsApart_of_books related positionListed
    (Nat.lt_of_lt_of_le hx hpart) preApart lowerBitmap upperBitmap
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
        TokenState (seeds ++ listed) B.token U w K ∧ deltaCount w ≤ 1) g0 d0 g1 d1 W ctx.caller t x min0 min1
        rword wc items)) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world := by
    refine Lp.withdrawalUntil_finishesWithUnlock W t x rword deadline
      hcode hfork hcd hlive hdl hstatic (by omega) hrec hlock hlocked hmgr hposm hfresh hwarm outerMinimum
      (by omega) ?_
    intro f unlock reached
    have holds := Nat.lt_of_lt_of_le hx hpart
    have fits : ∀ i, Lp.owedFor W t Posm.addr x i < 2 ^ 127 := owedFits
    obtain ⟨entered, out, entry, run, locked⟩ := Lp.manager_withdrawal
      hfork hlocked hmgr (by decide +kernel : Posm.addr ≠ manager)
      holds hpart quiet (quiet.caller_ne rfl) minima hG within hgas related positionListed
      fits facts preApart tracked0 tracked1 apart token seedsApart member0 tokenMember
      pending pending0 admitted tokenOutside (firstPays.answersAt ours)
      (fun _ found outside => tokenPays.at_raw_payment ours outside found)
      (rules.at_payment ours) layout covered zero code firstAt unlock (by
      intro callback state rec code' caller value static depth block packet saved callbackFloor
        callbackLe width fresh mgrWarm actual
      have cbFork : callback.message.context.block.fork ∈ managerForks := by rwa [block]
      have cbMin : 21471 ≤ callback.message.gas := callbackMinimum.trans callbackFloor
      exact Lp.posm_ownerRemoves (W := W) (T0 := T0) (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1)
          ctx.caller t x rword code' cbFork packet value static (by omega) rec caller hside hpart
          hmgr fresh mgrWarm cbMin width flag)
      (fun cb st actual site access after here => payments cb st site access after here (reached.actual actual))
      posted (fun cb st actual site access after here => kept cb st site access after here (reached.actual actual))
    refine ⟨entered, out, entry, run.mono ?_, locked⟩
    intro items records
    exact CallView.CallsAre.mono (.cons (fun _ _ ⟨ran, ok, witness, wc, state, record⟩ =>
      ⟨ran, ok, witness, wc, state, record.1.posm⟩) .nil) records
  obtain ⟨out, ⟨run, calls⟩, size, cleared, locked⟩ := keeps
  have hg : 32744 ≤ G := by
    have floor := (within.floor_bounds hgas).1
    omega
  refine ⟨out, run, size, cleared, locked, ?_, calls⟩
  refine Lp.withdrawalUntil_tried_opensThen _ W t x rword deadline hcode hfork hcd hlive hdl
    hstatic (by omega) hrec hlock hlocked hmgr hposm hside hpart hfresh hwarm hg (by omega) ?_ run
  intro callback state site access cr raw C before child rec code' caller value static depth block
    packet saved callbackFloor callbackLe fresh walk atCall context siteLo siteHi accessBound spawned
    childFloor childCaller childRec childPacket childWorld entered c
  have sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) rword := by
    rw [context]
    exact packet
  have accounting := Lp.negativeModifyCore_of_books (a := ctx.caller) (access := access)
      (by decide +kernel : Posm.addr ≠ manager) hx hpart
    related positionListed owedFits facts hlocked preApart tracked0 tracked1 apart sitePacket
    childCaller childRec childPacket childWorld
  have request : PositionManager.GasCallback.Req site.context (Lp.valsWith W ctx.caller t x min0 min1) := by
    rw [context]
    exact Lp.callback_reqWith W ctx.caller t x min0 min1 _ _ rword code' (by rw [block]; exact hfork) packet
      value caller
  have enough : M ≤ child.message.gas := (Lp.removalGrant within hgas callbackFloor).trans childFloor
  have kept := Lp.callback_negativeModify_settleKeepAt hx hmgr quiet (by rw [context]; exact static)
    sitePacket request childCaller childRec childPacket childWorld spawned within.1 enough (within.budget childCaller childRec childPacket childWorld)
    (Lp.NegativeModifyCore.exact hx apart sitePacket childCaller childRec childPacket childWorld
      accounting)
  unfold Lp.NegativeModifyCore at kept
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tl⟩ := kept
  obtain ⟨delta, fees, _, receipt, _, _, _, _, _, _, _, _, _, ⟨exactly, tie, _⟩, _⟩ := tl
  obtain ⟨_, cred0, cred1, _, running, out', G', meter, sub, trail, entered', ⟨modRun⟩, settled, _⟩ :=
    receipt
  cases entered.symm.trans entered'
  cases Frame.Run.exit_unique c modRun
  exact ⟨delta, fees, _, meter, _, sub, trail, settled, exactly, tie delta cred0 cred1⟩

/-- `Lp.withdrawalUntil_negative_fundedExactOfBooksKept` with no carry. -/
theorem Lp.withdrawalUntil_negative_fundedExactOfBooks {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (x : Nat) (recipient : Address)
    (deadline : Nat) {rword : Address} {min0 min1 g0 g1 d0 d1 : Nat}
    {S : List Bytes} {Gh : Proof.Ghost} {root : CallMade} {B0 B : RuleBook} {seeds listed : List Bytes}
    {U U0 : Int} {K K0 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalWith W t x deadline min0 min1 rword)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 d1 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (hx : 0 < x) (hpart : x ≤ Lp.liquidity W t)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (minima : min0 ≤ Lp.principal W t x 0 ∧ min1 ≤ Lp.principal W t x 1)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} {T0 : Nat} (within : Lp.ModifyWithin W ctx.caller t x M)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1) ≤ G)
    (related : Proof.RelOn S W Gh) (positionListed : ∀ pre ∈ (Lp.position W t).readPre, pre ∈ S)
    (owedFits : ∀ i : Fin 2, Lp.owed W t x i < 2 ^ 127) (facts : Headline.LockFactsOn S W)
    (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre Posm.addr (Lp.poolKey W t).currency0 ∈ S)
    (tracked1 : deltaPre Posm.addr (Lp.poolKey W t).currency1 ∈ S)
    (lowerBitmap : bitmapPre (Lp.poolKey W t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W t).lo.val)
        (PoolManager.intW (Lp.poolKey W t).tickSpacing.val)).toInt ∈ S)
    (upperBitmap : bitmapPre (Lp.poolKey W t)
      (PoolManager.flipWordPos (PoolManager.intW (Lp.position W t).hi.val)
        (PoolManager.intW (Lp.poolKey W t).tickSpacing.val)).toInt ∈ S)
    (flag : U256.and 0xff (Lp.valsWith W ctx.caller t x min0 min1).info = 0)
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
      Lp.NegativeRemovalSite W ctx G t x min0 min1 rword callback state site access →
      Lp.ActualCallback ⟨0, ctx, s⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
          (Lp.valsWith W ctx.caller t x min0 min1) site.state.machine.gasLeft access) delta fees after charge) →
      Lp.RemovalPaymentSiteAt T0 root W ctx.caller t x min0 min1 recipient B0 B seeds site access after) :
    ∃ out, ∃ run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out))),
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world ∧
      Lp.RemovalOpensThen W ctx t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) rword
        (fun removal _ => Lp.RemovalExact W t x removal) (CallView.tried run) ∧
      Lp.WithdrawalEnvelopeCalls ctx (Lp.WithdrawalFundedCalls
        (Lp.FirstOK (Lp.poolKey W t).currency0 B0 B (seeds ++ listed) U0 K0 Posm.addr) (fun w =>
        TokenState (seeds ++ listed) B.token U w K ∧ deltaCount w ≤ 1) g0 d0 g1 d1 W ctx.caller t x min0 min1
        rword) (CallView.calls (CallView.tried run)) := by
  obtain ⟨out, run, size, cleared, locked, opens, calls⟩ :=
    Lp.withdrawalUntil_negative_fundedExactOfBooksKept (carry := fun _ => True) t x recipient deadline
      hcode hfork hcd hlive hdl hstatic hdepth hrec hlock hlocked hmgr hposm hside hx hpart quiet minima hfresh hwarm hG
      within hgas related positionListed owedFits facts preApart tracked0 tracked1 lowerBitmap upperBitmap flag
      token seedsApart member0 tokenMember pending pending0 ours admitted tokenOutside firstPays
      tokenPays rules layout covered zero code firstAt payments (fun _ _ _ => trivial)
      (fun _ _ site _ after _ _ _ => Lp.EtherTokenKeepSites.trivial site 0x280 after)
  refine ⟨out, run, size, cleared, locked, opens, ?_⟩
  exact CallView.CallsAre.mono (.cons (fun _ _ ⟨a1, a2, a3, inner⟩ =>
    ⟨a1, a2, a3, CallView.CallsAre.mono (.cons (fun _ _ ⟨b1, b2, b3, _, _, q⟩ =>
      ⟨b1, b2, b3, q.funded⟩) .nil) inner⟩) .nil) calls

/-- A position with no subscriber has its record word's notification byte clear: the flag the
callback reads. -/
theorem Lp.flag_of_hasSubscriber {W : World} {a : Address} {t : U256} {x min0 min1 : Nat}
    (h : Lp.hasSubscriber W t = false) : U256.and 0xff (Lp.valsWith W a t x min0 min1).info = 0 := by
  have hinfo := Posm.info_eq W t
  unfold Lp.hasSubscriber bits at h
  rw [hinfo] at h
  apply U256.toNat_inj
  rw [U256.toNat_and]
  change 255 &&& (Posm.word W (keccakTwoWords t 0x9)).toNat = 0
  rw [Nat.and_comm, show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simpa only [pow_zero, Nat.div_one, ne_eq, decide_eq_false_iff_not, Decidable.not_not] using h

end Blanc.V4

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback (modifyChild NegativeModifyCallbackReceipt)

/-- **The withdrawal join from the request's frame, with the per-site premises discharged** (a
positive amount, no subscriber). The request walk's per-site `core` and `funded` and its hash
premise `Lp.WordsApart` are produced by
`Lp.withdrawalUntil_negative_fundedExactOfBooks`, the seed bookkeeping fixed (no outer pending
amount; the position manager's two deltas listed after the seeds), and the subscriber flag read
off `Lp.hasSubscriber`. Still taken:

* public parts of the headline: the pool as read, currency 1 the token (`token`, `pool`), the
  request's recipient word `rword` resolving to `ask.recipient` (`paid`: plainly, or as the
  sender's alias with the sender paid), the token neither contract, the two payout rules (`firstPays` for
  currency 0, ether or a token) and the token's rules inside the call (`CurrenciesBehave`);
* the request's minima at most the principal of the amount at `W` (`minima`; from `MinimaMet` by
  `minima_of_minimaMet`), which the callback's slippage check reads;
* the books at `W` (a ghost related to `W` over preimages `S` listing the position's and its two
  bitmap words', the lock facts, `S` apart with the constants, the two deltas tracked);
* the token's state at the callback's world (`layout`, `covered`, `zero`, `code`), currency 0
  there (`firstAt`: the ether fitting, or the first token's state) and the seeds' apartness;
* at each actual removal site, `payments`: what the site owes the two takes
  (`Lp.RemovalPaymentSite`);
* T3 (`endpoints`, WSL's). -/
theorem withdrawal_join_of_frame_books {min0 min1 : Nat} {f : Frame} {root : CallMade} {s : Frame.State} {G : Nat}
    {W : World} {books : RuleBooks} {held : Holding} {ask : Ask} {S seeds : List Bytes}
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
    (endpoints : ∀ (removal : CallMade) (w' : World), liquidityCallsIn root.kept = [removal] →
      removal.call.start = Lp.callbackWorld W root.call.message.context.caller →
      Lp.RemovedExactly removal.call.start held.t ask.amount removal.after →
      Lp.RecordFlagKept removal.call.start held.t removal.after →
      (∃ G, Proof.RelOn (seeds ++ [deltaPre Posm.addr held.pool.currency0,
        deltaPre Posm.addr books.forCurrency1.token.addr]) removal.after G) →
      ReturnsTo root.call.result w' → Lp.WithdrawalEndpoints held ask removal w') :
    (WithdrawnIn books held ask root.call.result root.kept ∧ Lp.RemovalCallIs held ask W root.kept) ∧
      ∃ out, Nonempty (Frame.Run ⟨0, f.message.context, s⟩ (.exit (.ok (.finished [] out)))) := by
  have ctxEq : root.call.message.context = f.message.context := by rw [message]
  have tokenMember : deltaPre Posm.addr books.forCurrency1.token.addr ∈
      seeds ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr] :=
    List.mem_append_right _ (.tail _ (.head _))
  obtain ⟨out, run, _, cleared, locked, opens, recorded⟩ :=
    Lp.withdrawalUntil_negative_fundedExactOfBooks (g1 := gas) (d1 := depth) (U := 0) (U0 := 0) (K0 := K0)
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

end Blanc.V4.Headline
