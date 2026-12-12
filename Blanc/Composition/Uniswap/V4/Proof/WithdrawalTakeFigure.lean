import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTakeSolvencyCallback
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalFigureTie
import Blanc.Composition.Uniswap.V4.Headline.GasFigure

/-!
# The take of the pair within its figure

`Lp.payPairFigureAt ether0 tariff g0 g1` (`Headline/GasFigure.lean`) prices the position manager's
`TAKE_PAIR` by currency 0's kind and the send's tariff: an ERC-20 arm by `Lp.tokenArmFigure`, an
ether arm by `Lp.etherArmFigure` at the tariff, and the first arm's spend by both. The walk's need
for the pair by currency and tariff is `takePairBodyGasOf` (`GasCallbackContinue.lean`); here it is
the figure
(`Lp.takePairBodyGasAt_le_figure`), the ether send's charge at the `CALL` is at most
`Lp.etherTariff` of the recipient's warmth, delegation and emptiness at the send
(`Lp.takeNativeTariff_le_etherTariff`), and so at most `Lp.etherTariffIn` read where the transaction
lands, given the recipient's account at the send against the landing world's
(`Lp.takeTariffWithin_of_landing`). `Lp.takePair_within_figure` is the pair's walk
(`Lp.pair_finishTakePairKeptAt`) with its budget the figure.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4 Headline
open PositionManager.GasCallback
open PositionManager.GasToCall (managerWord)
open PoolManager.GasModify (cw tget)
open PoolManager.GasUnlock (takePostedWorld takeNativeTariff TakeTariffWithin)

/-! ### The walk's need is the figure's -/

/-- Every ether send's tariff is at least `9100`. -/
theorem Lp.etherTariff_ge (warm delegated empty : Bool) : 9100 ≤ Lp.etherTariff warm delegated empty := by
  cases warm <;> cases delegated <;> cases empty <;> decide

/-- Every tariff read off a world is at least `9100`. -/
theorem Lp.etherTariffIn_ge (w : World) (held : Holding) (ask : Ask) : 9100 ≤ Lp.etherTariffIn w held ask :=
  Lp.etherTariff_ge _ _ _

/-- An ERC-20 arm's caller gas is the token arm's figure. -/
theorem Lp.takePairArmGasAt_token (tariff g : Nat) :
    takePairArmGasAt false tariff g = Lp.tokenArmFigure g := by
  unfold takePairArmGasAt Lp.tokenArmFigure Lp.passing PositionManager.GasCallback.inv64
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- An ether arm's caller gas at a tariff `tariff` of at least `7177` (every send's is at least
`9100`, `Lp.etherTariff_ge`) is the ether arm's figure: the `take` is then given at least `10206`
anyway. -/
theorem Lp.takePairArmGasAt_ether (tariff g : Nat) (ample : 7177 ≤ tariff) :
    takePairArmGasAt true tariff g = Lp.etherArmFigure tariff g := by
  unfold takePairArmGasAt Lp.etherArmFigure Lp.passing PositionManager.GasCallback.inv64
  simp only [↓reduceIte]
  omega

/-- **The walk's need for the pair is the figure's**: the first arm priced by its currency
(`ether0`, the ether arm at the send's tariff `tariff`, at least `7177` when it is ether), the
second a token. -/
theorem Lp.takePairBodyGasAt_le_figure (ether0 : Bool) (tariff tariff1 g0 g1 : Nat)
    (ample : ether0 = true → 7177 ≤ tariff) :
    takePairBodyGasAt ether0 tariff false tariff1 g0 g1 ≤ Lp.payPairFigureAt ether0 tariff g0 g1 := by
  have arm0 : takePairArmGasAt ether0 tariff g0 =
      (if ether0 then Lp.etherArmFigure tariff g0 else Lp.tokenArmFigure g0) := by
    cases ether0
    · exact Lp.takePairArmGasAt_token tariff g0
    · exact Lp.takePairArmGasAt_ether tariff g0 (ample rfl)
  have second : takePairSecondArmGasAt false tariff1 g1 = max (Lp.tokenArmFigure g1) 36871 := by
    unfold takePairSecondArmGasAt
    rw [Lp.takePairArmGasAt_token]
  have spend : takeSpendAt ether0 tariff = (if ether0 then 35628 - (36600 - tariff) else 4073) := by
    cases ether0 <;> rfl
  unfold takePairBodyGasAt Lp.payPairFigureAt
  rw [arm0, second, spend]

/-! ### The ether send's charge -/

/-- **The ether send's charge at the manager's `CALL` is at most `Lp.etherTariff`** of the
recipient's account at the `CALL` (`st`): `100` if it is warm there (`warm`), else at most `2600`;
`25000` for an empty account, or at most `2600` for a delegate's access, else nothing; and `9000`
for the value. -/
theorem Lp.takeNativeTariff_le_etherTariff {ctx : CallContext} (fork : WalkRules ctx.block.fork)
    (st : Frame.State) (r : Address) (warm : Bool) (hot : warm = true → r ∈ st.accessedAddresses) :
    takeNativeTariff ctx st r ≤ Lp.etherTariff warm
      (getDelegatedCodeAddress (st.account r).code).isSome (decide (st.account r).isEmpty) := by
  have schedule : ctx.block.rules.gas = pragueGasSchedule := (forks_gas _ fork).1
  have access : pragueGasSchedule.accessCost r st.accessedAddresses ≤ (if warm then 100 else 2600) := by
    cases warm
    · exact accessCost_le_cold _ _
    · rw [pragueGasSchedule_accessCost]
      unfold accessCost
      rw [ite_eq_left (hot rfl)]
      decide
  have charge : (PoolManager.GasUnlock.takeNativeAccess ctx st r).2.2.2.1 +
      (if ¬ (st.account r).isEmpty then 0 else Gas.newAccount) ≤
      (if decide (st.account r).isEmpty = true then 25000
        else if (getDelegatedCodeAddress (st.account r).code).isSome = true then 2600 else 0) := by
    have fee : Gas.newAccount = 25000 := rfl
    unfold PoolManager.GasUnlock.takeNativeAccess
    cases on : ctx.block.rules.delegationEnabled with
    | false =>
      rw [PoolManager.GasUnlock.accessDelegation_of_off _ _ _ on]
      change 0 + _ ≤ _
      by_cases empty : (st.account r).isEmpty <;> simp only [empty, decide_true, decide_false,
        not_true_eq_false, not_false_eq_true, ↓reduceIte, Bool.false_eq_true, fee] <;> first | omega | (split <;> omega)
    | true =>
      cases h : getDelegatedCodeAddress ((st.addAccessedAddress r).code r) with
      | none =>
        rw [accessDelegation_of_none _ _ _ h]
        change 0 + _ ≤ _
        by_cases empty : (st.account r).isEmpty <;> simp only [empty, decide_true, decide_false,
          not_true_eq_false, not_false_eq_true, ↓reduceIte, Bool.false_eq_true, fee] <;> first | omega | (split <;> omega)
      | some d =>
        rw [PoolManager.GasUnlock.accessDelegation_of_some _ _ _ _ on h, schedule]
        have cold := accessCost_le_cold d (st.addAccessedAddress r).accessedAddresses
        have held : ¬ (st.account r).isEmpty := by
          intro empty
          have sized : ((st.addAccessedAddress r).code r).size = 23 := by
            unfold getDelegatedCodeAddress at h
            split at h
            · rename_i valid
              exact valid.1
            · cases h
          exact absurd (empty.1.symm.trans sized) (by decide)
        have some' : (getDelegatedCodeAddress (st.account r).code).isSome = true := by
          change (getDelegatedCodeAddress ((st.addAccessedAddress r).code r)).isSome = true
          rw [h]
          rfl
        simp only [held, not_false_eq_true, ↓reduceIte, decide_false, Bool.false_eq_true, some']
        change pragueGasSchedule.accessCost d _ + 0 ≤ 2600
        omega
  unfold takeNativeTariff Lp.etherTariff
  rw [schedule]
  change pragueGasSchedule.accessCost r st.accessedAddresses +
    (PoolManager.GasUnlock.takeNativeAccess ctx st r).2.2.2.1 +
    (if ¬ (st.account r).isEmpty then 0 else Gas.newAccount) + 9000 ≤ _
  omega

/-- `Lp.etherTariff` grows with emptiness. -/
theorem Lp.etherTariff_mono_empty (warm delegated : Bool) {e e' : Bool} (h : e = true → e' = true) :
    Lp.etherTariff warm delegated e ≤ Lp.etherTariff warm delegated e' := by
  cases e <;> cases e'
  · exact Nat.le_refl _
  · unfold Lp.etherTariff
    cases warm <;> cases delegated <;> decide
  · exact absurd (h rfl) Bool.false_ne_true
  · exact Nat.le_refl _

/-- **The ether send's charge is within the tariff read where the transaction lands**: for a take
frame `f` whose send goes to `ask.recipient` on the world `posted`, under the walks' rules, if the
recipient's code at `posted` is its code at `landing`, it is empty at `posted` only if it is empty at
`landing`, and, when it is the position's owner, it is warm at every point of the take's run that
reaches the send, then the send is charged at most `Lp.etherTariffIn landing held ask`. -/
theorem Lp.takeTariffWithin_of_landing {f : Frame} {posted landing : World} {held : Holding}
    {ask : Ask} (fork : WalkRules f.message.context.block.fork)
    (code : (posted.state.get ask.recipient).code = (landing.state.get ask.recipient).code)
    (empty : (posted.state.get ask.recipient).isEmpty → (landing.state.get ask.recipient).isEmpty)
    (hot : ask.recipient = held.owner → ∀ running site, enter f = .run running →
      Nonempty (Frame.Run.Prefix running site) → site.pc = 0x3222 →
      ask.recipient ∈ site.state.accessedAddresses) :
    TakeTariffWithin f ask.recipient posted (Lp.etherTariffIn landing held ask) := by
  intro _ running site entered path atCall world
  have bound := Lp.takeNativeTariff_le_etherTariff fork site.state ask.recipient
    (decide (ask.recipient = held.owner))
    (fun owner => hot (of_decide_eq_true owner) running site entered path atCall)
  have acct : site.state.account ask.recipient = posted.state.get ask.recipient := by
    change site.state.world.state.get ask.recipient = _
    rw [world]
  rw [acct, code] at bound
  refine bound.trans ?_
  unfold Lp.etherTariffIn
  exact Lp.etherTariff_mono_empty _ _ fun h => decide_eq_true (empty (of_decide_eq_true h))

/-- **The pair's send tariffs from the world the transaction lands in**: at the site `site` of a
`TAKE_PAIR` taking from the world `before`, the first take's ether send (to `selected`, the ask's
recipient) is charged at most `Lp.etherTariffIn landing held ask`, given the recipient's code at
`before` is its code at `landing`, it is empty at `before` only if it is empty at `landing`, and,
when it is the owner, it is warm wherever the first take's run reaches its send; the second take
(a token) at the worst tariff. -/
theorem Lp.pairTariffs_of_landing {site : Frame.Running} {p : Nat} {currency0 currency1 selected : U256}
    {before landing : World} {held : Holding} {ask : Ask}
    (fork : WalkRules site.context.block.fork)
    (recipient : selected.toAddress = ask.recipient)
    (code : (before.state.get ask.recipient).code = (landing.state.get ask.recipient).code)
    (empty : (before.state.get ask.recipient).isEmpty → (landing.state.get ask.recipient).isEmpty)
    (hot : ask.recipient = held.owner → ∀ cut take, Nonempty (Frame.Run.Prefix site cut) →
      cut.pc = 0x3f51 → step cut = .ok (.spawn take ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      take.checkpoint.world = before →
      ∀ running r, enter take = .run running → Nonempty (Frame.Run.Prefix running r) → r.pc = 0x3222 →
        ask.recipient ∈ r.state.accessedAddresses) :
    PairTariffs site p currency0 currency1 selected before (Lp.etherTariffIn landing held ask) 36600 := by
  refine ⟨fun cut take ⟨path⟩ atCut spawn _ world _ _ => ?_,
    fun _ _ _ _ _ _ _ _ => TakeTariffWithin.worst _ _ _⟩
  have cutFork := Frame.Run.prefix_induction (P := fun q => WalkRules q.context.block.fork)
    (fun _ h => h) (fun _ _ _ h => h) path fork
  obtain ⟨_, message⟩ := step_spawn_message spawn
  have takeFork : WalkRules take.message.context.block.fork := by
    rw [(MessageOp.step_spawn_context message).1]
    exact cutFork
  rw [recipient]
  exact Lp.takeTariffWithin_of_landing takeFork (by rw [takePostedWorld_state]; exact code)
    (by rw [takePostedWorld_state]; exact empty)
    (fun owner => hot owner cut take ⟨path⟩ atCut spawn world)

/-- **The take of the pair runs within its figure**: `Lp.pair_finishTakePairKeptAt` with its budget
`Lp.payPairFigureAt` for currency 0 (`c0`, ether or a token) at the tariff read off `landing`,
`Lp.etherTariffIn landing held ask`. `PairTariffs` says the first take's send is charged at most
that tariff (`Lp.pairTariffs_of_landing`, `Lp.pairTariffs_of_kept`). Every tariff is at least
`9100` (`Lp.etherTariffIn_ge`), so the ether arm's `take` is given the `10206` its return needs. -/
theorem Lp.takePair_within_figure (query : QueryObservation) {root : CallMade}
    {site : Frame.Running} {C : CallContext} {before : World} {v : Vals}
    {prior : List (CallView.Call → List CallView.Item → Prop)} {m : Memory}
    {G cost p g0 g1 d0 d1 : Nat} {high low : U256} {r c0 : Address} {B0 B : RuleBook}
    {seeds listed : List Bytes} {U U0 : Int} {K K0 : Nat} {carry : World → Prop}
    {landing : World} {held : Holding} {ask : Ask}
    (req : Req site.context v)
    (reached : ReachKeeps site (CallView.CallsAre · prior) fun q =>
      q.pc = 0x379e ∧ q.context = site.context ∧ Sh before q.state ((callRest v).drop 11) m G cost)
    (notStatic : site.context.isStatic = false) (depth : 2 + max d0 d1 ≤ site.context.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256) (pointer : p = 0x280 ∨ p = 0x320)
    (budget : cost + 650 + Lp.payPairFigureAt (decide (c0 = 0)) (Lp.etherTariffIn landing held ask) g0 g1 ≤ G)
    (width : G < 2 ^ 256)
    (siteGas : site.state.machine.gasMeasure < 2 ^ 63)
    (managerCtx : C.recipient = managerWord.toAddress) (fits : c0 = 0 → totalEther before.state < 2 ^ 256)
    (apart : Proof.PreApart (seeds ++ listed ++ constantPres))
    (member0 : deltaPre site.context.recipient c0 ∈ seeds ++ listed)
    (tokenMember : deltaPre site.context.recipient B.token.addr ∈ seeds ++ listed)
    (covered0 : c0 ≠ 0 → TokenState (seeds ++ listed) B0.token U0 before K0) (pending0 : 0 ≤ U0)
    (covered : TokenState (seeds ++ listed) B.token U before K) (pending : 0 ≤ U)
    (zero : ∀ spender, B.allowance before manager spender = 0)
    (ours : Lp.Ours root.call.message.context) (admitted : Lp.Admits r)
    (tokenOutside : ∀ context : CallContext, context.recipient = B.token.addr → ¬ Lp.Ours context)
    (firstPays : Lp.FirstPaysOut c0 B0 B r g0 d0 root.attempt) (tokenPays : TokenPaysOut B r g1 d1 root.attempt)
    (rules : KeepsRulesInside B root.attempt)
    (posted : ∀ w key, carry w → carry (takePostedWorld w managerWord.toAddress key)) :
    let ctx := site.context
    let first := cw ctx 0x224
    let other := cw ctx 0x244
    let selected := takePairRecipient ctx before (cw ctx 0x264)
    let key0 := currencyDeltaKey ctx first
    let key1 := currencyDeltaKey ctx other
    first.toAddress = c0 → other.toAddress = B.token.addr → B.token.addr ≠ 0 →
    (before.state.get (other.and addrMask).toAddress).code.size ≠ 0 →
    tget before C key0 = high → tget before C key1 = low →
    tget before C PoolManager.countSlotU256 = (if high = 0 then 0 else 1) + (if low = 0 then 0 else 1) →
    TakePairStage ctx before first selected → TakePairStage ctx before other selected →
    Lp.EtherTokenPaymentSites root site p before seeds B0 B r → Lp.EtherTokenKeepSites site p before carry →
    PairTariffs site p first other selected before (Lp.etherTariffIn landing held ask) 36600 →
    ∃ out W1, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (CallView.CallsAre · (prior ++ takePairObservedCallsAt query ctx first other selected high low before W1
        g0 d0 g1 d1)) ∧
      TokenState (seeds ++ listed) B.token U W1 K ∧ deltaCount W1 ≤ 1 ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 ∧
      (carry before → carry out.world) := by
  intro ctx first other selected key0 key1 firstWord addr nonzeroToken code
    highRead lowRead count stage0 stage1 sites keeps tariffs
  refine Lp.pair_finishTakePairKeptAt (T0 := Lp.etherTariffIn landing held ask) query req.fork
    (Req.ownerTakes req reached notStatic depth size free pointer
      (le_trans (Nat.add_le_add_left ?_ (cost + 650)) budget) width) siteGas managerCtx fits apart member0
    tokenMember covered0 pending0 covered pending zero ours admitted tokenOutside firstPays tokenPays rules
    posted firstWord addr nonzeroToken code highRead lowRead count stage0 stage1 sites keeps tariffs
  rw [takePairBodyGasOf_eq_toAddress]
  change takePairBodyGasAt (decide (first.toAddress = 0)) _ (decide (other.toAddress = 0)) 36600 g0 g1 ≤ _
  rw [firstWord, addr, decide_eq_false nonzeroToken]
  exact Lp.takePairBodyGasAt_le_figure _ _ _ g0 g1 fun _ =>
    le_trans (by decide) (Lp.etherTariffIn_ge landing held ask)

/-- **The pair's send tariffs from the recipient's account where the transaction lands**:
`Lp.pairTariffs_of_landing` when the recipient's account at the world the pair takes from is its
account at `landing`. -/
theorem Lp.pairTariffs_of_account {site : Frame.Running} {p : Nat} {currency0 currency1 selected : U256}
    {before landing : World} {held : Holding} {ask : Ask}
    (fork : WalkRules site.context.block.fork)
    (recipient : selected.toAddress = ask.recipient)
    (account : before.state.get ask.recipient = landing.state.get ask.recipient)
    (hot : ask.recipient = held.owner → ∀ cut take, Nonempty (Frame.Run.Prefix site cut) →
      cut.pc = 0x3f51 → step cut = .ok (.spawn take ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      take.checkpoint.world = before →
      ∀ running r, enter take = .run running → Nonempty (Frame.Run.Prefix running r) → r.pc = 0x3222 →
        ask.recipient ∈ r.state.accessedAddresses) :
    PairTariffs site p currency0 currency1 selected before (Lp.etherTariffIn landing held ask) 36600 :=
  Lp.pairTariffs_of_landing fork recipient (by rw [account]) (by rw [account]; exact id) hot

/-- **The pair's send tariffs from the run of the transaction**: for a recipient other than the
sender, at a world `before` reached from the call's starting world `w` by writes that keep every
account but the writer's (`Lp.OthersKept`, the writer not the recipient), the first take's send is
charged at most `Lp.etherTariffIn landing.world held ask` (`Lp.recipientAccount_tie_of_kept`). -/
theorem Lp.pairTariffs_of_kept {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution} {w before : World} {a : Address}
    {site : Frame.Running} {p : Nat} {currency0 currency1 selected : U256}
    (code : landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (frame : w.state = execution.running.state.world.state) (kept : Lp.OthersKept a w before)
    (writer : ask.recipient ≠ a) (other : ask.recipient ≠ admitted.sender)
    (fork : WalkRules site.context.block.fork)
    (recipient : selected.toAddress = ask.recipient) :
    PairTariffs site p currency0 currency1 selected before (Lp.etherTariffIn landing.world held ask) 36600 :=
  Lp.pairTariffs_of_account fork recipient
    (Lp.recipientAccount_tie_of_kept code sends run frame kept writer other)
    (fun owner => absurd (owner.trans sends.2.2.2.1.symm) other)


/-! ### The pair's tariffs at the actual removal site -/

/-- **Every address warm where the request's call starts is warm at the removal site**: the site
is reached from the actual callback (`Lp.NegativeRemovalSite`), itself reached from the request's
frame through the `unlock` (`Lp.ActualCallback`); prefixes and calls only grow the accessed set
(`Frame.Run.Prefix.warm`, `step_spawn_child_warm`). -/
theorem Lp.warm_at_removalSite {W : World} {ctx : CallContext} {G : Nat} {t : U256}
    {x min0 min1 : Nat} {rword : Address} {callback : Frame} {state : Frame.State}
    {site : Frame.Running} {access : Nat} {s : Frame.State} {a : Address}
    (atSite : Lp.NegativeRemovalSite W ctx G t x min0 min1 rword callback state site access)
    (actual : Lp.ActualCallback ⟨0, ctx, s⟩ callback state) (warm : a ∈ s.accessedAddresses) :
    a ∈ site.state.accessedAddresses := by
  obtain ⟨_, _, _, _, _, _, _, _, ⟨toUnlock⟩, spawnUnlock, _, enterUnlock, ⟨toCallback⟩,
    spawnCallback, enterCallback⟩ := actual
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, ⟨walk⟩, _⟩ := atSite
  exact walk.warm (step_spawn_child_warm spawnCallback enterCallback
    (toCallback.warm (step_spawn_child_warm spawnUnlock enterUnlock (toUnlock.warm warm))))

/-- **The pair's send tariffs at the world the removal returns in, from where the transaction
lands**: every account but the manager's is where the removal returns as where the callback calls
it (`kept`), and the recipient is not the manager. A recipient other than the sender then has its
account as where the transaction lands (`Lp.pairTariffs_of_kept`); the sender has its code as there
(`Lp.recipientCode_tie`), is not empty (`Lp.sender_nonempty_at_entry`), and is warm at every point
of the take's run, being warm at the site (`warm`). -/
theorem Lp.pairTariffs_of_removal {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution} {after : World}
    {site : Frame.Running} {p : Nat} {currency0 currency1 selected : U256}
    (code : landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (kept : Lp.OthersKept manager (Lp.callbackWorld execution.running.state.world held.owner) after)
    (writer : ask.recipient ≠ manager) (warm : admitted.sender ∈ site.state.accessedAddresses)
    (fork : WalkRules site.context.block.fork) (recipient : selected.toAddress = ask.recipient) :
    PairTariffs site p currency0 currency1 selected after (Lp.etherTariffIn landing.world held ask)
      36600 := by
  have frame := Lp.callbackWorld_state execution.running.state.world held.owner
  by_cases other : ask.recipient = admitted.sender
  · have account : after.state.get ask.recipient =
        execution.running.state.world.state.get ask.recipient := by
      rw [kept _ writer, frame]
    refine Lp.pairTariffs_of_landing fork recipient ?_ ?_ ?_
    · rw [account]
      exact Lp.recipientCode_tie code sends run rfl ask.recipient
    · intro empty
      rw [account, other] at empty
      exact absurd empty (Lp.sender_nonempty_at_entry code sends run)
    · intro _ cut take ⟨path⟩ _ spawn _ running r entered ⟨path'⟩ _
      rw [other]
      exact path'.warm (step_spawn_child_warm spawn entered (path.warm warm))
  · exact Lp.pairTariffs_of_kept code sends run frame kept writer other fork recipient

/-! ### The joins' gas need within the walks' figure's pair term -/

/-- **The joins' floor at the landing world's tariff is within the walks' figure's removal term with
the uniform modification**: the floor `Lp.withdrawGasFloorAt` at the costliest modification and the
take pair's need at the tariff read where the transaction lands (`Lp.pairNeed`), against
`Lp.walkFigureOf`'s removal term with `Lp.modifyFigure` and the pair priced by currency and tariff
(`Lp.payPairFigureAt`, `Lp.takePairBodyGasAt_le_figure`). -/
theorem Lp.pairFloor_le_tightRemoval (c0 : Address) (w : World) (held : Holding) (ask : Ask)
    (g0 g1 : Nat) :
    Lp.withdrawGasFloorAt Lp.modifyFigure (Lp.pairNeed c0 (Lp.etherTariffIn w held ask) g0 g1) ≤
      4258 + Lp.passing (1190 + Lp.passing (21471 + Lp.modifyFigure +
        (841 + (650 + Lp.payPairFigureAt (decide (c0 = 0)) (Lp.etherTariffIn w held ask) g0 g1)))) := by
  have pair := Lp.takePairBodyGasAt_le_figure (decide (c0 = 0)) (Lp.etherTariffIn w held ask) 36600
    g0 g1 fun _ => le_trans (by decide) (Lp.etherTariffIn_ge w held ask)
  unfold Lp.withdrawGasFloorAt Lp.pairNeed Lp.passing inv64 PositionManager.GasCallback.inv64
  omega

/-- **The walks' figure's removal term is within the uniform removal figure**
(`Lp.payPairFigureAt_le`), whatever the tariff. -/
theorem Lp.tightRemoval_le_removalFigure (ether0 : Bool) (tariff g0 g1 : Nat) :
    4258 + Lp.passing (1190 + Lp.passing (21471 + Lp.modifyFigure +
        (841 + (650 + Lp.payPairFigureAt ether0 tariff g0 g1)))) ≤ Lp.removalFigure g0 g1 := by
  have pair := Lp.payPairFigureAt_le ether0 tariff g0 g1
  unfold Lp.removalFigure Lp.passing
  omega

/-! ### The joins' gas need within the walks' figure -/

/-- **The joins' floor at a modification budget `M` and the landing world's tariff is within the
walks' figure's removal term at `M`**: `Lp.pairFloor_le_tightRemoval` with the modification's figure
`M` in place of `Lp.modifyFigure`. -/
theorem Lp.pairFloorAt_le_tightRemoval (M : Nat) (c0 : Address) (w : World) (held : Holding)
    (ask : Ask) (g0 g1 : Nat) :
    Lp.withdrawGasFloorAt M (Lp.pairNeed c0 (Lp.etherTariffIn w held ask) g0 g1) ≤
      4258 + Lp.passing (1190 + Lp.passing (21471 + M +
        (841 + (650 + Lp.payPairFigureAt (decide (c0 = 0)) (Lp.etherTariffIn w held ask) g0 g1)))) := by
  have pair := Lp.takePairBodyGasAt_le_figure (decide (c0 = 0)) (Lp.etherTariffIn w held ask) 36600
    g0 g1 fun _ => le_trans (by decide) (Lp.etherTariffIn_ge w held ask)
  unfold Lp.withdrawGasFloorAt Lp.pairNeed Lp.passing inv64 PositionManager.GasCallback.inv64
  omega

/-- **The removal's modification as the walks' figure prices it, read at `w`**: for a zero amount
the costliest branch (`Lp.modifyFigure`); otherwise the branch figure (`Lp.modifyFigureAt`) of
which of the position's two ticks may be cleared and where `w`'s price lies against its range. -/
def Lp.modifyNeed (w : World) (held : Holding) (ask : Ask) : Nat :=
  if ask.amount = 0 then Lp.modifyFigure
  else Lp.modifyFigureAt
    (Lp.MayClear (tickInfo w (Lp.position w held.t).key (Lp.position w held.t).lo.val).liquidityGross
      ask.amount)
    (Lp.MayClear (tickInfo w (Lp.position w held.t).key (Lp.position w held.t).hi.val).liquidityGross
      ask.amount)
    (Lp.priceSide (tick w (Lp.position w held.t).key) (Lp.position w held.t).lo.val
      (Lp.position w held.t).hi.val)

/-- **The joins' floor is within the walks' figure**, for a position with no subscriber: the floor
at the modification the figure reads off `w` (`Lp.modifyNeed`) and the take pair's need at the
tariff read off `w`, for currency 0 as `w` has the position's pool. -/
theorem Lp.tightFloor_le (fork : Fork) (w : World) (held : Holding) (ask : Ask)
    (unsubscribed : held.subscribed = false) :
    Lp.withdrawGasFloorAt (Lp.modifyNeed w held ask)
        (Lp.pairNeed (Lp.position w held.t).key.currency0 (Lp.etherTariffIn w held ask)
          (ask.gas.forSide .token0) (ask.gas.forSide .token1)) ≤
      Lp.walkFigure fork w held ask := by
  refine (Lp.pairFloorAt_le_tightRemoval _ _ w held ask _ _).trans ?_
  simp only [Lp.walkFigure, Lp.walkFigureOf, Lp.modifyNeed, unsubscribed, Bool.false_eq_true,
    ↓reduceIte]
  exact Nat.le_refl _

/-- **The removal's need is within the modification the walks' figure reads where the transaction
lands** (`Lp.ModifyWithin` at `Lp.modifyNeed landing.world held ask`), for the world `W` the
transaction's call starts in, the books holding the position there: for a zero amount the
costliest branch (`Lp.modifyWithin_max`); otherwise the branch figure at `W`
(`Lp.modifyWithin_figure`, the position booked by `positionBooked_of_relOn`), which is the branch
figure read at `landing.world` (`Lp.modifyFigureAt_tie`). -/
theorem Lp.modifyWithin_need {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution} {S : List Bytes} {Gh : Proof.Ghost}
    (code : landing.state.getCode manager = managerCode ∧ landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution) (a : Address)
    (related : Proof.RelOn S execution.running.state.world Gh)
    (listed : ∀ pre ∈ (Lp.position execution.running.state.world held.t).readPre, pre ∈ S)
    (holds : 0 < Lp.liquidity execution.running.state.world held.t)
    (part : ask.amount ≤ Lp.liquidity execution.running.state.world held.t)
    (apart : Lp.WordsApart execution.running.state.world held.t) :
    Lp.ModifyWithin execution.running.state.world a held.t ask.amount
      (Lp.modifyNeed landing.world held ask) := by
  unfold Lp.modifyNeed
  split
  · exact Lp.modifyWithin_max _ _ _ _
  · rename_i nonzero
    rw [← Lp.modifyFigureAt_tie code sends run (w := execution.running.state.world) rfl held.t
      ask.amount]
    exact Lp.modifyWithin_figure (positionBooked_of_relOn related listed holds)
      (Nat.pos_of_ne_zero nonzero) part apart

/-- **A transaction sent covering a figure covers any figure below it** where it lands. -/
theorem Lp.sendsAs_of_le {f g : Lp.GasFigure} {hist : History} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {held : Holding} {ask : Ask}
    (le : g landing.block.fork landing.world held ask ≤ f landing.block.fork landing.world held ask)
    (sends : SendsAs f landing tx admitted held ask) : SendsAs g landing tx admitted held ask :=
  ⟨sends.1, sends.2.1, sends.2.2.1, sends.2.2.2.1, sends.2.2.2.2.1, sends.2.2.2.2.2.1,
    sends.2.2.2.2.2.2.1, le.trans sends.2.2.2.2.2.2.2⟩

/-- **For a position with a subscriber the walks' figure is the uniform figure**: both are the
bundle's (`Lp.bundledFigure`). -/
theorem Lp.uniformFigure_le_walkFigure_of_subscribed (fork : Fork) (w : World) (held : Holding)
    (ask : Ask) (subscribed : held.subscribed = true) :
    Lp.uniformFigure fork w held ask ≤ Lp.walkFigure fork w held ask := by
  simp only [Lp.uniformFigure, Lp.walkFigure, Lp.walkFigureOf, subscribed, ↓reduceIte]
  exact Nat.le_refl _

end Blanc.V4
