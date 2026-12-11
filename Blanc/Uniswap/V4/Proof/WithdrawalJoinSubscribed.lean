import Blanc.Uniswap.V4.Proof.WithdrawalSubscribedWorld
import Blanc.Uniswap.V4.Proof.WithdrawalSubscribedLeg
import Blanc.Uniswap.V4.Proof.WithdrawalSubscribedRequest
import Blanc.Uniswap.V4.Proof.WithdrawalJoinTx
import Blanc.Uniswap.V4.Proof.WithdrawalJoinHeadline
import Blanc.Uniswap.V4.Proof.WithdrawalSubscribedKept
import Blanc.Uniswap.V4.Proof.WithdrawalRunSubscribed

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
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)
open Blanc.Lift.UniswapV4.PositionManager.GasMulticall (bundleCalldata bundleResults)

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

/-! ### The leg, in the transaction's call -/

/-- **A call made at a place a prefix of a frame's run reaches is listed at the top level of what
the run tried**, as its child's call item. The top-level sibling of `payment_at_reached_site`. -/
theorem Lp.call_tried_of_prefix {root site : Frame.Running} {exit : Except Fault Frame.Exit}
    {child : Frame} {pending : Pending} {pc : Nat} (run : Frame.Run root (.exit exit))
    (path : Frame.Run.Prefix root site) (spawn : step site = .ok (.spawn child pending pc)) :
    ∃ made inside after, made.message = child.message ∧ CallItemOf child made inside ∧
      Item.call made inside after ∈ tried run := by
  have hsite := (Frame.Run.run_eq_of_prefix path).symm.trans ((Frame.run_iff root exit).mp ⟨run⟩)
  obtain ⟨tail⟩ : Nonempty (Frame.Run site (.exit exit)) := (Frame.run_iff site exit).mpr hsite
  rw [Subsingleton.elim run (Frame.Run.append path tail), tried_append]
  cases tail with
  | halt h => rw [spawn] at h; cases exit <;> cases h
  | next h rest => cases spawn.symm.trans h
  | callDone h entered resumed rest =>
    cases spawn.symm.trans h
    exact ⟨_, _, _, rfl, .inl ⟨rfl, entered, rfl, rfl⟩,
      List.mem_append_right _ (by rw [tried]; exact List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | callDoneEnd h entered fault =>
    cases spawn.symm.trans h
    exact ⟨_, _, _, rfl, .inl ⟨rfl, entered, rfl, rfl⟩,
      List.mem_append_right _ (by rw [tried]; exact List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | callRan h entered ran resumed rest =>
    cases spawn.symm.trans h
    exact ⟨_, _, _, rfl, .inr ⟨rfl, _, _, ran, entered, rfl, rfl, rfl⟩,
      List.mem_append_right _ (by rw [tried]; exact List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | callRanEnd h entered ran fault =>
    cases spawn.symm.trans h
    exact ⟨_, _, _, rfl, .inr ⟨rfl, _, _, ran, entered, rfl, rfl, rfl⟩,
      List.mem_append_right _ (by rw [tried]; exact List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- The removal call of an ask, for the pool as read where it is, is `Lp.withdrawalWith` there. -/
theorem removalCallWith_eq_withdrawalWith (w : World) (held : Holding) (ask : Ask)
    (pool : Lp.poolKey w held.t = held.pool) :
    removalCallWith held.pool held.t ask = Lp.withdrawalWith w held.t ask.amount ask.deadline
      ask.min0.val ask.min1.val ask.recipientWord := by
  simp only [removalCallWith, Lp.withdrawalWith, ← pool]
  rfl

/-- **T3 with the payouts' part as `SamePosition`**: from the exact removal, no subscriber where
it starts, the position manager's words of the position kept by the removal, the ticks live if
liquidity remains, and the position the same from where the removal returns to `w'`
(`SamePosition`, whose liquidity and subscriber fields are read), the three endpoint facts. A local
sibling of `withdrawalEndpoints_of_kept`. -/
theorem Lp.legEndpoints_of_samePosition {held : Holding} {ask : Ask} {removal : CallMade} {w' : World}
    (removed : Lp.RemovedExactly removal.call.start held.t ask.amount removal.after)
    (unsubscribed : Lp.hasSubscriber removal.call.start held.t = false)
    (removalKeeps : Lp.RecordFlagKept removal.call.start held.t removal.after)
    (same : SamePosition held.t removal.after w')
    (ticksLive : ask.amount < Lp.liquidity removal.call.start held.t →
      Lp.TicksLive removal.call.start held.t removal.after) :
    Lp.WithdrawalEndpoints held ask removal w' := by
  refine ⟨fun remains => feesCountAfresh_of_removedExactly removed (ticksLive remains), ?_, ?_⟩
  · have atAfter : Lp.liquidity removal.after held.t =
        positionLiquidity removal.after (Lp.position removal.call.start held.t) := by
      unfold Lp.liquidity
      rw [Lp.position_eq_of_recordKept removalKeeps.1]
    rw [same.2.2.1, atAfter]
    exact removed.liquidity
  · rw [same.2.2.2.2.1, Lp.hasSubscriber_of_recordFlagKept removalKeeps]
    exact unsubscribed

/-- **The leg is withdrawn**, read off a call item of the leg: for every call `removal` listed at
the top level of what the transaction's call tried, in the leg's context `c2`, whose body is
`inside`, which succeeded in `w`, and from whose removal's return to where it returns the position is
the same (`payoutKept`, at the leg, as `SamePosition`), the withdrawal is made in it. The `Then`
the bundle's walk (`Lp.subscribed_run`) is handed. -/
def Lp.LegWithdrawn (books : RuleBooks) (held : Holding) (ask : Ask) (execution : TopLevel.Execution)
    (c2 : CallContext) (w : World) (inside : List Item) : Prop :=
  ∀ (removal : Call) (after2 : World), Item.call removal inside after2 ∈ tried execution.run →
    removal.message.context = c2 →
    (∃ gas meter sub trail, removal.result = .ok (.success [] gas meter w sub trail)) →
    (∀ (r : CallMade) (w' : World), liquidityCallsIn (⟨removal, inside, after2⟩ : CallMade).kept = [r] →
      Lp.RemovedExactly r.call.start held.t ask.amount r.after → ReturnsTo removal.result w' →
      SamePosition held.t r.after w') →
    WithdrawnIn books held ask removal.result (⟨removal, inside, after2⟩ : CallMade).kept

/-- **The removal leg runs and is withdrawn** (split steps 2 and 4), at the bundle's second
`DELEGATECALL`: from the headline's pieces, the transaction's call the bundle's frame (`hrun`,
`posm`), the first leg (`leg`, `v.t = held.t`), and the second leg's frame `f2` entered at
`⟨0, c2, s2⟩` with the removal call, the frame has a run that finishes, and the leg is withdrawn
in what it tried (`Lp.LegWithdrawn`).

* The join's premises at `W1 := st2.world` are `Lp.joinPremises_at_notified`'s; the ether
  invariant there `Lp.joinBooks_at_notified_ether`'s.
* The actual leg (`Lp.call_tried_of_prefix`) opens a removal (`Lp.withdrawalUntil_tried_opensThen`)
  among the transaction's removals (`Lp.leg_ownCalls_sub`): the minima and token limits at `W1`.
* The run is `withdrawal_run_of_frame_books_any`'s.
* For a call item of the leg: it returns where that run does (runs being unique), and the join
  `withdrawal_join_of_frame_books_any` applies, its payments by `Lp.removalPaymentSite_of_books`
  (entry facts by `Lp.spawn_facts`, seeds by `Lp.leg_everywhere_sub`), the conduct premises along
  `Lp.leg_ownCalls_sub`, and its endpoints by `withdrawalEndpoints_of_kept`. -/
theorem Lp.leg_withdrawn {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {books : RuleBooks}
    (forks : UnderManagerForks hist)
    (sends : SendsAs Lp.walkFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask payDepth
      (PlainRecipient hist readAt landing ask.recipient))
    (minimaMet : MinimaMet held ask (attempt execution))
    (certain : CertainThroughout hist readAt landing execution held)
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) execution.running.state.world)
    (subscriberKept : ∀ c ∈ callsAmong (ownCalls [attempt execution]),
      ¬ Lp.Ours c.call.message.context → SamePosition held.t c.call.start c.after)
    (subscriberLock : ∀ c ∈ callsAmong (ownCalls [attempt execution]),
      c.call.message.context.calldata = Lp.notifyUnsubscribeCalldata held.t →
      Lp.NoRequest c.call.start → Lp.NoRequest c.after)
    (managerInPlace : landing.state.getCode manager = managerCode)
    {s : Frame.State} {v : PositionManager.GasUnsubscribe.Vals}
    (hrun : execution.running = ⟨0, execution.frame.message.context, s⟩)
    (posm : Lp.RunsPosm execution.frame.message.context)
    (hfork : execution.frame.message.context.block.fork ∈ managerForks)
    (hmgr : execution.running.state.world.state.getCode manager = managerCode)
    (hposm : execution.running.state.world.state.getCode Posm.addr = Posm.code)
    (hlockW : Lp.NoRequest execution.running.state.world)
    (callerOwner : execution.frame.message.context.caller = held.owner)
    (hdepthCtx : execution.frame.message.context.depthLeft = 1024)
    (hlive : execution.frame.message.context.block.timestamp.toNat ≤ ask.deadline)
    (hdl : ask.deadline < 2 ^ 256) (ht : v.t = held.t)
    {st2 : Frame.State}
    {P : Frame.Run.Prefix ⟨0, execution.frame.message.context, s⟩
      ⟨0x1be1, execution.frame.message.context, st2⟩}
    (leg : Lp.FirstLeg execution.frame.message.context s v st2 P)
    {f2 : Frame} {pend2 : Pending} {pc2 : Nat}
    (spawn2 : step ⟨0x1be1, execution.frame.message.context, st2⟩ = .ok (.spawn f2 pend2 pc2))
    {c2 : CallContext} {s2 : Frame.State} {G2 : Nat} (ent2 : enter f2 = .run ⟨0, c2, s2⟩)
    (caller2 : c2.caller = execution.frame.message.context.caller) (rec2 : c2.recipient = Posm.addr)
    (code2 : c2.code = Posm.code) (cd2 : c2.calldata = removalCallWith held.pool held.t ask)
    (static2 : c2.isStatic = false)
    (depth2 : c2.depthLeft = execution.frame.message.context.depthLeft - 1)
    (block2 : c2.block = execution.frame.message.context.block)
    (hgas : Lp.withdrawGasFloor false (ask.gas.forSide .token0) (ask.gas.forSide .token1) 0 ≤ G2)
    (hG : G2 + 351900 < 2 ^ 256) (sh : Sh st2.world s2 [] Memory.empty G2 0) :
    ∃ out2, ∃ run2 : Frame.Run ⟨0, c2, s2⟩ (.exit (.ok (.finished [] out2))),
      Lp.LegWithdrawn books held ask execution c2 out2.world (tried run2) := by
  -- The join's premises at `W1`.
  obtain ⟨⟨hmgr1, hposm1⟩, ⟨pool1, quiet1, side1, hpart1, holds1, words1, unsub1, noReq1⟩, token,
    apart, apart0, ordered, ⟨⟨Gh, related⟩, listed, lockFacts, preApart, locked1, owed1⟩,
    ⟨tracked0, tracked1, lower, upper⟩, seedsApart, atCb, code1, code0⟩ :=
    Lp.joinPremises_at_notified forks read sends run behave certain same hrun posm hfork leg ht hmgr
      hposm subscriberKept subscriberLock
  have positionKept := (Lp.firstLeg_parts read certain same hrun posm leg ht subscriberKept
    subscriberLock).1
  have etherW1 := (Lp.joinBooks_at_notified_ether forks read sends run behave certain same hrun posm
    hfork leg positionKept).1
  have hlock1 := noReq1 hlockW
  have callerOwner2 : c2.caller = held.owner := caller2.trans callerOwner
  have hfork2 : c2.block.fork ∈ managerForks := by rw [block2]; exact hfork
  have hlive2 : c2.block.timestamp.toNat ≤ ask.deadline := by rw [block2]; exact hlive
  have hcd2 : c2.calldata = Lp.withdrawalWith st2.world held.t ask.amount ask.deadline ask.min0.val
      ask.min1.val ask.recipientWord := cd2.trans (removalCallWith_eq_withdrawalWith _ held ask pool1)
  have hdepth2 : 4 + max payDepth payDepth ≤ c2.depthLeft := by rw [depth2, hdepthCtx]; decide
  have side2 : Lp.ApprovedOrOwner st2.world c2.caller held.t := by rw [callerOwner2]; exact side1
  have hg : 32744 ≤ G2 := by
    have floor := hgas
    simp only [Lp.withdrawGasFloor, PositionManager.GasCallback.inv64, Bool.false_eq_true,
      ↓reduceIte] at floor
    omega
  -- The conduct of the two currencies.
  obtain ⟨_, fits, admits, -, -, -, -, -⟩ := id sends
  have paid : Lp.RecipientResolves (· = c2.caller) ask.recipientWord ask.recipient := by
    refine ⟨fits.1, ?_⟩
    unfold Ask.recipientWord
    cases sender : ask.toSender
    · exact .inl rfl
    · exact .inr ⟨rfl, (fits.2 sender).trans callerOwner2.symm⟩
  have etherPays := etherPays_of_behave forks sends run managerInPlace behave
  have tokenSide := behave .token1
  have nonzero : currencyOf held.pool .token1 ≠ 0 := by
    change held.pool.currency1 ≠ 0
    rw [token]
    exact books.forCurrency1.token.addr_ne_zero
  simp only [nonzero, ↓reduceIte] at tokenSide
  obtain ⟨_, _, _, rules, below1, pays⟩ := tokenSide
  have distinct : held.pool.currency0 ≠ held.pool.currency1 := fun same => by
    rw [same] at ordered
    exact Nat.lt_irrefl _ ordered
  have side0 : held.pool.currency0 ≠ 0 →
      books.forCurrency0.token.addr = held.pool.currency0 ∧
        BelowLimit books.forCurrency0 (attempt execution) := by
    intro token0
    have side := behave .token0
    simp only [currencyOf, token0, ↓reduceIte, RuleBooks.forSide] at side
    exact ⟨side.1, side.2.2.2.2.1⟩
  have firstPays : Lp.FirstPaysOut held.pool.currency0 books.forCurrency0 books.forCurrency1 ask.recipient
      (ask.gas.forSide .token0) payDepth (attempt execution) := by
    by_cases token0 : held.pool.currency0 = 0
    · simp only [Lp.FirstPaysOut, token0, ↓reduceIte]
      exact etherPays token0
    have side := behave .token0
    simp only [currencyOf, token0, ↓reduceIte, RuleBooks.forSide] at side
    simp only [Lp.FirstPaysOut, token0, ↓reduceIte]
    refine ⟨side.1, by rw [← token]; exact distinct, side.2.2.2.2.2, ?_⟩
    rintro cr atToken (m | p)
    · exact (apart0 token0).1 (atToken.symm.trans m.1)
    · exact (apart0 token0).2 (atToken.symm.trans p.1)
  have below0 : held.pool.currency0 ≠ 0 → BelowLimit books.forCurrency0 (attempt execution) :=
    fun token0 => (side0 token0).2
  have currency0 : Lp.currency st2.world held.t 0 = held.pool.currency0 := by
    unfold Lp.currency
    rw [ite_eq_left rfl, pool1]
  have currency1 : Lp.currency st2.world held.t 1 = books.forCurrency1.token.addr := by
    unfold Lp.currency
    rw [ite_eq_right (by decide), pool1, token]
  -- The ether invariant at the callback's world.
  have etherAt : held.pool.currency0 = 0 →
      EtherState (Lp.landingSeeds landing execution st2.world held.t ++
          [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr]) 0
        (Lp.callbackWorld st2.world c2.caller) 0 ∧
      totalEther (Lp.callbackWorld st2.world c2.caller).state < 2 ^ 256 := by
    intro ether
    have firstIn : deltaPre Posm.addr held.pool.currency0 ∈
        Lp.landingSeeds landing execution st2.world held.t := by
      rw [← pool1]
      exact tracked0
    have tokenIn : deltaPre Posm.addr books.forCurrency1.token.addr ∈
        Lp.landingSeeds landing execution st2.world held.t := by
      rw [← token, ← pool1]
      exact tracked1
    have first := (atCb c2.caller).2.2.2.2
    unfold Lp.FirstAt at first
    rw [ite_eq_left ether] at first
    refine ⟨((etherW1 ether).callbackWorld c2.caller locked1 preApart).congr fun x =>
      ⟨fun member => List.mem_append_left _ member, fun member => ?_⟩, first⟩
    rcases List.mem_append.mp member with member | member
    · exact member
    · rcases List.mem_cons.mp member with rfl | member
      · exact firstIn
      · rcases List.mem_singleton.mp member with rfl
        exact tokenIn
  obtain ⟨layout, covered, zero, code, firstAt⟩ := atCb c2.caller
  -- The transaction's call, from the place the bundle's frame reaches.
  have facts := Lp.executionEntryFacts admits run managerInPlace
  obtain ⟨frame, running, ent⟩ := execution
  dsimp only at hrun
  subst hrun
  let ex : TopLevel.Execution := ⟨frame, ⟨0, frame.message.context, s⟩, ent⟩
  have outerOurs : Lp.Ours ex.frame.message.context := .inr posm
  obtain ⟨-, ctx2, -⟩ := Frame.enterWith_run ent2
  have ours2 : Lp.Ours f2.message.context := by
    rw [← ctx2]
    exact .inr ⟨rec2, code2⟩
  -- What the actual leg opens: the minima and the token limits at `W1`.
  obtain ⟨made, inside, after, madeMsg, item, mem⟩ := Lp.call_tried_of_prefix ex.run P spawn2
  rcases item with ⟨_, done, _⟩ | ⟨_, cr, raw, c, enters, _, _, contents⟩
  · rw [ent2] at done
    cases done
  cases enters.symm.trans ent2
  subst contents
  have madeOurs : Lp.Ours made.message.context := by rw [madeMsg]; exact ours2
  have sub := Lp.leg_ownCalls_sub mem madeOurs outerOurs
  have opens := (Lp.withdrawalUntil_tried_opensThen (min0 := ask.min0.val) (min1 := ask.min1.val)
    (fun _ _ => True) st2.world held.t ask.amount ask.recipientWord ask.deadline code2 hfork2 hcd2 hlive2
    hdl static2 (by omega) rec2 hlock1 locked1 hmgr1 hposm1 side2 hpart1 sh hg (by omega)
    (by intros; trivial) c).opens
  obtain ⟨removal0, mem0, start0⟩ := Lp.removal_mem_liquidityCallsIn madeOurs opens
  have minima := minima_of_minimaMet (MinimaMet.of_sub sub minimaMet) mem0 start0
  have owedFits := owed1 (Lp.balance_lt_of_belowLimit madeOurs opens (BelowLimit.of_sub sub below1))
    fun token0 => Lp.balance_lt_of_belowLimit madeOurs opens (BelowLimit.of_sub sub (below0 token0))
  -- What each actual removal site owes the two takes, for a call item of the leg.
  have paymentsFor : ∀ (root : CallMade) {e : Except Fault Frame.Exit}
      (r : Frame.Run ⟨0, c2, s2⟩ (.exit e)), root.inside = tried r →
      Item.call root.call root.inside root.after ∈ tried ex.run → Lp.Ours root.call.message.context →
      ∀ callback state site access after,
      Lp.NegativeRemovalSite st2.world c2 G2 held.t ask.amount ask.min0.val ask.min1.val
        ask.recipientWord callback state site access →
      Lp.ActualCallback ⟨0, c2, s2⟩ callback state →
      (∃ delta fees charge, NegativeModifyCallbackReceipt site
        (modifyChild site.context (Lp.callbackWorld st2.world c2.caller) site.state
          (Lp.valsWith st2.world c2.caller held.t ask.amount ask.min0.val ask.min1.val)
          site.state.machine.gasLeft access)
        delta fees after charge) →
      Lp.RemovalPaymentSite root st2.world c2.caller held.t ask.amount ask.min0.val ask.min1.val
        ask.recipient books.forCurrency0 books.forCurrency1
        (Lp.landingSeeds landing ex st2.world held.t) site access after := by
    intro root e r inside rmem rOurs callback state site access after atSite actual receipt
    exact Lp.removalPaymentSite_of_books (Lp.spawn_facts facts P spawn2 ent2 r)
      (fun i h => by rw [inside]; exact h)
      (fun pre h => Lp.landingSeeds_hashed landing ex st2.world held.t pre
        (hashedBy_sub (Lp.leg_everywhere_sub rmem rOurs) pre h))
      hfork2 hmgr1 hposm1 quiet1 holds1 hpart1 minima hgas related listed owedFits lockFacts locked1
      preApart tracked0 tracked1 words1 paid currency0 currency1 (fun token0 => (side0 token0).1)
      seedsApart code1.1 code1.2 (fun token0 => (code0 token0).1) (fun token0 => (code0 token0).2)
      etherAt atSite actual receipt
  -- The run.
  obtain ⟨out2, ⟨run2⟩⟩ := withdrawal_run_of_frame_books_any (root := ⟨made, tried c, after⟩)
    ask.deadline madeOurs code2 hfork2 hcd2 hlive2 hdl static2 hdepth2 rec2 hlock1 locked1 hmgr1
    hposm1 side2 holds1 hpart1 unsub1 quiet1 minima sh hG hgas related listed owedFits lockFacts
    preApart tracked0 tracked1 lower upper seedsApart layout covered zero code firstAt token pool1 paid
    apart (Lp.FirstPaysOut.of_sub sub firstPays) (pays.of_sub sub) (rules.of_sub sub)
    (paymentsFor ⟨made, tried c, after⟩ c rfl mem madeOurs)
  refine ⟨out2, run2, ?_⟩
  -- A call item of the leg is withdrawn.
  intro removal after2 rmem hctx result payoutLeg
  subst hctx
  have rOurs : Lp.Ours removal.message.context := .inr ⟨rec2, code2⟩
  have rsub := Lp.leg_ownCalls_sub rmem rOurs outerOurs
  have back : Lp.ReturnsBack ⟨removal, tried run2, after2⟩ removal.message.context s2 := by
    intro out r' cleared locked'
    cases Frame.Run.exit_unique r' run2
    cases Subsingleton.elim r' run2
    obtain ⟨gas, meter, sub', trail, res⟩ := result
    exact ⟨⟨⟨[], gas, meter, sub', trail, res⟩, locked', Lp.noRequest_of_lockWord rec2 cleared⟩, rfl⟩
  exact withdrawal_join_of_frame_books_any (f := { f2 with message := removal.message })
    (root := ⟨removal, tried run2, after2⟩) ask.deadline rfl back code2 hfork2 hcd2 hlive2 hdl static2
    hdepth2 rec2 hlock1 locked1 hmgr1 hposm1 side2 holds1 hpart1 unsub1 quiet1 minima sh hG hgas
    related listed owedFits lockFacts preApart tracked0 tracked1 lower upper seedsApart layout covered
    zero code firstAt token pool1 paid apart (Lp.FirstPaysOut.of_sub rsub firstPays) (pays.of_sub rsub)
    (rules.of_sub rsub) (paymentsFor ⟨removal, tried run2, after2⟩ run2 rfl rmem rOurs)
    fun removal' w' only start removed kept related' returns => by
      obtain ⟨_, related'⟩ := related'
      refine Lp.legEndpoints_of_samePosition removed
        (by rw [start, Lp.hasSubscriber_callbackWorld]; exact unsub1) kept
          (payoutLeg removal' w' only removed returns) (Lp.ticksLive_of_relOn removed related' ?_)
      rw [start]
      exact fun pre member => List.mem_append_left _ (listed pre member)

/-! ### The bundle, in the transaction -/

/-- The words the unsubscribe walk reads, read in `W` for a frame in `ctx` and token `t`. -/
def Lp.unsubscribeVals (W : World) (ctx : CallContext) (t : U256) :
    PositionManager.GasUnsubscribe.Vals :=
  let word := fun k => (Jaune.State.get W.state ctx.recipient).storage.get k
  let ow := word (keccakTwoWords t 0x2)
  let info := word (keccakTwoWords t 0x9)
  { t := t, cw := ctx.caller.toU256, ow := ow, apw := word (keccakTwoWords t 0x4)
    opw := word (keccakTwoWords (U256.and 0xffffffffffffffffffffffffffffffffffffffff ctx.caller.toU256)
      (keccakTwoWords (U256.and (U256.and ow 0xffffffffffffffffffffffffffffffffffffffff)
        0xffffffffffffffffffffffffffffffffffffffff) 0x5))
    sw := word (keccakTwoWords t 0x7), info := info
    sw2 := (Jaune.State.get (PositionManager.GasUnsubscribe.world1 W ctx ⟨t, 0, 0, 0, 0, 0, info, 0, 0⟩).state
      ctx.recipient).storage.get (keccakTwoWords t 0x7)
    unl := (W.transientStorage.getD managerWord.toAddress .empty).get
      PositionManager.GasUnsubscribe.lockSlot }

/-- **What the unsubscribe walk reads and tests, for the owner**: with the manager locked, the
caller the token's (nonzero) owner, and a subscriber, the walk's reads are `Lp.unsubscribeVals`,
its tests pass, and the caller is the holder. -/
theorem Lp.unsubscribeFacts {W : World} {ctx : CallContext} {t : U256}
    (hrec : ctx.recipient = Posm.addr) (locked : Locked W) (owner : Lp.owner W t = ctx.caller)
    (callerNZ : ctx.caller ≠ 0) (subNZ : Lp.subscriber W t ≠ 0) :
    PositionManager.GasUnsubscribe.Reads W ctx (Lp.unsubscribeVals W ctx t) ∧
      PositionManager.GasUnsubscribe.Facts (Lp.unsubscribeVals W ctx t) ∧
      PositionManager.GasUnsubscribe.IsHolder (Lp.unsubscribeVals W ctx t) ∧
      PositionManager.GasUnsubscribe.Reads1
        (PositionManager.GasUnsubscribe.world1 W ctx (Lp.unsubscribeVals W ctx t)) ctx
        (Lp.unsubscribeVals W ctx t) ∧
      (W.transientStorage.getD managerWord.toAddress .empty).get
        PositionManager.GasUnsubscribe.lockSlot = (Lp.unsubscribeVals W ctx t).unl := by
  have ownerWord : U256.and (Lp.unsubscribeVals W ctx t).ow addrMask = ctx.caller.toU256 := by
    rw [and_mask160]
    change ((Jaune.State.get W.state ctx.recipient).storage.get (keccakTwoWords t 0x2)).toAddress.toU256 = _
    rw [hrec]
    change (Posm.word W (keccakTwoWords t 0x2)).toAddress.toU256 = _
    rw [← Lp.owner_eq, owner]
  have subWord : U256.and (U256.and addrMask (Lp.unsubscribeVals W ctx t).sw) addrMask =
      (Lp.subscriber W t).toU256 := by
    rw [mask160_and, and_mask160_addr, ← Lp.subscriber_eq W ctx t hrec,
      PositionManager.GasCallback.subscriberWord, and_mask160, toAddress_toU256]
    rfl
  have unl0 : (Lp.unsubscribeVals W ctx t).unl = 0 := by
    change (W.transientStorage.getD managerWord.toAddress .empty).get
      PositionManager.GasUnsubscribe.lockSlot = 0
    rw [managerWord_toAddress, show PositionManager.GasUnsubscribe.lockSlot = unlockedSlot.toU256 by
      rw [← PoolManager.unlockedSlotU256_eq, ← unlockKey_word]; rfl]
    unfold Locked tload at locked
    apply U256.toNat_inj
    exact locked.trans rfl
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨?_, ?_, ?_⟩, ⟨?_⟩, ⟨rfl⟩, rfl⟩
  · rw [unl0]
    exact eqCheck_self 0
  · rw [ownerWord]
    exact eqCheck_of_ne (addr_toU256_ne_zero callerNZ)
  · rw [subWord]
    exact eqCheck_of_ne (addr_toU256_ne_zero subNZ)
  · rw [ownerWord, and_mask160_addr]
    change U256.eqCheck (U256.and ctx.caller.toU256 addrMask) _ = _
    rw [and_mask160_addr]
    exact eqCheck_self _

/-- Two runs of a frame from equal machines try the same. -/
theorem tried_eq_of_eq {a b : Frame.Running} (h : a = b) {e1 e2 : Except Fault Frame.Exit}
    (r1 : Frame.Run a (.exit e1)) (r2 : Frame.Run b (.exit e2)) : tried r1 = tried r2 := by
  subst h
  cases Frame.Run.exit_unique r1 r2
  rw [Subsingleton.elim r1 r2]

theorem running_eta {r : Frame.Running} {c : CallContext} (hpc : r.pc = 0) (hc : r.context = c) :
    r = ⟨0, c, r.state⟩ := by
  cases r
  cases hpc
  cases hc
  rfl

/-- **Uniswap v4: a liquidity provider can withdraw a subscribed position**, from the headline's
pieces. The bundle runs (`Lp.subscribed_run`): its first leg removes the subscriber, and its second
leg is withdrawn (`Lp.leg_withdrawn`); what the transaction's call kept selects what the leg kept
(`Lp.selectedIn_subscribed`), and the call returns where the leg does.

Isolated: `subscriberSet` (the subscriber read is set), `subscriberReturns` (a subscriber's frame
does not fault), `subscriberKept` and `subscriberLock` (outside the two contracts the position and
the position manager's lock are kept) and `payoutKept` (the position is the same from the removal
to where the call returns). -/
theorem v4_withdrawn_subscribed {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {books : RuleBooks}
    (forks : UnderManagerForks hist)
    (sends : SendsAs Lp.walkFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask payDepth
      (PlainRecipient hist readAt landing ask.recipient))
    (minimaMet : MinimaMet held ask (attempt execution))
    (certain : CertainThroughout hist readAt landing execution held)
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) execution.running.state.world)
    (subscribed : held.subscribed = true)
    (subscriberSet : held.subscribed = true → ∀ inHist : readAt < hist.runs.length,
      Lp.subscriber (stateWorld hist.runs[readAt].post.state) held.t ≠ 0)
    (subscriberReturns : ∀ a, PositionManager.GasUnsubscribe.SubscriberReturns a)
    (subscriberKept : ∀ c ∈ callsAmong (ownCalls [attempt execution]),
      ¬ Lp.Ours c.call.message.context → SamePosition held.t c.call.start c.after)
    (subscriberLock : ∀ c ∈ callsAmong (ownCalls [attempt execution]),
      c.call.message.context.calldata = Lp.notifyUnsubscribeCalldata held.t →
      Lp.NoRequest c.call.start → Lp.NoRequest c.after)
    (payoutKept : ∀ (removal : CallMade) (w' : World),
      liquidityCallsIn (executionDid execution) = [removal] →
      Lp.RemovedExactly removal.call.start held.t ask.amount removal.after →
      ReturnsTo execution.settled w' → SamePosition held.t removal.after w') :
    Withdrawn books held ask landing tx execution := by
  have managerInPlace := (Lp.joinPremises_of_headline' forks read sends run behave certain same).1.1
  have posmInPlace := (Lp.joinPremises_of_headline' forks read sends run behave certain same).1.2
  obtain ⟨pool, -, -, -, -⟩ := Lp.positionParts_of_same read sends.1 same
  obtain ⟨inHist, ownerNZ, ownerRead, -⟩ := read.2.1
  obtain ⟨-, -, admits, owner, ⟨live, hdl⟩, fee, carries, covers⟩ := id sends
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have ran := run
  obtain ⟨prep, f, prepares, entry⟩ := id run
  obtain ⟨kind, hrec, hcd, hcode, caller, hstatic, depth, block, -, gasLeft⟩ :=
    Lp.prepare_frame_of_carries noGas fee carries posmInPlace prepares
  obtain ⟨frameEq, entered, context, machine⟩ :=
    Lp.entered_of_prepares admits landing.gasLimit_lt prepares entry
  obtain ⟨hmgr, hposm, hlock, hlocked⟩ :=
    Lp.entryWorld_of_prepares noGas fee carries managerInPlace posmInPlace prepares entry
  subst frameEq
  have callerOwner : execution.frame.message.context.caller = held.owner := by rw [caller, owner]
  have hfork : execution.frame.message.context.block.fork ∈ managerForks := by
    rw [block]
    exact landing.fork_mem
  have hlive : execution.frame.message.context.block.timestamp.toNat ≤ ask.deadline := by
    rw [block]
    exact live
  have posm : Lp.RunsPosm execution.frame.message.context := ⟨hrec, hcode⟩
  have hrun := running_eta entered.pc context
  -- The request.
  have hlen : (removalCallWith held.pool held.t ask).length = 676 := by
    rw [removalCallWith_eq_withdrawalWith execution.running.state.world held ask pool]
    exact Lp.withdrawalUntil_length _ _ _ _ _
  have hcd' : execution.frame.message.context.calldata =
      bundleCalldata (Lp.unsubscribeCalldata held.t) (removalCallWith held.pool held.t ask) := by
    rw [hcd]
    simp only [requestOf, subscribed, ↓reduceIte]
    exact bundle_unsubscribe_eq _ hlen
  -- The gas.
  have hfresh : Sh execution.running.state.world execution.running.state [] Memory.empty
      execution.running.state.machine.gasLeft 0 :=
    ⟨entered.stack, entered.memory, (Nat.sub_zero _).symm, Nat.zero_le _, rfl⟩
  have hGlt := entered.gasLeft_lt
  have covered : Lp.withdrawGasFloorBundled (ask.gas.forSide .token0) (ask.gas.forSide .token1) ≤
      execution.running.state.machine.gasLeft := by
    rw [machine, gasLeft]
    unfold CoversGas at covers
    rw [subscribed] at covers
    exact covers
  have floor := Lp.withdrawGasFloor_of_bundled covered
  have big : 300000 ≤ execution.running.state.machine.gasLeft := by
    have h := covered
    simp only [Lp.withdrawGasFloorBundled, Lp.withdrawGasFloor, PositionManager.GasCallback.inv64,
      Bool.false_eq_true, ↓reduceIte] at h
    omega
  -- The unsubscribe walk's reads and tests.
  have ownerW : Lp.owner execution.running.state.world held.t = execution.frame.message.context.caller := by
    rw [(same inHist).1, ownerRead, callerOwner]
  have subNZ : Lp.subscriber execution.running.state.world held.t ≠ 0 := by
    rw [(same inHist).2.2.2.2.2.1]
    exact subscriberSet subscribed inHist
  obtain ⟨Rd, F, A, Re, lock⟩ := Lp.unsubscribeFacts hrec hlocked ownerW
    (callerOwner ▸ ownerNZ) subNZ
  -- The bundle's run.
  obtain ⟨out, brun, unique, calls⟩ := Lp.subscribed_run (s := execution.running.state)
    (Lp.unsubscribeVals execution.running.state.world execution.frame.message.context held.t) held.t
    (removalCallWith held.pool held.t ask) (fun _ => Lp.LegWithdrawn books held ask execution) hcode hfork hcd'
    hlen hstatic (by rw [depth]; decide) hrec hposm rfl rfl Rd F (.inl A) Re
    (by rw [managerWord_toAddress, PoolManager.code_eq_managerCode]; exact hmgr) lock subscriberReturns
    (fun W1 _ st2 P leg hW1 => by
      rw [← hW1]
      exact Lp.firstLeg_code hrun P Posm.code_size_ne hposm)
    (fun W1 _ st2 P leg hW1 f2 pend2 pc2 spawn2 c2 s2 G2 ent2 caller2 rec2 code2 cd2 static2 depth2
        block2 g64 gle sh => by
      subst hW1
      exact Lp.leg_withdrawn forks sends ran behave minimaMet certain read same subscriberKept
        subscriberLock managerInPlace hrun posm hfork hmgr hposm hlock callerOwner depth hlive hdl rfl
        leg spawn2 ent2 caller2 rec2 code2 cd2 static2 depth2 block2 (floor.trans g64) (by omega) sh)
    hfresh big (by omega)
  -- The transaction's call returns where the bundle does.
  have outcome : execution.outcome = .ok (.finished bundleResults out) :=
    unique _ ⟨by rw [← hrun]; exact execution.run⟩
  obtain ⟨meter, sub, trail, settles⟩ := settle_finished_call (output := bundleResults) (out := out) kind
  have settled : execution.settled =
      .ok (.success bundleResults out.machine.gasLeft meter out.world sub trail) := by
    unfold TopLevel.Execution.settled
    rw [outcome]
    exact settles
  have success : succeeded execution.settled = true := by
    rw [settled]
    rfl
  -- The leg, among what the call tried.
  obtain ⟨W1, -, pre, q1, unsub, inside1, after1, mid, q2, removal, inside2, after2, post, items,
    preFree, midFree, postFree, calls1, -, -, -, -, -, -, unsubRec, unsubCode, -, -, -, unsubBlock, -,
    -, -, -, -, -, -, -, -, -, removalRec, removalCode, -, -, -, -, -, -, result, legDone⟩ :=
    calls
  have triedEq : tried execution.run = tried brun := tried_eq_of_eq hrun _ _
  have mem : Item.call removal inside2 after2 ∈ tried execution.run := by
    rw [triedEq, items]
    simp only [List.mem_append, List.mem_cons, true_or, or_true]
  have removalOk : succeeded removal.result = true := by
    obtain ⟨gas, meter', sub', trail', res⟩ := result
    rw [res]
    rfl
  have plain : ∀ a, (a = manager ∨ a = Posm.addr) →
      ¬ unsub.message.context.block.rules.isPrecompile a := by
    rintro a (rfl | rfl)
    · rw [unsubBlock]
      exact (forks_notPrecompile _ hfork).1
    · rw [unsubBlock]
      exact (forks_notPrecompile _ hfork).2
  have selected : ∀ sel, sel ≠ 0xf135baaa → sel ≠ 0xaf45dd14 →
      Lp.selectedIn sel [executionDid execution] =
        Lp.selectedIn sel [(⟨removal, inside2, after2⟩ : CallMade).kept] := by
    intro sel lockSel notifySel
    rw [← withdrawal_ownCall_kept_eq_executionDid execution success]
    simp only [ownCall, CallMade.kept]
    rw [triedEq, items]
    exact Lp.selectedIn_subscribed sel lockSel notifySel (.inr posm)
      (fun ⟨⟨_, noCaller, _⟩, _⟩ => by cases noCaller) ⟨unsubRec, unsubCode⟩ ⟨removalRec, removalCode⟩
      preFree midFree postFree calls1 plain removalOk
  have liquidity : liquidityCallsIn (executionDid execution) =
      liquidityCallsIn (⟨removal, inside2, after2⟩ : CallMade).kept :=
    selected selModifyLiquidity (by decide +kernel) (by decide +kernel)
  have payments : paymentsIn (executionDid execution) =
      paymentsIn (⟨removal, inside2, after2⟩ : CallMade).kept := by
    unfold paymentsIn
    rw [takesIn_eq_selectedIn, takesIn_eq_selectedIn, selected selTake (by decide +kernel) (by decide +kernel)]
  have returnsTop : ∀ w', ReturnsTo removal.result w' → ReturnsTo execution.settled w' := by
    rintro w' ⟨⟨_, _, _, _, _, res⟩, locked', noReq'⟩
    obtain ⟨gas, meter', sub', trail', res'⟩ := result
    rw [res'] at res
    cases res
    exact ⟨⟨_, _, _, _, _, settled⟩, locked', noReq'⟩
  obtain ⟨w', r, returns, only, paid, fees, lower, unsubscribed⟩ :=
    legDone removal after2 mem rfl result fun r w' only removed returns =>
      payoutKept r w' (liquidity.trans only) removed (returnsTop w' returns)
  refine ⟨?_, w', r, returnsTop w' returns, liquidity.trans only, ?_, fees, lower, unsubscribed⟩
  · exact Lp.ran_of_isRun admits ran settled (Lp.refund_of_isRun fee ran _ _ _ _ _ _ settled)
  · unfold PaidAsOwedAt
    rw [payments]
    exact paid

/-- **Uniswap v4: a liquidity provider can withdraw**, from the headline's pieces, for a position
with or without a subscriber: `v4_withdrawn_of_headline_parts` without, `v4_withdrawn_subscribed`
with. Each case's isolated premises are guarded by it. -/
theorem v4_withdrawn_of_headline_parts' {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {books : RuleBooks}
    (forks : UnderManagerForks hist)
    (sends : SendsAs Lp.walkFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask payDepth
      (PlainRecipient hist readAt landing ask.recipient))
    (minimaMet : MinimaMet held ask (attempt execution))
    (certain : CertainThroughout hist readAt landing execution held)
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) execution.running.state.world)
    (subscriberSet : held.subscribed = true → ∀ inHist : readAt < hist.runs.length,
      Lp.subscriber (stateWorld hist.runs[readAt].post.state) held.t ≠ 0)
    (subscriberReturns : held.subscribed = true →
      ∀ a, PositionManager.GasUnsubscribe.SubscriberReturns a)
    (subscriberKept : held.subscribed = true → ∀ c ∈ callsAmong (ownCalls [attempt execution]),
      ¬ Lp.Ours c.call.message.context → SamePosition held.t c.call.start c.after)
    (subscriberLock : held.subscribed = true → ∀ c ∈ callsAmong (ownCalls [attempt execution]),
      c.call.message.context.calldata = Lp.notifyUnsubscribeCalldata held.t →
      Lp.NoRequest c.call.start → Lp.NoRequest c.after)
    (payoutKept : held.subscribed = false → ∀ (removal : CallMade) (w' : World),
      liquidityCallsIn (executionDid execution) = [removal] →
      removal.call.start = Lp.callbackWorld execution.running.state.world held.owner →
      Lp.RemovedExactly removal.call.start held.t ask.amount removal.after →
      ReturnsTo execution.settled w' → Lp.PositionKept removal.after held.t w')
    (payoutSame : held.subscribed = true → ∀ (removal : CallMade) (w' : World),
      liquidityCallsIn (executionDid execution) = [removal] →
      Lp.RemovedExactly removal.call.start held.t ask.amount removal.after →
      ReturnsTo execution.settled w' → SamePosition held.t removal.after w') :
    Withdrawn books held ask landing tx execution := by
  cases subscribed : held.subscribed
  · exact v4_withdrawn_of_headline_parts forks sends run behave minimaMet certain read same subscribed
      (payoutKept subscribed)
  · exact v4_withdrawn_subscribed forks sends run behave minimaMet certain read same subscribed
      subscriberSet (subscriberReturns subscribed) (subscriberKept subscribed)
      (subscriberLock subscribed) (payoutSame subscribed)

end Blanc.V4.Headline
