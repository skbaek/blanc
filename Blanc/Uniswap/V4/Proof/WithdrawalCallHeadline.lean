import Blanc.Uniswap.V4.Proof.WithdrawalCallFrame
import Blanc.Uniswap.V4.Proof.WithdrawalCallPayments
import Blanc.Uniswap.V4.Proof.WithdrawalCallEtherPays

/-!
# Uniswap v4: a withdrawal made by a call (`v4_withdraws_in_call`), unsubscribed case

The call statement `v4_withdraws_in_call_headline` (`Headline/WithdrawalCall.lean`) at the gas
figure `Lp.walkFigure`, for a position with no subscriber (`withdrawnIn_call_unsubscribed`), by
composing proved pieces:

* the frame the call runs, from its first instruction, reached from the transaction's own frame
  outside the manager's code (`withdrawalCall_frame`);
* the books where the call starts (`Lp.joinBooks_of_call`), with currency 1 a token: were it ether,
  the ether invariant where the call starts would order the pool's currencies below zero
  (`Lp.ordered_of_call`);
* integrity inside the call (`outsideCall_samePosition_inCall`);
* the removal site's payments with the tariff read where the call starts
  (`Lp.removalPaymentSiteAt_of_books`), the modification's need (`Lp.modifyWithin_needAt`), the
  walks' floor (`Lp.floor_le_of_walkFigure`), and the recipient's ether (`etherPays_of_behave_call`);
* the join at the call's frame (`withdrawal_join_of_call_frame`).
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Blanc.V4 Blanc.V4.Proof
open PositionManager.GasCallback (modifyChild NegativeModifyCallbackReceipt)

/-- **The pool's currencies are in order where a call holding liquidity starts**, given the ether
in existence fitting: the ether invariant holds where the call's frame starts (as in
`Lp.joinBooks_of_call`), over seeds listing the position's words, so its pool is an initialised
model pool (`currencies_ordered_of_relOn`). -/
theorem Lp.ordered_of_call {hist : History} {freshAt : Nat}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {held : Holding} {c : CallTried} {G : Frame.Run.Node}
    {W : World} {a : Address}
    (forks : UnderManagerForks hist) (fresh : FreshAtBlockEnd hist freshAt)
    (admits : AdmittedNext landing tx admitted) (ran : IsRunAs landing tx admitted execution)
    (pool : Lp.poolKey W held.t = held.pool) (fits : EtherFits hist freshAt landing)
    (apart : WithdrawalSlotsApart hist W held.t a (callHashed landing c))
    (reached : ReachedOutside manager (rootNode execution) c.before G)
    (atG : G.start.state.world = W) (holds : 0 < Lp.liquidity W held.t) :
    held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat := by
  subst atG
  let S := Lp.callSeeds landing c G.start.state.world held.t
  have preApart : PreApart (S ++ constantPres) := by
    refine SlotsApart.preApart hist ?_ ?_
    · unfold WithdrawalSlotsApart WithdrawalSlotsApartState ManagerSlotsApartState AccountSlotsApart at apart
      have list : S ++ constantPres =
          (hist.runs.flatMap fun r => hashedBy manager (blockDid r)) ++
            hashedBy manager (callHashed landing c) ++
            (Lp.positionWords G.start.state.world held.t ++ constantPres) := by
        change Lp.callSeeds landing c G.start.state.world held.t ++ constantPres = _
        unfold Lp.callSeeds
        rw [managerHashed_eq, List.append_assoc]
      rw [list]
      exact apart.1
    · exact fun x member => List.mem_append_right _ member
  have apartSeeds : PreApart (managerHashed hist ++ hashedBy manager (callHashed landing c) ++
      Lp.positionWords G.start.state.world held.t ++ constantPres) := preApart
  have seeds : ∀ x ∈ managerHashed hist, x ∈ managerHashed hist ++
      hashedBy manager (callHashed landing c) :=
    fun x member => List.mem_append_left _ member
  have inHashed : ∀ items, (∀ item ∈ everywhere items, item ∈ everywhere (callHashed landing c)) →
      ∀ x ∈ hashedIn items, x ∈ managerHashed hist ++ hashedBy manager (callHashed landing c) := by
    intro items sub x member
    obtain ⟨item, seen, hashed⟩ := List.mem_filterMap.mp member
    exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨item, sub item seen, hashed⟩)
  have soFar := inHashed ((landing.pre.executions ++ landing.txs.executions).map executionDid)
    fun item seen => by
      unfold callHashed
      exact mem_everywhere_append.mpr (.inl (mem_everywhere_append.mpr (.inl seen)))
  have hashedBefore : HashedAmong (managerHashed hist ++ hashedBy manager (callHashed landing c))
      c.before := hashedAmong_of_hashedIn (inHashed c.before fun item seen => by
        unfold callHashed
        exact mem_everywhere_append.mpr (.inl (mem_everywhere_append.mpr (.inr seen))))
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have rootOK := Proof.execution_rootEntry admits ran
  obtain ⟨prepared, f, ⟨prepares, refund, framed⟩, entered⟩ := ran
  have joined := runRecorded_joined landing.preRan landing.txsRan
  have calls := executions_joined landing.pre landing.txs
  obtain ⟨fitsFrom, totalNow, totalLanding⟩ := fits
  obtain ⟨noRewards, paysNothing⟩ := operationsSoFar_facts landing.block landing.earlier
  obtain ⟨etherCovered, -⟩ := v4_ether_block_in_progress forks fresh fitsFrom seeds apartSeeds
    noGas (before := .init hist.now.state) rfl noRewards (by rw [paysNothing]; omega) joined
    (by rw [calls]; exact Lp.landing_rootsOK landing)
    (by rw [calls]; exact hashedAmong_of_hashedIn soFar)
  have preparedTotal : totalEther prepared.input.checkpoint.world.state < 2 ^ 127 :=
    lt_of_le_of_lt (transaction_prepare_total prepares) totalLanding
  have fitsWord : totalEther prepared.input.checkpoint.world.state < 2 ^ 256 :=
    lt_trans preparedTotal (Nat.pow_lt_pow_right (by decide) (by decide))
  obtain ⟨rootState, -⟩ := transactionStart_ether noGas admits prepares fitsWord framed entered
    etherCovered
  obtain ⟨rootCode, -⟩ := transactionStart_rootCode noGas etherCovered.1 prepares framed entered
  have rootFacts := rootOK.facts rootCode
  have rootTotal : FLe (totalEther prepared.input.checkpoint.world.state)
      execution.running.state := by
    obtain ⟨_, inputBlock, _⟩ := transaction_prepare_code managerCode_size_ne etherCovered.1 prepares
    have atCheckpoint : FLe (totalEther prepared.input.checkpoint.world.state) f.checkpoint :=
      prepare_fle (by rw [inputBlock]; exact noGas) (Nat.le_refl _) framed
    obtain ⟨running, entry, rfl⟩ := Frame.topLevelExecution?_eq_some entered
    have atEntry := enterWith_fle atCheckpoint fitsWord f.checkpoint
    rw [entry] at atEntry
    exact atEntry
  obtain ⟨etherState, -⟩ := reachedOutside_ether apartSeeds fitsWord reached _ rootFacts
    (Blanc.Lift.spine_self_mem _) hashedBefore rootTotal 0 rootState
  obtain ⟨-, Gh, related, -⟩ := etherState.coveredAt
  have listedPos : ∀ pre ∈ (Lp.position (G.start.state.world) held.t).readPre, pre ∈ S := by
    intro pre member
    refine List.mem_append_right _ (List.mem_append_left _ (Finset.mem_toList.mpr ?_))
    refine Finset.mem_union_left _ ?_
    unfold listedPre
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_singleton_self _, List.mem_toFinset.mpr member⟩))
  have order := currencies_ordered_of_relOn related listedPos holds
  change (Lp.poolKey (G.start.state.world) held.t).currency0.toU256.toNat <
    (Lp.poolKey (G.start.state.world) held.t).currency1.toU256.toNat at order
  rw [pool] at order
  exact order

/-- What a forwarding frame needs to resume its caller after a withdrawal.
The empty reply triggers a check of the position manager's code. -/
def Lp.WithdrawalReply (result : Except Fault Frame.Result) (output : Bytes) : Prop :=
  ∃ g meter w sub trail, result = .ok (.success output g meter w sub trail) ∧
    w.state.getCode Posm.addr = Posm.code

/-- **A withdrawal made by a call, for a position with no subscriber**: the call statement's
conclusion from its premises at the gas figure `Lp.walkFigure`. -/
theorem withdrawnIn_call_unsubscribed {hist : History} {freshAt posmFreshAt : Nat}
    {held : Holding} {ask : Ask} {depth : Nat} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {c : CallTried} {books : RuleBooks}
    (readFor : ReadForCall hist freshAt posmFreshAt)
    (triedIn : TriedInNext landing tx admitted execution c)
    (asks : Asks Lp.walkFigure held ask depth c.made.call)
    (ready : ReadyAt c held (sentBy c.made.call))
    (kept : KeptAsReadInside hist c.made.call.start held.t (callHashed landing c) c.made.attempt)
    (behave : CurrenciesBehave books hist freshAt landing c held ask depth
      (PlainAt c.made.call.start.state ask.recipient))
    (minimaMet : MinimaMet held ask c.made.attempt)
    (certain : CertainInside hist landing held c)
    (unsubscribed : held.subscribed = false) :
    WithdrawnIn books held ask c.made.call.result c.made.kept ∧
      Lp.WithdrawalReply c.made.call.result [] := by
  have outsideKept := outsideCall_samePosition_inCall readFor triedIn asks ready kept certain
  obtain ⟨f, s, G, startG, message, startW, back, result, insideG, gasG,
    ⟨triedG, warm, heldG, blockG, codesG⟩, reached⟩ := withdrawalCall_frame readFor triedIn asks ready
  obtain ⟨forks, placed⟩ := readFor
  obtain ⟨admits, isRun, -⟩ := triedIn
  obtain ⟨⟨⟨target, recip⟩, -, -, hstatic, kindCall⟩, ⟨-, codePosm⟩, calldata, ⟨live, hdl⟩, gasAsk,
    depthAsk, ⟨hpartHeld, holdsHeld, recipFits, covered⟩⟩ := asks
  obtain ⟨⟨ownerNZ, ownerEq, poolEq, liqEq, subEq⟩, -, callerOwner, hlocked, noReq, -⟩ := ready
  obtain ⟨-, slotsApart, -⟩ := certain
  have fresh : FreshAtBlockEnd hist freshAt := placed.1
  -- Read everything at the frame: its context `f.message.context` and its world `s.world`.
  unfold sentBy at callerOwner
  rw [message] at target recip hstatic kindCall codePosm calldata live gasAsk depthAsk callerOwner
  rw [startW] at ownerEq poolEq liqEq subEq hlocked noReq gasAsk slotsApart
  rcases G with ⟨st, ex, grun⟩
  dsimp only at startG insideG result
  subst startG
  have facts := triedG.facts
  have entered : (⟨0, f.message.context, s⟩ : Frame.Running).Entered := facts.entered
  have hfork : f.message.context.block.fork ∈ managerForks := by
    have b : f.message.context.block = landing.block := blockG
    rw [b]
    exact landing.fork_mem
  have hmgr : s.world.state.getCode manager = managerCode := facts.stored
  have hposm : s.world.state.getCode Posm.addr = Posm.code := heldG.stored
  have holds : 0 < Lp.liquidity s.world held.t := by rw [liqEq]; exact holdsHeld
  have hpart : ask.amount ≤ Lp.liquidity s.world held.t := by rw [liqEq]; exact hpartHeld
  have quiet : Lp.NoRemovalHook (Lp.poolKey s.world held.t) := by rw [poolEq]; exact covered.1
  have hside : Lp.ApprovedOrOwner s.world f.message.context.caller held.t :=
    ⟨by rw [ownerEq]; exact ownerNZ, by rw [callerOwner]; exact ownerNZ,
      .inl (by rw [ownerEq, callerOwner])⟩
  have hwarm : Posm.addr ∈ s.accessedAddresses := by
    have w := warm.1
    change f.message.context.recipient ∈ s.accessedAddresses at w
    rw [recip] at w
    exact w
  have notSubscribed : Lp.hasSubscriber s.world held.t = false := subEq.trans unsubscribed
  have request := requestOf_eq_withdrawalWith s.world held ask poolEq unsubscribed
  have paid : Lp.RecipientResolves (· = f.message.context.caller) ask.recipientWord ask.recipient := by
    refine ⟨recipFits.1, ?_⟩
    unfold Ask.recipientWord
    cases sender : ask.toSender
    · exact .inl rfl
    · exact .inr ⟨rfl, (recipFits.2 sender).trans callerOwner.symm⟩
  have writer : ask.recipient ≠ manager := recipFits.1.1
  have hot : ask.recipient = held.owner → ask.recipient ∈ s.accessedAddresses := by
    intro owner
    have w := warm.2.1
    change f.message.context.caller ∈ s.accessedAddresses at w
    rw [callerOwner, ← owner] at w
    exact w
  -- Codes at the frame: those the history ends with, through the transaction's entry.
  have codeAt : ∀ {b : Address}, (hist.now.state.getCode b).size ≠ 0 →
      ¬ isValidDelegation (hist.now.state.getCode b) →
      (s.world.state.getCode b).size ≠ 0 ∧ getDelegatedCodeAddress (s.world.state.getCode b) = none := by
    intro b size nd
    have atRoot := Lp.call_code_of_now isRun size nd rfl
    have atS : s.world.state.getCode b = hist.now.state.getCode b :=
      (codesG b (by rw [atRoot]; exact size)).trans atRoot
    rw [atS]
    refine ⟨size, ?_⟩
    unfold getDelegatedCodeAddress
    rw [ite_eq_right nd]
  -- Currency 1 is the book's token.
  have tokenSide := behave .token1
  have token : held.pool.currency1 = books.forCurrency1.token.addr := by
    by_cases ether : held.pool.currency1 = 0
    · simp only [currencyOf, ether, ↓reduceIte] at tokenSide
      have fits : EtherFits hist freshAt landing := tokenSide.1
      have ordered := Lp.ordered_of_call (W := s.world) (G := ⟨_, ex, grun⟩) forks fresh admits isRun
        poolEq fits slotsApart reached rfl holds
      rw [ether] at ordered
      exact absurd ordered (Nat.not_lt_zero _)
    · simp only [currencyOf, ether, ↓reduceIte, RuleBooks.forSide] at tokenSide
      exact tokenSide.1.symm
  have nonzero : currencyOf held.pool .token1 ≠ 0 := by
    change held.pool.currency1 ≠ 0
    rw [token]
    exact books.forCurrency1.token.addr_ne_zero
  simp only [nonzero, ↓reduceIte, RuleBooks.forSide] at tokenSide
  obtain ⟨-, reads1, -, rules, below1, pays⟩ := tokenSide
  have side0 : held.pool.currency0 ≠ 0 →
      books.forCurrency0.token.addr = held.pool.currency0 ∧
        TokenBehaves books.forCurrency0 hist freshAt landing c ask.recipient (ask.gas.forSide .token0)
          depth := by
    intro token0
    have side := behave .token0
    simp only [currencyOf, token0, ↓reduceIte, RuleBooks.forSide] at side
    exact side
  have below0 : held.pool.currency0 ≠ 0 → BelowLimit books.forCurrency0 c.made.attempt :=
    fun token0 => (side0 token0).2.2.2.2.1
  -- The books where the call starts.
  obtain ⟨⟨Gh, related⟩, positionListed, lockFacts, preApart, -, etherW, ordered, owedFits,
    tokenAt⟩ := Lp.joinBooks_of_call forks fresh admits isRun poolEq token behave slotsApart reached
      rfl startW
  have distinct : held.pool.currency0 ≠ held.pool.currency1 := fun same => by
    have order := ordered holds
    rw [same] at order
    exact Nat.lt_irrefl _ order
  let S := Lp.callSeeds landing c s.world held.t
  have booked := positionBooked_of_relOn related positionListed holds
  obtain ⟨tracked0, tracked1, lowerBitmap, upperBitmap⟩ :=
    Lp.withdrawalWords_mem (S := S) (fun x member => List.mem_append_right _ member) booked
  have wordsApart := Lp.wordsApart_of_books related positionListed holds preApart lowerBitmap
    upperBitmap
  have firstIn : deltaPre Posm.addr held.pool.currency0 ∈ S := by
    have member := tracked0
    rw [poolEq] at member
    exact member
  have tokenIn : deltaPre Posm.addr books.forCurrency1.token.addr ∈ S := by
    have member := tracked1
    rw [poolEq, token] at member
    exact member
  obtain ⟨state1, zero1, first⟩ := tokenAt f.message.context.caller
  obtain ⟨covered1, seedsApart⟩ := Lp.joinSeeds_of_tracked firstIn tokenIn state1 preApart
  have tokenApart := reads1 _ List.mem_cons_self
  have token1At := codeAt tokenApart.2.2.1 tokenApart.2.2.2
  have readsCoded : ∀ (B : RuleBook), BookReadsApart B hist →
      ∀ b ∈ B.token.reads ++ B.allowanceReads, manager ≠ b ∧ (s.world.state.get b).code.size ≠ 0 :=
    fun B reads b member =>
      ⟨(reads b (List.mem_cons_of_mem _ member)).1.symm,
        (codeAt (reads b (List.mem_cons_of_mem _ member)).2.2.1
          (reads b (List.mem_cons_of_mem _ member)).2.2.2).1⟩
  obtain ⟨layout, code⟩ := Lp.tokenLayout_of_coded f.message.context.caller (readsCoded _ reads1)
    token1At.1
  have firstAt : Lp.FirstAt held.pool.currency0 books.forCurrency0
      (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr books.forCurrency1.token.addr])
      0 0 (Lp.callbackWorld s.world f.message.context.caller) := by
    unfold Lp.FirstAt
    by_cases ether : held.pool.currency0 = 0
    · rw [ite_eq_left ether] at first ⊢
      exact lt_trans first (Nat.pow_lt_pow_right (by decide) (by decide))
    · rw [ite_eq_right ether] at first ⊢
      obtain ⟨addr0, reads0, -⟩ := side0 ether
      have coded0 := codeAt (reads0 _ List.mem_cons_self).2.2.1 (reads0 _ List.mem_cons_self).2.2.2
      refine ⟨(Lp.tokenLayout_of_coded f.message.context.caller (readsCoded _ reads0) coded0.1).1,
        first.1.congr fun x => ⟨fun member => List.mem_append_left _ member, fun member => ?_⟩,
        first.2⟩
      rcases List.mem_append.mp member with member | member
      · exact member
      · rcases List.mem_cons.mp member with rfl | member
        · exact firstIn
        · rcases List.mem_singleton.mp member with rfl
          exact tokenIn
  have apart : books.forCurrency1.token.addr ≠ manager ∧ books.forCurrency1.token.addr ≠ Posm.addr :=
    ⟨tokenApart.1, tokenApart.2.1⟩
  -- The recipient's pay, for each currency.
  have notHead : c.made.call.message.target ≠ some ask.recipient := by
    rw [message, target]
    intro same
    exact recipFits.1.2.1 (Option.some.inj same).symm
  have etherPays := etherPays_of_behave_call (G := ⟨_, ex, grun⟩) behave insideG startW hfork writer
    notHead
  have firstPays : Lp.FirstPaysOut held.pool.currency0 books.forCurrency0 books.forCurrency1 ask.recipient
      (ask.gas.forSide .token0) depth c.made.attempt := by
    by_cases token0 : held.pool.currency0 = 0
    · simp only [Lp.FirstPaysOut, token0, ↓reduceIte]
      exact etherPays token0
    obtain ⟨addr0, behaves0⟩ := side0 token0
    simp only [Lp.FirstPaysOut, token0, ↓reduceIte]
    refine ⟨addr0, by rw [← token]; exact distinct, behaves0.2.2.2.2, ?_⟩
    have apart0 := (covered.2 .token0)
    rintro cr atToken (m | p)
    · exact apart0.1 (atToken.symm.trans m.1)
    · exact apart0.2 (atToken.symm.trans p.1)
  -- The gas: the modification's need and the walks' floor, read where the call starts.
  have within := Lp.modifyWithin_needAt (held := held) (ask := ask) f.message.context.caller related
    positionListed holds hpart wordsApart
  have hgas : Lp.withdrawGasFloorAt (Lp.modifyNeed s.world held ask)
      (Lp.pairNeed (Lp.poolKey s.world held.t).currency0 (Lp.etherTariffIn s.world held ask)
        (ask.gas.forSide .token0) (ask.gas.forSide .token1)) ≤ s.machine.gasLeft := by
    rw [gasG]
    exact Lp.floor_le_of_walkFigure unsubscribed gasAsk
  -- The removal the request opens: the minima, and what is owed fits.
  have hfresh : Sh s.world s [] Memory.empty s.machine.gasLeft 0 :=
    ⟨entered.stack, entered.memory, (Nat.sub_zero _).symm, Nat.zero_le _, rfl⟩
  have hg : 32744 ≤ s.machine.gasLeft := by
    have floor := (within.floor_bounds hgas).1
    omega
  have inside : c.made.inside = tried (Frame.Run.canonical ⟨0, f.message.context, s⟩) :=
    insideG.trans (tried_eq_of_runs _ _)
  have opens := (Lp.withdrawalUntil_tried_opensThen (min0 := ask.min0.val) (min1 := ask.min1.val)
    (fun _ _ => True) s.world held.t ask.amount ask.recipientWord ask.deadline codePosm hfork
    (calldata.trans request) live hdl hstatic (by omega) recip noReq hlocked hmgr hposm hside hpart
    hfresh hwarm hg (by have := entered.gasLeft_lt; dsimp only at this; omega)
    (by intros; trivial) (Frame.Run.canonical _)).opens
  have ours : Lp.Ours c.made.call.message.context := by
    rw [message]
    exact .inr ⟨recip, codePosm⟩
  have attemptEq : c.made.attempt = .call c.made.call
      (keeping Lp.Ours (tried (Frame.Run.canonical ⟨0, f.message.context, s⟩))) c.made.after := by
    rw [CallMade.attempt, inside]
  obtain ⟨removal, mem, startAt⟩ := Lp.removal_mem_liquidityCallsIn ours opens
  rw [← attemptEq] at mem
  have minima := minima_of_minimaMet minimaMet mem startAt
  have owedNow : ∀ i : Fin 2, Lp.owed s.world held.t ask.amount i < 2 ^ 127 :=
    owedFits (Lp.balance_lt_of_belowLimit ours opens (attemptEq ▸ below1))
      (fun token0 => Lp.balance_lt_of_belowLimit ours opens (attemptEq ▸ below0 token0)) holds _ hpart
  -- What each removal site owes the takes.
  have currency0 : Lp.currency s.world held.t 0 = held.pool.currency0 := by
    unfold Lp.currency
    rw [ite_eq_left rfl, poolEq]
  have currency1 : Lp.currency s.world held.t 1 = books.forCurrency1.token.addr := by
    unfold Lp.currency
    rw [ite_eq_right (by decide), poolEq, token]
  have etherAt : held.pool.currency0 = 0 →
      EtherState (S ++ [deltaPre Posm.addr held.pool.currency0,
          deltaPre Posm.addr books.forCurrency1.token.addr]) 0
        (Lp.callbackWorld s.world f.message.context.caller) 0 ∧
      totalEther (Lp.callbackWorld s.world f.message.context.caller).state < 2 ^ 256 := by
    intro ether
    have total := first
    rw [ite_eq_left ether] at total
    refine ⟨((etherW ether).callbackWorld _ hlocked preApart).congr fun x =>
      ⟨fun member => List.mem_append_left _ member, fun member => ?_⟩,
      lt_trans total (Nat.pow_lt_pow_right (by decide) (by decide))⟩
    rcases List.mem_append.mp member with member | member
    · exact member
    · rcases List.mem_cons.mp member with rfl | member
      · exact firstIn
      · rcases List.mem_singleton.mp member with rfl
        exact tokenIn
  have payments := Lp.removalPaymentSiteAt_of_books (root := c.made) (run := grun) (B0 := books.forCurrency0)
    (B := books.forCurrency1) (g0 := ask.gas.forSide .token0) (g1 := ask.gas.forSide .token1)
    (rword := ask.recipientWord) facts insideG (Lp.callSeeds_hashed landing c s.world held.t) hfork
    hmgr hposm quiet holds hpart minima within hgas related positionListed owedNow lockFacts hlocked
    preApart tracked0 tracked1 wordsApart paid currency0 currency1 (fun token0 => (side0 token0).1)
    seedsApart token1At.1 token1At.2
    (fun token0 => by
      obtain ⟨addr0, reads0, -⟩ := side0 token0
      have apart0 := reads0 _ List.mem_cons_self
      rw [addr0] at apart0
      exact (codeAt apart0.2.2.1 apart0.2.2.2).1)
    (fun token0 => by
      obtain ⟨addr0, reads0, -⟩ := side0 token0
      have apart0 := reads0 _ List.mem_cons_self
      rw [addr0] at apart0
      exact (codeAt apart0.2.2.1 apart0.2.2.2).2)
    etherAt writer hot
  -- The join at the call's frame.
  obtain ⟨withdrawn, out, ⟨finished⟩⟩ := withdrawal_join_of_call_frame (g0 := ask.gas.forSide .token0) (d0 := depth)
    (gas := ask.gas.forSide .token1) (depth := depth) ask.deadline message back inside entered
    codePosm hfork (calldata.trans request) live hdl hstatic (by rw [Nat.max_self]; omega) recip noReq
    hlocked hmgr hposm hside holds hpart notSubscribed quiet hwarm minimaMet within hgas related
    positionListed (fun limit limit0 => owedFits limit limit0 holds _ hpart) below1 below0 lockFacts
    preApart tracked0 tracked1 lowerBitmap upperBitmap seedsApart layout covered1 zero1 code firstAt
    token poolEq paid apart firstPays pays rules payments outsideKept
  have coded := (spine_keep_code finished Posm.code_size_ne hposm).2 _ rfl
  cases Frame.Run.exit_unique grun finished
  exact ⟨withdrawn, _, _, _, _, _, result.trans (MessageExecution.settle_ok_call f [] out kindCall),
    coded⟩

end Blanc.V4.Headline
