import Blanc.Uniswap.V4.Proof.WithdrawalJoinHeadlinePremises

/-!
# The books at a place reached in the withdrawal's transaction

`Lp.joinBooks_of_landing` gives the manager's books at the world the transaction's own call starts
in. A subscribed position's withdrawal runs its removal later: the position manager's
`multicall` first runs `unsubscribe(t)`, which calls the subscriber's code, and only then the
removal request, from the world `W1` that call left. This module gives the books at any place
reached in the transaction's call with no frame of the manager in progress
(`ReachedOutside manager`), such as the start of the bundle's second leg:

* `reachedOutside_append`: in a frame not of `a`'s code, the place a prefix of its run reaches is
  reached outside `a`, with what the prefix did standing before it.
* `Lp.joinBooks_at_reached`: the sibling of `Lp.joinBooks_of_landing` at a reached place, from the
  same parts of the headline, with the token's rules kept along what stood before the place
  (`RulesOver`), the steps that stood there among what the transaction tried, and the position at
  the place as read (`v4_token_at_reached_by_rules`, `reachedOutside_ether`).
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Headline Proof

/-- **The place a prefix of a frame's run reaches is reached outside any other account's code**:
in a frame whose code runs as an account other than `a`, the node at the end of a prefix `p` of
its run is reached from the frame's first node, with what `p` did standing before it. -/
theorem reachedOutside_append {a : Address} {out : Except Fault Frame.Exit} :
    ∀ {r m : Frame.Running}, r.context.recipient ≠ a →
      (p : Frame.Run.Prefix r m) → (rest : Frame.Run m (.exit out)) →
      ReachedOutside a ⟨r, out, p.append rest⟩ (did p) ⟨m, out, rest⟩
  | _, _, _, .stop _, rest => by
    simp only [did, Frame.Run.stop_append]
    exact .here _
  | r, _, other, .next hs tail, rest => by
    rw [show Frame.Run.append (.next hs tail) rest = .next hs (tail.append rest) by
      rw [Frame.Run.append]]
    have step := ReachedOutside.next (a := a) (n := ⟨r, out, .next hs (tail.append rest)⟩) other
      rfl (reachedOutside_append (by exact other) tail rest)
    simpa only [headItems, did, List.singleton_append] using step
  | r, _, other, .callDone hs hen hres tail, rest => by
    rw [show Frame.Run.append (.callDone hs hen hres tail) rest =
      .callDone hs hen hres (tail.append rest) by rw [Frame.Run.append]]
    have step := ReachedOutside.next (a := a)
      (n := ⟨r, out, .callDone hs hen hres (tail.append rest)⟩) other rfl
      (reachedOutside_append (by exact other) tail rest)
    simpa only [headItems, did, List.cons_append, List.nil_append] using step
  | r, _, other, .callRan hs hen child hres tail, rest => by
    rw [show Frame.Run.append (.callRan hs hen child hres tail) rest =
      .callRan hs hen child hres (tail.append rest) by rw [Frame.Run.append]]
    have step := ReachedOutside.next (a := a)
      (n := ⟨r, out, .callRan hs hen child hres (tail.append rest)⟩) other rfl
      (reachedOutside_append (by exact other) tail rest)
    simpa only [headItems, did, List.cons_append, List.nil_append] using step
termination_by _ _ _ p => sizeOf p

/-- `Lp.joinBooks_at_reached`, with the ether invariant at the reached place when currency 0 is
ether (the ether arm of its proof, `reachedOutside_ether`). -/
theorem Lp.joinBooks_at_reached_ether {hist : History} {freshAt readAt : Nat}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {books : RuleBooks} {held : Holding} {ask : Ask}
    {depth : Nat} {plain : Prop}
    (forks : UnderManagerForks hist) (fresh : FreshAtBlockEnd hist freshAt)
    (admits : AdmittedNext landing tx admitted) (ran : IsRunAs landing tx admitted execution)
    (heldAt : HeldAtBlockEnd hist readAt held)
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask depth plain)
    (apart : SlotsApartAsRead hist readAt landing held (attempt execution))
    (rootsOK : ∀ root ∈ landing.pre.executions ++ landing.txs.executions, RootEntry root)
    {before : List Item} {n : Frame.Run.Node}
    (reached : ReachedOutside manager ⟨execution.running, execution.outcome, execution.run⟩
      before n)
    (inAttempt : ∀ b, Item.step b ∈ everywhere before → Item.step b ∈ everywhere [attempt execution])
    (rules1 : RulesOver books.forCurrency1 landing.world before (nodeWorldN n))
    (rules0 : held.pool.currency0 ≠ 0 →
      RulesOver books.forCurrency0 landing.world before (nodeWorldN n))
    (asRead : ∀ inHist : readAt < hist.runs.length,
      Lp.position (nodeWorldN n) held.t =
        Lp.position (stateWorld hist.runs[readAt].post.state) held.t) :
    let W := nodeWorldN n
    let S := Lp.landingSeeds landing execution W held.t
    (held.pool.currency0 = 0 → EtherState S 0 W 0) ∧
    Lp.poolKey W held.t = held.pool ∧ (∃ Gh, RelOn S W Gh) ∧
      (∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S) ∧ LockFactsOn S W ∧
      PreApart (S ++ constantPres) ∧ Locked W ∧
      (0 < Lp.liquidity W held.t → held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat) ∧
      (books.forCurrency1.token.balance W manager < 2 ^ 127 →
        (held.pool.currency0 ≠ 0 → books.forCurrency0.token.balance W manager < 2 ^ 127) →
        0 < Lp.liquidity W held.t →
        ∀ x ≤ Lp.liquidity W held.t, ∀ i : Fin 2, Lp.owed W held.t x i < 2 ^ 127) ∧
      ∀ a, TokenState S books.forCurrency1.token 0 (Lp.callbackWorld W a) 0 ∧
        (∀ s, books.forCurrency1.allowance (Lp.callbackWorld W a) manager s = 0) ∧
        if held.pool.currency0 = 0 then totalEther (Lp.callbackWorld W a).state < 2 ^ 127
        else TokenState S books.forCurrency0.token 0 (Lp.callbackWorld W a) 0 ∧
          ∀ s, books.forCurrency0.allowance (Lp.callbackWorld W a) manager s = 0 := by
  intro W S
  have rootOK : RootEntry execution := execution_rootEntry admits ran
  obtain ⟨inHist, ⟨-, -, heldPool, -, -⟩⟩ := heldAt
  have same := asRead inHist
  have pool : Lp.poolKey W held.t = held.pool := (congrArg Pos.key same).trans heldPool
  -- The currencies' parts.
  have tokenSide := behave .token1
  have tokenNonzero : held.pool.currency1 ≠ 0 := by
    rw [token]; exact books.forCurrency1.token.addr_ne_zero
  simp only [currencyOf, tokenNonzero, ↓reduceIte, RuleBooks.forSide] at tokenSide
  obtain ⟨-, -, ⟨obeys, rulesSoFar, -⟩, -⟩ := tokenSide
  -- The seeds and their apartness.
  have wordsEq : Lp.positionWords W held.t =
      Lp.positionWords (stateWorld hist.runs[readAt].post.state) held.t := Lp.positionWords_congr same
  have apartRead : WithdrawalSlotsApart hist (stateWorld hist.runs[readAt].post.state)
      held.t held.owner (didSoFar landing ++ [attempt execution]) := apart inHist
  have preApart : PreApart (S ++ constantPres) := by
    refine SlotsApart.preApart hist ?_ ?_
    · unfold WithdrawalSlotsApart WithdrawalSlotsApartState ManagerSlotsApartState AccountSlotsApart at apartRead
      have list : S ++ constantPres =
          (hist.runs.flatMap fun r => hashedBy manager (blockDid r)) ++
            hashedBy manager (didSoFar landing ++ [attempt execution]) ++
            (Lp.positionWords (stateWorld hist.runs[readAt].post.state) held.t ++ constantPres) := by
        change Lp.landingSeeds landing execution W held.t ++ constantPres = _
        unfold Lp.landingSeeds
        rw [wordsEq, managerHashed_eq, List.append_assoc]
      rw [list]
      exact apartRead.1
    · exact fun x member => List.mem_append_right _ member
  have apartSeeds : PreApart (managerHashed hist ++ hashedBy manager
      (didSoFar landing ++ [attempt execution]) ++ Lp.positionWords W held.t ++ constantPres) :=
    preApart
  have seeds : ∀ x ∈ managerHashed hist, x ∈ managerHashed hist ++
      hashedBy manager (didSoFar landing ++ [attempt execution]) :=
    fun x member => List.mem_append_left _ member
  have soFar : ∀ x ∈ hashedIn ((landing.pre.executions ++ landing.txs.executions).map executionDid),
      x ∈ managerHashed hist ++ hashedBy manager (didSoFar landing ++ [attempt execution]) := by
    intro x member
    obtain ⟨item, seen, hashed⟩ := List.mem_filterMap.mp member
    refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨item, ?_, hashed⟩)
    exact CallView.mem_everywhere_append.mpr (Or.inl seen)
  have hashedBefore : HashedAmong (managerHashed hist ++
      hashedBy manager (didSoFar landing ++ [attempt execution])) before := by
    intro item seen pre hashed
    cases item with
    | call made inside after => cases hashed
    | step b =>
      refine List.mem_append_right _ (List.mem_filterMap.mpr ⟨Item.step b, ?_, hashed⟩)
      exact CallView.mem_everywhere_append.mpr (Or.inr (inAttempt b seen))
  -- The block in progress and the transaction's call.
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  obtain ⟨prepared, f, ⟨prepares, refund, framed⟩, entered⟩ := ran
  have joined := runRecorded_joined landing.preRan landing.txsRan
  have calls := executions_joined landing.pre landing.txs
  obtain ⟨tokenState, locked, zero⟩ := v4_token_at_reached_by_rules forks fresh obeys seeds
    apartSeeds noGas (start := .init hist.now.state) rfl joined (by rw [calls]; exact rootsOK)
    (by rw [calls]; exact hashedAmong_of_hashedIn soFar) (by rw [calls]; exact rulesSoFar)
    prepares framed entered rootOK reached hashedBefore rules1
  have side0 : if held.pool.currency0 = 0 then
      totalEther W.state < 2 ^ 127 ∧ EtherState S 0 W 0
      else TokenState S books.forCurrency0.token 0 W 0 ∧ ∀ s, books.forCurrency0.allowance W manager s = 0 := by
    by_cases ether : held.pool.currency0 = 0
    · rw [ite_eq_left ether]
      have etherSide := behave .token0
      simp only [currencyOf, ether, ↓reduceIte] at etherSide
      obtain ⟨⟨fitsFrom, totalNow, totalLanding⟩, -⟩ := etherSide
      obtain ⟨noRewards, paysNothing⟩ := operationsSoFar_facts landing.block landing.earlier
      obtain ⟨etherCovered, -⟩ := v4_ether_block_in_progress forks fresh fitsFrom seeds apartSeeds
        noGas (before := .init hist.now.state) rfl noRewards (by rw [paysNothing]; omega) joined
        (by rw [calls]; exact rootsOK) (by rw [calls]; exact hashedAmong_of_hashedIn soFar)
      have preparedTotal : totalEther prepared.input.checkpoint.world.state < 2 ^ 127 :=
        lt_of_le_of_lt (transaction_prepare_total prepares) totalLanding
      obtain ⟨rootState, -⟩ := transactionStart_ether noGas admits prepares
        (by omega) framed entered etherCovered
      obtain ⟨rootCode, -⟩ := transactionStart_rootCode noGas etherCovered.1 prepares framed entered
      have rootTotal : FLe (totalEther prepared.input.checkpoint.world.state)
          execution.running.state := by
        obtain ⟨_, inputBlock, _⟩ := transaction_prepare_code managerCode_size_ne etherCovered.1 prepares
        have atCheckpoint : FLe (totalEther prepared.input.checkpoint.world.state) f.checkpoint :=
          prepare_fle (by rw [inputBlock]; exact noGas) (Nat.le_refl _) framed
        obtain ⟨running, entry, rfl⟩ := Frame.topLevelExecution?_eq_some entered
        have atEntry := enterWith_fle atCheckpoint (by omega) f.checkpoint
        rw [entry] at atEntry
        exact atEntry
      obtain ⟨etherState, fleAt⟩ := reachedOutside_ether apartSeeds (by omega) reached _
        (rootOK.facts rootCode) (Blanc.Lift.spine_self_mem _) hashedBefore rootTotal 0 rootState
      exact ⟨lt_of_le_of_lt fleAt preparedTotal, etherState⟩
    · rw [ite_eq_right ether]
      have side := behave .token0
      simp only [currencyOf, ether, ↓reduceIte, RuleBooks.forSide] at side
      obtain ⟨-, -, ⟨obeys0, rulesSoFar0, -⟩, -⟩ := side
      obtain ⟨state0, -, zero0⟩ := v4_token_at_reached_by_rules forks fresh obeys0 seeds
        apartSeeds noGas (start := .init hist.now.state) rfl joined (by rw [calls]; exact rootsOK)
        (by rw [calls]; exact hashedAmong_of_hashedIn soFar) (by rw [calls]; exact rulesSoFar0)
        prepares framed entered rootOK reached hashedBefore (rules0 ether)
      exact ⟨state0, zero0⟩
  have listedS : ∀ i : Fin 2, ∀ pre ∈ listedPre (Lp.currency W held.t i) ∅ {Lp.position W held.t},
      pre ∈ S := by
    intro i pre member
    refine List.mem_append_right _ (List.mem_append_left _ (Finset.mem_toList.mpr ?_))
    fin_cases i
    · exact Finset.mem_union_left _ member
    · exact Finset.mem_union_right _ member
  obtain ⟨facts, Gh, related, -⟩ := tokenState.coveredAt
  have listedPos : ∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S := by
    intro pre member
    refine listedS 0 pre ?_
    unfold listedPre
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_singleton_self _, List.mem_toFinset.mpr member⟩))
  have ordered (holds : 0 < Lp.liquidity W held.t) :
      held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat := by
    have order := currencies_ordered_of_relOn related listedPos holds
    change (Lp.poolKey W held.t).currency0.toU256.toNat < (Lp.poolKey W held.t).currency1.toU256.toNat
      at order
    rw [pool] at order
    exact order
  have localAllowance (B : RuleBook) (a : Address) :
      B.allowance (Lp.callbackWorld W a) = B.allowance W :=
    B.allowance_local _ _ fun _ _ _ => by rw [Lp.callbackWorld_state]
  refine ⟨fun ether => by rw [ite_eq_left ether] at side0; exact side0.2,
    pool, ⟨Gh, related⟩, listedPos, facts, preApart, locked, ordered, ?_,
    fun a => ⟨TokenState.callbackWorld a tokenState locked preApart, fun s => ?_, ?_⟩⟩
  · intro limit limit0 holds x part i
    have currency0 : Lp.currency W held.t 0 = held.pool.currency0 := by
      unfold Lp.currency
      rw [ite_eq_left rfl, pool]
    have currency1 : Lp.currency W held.t 1 = books.forCurrency1.token.addr := by
      unfold Lp.currency
      rw [ite_eq_right (by decide), pool, token]
    refine Lp.owed_lt_of_covered (S := fun _ => S) (U := fun _ => 0) (K := fun _ => 0)
      (balance := fun i => if i = 0 then
        (if held.pool.currency0 = 0 then etherBalance W else books.forCurrency0.token.balance W manager)
        else books.forCurrency1.token.balance W manager)
      (fun i => ?_) (fun _ => le_refl 0) locked listedS (fun i => ?_)
      (Finset.mem_singleton_self _) ?_ part i
    · fin_cases i
      · change CoveredAt S (Lp.currency W held.t 0) 0 0 W
          (if held.pool.currency0 = 0 then etherBalance W else books.forCurrency0.token.balance W manager)
        rw [currency0]
        by_cases ether : held.pool.currency0 = 0
        · rw [ite_eq_left ether] at side0 ⊢
          rw [ether]
          exact side0.2.coveredAt
        · rw [ite_eq_right ether] at side0 ⊢
          have side := behave .token0
          simp only [currencyOf, ether, ↓reduceIte, RuleBooks.forSide] at side
          rw [← side.1]
          exact side0.1.coveredAt
      · change CoveredAt S (Lp.currency W held.t 1) 0 0 W (books.forCurrency1.token.balance W manager)
        rw [currency1]
        exact tokenState.coveredAt
    · fin_cases i
      · change (if held.pool.currency0 = 0 then etherBalance W else
          books.forCurrency0.token.balance W manager) < 2 ^ 127
        by_cases ether : held.pool.currency0 = 0
        · rw [ite_eq_left ether] at side0 ⊢
          exact lt_of_le_of_lt (bal_le_totalEther W.state manager) side0.1
        · rw [ite_eq_right ether]
          exact limit0 ether
      · exact limit
    · rw [pool]
      intro same
      have order := ordered holds
      rw [same] at order
      exact Nat.lt_irrefl _ order
  · rw [localAllowance]
    exact zero s
  · by_cases ether : held.pool.currency0 = 0
    · rw [ite_eq_left ether] at side0 ⊢
      rw [Lp.callbackWorld_state]
      exact side0.1
    · rw [ite_eq_right ether] at side0 ⊢
      exact ⟨TokenState.callbackWorld a side0.1 locked preApart, fun s => by
        rw [localAllowance]
        exact side0.2 s⟩

/-- **The books at a place reached in a withdrawal's transaction, from the headline's parts.**
The sibling of `Lp.joinBooks_of_landing` at a place `n` reached from the first instruction of the
transaction's call with no frame of the manager in progress, its world
`W1 := nodeWorldN n`, over the seeds `Lp.landingSeeds … W1 t`: from the same parts of the
headline, and

* `reached`: the walk to the place;
* `inAttempt`: each step that stood before the place is one the transaction's call tried (as
  `attempt` lists it), so the seeds hold what the manager hashed there;
* `rules1`, `rules0`: the token, and currency 0 when it is a token, keep the rules from where the
  transaction lands along what stood before the place to `W1` (for the call's first instruction,
  the third part of `KeepsRulesToCall`);
* `asRead`: the position (its key and range) is at `W1` what it was at the end of block `readAt`.

The conclusion is `Lp.joinBooks_of_landing`'s at `W1`, the manager locked there (its transient
words need not be zero). -/
theorem Lp.joinBooks_at_reached {hist : History} {freshAt readAt : Nat}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {books : RuleBooks} {held : Holding} {ask : Ask}
    {depth : Nat} {plain : Prop}
    (forks : UnderManagerForks hist) (fresh : FreshAtBlockEnd hist freshAt)
    (admits : AdmittedNext landing tx admitted) (ran : IsRunAs landing tx admitted execution)
    (heldAt : HeldAtBlockEnd hist readAt held)
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask depth plain)
    (apart : SlotsApartAsRead hist readAt landing held (attempt execution))
    (rootsOK : ∀ root ∈ landing.pre.executions ++ landing.txs.executions, RootEntry root)
    {before : List Item} {n : Frame.Run.Node}
    (reached : ReachedOutside manager ⟨execution.running, execution.outcome, execution.run⟩
      before n)
    (inAttempt : ∀ b, Item.step b ∈ everywhere before → Item.step b ∈ everywhere [attempt execution])
    (rules1 : RulesOver books.forCurrency1 landing.world before (nodeWorldN n))
    (rules0 : held.pool.currency0 ≠ 0 →
      RulesOver books.forCurrency0 landing.world before (nodeWorldN n))
    (asRead : ∀ inHist : readAt < hist.runs.length,
      Lp.position (nodeWorldN n) held.t =
        Lp.position (stateWorld hist.runs[readAt].post.state) held.t) :
    let W := nodeWorldN n
    let S := Lp.landingSeeds landing execution W held.t
    Lp.poolKey W held.t = held.pool ∧ (∃ Gh, RelOn S W Gh) ∧
      (∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S) ∧ LockFactsOn S W ∧
      PreApart (S ++ constantPres) ∧ Locked W ∧
      (0 < Lp.liquidity W held.t → held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat) ∧
      (books.forCurrency1.token.balance W manager < 2 ^ 127 →
        (held.pool.currency0 ≠ 0 → books.forCurrency0.token.balance W manager < 2 ^ 127) →
        0 < Lp.liquidity W held.t →
        ∀ x ≤ Lp.liquidity W held.t, ∀ i : Fin 2, Lp.owed W held.t x i < 2 ^ 127) ∧
      ∀ a, TokenState S books.forCurrency1.token 0 (Lp.callbackWorld W a) 0 ∧
        (∀ s, books.forCurrency1.allowance (Lp.callbackWorld W a) manager s = 0) ∧
        if held.pool.currency0 = 0 then totalEther (Lp.callbackWorld W a).state < 2 ^ 127
        else TokenState S books.forCurrency0.token 0 (Lp.callbackWorld W a) 0 ∧
          ∀ s, books.forCurrency0.allowance (Lp.callbackWorld W a) manager s = 0 :=
  (Lp.joinBooks_at_reached_ether forks fresh admits ran heldAt token behave apart rootsOK reached
    inAttempt rules1 rules0 asRead).2

end Blanc.V4
