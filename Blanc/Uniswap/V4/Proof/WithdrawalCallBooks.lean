import Blanc.Uniswap.V4.Proof.CallTriedReached
import Blanc.Uniswap.V4.Proof.IntegritySpanBlocks
import Blanc.Uniswap.V4.Proof.SolvencyInProgressCall
import Blanc.Uniswap.V4.Proof.WithdrawalJoinHeadlinePremises

/-!
# The books where a withdrawal call starts

`Lp.joinBooks_of_landing` gives the books where a transaction's own call starts. A call tried
inside the transaction starts later, in the middle of frames that may yet fail.
`Lp.joinBooks_of_call` gives the same books where such a call starts, for a call whose frame is
reached from the transaction's own frame outside the manager's code (`ReachedOutside manager`,
which `callsTried_reached` gives from `NoFrameInProgress manager`): the token invariant by the
rules up to the call (`v4_token_at_reached_by_rules`, with `KeepsRulesToCall`'s part over what the
transaction did before the call) and the ether invariant (`reachedOutside_ether`), over the call's
seeds (`Lp.callSeeds`: what the manager hashed in the history and in the call's hash list
`callHashed`, and the words that hold the position where the call starts).
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Headline Proof

/-- **The seeds of a withdrawal made by a call**: what the manager hashed in the history and in
the call's hash list (`callHashed`), and the words that hold the position at `w`. For the
transaction's own call they are `Lp.landingSeeds` (`callHashed_ownCall`). -/
noncomputable def Lp.callSeeds {hist : History} (landing : BlockInProgress hist) (c : CallTried)
    (w : World) (t : U256) : List Bytes :=
  managerHashed hist ++ hashedBy manager (callHashed landing c) ++ Lp.positionWords w t

/-- **The books where a withdrawal call starts.** For a call `c` tried in the block's next
transaction, whose frame `G` is reached from the transaction's own frame outside the manager's
code with what the transaction did before the call standing before it, starting in world `W`:
from the history's forks, the manager fresh at `freshAt`, the pool's currencies behaving for the
call (`CurrenciesBehave` at `c`) and the call's hash premise for the position at `W`
(`WithdrawalSlotsApart` over `callHashed`), over the seeds `Lp.callSeeds landing c W t`:

* a ghost related to `W` over the seeds, which list the position's words; the lock facts at `W`;
  the seeds apart with the manager's constants; the manager locked at `W`;
* given liquidity at `W`, the pool's currencies in order;
* what the position is owed is below `2^127` on both sides, for any amount up to its positive
  liquidity, given that the manager holds less than `2^127` of each token at `W`;
* at the callback's world, for any sender: the token's invariant with nothing unposted and no
  allowance from the manager standing; and for currency 0, the ether in existence below `2^127`,
  or the first token's invariant and no allowance from the manager. -/
theorem Lp.joinBooks_of_reached {hist : History} {freshAt : Nat}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {books : RuleBooks} {held : Holding} {ask : Ask}
    {depth : Nat} {plain : Prop} {c : CallTried} {before : List Item} {G : Frame.Run.Node}
    {W : World}
    (forks : UnderManagerForks hist) (fresh : FreshAtBlockEnd hist freshAt)
    (admits : AdmittedNext landing tx admitted) (ran : IsRunAs landing tx admitted execution)
    (pool : Lp.poolKey W held.t = held.pool)
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (behave : CurrenciesBehave books hist freshAt landing c held ask depth plain)
    (apart : ManagerSlotsApart hist W held.t (callHashed landing c))
    (reached : ReachedOutside manager (rootNode execution) before G)
    (beforeIn : ∀ b, Item.step b ∈ everywhere before → Item.step b ∈ everywhere (callHashed landing c))
    (atG : G.start.state.world = W)
    (rules1 : RulesOver books.forCurrency1 landing.world before W)
    (rules0 : held.pool.currency0 ≠ 0 → RulesOver books.forCurrency0 landing.world before W) :
    let S := Lp.callSeeds landing c W held.t
    (∃ Gh, RelOn S W Gh) ∧
      (∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S) ∧ LockFactsOn S W ∧
      PreApart (S ++ constantPres) ∧ Locked W ∧
      (held.pool.currency0 = 0 → EtherState S 0 W 0) ∧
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
  intro S
  subst atG
  -- The currencies' parts.
  have tokenSide := behave .token1
  have tokenNonzero : held.pool.currency1 ≠ 0 := by rw [token]; exact books.forCurrency1.token.addr_ne_zero
  simp only [currencyOf, tokenNonzero, ↓reduceIte, RuleBooks.forSide] at tokenSide
  obtain ⟨-, -, ⟨obeys, rulesSoFar, -⟩, -⟩ := tokenSide
  -- The seeds and their apartness.
  have preApart : PreApart (S ++ constantPres) := by
    refine SlotsApart.preApart hist ?_ ?_
    · unfold ManagerSlotsApart ManagerSlotsApartState managerPositionWords AccountSlotsApart at apart
      have list : S ++ constantPres =
          (hist.runs.flatMap fun r => hashedBy manager (blockDid r)) ++
            hashedBy manager (callHashed landing c) ++
            (Lp.positionWords G.start.state.world held.t ++ constantPres) := by
        change Lp.callSeeds landing c G.start.state.world held.t ++ constantPres = _
        unfold Lp.callSeeds
        rw [managerHashed_eq, List.append_assoc]
      rw [list]
      exact apart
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
      before := by
    intro item seen pre hashed
    cases item with
    | call made inside after => cases hashed
    | step b =>
      exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨Item.step b, beforeIn b seen, hashed⟩)
  -- The block in progress and the transaction's call.
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have rootOK := Proof.execution_rootEntry admits ran
  obtain ⟨prepared, f, ⟨prepares, refund, framed⟩, entered⟩ := ran
  have joined := runRecorded_joined landing.preRan landing.txsRan
  have calls := executions_joined landing.pre landing.txs
  have rulesToPlace : RulesOver books.forCurrency1 landing.world before (G.start.state.world) :=
    rules1
  obtain ⟨tokenState, locked, zero⟩ := v4_token_at_reached_by_rules forks fresh obeys seeds
    apartSeeds noGas (start := .init hist.now.state) rfl joined (by rw [calls]; exact Lp.landing_rootsOK landing)
    (by rw [calls]; exact hashedAmong_of_hashedIn soFar) (by rw [calls]; exact rulesSoFar)
    prepares framed entered rootOK reached hashedBefore rulesToPlace
  have side0 : if held.pool.currency0 = 0 then
      totalEther (G.start.state.world).state < 2 ^ 127 ∧ EtherState S 0 (G.start.state.world) 0
      else TokenState S books.forCurrency0.token 0 (G.start.state.world) 0 ∧
        ∀ s, books.forCurrency0.allowance (G.start.state.world) manager s = 0 := by
    by_cases ether : held.pool.currency0 = 0
    · rw [ite_eq_left ether]
      have etherSide := behave .token0
      simp only [currencyOf, ether, ↓reduceIte] at etherSide
      obtain ⟨⟨fitsFrom, totalNow, totalLanding⟩, -⟩ := etherSide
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
      obtain ⟨etherState, atG⟩ := reachedOutside_ether apartSeeds fitsWord reached _ rootFacts
        (Blanc.Lift.spine_self_mem _) hashedBefore rootTotal 0 rootState
      exact ⟨lt_of_le_of_lt atG preparedTotal, etherState⟩
    · rw [ite_eq_right ether]
      have side := behave .token0
      simp only [currencyOf, ether, ↓reduceIte, RuleBooks.forSide] at side
      obtain ⟨-, -, ⟨obeys0, rulesSoFar0, -⟩, -⟩ := side
      have rulesToPlace0 : RulesOver books.forCurrency0 landing.world before (G.start.state.world) :=
        rules0 ether
      obtain ⟨state0, -, zero0⟩ := v4_token_at_reached_by_rules forks fresh obeys0 seeds
        apartSeeds noGas (start := .init hist.now.state) rfl joined
        (by rw [calls]; exact Lp.landing_rootsOK landing)
        (by rw [calls]; exact hashedAmong_of_hashedIn soFar) (by rw [calls]; exact rulesSoFar0)
        prepares framed entered rootOK reached hashedBefore rulesToPlace0
      exact ⟨state0, zero0⟩
  have listedS : ∀ i : Fin 2, ∀ pre ∈ listedPre (Lp.currency (G.start.state.world) held.t i) ∅
      {Lp.position (G.start.state.world) held.t}, pre ∈ S := by
    intro i pre member
    refine List.mem_append_right _ (List.mem_append_left _ (Finset.mem_toList.mpr ?_))
    fin_cases i
    · exact Finset.mem_union_left _ member
    · exact Finset.mem_union_right _ member
  obtain ⟨facts, Gh, related, -⟩ := tokenState.coveredAt
  have listedPos : ∀ pre ∈ (Lp.position (G.start.state.world) held.t).readPre, pre ∈ S := by
    intro pre member
    refine listedS 0 pre ?_
    unfold listedPre
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_singleton_self _, List.mem_toFinset.mpr member⟩))
  have ordered (holds : 0 < Lp.liquidity (G.start.state.world) held.t) :
      held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat := by
    have order := currencies_ordered_of_relOn related listedPos holds
    change (Lp.poolKey (G.start.state.world) held.t).currency0.toU256.toNat <
      (Lp.poolKey (G.start.state.world) held.t).currency1.toU256.toNat at order
    rw [pool] at order
    exact order
  have localAllowance (B : RuleBook) (a : Address) :
      B.allowance (Lp.callbackWorld (G.start.state.world) a) = B.allowance (G.start.state.world) :=
    B.allowance_local _ _ fun _ _ _ => by rw [Lp.callbackWorld_state]
  refine ⟨⟨Gh, related⟩, listedPos, facts, preApart, locked, fun ether => by
      rw [ite_eq_left ether] at side0
      exact side0.2, ordered, ?_,
    fun a => ⟨TokenState.callbackWorld a tokenState locked preApart, fun s => ?_, ?_⟩⟩
  · intro limit limit0 holds x part i
    have currency0 : Lp.currency (G.start.state.world) held.t 0 = held.pool.currency0 := by
      unfold Lp.currency
      rw [ite_eq_left rfl, pool]
    have currency1 : Lp.currency (G.start.state.world) held.t 1 = books.forCurrency1.token.addr := by
      unfold Lp.currency
      rw [ite_eq_right (by decide), pool, token]
    refine Lp.owed_lt_of_covered (S := fun _ => S) (U := fun _ => 0) (K := fun _ => 0)
      (balance := fun i => if i = 0 then
        (if held.pool.currency0 = 0 then etherBalance (G.start.state.world)
          else books.forCurrency0.token.balance (G.start.state.world) manager)
        else books.forCurrency1.token.balance (G.start.state.world) manager)
      (fun i => ?_) (fun _ => le_refl 0) locked listedS (fun i => ?_)
      (Finset.mem_singleton_self _) ?_ part i
    · fin_cases i
      · change CoveredAt S (Lp.currency (G.start.state.world) held.t 0) 0 0 (G.start.state.world)
          (if held.pool.currency0 = 0 then etherBalance (G.start.state.world)
            else books.forCurrency0.token.balance (G.start.state.world) manager)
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
      · change CoveredAt S (Lp.currency (G.start.state.world) held.t 1) 0 0 (G.start.state.world)
          (books.forCurrency1.token.balance (G.start.state.world) manager)
        rw [currency1]
        exact tokenState.coveredAt
    · fin_cases i
      · change (if held.pool.currency0 = 0 then etherBalance (G.start.state.world) else
          books.forCurrency0.token.balance (G.start.state.world) manager) < 2 ^ 127
        by_cases ether : held.pool.currency0 = 0
        · rw [ite_eq_left ether] at side0 ⊢
          exact lt_of_le_of_lt (bal_le_totalEther (G.start.state.world).state manager) side0.1
        · rw [ite_eq_right ether]
          exact limit0 ether
      · exact limit
    · change (Lp.poolKey G.start.state.world held.t).currency0 ≠
        (Lp.poolKey G.start.state.world held.t).currency1
      rw [pool]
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

/-- **The books where a withdrawal call starts**: `Lp.joinBooks_of_reached` at the call's frame
`G`, with what the transaction did before the call (`c.before`, in the call's hash list), the
token's rules up to the call from `KeepsRulesToCall`, and the manager's half of the call's hash
premise. -/
theorem Lp.joinBooks_of_call {hist : History} {freshAt : Nat}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {books : RuleBooks} {held : Holding} {ask : Ask}
    {depth : Nat} {plain : Prop} {c : CallTried} {G : Frame.Run.Node} {W : World} {a : Address}
    (forks : UnderManagerForks hist) (fresh : FreshAtBlockEnd hist freshAt)
    (admits : AdmittedNext landing tx admitted) (ran : IsRunAs landing tx admitted execution)
    (pool : Lp.poolKey W held.t = held.pool)
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (behave : CurrenciesBehave books hist freshAt landing c held ask depth plain)
    (apart : WithdrawalSlotsApart hist W held.t a (callHashed landing c))
    (reached : ReachedOutside manager (rootNode execution) c.before G)
    (atG : G.start.state.world = W) (start : c.made.call.start = W) :
    let S := Lp.callSeeds landing c W held.t
    (∃ Gh, RelOn S W Gh) ∧
      (∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S) ∧ LockFactsOn S W ∧
      PreApart (S ++ constantPres) ∧ Locked W ∧
      (held.pool.currency0 = 0 → EtherState S 0 W 0) ∧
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
  have toCall (B : RuleBook) (side : RulesOver B landing.world c.before c.made.call.start) :
      RulesOver B landing.world c.before W := by
    rw [← start]
    exact side
  have tokenSide := behave .token1
  have tokenNonzero : held.pool.currency1 ≠ 0 := by rw [token]; exact books.forCurrency1.token.addr_ne_zero
  simp only [currencyOf, tokenNonzero, ↓reduceIte, RuleBooks.forSide] at tokenSide
  refine Lp.joinBooks_of_reached forks fresh admits ran pool token behave apart.1 reached
    (fun b seen => by
      unfold callHashed
      exact mem_everywhere_append.mpr (.inl (mem_everywhere_append.mpr (.inr seen))))
    atG (toCall _ tokenSide.2.2.1.2.2) fun ether => ?_
  have side := behave .token0
  simp only [currencyOf, ether, ↓reduceIte, RuleBooks.forSide] at side
  exact toCall _ side.2.2.1.2.2

/-- The manager's hash premise for a position reads only the position, so it carries to a world
with the same position. -/
theorem ManagerSlotsApart.of_position {hist : History} {w w' : World} {t : U256} {run : List Item}
    (apart : ManagerSlotsApart hist w t run) (same : Lp.position w t = Lp.position w' t) :
    ManagerSlotsApart hist w' t run := by
  change AccountSlotsApart manager plainSlots hist run (managerPositionWords (Lp.position w' t))
  rw [← same]
  exact apart

end Blanc.V4
