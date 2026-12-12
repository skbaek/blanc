import Blanc.Composition.Uniswap.V4.Proof.WithdrawalBooksCovered
import Blanc.Composition.Uniswap.V4.Headline.Withdrawal

/-!
# The books where a withdrawal sent as a transaction starts, from the headline's parts

`Headline.withdrawal_join_of_frame_books` takes the manager's books at the world `W` the request
starts in and the token's state at the callback's world `Lp.callbackWorld W a`. For a withdrawal
sent as a block's next transaction (no subscriber, so `W` is where the transaction's own call
starts), this module derives them from the headline's parts: the solvency invariant carried into
the block in progress (`v4_token_at_next_call_by_rules`, `v4_ether_block_in_progress`,
`transactionStart_ether`), the hash premise as read (`SlotsApartAsRead`), and the currencies'
parts (`CurrenciesBehave`: `KeepsRulesToCall`, `EtherFits`).

* `TokenState.callbackWorld`: the token invariant crosses the raising of the two locks.
* `TokenState.congr`: the token invariant reads its seeds by membership only.
* `Lp.joinBooks_of_landing`: the books at `W` and the token's state at the callback's world.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Headline Proof
open Blanc.Lift.UniswapV4.PoolManager (intW toPos_intW)

/-- The callback's world keeps every transient word of the manager but its lock flag. -/
theorem Lp.tload_callbackWorld (W : World) (a : Address) {k : Nat}
    (hk : k.toU256 ≠ PoolManager.GasUnlock.unlockKey) :
    tload manager (Lp.callbackWorld W a) k = tload manager W k := by
  unfold tload Lp.callbackWorld Lp.unlockedWorld tstoreWorld
  dsimp only
  rw [getD_setStorageValue_other _ _ hk,
    TransientStorage.getD_setStorageValue_ne _ (by decide +kernel : Posm.addr ≠ manager)]

/-- **The token invariant at the callback's world**, from the invariant where the request starts
with the manager locked there: raising the two locks writes the position manager's lock word and
the manager's lock flag, neither of which the books read. Nothing else of the manager's transient
storage need be zero: the delta words are zero by the invariant while the manager is locked, and a
currency it has synced (with its reserve) is carried across as it stands. -/
theorem Headline.TokenState.callbackWorld {S : List Bytes} {c : Token} {W : World} {K : Nat}
    (a : Address) (h : TokenState S c 0 W K) (locked : Locked W)
    (apart : PreApart (S ++ constantPres)) :
    TokenState S c 0 (Lp.callbackWorld W a) K := by
  obtain ⟨facts, -, G, related, le, synced⟩ := h
  have delta : ∀ x ∈ deltaPresOf S,
      tload manager (Lp.callbackWorld W a) (hashSlot x 0) = tload manager W (hashSlot x 0) := by
    intro x member
    obtain ⟨inS, -, eq⟩ := mem_deltaPresOf_iff.mp member
    rw [← eq] at inS ⊢
    exact Lp.tload_callbackWorld W a (deltaWord_ne_constants apart inS).2
  have words : ∀ k, sload manager (Lp.callbackWorld W a) k = sload manager W k := fun _ => rfl
  have count : deltaCount (Lp.callbackWorld W a) = deltaCount W := by
    unfold deltaCount
    rw [Lp.tload_callbackWorld W a (by
      rw [← PoolManager.countSlotU256_eq]
      decide +kernel)]
  have nonzero : nonzeroDeltas S (Lp.callbackWorld W a) = nonzeroDeltas S W := by
    unfold nonzeroDeltas
    rw [List.filter_congr fun x member => by rw [delta x member]]
  have syncedSame : syncedCurrency (Lp.callbackWorld W a) = syncedCurrency W := by
    unfold syncedCurrency
    rw [Lp.tload_callbackWorld W a (by decide +kernel)]
  have reserveSame : syncedReserve (Lp.callbackWorld W a) = syncedReserve W := by
    unfold syncedReserve
    rw [Lp.tload_callbackWorld W a (by decide +kernel)]
  have balance : c.balance (Lp.callbackWorld W a) manager = c.balance W manager :=
    congrFun (c.balance_local (Lp.callbackWorld W a) W fun _ _ _ => by
      rw [Lp.callbackWorld_state]) manager
  refine ⟨⟨count.trans (facts.count.trans nonzero.symm), fun _ x member =>
      (delta x member).trans (facts.lockedZero locked x member)⟩,
    fun _ => rfl, G, relOn_sload words related, ?_, fun same => ?_⟩
  · rw [book_kept_deltas words delta, balance]
    exact le
  · rw [book_kept_deltas words delta, reserveSame]
    exact synced (syncedSame ▸ same)

/-- **The token invariant reads its seeds by membership only.** -/
theorem Headline.TokenState.congr {S S' : List Bytes} (same : ∀ x, x ∈ S ↔ x ∈ S') {c : Token} {U : Int}
    {w : World} {K : Nat} (h : TokenState S c U w K) : TokenState S' c U w K := by
  obtain ⟨facts, unposted, G, related, le, synced⟩ := h
  refine ⟨⟨by rw [facts.count, nonzeroDeltas_congr same], fun locked x member =>
      facts.lockedZero locked x ((deltaPresOf_congr same x).mp member)⟩,
    unposted, G, relOn_congr same related, ?_, fun s => ?_⟩
  · rw [book_congr same]
    exact le
  · rw [book_congr same]
    exact synced s

/-- **The manager's words a withdrawal of a position touches**, at a world: the position manager's
two delta words in the pool's currencies, and the tick-bitmap words of the range's two ticks. -/
noncomputable def Lp.withdrawalWords (w : World) (t : U256) : List Bytes :=
  withdrawalWordsFor (Lp.position w t)

/-- **The manager's words that hold a position**, at a world: what its pool's two currencies
record for it (its pool, its ticks, its record, the protocol fees), then the words a withdrawal of
it touches. `ManagerSlotsApart` lists them at the world the position is read in. -/
noncomputable def Lp.positionWords (w : World) (t : U256) : List Bytes :=
  managerPositionWords (Lp.position w t)

theorem Lp.read_mem_positionWords {w : World} {t : U256} {x : Bytes}
    (member : x ∈ (Lp.position w t).readPre) : x ∈ Lp.positionWords w t :=
  List.mem_append_left _ (List.mem_append_left _ member)

theorem Lp.listed_mem_positionWords {w : World} {t : U256} {x : Bytes} {i : Fin 2}
    (member : x ∈ listedPre (Lp.currency w t i) ∅ {Lp.position w t}) :
    x ∈ Lp.positionWords w t := by
  simp only [listedPre, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion,
    Finset.notMem_empty, false_and, exists_false, false_or, Finset.mem_singleton,
    exists_eq_left, List.mem_toFinset] at member
  rcases member with rfl | read
  · refine List.mem_append_left _ (List.mem_append_right _ ?_)
    unfold Lp.currency
    split
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact Lp.read_mem_positionWords read

/-- **The seeds of a withdrawal sent as a transaction**: what the manager hashed in the history,
in the block so far and in what the transaction's call tried, and the words that hold the
position at `w`. -/
noncomputable def Lp.landingSeeds {hist : History} (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (w : World) (t : U256) : List Bytes :=
  managerHashed hist ++ hashedBy manager (didSoFar landing ++ [attempt execution]) ++
    Lp.positionWords w t

/-- A position's words are read off the position: two worlds that hold the same position hold
the same words. -/
theorem Lp.positionWords_congr {w w' : World} {t : U256}
    (same : Lp.position w t = Lp.position w' t) : Lp.positionWords w t = Lp.positionWords w' t := by
  exact congrArg managerPositionWords same

/-- **A pool holding a position with liquidity has its currencies in order**, under a related
ghost whose seeds list the position's words: its pool is not uninitialised (the masked position
store would read zero liquidity), so `RelOn`'s initialised branch orders the currencies. -/
theorem currencies_ordered_of_relOn {S : List Bytes} {w : World} {G : Ghost} {p : Pos}
    (related : RelOn S w G) (listed : ∀ x ∈ p.readPre, x ∈ S)
    (holds : 0 < positionLiquidity w p) :
    p.key.currency0.toU256.toNat < p.key.currency1.toU256.toNat := by
  have idIn : p.key.idPre ∈ S :=
    listed _ (by simp only [Pos.readPre, List.mem_cons, true_or])
  have baseIn : poolPre p.key ∈ S :=
    listed _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  rcases related p.key (mem_poolKeysOf_iff.mpr ⟨idIn, baseIn⟩) with ⟨-, -, ordered⟩ | ⟨uninit, -⟩
  · exact ordered
  · have keyIn : p.keyPre ∈ S :=
      listed _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
    have posIn : positionPre p ∈ S :=
      listed _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
    have hk : posOf p.key (liquidityKeyOf p.owner (intW p.lo.val) (intW p.hi.val) p.salt) = p := by
      rw [posOf_liquidityKeyOf]
      exact toPos_intW p
    have stored := poolStoreOn_position (S := S) (w := w) (key := p.key)
      (k := liquidityKeyOf p.owner (intW p.lo.val) (intW p.hi.val) p.salt)
      (by rw [hk]; exact posIn) (by rw [hk]; exact keyIn)
    rw [hk] at stored
    have zero := congrArg Blanc.CL.Model.PositionStore.liquidity
      (uninit.positions (liquidityKeyOf p.owner (intW p.lo.val) (intW p.hi.val) p.salt))
    rw [stored] at zero
    exact absurd zero (Nat.ne_of_gt holds)

/-- **The books at the world a withdrawal's transaction call starts in, from the headline's
parts.** For a withdrawal sent as a block's next transaction, its call starting in world
`W := execution.running.state.world`: from the history's forks, the manager fresh at `freshAt`,
the block's admission and run of the transaction (`AdmittedNext`, `IsRunAs`), the pool's currencies
(ether or the token of `books.forCurrency0`, and the token of `books.forCurrency1`) behaving
(`CurrenciesBehave`), the hash premise as
read (`SlotsApartAsRead`), the position held as read at `readAt` (`HeldAtBlockEnd`), and two
premises the headline does not state (see below), over the seeds `Lp.landingSeeds … W t`:

* a ghost related to `W` over the seeds, which list the position's words; the lock facts at `W`;
  the seeds apart with the manager's constants; the manager locked at `W`, its transient words
  zero there;
* given liquidity at `W`, the pool's currencies in order;
* what the position is owed is below `2^127` on both sides, for any amount up to its positive
  liquidity, given that the manager holds less than `2^127` of each token at `W`;
* at the callback's world, for any sender: the token's invariant with nothing unposted and no
  allowance from the manager standing; and for currency 0, the ether in existence below `2^127`,
  or the first token's invariant and no allowance from the manager.

Taken beyond the headline's parts:

* `rootsOK`: the block's top-level calls so far enter as `RootEntry` says (a chain fact of a
  block in progress, proved for the blocks of a history by `RootEntry.ofBlock`);
* `asRead`: the position (its pool key and range, read from the position manager's record) is
  at `W` what it was at the end of block `readAt` (integrity of the position manager's record;
  `LeftAloneThroughout`'s `Keeps` speaks only of the owner, the liquidity and the subscriber). -/
theorem Lp.joinBooks_of_landing {hist : History} {freshAt readAt : Nat}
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
    (asRead : ∀ inHist : readAt < hist.runs.length,
      Lp.position execution.running.state.world held.t =
        Lp.position (stateWorld hist.runs[readAt].post.state) held.t) :
    let W := execution.running.state.world
    let S := Lp.landingSeeds landing execution W held.t
    Lp.poolKey W held.t = held.pool ∧ (∃ Gh, RelOn S W Gh) ∧
      (∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S) ∧ LockFactsOn S W ∧
      PreApart (S ++ constantPres) ∧ Locked W ∧ (∀ k, tload manager W k = 0) ∧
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
  obtain ⟨inHist, ⟨-, -, heldPool, -, -⟩⟩ := heldAt
  have same := asRead inHist
  have pool : Lp.poolKey W held.t = held.pool := (congrArg Pos.key same).trans heldPool
  -- The currencies' parts.
  have tokenSide := behave .token1
  have tokenNonzero : held.pool.currency1 ≠ 0 := by rw [token]; exact books.forCurrency1.token.addr_ne_zero
  simp only [currencyOf, tokenNonzero, ↓reduceIte, RuleBooks.forSide] at tokenSide
  obtain ⟨-, -, ⟨obeys, rulesSoFar, rulesToCall⟩, -⟩ := tokenSide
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
  -- The block in progress and the transaction's call.
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  obtain ⟨prepared, f, ⟨prepares, refund, framed⟩, entered⟩ := ran
  have joined := runRecorded_joined landing.preRan landing.txsRan
  have calls := executions_joined landing.pre landing.txs
  obtain ⟨tokenState, transient, zero⟩ := v4_token_at_next_call_by_rules forks fresh obeys seeds
    apartSeeds noGas (before := .init hist.now.state) rfl joined (by rw [calls]; exact rootsOK)
    (by rw [calls]; exact hashedAmong_of_hashedIn soFar) (by rw [calls]; exact rulesSoFar)
    prepares framed entered rulesToCall
  have side0 : if held.pool.currency0 = 0 then
      totalEther W.state < 2 ^ 127 ∧ CoveredAt S 0 0 0 W (etherBalance W)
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
      obtain ⟨etherState, -⟩ := transactionStart_ether noGas admits prepares
        (by omega) framed entered etherCovered
      have totalW : totalEther W.state < 2 ^ 127 := by
        obtain ⟨_, inputBlock, _⟩ := transaction_prepare_code managerCode_size_ne etherCovered.1 prepares
        have atCheckpoint : FLe (totalEther prepared.input.checkpoint.world.state) f.checkpoint :=
          prepare_fle (by rw [inputBlock]; exact noGas) (Nat.le_refl _) framed
        obtain ⟨running, entry, rfl⟩ := Frame.topLevelExecution?_eq_some entered
        have atEntry := enterWith_fle atCheckpoint (by omega) f.checkpoint
        rw [entry] at atEntry
        exact lt_of_le_of_lt atEntry preparedTotal
      exact ⟨totalW, etherState.coveredAt⟩
    · rw [ite_eq_right ether]
      have side := behave .token0
      simp only [currencyOf, ether, ↓reduceIte, RuleBooks.forSide] at side
      obtain ⟨-, -, ⟨obeys0, rulesSoFar0, rulesToCall0⟩, -⟩ := side
      obtain ⟨state0, -, zero0⟩ := v4_token_at_next_call_by_rules forks fresh obeys0 seeds
        apartSeeds noGas (before := .init hist.now.state) rfl joined (by rw [calls]; exact rootsOK)
        (by rw [calls]; exact hashedAmong_of_hashedIn soFar) (by rw [calls]; exact rulesSoFar0)
        prepares framed entered rulesToCall0
      exact ⟨state0, zero0⟩
  have listedS : ∀ i : Fin 2, ∀ pre ∈ listedPre (Lp.currency W held.t i) ∅ {Lp.position W held.t},
      pre ∈ S := by
    exact fun _ _ member => List.mem_append_right _ (Lp.listed_mem_positionWords member)
  obtain ⟨facts, Gh, related, -⟩ := tokenState.coveredAt
  have listedPos : ∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S := by
    exact fun _ member => List.mem_append_right _ (Lp.read_mem_positionWords member)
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
  refine ⟨pool, ⟨Gh, related⟩, listedPos, facts, preApart, transient unlockedSlot, transient, ordered, ?_,
    fun a => ⟨TokenState.callbackWorld a tokenState (transient unlockedSlot) preApart, fun s => ?_,
      ?_⟩⟩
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
      (fun i => ?_) (fun _ => le_refl 0) (transient unlockedSlot) listedS (fun i => ?_)
      (Finset.mem_singleton_self _) ?_ part i
    · fin_cases i
      · change CoveredAt S (Lp.currency W held.t 0) 0 0 W
          (if held.pool.currency0 = 0 then etherBalance W else books.forCurrency0.token.balance W manager)
        rw [currency0]
        by_cases ether : held.pool.currency0 = 0
        · rw [ite_eq_left ether] at side0 ⊢
          rw [ether]
          exact side0.2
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
      exact ⟨TokenState.callbackWorld a side0.1 (transient unlockedSlot) preApart, fun s => by
        rw [localAllowance]
        exact side0.2 s⟩

/-- **The join's seed form, once the position manager's two deltas are among the seeds.** The
join takes the token's state and the seeds' apartness over `seeds ++ [deltaPre Posm.addr c0,
deltaPre Posm.addr token]`; with both preimages already in `seeds` that list has the same members,
so the token's state and apartness over `seeds` serve. -/
theorem Lp.joinSeeds_of_tracked {seeds : List Bytes} {c0 : Address} {c : Token} {w : World} {K : Nat}
    (firstIn : deltaPre Posm.addr c0 ∈ seeds) (tokenIn : deltaPre Posm.addr c.addr ∈ seeds)
    (covered : TokenState seeds c 0 w K) (apart : PreApart (seeds ++ constantPres)) :
    TokenState (seeds ++ [deltaPre Posm.addr c0, deltaPre Posm.addr c.addr]) c 0 w K ∧
      PreApart (seeds ++ [deltaPre Posm.addr c0, deltaPre Posm.addr c.addr] ++ constantPres) := by
  have same : ∀ x, x ∈ seeds ↔ x ∈ seeds ++ [deltaPre Posm.addr c0, deltaPre Posm.addr c.addr] := by
    intro x
    constructor
    · exact fun member => List.mem_append_left _ member
    · intro member
      rcases List.mem_append.mp member with member | member
      · exact member
      · rcases List.mem_cons.mp member with rfl | member
        · exact firstIn
        · rcases List.mem_singleton.mp member with rfl
          exact tokenIn
  refine ⟨covered.congr same, preApart_sub apart fun x member => ?_⟩
  rcases List.mem_append.mp member with member | member
  · exact List.mem_append_left _ ((same x).mpr member)
  · exact List.mem_append_right _ member

end Blanc.V4
