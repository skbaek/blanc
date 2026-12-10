import Blanc.Uniswap.V4.Proof.WithdrawalBooksCovered
import Blanc.Uniswap.V4.Headline.Withdrawal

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

/-- The callback's world keeps every transient word of the manager but its lock flag. -/
theorem Lp.tload_callbackWorld (W : World) (a : Address) {k : Nat}
    (hk : k.toU256 ≠ PoolManager.GasUnlock.unlockKey) :
    tload manager (Lp.callbackWorld W a) k = tload manager W k := by
  unfold tload Lp.callbackWorld Lp.unlockedWorld tstoreWorld
  dsimp only
  rw [getD_setStorageValue_other _ _ hk,
    TransientStorage.getD_setStorageValue_ne _ (by decide +kernel : Posm.addr ≠ manager)]

/-- **The token invariant at the callback's world**, from the invariant where the request starts
with the manager's transient words all zero: raising the two locks writes the position manager's
lock word and the manager's lock flag, neither of which the books read. -/
theorem Headline.TokenState.callbackWorld {S : List Bytes} {c : Token} {W : World} {K : Nat}
    (a : Address) (h : TokenState S c 0 W K) (empty : ∀ k, tload manager W k = 0)
    (apart : PreApart (S ++ constantPres)) :
    TokenState S c 0 (Lp.callbackWorld W a) K := by
  obtain ⟨-, -, G, related, le, -⟩ := h
  have delta : ∀ x ∈ deltaPresOf S,
      tload manager (Lp.callbackWorld W a) (hashSlot x 0) = tload manager W (hashSlot x 0) := by
    intro x member
    obtain ⟨inS, -, eq⟩ := mem_deltaPresOf_iff.mp member
    rw [← eq] at inS ⊢
    exact Lp.tload_callbackWorld W a (deltaWord_ne_constants apart inS).2
  have words : ∀ k, sload manager (Lp.callbackWorld W a) k = sload manager W k := fun _ => rfl
  have count : deltaCount (Lp.callbackWorld W a) = 0 := by
    unfold deltaCount
    rw [Lp.tload_callbackWorld W a (by
      rw [← PoolManager.countSlotU256_eq]
      decide +kernel), empty]
  have nonzero : nonzeroDeltas S (Lp.callbackWorld W a) = 0 := by
    unfold nonzeroDeltas
    rw [List.filter_eq_nil_iff.mpr fun x member => by
      rw [delta x member, empty]
      exact fun h => (of_decide_eq_true h) rfl]
    rfl
  have synced : syncedCurrency (Lp.callbackWorld W a) = 0 := by
    unfold syncedCurrency
    rw [Lp.tload_callbackWorld W a (by decide +kernel), empty]
    rfl
  have balance : c.balance (Lp.callbackWorld W a) manager = c.balance W manager :=
    congrFun (c.balance_local (Lp.callbackWorld W a) W fun _ _ _ => by
      rw [Lp.callbackWorld_state]) manager
  refine ⟨⟨count.trans nonzero.symm, fun _ x member => (delta x member).trans (empty _)⟩,
    fun _ => rfl, G, relOn_sload words related, ?_, fun same => ?_⟩
  · rw [book_kept_deltas words delta, balance]
    exact le
  · rw [synced] at same
    exact absurd same.symm c.addr_ne_zero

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

/-- **The manager's words that hold a position**, at a world: what its pool's two currencies
record for it (its pool, its ticks, its record, the protocol fees). `ManagerSlotsApart` lists
them at the world the position is read in. -/
noncomputable def Lp.positionWords (w : World) (t : U256) : List Bytes :=
  (listedPre (Lp.currency w t 0) ∅ {Lp.position w t} ∪
    listedPre (Lp.currency w t 1) ∅ {Lp.position w t}).toList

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
  have key : Lp.poolKey w t = Lp.poolKey w' t := congrArg Pos.key same
  unfold Lp.positionWords Lp.currency
  rw [key, same]

/-- A hash premise over a list holds over any list whose members it lists. -/
private theorem slotsApart_of_subset {plain : Nat} {l l' : List Bytes} (sub : ∀ x ∈ l, x ∈ l')
    (apart : SlotsApart plain l') : SlotsApart plain l :=
  ⟨fun x hx y hy ne => apart.1 x (sub x hx) y (sub y hy) ne, fun x hx => apart.2 x (sub x hx)⟩

/-- **The books at the world a withdrawal's transaction call starts in, from the headline's
parts.** For a withdrawal sent as a block's next transaction, its call starting in world
`W := execution.running.state.world`: from the history's forks, the manager fresh at `freshAt`,
the block's admission and run of the transaction (`AdmittedNext`, `IsRunAs`), the pool's currencies
(ether and the token of `books.forCurrency1`) behaving (`CurrenciesBehave`), the hash premise as
read (`SlotsApartAsRead`), the position held as read at `readAt` (`HeldAtBlockEnd`), and two
premises the headline does not state (see below), over the seeds `Lp.landingSeeds … W t`:

* a ghost related to `W` over the seeds, which list the position's words; the lock facts at `W`;
  the seeds apart with the manager's constants; the manager locked at `W`, its transient words
  zero there;
* what the position is owed is below `2^127` on both sides, for any amount up to its liquidity,
  given that the manager holds less than `2^127` of the token at `W`;
* at the callback's world, for any sender: the token's invariant with nothing unposted, no
  allowance from the manager standing, and the ether in existence below `2^127`.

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
    (native : held.pool.currency0 = 0)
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
      (books.forCurrency1.token.balance W manager < 2 ^ 127 →
        ∀ x ≤ Lp.liquidity W held.t, ∀ i : Fin 2, Lp.owed W held.t x i < 2 ^ 127) ∧
      ∀ a, TokenState S books.forCurrency1.token 0 (Lp.callbackWorld W a) 0 ∧
        (∀ s, books.forCurrency1.allowance (Lp.callbackWorld W a) manager s = 0) ∧
        totalEther (Lp.callbackWorld W a).state < 2 ^ 127 := by
  intro W S
  obtain ⟨inHist, ⟨-, -, heldPool, -, -⟩⟩ := heldAt
  have same := asRead inHist
  have pool : Lp.poolKey W held.t = held.pool := (congrArg Pos.key same).trans heldPool
  -- The currencies' parts.
  have etherSide := behave .token0
  have tokenSide := behave .token1
  simp only [currencyOf, native, ↓reduceIte] at etherSide
  have tokenNonzero : held.pool.currency1 ≠ 0 := by rw [token]; exact books.forCurrency1.token.addr_ne_zero
  simp only [currencyOf, tokenNonzero, ↓reduceIte, RuleBooks.forSide] at tokenSide
  obtain ⟨⟨fitsFrom, totalNow, totalLanding⟩, -⟩ := etherSide
  obtain ⟨-, -, ⟨obeys, rulesSoFar, rulesToCall⟩, -⟩ := tokenSide
  -- The seeds and their apartness.
  have wordsEq : Lp.positionWords W held.t =
      Lp.positionWords (stateWorld hist.runs[readAt].post.state) held.t := Lp.positionWords_congr same
  have apartRead := apart inHist
  have preApart : PreApart (S ++ constantPres) := by
    refine SlotsApart.preApart hist ?_ ?_
    · unfold WithdrawalSlotsApart ManagerSlotsApart AccountSlotsApart at apartRead
      have list : S ++ constantPres =
          (hist.runs.flatMap fun r => hashedBy manager (blockDid r)) ++
            hashedBy manager (didSoFar landing ++ [attempt execution]) ++
            ((listedPre (Lp.currency (stateWorld hist.runs[readAt].post.state) held.t 0) ∅
                {Lp.position (stateWorld hist.runs[readAt].post.state) held.t} ∪
              listedPre (Lp.currency (stateWorld hist.runs[readAt].post.state) held.t 1) ∅
                {Lp.position (stateWorld hist.runs[readAt].post.state) held.t}).toList ++
              constantPres) := by
        change Lp.landingSeeds landing execution W held.t ++ constantPres = _
        unfold Lp.landingSeeds
        rw [wordsEq, managerHashed_eq, List.append_assoc]
        rfl
      rw [list]
      refine slotsApart_of_subset ?_ apartRead.1
      intro x member
      simp only [List.mem_append] at member ⊢
      rcases member with (h | h) | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inr h)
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
  have listedS : ∀ i : Fin 2, ∀ pre ∈ listedPre (Lp.currency W held.t i) ∅ {Lp.position W held.t},
      pre ∈ S := by
    intro i pre member
    refine List.mem_append_right _ (Finset.mem_toList.mpr ?_)
    fin_cases i
    · exact Finset.mem_union_left _ member
    · exact Finset.mem_union_right _ member
  obtain ⟨facts, Gh, related, -⟩ := etherState.coveredAt
  refine ⟨pool, ⟨Gh, related⟩, fun pre member => listedS 0 pre ?_, facts, preApart,
    transient unlockedSlot, transient, ?_, fun a => ⟨TokenState.callbackWorld a tokenState transient preApart,
      fun s => ?_, ?_⟩⟩
  · unfold listedPre
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_singleton_self _, List.mem_toFinset.mpr member⟩))
  · intro limit x part i
    have currency0 : Lp.currency W held.t 0 = 0 := by
      unfold Lp.currency
      rw [ite_eq_left rfl, pool, native]
    have currency1 : Lp.currency W held.t 1 = books.forCurrency1.token.addr := by
      unfold Lp.currency
      rw [ite_eq_right (by decide), pool, token]
    refine Lp.owed_lt_of_covered (S := fun _ => S) (U := fun _ => 0) (K := fun _ => 0)
      (balance := fun i => if i = 0 then etherBalance W else
        books.forCurrency1.token.balance W manager)
      (fun i => ?_) (fun _ => le_refl 0) (transient unlockedSlot) listedS (fun i => ?_)
      (Finset.mem_singleton_self _) ?_ part i
    · fin_cases i
      · change CoveredAt S (Lp.currency W held.t 0) 0 0 W (etherBalance W)
        rw [currency0]
        exact etherState.coveredAt
      · change CoveredAt S (Lp.currency W held.t 1) 0 0 W (books.forCurrency1.token.balance W manager)
        rw [currency1]
        exact tokenState.coveredAt
    · fin_cases i
      · exact lt_of_le_of_lt (bal_le_totalEther W.state manager) totalW
      · exact limit
    · rw [pool, native, token]
      exact books.forCurrency1.token.addr_ne_zero.symm
  · rw [show books.forCurrency1.allowance (Lp.callbackWorld W a) =
      books.forCurrency1.allowance W from books.forCurrency1.allowance_local _ _ fun _ _ _ => by
        rw [Lp.callbackWorld_state]]
    exact zero s
  · rw [Lp.callbackWorld_state]
    exact totalW

/-- **The join's seed form, once the position manager's two deltas are among the seeds.** The
join takes the token's state and the seeds' apartness over `seeds ++ [deltaPre Posm.addr 0,
deltaPre Posm.addr token]`; with both preimages already in `seeds` that list has the same members,
so the token's state and apartness over `seeds` serve. -/
theorem Lp.joinSeeds_of_tracked {seeds : List Bytes} {c : Token} {w : World} {K : Nat}
    (nativeIn : deltaPre Posm.addr 0 ∈ seeds) (tokenIn : deltaPre Posm.addr c.addr ∈ seeds)
    (covered : TokenState seeds c 0 w K) (apart : PreApart (seeds ++ constantPres)) :
    TokenState (seeds ++ [deltaPre Posm.addr 0, deltaPre Posm.addr c.addr]) c 0 w K ∧
      PreApart (seeds ++ [deltaPre Posm.addr 0, deltaPre Posm.addr c.addr] ++ constantPres) := by
  have same : ∀ x, x ∈ seeds ↔ x ∈ seeds ++ [deltaPre Posm.addr 0, deltaPre Posm.addr c.addr] := by
    intro x
    constructor
    · exact fun member => List.mem_append_left _ member
    · intro member
      rcases List.mem_append.mp member with member | member
      · exact member
      · rcases List.mem_cons.mp member with rfl | member
        · exact nativeIn
        · rcases List.mem_singleton.mp member with rfl
          exact tokenIn
  refine ⟨covered.congr same, preApart_sub apart fun x member => ?_⟩
  rcases List.mem_append.mp member with member | member
  · exact List.mem_append_left _ ((same x).mpr member)
  · exact List.mem_append_right _ member

end Blanc.V4
