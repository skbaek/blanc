import Blanc.Uniswap.V4.Proof.IntegrityManagerSpan
import Blanc.Uniswap.V4.Proof.WithdrawalJoinPremises

/-!
# Two of the join's premises from the headline's own premises

`Lp.joinPremises_of_headline` took three premises the headline does not state as they are. Two of
them follow from what it does state:

* `rootsOK` (each root execution of the block so far enters as `RootEntry` says) holds of every
  block in progress: entered states and short call data from Jaune's recorded-run lemmas, the
  recipients from the block's steps (`Lp.landing_rootsOK`).
* `token` (currency 1 is the book's token): `CurrenciesBehave` names the book's token for every side
  whose currency is not zero, and currency 1 is not zero, since the pool's currencies are ordered
  (`currency0 < currency1`). The order is read off the ether invariant at the end of block
  `readAt`: the position holds liquidity there, so its pool is a model pool in `RelOn`, whose
  initialised branch orders the currencies (`Lp.currencies_ordered_of_read`).

`Lp.joinPremises_of_headline'` is the join's premises with both discharged; `native` stays.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Headline Proof
open Blanc.Lift.UniswapV4.PoolManager (intW toPos_intW)

/-- **The block's top-level calls so far enter as `RootEntry` says**, in every block in progress:
each is entered with call data shorter than `2^63` bytes (Jaune's recorded-run lemmas for the
system calls before the transactions and for the transactions), and its recipient is in order. -/
theorem Lp.landing_rootsOK {hist : History} (landing : BlockInProgress hist) :
    ∀ root ∈ landing.pre.executions ++ landing.txs.executions, RootEntry root := by
  have recorded : ∀ root ∈ landing.pre.executions ++ landing.txs.executions,
      ∃ record ∈ landing.pre.records ++ landing.txs.records, record.execution? = some root := by
    intro root member
    obtain ⟨record, hrec, entry⟩ := List.mem_filterMap.mp
      (show root ∈ (⟨landing.pre.records ++ landing.txs.records, landing.txs.final⟩ :
        Body.RecordedResult).executions by rw [executions_joined]; exact member)
    exact ⟨record, hrec, entry⟩
  refine Lp.rootsOK_of_landing landing (fun root member => ?_) (fun root member => ?_)
  · obtain ⟨record, hrec, entry⟩ := recorded root member
    rcases List.mem_append.mp hrec with inPre | inTxs
    · exact Body.runRecorded_preExecution_entered landing.gasLimit_lt landing.preRan record inPre
        root entry
    · exact Body.runRecorded_transactionOperations_entered landing.gasLimit_lt landing.earlier
        landing.txsRan record inTxs root entry
  · obtain ⟨record, hrec, entry⟩ := recorded root member
    rcases List.mem_append.mp hrec with inPre | inTxs
    · exact Body.runRecorded_preExecution_calldata_length_lt_two_pow_63 landing.gasLimit_lt
        landing.preRan record inPre root entry
    · exact Body.runRecorded_transactionOperations_calldata_length_lt_two_pow_63
        landing.gasLimit_lt landing.earlier landing.txsRan record inTxs root entry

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

/-- **The pool read at the end of block `readAt` has its currencies in order**
(`currency0 < currency1` as `uint160`). From the manager fresh by `readAt`, the ether in existence
fitting from the block after it was deployed, and the hash premise as read: the ether invariant
holds at the end of block `readAt` over seeds listing the position's words, the position holds
liquidity there, so its pool is an initialised model pool (`currencies_ordered_of_relOn`). -/
theorem Lp.currencies_ordered_of_read {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {landing : BlockInProgress hist} {attempted : Item}
    (forks : UnderManagerForks hist) (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (fits : EtherFitsFrom hist (freshAt + 1))
    (apart : SlotsApartAsRead hist readAt landing held attempted) :
    held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat := by
  obtain ⟨⟨⟨fresh, -⟩, early, -⟩, ⟨inHist, -, -, pool, liquidity, -⟩, holds, -⟩ := read
  have apartRead := apart inHist
  unfold WithdrawalSlotsApart ManagerSlotsApart AccountSlotsApart at apartRead
  let w := stateWorld hist.runs[readAt].post.state
  let S₀ := managerHashed hist ++ hashedBy manager (didSoFar landing ++ [attempted])
  have preApart : PreApart (S₀ ++ Lp.positionWords w held.t ++ constantPres) := by
    refine SlotsApart.preApart hist ?_ ?_
    · have list : S₀ ++ Lp.positionWords w held.t ++ constantPres =
          (hist.runs.flatMap fun r => hashedBy manager (blockDid r)) ++
            hashedBy manager (didSoFar landing ++ [attempted]) ++
            (Lp.positionWords w held.t ++ constantPres) := by
        change managerHashed hist ++ hashedBy manager (didSoFar landing ++ [attempted]) ++
          Lp.positionWords w held.t ++ constantPres = _
        rw [managerHashed_eq, List.append_assoc]
      rw [list]
      exact apartRead.1
    · exact fun x member => List.mem_append_right _ member
  obtain ⟨-, G, related, -⟩ := (blocks_ether forks fresh fits
    (fun x member => List.mem_append_left _ member) preApart readAt inHist early).1
  have listed : ∀ x ∈ (Lp.position w held.t).readPre, x ∈ S₀ ++ Lp.positionWords w held.t := by
    intro x member
    refine List.mem_append_right _ (List.mem_append_left _ (Finset.mem_toList.mpr ?_))
    refine Finset.mem_union_left _ ?_
    unfold listedPre
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_singleton_self _, List.mem_toFinset.mpr member⟩))
  have ordered := currencies_ordered_of_relOn related listed (by
    change 0 < Lp.liquidity w held.t
    rw [liquidity]
    exact holds)
  change (Lp.poolKey w held.t).currency0.toU256.toNat < (Lp.poolKey w held.t).currency1.toU256.toNat
    at ordered
  rw [pool] at ordered
  exact ordered

/-- **Currency 1 is the book's token**, from the currencies in order and their conduct: currency 1
is above currency 0, so not zero, and `CurrenciesBehave` names the book's token for it. -/
theorem Lp.token_of_ordered {books : RuleBooks} {hist : History} {freshAt : Nat}
    {landing : BlockInProgress hist} {c : CallTried} {held : Holding} {ask : Ask} {depth : Nat}
    {plain : Prop}
    (ordered : held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat)
    (behave : CurrenciesBehave books hist freshAt landing c held ask depth plain) :
    held.pool.currency1 = books.forCurrency1.token.addr := by
  have nonzero : held.pool.currency1 ≠ 0 := by
    intro zero
    rw [zero] at ordered
    exact Nat.not_lt_zero _ ordered
  have side := behave .token1
  simp only [currencyOf, nonzero, ↓reduceIte, RuleBooks.forSide] at side
  exact side.1.symm

/-- **The join's premises from the headline's parts**, with `rootsOK` and `token` discharged:
`Lp.joinPremises_of_headline` with the block's top-level calls entering by `Lp.landing_rootsOK`
and currency 1 the book's token by `Lp.token_of_ordered`, the order read at the end of block
`readAt` (`Lp.currencies_ordered_of_read`, the ether fitting from `CurrenciesBehave`'s ether side
and the hash premise from `CertainThroughout`). `native` stays a hypothesis. -/
theorem Lp.joinPremises_of_headline' {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {books : RuleBooks}
    {gasFigure : Lp.GasFigure} {depth : Nat} {plain : Prop}
    (forks : UnderManagerForks hist)
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask depth plain)
    (certain : CertainThroughout hist readAt landing execution held)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) execution.running.state.world)
    (native : held.pool.currency0 = 0) :
    let W := execution.running.state.world
    let S := Lp.landingSeeds landing execution W held.t
    let B := books.forCurrency1
    -- 1. The contracts' code where the transaction starts.
    (landing.state.getCode manager = managerCode ∧ landing.state.getCode Posm.addr = Posm.code) ∧
    -- 2. The position at `W`.
    (Lp.poolKey W held.t = held.pool ∧ Lp.NoRemovalHook (Lp.poolKey W held.t) ∧
      Lp.ApprovedOrOwner W held.owner held.t ∧ ask.amount ≤ Lp.liquidity W held.t ∧
      Lp.WordsApart W held.t) ∧
    -- 3. The token apart from the contracts.
    (B.token.addr ≠ manager ∧ B.token.addr ≠ Posm.addr) ∧
    -- 4. The books at `W`.
    ((∃ Gh, RelOn S W Gh) ∧ (∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S) ∧
      LockFactsOn S W ∧ PreApart (S ++ constantPres) ∧ Locked W ∧
      (B.token.balance W manager < 2 ^ 127 →
        ∀ i : Fin 2, Lp.owed W held.t ask.amount i < 2 ^ 127)) ∧
    -- 5. The tracked words.
    (deltaPre Posm.addr (Lp.poolKey W held.t).currency0 ∈ S ∧
      deltaPre Posm.addr (Lp.poolKey W held.t).currency1 ∈ S ∧
      bitmapPre (Lp.poolKey W held.t)
        (PoolManager.flipWordPos (PoolManager.intW (Lp.position W held.t).lo.val)
          (PoolManager.intW (Lp.poolKey W held.t).tickSpacing.val)).toInt ∈ S ∧
      bitmapPre (Lp.poolKey W held.t)
        (PoolManager.flipWordPos (PoolManager.intW (Lp.position W held.t).hi.val)
          (PoolManager.intW (Lp.poolKey W held.t).tickSpacing.val)).toInt ∈ S) ∧
    -- 6. The join's seeds apart.
    PreApart (S ++ [deltaPre Posm.addr 0, deltaPre Posm.addr B.token.addr] ++ constantPres) ∧
    -- 7. The token at the callback's world.
    ∀ a, (∀ b ∈ B.token.reads ++ B.allowanceReads,
        manager ≠ b ∧ (Lp.callbackWorld W a).state.Protected b) ∧
      TokenState (S ++ [deltaPre Posm.addr 0, deltaPre Posm.addr B.token.addr]) B.token 0
        (Lp.callbackWorld W a) 0 ∧
      (∀ s, B.allowance (Lp.callbackWorld W a) manager s = 0) ∧
      ((Lp.callbackWorld W a).state.get B.token.addr).code.size ≠ 0 ∧
      totalEther (Lp.callbackWorld W a).state < 2 ^ 256 := by
  have etherSide := behave .token0
  simp only [currencyOf, native, ↓reduceIte] at etherSide
  have token := Lp.token_of_ordered
    (Lp.currencies_ordered_of_read forks read etherSide.1.1 certain.2) behave
  exact Lp.joinPremises_of_headline forks read sends run behave certain same native token
    (Lp.landing_rootsOK landing)

end Blanc.V4
