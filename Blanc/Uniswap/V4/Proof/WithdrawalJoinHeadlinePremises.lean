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

`Lp.joinPremises_of_headline'` is the join's premises with both discharged, for currency 0 ether
or a token.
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
  have apartRead : WithdrawalSlotsApart hist (stateWorld hist.runs[readAt].post.state)
      held.t held.owner (didSoFar landing ++ [attempted]) := apart inHist
  unfold WithdrawalSlotsApart WithdrawalSlotsApartState ManagerSlotsApartState AccountSlotsApart at apartRead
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
    exact lt_of_lt_of_eq holds liquidity.symm)
  change (Lp.poolKey w held.t).currency0.toU256.toNat < (Lp.poolKey w held.t).currency1.toU256.toNat
    at ordered
  change Lp.poolKey w held.t = held.pool at pool
  rw [pool] at ordered
  exact ordered

/-- **The join's premises from the headline's parts**, with `rootsOK` and `token` discharged:
`Lp.joinPremises_of_headline` with the block's top-level calls entering by `Lp.landing_rootsOK`
and currency 1 the book's token: were currency 1 ether, `CurrenciesBehave`'s ether side would fit
the ether in existence, and the order read at the end of block `readAt`
(`Lp.currencies_ordered_of_read`, with the hash premise from `CertainThroughout`) would put
currency 0 below zero; so currency 1 is a token, the one `CurrenciesBehave` names. Currency 0 is
ether or a token. -/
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
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) execution.running.state.world) :
    let W := execution.running.state.world
    let S := Lp.landingSeeds landing execution W held.t
    let B := books.forCurrency1
    -- 1. The contracts' code where the transaction starts.
    (landing.state.getCode manager = managerCode ∧ landing.state.getCode Posm.addr = Posm.code) ∧
    -- 2. The position at `W`.
    (Lp.poolKey W held.t = held.pool ∧ Lp.NoRemovalHook (Lp.poolKey W held.t) ∧
      Lp.ApprovedOrOwner W held.owner held.t ∧ ask.amount ≤ Lp.liquidity W held.t ∧
      Lp.WordsApart W held.t) ∧
    -- 3. The tokens apart from the contracts; the currencies in order.
    (B.token.addr ≠ manager ∧ B.token.addr ≠ Posm.addr) ∧
    (held.pool.currency0 ≠ 0 → held.pool.currency0 ≠ manager ∧ held.pool.currency0 ≠ Posm.addr) ∧
    held.pool.currency0.toU256.toNat < held.pool.currency1.toU256.toNat ∧
    -- 4. The books at `W`.
    ((∃ Gh, RelOn S W Gh) ∧ (∀ pre ∈ (Lp.position W held.t).readPre, pre ∈ S) ∧
      LockFactsOn S W ∧ PreApart (S ++ constantPres) ∧ Locked W ∧
      (B.token.balance W manager < 2 ^ 127 →
        (held.pool.currency0 ≠ 0 → books.forCurrency0.token.balance W manager < 2 ^ 127) →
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
    PreApart (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr] ++ constantPres) ∧
    -- 7. The token, and currency 0, at the callback's world.
    ∀ a, (∀ b ∈ B.token.reads ++ B.allowanceReads,
        manager ≠ b ∧ (Lp.callbackWorld W a).state.Protected b) ∧
      TokenState (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr]) B.token 0
        (Lp.callbackWorld W a) 0 ∧
      (∀ s, B.allowance (Lp.callbackWorld W a) manager s = 0) ∧
      ((Lp.callbackWorld W a).state.get B.token.addr).code.size ≠ 0 ∧
      Lp.FirstAt held.pool.currency0 books.forCurrency0
        (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr]) 0 0
        (Lp.callbackWorld W a) := by
  have token : held.pool.currency1 = books.forCurrency1.token.addr := by
    have side := behave .token1
    by_cases ether : held.pool.currency1 = 0
    · simp only [currencyOf, ether, ↓reduceIte] at side
      have ordered := Lp.currencies_ordered_of_read forks read side.1.1 certain.2
      rw [ether] at ordered
      exact absurd ordered (Nat.not_lt_zero _)
    · simp only [currencyOf, ether, ↓reduceIte, RuleBooks.forSide] at side
      exact side.1.symm
  exact Lp.joinPremises_of_headline forks read sends run behave certain same token
    (Lp.landing_rootsOK landing)

end Blanc.V4
