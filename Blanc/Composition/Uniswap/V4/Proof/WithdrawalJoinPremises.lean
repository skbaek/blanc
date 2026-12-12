import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinSeeds

/-!
# The join's premises, from the headline's parts

`Lp.joinPremises_of_headline` assembles, from the parts of the withdrawal headline (`v4_withdrawal_pays_headline`; what is read at
block ends, what the owner sends, the run of the transaction's call, the currencies' conduct and
what is virtually certain) and the integrity premise `SamePosition` (the position at the call is
the one read), every premise of the transaction's join (`v4_withdrawn_of_sends`) about where the
contracts and the position stand, and every premise of the withdrawal's join
(`withdrawal_join_of_frame_books`) about the books, the seeds and the token, at the world
`W := execution.running.state.world` the transaction's call starts in, with the seeds
`S := Lp.landingSeeds landing execution W held.t`.

What stays a hypothesis:

* `rootsOK`: each root execution recorded in the block so far entered its frame with a recipient
  that is no precompile and calldata below `2^63` bytes (`RootEntry`). The entry and size parts
  are Jaune facts that are private there (`FrameRun/EnteredExecutions.lean`,
  `FrameRun/Sized.lean`).
* `token`: currency 1 is the book's token (`Lp.joinPremises_of_headline'` discharges it).
* the owed amounts are below `2^127` only given the manager's balance of each token below `2^127`; the
  join's walk gives that balance where the removal opens (`Lp.balance_lt_of_belowLimit`).
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Headline Proof

/-- **The join's premises from the headline's parts.** For a history under the manager's forks,
what is read at block ends, the withdrawal sent as the block's next transaction and run as
`execution`, the currencies behaving (ether or a token for `currency0`, the book's token for
`currency1`),
the virtually-certain part, the position at the call as read (`SamePosition`), and the root
executions of the block so far entering their frames (`rootsOK`), at
`W := execution.running.state.world` and `S := Lp.landingSeeds landing execution W held.t`:

1. Where the block's next transaction starts, the manager and the position manager hold their
   code.
2. At `W`, the position's pool is the one read, its hook has no removal callback, the owner may
   act on it, it holds at least the amount asked, and the removal's words are apart.
3. The token is neither contract, nor is a currency-0 token, and the currencies are in order.
4. The books at `W`: a ghost related over `S`, the position's preimages in `S`, the lock facts,
   the hash premise over `S`, the manager locked, and, given the manager's balance of each token
   below `2^127`, the owed amounts below `2^127`.
5. `S` holds the position manager's delta words and the range's bitmap words.
6. The hash premise over the join's seeds (`S` and the two delta words).
7. At the world the removal's callback starts in, for any caller: the token's layout and code,
   its state over the join's seeds, no allowance from the manager, and currency 0 there
   (`Lp.FirstAt`: the ether in existence below `2^256`, or the first token's layout, state over
   the join's seeds and no allowance from the manager). -/
theorem Lp.joinPremises_of_headline {hist : History} {freshAt posmFreshAt readAt : Nat}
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
    (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (rootsOK : ∀ root ∈ landing.pre.executions ++ landing.txs.executions, RootEntry root) :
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
    -- 7. The token at the callback's world.
    ∀ a, (∀ b ∈ B.token.reads ++ B.allowanceReads,
        manager ≠ b ∧ (Lp.callbackWorld W a).state.Protected b) ∧
      TokenState (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr]) B.token 0
        (Lp.callbackWorld W a) 0 ∧
      (∀ s, B.allowance (Lp.callbackWorld W a) manager s = 0) ∧
      ((Lp.callbackWorld W a).state.get B.token.addr).code.size ≠ 0 ∧
      Lp.FirstAt held.pool.currency0 books.forCurrency0
        (S ++ [deltaPre Posm.addr held.pool.currency0, deltaPre Posm.addr B.token.addr]) 0 0
        (Lp.callbackWorld W a) := by
  intro W S B
  have parts := Lp.positionParts_of_same read sends.1 same
  obtain ⟨⟨⟨fresh, posmFresh⟩, -, -⟩, heldAt, -, -⟩ := read
  obtain ⟨-, -, admits, -⟩ := sends
  obtain ⟨pool, related, listed, facts, preApart, locked, -, ordered, owedFits, tokenAt⟩ :=
    Lp.joinBooks_of_landing forks fresh admits run heldAt token behave certain.2 rootsOK
      fun inHist => (same inHist).2.1
  obtain ⟨-, quiet, hside, hpart, holds⟩ := parts
  obtain ⟨Gh, rel⟩ := related
  have booked := positionBooked_of_relOn rel listed holds
  obtain ⟨tracked0, tracked1, lower, upper⟩ :=
    Lp.withdrawalWords_mem (S := S) (fun x member => List.mem_append_right _ member) booked
  have firstIn : deltaPre Posm.addr held.pool.currency0 ∈ S := by
    have member := tracked0
    rw [pool] at member
    exact member
  have tokenIn : deltaPre Posm.addr B.token.addr ∈ S := by
    have member := tracked1
    rw [pool, token] at member
    exact member
  -- The token's accounts, from its conduct.
  have tokenSide := behave .token1
  have tokenNonzero : held.pool.currency1 ≠ 0 := by
    rw [token]
    exact books.forCurrency1.token.addr_ne_zero
  simp only [currencyOf, tokenNonzero, ↓reduceIte, RuleBooks.forSide] at tokenSide
  obtain ⟨-, reads, -⟩ := tokenSide
  have tokenApart := reads _ List.mem_cons_self
  -- Currency 0's conduct, where it is a token.
  have firstSide (token0 : held.pool.currency0 ≠ 0) :
      books.forCurrency0.token.addr = held.pool.currency0 ∧ TokenBehaves books.forCurrency0 hist freshAt
        landing (ownCall execution) ask.recipient (ask.gas.forSide .token0) depth := by
    have side := behave .token0
    simp only [currencyOf, token0, ↓reduceIte, RuleBooks.forSide] at side
    exact side
  refine ⟨⟨Lp.managerInPlace_of_fresh landing forks fresh,
      Lp.posmInPlace_of_fresh landing forks posmFresh⟩,
    ⟨pool, quiet, hside, hpart, Lp.wordsApart_of_books rel listed holds preApart lower upper⟩,
    ⟨tokenApart.1, tokenApart.2.1⟩, fun token0 => ?_, ordered holds,
    ⟨⟨Gh, rel⟩, listed, facts, preApart, locked, fun limit limit0 => owedFits limit limit0 holds _ hpart⟩,
    ⟨tracked0, tracked1, lower, upper⟩,
    (Lp.joinSeeds_of_tracked firstIn tokenIn (tokenAt held.owner).1 preApart).2, fun a => ?_⟩
  · obtain ⟨addr0, reads0, -⟩ := firstSide token0
    have apart0 := reads0 _ List.mem_cons_self
    rw [addr0] at apart0
    exact ⟨apart0.1, apart0.2.1⟩
  obtain ⟨state, zero, first⟩ := tokenAt a
  obtain ⟨layout, code⟩ := Lp.tokenAtCallback reads run a
  refine ⟨layout, (Lp.joinSeeds_of_tracked firstIn tokenIn state preApart).1, zero, code, ?_⟩
  unfold Lp.FirstAt
  by_cases ether : held.pool.currency0 = 0
  · rw [ite_eq_left ether] at first ⊢
    exact lt_trans first (Nat.pow_lt_pow_right (by decide) (by decide))
  · rw [ite_eq_right ether] at first ⊢
    obtain ⟨-, reads0, -⟩ := firstSide ether
    refine ⟨(Lp.tokenAtCallback reads0 run a).1, first.1.congr fun x => ⟨fun member => List.mem_append_left _ member,
      fun member => ?_⟩, first.2⟩
    rcases List.mem_append.mp member with member | member
    · exact member
    · rcases List.mem_cons.mp member with rfl | member
      · exact firstIn
      · rcases List.mem_singleton.mp member with rfl
        exact tokenIn

end Blanc.V4
