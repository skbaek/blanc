import Blanc.Uniswap.V4.Proof.SolvencyMidSession

/-!
# Funds at a `take`, and the bound on what a position is owed

Two facts a proof about a withdrawal needs at the manager's `take` calls inside a session, read
off the solvency invariant inside a session (`Proof/SolvencyMidSession.lean`).

* **Funds.** At a call reached under lock, the manager's balance is at least the caller's open
  credit in the currency, when no other account's tracked delta in that currency is negative
  (`CoveredAt.credit_le`). The session knows the other deltas through the delta count: if the
  count is the number of open deltas one can name, every other tracked delta is zero
  (`LockFactsOn.delta_zero_outside`). Under the premises of the solvency headlines:
  `v4_take_funds_ether`, `v4_take_funds_given_honesty`, `v4_take_funds_by_rules`. At a `transfer`
  the manager sends, the transfer's own amount is covered (`v4_transfer_funds_given_honesty`,
  `v4_transfer_funds_by_rules`).
* **Bound.** What a position is owed for part of its liquidity, principal plus fees, is at most
  what the manager owes it in full (`owed_le_owedToPosition`), hence at most the manager's balance
  wherever the manager is solvent (`owed_le_of_solvent`), and below `2^127` where that balance is
  (`owed_lt_limit`).
  Solvency inside a session, where no delta is open, is `v4_solvent_in_session_ether` and
  `v4_solvent_in_session_by_rules`.
-/

namespace Blanc.CL

/-- The token-0 amount, rounded down, grows with the liquidity. -/
theorem amount0Down_mono_liquidity {x L : Nat} (h : x ≤ L) (a b : Nat) :
    amount0Down x a b ≤ amount0Down L a b := by
  unfold amount0Down SqrtPriceMath.amount0Floor
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h))

/-- The token-1 amount, rounded down, grows with the liquidity. -/
theorem amount1Down_mono_liquidity {x L : Nat} (h : x ≤ L) (a b : Nat) :
    amount1Down x a b ≤ amount1Down L a b := by
  unfold amount1Down SqrtPriceMath.amount1Floor
  exact Nat.div_le_div_right (Nat.mul_le_mul_right _ h)

/-- The principal credited for removing liquidity, rounded down, grows with the liquidity. -/
theorem principalDown_mono_liquidity (i : Fin 2) {x L : Nat} (h : x ≤ L) (lo hi : Int)
    (sqrtP : Nat) (tick : Int) :
    principalDown i x lo hi sqrtP tick ≤ principalDown i L lo hi sqrtP tick := by
  unfold principalDown
  dsimp only
  split_ifs
  · exact amount0Down_mono_liquidity h _ _
  · exact amount0Down_mono_liquidity h _ _
  · exact Nat.le_refl 0
  · exact Nat.le_refl 0
  · exact amount1Down_mono_liquidity h _ _
  · exact amount1Down_mono_liquidity h _ _

end Blanc.CL

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PoolManager

/-! ## 1. Tracked deltas and the delta count -/

/-- An account whose delta preimage in `c` is tracked is one of the tracked accounts of `c`. -/
theorem mem_deltaAccountsOf_of {S : List Bytes} {a c : Address} (h : deltaPre a c ∈ S) :
    a ∈ deltaAccountsOf S c := by
  unfold deltaAccountsOf
  rw [List.mem_dedup, List.mem_filterMap]
  refine ⟨deltaPre a c, h, ?_⟩
  rw [deltaPre_target, ite_eq_left rfl]

/-- A delta whose word is zero is zero. -/
theorem delta_eq_zero_of_tload {w : World} {a c : Address}
    (h : tload manager w (hashSlot (deltaPre a c) 0) = 0) : delta w a c = 0 := by
  unfold delta
  rw [h, Nat.cast_zero, wrapI_zero]

/-- An account and a currency are read back from their delta preimage. -/
theorem deltaPre_pair_injective :
    Function.Injective fun p : Address × Address => deltaPre p.1 p.2 := by
  intro p q h
  have h0 : wordAddr (wordAt (deltaPre p.1 p.2) 0) = wordAddr (wordAt (deltaPre q.1 q.2) 0) :=
    congrArg (fun x => wordAddr (wordAt x 0)) h
  have h1 : wordAddr (wordAt (deltaPre p.1 p.2) 1) = wordAddr (wordAt (deltaPre q.1 q.2) 1) :=
    congrArg (fun x => wordAddr (wordAt x 1)) h
  rw [deltaPre_target, deltaPre_target] at h0
  rw [deltaPre_currency, deltaPre_currency] at h1
  exact Prod.ext h0 h1

/-- **The delta count names every open delta.** If the count is at most the number of distinct
tracked deltas one can name as nonzero (`opened`, as account and currency), then every other
tracked delta is zero. -/
theorem LockFactsOn.delta_zero_outside {S : List Bytes} {w : World} (facts : LockFactsOn S w)
    {opened : List (Address × Address)} (distinct : opened.Nodup)
    (tracked : ∀ p ∈ opened, deltaPre p.1 p.2 ∈ S)
    (nonzero : ∀ p ∈ opened, delta w p.1 p.2 ≠ 0)
    (count : deltaCount w ≤ opened.length) {a c : Address} (mine : deltaPre a c ∈ S)
    (outside : (a, c) ∉ opened) : delta w a c = 0 := by
  have hcount := facts.count
  unfold nonzeroDeltas at hcount
  have hnd : (opened.map fun p => deltaPre p.1 p.2).Nodup := distinct.map deltaPre_pair_injective
  have hsub : (opened.map fun p => deltaPre p.1 p.2) ⊆
      (deltaPresOf S).filter fun x => tload manager w (hashSlot x 0) ≠ 0 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    refine List.mem_filter.mpr ⟨mem_deltaPresOf_of (tracked p hp) rfl, ?_⟩
    rw [decide_eq_true_iff]
    exact fun hz => nonzero p hp (delta_eq_zero_of_tload hz)
  have hperm := (List.subperm_of_subset hnd hsub).perm_of_length_le (by
    rw [List.length_map, ← hcount]
    exact count)
  by_contra hne
  have hlive : deltaPre a c ∈
      (deltaPresOf S).filter fun x => tload manager w (hashSlot x 0) ≠ 0 := by
    refine List.mem_filter.mpr ⟨mem_deltaPresOf_of mine rfl, ?_⟩
    rw [decide_eq_true_iff]
    exact fun hz => hne (delta_eq_zero_of_tload hz)
  obtain ⟨p, hp, he⟩ := List.mem_map.mp (hperm.mem_iff.mpr hlive)
  have hpe : p = (a, c) := deltaPre_pair_injective he
  rw [hpe] at hp
  exact outside hp

/-! ## 2. Funds where the balance covers the book -/

/-- **The balance covers the reserved margin** where nothing is left unposted and no tracked delta
in the currency is negative. -/
theorem CoveredAt.margin_le {S : List Bytes} {c : Address} {U : Int} {K : Nat} {w : World}
    {balance : Nat} (h : CoveredAt S c U K w balance) (unposted : 0 ≤ U)
    (nonneg : ∀ b ∈ deltaAccountsOf S c, 0 ≤ delta w b c) : K ≤ balance := by
  have hsum := h.deltas_le
  have hd : (0 : ℚ) ≤ ((deltaAccountsOf S c).map fun a => (delta w a c : ℚ)).sum := by
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    exact_mod_cast nonneg b hb
  have hU : (0 : ℚ) ≤ (U : ℚ) := by exact_mod_cast unposted
  have hq : (K : ℚ) ≤ (balance : ℚ) := by linarith
  exact_mod_cast hq

/-- **The balance covers an account's open credit**, and the reserved margin with it, where
nothing is left unposted and no other account's tracked delta in the currency is negative. -/
theorem CoveredAt.credit_le {S : List Bytes} {c : Address} {U : Int} {K : Nat} {w : World}
    {balance : Nat} (h : CoveredAt S c U K w balance) (unposted : 0 ≤ U) {a : Address}
    (mine : deltaPre a c ∈ S)
    (others : ∀ b ∈ deltaAccountsOf S c, b ≠ a → 0 ≤ delta w b c) :
    delta w a c + (K : Int) ≤ (balance : Int) := by
  have hsum := h.deltas_le
  have hnd : (deltaAccountsOf S c).Nodup := List.nodup_dedup _
  have hsplit : ((delta w a c : Int) : ℚ) +
      (((deltaAccountsOf S c).erase a).map fun b => (delta w b c : ℚ)).sum =
        ((deltaAccountsOf S c).map fun b => (delta w b c : ℚ)).sum :=
    List.sum_map_erase (fun b => (delta w b c : ℚ)) (mem_deltaAccountsOf_of mine)
  have hrest : (0 : ℚ) ≤
      (((deltaAccountsOf S c).erase a).map fun b => (delta w b c : ℚ)).sum := by
    refine List.sum_nonneg fun y hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    obtain ⟨hne, hbm⟩ := hnd.mem_erase_iff.mp hb
    exact_mod_cast others b hbm hne
  have hU : (0 : ℚ) ≤ (U : ℚ) := by exact_mod_cast unposted
  have hq : ((delta w a c : Int) : ℚ) + (K : ℚ) ≤ (balance : ℚ) := by linarith
  exact_mod_cast hq

/-- **Funds for the one account with an open credit in the currency.** Where the delta count is at
most the number of open deltas named in `opened`, and `taker` is the only account `opened` names in
currency `c`, the balance covers `taker`'s credit in `c` and the reserved margin. -/
theorem CoveredAt.credit_le_of_count {S : List Bytes} {c : Address} {U : Int} {K : Nat}
    {w : World} {balance : Nat} (h : CoveredAt S c U K w balance) (unposted : 0 ≤ U)
    {opened : List (Address × Address)} (distinct : opened.Nodup)
    (tracked : ∀ p ∈ opened, deltaPre p.1 p.2 ∈ S)
    (nonzero : ∀ p ∈ opened, delta w p.1 p.2 ≠ 0)
    (count : deltaCount w ≤ opened.length) {taker : Address} (mine : deltaPre taker c ∈ S)
    (alone : ∀ b, (b, c) ∈ opened → b = taker) :
    delta w taker c + (K : Int) ≤ (balance : Int) :=
  h.credit_le unposted mine fun b hb hne =>
    (h.1.delta_zero_outside distinct tracked nonzero count
      (mem_deltaPresOf_iff.mp (mem_deltaAccountsOf hb)).1 fun hin => hne (alone b hin)).ge

/-- **Funds for the reserved margin, by the delta count.** Where the delta count is at most the
number of open deltas named in `opened`, none of them a debt in currency `c`, the balance covers
the reserved margin. -/
theorem CoveredAt.margin_le_of_count {S : List Bytes} {c : Address} {U : Int} {K : Nat}
    {w : World} {balance : Nat} (h : CoveredAt S c U K w balance) (unposted : 0 ≤ U)
    {opened : List (Address × Address)} (distinct : opened.Nodup)
    (tracked : ∀ p ∈ opened, deltaPre p.1 p.2 ∈ S)
    (nonzero : ∀ p ∈ opened, delta w p.1 p.2 ≠ 0)
    (count : deltaCount w ≤ opened.length)
    (credits : ∀ b, (b, c) ∈ opened → 0 ≤ delta w b c) : K ≤ balance :=
  h.margin_le unposted fun b hb => by
    by_cases hin : (b, c) ∈ opened
    · exact credits b hin
    · exact (h.1.delta_zero_outside distinct tracked nonzero count
        (mem_deltaPresOf_iff.mp (mem_deltaAccountsOf hb)).1 hin).ge

/-! ## 3. Funds at a `take` inside a session -/

/-- **Funds at a call inside a session, in ether.** Under the history premises of
`v4_solvent_ether_headline` and its hash premise for any listed preimages: at a call of a later
block reached under lock (a `take` the manager is sent inside a session), if the delta count is at
most the number of open deltas named in `opened`, and `taker` is the only account `opened` names in
ether, the manager's ether balance is at least `taker`'s open credit in ether. -/
theorem v4_take_funds_ether {hist : History} (forks : UnderManagerForks hist) {freshAt later : Nat}
    (fresh : FreshAtBlockEnd hist freshAt) (after : freshAt < later)
    (inHist : later < hist.runs.length) (fits : EtherFitsFrom hist (freshAt + 1))
    {listed : Finset Bytes} (apart : NoSlotCollision hist listed) {made : Call}
    (reached : ReachedUnderLock (callPending 0) (blockDid hist.runs[later]) made)
    (ran : made.ranCode = true)
    {opened : List (Address × Address)} (distinct : opened.Nodup)
    (tracked : ∀ p ∈ opened, deltaPre p.1 p.2 ∈ managerHashed hist ++ listed.toList)
    (nonzero : ∀ p ∈ opened, delta made.start p.1 p.2 ≠ 0)
    (count : deltaCount made.start ≤ opened.length) {taker : Address}
    (mine : deltaPre taker 0 ∈ managerHashed hist ++ listed.toList)
    (alone : ∀ b, (b, (0 : Address)) ∈ opened → b = taker) :
    delta made.start taker 0 ≤ (etherBalance made.start : Int) := by
  obtain ⟨M, hs⟩ := v4_ether_in_session forks fresh after inHist fits apart reached ran
  have h := hs.coveredAt.credit_le_of_count (Int.le_refl 0) distinct tracked nonzero count mine alone
  have hM : (0 : Int) ≤ (M : Int) := Int.natCast_nonneg M
  omega

/-- **Funds at a call inside a session, in a token**, given that the token was honest. Under the
history premises of `v4_solvent_given_honesty` and its hash premise for any listed preimages: at a
call of a later block reached under lock (a `take` the manager is sent inside a session), if the
delta count is at most the number of open deltas named in `opened`, and `taker` is the only account
`opened` names in the token, the manager's balance of the token is at least `taker`'s open credit
in it. -/
theorem v4_take_funds_given_honesty {hist : History} (forks : UnderManagerForks hist)
    {token : Token} {freshAt later : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (after : freshAt < later) (inHist : later < hist.runs.length)
    (honest : TokenHonest token hist (freshAt + 1) later) {listed : Finset Bytes}
    (apart : NoSlotCollision hist listed) {made : Call}
    (reached : ReachedUnderLock (callPending token.addr) (blockDid hist.runs[later]) made)
    (ran : made.ranCode = true)
    {opened : List (Address × Address)} (distinct : opened.Nodup)
    (tracked : ∀ p ∈ opened, deltaPre p.1 p.2 ∈ managerHashed hist ++ listed.toList)
    (nonzero : ∀ p ∈ opened, delta made.start p.1 p.2 ≠ 0)
    (count : deltaCount made.start ≤ opened.length) {taker : Address}
    (mine : deltaPre taker token.addr ∈ managerHashed hist ++ listed.toList)
    (alone : ∀ b, (b, token.addr) ∈ opened → b = taker) :
    delta made.start taker token.addr ≤ (token.balance made.start manager : Int) := by
  obtain ⟨K, hs, -⟩ := v4_token_in_session forks fresh after inHist honest apart reached ran
  have h := hs.coveredAt.credit_le_of_count (Int.le_refl 0) distinct tracked nonzero count mine alone
  have hK : (0 : Int) ≤ (K : Int) := Int.natCast_nonneg K
  omega

/-- **Funds at a call inside a session, in a token that keeps the rules.** The same under the
token rules of `v4_solvent_by_rules_headline`. -/
theorem v4_take_funds_by_rules {hist : History} (forks : UnderManagerForks hist) {book : RuleBook}
    {freshAt later : Nat} (fresh : FreshAtBlockEnd hist freshAt) (after : freshAt < later)
    (inHist : later < hist.runs.length) (rules : ObeysRules book hist freshAt later)
    {listed : Finset Bytes} (apart : NoSlotCollision hist listed) {made : Call}
    (reached : ReachedUnderLock (callPending book.token.addr) (blockDid hist.runs[later]) made)
    (ran : made.ranCode = true)
    {opened : List (Address × Address)} (distinct : opened.Nodup)
    (tracked : ∀ p ∈ opened, deltaPre p.1 p.2 ∈ managerHashed hist ++ listed.toList)
    (nonzero : ∀ p ∈ opened, delta made.start p.1 p.2 ≠ 0)
    (count : deltaCount made.start ≤ opened.length) {taker : Address}
    (mine : deltaPre taker book.token.addr ∈ managerHashed hist ++ listed.toList)
    (alone : ∀ b, (b, book.token.addr) ∈ opened → b = taker) :
    delta made.start taker book.token.addr ≤ (book.token.balance made.start manager : Int) :=
  v4_take_funds_given_honesty forks fresh after inHist
    (rulesGiveHonesty_native hist forks book freshAt later fresh rules) apart reached ran
    distinct tracked nonzero count mine alone

/-- **Funds at a `transfer` the manager sends inside a session**, given that the token was honest.
At a call of a later block reached under lock that is a `transfer` of the token sent by the
manager, if the delta count is at most the number of open deltas named in `opened`, none of them a
debt in the token, the manager's balance of the token is at least the transfer's amount. -/
theorem v4_transfer_funds_given_honesty {hist : History} (forks : UnderManagerForks hist)
    {token : Token} {freshAt later : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (after : freshAt < later) (inHist : later < hist.runs.length)
    (honest : TokenHonest token hist (freshAt + 1) later) {listed : Finset Bytes}
    (apart : NoSlotCollision hist listed) {made : Call}
    (reached : ReachedUnderLock (callPending token.addr) (blockDid hist.runs[later]) made)
    (ran : made.ranCode = true) {amount : Nat}
    (sends : transferBy? manager token.addr made = some amount)
    {opened : List (Address × Address)} (distinct : opened.Nodup)
    (tracked : ∀ p ∈ opened, deltaPre p.1 p.2 ∈ managerHashed hist ++ listed.toList)
    (nonzero : ∀ p ∈ opened, delta made.start p.1 p.2 ≠ 0)
    (count : deltaCount made.start ≤ opened.length)
    (credits : ∀ b, (b, token.addr) ∈ opened → 0 ≤ delta made.start b token.addr) :
    amount ≤ token.balance made.start manager := by
  obtain ⟨K, hs, hK⟩ := v4_token_in_session forks fresh after inHist honest apart reached ran
  rw [sends] at hK
  exact Nat.le_trans hK
    (hs.coveredAt.margin_le_of_count (Int.le_refl 0) distinct tracked nonzero count credits)

/-- The same under the token rules of `v4_solvent_by_rules_headline`. -/
theorem v4_transfer_funds_by_rules {hist : History} (forks : UnderManagerForks hist)
    {book : RuleBook} {freshAt later : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (after : freshAt < later) (inHist : later < hist.runs.length)
    (rules : ObeysRules book hist freshAt later) {listed : Finset Bytes}
    (apart : NoSlotCollision hist listed) {made : Call}
    (reached : ReachedUnderLock (callPending book.token.addr) (blockDid hist.runs[later]) made)
    (ran : made.ranCode = true) {amount : Nat}
    (sends : transferBy? manager book.token.addr made = some amount)
    {opened : List (Address × Address)} (distinct : opened.Nodup)
    (tracked : ∀ p ∈ opened, deltaPre p.1 p.2 ∈ managerHashed hist ++ listed.toList)
    (nonzero : ∀ p ∈ opened, delta made.start p.1 p.2 ≠ 0)
    (count : deltaCount made.start ≤ opened.length)
    (credits : ∀ b, (b, book.token.addr) ∈ opened → 0 ≤ delta made.start b book.token.addr) :
    amount ≤ book.token.balance made.start manager :=
  v4_transfer_funds_given_honesty forks fresh after inHist
    (rulesGiveHonesty_native hist forks book freshAt later fresh rules) apart reached ran sends
    distinct tracked nonzero count credits

/-! ## 4. The bound on what a position is owed -/

/-- **What a position is owed for part of its liquidity is at most what it is owed in full**: the
principal for removing `x` of its liquidity at the pool's stored price and tick, rounded down, plus
the fees owed to it, against `owedToPosition`, on the side `i` of its pool that currency `c` is. -/
theorem owed_le_owedToPosition {w : World} {c : Address} {p : Pos} {i : Fin 2}
    (side : p.key.side c = some i) {x : Nat} (part : x ≤ positionLiquidity w p) :
    Blanc.CL.principalDown i x p.lo p.hi (sqrtPrice w p.key) (tick w p.key) +
        Blanc.CL.feesOwed (feeGrowthInsideAt w p.key i p.lo p.hi) (positionLast w p i)
          (positionLiquidity w p) ≤
      owedToPosition w c p := by
  unfold owedToPosition feesOwedToPosition
  rw [side]
  exact Nat.add_le_add_right (Blanc.CL.principalDown_mono_liquidity i part _ _ _ _) _

/-- What a listed position is owed is part of the obligations. -/
theorem owedToPosition_le_obligations (w : World) (c : Address) (holders : Finset Address)
    {positions : Finset Pos} {p : Pos} (listed : p ∈ positions) :
    owedToPosition w c p ≤ obligations w c holders positions := by
  unfold obligations
  exact Nat.le_trans
    (Finset.single_le_sum (f := fun x => owedToPosition w c x) (fun _ _ => Nat.zero_le _) listed)
    (Nat.le_add_left _ _)

/-- **What a position is owed is covered where the manager is solvent**: the principal for
removing `x` of the position's liquidity, rounded down, plus the fees owed to it, is at most a
balance that covers the obligations to a set of positions that lists the position. A session that
opens where the manager is locked and pays out nothing before its `take` finds these funds there:
the amount is fixed where the session starts, and the balance has not fallen since. -/
theorem owed_le_of_solvent {w : World} {c : Address} {holders : Finset Address}
    {positions : Finset Pos} {balance : Nat}
    (solvent : obligations w c holders positions ≤ balance) {p : Pos} (listed : p ∈ positions)
    {i : Fin 2} (side : p.key.side c = some i) {x : Nat} (part : x ≤ positionLiquidity w p) :
    Blanc.CL.principalDown i x p.lo p.hi (sqrtPrice w p.key) (tick w p.key) +
        Blanc.CL.feesOwed (feeGrowthInsideAt w p.key i p.lo p.hi) (positionLast w p i)
          (positionLiquidity w p) ≤
      balance :=
  Nat.le_trans (owed_le_owedToPosition side part)
    (Nat.le_trans (owedToPosition_le_obligations w c holders listed) solvent)

/-- **The bound: what a position is owed is below `2^127`** where the manager's balance covers
its obligations to a set of positions that lists the position and that balance is below `2^127`.
The amount is the principal for removing `x` of the position's liquidity, rounded down, plus the
fees owed to it: the credit a removal of `x` posts, which the manager casts to a signed 128-bit
amount. -/
theorem owed_lt_limit {w : World} {c : Address} {holders : Finset Address}
    {positions : Finset Pos} {balance : Nat}
    (solvent : obligations w c holders positions ≤ balance) (limit : balance < 2 ^ 127) {p : Pos}
    (listed : p ∈ positions) {i : Fin 2} (side : p.key.side c = some i) {x : Nat}
    (part : x ≤ positionLiquidity w p) :
    Blanc.CL.principalDown i x p.lo p.hi (sqrtPrice w p.key) (tick w p.key) +
        Blanc.CL.feesOwed (feeGrowthInsideAt w p.key i p.lo p.hi) (positionLast w p i)
          (positionLiquidity w p) <
      2 ^ 127 :=
  Nat.lt_of_le_of_lt (owed_le_of_solvent solvent listed side part) limit

end Blanc.V4.Headline
