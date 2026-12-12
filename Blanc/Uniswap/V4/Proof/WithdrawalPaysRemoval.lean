import Blanc.Uniswap.V4.Proof.WithdrawalModifyGas
import Blanc.Lift.UniswapV4.PoolManager.LayoutBridgeSlices
import Blanc.Uniswap.V4.Proof.RemovesAsAsked
import Blanc.Uniswap.V4.Proof.WithdrawalRequestEnvelope
import Blanc.Uniswap.V4.Proof.FeesOwedRemovalPlace
import Blanc.Uniswap.V4.Proof.OpsOfMem
import Blanc.Uniswap.V4.Proof.IntegritySpanCarry

/-!
# The withdrawal's removal is an operation on the position's pool

The first clause of `PaidFromReading` (`v4_withdrawal_pays_headline`): the withdrawal's removal is
a moment some number of moments after the reading. The removal is the position manager's one
`modifyLiquidity` call in what the transaction's call kept (`WithdrawnIn`), and what it is
(`Lp.RemovalCallIs`) makes it an operation on the token's pool (`isOpOn`):

* `calldataKey_modifyCalldata`: the key the withdrawal's call data carries is the token's pool key;
* `Lp.RemovalCallIs.opOn`: the removal is an operation on the pool as read;
* `Lp.RemovalCallIs.mem_ops`: it is among the operations on that pool in what the call kept;
* `removal_place_of_removalCallIs`: the first clause.

The third clause, the liquidity where the removal starts, is `Lp.RemovalCallIs.liquidity_read`.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PoolManager (intW)

/-- The `k`-th ABI word of the withdrawal's `modifyLiquidity` call data is the `k`-th of its
words (`modifyWords`). -/
theorem calldataWord_modifyCalldata (W : World) (t : U256) (x : Nat) {k : Nat} {w : U256}
    (hk : (modifyWords (Lp.poolKey W t) (Lp.position W t).lo (Lp.position W t).hi (-(x : Int))
      t)[k]? = some w) :
    calldataWord (Lp.modifyCalldata W t x) k = w.toNat := by
  rw [← Blanc.Lift.UniswapV4.PoolManager.calldataWord_eq, Blanc.Lift.UniswapV4.PoolManager.calldataWord,
    Lp.modifyCalldata_eq, modifyLiquidityCalldata_words]
  exact congrArg U256.toNat (wordsBytes_word [0x5a, 0x6b, 0xcf, 0xda] _ k w hk)

/-- **A call data whose first five ABI words are a pool key's carries that key.** -/
theorem calldataKey_of_words {cd : Bytes} {K : PoolKey}
    (h0 : calldataWord cd 0 = K.currency0.toU256.toNat)
    (h1 : calldataWord cd 1 = K.currency1.toU256.toNat)
    (h2 : calldataWord cd 2 = (Nat.toU256 K.fee).toNat)
    (h3 : calldataWord cd 3 = (intW K.tickSpacing.val).toNat)
    (h4 : calldataWord cd 4 = K.hooks.toU256.toNat) :
    calldataKey cd 0 = K := by
  rcases K with ⟨c0, c1, fee, ts, hk⟩
  have hfee : fee.val < 2 ^ 256 := lt_trans fee.isLt (by norm_num only)
  unfold calldataKey
  simp only [Nat.zero_add, PoolKey.mk.injEq]
  refine ⟨?_, ?_, Fin.ext ?_, ?_, ?_⟩
  · rw [h0, wordAddr_toNat]
  · rw [h1, wordAddr_toNat]
  · change bits (calldataWord cd 2) 0 24 = fee.val
    rw [h2, U256.toNat_toU256_of_lt hfee, bits, pow_zero, Nat.div_one]
    exact Nat.mod_eq_of_lt fee.isLt
  · rw [h3]
    exact ofInt_bits_intWord ts
  · rw [h4, wordAddr_toNat]

/-- **The pool key the withdrawal's call data carries is the token's pool key.** -/
theorem calldataKey_modifyCalldata (W : World) (t : U256) (x : Nat) :
    calldataKey (Lp.modifyCalldata W t x) 0 = Lp.poolKey W t :=
  calldataKey_of_words (calldataWord_modifyCalldata W t x (k := 0) rfl)
    (calldataWord_modifyCalldata W t x (k := 1) rfl) (calldataWord_modifyCalldata W t x (k := 2) rfl)
    (calldataWord_modifyCalldata W t x (k := 3) rfl) (calldataWord_modifyCalldata W t x (k := 4) rfl)

open Classical in
/-- A call `liquidityCallsIn` lists is a call of the position manager to the manager's
`modifyLiquidity`, and a call item of what the call did. -/
theorem mem_liquidityCallsIn {kept : Item} {r : CallMade} (member : r ∈ liquidityCallsIn kept) :
    ByPosmToManager selModifyLiquidity r.call ∧
      Item.call r.call r.inside r.after ∈ everywhere [kept] := by
  rw [liquidityCallsIn, contractCalls_eq] at member
  obtain ⟨inCalls, role⟩ := List.mem_filter.mp member
  exact ⟨of_decide_eq_true role, mem_everywhere_of_ownCalls _ (mem_of_callsAmong inCalls)⟩

/-- **The withdrawal's removal is an operation on the pool as read** (`isOpOn`): it runs as the
manager, ran its code and succeeded, selects `modifyLiquidity`, and its call data carries the
token's pool key, which is the pool as read. -/
theorem Lp.RemovalCallIs.opOn {held : Holding} {ask : Ask} {W0 : World} {kept : Item} {r : CallMade}
    (is : Lp.RemovalCallIs held ask W0 kept) (only : liquidityCallsIn kept = [r]) :
    isOpOn held.pool r.call = true := by
  obtain ⟨ran, ok, -, -, ⟨W, cd, pool⟩, -, -⟩ := is r only
  have role := (mem_liquidityCallsIn (kept := kept) (by rw [only]; exact List.mem_singleton_self r)).1
  obtain ⟨-, toManager, sel⟩ := role
  unfold isOpOn
  refine decide_eq_true ⟨?_, ran, ok, Or.inr (Or.inr sel), ?_⟩
  · simp only [RunsAs, toManager, beq_self_eq_true]
  · rw [cd, calldataKey_modifyCalldata, pool]

/-- **The withdrawal's removal is among the operations on the pool as read in what its call
kept.** -/
theorem Lp.RemovalCallIs.mem_ops {held : Holding} {ask : Ask} {W0 : World} {kept : Item} {r : CallMade}
    (is : Lp.RemovalCallIs held ask W0 kept) (only : liquidityCallsIn kept = [r]) :
    (⟨r.call, r.inside, r.after⟩ : PoolOp) ∈ opsOf held.pool [kept] :=
  mem_opsOf.mpr ⟨(mem_liquidityCallsIn (by rw [only]; exact List.mem_singleton_self r)).2,
    is.opOn only⟩

/-- **The first clause of `PaidFromReading`**: the withdrawal's removal is the moment `count`
moments after the reading at the end of block `readAt`, among the moments from the end of block
`k` through the transaction, for some `count`. -/
theorem removal_place_of_removalCallIs {hist : History} {k readAt : Nat}
    (le : k ≤ readAt) (inHist : readAt < hist.runs.length)
    {landing : BlockInProgress hist} {execution : TopLevel.Execution}
    {books : RuleBooks} {held : Holding} {ask : Ask} {W0 : World}
    (withdrawn : WithdrawnIn books held ask execution.settled (executionDid execution))
    (is : Lp.RemovalCallIs held ask W0 (executionDid execution)) :
    ∃ (count : Nat) (removal : PoolOp),
      (momentsThrough hist held.pool k landing execution)[blockEndPlace hist held.pool k readAt +
        count]? = some (.op removal) ∧
      liquidityCallsIn (executionDid execution) = [⟨removal.call, removal.inside, removal.after⟩] := by
  obtain ⟨-, r, -, only, -⟩ := withdrawn
  exact removal_place_of_liquidityCall le inHist only (is.mem_ops only)

/-- **The third clause of `PaidFromReading`**: where the withdrawal's removal starts, the token's
liquidity is the liquidity read. The removal starts where the token has the liquidity it has in
`W0` (`Lp.RemovalCallIs`), and there the position is the one read at the end of block `readAt`
(integrity's `same`). -/
theorem Lp.RemovalCallIs.liquidity_read {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {W0 : World} {kept : Item} {r : CallMade}
    (is : Lp.RemovalCallIs held ask W0 kept) (only : liquidityCallsIn kept = [r])
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) W0) :
    Lp.liquidity r.call.start held.t = held.liquidity := by
  obtain ⟨-, ⟨inHist, -, -, -, liquidity, -⟩, -⟩ := read
  exact (is r only).2.2.2.2.2.2.trans ((same inHist).2.2.1.trans liquidity)

end Blanc.V4.Headline
