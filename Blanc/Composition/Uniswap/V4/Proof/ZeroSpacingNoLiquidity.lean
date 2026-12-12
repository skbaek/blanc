import Blanc.Uniswap.V4.Proof.FeeAccrualCallBooks
import Blanc.Uniswap.V4.Proof.SolvencyBook
import Blanc.Uniswap.V4.Proof.OwedEncoding
import Blanc.Composition.Uniswap.V4.Proof.PositionNoSlotCollision

/-!
# No pool with tick spacing zero is ever initialized or holds liquidity

Goal `blanc-uniswap-line-v1`, brief `v4-mac-zerospacing-20261212` (user decision of 2026-12-11:
the tick spacing becomes a proof, not a premise). For a pool key `K` with `K.tickSpacing = 0` and a
position `p` under it, at the end of every block from the one where the manager is fresh: the pool's
price (the low 160 bits of its `slot0`, the word `checkPoolInitialized` reads) is zero, and `p`
holds no liquidity. The hash premise is the one the fee-owed and history-level lemmas already take,
`NoSlotCollision` over the position's reads (`Pos.readPre`), which a position's
`PositionSlotsApart` gives (`noSlotCollision_of_positionSlotsApart`).

**Proof.** No new walk. The pool-book carry from the fresh manager (`poolBooks_fromFresh`,
`FeeAccrualCallBooks.lean`) relates the manager's words at every later block end to a ghost of
model pools (`RelOn`): every pool whose id and base preimages are listed is either a model pool
keeping C2's invariant that the masked store refines, or uninitialised (`PoolUninit`). C2's
invariant asks `1 ≤ tickSpacing` (`WellFormed.spacing`, the model of `initialize`'s
`MIN_TICK_SPACING` check) and the refinement fixes the model pool's tick spacing to the key's
(`Refines.tickSpacing`, `viewOn`), so a pool of spacing zero is uninitialised: its masked price and
every masked position record read zero. The carry's per-entry content is the existing one:
`initialize` refuses a spacing below 1 before it writes `slot0` (`initializeOb`, `initPool`), and
every other pool entry is refined from an initialised model pool.

Also at every recorded root of a later block, where it is entered and where it settles
(`PoolBooksAtRoot`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline

/-- **A related pool of tick spacing zero is uninitialised.** In a world related to a ghost over
`S`, a pool key of tick spacing zero whose id and base preimages are in `S` has its masked words
read zero. -/
theorem relOn_zeroSpacing_uninit {S : List Bytes} {w : World} {G : Ghost} (rel : RelOn S w G)
    {K : PoolKey} (zero : K.tickSpacing.val = 0) (idSeen : K.idPre ∈ S) (baseSeen : poolPre K ∈ S) :
    PoolUninit (viewOn S w K) (poolStoreOn S w K).positions := by
  rcases rel K (mem_poolKeysOf_iff.mpr ⟨idSeen, baseSeen⟩) with ⟨inv, refines, _⟩ | ⟨uninit, _⟩
  · exfalso
    have least := inv.1.spacing.1
    have same := refines.tickSpacing
    rw [poolStoreOn_view, (viewOn_base (w := w) baseSeen).2.2.2.2.2] at same
    have value : (K.tickSpacing : Int) = 0 := zero
    omega
  · exact uninit

/-- **The words of a position under a pool of tick spacing zero, in a related world**: the pool's
price is zero and the position holds no liquidity, if the position's reads are in `S`. -/
theorem relOn_zeroSpacing_words {S : List Bytes} {w : World} {G : Ghost} (rel : RelOn S w G)
    {p : Pos} (zero : p.key.tickSpacing.val = 0) (listed : ∀ b ∈ p.readPre, b ∈ S) :
    sqrtPrice w p.key = 0 ∧ positionLiquidity w p = 0 := by
  have idSeen : p.key.idPre ∈ S := listed _ (by simp only [Pos.readPre, List.mem_cons, true_or])
  have baseSeen : poolPre p.key ∈ S :=
    listed _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have posSeen : positionPre p ∈ S :=
    listed _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have keySeen : p.keyPre ∈ S :=
    listed _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true])
  have uninit := relOn_zeroSpacing_uninit rel zero idSeen baseSeen
  refine ⟨?_, ?_⟩
  · have price := uninit.sqrtPrice
    rw [(viewOn_base (w := w) baseSeen).2.1] at price
    exact price
  · have record := congrArg Blanc.CL.Model.PositionStore.liquidity (uninit.positions (kOf p))
    unfold poolStoreOn at record
    dsimp only at record
    rw [posOf_kOf, ite_eq_left ⟨posSeen, keySeen⟩] at record
    exact record

/-- **No liquidity under a pool of tick spacing zero, from block `start` on**: for every position
whose pool has tick spacing zero and whose reads the manager's hash premise covers, at the end of
every block from `start` on its pool's price is zero and it holds no liquidity. The named fact the
mint carry consumes (with `start = max freshAt posmFreshAt`, by `NoLiquidityAtZeroSpacing.mono`). -/
def NoLiquidityAtZeroSpacing (hist : History) (start : Nat) : Prop :=
  ∀ p : Pos, p.key.tickSpacing.val = 0 → NoSlotCollision hist p.readPre.toFinset →
    ∀ n (inHist : n < hist.runs.length), start ≤ n →
      sqrtPrice (stateWorld hist.runs[n].post.state) p.key = 0 ∧
        positionLiquidity (stateWorld hist.runs[n].post.state) p = 0

/-- A later start keeps the fact. -/
theorem NoLiquidityAtZeroSpacing.mono {hist : History} {a b : Nat}
    (h : NoLiquidityAtZeroSpacing hist a) (le : a ≤ b) : NoLiquidityAtZeroSpacing hist b :=
  fun p zero apart n inHist after => h p zero apart n inHist (Nat.le_trans le after)

/-- The listed reads of a position are among the manager's hashes and the position's reads. -/
private theorem readPre_mem_managerHashed (hist : History) (p : Pos) :
    ∀ b ∈ p.readPre, b ∈ managerHashed hist ++ p.readPre :=
  fun _ hb => List.mem_append_right _ hb

/-- **From the fresh manager, no liquidity under a pool of tick spacing zero.** Under the
manager's forks, if the manager is fresh at the end of block `k`, then from block `k` on. -/
theorem noLiquidityAtZeroSpacing_of_fresh {hist : History} (forks : UnderManagerForks hist) {k : Nat}
    (fresh : FreshAtBlockEnd hist k) : NoLiquidityAtZeroSpacing hist k := by
  intro p zero apart n inHist after
  have books := (poolBooks_fromFresh forks (listed := p.readPre) apart fresh n inHist after).1
  obtain ⟨_, G, rel⟩ := books
  exact relOn_zeroSpacing_words rel zero (readPre_mem_managerHashed hist p)

/-- **No liquidity under a pool of tick spacing zero, under the additions headline's premises**:
under the manager's forks, with the two contracts in place by block `readAt`, from block `freshAt`
on (so from `max freshAt posmFreshAt` on, `NoLiquidityAtZeroSpacing.mono`). -/
theorem noLiquidityAtZeroSpacing {hist : History} (forks : UnderManagerForks hist)
    {freshAt posmFreshAt readAt : Nat} (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt) :
    NoLiquidityAtZeroSpacing hist freshAt :=
  noLiquidityAtZeroSpacing_of_fresh forks placed.1.1

/-- **Inside the blocks too**: at every recorded root of a block after the fresh one, where it is
entered and where it settles, the pool's price is zero and the position holds no liquidity. -/
theorem noLiquidityAtZeroSpacing_roots {hist : History} (forks : UnderManagerForks hist) {k : Nat}
    (fresh : FreshAtBlockEnd hist k) {p : Pos} (zero : p.key.tickSpacing.val = 0)
    (apart : NoSlotCollision hist p.readPre.toFinset) :
    ∀ n (inHist : n < hist.runs.length), k < n → ∀ root ∈ hist.runs[n].body.executions,
      (sqrtPrice root.running.state.world p.key = 0 ∧ positionLiquidity root.running.state.world p = 0) ∧
        (sqrtPrice (settledWorld root) p.key = 0 ∧ positionLiquidity (settledWorld root) p = 0) := by
  intro n inHist later root member
  obtain ⟨⟨G, entered⟩, ⟨G', settled⟩⟩ :=
    (poolBooks_fromFresh forks (listed := p.readPre) apart fresh n inHist (Nat.le_of_lt later)).2 later
      root member
  exact ⟨relOn_zeroSpacing_words entered zero (readPre_mem_managerHashed hist p),
    relOn_zeroSpacing_words settled zero (readPre_mem_managerHashed hist p)⟩

/-- **For the position a reading names**: a position's hash premise (`PositionSlotsApart`) covers
its reads (`noSlotCollision_of_positionSlotsApart`). -/
theorem noLiquidityAtZeroSpacing_position {hist : History} {start : Nat}
    (h : NoLiquidityAtZeroSpacing hist start) {w : World} {t : U256} {a : Address}
    (apart : PositionSlotsApart hist w t a) (zero : (Lp.position w t).key.tickSpacing.val = 0) :
    ∀ n (inHist : n < hist.runs.length), start ≤ n →
      positionLiquidity (stateWorld hist.runs[n].post.state) (Lp.position w t) = 0 :=
  fun n inHist after => (h _ zero (noSlotCollision_of_positionSlotsApart apart) n inHist after).2

end Blanc.V4.Proof
