import Blanc.Uniswap.V4.Proof.SolvencyDrop

/-!
# H4: at a place with every touched delta zero, the obligations are within the book (history part D7)

Goal `blanc-uniswap-line-v1`, unit hist-d7. Proves `ObligationsLeBookStatement`
(`SolvencyStatements.lean`): the listed obligations of currency `c` (claims of the listed holders,
the stored protocol fees, the listed positions' claims) are at most the book over the seeded
preimages (the listed ones first), for any ghost related to the world there.

* **Claims**: every listed holder's inner preimage is seeded, so the holder is among
  `claimHoldersOf` (the inner preimage reads back its holder), and its outer preimage is seeded, so
  its book term is its claim balance; the other holders' terms are nonnegative.
* **Fees**: the fees' preimage is seeded.
* **Positions**, grouped by pool: a position of a pool not trading `c` claims nothing; for a pool
  trading `c` on side `i`, each listed position `x` is `posOf key (kOf x)` (`posOf_kOf`, the
  position round trip), its claim is the masked store's claim at `kOf x` (every word it reads has a
  seeded preimage), `kOf` is injective on the pool's positions, and `model_export.bridge` bounds the
  sum by the ghost pool's potential; an uninitialised pool's positions have no liquidity, so claim
  nothing. Every other touched pool's potential is nonnegative (`model_export.nonneg`, or zero).
* **Deltas**: every touched delta word is zero by hypothesis.

The encoding round trips here (`keyOfPre_idPre`, `claimInnerPre_holder`) repeat
`OwedEncoding.lean`'s `keyOfPre_holds`, which this module cannot import: `FeeAccrual.lean` and
`SolvencyStatements.lean` both declare `ManagerEntryNotCallStatement` and `FrameSizedStatement`
(hist-d3 finding 3, not yet reconciled).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open Classical

/-! ## Encoding round trips -/

private theorem bkWordAt_toBytes_append (y : U256) (rest : Bytes) : wordAt (y.toBytes ++ rest) 0 = y.toNat := by
  unfold wordAt
  rw [Nat.mul_zero, List.drop_zero, List.take_left' (U256.length_toBytes y), U256.toU256_toBytes]

private theorem bkWordAt_append_succ {z : Bytes} (hz : z.length = 32) (rest : Bytes) (i : Nat) :
    wordAt (z ++ rest) (i + 1) = wordAt rest i := by
  unfold wordAt
  rw [show 32 * (i + 1) = 32 + 32 * i by omega, ← List.drop_drop, List.drop_left' hz]

/-- An address is below `2^160` as a number. -/
theorem address_toNat_lt (a : Address) : a.toU256.toNat < 2 ^ 160 := by
  rcases a with ⟨hi, lo⟩
  have hhi : hi.toNat < 2 ^ 32 := hi.toBitVec.isLt
  have hlo : lo.toNat < 2 ^ 128 := U128.toNat_lt
  have h : (Address.toU256 (hi, lo)).toNat = hi.toUInt64.toNat * 2 ^ 128 + lo.toNat := by
    change ((((0 : UInt64).toNat <<< 64 ||| hi.toUInt64.toNat) <<< 128) ||| lo.toNat) = _
    rw [UInt64.toNat_zero, Nat.zero_shiftLeft, Nat.zero_or,
      ← Nat.shiftLeft_add_eq_or_of_lt hlo, Nat.shiftLeft_eq]
  rw [h, UInt32.toNat_toUInt64]
  omega

private theorem bkWordAddr_toNat (a : Address) : wordAddr a.toU256.toNat = a := by
  unfold wordAddr bits
  rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt (address_toNat_lt a), toU256_toNat, toAddress_toU256]

/-- A holder's inner claim preimage reads back its holder. -/
theorem claimInnerPre_holder (h : Address) : wordAddr (wordAt (claimInnerPre h) 0) = h := by
  unfold claimInnerPre mapPre addrWord
  rw [bkWordAt_toBytes_append, bkWordAddr_toNat]

theorem claimInnerPre_length (h : Address) : (claimInnerPre h).length = 64 := by
  simp only [claimInnerPre, mapPre, addrWord, wordOf, List.length_append, U256.length_toBytes]

/-- A seeded inner claim preimage puts its holder among the touched holders. -/
theorem mem_claimHoldersOf {S : List Bytes} {h : Address} (hm : claimInnerPre h ∈ S) :
    h ∈ claimHoldersOf S := by
  unfold claimHoldersOf
  rw [List.mem_dedup, List.mem_filterMap]
  refine ⟨claimInnerPre h, hm, ?_⟩
  rw [claimInnerPre_holder, if_pos ⟨claimInnerPre_length h, rfl⟩]

/-- **A key's id preimage reads back its key** (`OwedEncoding.keyOfPre_holds`, repeated). -/
theorem keyOfPre_idPre (k : PoolKey) : k.idPre.length = 160 ∧ keyOfPre k.idPre = k := by
  have l32 : ∀ y : U256, y.toBytes.length = 32 := U256.length_toBytes
  refine ⟨?_, ?_⟩
  · simp only [PoolKey.idPre, addrWord, intWord, wordOf, List.length_append, l32]
  · have e : k.idPre = k.currency0.toU256.toBytes ++ (k.currency1.toU256.toBytes ++
        ((Nat.toU256 k.fee.val).toBytes ++ ((Nat.toU256 (Blanc.CL.wrapU 256 k.tickSpacing.val)).toBytes ++
          k.hooks.toU256.toBytes))) := by
      simp only [PoolKey.idPre, addrWord, intWord, wordOf, List.append_assoc]
    have w0 : wordAt k.idPre 0 = k.currency0.toU256.toNat := by rw [e, bkWordAt_toBytes_append]
    have w1 : wordAt k.idPre 1 = k.currency1.toU256.toNat := by
      rw [e, bkWordAt_append_succ (l32 _), bkWordAt_toBytes_append]
    have w2 : wordAt k.idPre 2 = (Nat.toU256 k.fee.val).toNat := by
      rw [e, bkWordAt_append_succ (l32 _), bkWordAt_append_succ (l32 _), bkWordAt_toBytes_append]
    have w3 : wordAt k.idPre 3 = (Nat.toU256 (Blanc.CL.wrapU 256 k.tickSpacing.val)).toNat := by
      rw [e, bkWordAt_append_succ (l32 _), bkWordAt_append_succ (l32 _), bkWordAt_append_succ (l32 _),
        bkWordAt_toBytes_append]
    have w4 : wordAt k.idPre 4 = k.hooks.toU256.toNat := by
      rw [e, bkWordAt_append_succ (l32 _), bkWordAt_append_succ (l32 _), bkWordAt_append_succ (l32 _),
        bkWordAt_append_succ (l32 _)]
      unfold wordAt
      rw [Nat.mul_zero, List.drop_zero, List.take_of_length_le (le_of_eq (l32 _)), U256.toU256_toBytes]
    have hfee : k.fee.val < 2 ^ 256 := lt_trans k.fee.isLt (by norm_num only)
    have htick : Blanc.CL.wrapI 24 ((Blanc.CL.wrapU 256 k.tickSpacing.val : Nat) : Int) =
        k.tickSpacing.val := by
      rw [Blanc.CL.wrapU_emod]
      have hm : k.tickSpacing.val % (2 ^ 256 : Int) % (2 ^ 24 : Int) = k.tickSpacing.val % (2 ^ 24 : Int) :=
        Int.emod_emod_of_dvd _ ⟨2 ^ 232, by norm_num only⟩
      calc Blanc.CL.wrapI 24 (k.tickSpacing.val % (2 ^ 256 : Int))
          = Blanc.CL.wrapI 24 k.tickSpacing.val := by unfold Blanc.CL.wrapI; rw [hm]
        _ = k.tickSpacing.val := Blanc.CL.wrapI_of_inI (by norm_num only) k.tickSpacing.property
    cases k with
    | mk c0 c1 fee ts hk =>
      simp only [keyOfPre, w0, w1, w2, w3, w4, bkWordAddr_toNat, PoolKey.mk.injEq, true_and, and_true]
      refine ⟨?_, ?_⟩
      · apply Fin.ext
        simp only [U256.toNat_toU256_of_lt hfee]
        exact Nat.mod_eq_of_lt fee.isLt
      · apply Subtype.ext
        simp only [TickIndex.ofInt, U256.toNat_toU256_of_lt (Blanc.CL.wrapU_lt 256 _)]
        exact htick

/-- A seeded id preimage puts its key among the touched pools. -/
theorem mem_poolKeysOf_of_idPre {S : List Bytes} {key : PoolKey} (h : key.idPre ∈ S) : key ∈ poolKeysOf S := by
  unfold poolKeysOf
  rw [List.mem_dedup, List.mem_filterMap]
  obtain ⟨hl, hk⟩ := keyOfPre_idPre key
  refine ⟨key.idPre, h, ?_⟩
  rw [hk, if_pos ⟨hl, rfl⟩]

/-! ## The position round trip -/

/-- The model's key of a position (its owner, range and salt as numbers). -/
def kOf (x : Pos) : Blanc.CL.Model.V4KeyW :=
  ⟨⟨x.owner.toU256.toNat, x.lo.val, x.hi.val, x.salt.toNat⟩,
    address_toNat_lt x.owner, x.lo.property, x.hi.property, U256.toNat_lt _⟩

/-- **`posOf` round trips**: a position is the position its model key names in its pool. -/
theorem posOf_kOf (x : Pos) : posOf x.key (kOf x) = x := by
  rcases x with ⟨key, owner, lo, hi, salt⟩
  unfold posOf kOf
  dsimp only
  rw [toU256_toNat, toAddress_toU256, toU256_toNat]

/-- `kOf` is injective on the positions of one pool. -/
theorem kOf_inj {x y : Pos} (hk : x.key = y.key) (h : kOf x = kOf y) : x = y := by
  rw [← posOf_kOf x, ← posOf_kOf y, hk, h]

/-- **A position's claim is the masked store's claim** at its model key, when every word the claim
reads has its preimage in `S`. -/
theorem claim_eq_store {S : List Bytes} {w : World} {c : Address} {x : Pos} {i : Fin 2}
    (hi : x.key.side c = some i) (hb : poolPre x.key ∈ S) (hlo : tickPre x.key x.lo ∈ S)
    (hhi : tickPre x.key x.hi ∈ S) (hp : positionPre x ∈ S) :
    claim w c x = (poolStoreOn S w x.key).claim i (kOf x) := by
  have hpos : (poolStoreOn S w x.key).positions (kOf x) =
      ⟨positionLiquidity w x, positionLast w x 0, positionLast w x 1⟩ := by
    show (if positionPre (posOf x.key (kOf x)) ∈ S then _ else _) = _
    rw [posOf_kOf, if_pos hp]
  have hv : (poolStoreOn S w x.key).view = viewOn S w x.key := rfl
  unfold Blanc.CL.Model.Store.claim claim fees feeGrowthInsideAt
  rw [hi, hpos, hv]
  dsimp only
  have e1 : Blanc.CL.Model.PositionKey.lower (kOf x) = x.lo.val := rfl
  have e2 : Blanc.CL.Model.PositionKey.upper (kOf x) = x.hi.val := rfl
  rw [e1, e2]
  unfold viewOn
  dsimp only
  simp only [if_pos hb, if_pos hlo, if_pos hhi]
  have hg : Blanc.CL.PoolView.feeGrowthGlobal
      { sqrtPrice := sqrtPrice w x.key, tick := tick w x.key, protocolFee := protocolFee w x.key,
        lpFee := lpFee w x.key, liquidity := liquidity w x.key,
        feeGrowthGlobal0 := feeGrowthGlobal w x.key 0, feeGrowthGlobal1 := feeGrowthGlobal w x.key 1,
        tickSpacing := x.key.tickSpacing,
        bitmap := fun pos => if bitmapPre x.key pos ∈ S then bitmapWord w x.key pos else 0,
        ticks := fun t => if tickPre x.key t ∈ S then tickInfo w x.key t else ⟨0, 0, 0, 0⟩ } i =
      feeGrowthGlobal w x.key i := by
    unfold Blanc.CL.PoolView.feeGrowthGlobal
    split
    · rename_i h; rw [h]
    · rename_i h
      have : i = 1 := by omega
      rw [this]
  have hl : Blanc.CL.Model.PositionStore.last
      ⟨positionLiquidity w x, positionLast w x 0, positionLast w x 1⟩ i = positionLast w x i := by
    unfold Blanc.CL.Model.PositionStore.last
    split
    · rename_i h; rw [h]
    · rename_i h
      have : i = 1 := by omega
      rw [this]
  rw [hg, hl]

/-! ## Sums -/

/-- A sum over a finset inside a duplicate-free list of nonnegative terms, each term below the
list's, is at most the list's sum. -/
theorem finset_sum_le_list_sum {α : Type} [DecidableEq α] {l : List α} (hl : l.Nodup) {t : Finset α}
    (ht : ∀ x ∈ t, x ∈ l) {f g : α → ℚ} (hfg : ∀ x ∈ t, f x ≤ g x) (hg : ∀ x ∈ l, 0 ≤ g x) :
    ∑ x ∈ t, f x ≤ (l.map g).sum := by
  rw [← List.sum_toFinset g hl]
  calc ∑ x ∈ t, f x ≤ ∑ x ∈ t, g x := Finset.sum_le_sum hfg
    _ ≤ ∑ x ∈ l.toFinset, g x :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => List.mem_toFinset.mpr (ht x hx))
        (fun x hx _ => hg x (List.mem_toFinset.mp hx))

/-- The pool term of the book on `c`. -/
def poolTerm (G : Ghost) (c : Address) (key : PoolKey) : ℚ :=
  match key.side c with
  | some i => (G key).potential i
  | none => 0

theorem poolTerm_nonneg {S : List Bytes} {w : World} {G : Ghost} (hrel : RelOn S w G) (c : Address)
    {key : PoolKey} (hk : key ∈ poolKeysOf S) : 0 ≤ poolTerm G c key := by
  unfold poolTerm
  split
  · rename_i i _
    rcases hrel key hk with ⟨I, -⟩ | ⟨-, -, -, h0⟩
    · exact Blanc.CL.Model.model_export.nonneg _ i I
    · rw [h0 i]
  · exact le_refl _

/-- **One pool's positions**: the listed positions of a touched pool, every word of each seeded,
claim at most the pool's term of the book. -/
theorem fiber_le_poolTerm {S : List Bytes} {w : World} {G : Ghost} (hrel : RelOn S w G) (c : Address)
    {key : PoolKey} (hk : key ∈ poolKeysOf S) (F : Finset Pos) (hF : ∀ x ∈ F, x.key = key)
    (hS : ∀ x ∈ F, ∀ y ∈ x.readPre, y ∈ S) :
    ∑ x ∈ F, (claim w c x : ℚ) ≤ poolTerm G c key := by
  unfold poolTerm
  split
  · rename_i i hi
    have hmem : ∀ x ∈ F, ∀ y ∈ x.readPre, y ∈ S := hS
    have hst : ∀ x ∈ F, claim w c x = (poolStoreOn S w key).claim i (kOf x) := by
      intro x hx
      have hxk := hF x hx
      have r := hmem x hx
      have e := claim_eq_store (S := S) (w := w) (c := c) (x := x) (i := i) (by rw [hxk]; exact hi)
        (r _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true]))
        (r _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true]))
        (r _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true]))
        (r _ (by simp only [Pos.readPre, List.mem_cons, true_or, or_true]))
      rw [e, hxk]
    have hsum : ∑ x ∈ F, (claim w c x : ℚ) =
        ((((F.toList.map kOf).map ((poolStoreOn S w key).claim i)).sum : ℕ) : ℚ) := by
      rw [List.map_map, Finset.sum_map_toList, Nat.cast_sum]
      exact Finset.sum_congr rfl fun x hx => by rw [hst x hx]; rfl
    have hnd : (F.toList.map kOf).Nodup :=
      List.Nodup.map_on (fun x hx y hy hxy => kOf_inj (by
        rw [hF x (Finset.mem_toList.mp hx), hF y (Finset.mem_toList.mp hy)]) hxy) (Finset.nodup_toList F)
    rcases hrel key hk with ⟨I, R⟩ | ⟨-, -, hliq, h0⟩
    · rw [hsum]
      exact Blanc.CL.Model.model_export.bridge _ _ i _ I R hnd
    · rw [h0 i]
      refine le_of_eq (Finset.sum_eq_zero fun x hx => ?_)
      rw [hst x hx]
      unfold Blanc.CL.Model.Store.claim
      dsimp only
      rw [hliq (kOf x), Blanc.CL.principalDown_zero_liquidity, Blanc.CL.feesOwed_zero_liquidity,
        Nat.add_zero, Nat.cast_zero]
  · rename_i hi
    refine le_of_eq (Finset.sum_eq_zero fun x hx => ?_)
    unfold claim
    rw [hF x hx, hi, Nat.cast_zero]

/-! ## H4 -/

/-- **H4** (`ObligationsLeBookStatement`). -/
theorem obligations_le_book : ObligationsLeBookStatement := by
  intro hist c p q holders positions G _ _ _ _ hrel hdz
  set L := listedPre c holders positions with hLdef
  set S := seeded hist p L q with hSdef
  set w := hist.world q with hwdef
  have hLS : ∀ x ∈ L, x ∈ S := fun x hx => List.mem_append_left _ (Finset.mem_toList.mpr hx)
  have hinner : ∀ h ∈ holders, claimInnerPre h ∈ S := fun h hh => hLS _ (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_insert_self _ _⟩)))
  have houter : ∀ h ∈ holders, claimOuterPre h c ∈ S := fun h hh => hLS _ (Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
      ⟨h, hh, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)))
  have hread : ∀ x ∈ positions, ∀ y ∈ x.readPre, y ∈ S := fun x hx y hy => hLS _ (Finset.mem_insert_of_mem
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, List.mem_toFinset.mpr hy⟩)))
  -- claims
  have hclaims : ((∑ h ∈ holders, claimBalance w c h : ℕ) : ℚ) ≤
      ((claimHoldersOf S).map fun h => if claimOuterPre h c ∈ S then (claimBalance w c h : ℚ) else 0).sum := by
    rw [Nat.cast_sum]
    refine finset_sum_le_list_sum (List.nodup_dedup _) (fun h hh => mem_claimHoldersOf (hinner h hh))
      (fun h hh => le_of_eq (if_pos (houter h hh)).symm) (fun h _ => ?_)
    split
    · exact Nat.cast_nonneg _
    · exact le_refl _
  -- fees
  have hfees : ((protocolFeesAccrued w c : ℕ) : ℚ) =
      if feesPre c ∈ S then (protocolFeesAccrued w c : ℚ) else 0 := by
    rw [if_pos (hLS _ (Finset.mem_insert_self _ _))]
  -- positions, grouped by pool
  have hpos : ((∑ x ∈ positions, claim w c x : ℕ) : ℚ) ≤ ((poolKeysOf S).map (poolTerm G c)).sum := by
    rw [Nat.cast_sum, ← Finset.sum_fiberwise_of_maps_to (g := Pos.key) (t := positions.image Pos.key)
      (fun x hx => Finset.mem_image_of_mem _ hx)]
    have hkey : ∀ key ∈ positions.image Pos.key, key ∈ poolKeysOf S := by
      intro key hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      exact mem_poolKeysOf_of_idPre (hread x hx _ (List.mem_cons_self ..))
    refine finset_sum_le_list_sum (List.nodup_dedup _) hkey (fun key hk => ?_)
      (fun key hk => poolTerm_nonneg hrel c hk)
    exact fiber_le_poolTerm hrel c (hkey key hk) _ (fun x hx => (Finset.mem_filter.mp hx).2)
      (fun x hx => hread x (Finset.mem_filter.mp hx).1)
  -- deltas
  have hdel : ((deltaAccountsOf S c).map fun a => (delta w a c : ℚ)).sum = 0 := by
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    unfold deltaAccountsOf at ha
    rw [List.mem_dedup, List.mem_filterMap] at ha
    obtain ⟨x, hx, hxa⟩ := ha
    split at hxa
    · rename_i he
      rw [Option.some.injEq] at hxa
      subst hxa
      have hz := hdz x (mem_deltaPresOf_of hx he)
      unfold delta
      rw [he, hz, Nat.cast_zero, wrapI_zero, Int.cast_zero]
    · cases hxa
  unfold obligations book
  rw [Nat.cast_add, Nat.cast_add, hdel, add_zero]
  exact add_le_add (add_le_add hclaims (le_of_eq hfees)) hpos

end Blanc.V4.Proof
