import Blanc.Uniswap.V4.Proof.Solvency

/-!
# Carrying the book across a transition that the manager does not see (history part D3, H10)

Goal `blanc-uniswap-line-v1`, unit hist-d3, the step cases' common core. Most transitions of a
history move none of the manager's words (another frame's step, a settlement sub-step, a tip) or
restore them (an undoing); some of them also add preimages that the manager hashed in between (the
frames of an undone subtree hash). This module proves what the invariant's world-reading parts do
then:

* **words congruence** (`WordsEq`, the design's H10 in its plain form): the book, the ghost
  relation, the delta count, the lock and the synced pair read the manager's words only;
* **fresh extension** (`relOn_extend`, `book_extend`, `nonzeroDeltas_extend`): adding preimages whose
  words are all zero to the preimages the book reads leaves the book, the count and the
  touched-delta words as they were, with the ghost extended by empty pools, provided the parsed
  sets read zero where they are not closed in the old list (`ParseZero`; part D3 asked for
  `ParseClosed`, part D4 weakened it): a claim's outer preimage without its holder's inner
  preimage, or a pool's base, tick or position preimage without the pool's id preimage, reads zero.
  Without it the masked book is not monotone (a holder whose inner preimage is new but whose outer
  preimage was already read would add a nonzero claim). Along a history `ParseZero` holds over the
  seeded preimages for any seeds (`parseZero_seeded`, from `ManagerHashPairsStatement` and H2).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open Classical

/-! ## 1. Words congruence -/

/-- Two worlds agree on every persistent and transient word of the manager. -/
def WordsEq (w w' : World) : Prop :=
  (∀ k, sload manager w' k = sload manager w k) ∧ ∀ k, tload manager w' k = tload manager w k

theorem WordsEq.refl (w : World) : WordsEq w w := ⟨fun _ => rfl, fun _ => rfl⟩

theorem WordsEq.trans {w₁ w₂ w₃ : World} (h₁ : WordsEq w₁ w₂) (h₂ : WordsEq w₂ w₃) : WordsEq w₁ w₃ :=
  ⟨fun k => (h₂.1 k).trans (h₁.1 k), fun k => (h₂.2 k).trans (h₁.2 k)⟩

/-- A kept manager account has the same words. -/
theorem WordsEq.of_kept {w w' : World} (h : AccountKept manager w w') : WordsEq w w' :=
  ⟨h.sload_eq, h.tload_eq⟩

theorem viewOn_words {w w' : World} (h : WordsEq w w') (S : List Bytes) (key : PoolKey) :
    viewOn S w' key = viewOn S w key := by
  unfold viewOn sqrtPrice tick protocolFee lpFee liquidity feeGrowthGlobal slot0 bitmapWord tickInfo
  simp only [h.1]

theorem poolStoreOn_words {w w' : World} (h : WordsEq w w') (S : List Bytes) (key : PoolKey) :
    poolStoreOn S w' key = poolStoreOn S w key := by
  unfold poolStoreOn positionLiquidity positionLast
  simp only [h.1, viewOn_words h]

/-- **The ghost relation reads the manager's words only.** -/
theorem relOn_words {w w' : World} (h : WordsEq w w') {S : List Bytes} {G : Ghost} (hS : RelOn S w G) :
    RelOn S w' G := by
  intro key hk
  rw [viewOn_words h, poolStoreOn_words h]
  exact hS key hk

/-- **The book reads the manager's words only** (H10). -/
theorem book_words {w w' : World} (h : WordsEq w w') (S : List Bytes) (G : Ghost) (c : Address) :
    book S w' G c = book S w G c := by
  unfold book claimBalance protocolFeesAccrued delta
  simp only [h.1, h.2]

theorem nonzeroDeltas_words {w w' : World} (h : WordsEq w w') (S : List Bytes) :
    nonzeroDeltas S w' = nonzeroDeltas S w := by
  unfold nonzeroDeltas
  simp only [h.2]

theorem deltaCount_words {w w' : World} (h : WordsEq w w') : deltaCount w' = deltaCount w := h.2 _

theorem locked_words {w w' : World} (h : WordsEq w w') : Locked w' ↔ Locked w := by
  unfold Locked
  rw [h.2]

theorem syncedCurrency_words {w w' : World} (h : WordsEq w w') : syncedCurrency w' = syncedCurrency w := by
  unfold syncedCurrency
  rw [h.2]

theorem syncedReserve_words {w w' : World} (h : WordsEq w w') : syncedReserve w' = syncedReserve w := h.2 _

/-! ## 2. Fresh extension -/

/-- Every preimage of `S'` that is not in `S`, and not one of the four transient constants' strings,
has zero words, persistent and transient, at every record offset in `w` (H2's form,
`freshZero_at`). The constants are excluded: a constant's word is a live transient word. -/
def FreshIn (S S' : List Bytes) (w : World) : Prop :=
  ∀ x ∈ S', x ∉ S → x ∉ constantPres → ∀ j ∈ slotOffsets, sload manager w (hashSlot x j) = 0 ∧ tload manager w (hashSlot x j) = 0

/-- The ghost extended by empty pools at the keys `S` does not parse. -/
def extendGhost (S : List Bytes) (G : Ghost) : Ghost :=
  fun key => if key ∈ poolKeysOf S then G key else emptyGhost key

/-- A sum over a deduplicated list grows by terms that vanish. -/
theorem sum_dedup_ext {α : Type} [DecidableEq α] {l l' : List α} {f g : α → ℚ} (hsub : ∀ x ∈ l, x ∈ l')
    (hnew : ∀ x ∈ l', x ∉ l → g x = 0) (hold : ∀ x ∈ l, g x = f x) :
    (l'.dedup.map g).sum = (l.dedup.map f).sum := by
  rw [← List.sum_toFinset g (List.nodup_dedup l'), ← List.sum_toFinset f (List.nodup_dedup l)]
  have hs : l.dedup.toFinset ⊆ l'.dedup.toFinset := fun x hx =>
    List.mem_toFinset.mpr (List.mem_dedup.mpr (hsub x (List.mem_dedup.mp (List.mem_toFinset.mp hx))))
  rw [← Finset.sum_subset hs fun x hx hnx => hnew x (List.mem_dedup.mp (List.mem_toFinset.mp hx))
    fun h => hnx (List.mem_toFinset.mpr (List.mem_dedup.mpr h))]
  exact Finset.sum_congr rfl fun x hx => hold x (List.mem_dedup.mp (List.mem_toFinset.mp hx))

theorem mem_filterMap_sub {α β : Type} {S S' : List α} (hsub : ∀ x ∈ S, x ∈ S') (φ : α → Option β) :
    ∀ y ∈ S.filterMap φ, y ∈ S'.filterMap φ := fun y hy => by
  obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp hy
  exact List.mem_filterMap.mpr ⟨x, hsub x hx, he⟩

/-- The four transient constants' strings are shorter than a record preimage. -/
theorem constantPres_short : ∀ x ∈ constantPres, x.length < 64 := by
  intro x hx
  unfold constantPres at hx
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> unfold asciiBytes <;> decide +kernel

theorem not_const {x : Bytes} (h : x.length = 64) : x ∉ constantPres := fun hx => by
  have := constantPres_short x hx
  omega

theorem zero_of_fresh {S S' : List Bytes} {w : World} (hf : FreshIn S S' w) {x : Bytes} (hx : x ∈ S')
    {j : Nat} (hj : j < 8) (hn : x ∉ S) (hlen : x.length = 64 := by
      simp only [poolPre, tickPre, bitmapPre, positionPre, claimOuterPre, feesPre, mapPre,
        List.length_append, wordOf, addrWord, intWord, U256.length_toBytes]) :
    sload manager w (hashSlot x j) = 0 :=
  (hf x hx hn (not_const hlen) j (mem_slotOffsets hj)).1

theorem wrapI_zero (n : Nat) : Blanc.CL.wrapI n 0 = 0 := by
  unfold Blanc.CL.wrapI
  rw [Int.zero_emod, ite_eq_left (by positivity)]

theorem poolBase_add (key : PoolKey) (j : Nat) : (poolBase key + j) % 2 ^ 256 = hashSlot (poolPre key) j := by
  unfold poolBase hashSlot
  rw [Nat.mod_add_mod, Nat.add_zero]

/-- A preimage read through `S'` but not through `S` reads the same: its words are zero, which is
what the mask gives. -/
theorem masked_eq {S S' : List Bytes} (hsub : ∀ x ∈ S, x ∈ S')
    {α : Type} (x : Bytes) (a z : α) (ha : x ∈ S' → x ∉ S → a = z) :
    (if x ∈ S' then a else z) = (if x ∈ S then a else z) := by
  by_cases h : x ∈ S
  · rw [ite_eq_left (hsub x h), ite_eq_left h]
  · rw [ite_eq_right h]
    by_cases h' : x ∈ S'
    · rw [ite_eq_left h']; exact ha h' h
    · rw [ite_eq_right h']

theorem viewOn_extend {S S' : List Bytes} {w : World} (hsub : ∀ x ∈ S, x ∈ S') (hf : FreshIn S S' w)
    (key : PoolKey) : viewOn S' w key = viewOn S w key := by
  have hz : ∀ j, j < 8 → poolPre key ∈ S' → poolPre key ∉ S → sload manager w (hashSlot (poolPre key) j) = 0 :=
    fun j hj hx hn => zero_of_fresh hf hx hj hn
  unfold viewOn
  congr 1
  · exact masked_eq hsub _ _ _ fun hx hn => by
      unfold sqrtPrice slot0 poolBase; rw [hz 0 (by omega) hx hn]; exact bits_zero _ _
  · exact masked_eq hsub _ _ _ fun hx hn => by
      unfold tick slot0 poolBase; rw [hz 0 (by omega) hx hn, bits_zero]; exact wrapI_zero _
  · exact masked_eq hsub _ _ _ fun hx hn => by
      unfold protocolFee slot0 poolBase; rw [hz 0 (by omega) hx hn]; exact bits_zero _ _
  · exact masked_eq hsub _ _ _ fun hx hn => by
      unfold lpFee slot0 poolBase; rw [hz 0 (by omega) hx hn]; exact bits_zero _ _
  · exact masked_eq hsub _ _ _ fun hx hn => by
      unfold liquidity; rw [poolBase_add, hz 3 (by omega) hx hn]; exact bits_zero _ _
  · exact masked_eq hsub _ _ _ fun hx hn => by
      unfold feeGrowthGlobal; rw [Nat.add_assoc, poolBase_add]; exact hz _ (by decide) hx hn
  · exact masked_eq hsub _ _ _ fun hx hn => by
      unfold feeGrowthGlobal; rw [Nat.add_assoc, poolBase_add]; exact hz _ (by decide) hx hn
  · funext pos
    exact masked_eq hsub _ _ _ fun hx hn => by
      unfold bitmapWord; exact zero_of_fresh hf hx (by omega) hn
  · funext t
    exact masked_eq hsub _ _ _ fun hx hn => by
      unfold tickInfo
      dsimp only
      rw [zero_of_fresh hf hx (j := 0) (by omega) hn, zero_of_fresh hf hx (j := 1) (by omega) hn,
        zero_of_fresh hf hx (j := 2) (by omega) hn, bits_zero, bits_zero, Nat.cast_zero, wrapI_zero]

theorem poolStoreOn_extend {S S' : List Bytes} {w : World} (hsub : ∀ x ∈ S, x ∈ S') (hf : FreshIn S S' w)
    (key : PoolKey) : poolStoreOn S' w key = poolStoreOn S w key := by
  unfold poolStoreOn
  rw [viewOn_extend hsub hf key]
  congr 1
  funext k
  exact masked_eq hsub _ _ _ fun hx hn => by
    unfold positionLiquidity positionLast
    rw [zero_of_fresh hf hx (j := 0) (by omega) hn, bits_zero]
    rw [show (1 + (0 : Fin 2).val) = 1 from rfl, show (1 + (1 : Fin 2).val) = 2 from rfl,
      zero_of_fresh hf hx (j := 1) (by omega) hn, zero_of_fresh hf hx (j := 2) (by omega) hn]

/-- A key parsed from `S'` whose id preimage is in `S` is parsed from `S`. -/
theorem poolKeysOf_of_idPre {S S' : List Bytes} {key : PoolKey} (hk : key ∈ poolKeysOf S')
    (hid : key.idPre ∈ S) : key ∈ poolKeysOf S := by
  unfold poolKeysOf at hk ⊢
  obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp (List.mem_dedup.mp hk)
  refine List.mem_dedup.mpr (List.mem_filterMap.mpr ⟨x, ?_, he⟩)
  by_cases hc : x.length = 160 ∧ (keyOfPre x).idPre = x
  · rw [ite_eq_left hc, Option.some.injEq] at he
    rw [← hc.2, he]
    exact hid
  · rw [ite_eq_right hc] at he
    cases he

/-- **The parsed sets read zero where they are not closed** (part D4's weakening of `ParseClosed`):
a claim's outer preimage in `S` whose holder's inner preimage is not in `S` has a zero claim word in
`w`, and a pool's base, tick or position preimage in `S` whose pool's id preimage is not in `S` has a
zero word at offset `0` in `w`. `ParseClosed` gives it for any world (`ParseClosed.parseZero`); along
a history it holds over the seeded preimages for **any** seeds (`parseZero_seeded`): the manager's own
preimages are closed (`ManagerHashPairsStatement`), and a seed the manager has not hashed reads zero
(H2). So the transport needs no closure of the seeds (neither of `listedPre`, whose position
preimages come without their pools' id preimages, nor of fee accrual's seeds). -/
def ParseZero (S : List Bytes) (w : World) : Prop :=
  (∀ h c : Address, claimOuterPre h c ∈ S → claimInnerPre h ∉ S →
      sload manager w (hashSlot (claimOuterPre h c) 0) = 0) ∧
    ∀ key : PoolKey, key.idPre ∉ S →
      (poolPre key ∈ S → sload manager w (hashSlot (poolPre key) 0) = 0) ∧
      (∀ t, tickPre key t ∈ S → sload manager w (hashSlot (tickPre key t) 0) = 0) ∧
      (∀ k, positionPre (posOf key k) ∈ S → sload manager w (hashSlot (positionPre (posOf key k)) 0) = 0)

/-- Closure gives the zero reading vacuously. -/
theorem ParseClosed.parseZero {S : List Bytes} (hc : ParseClosed S) (w : World) : ParseZero S w :=
  ⟨fun h c ho hi => absurd (hc.1 h c ho) hi, fun key hid =>
    ⟨fun hx => absurd (hc.2 key (Or.inl hx)) hid, fun t hx => absurd (hc.2 key (Or.inr (Or.inl ⟨t, hx⟩))) hid,
      fun k hx => absurd (hc.2 key (Or.inr (Or.inr ⟨k, hx⟩))) hid⟩⟩

/-- **The ghost relation extends to fresh preimages** (`relOn_extend`), the ghost taking an empty
pool at every newly parsed key. -/
theorem relOn_extend {S S' : List Bytes} {w : World} {G : Ghost} (hsub : ∀ x ∈ S, x ∈ S')
    (hf : FreshIn S S' w) (hc : ParseZero S w) (hS : RelOn S w G) : RelOn S' w (extendGhost S G) := by
  intro key hk
  rw [viewOn_extend hsub hf key, poolStoreOn_extend hsub hf key]
  unfold extendGhost
  by_cases hold : key ∈ poolKeysOf S
  · rw [ite_eq_left hold]
    exact hS key hold
  · rw [ite_eq_right hold]
    have hid : key.idPre ∉ S := fun h => hold (poolKeysOf_of_idPre hk h)
    obtain ⟨hz1, hz2, hz3⟩ := hc.2 key hid
    refine Or.inr ⟨?_, fun t => ?_, fun k => ?_, emptyGhost_potential key⟩
    · show (if poolPre key ∈ S then _ else 0) = 0
      by_cases hm : poolPre key ∈ S
      · rw [ite_eq_left hm]
        unfold sqrtPrice slot0 poolBase
        rw [hz1 hm]
        exact bits_zero _ _
      · rw [ite_eq_right hm]
    · unfold viewOn
      dsimp only
      by_cases hm : tickPre key t ∈ S
      · rw [ite_eq_left hm]
        show bits (sload manager w (hashSlot (tickPre key t) 0)) 0 128 = 0
        rw [hz2 t hm]
        exact bits_zero _ _
      · rw [ite_eq_right hm]
    · unfold poolStoreOn
      dsimp only
      by_cases hm : positionPre (posOf key k) ∈ S
      · rw [ite_eq_left hm]
        show bits (sload manager w (hashSlot (positionPre (posOf key k)) 0)) 0 128 = 0
        rw [hz3 k hm]
        exact bits_zero _ _
      · rw [ite_eq_right hm]

theorem mem_filterMap_ite {β : Type} {S : List Bytes} {P : Bytes → Prop} [DecidablePred P] {f : Bytes → β}
    {y : β} (h : y ∈ S.filterMap fun x => if P x then some (f x) else none) : ∃ x ∈ S, P x ∧ f x = y := by
  obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp h
  by_cases hp : P x
  · rw [ite_eq_left hp, Option.some.injEq] at he
    exact ⟨x, hx, hp, he⟩
  · rw [ite_eq_right hp] at he
    cases he

theorem mem_filterMap_ite_of {β : Type} {S : List Bytes} {P : Bytes → Prop} [DecidablePred P] {f : Bytes → β}
    {x : Bytes} (hx : x ∈ S) (hp : P x) : f x ∈ S.filterMap fun x => if P x then some (f x) else none :=
  List.mem_filterMap.mpr ⟨x, hx, by rw [ite_eq_left hp]⟩

/-- **The book does not move when fresh preimages join** (with the ghost extended by empty pools),
provided the parsed sets are closed in the old list. -/
theorem book_extend {S S' : List Bytes} {w : World} (G : Ghost) (hsub : ∀ x ∈ S, x ∈ S')
    (hf : FreshIn S S' w) (hc : ParseZero S w) (c : Address) :
    book S' w (extendGhost S G) c = book S w G c := by
  unfold book
  have h1 : ((claimHoldersOf S').map fun h =>
      if claimOuterPre h c ∈ S' then (claimBalance w c h : ℚ) else 0).sum =
      ((claimHoldersOf S).map fun h => if claimOuterPre h c ∈ S then (claimBalance w c h : ℚ) else 0).sum := by
    unfold claimHoldersOf
    refine sum_dedup_ext (mem_filterMap_sub hsub _) (fun h hh hn => ?_) (fun h _ => ?_)
    · obtain ⟨x, hx, ⟨hlen, hpre⟩, rfl⟩ := mem_filterMap_ite hh
      have hin : claimInnerPre (wordAddr (wordAt x 0)) ∉ S := fun hS =>
        hn (mem_filterMap_ite_of (P := fun x => x.length = 64 ∧ claimInnerPre (wordAddr (wordAt x 0)) = x)
          (hpre ▸ hS) ⟨hlen, hpre⟩)
      by_cases ho : claimOuterPre (wordAddr (wordAt x 0)) c ∈ S'
      · rw [ite_eq_left ho]
        unfold claimBalance
        by_cases hoS : claimOuterPre (wordAddr (wordAt x 0)) c ∈ S
        · rw [hc.1 _ c hoS hin, Nat.cast_zero]
        · rw [zero_of_fresh hf ho (j := 0) (by omega) hoS, Nat.cast_zero]
      · rw [ite_eq_right ho]
    · exact masked_eq hsub _ _ _ fun hx hn => by
        unfold claimBalance; rw [zero_of_fresh hf hx (j := 0) (by omega) hn, Nat.cast_zero]
  have h2 : (if feesPre c ∈ S' then (protocolFeesAccrued w c : ℚ) else 0) =
      (if feesPre c ∈ S then (protocolFeesAccrued w c : ℚ) else 0) :=
    masked_eq hsub _ _ _ fun hx hn => by
      unfold protocolFeesAccrued; rw [zero_of_fresh hf hx (j := 0) (by omega) hn, Nat.cast_zero]
  have h4 : ((deltaAccountsOf S' c).map fun a => (delta w a c : ℚ)).sum =
      ((deltaAccountsOf S c).map fun a => (delta w a c : ℚ)).sum := by
    unfold deltaAccountsOf
    refine sum_dedup_ext (mem_filterMap_sub hsub _) (fun a ha hn => ?_) (fun _ _ => rfl)
    obtain ⟨x, hx, hpre, rfl⟩ := mem_filterMap_ite ha
    have hxS : x ∉ S := fun hS =>
      hn (mem_filterMap_ite_of (P := fun x => deltaPre (wordAddr (wordAt x 0)) c = x) hS hpre)
    unfold delta
    have hlen : x.length = 64 := by
      rw [← hpre]
      simp only [deltaPre, List.length_append, addrWord, U256.length_toBytes]
    rw [hpre, (hf x hx hxS (not_const hlen) 0 (mem_slotOffsets (by omega))).2, Nat.cast_zero, wrapI_zero, Int.cast_zero]
  rw [h1, h2, h4]
  rw [add_left_inj, add_right_inj]
  unfold poolKeysOf
  refine sum_dedup_ext (mem_filterMap_sub hsub _) (fun key hk hn => ?_) (fun key hk => ?_)
  · have hnot : key ∉ poolKeysOf S := fun h => hn (List.mem_dedup.mp h)
    unfold extendGhost
    rw [ite_eq_right hnot]
    rcases key.side c with _ | i
    · rfl
    · exact emptyGhost_potential key i
  · have hold : key ∈ poolKeysOf S := List.mem_dedup.mpr hk
    unfold extendGhost
    rw [ite_eq_left hold]

theorem mem_deltaPresOf_iff {S : List Bytes} {x : Bytes} :
    x ∈ deltaPresOf S ↔ x ∈ S ∧ (x.length = 64 ∧ deltaPre (wordAddr (wordAt x 0)) (wordAddr (wordAt x 1)) = x) := by
  unfold deltaPresOf
  rw [List.mem_dedup, List.mem_filter, decide_eq_true_iff]

/-- **The count of nonzero touched deltas does not move when fresh preimages join.** -/
theorem nonzeroDeltas_extend {S S' : List Bytes} {w : World} (hsub : ∀ x ∈ S, x ∈ S')
    (hf : FreshIn S S' w) : nonzeroDeltas S' w = nonzeroDeltas S w := by
  unfold nonzeroDeltas
  refine List.Perm.length_eq ((List.perm_ext_iff_of_nodup ((List.nodup_dedup _).filter _)
    ((List.nodup_dedup _).filter _)).mpr fun x => ?_)
  show x ∈ (deltaPresOf S').filter _ ↔ x ∈ (deltaPresOf S).filter _
  rw [List.mem_filter, List.mem_filter, mem_deltaPresOf_iff, mem_deltaPresOf_iff]
  constructor
  · rintro ⟨⟨hx, hsh⟩, hnz⟩
    by_cases hS : x ∈ S
    · exact ⟨⟨hS, hsh⟩, hnz⟩
    · rw [(hf x hx hS (not_const hsh.1) 0 (mem_slotOffsets (by omega))).2] at hnz
      exact absurd hnz (by decide)
  · rintro ⟨⟨hx, hsh⟩, hnz⟩
    exact ⟨⟨hsub x hx, hsh⟩, hnz⟩

/-- Touched deltas that read zero still read zero when fresh preimages join. -/
theorem deltasZero_extend {S S' : List Bytes} {w : World} (hf : FreshIn S S' w)
    (h : ∀ x ∈ deltaPresOf S, tload manager w (hashSlot x 0) = 0) :
    ∀ x ∈ deltaPresOf S', tload manager w (hashSlot x 0) = 0 := fun x hx => by
  obtain ⟨hxS', hsh⟩ := mem_deltaPresOf_iff.mp hx
  by_cases hS : x ∈ S
  · exact h x (mem_deltaPresOf_iff.mpr ⟨hS, hsh⟩)
  · exact (hf x hxS' hS (not_const hsh.1) 0 (mem_slotOffsets (by omega))).2

/-! ## 3. Closure and freshness along a history -/

theorem ParseClosed.append {S T : List Bytes} (hS : ParseClosed S) (hT : ParseClosed T) :
    ParseClosed (S ++ T) := by
  refine ⟨fun h c hx => ?_, fun key hx => ?_⟩
  · rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (hS.1 h c hx)
    · exact List.mem_append_right _ (hT.1 h c hx)
  · rcases hx with hx | ⟨t, hx⟩ | ⟨k, hx⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (hS.2 key (Or.inl hx))
      · exact List.mem_append_right _ (hT.2 key (Or.inl hx))
    · rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (hS.2 key (Or.inr (Or.inl ⟨t, hx⟩)))
      · exact List.mem_append_right _ (hT.2 key (Or.inr (Or.inl ⟨t, hx⟩)))
    · rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (hS.2 key (Or.inr (Or.inr ⟨k, hx⟩)))
      · exact List.mem_append_right _ (hT.2 key (Or.inr (Or.inr ⟨k, hx⟩)))

theorem seeded_mono {hist : History} {p a b : hist.Place} (L : Finset Bytes) (hab : a ≤ b) :
    ∀ x ∈ seeded hist p L a, x ∈ seeded hist p L b := fun x hx => by
  unfold seeded at hx ⊢
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_append_left _ hx
  · exact List.mem_append_right _ (spanPre_mono manager hist hab x hx)

/-- **What the manager hashed after `a` is fresh at `a`** (H2 in `FreshIn`'s form): from a rooted
`p`, with the unattributed words kept at `a`, every preimage the manager hashes from `a` to `b`
(inside the stretch of the hash premise) has zero words at `a`, unless it is a constant's string. -/
theorem freshIn_seeded {hist : History} {p q a b : hist.Place} {L : Finset Bytes} (hr : ManagerRooted hist p)
    (hpa : p ≤ a) (hab : a ≤ b) (hbq : b ≤ q) (hs : HashesApart hist p q L) (hkept : UnattributedKept hist p a) :
    FreshIn (seeded hist p L a) (seeded hist p L b) (hist.world a) := by
  intro x hx hxa hxc j hj
  have hxs : x ∈ spanPre manager hist p b := by
    unfold seeded at hx
    rcases List.mem_append.mp hx with h | h
    · exact absurd (List.mem_append_left _ h) hxa
    · exact h
  have hxa' : x ∉ spanPre manager hist p a := fun h => hxa (List.mem_append_right _ h)
  exact freshZero_at hist p a q L hr hpa (le_trans hab hbq) hs hkept x
    (List.mem_append_left _ (spanPre_mono manager hist hbq x hxs)) hxa' hxc j hj

/-- Unattributed words stay kept across a transition that keeps the manager's words. -/
theorem unattributedKept_words {hist : History} {p a b : hist.Place} (hab : a ≤ b)
    (ha : UnattributedKept hist p a) (hw : WordsEq (hist.world a) (hist.world b)) : UnattributedKept hist p b := by
  intro n hn hna
  have hna' : ¬ Attributed (spanPre manager hist p a ++ constantPres) n := by
    rintro (h | ⟨x, hx, j, hj, he⟩)
    · exact hna (Or.inl h)
    · refine hna (Or.inr ⟨x, ?_, j, hj, he⟩)
      rcases List.mem_append.mp hx with h | h
      · exact List.mem_append_left _ (spanPre_mono manager hist hab x h)
      · exact List.mem_append_right _ h
  rw [hw.1, hw.2]
  exact ha n hn hna'

/-- **The seeded preimages read zero where they are not closed**, for any seeds: what the manager
hashed is closed (`ManagerHashPairsStatement`), and a seed outside it reads zero (H2). -/
theorem parseZero_seeded {hist : History} {p q a : hist.Place} {L : Finset Bytes} (hr : ManagerRooted hist p)
    (hpa : p ≤ a) (haq : a ≤ q) (hs : HashesApart hist p q L) (hkept : UnattributedKept hist p a)
    (hpair : ParseClosed (spanPre manager hist p a)) : ParseZero (seeded hist p L a) (hist.world a) := by
  have hz : ∀ x, x ∈ seeded hist p L a → x ∉ spanPre manager hist p a → x.length = 64 →
      sload manager (hist.world a) (hashSlot x 0) = 0 := by
    intro x hx hxa hlen
    have hxL : x ∈ L.toList := by
      unfold seeded at hx
      rcases List.mem_append.mp hx with h | h
      · exact h
      · exact absurd h hxa
    exact (freshZero_at hist p a q L hr hpa haq hs hkept x (List.mem_append_right _ hxL) hxa
      (not_const hlen) 0 (mem_slotOffsets (by omega))).1
  have hin : ∀ x, x ∈ spanPre manager hist p a → x ∈ seeded hist p L a := fun x h => List.mem_append_right _ h
  refine ⟨fun h c ho hi => hz _ ho (fun h' => hi (hin _ (hpair.1 h c h'))) (by
    simp only [claimOuterPre, mapPre, List.length_append, wordOf, U256.length_toBytes]), fun key hid => ⟨fun hx => ?_,
    fun t hx => ?_, fun k hx => ?_⟩⟩
  · exact hz _ hx (fun h' => hid (hin _ (hpair.2 key (Or.inl h')))) (by
      simp only [poolPre, mapPre, List.length_append, wordOf, U256.length_toBytes])
  · exact hz _ hx (fun h' => hid (hin _ (hpair.2 key (Or.inr (Or.inl ⟨t, h'⟩))))) (by
      simp only [tickPre, mapPre, List.length_append, wordOf, intWord, U256.length_toBytes])
  · exact hz _ hx (fun h' => hid (hin _ (hpair.2 key (Or.inr (Or.inr ⟨k, h'⟩))))) (by
      simp only [positionPre, mapPre, List.length_append, wordOf, U256.length_toBytes])

/-! ## 4. Transport of the invariants -/

/-- **The lock facts carried** across a transition that keeps the manager's words and adds only
fresh preimages. -/
theorem lockFacts_transport {hist : History} {p a b : hist.Place} {L : Finset Bytes} (hab : a ≤ b)
    (ha : LockFacts hist p L a) (hw : WordsEq (hist.world a) (hist.world b))
    (hf : FreshIn (seeded hist p L a) (seeded hist p L b) (hist.world a)) : LockFacts hist p L b where
  count := by
    rw [deltaCount_words hw, ha.count, nonzeroDeltas_words hw, nonzeroDeltas_extend (seeded_mono L hab) hf]
  lockedZero := fun hl x hx => by
    rw [hw.2]
    exact deltasZero_extend hf (ha.lockedZero ((locked_words hw).mp hl)) x hx

/-- **The token invariant carried** across a transition that keeps the manager's words, adds only
fresh preimages (closed parsing), does not raise what is counted as unposted or in progress, and
does not lower the token's balance of the manager; the stack's lock facts at `b` are given. -/
theorem solvInvToken_transport {hist : History} {c : Token} {p a b : hist.Place} {L : Finset Bytes}
    (hab : a ≤ b) (ha : SolvInvToken hist c p L a) (hw : WordsEq (hist.world a) (hist.world b))
    (hf : FreshIn (seeded hist p L a) (seeded hist p L b) (hist.world a))
    (hc : ParseZero (seeded hist p L a) (hist.world a))
    (hlocks : StackLocks hist c.addr (fun w => c.balance w manager) p b)
    (hu : effUnposted hist c.addr (fun w => c.balance w manager) p b c.addr ≤
      effUnposted hist c.addr (fun w => c.balance w manager) p a c.addr)
    (hip : inProgress hist c.addr (fun w => c.balance w manager) p b ≤
      inProgress hist c.addr (fun w => c.balance w manager) p a)
    (hbal : c.balance (hist.world a) manager ≤ c.balance (hist.world b) manager)
    (hcode : ManagerCoded hist b) :
    SolvInvToken hist c p L b := by
  obtain ⟨G, hrel, hle, hsy⟩ := ha.backed
  have hsub := seeded_mono (p := p) L hab
  have hbook : book (seeded hist p L b) (hist.world b) (extendGhost (seeded hist p L a) G) c.addr =
      book (seeded hist p L a) (hist.world a) G c.addr := by
    rw [book_words hw, book_extend G hsub hf hc]
  have hlhs : lhsToken hist c p L b (extendGhost (seeded hist p L a) G) ≤ lhsToken hist c p L a G := by
    unfold lhsToken
    rw [hbook]
    have h1 : ((effUnposted hist c.addr (fun w => c.balance w manager) p b c.addr : Int) : ℚ) ≤
        ((effUnposted hist c.addr (fun w => c.balance w manager) p a c.addr : Int) : ℚ) := by exact_mod_cast hu
    have h2 : ((inProgress hist c.addr (fun w => c.balance w manager) p b : Nat) : ℚ) ≤
        ((inProgress hist c.addr (fun w => c.balance w manager) p a : Nat) : ℚ) := by exact_mod_cast hip
    linarith
  have hbal' : (c.balance (hist.world a) manager : ℚ) ≤ (c.balance (hist.world b) manager : ℚ) := by
    exact_mod_cast hbal
  refine ⟨hcode, unattributedKept_words hab ha.kept hw, ha.origins.transport hab hw.1, lockFacts_transport hab ha.lock hw hf, hlocks,
    extendGhost (seeded hist p L a) G, relOn_words hw (relOn_extend hsub hf hc hrel), by linarith, fun hs => ?_⟩
  rw [syncedCurrency_words hw] at hs
  rw [syncedReserve_words hw]
  exact le_trans hlhs (hsy hs)

/-- **The ether invariant carried**, likewise (what is in flight plus the entry slack not raised,
the manager's ether not lowered). -/
theorem solvInvEther_transport {hist : History} {p a b : hist.Place} {L : Finset Bytes}
    (hab : a ≤ b) (ha : SolvInvEther hist p L a) (hw : WordsEq (hist.world a) (hist.world b))
    (hf : FreshIn (seeded hist p L a) (seeded hist p L b) (hist.world a))
    (hc : ParseZero (seeded hist p L a) (hist.world a))
    (hlocks : StackLocks hist 0 etherBalance p b)
    (hu : effUnposted hist 0 etherBalance p b 0 ≤ effUnposted hist 0 etherBalance p a 0)
    (hfl : etherInFlight hist b + etherSlack hist b ≤ etherInFlight hist a + etherSlack hist a)
    (hbal : etherBalance (hist.world a) ≤ etherBalance (hist.world b)) (hcode : ManagerCoded hist b) :
    SolvInvEther hist p L b := by
  obtain ⟨G, hrel, hle⟩ := ha.backed
  have hsub := seeded_mono (p := p) L hab
  refine ⟨hcode, unattributedKept_words hab ha.kept hw, ha.origins.transport hab hw.1, lockFacts_transport hab ha.lock hw hf, hlocks,
    extendGhost (seeded hist p L a) G, relOn_words hw (relOn_extend hsub hf hc hrel), ?_⟩
  unfold lhsEther at hle ⊢
  rw [book_words hw, book_extend G hsub hf hc]
  have h1 : ((effUnposted hist 0 etherBalance p b 0 : Int) : ℚ) ≤ ((effUnposted hist 0 etherBalance p a 0 : Int) : ℚ) := by
    exact_mod_cast hu
  have h2 : ((etherInFlight hist b : Nat) : ℚ) + ((etherSlack hist b : Nat) : ℚ) ≤
      ((etherInFlight hist a : Nat) : ℚ) + ((etherSlack hist a : Nat) : ℚ) := by exact_mod_cast hfl
  have h3 : ((etherBalance (hist.world a) : Nat) : ℚ) ≤ ((etherBalance (hist.world b) : Nat) : ℚ) := by
    exact_mod_cast hbal
  linarith

/-- **The ghost invariant carried** across a transition that keeps the manager's words and adds only
fresh preimages (closed parsing). -/
theorem ghostInv_transport {hist : History} {p a b : hist.Place} {L : Finset Bytes}
    (hab : a ≤ b) (ha : GhostInv hist p L a) (hw : WordsEq (hist.world a) (hist.world b))
    (hf : FreshIn (seeded hist p L a) (seeded hist p L b) (hist.world a))
    (hc : ParseZero (seeded hist p L a) (hist.world a)) (hcode : ManagerCoded hist b) :
    GhostInv hist p L b := by
  obtain ⟨G, hrel⟩ := ha.ghost
  exact ⟨hcode, unattributedKept_words hab ha.kept hw, ha.origins.transport hab hw.1,
    extendGhost (seeded hist p L a) G, relOn_words hw (relOn_extend (seeded_mono L hab) hf hc hrel)⟩

/-! ## 5. Places outside every frame run -/

/-- A place **outside every frame**: kept, no visit, no frame open (tips, a transaction's
preparation and settlement sub-steps, withdrawals, a top-level run's first point and a root's
settled world). -/
def Outside (hist : History) (j : hist.Place) : Prop :=
  (hist.pt j).kept = true ∧ (hist.pt j).visit = none ∧ (hist.pt j).openFrames = []

/-- **Outside every frame the scan holds nothing**: no open entry and no just-closed entry. -/
theorem scan_outside {hist : History} {j : hist.Place} (h : Outside hist j) (tok : Address)
    (bal : World → Nat) (p : hist.Place) :
    (scan hist tok bal p j).stack = [] ∧ (scan hist tok bal p j).closed = [] := by
  obtain ⟨h1, -, -, h4⟩ := scan_frames manager tok bal p.val hist j
  refine ⟨?_, ?_⟩
  · have hs : (hist.pt j).openSites = [] := by
      unfold Point.openSites
      rw [h.2.1, Option.bind_none, h.2.2]
      rfl
    exact List.map_eq_nil_iff.mp (h1.trans hs)
  · rcases hc : (scan hist tok bal p j).closed with _ | ⟨e, es⟩
    · rfl
    · have he := h4 h.1 e (by unfold scan at hc; rw [hc]; exact List.mem_cons_self ..)
      rw [h.2.2] at he
      exact absurd he List.not_mem_nil

theorem effUnposted_outside {hist : History} {j : hist.Place} (h : Outside hist j) (tok : Address)
    (bal : World → Nat) (p : hist.Place) (c : Address) : effUnposted hist tok bal p j c = 0 := by
  obtain ⟨hs, hc⟩ := scan_outside h tok bal p
  unfold effUnposted counted
  rw [hs, hc]
  rfl

theorem inProgress_outside {hist : History} {j : hist.Place} (h : Outside hist j) (tok : Address)
    (bal : World → Nat) (p : hist.Place) : inProgress hist tok bal p j = 0 := by
  unfold inProgress
  rw [(scan_outside h tok bal p).1]
  rfl

/-- **The stack's lock facts outside every frame**: given the lock, they hold vacuously. -/
theorem stackLocks_outside {hist : History} {j : hist.Place} (h : Outside hist j) (tok : Address)
    (bal : World → Nat) (p : hist.Place) (hl : Locked (hist.world j)) : StackLocks hist tok bal p j where
  lockedPending := fun _ e he => by
    unfold counted at he
    rw [(scan_outside h tok bal p).1, (scan_outside h tok bal p).2] at he
    exact absurd he List.not_mem_nil
  belowLocked := fun i e hi => by
    rw [(scan_outside h tok bal p).1, List.getElem?_nil] at hi
    cases hi
  noFrameLocked := fun _ => hl
  outermostLocked := fun i e hi => by
    rw [(scan_outside h tok bal p).1, List.getElem?_nil] at hi
    cases hi

/-- Outside every frame the manager is locked (clause (iii)). -/
theorem locked_outside {hist : History} {tok : Address} {bal : World → Nat} {p j : hist.Place}
    (h : Outside hist j) (hl : StackLocks hist tok bal p j) : Locked (hist.world j) :=
  hl.noFrameLocked fun ctx hctx => by rw [h.2.2] at hctx; exact absurd hctx List.not_mem_nil

/-- **A transition between two places outside every frame, for a token** (rows 8 to 11 and the root
rollback, once the manager's words are known kept and the balance not lowered): the invariant at
`b` from the invariant at `a`. -/
theorem solvInvToken_outside {hist : History} {c : Token} {p q a b : hist.Place} {L : Finset Bytes}
    (hr : ManagerRooted hist p) (hpa : p ≤ a) (hab : a ≤ b) (hbq : b ≤ q) (hs : HashesApart hist p q L)
    (hc : ParseZero (seeded hist p L a) (hist.world a)) (ha : SolvInvToken hist c p L a)
    (hoa : Outside hist a) (hob : Outside hist b) (hw : WordsEq (hist.world a) (hist.world b))
    (hbal : c.balance (hist.world a) manager ≤ c.balance (hist.world b) manager)
    (hcode : ManagerCoded hist b) :
    SolvInvToken hist c p L b :=
  solvInvToken_transport hab ha hw (freshIn_seeded hr hpa hab hbq hs ha.kept) hc
    (stackLocks_outside hob _ _ p ((locked_words hw).mpr (locked_outside hoa ha.locks)))
    (by rw [effUnposted_outside hob, effUnposted_outside hoa])
    (by rw [inProgress_outside hob, inProgress_outside hoa]) hbal hcode

/-- **A transition between two places outside every frame, for ether.** -/
theorem solvInvEther_outside {hist : History} {p q a b : hist.Place} {L : Finset Bytes}
    (hr : ManagerRooted hist p) (hpa : p ≤ a) (hab : a ≤ b) (hbq : b ≤ q) (hs : HashesApart hist p q L)
    (hc : ParseZero (seeded hist p L a) (hist.world a)) (ha : SolvInvEther hist p L a)
    (hoa : Outside hist a) (hob : Outside hist b) (hw : WordsEq (hist.world a) (hist.world b))
    (hbal : etherBalance (hist.world a) ≤ etherBalance (hist.world b)) (hcode : ManagerCoded hist b) :
    SolvInvEther hist p L b := by
  have hfl : ∀ j, Outside hist j → etherInFlight hist j = 0 ∧ etherSlack hist j = 0 := fun j hj => by
    unfold etherInFlight etherSlack
    rw [hj.2.1]
    exact ⟨rfl, rfl⟩
  refine solvInvEther_transport hab ha hw (freshIn_seeded hr hpa hab hbq hs ha.kept) hc
    (stackLocks_outside hob _ _ p ((locked_words hw).mpr (locked_outside hoa ha.locks)))
    (by rw [effUnposted_outside hob, effUnposted_outside hoa]) ?_ hbal hcode
  rw [(hfl b hob).1, (hfl b hob).2, (hfl a hoa).1, (hfl a hoa).2]

/-- **A transition between two places outside every frame, for the ghost.** -/
theorem ghostInv_outside {hist : History} {p q a b : hist.Place} {L : Finset Bytes}
    (hr : ManagerRooted hist p) (hpa : p ≤ a) (hab : a ≤ b) (hbq : b ≤ q) (hs : HashesApart hist p q L)
    (hc : ParseZero (seeded hist p L a) (hist.world a)) (ha : GhostInv hist p L a)
    (hw : WordsEq (hist.world a) (hist.world b)) (hcode : ManagerCoded hist b) : GhostInv hist p L b :=
  ghostInv_transport hab ha hw (freshIn_seeded hr hpa hab hbq hs ha.kept) hc hcode

end Blanc.V4.Proof
