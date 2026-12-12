import Blanc.Uniswap.V4.Proof.ClaimTransferBook
import Blanc.Uniswap.V4.Proof.DeltaPosting

/-!
# Claim mint/burn book identity (`mint` and `burn`)

Shared accounting bridge for the two ERC-6909 claim supply-changing PoolManager selectors
(`mint(address,uint256,uint256)` and `burn(address,uint256,uint256)`):
- Transient delta updates `delta(caller, cur)` by `deltaWord` (`-amount` in `mint`, `+amount` in `burn`)
  via a checked signed `int256` addition, updating `NonzeroDeltaCount` accordingly.
- Persistent storage updates `claimBalance(cur, owner)` (and optionally typed permission slots in
  `burn`), preserving `(claimBalance cur owner : Int) + delta caller cur` and all other slots.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.V4 Blanc.Chain Blanc.Lift.UniswapV4.PoolManager

/-- Combined transient and persistent world effect of deployed ERC-6909 `mint` (`deltaWord = 0 - amount`)
or `burn` (`deltaWord = amount`). -/
structure ClaimMintBurnWorldEffect (T : List Bytes) (caller owner cur : Address) (deltaWord : U256)
    (w w' : World) : Prop where
  unlocked : tload manager w unlockedSlot ≠ 0
  ownerInner : claimInnerPre owner ∈ T
  ownerOuter : claimOuterPre owner cur ∈ T
  deltaHashed : deltaWord ≠ 0 → deltaPre caller cur ∈ T
  posting : DonateTStoreStep manager (deltaSlotU256 caller.toU256 cur.toU256) deltaWord w
    { w with transientStorage := w'.transientStorage }
  claimDeltaEq : (claimBalance w' cur owner : Int) + deltaWord.toInt = (claimBalance w cur owner : Int)
  otherPersistent : ∀ k < 2 ^ 256, k ≠ hashSlot (claimOuterPre owner cur) 0 →
    ¬ ClaimPermissionSlot T k → sload manager w' k = sload manager w k

private theorem claimOuterPre_shape (owner cur : Address) :
    claimOuterPre owner cur = mapPre cur.toU256.toBytes (hashSlot (claimInnerPre owner) 0) := by
  rw [← claimWordPre_currency]
  unfold claimWordPre
  rw [hashSlot_zero_eq_keccakN]

private theorem nonClaim_ne_claimOuter {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {owner cur : Address} (oi : claimInnerPre owner ∈ T) (oo : claimOuterPre owner cur ∈ T)
    {x : Bytes} (hx : x ∈ T) (j : Nat) (off : j < 8)
    (nc : (∃ key, x = poolPre key) ∨ (∃ c, x = feesPre c) ∨
      ∃ key lane, 4 ≤ lane ∧ lane ≤ 6 ∧ poolPre key ∈ T ∧ ∃ w, w.length = 32 ∧
        x = mapPre w ((poolBase key + lane) % 2 ^ 256)) :
    hashSlot x j ≠ hashSlot (claimOuterPre owner cur) 0 := by
  rw [← claimWordPre_currency] at oo ⊢
  exact nonClaim_ne_claimWord apart hx off oi oo nc

private theorem accounting_keep_nonClaim {T : List Bytes} {caller owner cur : Address}
    {deltaWord : U256} {w w' : World} (effect : ClaimMintBurnWorldEffect T caller owner cur deltaWord w w')
    (apart : PreApart (T ++ constantPres))
    {x : Bytes} (hx : x ∈ T) (rec : AccountingRecord T x) (j : Nat) (off : j < 8)
    (hnot : x ≠ claimOuterPre owner cur ∨ j ≠ 0) :
    sload manager w' (hashSlot x j) = sload manager w (hashSlot x j) := by
  have jlt : hashSlot x j < 2 ^ 256 := hashSlot_lt _ _
  have notPerm : ¬ ClaimPermissionSlot T (hashSlot x j) := by
    cases rec with
    | pool key => exact ClaimPermissionSlot.not_plain_mapping apart (U256.length_toBytes _) (by decide) hx off
    | tick key t seen =>
      exact ClaimPermissionSlot.not_pool_mapping apart seen (by decide) (by decide) (U256.length_toBytes _) hx off
    | bitmap key i seen =>
      exact ClaimPermissionSlot.not_pool_mapping apart seen (by decide) (by decide) (U256.length_toBytes _) hx off
    | position p seen =>
      exact ClaimPermissionSlot.not_pool_mapping apart seen (by decide) (by decide) (U256.length_toBytes _) hx off
    | fees c => exact ClaimPermissionSlot.not_plain_mapping apart (U256.length_toBytes _) (by decide) hx off
    | claim a c seen => exact ClaimPermissionSlot.not_claim apart seen hx off
  have neClaim : hashSlot x j ≠ hashSlot (claimOuterPre owner cur) 0 := by
    cases rec with
    | pool key => exact nonClaim_ne_claimOuter apart effect.ownerInner effect.ownerOuter hx j off (Or.inl ⟨key, rfl⟩)
    | tick key t seen =>
      exact nonClaim_ne_claimOuter apart effect.ownerInner effect.ownerOuter hx j off
        (Or.inr (Or.inr ⟨key, 4, by decide, by decide, seen, _, U256.length_toBytes _, rfl⟩))
    | bitmap key i seen =>
      exact nonClaim_ne_claimOuter apart effect.ownerInner effect.ownerOuter hx j off
        (Or.inr (Or.inr ⟨key, 5, by decide, by decide, seen, _, U256.length_toBytes _, rfl⟩))
    | position p seen =>
      exact nonClaim_ne_claimOuter apart effect.ownerInner effect.ownerOuter hx j off
        (Or.inr (Or.inr ⟨p.key, 6, by decide, by decide, seen, _, U256.length_toBytes _, rfl⟩))
    | fees c => exact nonClaim_ne_claimOuter apart effect.ownerInner effect.ownerOuter hx j off (Or.inr (Or.inl ⟨c, rfl⟩))
    | claim a c seen =>
      intro eq
      have same := apart.1 _ (List.mem_append_left _ hx) _ (List.mem_append_left _ effect.ownerOuter)
        _ (mem_slotOffsets off) _ (mem_slotOffsets (by decide)) eq
      have ha_outer : claimWordPre a c.toU256 ∈ T := by rw [claimWordPre_currency]; exact hx
      have ho_outer : claimWordPre owner cur.toU256 ∈ T := by
        rw [claimWordPre_currency]; exact effect.ownerOuter
      have hsame : hashSlot (claimWordPre a c.toU256) 0 = hashSlot (claimWordPre owner cur.toU256) 0 := by
        rw [claimWordPre_currency, claimWordPre_currency, same.1]
      have hc := claimWord_slot_eq apart seen effect.ownerInner ha_outer ho_outer hsame
      rcases hc with ⟨ha_eq, hc'⟩
      have ceq : c = cur := by
        have := congrArg U256.toAddress hc'
        rwa [toAddress_toU256, toAddress_toU256] at this
      subst ceq
      rcases hnot with hne | hne
      · exact hne (by rw [ha_eq])
      · exact hne same.2
  exact effect.otherPersistent _ jlt neClaim notPerm

/-- Persistent pool refinement across `ClaimMintBurnWorldEffect`. -/
private theorem ClaimMintBurnWorldEffect.rel {S new : List Bytes} {G : Ghost} {caller owner cur : Address}
    {deltaWord : U256} {w w' : World}
    (effect : ClaimMintBurnWorldEffect (S ++ new) caller owner cur deltaWord w w')
    (apart : PreApart (S ++ new ++ constantPres))
    (fresh : FreshZero S new w)
    (parse : ParseZero S (S ++ new) w)
    (related : RelOn S w G) :
    RelOn (S ++ new) w' (extendGhost S G) := by
  let T := S ++ new
  have hsub : ∀ x ∈ S, x ∈ T := fun x hx => List.mem_append_left _ hx
  have hf : FreshIn S T w := fun x hx notS => fresh x ((List.mem_append.mp hx).resolve_left notS) notS
  have related' : RelOn T w (extendGhost S G) := relOn_extend hsub hf parse related
  have hkeepPool : ∀ {x : Bytes} (hx : x ∈ T) (rec : AccountingRecord T x) (j : Nat) (off : j < 8),
      ((∃ key, x = poolPre key) ∨
        ∃ key lane, 4 ≤ lane ∧ lane ≤ 6 ∧ poolPre key ∈ T ∧ ∃ w0, w0.length = 32 ∧
          x = mapPre w0 ((poolBase key + lane) % 2 ^ 256)) →
      sload manager w' (hashSlot x j) = sload manager w (hashSlot x j) := by
    intro x hx rec j off nc
    have hnc : (∃ key, x = poolPre key) ∨ (∃ c, x = feesPre c) ∨
        ∃ key lane, 4 ≤ lane ∧ lane ≤ 6 ∧ poolPre key ∈ T ∧ ∃ w0, w0.length = 32 ∧
          x = mapPre w0 ((poolBase key + lane) % 2 ^ 256) := by
      rcases nc with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Or.inr h2)
    exact accounting_keep_nonClaim effect apart hx rec j off (Or.inl fun eq =>
      nonClaim_ne_claimOuter apart effect.ownerInner effect.ownerOuter hx 0 (by decide) hnc (by rw [eq]))
  have viewEq (key : PoolKey) (base : poolPre key ∈ T) : viewOn T w' key = viewOn T w key := by
    have slot0Eq : slot0 w' key = slot0 w key := hkeepPool base (.pool key) 0 (by decide) (Or.inl ⟨key, rfl⟩)
    have sqrtEq : sqrtPrice w' key = sqrtPrice w key := by unfold sqrtPrice; rw [slot0Eq]
    have tickEq : tick w' key = tick w key := by unfold tick; rw [slot0Eq]
    have protoEq : protocolFee w' key = protocolFee w key := by unfold protocolFee; rw [slot0Eq]
    have lpEq : lpFee w' key = lpFee w key := by unfold lpFee; rw [slot0Eq]
    have liqEq : liquidity w' key = liquidity w key := by
      unfold liquidity
      rw [poolBase_add key 3, hkeepPool base (.pool key) 3 (by decide) (Or.inl ⟨key, rfl⟩)]
    have growEq (i : Fin 2) : feeGrowthGlobal w' key i = feeGrowthGlobal w key i := by
      unfold feeGrowthGlobal
      rcases i with ⟨val, hi⟩
      match val with
      | 0 =>
        rw [Nat.add_zero, poolBase_add key 1, hkeepPool base (.pool key) 1 (by decide) (Or.inl ⟨key, rfl⟩)]
      | 1 =>
        rw [Nat.add_assoc, show 1 + 1 = 2 from rfl, poolBase_add key 2,
          hkeepPool base (.pool key) 2 (by decide) (Or.inl ⟨key, rfl⟩)]
      | _ + 2 => omega
    have bmpEq (i : Int) : (if bitmapPre key i ∈ T then bitmapWord w' key i else 0) =
        (if bitmapPre key i ∈ T then bitmapWord w key i else 0) := by
      split <;> rename_i hx
      · unfold bitmapWord
        exact hkeepPool hx (.bitmap key i base) 0 (by decide)
          (Or.inr ⟨key, 5, by decide, by decide, base, _, U256.length_toBytes _, rfl⟩)
      · rfl
    have tickInfoEq (t : Int) : (if tickPre key t ∈ T then tickInfo w' key t else ⟨0, 0, 0, 0⟩) =
        (if tickPre key t ∈ T then tickInfo w key t else ⟨0, 0, 0, 0⟩) := by
      split <;> rename_i hx
      · unfold tickInfo
        rw [hkeepPool hx (.tick key t base) 0 (by decide)
            (Or.inr ⟨key, 4, by decide, by decide, base, _, U256.length_toBytes _, rfl⟩),
          hkeepPool hx (.tick key t base) 1 (by decide)
            (Or.inr ⟨key, 4, by decide, by decide, base, _, U256.length_toBytes _, rfl⟩),
          hkeepPool hx (.tick key t base) 2 (by decide)
            (Or.inr ⟨key, 4, by decide, by decide, base, _, U256.length_toBytes _, rfl⟩)]
      · rfl
    unfold viewOn
    simp only [Blanc.CL.PoolView.mk.injEq, base, ↓reduceIte, sqrtEq, tickEq, protoEq, lpEq,
      liqEq, growEq, true_and]
    exact ⟨funext bmpEq, funext tickInfoEq⟩
  have storeEq (key : PoolKey) (base : poolPre key ∈ T) :
      poolStoreOn T w' key = poolStoreOn T w key := by
    unfold poolStoreOn
    simp only [Blanc.CL.Model.Store.mk.injEq, viewEq key base, true_and]
    funext k
    split <;> rename_i hx
    · unfold positionLiquidity positionLast
      simp only [Fin.val_zero, Fin.val_one, Nat.add_zero]
      rw [hkeepPool hx.1 (.position (posOf key k) base) 0 (by decide)
          (Or.inr ⟨key, 6, by decide, by decide, base, _, U256.length_toBytes _, rfl⟩),
        hkeepPool hx.1 (.position (posOf key k) base) 1 (by decide)
          (Or.inr ⟨key, 6, by decide, by decide, base, _, U256.length_toBytes _, rfl⟩),
        hkeepPool hx.1 (.position (posOf key k) base) 2 (by decide)
          (Or.inr ⟨key, 6, by decide, by decide, base, _, U256.length_toBytes _, rfl⟩)]
    · rfl
  intro key hk
  have base := (mem_poolKeysOf_iff.mp hk).2
  rw [storeEq key base, viewEq key base]
  exact related' key hk

/-- Currency book conservation across `ClaimMintBurnWorldEffect`. -/
private theorem ClaimMintBurnWorldEffect.book_eq {T : List Bytes} {G : Ghost} {caller owner cur : Address}
    {deltaWord : U256} {w w' : World}
    (effect : ClaimMintBurnWorldEffect T caller owner cur deltaWord w w')
    (apart : PreApart (T ++ constantPres)) (c : Address) :
    book T w' G c = book T w G c := by
  have hfees : (if feesPre c ∈ T then (protocolFeesAccrued w' c : ℚ) else 0) =
      (if feesPre c ∈ T then (protocolFeesAccrued w c : ℚ) else 0) := by
    split <;> rename_i hx
    · unfold protocolFeesAccrued
      rw [accounting_keep_nonClaim effect apart hx (.fees c) 0 (by decide) (Or.inl fun eq =>
        nonClaim_ne_claimOuter apart effect.ownerInner effect.ownerOuter hx 0 (by decide)
          (Or.inr (Or.inl ⟨c, rfl⟩)) (by rw [eq]))]
    · rfl
  have hclaimDiff :
      ((claimHoldersOf T).map fun h => if claimOuterPre h c ∈ T then (claimBalance w' c h : ℚ) else 0).sum -
        ((claimHoldersOf T).map fun h => if claimOuterPre h c ∈ T then (claimBalance w c h : ℚ) else 0).sum =
      if c = cur then (claimBalance w' cur owner : ℚ) - (claimBalance w cur owner : ℚ) else 0 := by
    have hother : ∀ h ∈ claimHoldersOf T, (h ≠ owner ∨ c ≠ cur) →
        (if claimOuterPre h c ∈ T then (claimBalance w' c h : ℚ) else 0) =
          (if claimOuterPre h c ∈ T then (claimBalance w c h : ℚ) else 0) := by
      intro h hh hne
      split <;> rename_i hx
      · unfold claimBalance
        have hnot : claimOuterPre h c ≠ claimOuterPre owner cur := by
          intro eq
          have same := apart.1 _ (List.mem_append_left _ hx) _ (List.mem_append_left _ effect.ownerOuter)
            0 (mem_slotOffsets (by decide)) 0 (mem_slotOffsets (by decide)) (by rw [eq])
          have ha_outer : claimWordPre h c.toU256 ∈ T := by rw [claimWordPre_currency]; exact hx
          have ho_outer : claimWordPre owner cur.toU256 ∈ T := by
            rw [claimWordPre_currency]; exact effect.ownerOuter
          have hsame : hashSlot (claimWordPre h c.toU256) 0 = hashSlot (claimWordPre owner cur.toU256) 0 := by
            rw [claimWordPre_currency, claimWordPre_currency, same.1]
          have hc := claimWord_slot_eq apart (mem_claimHoldersOf_iff.mp hh) effect.ownerInner
            ha_outer ho_outer hsame
          rcases hc with ⟨ha_eq, hc'⟩
          have ceq : c = cur := by
            have := congrArg U256.toAddress hc'
            rwa [toAddress_toU256, toAddress_toU256] at this
          rcases hne with hne | hne
          · exact hne ha_eq
          · exact hne ceq
        rw [accounting_keep_nonClaim effect apart hx (.claim h c (mem_claimHoldersOf_iff.mp hh))
          0 (by decide) (Or.inl hnot)]
      · rfl
    by_cases hc : c = cur
    · subst hc
      have hmem : owner ∈ claimHoldersOf T := mem_claimHoldersOf_iff.mpr effect.ownerInner
      have hnd : (claimHoldersOf T).Nodup := List.nodup_dedup _
      rw [← List.sum_toFinset _ hnd, ← List.sum_toFinset _ hnd,
        ← Finset.add_sum_erase _ _ (List.mem_toFinset.mpr hmem),
        ← Finset.add_sum_erase _ _ (List.mem_toFinset.mpr hmem)]
      have hrest :
          ((claimHoldersOf T).toFinset.erase owner).sum
            (fun h => if claimOuterPre h c ∈ T then (claimBalance w' c h : ℚ) else 0) =
          ((claimHoldersOf T).toFinset.erase owner).sum
            (fun h => if claimOuterPre h c ∈ T then (claimBalance w c h : ℚ) else 0) := by
        refine Finset.sum_congr rfl fun h hh => ?_
        rw [Finset.mem_erase, List.mem_toFinset] at hh
        exact hother h hh.2 (Or.inl hh.1)
      rw [hrest, ite_eq_left effect.ownerOuter, ite_eq_left effect.ownerOuter, ite_eq_left rfl]
      ring
    · rw [ite_eq_right hc]
      have hmap :
          (claimHoldersOf T).map (fun h => if claimOuterPre h c ∈ T then (claimBalance w' c h : ℚ) else 0) =
          (claimHoldersOf T).map (fun h => if claimOuterPre h c ∈ T then (claimBalance w c h : ℚ) else 0) :=
        List.map_congr_left fun h hh => hother h hh (Or.inr hc)
      rw [hmap, sub_self]
  have deltaSum := accountDelta_signed_sum apart effect.deltaHashed effect.posting c
  change ((deltaAccountsOf T c).map fun a => (delta w' a c : ℚ)).sum =
    _ + (if cur = c then (deltaWord.toInt : ℚ) else 0) at deltaSum
  have hbal : (claimBalance w' cur owner : ℚ) + (deltaWord.toInt : ℚ) =
      (claimBalance w cur owner : ℚ) := by exact_mod_cast effect.claimDeltaEq
  have hsub' : book T w' G c - book T w G c =
      (((claimHoldersOf T).map fun h => if claimOuterPre h c ∈ T then (claimBalance w' c h : ℚ) else 0).sum -
        ((claimHoldersOf T).map fun h => if claimOuterPre h c ∈ T then (claimBalance w c h : ℚ) else 0).sum) +
      (((deltaAccountsOf T c).map fun a => (delta w' a c : ℚ)).sum -
        ((deltaAccountsOf T c).map fun a => (delta w a c : ℚ)).sum) := by
    unfold book
    rw [hfees]
    ring
  have hdiff : book T w' G c - book T w G c = 0 := by
    rw [hsub', hclaimDiff, deltaSum]
    by_cases same : c = cur
    · rw [ite_eq_left same, ite_eq_left same.symm]; linarith
    · rw [ite_eq_right same, ite_eq_right (Ne.symm same)]; ring
  linarith

/-- **Shared mint/burn segment theorem.** -/
theorem ClaimMintBurnWorldEffect.segment {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {G : Ghost} {caller owner cur : Address} {deltaWord : U256}
    (effect : ClaimMintBurnWorldEffect (S ++ segPreN n m) caller owner cur deltaWord
      (nodeWorldN n) (nodeWorldN m))
    (start : startSpawnN prev = none) (finish : nodeSpawn m = none)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G' := by
  let T := S ++ segPreN n m
  let w := nodeWorldN n
  let w' := nodeWorldN m
  have hsub : ∀ x ∈ S, x ∈ T := fun x hx => List.mem_append_left _ hx
  have hf : FreshIn S T w := fun x hx notS => fresh x ((List.mem_append.mp hx).resolve_left notS) notS
  have bookAtStart : ∀ c, book T w (extendGhost S G) c = book S w G c :=
    fun c => book_extend G hsub hf parse c
  have rel' : RelOn T w' (extendGhost S G) := effect.rel apart fresh parse related
  refine ⟨extendGhost S G, rel', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    .single (fun _ _ => rfl) effect.deltaHashed effect.posting (fun _ _ => rfl)⟩
  · intro c
    have hpend0 : (pendingOf c F.start.context (nodeSpawn m) : ℚ) = 0 := by
      simp only [finish, pendingOf, Int.cast_zero]
    have hopen0 : (openedAllow c F.start.context (nodeSpawn m) : ℚ) = 0 := by
      simp only [finish, openedAllow, Nat.cast_zero]
    have hpendStart : (pendingOf c F.start.context (startSpawnN prev) : ℚ) = 0 := by
      simp only [start, pendingOf, Int.cast_zero]
    have hcreditNonneg : (0 : ℚ) ≤ creditStatic F prev n w w' c := by
      unfold creditStatic
      rw [start]
      dsimp only
      split
      · exact add_nonneg (Nat.cast_nonneg _) (by split <;> norm_num only)
      · exact add_nonneg (le_refl _) (by split <;> norm_num only)
    rw [hpend0, hopen0, hpendStart, add_zero, add_zero, add_zero, effect.book_eq apart c, bookAtStart c]
    linarith
  · intro c hc hsync
    left
    have hsc : syncedCurrency w' = syncedCurrency w := by
      unfold syncedCurrency syncedCurrencySlot
      exact congrArg wordAddr (deltaPosting_const_eq apart effect.deltaHashed effect.posting "Currency" (Or.inr (Or.inl rfl)))
    have hsr : syncedReserve w' = syncedReserve w := by
      unfold syncedReserve syncedReserveSlot
      exact deltaPosting_const_eq apart effect.deltaHashed effect.posting "ReservesOf" (Or.inr (Or.inr rfl))
    exact ⟨hsc ▸ hsync, hsr⟩
  · intro hlocked
    exact False.elim (effect.unlocked hlocked)
  · intro _ hlocked
    unfold Locked unlockedSlot at hlocked
    have e : tload manager w' (stringSlot "Unlocked") = tload manager w (stringSlot "Unlocked") :=
      deltaPosting_const_eq apart effect.deltaHashed effect.posting _ (Or.inl rfl)
    rw [e] at hlocked
    exact False.elim (effect.unlocked hlocked)
  · intro c hpend
    simp only [finish, pendingOf, ne_eq, not_true_eq_false] at hpend
  · rw [← nonzeroDeltas_extend hsub hf]
    have count := deltaPosting_count apart effect.deltaHashed effect.posting
    exact count
  · intro k hk hnot
    constructor
    · refine effect.otherPersistent k hk ?_ ?_
      · intro eq
        apply hnot
        exact Or.inr ⟨claimOuterPre owner cur, List.mem_append_left _ effect.ownerOuter, 0,
          mem_slotOffsets (by decide), eq⟩
      · intro hperm
        exact hnot hperm.attributed
    · exact deltaPosting_frame effect.deltaHashed effect.posting hk hnot
  · intro k hk hnso
    refine effect.otherPersistent k hk ?_ (fun hp => hnso hp.storeOrigin)
    intro hcl
    apply hnso
    refine Or.inr ⟨claimOuterPre owner cur, effect.ownerOuter, 0,
      by decide, hcl, ?_⟩
    rw [claimOuterPre_shape]
    exact .mapping cur.toU256 _ (.claim owner effect.ownerInner)
  · intro key base h
    have hx : poolPre key ∈ T := List.mem_append_left _ base
    have e := accounting_keep_nonClaim effect apart hx (.pool key) 0 (by decide) (Or.inl fun eq =>
      nonClaim_ne_claimOuter apart effect.ownerInner effect.ownerOuter hx 0 (by decide)
        (Or.inl ⟨key, rfl⟩) (by rw [eq]))
    unfold sqrtPrice slot0
    rw [show poolBase key = hashSlot (poolPre key) 0 from rfl, e]
    exact h

end Blanc.V4.Proof
