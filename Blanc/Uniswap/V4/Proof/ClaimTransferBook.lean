import Blanc.Chain.AddrWords
import Blanc.Uniswap.V4.Proof.ClaimPermissionSeparation
import Blanc.Uniswap.V4.Proof.SegmentPlainStorage

/-! A checked claim transfer preserves the total masked liability of each currency. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

/-- An ERC-6909 balance mapping accepts the full ID word. -/
def claimWordPre (holder : Address) (id : U256) : Bytes :=
  mapPre id.toBytes (keccakN (claimInnerPre holder))

theorem claimWordPre_currency (holder currency : Address) :
    claimWordPre holder currency.toU256 = claimOuterPre holder currency := by
  unfold claimWordPre claimOuterPre currencyId wordOf
  rw [← addressWord_toNat, toU256_toNat]

/-- The actual hash inputs and checked balance effect of a successful claim transfer. -/
structure ClaimTransferWorldEffect (T : List Bytes) (sender recipient : Address) (id : U256)
    (w w' : World) : Prop where
  senderInner : claimInnerPre sender ∈ T
  recipientInner : claimInnerPre recipient ∈ T
  senderOuter : claimWordPre sender id ∈ T
  recipientOuter : claimWordPre recipient id ∈ T
  combined :
    sload manager w' (hashSlot (claimWordPre sender id) 0) +
      sload manager w' (hashSlot (claimWordPre recipient id) 0) =
    sload manager w (hashSlot (claimWordPre sender id) 0) +
      sload manager w (hashSlot (claimWordPre recipient id) 0)
  other : ∀ k < 2 ^ 256, k ≠ hashSlot (claimWordPre sender id) 0 →
    k ≠ hashSlot (claimWordPre recipient id) 0 → ¬ ClaimPermissionSlot T k →
    sload manager w' k = sload manager w k
  transient : ∀ k, tload manager w' k = tload manager w k

private theorem offset_zero_mem : 0 ∈ slotOffsets :=
  List.mem_append_left _ (List.mem_range.mpr (by decide))

private theorem claim_keccak (h : Address) : hashSlot (claimInnerPre h) 0 = keccakN (claimInnerPre h) := by
  unfold hashSlot keccakN
  rw [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _)]

/-- Under finite separation a canonical balance read meets a written balance only at the
same full-word ID and holder. Both ancestor inputs must occur in the hash list. -/
theorem claimWord_slot_eq {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {a b : Address} {id id' : U256} (ai : claimInnerPre a ∈ T) (bi : claimInnerPre b ∈ T)
    (ao : claimWordPre a id ∈ T) (bo : claimWordPre b id' ∈ T)
    (eq : hashSlot (claimWordPre a id) 0 = hashSlot (claimWordPre b id') 0) : a = b ∧ id = id' := by
  have separated := apart.1 _ (List.mem_append_left _ ao) _ (List.mem_append_left _ bo)
    _ offset_zero_mem _ offset_zero_mem eq |>.1
  have idEq := congrArg (fun pre => wordAt pre 0) separated
  have baseEq := congrArg (fun pre => wordAt pre 1) separated
  simp only [claimWordPre, mapPre, wordAt_toBytes_append] at idEq
  have readBase (h : Address) (x : U256) : wordAt (claimWordPre h x) 1 = keccakN (claimInnerPre h) := by
    rw [claimWordPre, mapPre, wordAt_append_succ (U256.length_toBytes _), wordOf,
      ← List.append_nil ((keccakN (claimInnerPre h)).toU256.toBytes), wordAt_toBytes_append]
    exact U256.toNat_toU256_of_lt (U256.toNat_lt _)
  rw [readBase, readBase, ← claim_keccak, ← claim_keccak] at baseEq
  have inner := apart.1 _ (List.mem_append_left _ ai) _ (List.mem_append_left _ bi)
    _ offset_zero_mem _ offset_zero_mem baseEq |>.1
  have holder := congrArg (fun pre => wordAddr (wordAt pre 0)) inner
  simp only [claimInnerPre, mapPre, addrWord, wordAt_toBytes_append, wordAddr_toNat] at holder
  exact ⟨holder, U256.toNat_inj _ _ idEq⟩

private theorem sum_transfer {balances next : Address → ℚ} {holders : Finset Address}
    {a b : Address} (ha : a ∈ holders) (hb : b ∈ holders)
    (same : next a + next b = balances a + balances b)
    (other : ∀ h ∈ holders, h ≠ a → h ≠ b → next h = balances h) :
    (∑ h ∈ holders, next h) = ∑ h ∈ holders, balances h := by
  by_cases eq : a = b
  · subst b
    exact Finset.sum_congr rfl fun h hm =>
      if he : h = a then he ▸ (by linarith [same] : next a = balances a)
      else other h hm he he
  · have hb' : b ∈ holders.erase a := Finset.mem_erase.mpr ⟨Ne.symm eq, hb⟩
    have rest : (∑ h ∈ (holders.erase a).erase b, next h) =
        ∑ h ∈ (holders.erase a).erase b, balances h := by
      apply Finset.sum_congr rfl
      intro h hm
      obtain ⟨hneB, hm⟩ := Finset.mem_erase.mp hm
      obtain ⟨hneA, hm⟩ := Finset.mem_erase.mp hm
      exact other h hm hneA hneB
    rw [← Finset.sum_erase_add _ _ ha, ← Finset.sum_erase_add holders balances ha,
      ← Finset.sum_erase_add _ _ hb', ← Finset.sum_erase_add (holders.erase a) balances hb', rest]
    linarith only [same]

/-- All fully masked balance claims of a currency are conserved, including transfers whose ID
has no corresponding currency, self-transfers and zero amounts. -/
theorem ClaimTransferWorldEffect.claims_eq {T : List Bytes} {a b c : Address} {id : U256} {w w' : World}
    (effect : ClaimTransferWorldEffect T a b id w w') (apart : PreApart (T ++ constantPres))
    (permissions : ∀ h, claimInnerPre h ∈ T → claimOuterPre h c ∈ T →
      ¬ ClaimPermissionSlot T (hashSlot (claimOuterPre h c) 0)) :
    ((claimHoldersOf T).map fun h => if claimOuterPre h c ∈ T then (claimBalance w' c h : ℚ) else 0).sum =
    ((claimHoldersOf T).map fun h => if claimOuterPre h c ∈ T then (claimBalance w c h : ℚ) else 0).sum := by
  let amt (v : World) (h : Address) : ℚ := if claimOuterPre h c ∈ T then (claimBalance v c h : ℚ) else 0
  have nodup : (claimHoldersOf T).Nodup := List.nodup_dedup _
  change ((claimHoldersOf T).map (amt w')).sum = ((claimHoldersOf T).map (amt w)).sum
  rw [← List.sum_toFinset _ nodup, ← List.sum_toFinset _ nodup]
  have unchanged (h : Address) (hm : h ∈ (claimHoldersOf T).toFinset)
      (avoidA : h ≠ a ∨ c.toU256 ≠ id) (avoidB : h ≠ b ∨ c.toU256 ≠ id) : amt w' h = amt w h := by
    have hi := mem_claimHoldersOf_iff.mp (List.mem_toFinset.mp hm)
    unfold amt
    by_cases ho : claimOuterPre h c ∈ T
    · rw [ite_eq_left ho, ite_eq_left ho, claimBalance, claimBalance]
      apply congrArg (fun x : Nat => (x : ℚ))
      apply effect.other _ (Nat.mod_lt _ (Nat.two_pow_pos 256)) _ _ (permissions h hi ho)
      · rw [← claimWordPre_currency]
        intro eq
        have aligned := claimWord_slot_eq apart hi effect.senderInner (by rwa [claimWordPre_currency])
          effect.senderOuter eq
        exact avoidA.elim (fun hn => hn aligned.1) (fun hn => hn aligned.2)
      · rw [← claimWordPre_currency]
        intro eq
        have aligned := claimWord_slot_eq apart hi effect.recipientInner (by rwa [claimWordPre_currency])
          effect.recipientOuter eq
        exact avoidB.elim (fun hn => hn aligned.1) (fun hn => hn aligned.2)
    · rw [ite_eq_right ho, ite_eq_right ho]
  by_cases same : c.toU256 = id
  · subst id
    have ao := effect.senderOuter
    have bo := effect.recipientOuter
    rw [claimWordPre_currency] at ao bo
    apply sum_transfer (a := a) (b := b)
      (List.mem_toFinset.mpr (mem_claimHoldersOf_iff.mpr effect.senderInner))
      (List.mem_toFinset.mpr (mem_claimHoldersOf_iff.mpr effect.recipientInner))
    · unfold claimBalance
      rw [ite_eq_left ao, ite_eq_left ao, ite_eq_left bo, ite_eq_left bo, ← claimWordPre_currency, ← claimWordPre_currency]
      exact_mod_cast effect.combined
    · intro h hm na nb
      exact unchanged h hm (.inl na) (.inl nb)
  · exact Finset.sum_congr rfl fun h hm => unchanged h hm (.inr same) (.inr same)

/-- A full-word claim balance slot is disjoint from every operator and allowance permission slot. -/
theorem ClaimPermissionSlot.not_claimWord {S : List Bytes} (apart : PreApart (S ++ constantPres))
    {h : Address} {id : U256} (holder : claimInnerPre h ∈ S) (record : claimWordPre h id ∈ S)
    {j : Nat} (offset : j < 8) : ¬ ClaimPermissionSlot S (hashSlot (claimWordPre h id) j) := by
  intro slot
  have zeroMem : 0 ∈ slotOffsets := mem_slotOffsets (by decide)
  have jMem : j ∈ slotOffsets := mem_slotOffsets offset
  have wordShape : claimWordPre h id = mapPre id.toBytes (hashSlot (claimInnerPre h) 0) := by
    rw [claimWordPre, hashSlot_zero_eq_keccakN]
  generalize eq : hashSlot (claimWordPre h id) j = k at slot
  cases slot with
  | operator owner index ho hx =>
    have same := (apart.1 _ (List.mem_append_left _ hx) _ (List.mem_append_left _ record)
      0 zeroMem j jMem eq.symm).1
    rw [wordShape] at same
    have baseEq := mapPre_base_eq (U256.length_toBytes _) (U256.length_toBytes _)
      (hashSlot_lt _ _) (hashSlot_lt _ _) same
    have innerEq := (apart.1 _ (List.mem_append_left _ ho) _ (List.mem_append_left _ holder)
      0 zeroMem 0 zeroMem baseEq).1
    have bad := mapPre_base_eq (U256.length_toBytes _) (U256.length_toBytes _)
      (by omega) (by omega) innerEq
    omega
  | allowance owner spender index ho hs hx =>
    have same := (apart.1 _ (List.mem_append_left _ hx) _ (List.mem_append_left _ record)
      0 zeroMem j jMem eq.symm).1
    rw [wordShape] at same
    have baseEq := mapPre_base_eq (U256.length_toBytes _) (U256.length_toBytes _)
      (hashSlot_lt _ _) (hashSlot_lt _ _) same
    have innerEq := (apart.1 _ (List.mem_append_left _ hs) _ (List.mem_append_left _ holder)
      0 zeroMem 0 zeroMem baseEq).1
    have bad := mapPre_base_eq (U256.length_toBytes _) (U256.length_toBytes _)
      (hashSlot_lt _ _) (by omega) innerEq
    exact apart.2 _ (List.mem_append_left _ ho) 0 zeroMem 4 (by decide) bad

theorem nonClaim_ne_claimWord {T : List Bytes} (apart : PreApart (T ++ constantPres))
    {x : Bytes} (seen : x ∈ T) {j : Nat} (offset : j < 8) {h : Address} {id : U256}
    (hi : claimInnerPre h ∈ T) (ho : claimWordPre h id ∈ T)
    (shape : (∃ key, x = poolPre key) ∨ (∃ c, x = feesPre c) ∨
      (∃ key lane, 4 ≤ lane ∧ lane ≤ 6 ∧ poolPre key ∈ T ∧ ∃ idx : Bytes,
        idx.length = 32 ∧ x = mapPre idx ((poolBase key + lane) % 2 ^ 256))) :
    hashSlot x j ≠ hashSlot (claimWordPre h id) 0 := by
  intro eq
  have zeroMem : 0 ∈ slotOffsets := mem_slotOffsets (by decide)
  have jMem : j ∈ slotOffsets := mem_slotOffsets offset
  have same := (apart.1 _ (List.mem_append_left _ seen) _ (List.mem_append_left _ ho)
    j jMem 0 zeroMem eq).1
  have wordShape : claimWordPre h id = mapPre id.toBytes (hashSlot (claimInnerPre h) 0) := by
    rw [claimWordPre, hashSlot_zero_eq_keccakN]
  rw [wordShape] at same
  rcases shape with ⟨key, rfl⟩ | ⟨c, rfl⟩ | ⟨key, lane, hlo, hhi, base, idx, width, rfl⟩
  · have bad := mapPre_base_eq (U256.length_toBytes _) (U256.length_toBytes _)
      (by omega) (hashSlot_lt _ _) same
    exact apart.2 _ (List.mem_append_left _ hi) 0 zeroMem 6 (by decide) bad.symm
  · have bad := mapPre_base_eq (U256.length_toBytes _) (U256.length_toBytes _)
      (by omega) (hashSlot_lt _ _) same
    exact apart.2 _ (List.mem_append_left _ hi) 0 zeroMem 1 (by decide) bad.symm
  · rw [poolBase_add] at same
    have baseEq := mapPre_base_eq width (U256.length_toBytes _)
      (hashSlot_lt _ _) (hashSlot_lt _ _) same
    have laneEq := (apart.1 _ (List.mem_append_left _ base) _ (List.mem_append_left _ hi)
      lane (mem_slotOffsets (by omega)) 0 zeroMem baseEq).2
    omega

private theorem ClaimTransferWorldEffect.slot_origin {T : List Bytes} {a : Address} {id : U256}
    (ai : claimInnerPre a ∈ T) (ao : claimWordPre a id ∈ T) :
    StoreOrigin T (hashSlot (claimWordPre a id) 0) := by
  have wordShape : claimWordPre a id = mapPre id.toBytes (hashSlot (claimInnerPre a) 0) := by
    rw [claimWordPre, hashSlot_zero_eq_keccakN]
  refine Or.inr ⟨claimWordPre a id, ao, 0, by decide, rfl, ?_⟩
  rw [wordShape]
  exact .mapping id _ (.claim a ai)

private theorem ClaimTransferWorldEffect.slot_attributed {T : List Bytes} {a : Address} {id : U256}
    (ao : claimWordPre a id ∈ T) :
    Attributed (T ++ constantPres) (hashSlot (claimWordPre a id) 0) :=
  Or.inr ⟨claimWordPre a id, List.mem_append_left _ ao, 0, mem_slotOffsets (by decide), rfl⟩

/-- A checked claim transfer preserves the pool ghost relation, currency books, transient state,
and typed storage provenance for its entire segment. -/
theorem ClaimTransferWorldEffect.segment {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {G : Ghost} {sender recipient : Address} {id : U256}
    (effect : ClaimTransferWorldEffect (S ++ segPreN n m) sender recipient id
      (nodeWorldN n) (nodeWorldN m))
    (start : startSpawnN prev = none) (finish : nodeSpawn m = none)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  let T := S ++ segPreN n m
  let w := nodeWorldN n
  let w' := nodeWorldN m
  have keepPlain {x : Bytes} (seen : x ∈ T) (j : Nat) (offset : j < 8)
      (shape : (∃ key, x = poolPre key) ∨ (∃ c, x = feesPre c)) :
      sload manager w' (hashSlot x j) = sload manager w (hashSlot x j) := by
    apply effect.other _ (hashSlot_lt _ _)
    · exact nonClaim_ne_claimWord apart seen offset effect.senderInner effect.senderOuter
        (shape.elim Or.inl (Or.inr ∘ Or.inl))
    · exact nonClaim_ne_claimWord apart seen offset effect.recipientInner effect.recipientOuter
        (shape.elim Or.inl (Or.inr ∘ Or.inl))
    · rcases shape with ⟨key, rfl⟩ | ⟨c, rfl⟩
      · exact ClaimPermissionSlot.not_plain_mapping apart (U256.length_toBytes _) (by decide : 6 < plainSlots) seen offset
      · exact ClaimPermissionSlot.not_plain_mapping apart (U256.length_toBytes _) (by decide : 1 < plainSlots) seen offset
  have keepLane {x : Bytes} (seen : x ∈ T) (j : Nat) (offset : j < 8)
      (key : PoolKey) (lane : Nat) (hlo : 0 < lane) (hlo4 : 4 ≤ lane) (hhi : lane ≤ 6)
      (base : poolPre key ∈ T) (idx : Bytes) (width : idx.length = 32)
      (hx : x = mapPre idx ((poolBase key + lane) % 2 ^ 256)) :
      sload manager w' (hashSlot x j) = sload manager w (hashSlot x j) := by
    apply effect.other _ (hashSlot_lt _ _)
    · exact nonClaim_ne_claimWord apart seen offset effect.senderInner effect.senderOuter
        (Or.inr (Or.inr ⟨key, lane, hlo4, hhi, base, idx, width, hx⟩))
    · exact nonClaim_ne_claimWord apart seen offset effect.recipientInner effect.recipientOuter
        (Or.inr (Or.inr ⟨key, lane, hlo4, hhi, base, idx, width, hx⟩))
    · rw [hx] at seen ⊢
      exact ClaimPermissionSlot.not_pool_mapping apart base hlo (by omega) width seen offset
  have viewEq (key : PoolKey) (base : poolPre key ∈ T) : viewOn T w' key = viewOn T w key := by
    have slot : slot0 w' key = slot0 w key := keepPlain base 0 (by decide) (Or.inl ⟨key, rfl⟩)
    have liquid : liquidity w' key = liquidity w key := by
      unfold liquidity
      rw [poolBase_add]
      exact congrArg (fun x => bits x 0 128) (keepPlain base 3 (by decide) (Or.inl ⟨key, rfl⟩))
    have growth (i : Fin 2) : feeGrowthGlobal w' key i = feeGrowthGlobal w key i := by
      unfold feeGrowthGlobal
      rw [Nat.add_assoc, poolBase_add]
      exact keepPlain base (1 + i.val) (by omega) (Or.inl ⟨key, rfl⟩)
    have bmp (i : Int) : (if bitmapPre key i ∈ T then bitmapWord w' key i else 0) =
        (if bitmapPre key i ∈ T then bitmapWord w key i else 0) := by
      split <;> rename_i hx
      · exact keepLane hx 0 (by decide) key 5 (by decide) (by decide) (by decide) base _ (U256.length_toBytes _) rfl
      · rfl
    have tcks (t : Int) : (if tickPre key t ∈ T then tickInfo w' key t else ⟨0, 0, 0, 0⟩) =
        (if tickPre key t ∈ T then tickInfo w key t else ⟨0, 0, 0, 0⟩) := by
      split <;> rename_i hx
      · unfold tickInfo
        rw [keepLane hx 0 (by decide) key 4 (by decide) (by decide) (by decide) base _ (U256.length_toBytes _) rfl,
          keepLane hx 1 (by decide) key 4 (by decide) (by decide) (by decide) base _ (U256.length_toBytes _) rfl,
          keepLane hx 2 (by decide) key 4 (by decide) (by decide) (by decide) base _ (U256.length_toBytes _) rfl]
      · rfl
    unfold viewOn
    simp only [Blanc.CL.PoolView.mk.injEq, base, ↓reduceIte, sqrtPrice, tick, lpFee, protocolFee,
      slot, liquid, growth, true_and]
    exact ⟨funext bmp, funext tcks⟩
  have storeEq (key : PoolKey) (base : poolPre key ∈ T) : poolStoreOn T w' key = poolStoreOn T w key := by
    unfold poolStoreOn
    rw [viewEq key base]
    apply congrArg (Blanc.CL.Model.Store.mk _)
    funext k
    split <;> rename_i hx
    · unfold positionLast positionLiquidity
      rw [keepLane hx.1 0 (by decide) key 6 (by decide) (by decide) (by decide) base _ (U256.length_toBytes _) rfl,
        keepLane hx.1 (1 + (0 : Fin 2).val) (by decide) key 6 (by decide) (by decide) (by decide) base _ (U256.length_toBytes _) rfl,
        keepLane hx.1 (1 + (1 : Fin 2).val) (by decide) key 6 (by decide) (by decide) (by decide) base _ (U256.length_toBytes _) rfl]
    · rfl
  obtain ⟨rel, book0⟩ := extend_segment_book_of_words fresh parse related (WordsEq.refl _)
  have rel' : RelOn T w' (extendGhost S G) := by
    intro key hk
    have base := (mem_poolKeysOf_iff.mp hk).2
    rw [storeEq key base, viewEq key base]
    exact rel key hk
  have bookEq (c : Address) : book T w' (extendGhost S G) c = book T w (extendGhost S G) c := by
    have fees : (if feesPre c ∈ T then (protocolFeesAccrued w' c : ℚ) else 0) =
        (if feesPre c ∈ T then (protocolFeesAccrued w c : ℚ) else 0) := by
      split <;> rename_i hx
      · rw [protocolFeesAccrued, protocolFeesAccrued, keepPlain hx 0 (by decide) (Or.inr ⟨c, rfl⟩)]
      · rfl
    have claims := effect.claims_eq (c := c) apart fun h hi ho =>
      ClaimPermissionSlot.not_claim apart hi ho (by decide)
    have hd (a : Address) : delta w' a c = delta w a c := by
      unfold delta
      rw [effect.transient]
    unfold book
    rw [claims, fees, List.map_congr_left fun a _ => congrArg (fun x : Int => (x : ℚ)) (hd a)]
  apply quiet_segment_of_book effect.transient
  · intro k hk outside
    exact effect.other k hk
      (fun eq => outside (eq ▸ ClaimTransferWorldEffect.slot_attributed effect.senderOuter))
      (fun eq => outside (eq ▸ ClaimTransferWorldEffect.slot_attributed effect.recipientOuter))
      (fun perm => outside perm.attributed)
  · intro k hk outside
    exact effect.other k hk
      (fun eq => outside (eq ▸ ClaimTransferWorldEffect.slot_origin effect.senderInner effect.senderOuter))
      (fun eq => outside (eq ▸ ClaimTransferWorldEffect.slot_origin effect.recipientInner effect.recipientOuter))
      (fun perm => outside perm.storeOrigin)
  · intro key base h
    have slot : slot0 w' key = slot0 w key :=
      keepPlain (List.mem_append_left _ base) 0 (by decide) (Or.inl ⟨key, rfl⟩)
    change bits (slot0 w' key) 0 160 ≠ 0
    rw [slot]
    exact h
  · exact rel'
  · intro c
    exact (bookEq c).trans (book0 c)
  · intro c; rw [start]; exact le_refl (0 : Int)
  · intro c; rw [finish]; rfl
  · intro c; rw [finish]; rfl
  · exact fresh

end Blanc.V4.Proof
