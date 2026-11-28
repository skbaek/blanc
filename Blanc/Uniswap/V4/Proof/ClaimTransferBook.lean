import Blanc.Uniswap.V4.Proof.ClaimPermissionSlot

/-! A checked claim transfer preserves the total masked liability of each currency. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

/-- An ERC-6909 balance mapping accepts the full ID word. -/
def claimWordPre (holder : Address) (id : U256) : Bytes :=
  mapPre id.toBytes (keccakN (claimInnerPre holder))

theorem claimWordPre_currency (holder currency : Address) :
    claimWordPre holder currency.toU256 = claimOuterPre holder currency := by
  unfold claimWordPre claimOuterPre currencyId wordOf
  rw [toU256_toNat]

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

end Blanc.V4.Proof
