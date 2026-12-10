import Blanc.Uniswap.V4.Proof.WithdrawalModifyGas

/-!
# Reading the manager's words through the worlds a `modifyLiquidity` walk names

The gas walk of the manager's `modifyLiquidity` (`Lift/UniswapV4/PoolManager/GasModify*`,
`ModifyLiquidity*`) names the worlds it passes by the writes that make them: `sstoreWorld`,
`tickFlagsWorld`, `positionCheckpointWorld`, `clearTickWorld`, `accountDeltaWorld`. This module
reads a storage word (`sget`) or a transient word (`tget`) of the frame's account back through
each: the word written, and every word the write leaves. The withdrawal's exactness proof
(`WithdrawalExact.lean`) composes them along the walk's lets.

Nothing here names a contract's layout or a hash: each lemma asks that the word read differ from
the words written, as an inequality of words.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager.GasModify

/-! ### One storage write -/

/-- The storage word just written is the word read. -/
theorem sget_sstoreWorld_self (W : World) (ctx : CallContext) (k v : U256) :
    sget (sstoreWorld W ctx.recipient k v) ctx k = v := by
  unfold sget sstoreWorld
  dsimp only
  rw [State.setStorageValue_get_self]
  exact Storage.get_set_self _ _ _

/-- A storage write leaves every other word of the account. -/
theorem sget_sstoreWorld_ne (W : World) (ctx : CallContext) {s k : U256} (h : s ≠ k) (v : U256) :
    sget (sstoreWorld W ctx.recipient k v) ctx s = sget W ctx s := by
  unfold sget sstoreWorld
  dsimp only
  rw [State.setStorageValue_get_self]
  exact Storage.get_set_ne _ (Ne.symm h) _

/-- A storage write leaves the transient words. -/
theorem tget_sstoreWorld (W : World) (a : Address) (ctx : CallContext) (k v s : U256) :
    tget (sstoreWorld W a k v) ctx s = tget W ctx s := rfl

/-- Adding to a word is injective in the amount added. -/
theorem word_add_left_cancel {x a b : U256} (h : x + a = x + b) : a = b := by
  apply U256.toNat_inj
  have h' := congrArg U256.toNat h
  rw [WordBits.toNat_add_lt, WordBits.toNat_add_lt] at h'
  have hx := U256.toNat_lt x
  have ha := U256.toNat_lt a
  have hb := U256.toNat_lt b
  omega

/-- A word is not the word a nonzero amount further on. -/
theorem word_ne_add (x : U256) {j : U256} (hj : j ≠ 0) : x ≠ x + j := by
  intro h
  have h0 : x + 0 = x + j := by rw [U256.add_zero]; exact h
  exact hj (word_add_left_cancel h0).symm

/-! ### The two fee-growth checkpoints -/

/-- The checkpoint write leaves every word but the record's second and third. -/
theorem sget_positionCheckpointWorld_ne (W : World) (ctx : CallContext) {s slot : U256}
    (h1 : s ≠ slot + 1) (h2 : s ≠ slot + 2) (in0 in1 : U256) :
    sget (positionCheckpointWorld W ctx.recipient slot in0 in1) ctx s = sget W ctx s := by
  unfold positionCheckpointWorld
  rw [sget_sstoreWorld_ne _ _ h2, sget_sstoreWorld_ne _ _ h1]

/-- The first checkpoint is the record's second word. -/
theorem sget_positionCheckpointWorld_one (W : World) (ctx : CallContext) (slot in0 in1 : U256) :
    sget (positionCheckpointWorld W ctx.recipient slot in0 in1) ctx (slot + 1) = in0 := by
  have hne : slot + 1 ≠ slot + 2 := fun h => absurd (word_add_left_cancel h) (by decide)
  unfold positionCheckpointWorld
  rw [sget_sstoreWorld_ne _ _ hne, sget_sstoreWorld_self]

/-- The second checkpoint is the record's third word. -/
theorem sget_positionCheckpointWorld_two (W : World) (ctx : CallContext) (slot in0 in1 : U256) :
    sget (positionCheckpointWorld W ctx.recipient slot in0 in1) ctx (slot + 2) = in1 := by
  unfold positionCheckpointWorld
  exact sget_sstoreWorld_self _ _ _ _

/-! ### A cleared tick record -/

/-- Clearing a tick record leaves every word but its three. -/
theorem sget_clearTickWorld_ne (W : World) (ctx : CallContext) {s key : U256}
    (h0 : s ≠ key) (h1 : s ≠ key + 1) (h2 : s ≠ key + 2) :
    sget (clearTickWorld W ctx.recipient key) ctx s = sget W ctx s := by
  unfold clearTickWorld
  rw [sget_sstoreWorld_ne _ _ h2, sget_sstoreWorld_ne _ _ h1, sget_sstoreWorld_ne _ _ h0]

/-- Clearing a tick record leaves each of its three words zero or as it was, and a word it leaves
as it was is none of the three. -/
theorem sget_clearTickWorld (W : World) (ctx : CallContext) (s key : U256) :
    sget (clearTickWorld W ctx.recipient key) ctx s =
      if s = key ∨ s = key + 1 ∨ s = key + 2 then 0 else sget W ctx s := by
  unfold clearTickWorld
  by_cases h2 : s = key + 2
  · rw [ite_eq_left (Or.inr (Or.inr h2)), h2]
    exact sget_sstoreWorld_self _ _ _ _
  · rw [sget_sstoreWorld_ne _ _ h2]
    by_cases h1 : s = key + 1
    · rw [ite_eq_left (Or.inr (Or.inl h1)), h1]
      exact sget_sstoreWorld_self _ _ _ _
    · rw [sget_sstoreWorld_ne _ _ h1]
      by_cases h0 : s = key
      · rw [ite_eq_left (Or.inl h0), h0]
        exact sget_sstoreWorld_self _ _ _ _
      · rw [sget_sstoreWorld_ne _ _ h0, ite_eq_right (fun h => h.elim h0 (fun h => h.elim h1 h2))]

/-! ### The posting of a currency delta -/

/-- A transient write leaves the accounts. -/
theorem tstoreWorld_state_of (W : World) (a : Address) (k v : U256) {σ : State}
    (h : W.state = σ) : (tstoreWorld W a k v).state = σ := h

/-- Posting a currency delta writes transient words only: the accounts are as they were. -/
theorem accountDeltaWorld_state_eq (W : World) (ctx : CallContext) (key signed : U256) :
    (accountDeltaWorld W ctx key signed).state = W.state := by
  have count : ∀ old sum : U256, (accountDeltaCountWorld W ctx key old sum).state = W.state := by
    intro old sum
    unfold accountDeltaCountWorld
    dsimp only
    by_cases h0 : sum = 0
    · rw [ite_eq_left h0]
      exact tstoreWorld_state_of _ _ _ _ (tstoreWorld_state_of _ _ _ _ rfl)
    · rw [ite_eq_right h0]
      by_cases h1 : old = 0
      · rw [ite_eq_left h1]
        exact tstoreWorld_state_of _ _ _ _ (tstoreWorld_state_of _ _ _ _ rfl)
      · rw [ite_eq_right h1]
        exact tstoreWorld_state_of _ _ _ _ rfl
  unfold accountDeltaWorld
  dsimp only
  by_cases h : signed = 0
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; exact count _ _

/-- Posting a currency delta leaves every storage word. -/
theorem sget_accountDeltaWorld (W : World) (ctx ctx' : CallContext) (key signed s : U256) :
    sget (accountDeltaWorld W ctx key signed) ctx' s = sget W ctx' s := by
  unfold sget
  rw [accountDeltaWorld_state_eq]

/-! ### The two ticks' updates and bitmap flips -/

/-- The tick updates of a liquidity change write storage only. -/
theorem tickFlagsWorld_transientStorage (W : World) (ctx : CallContext) :
    (tickFlagsWorld W ctx).transientStorage = W.transientStorage := by
  have hT : (worldTicks W ctx).transientStorage = W.transientStorage := by
    unfold worldTicks worldLower
    rfl
  have hF : ∀ (U : World) (b tick spacing : U256),
      (flipTickWorld U ctx b tick spacing).transientStorage = U.transientStorage := by
    intro U b tick spacing
    unfold flipTickWorld
    rfl
  unfold tickFlagsWorld
  dsimp only
  by_cases fu : U256.eqCheck (upperSame W ctx) 0 = 0
  · rw [ite_eq_left fu]
    by_cases fl : U256.eqCheck (lowerSame W ctx) 0 = 0
    · rw [ite_eq_left fl]; exact hT
    · rw [ite_eq_right fl]; exact (hF _ _ _ _).trans hT
  · rw [ite_eq_right fu]
    refine (hF _ _ _ _).trans ?_
    by_cases fl : U256.eqCheck (lowerSame W ctx) 0 = 0
    · rw [ite_eq_left fl]; exact hT
    · rw [ite_eq_right fl]; exact (hF _ _ _ _).trans hT

/-- **The tick updates of a liquidity change leave every word but the two ticks' first words and
the bitmap words they flip**: a word that is neither tick's first word, nor the bitmap word of a
tick whose flip flag is set, reads after the updates as before. -/
theorem sget_tickFlagsWorld_ne (W : World) (ctx : CallContext) {s : U256}
    (hl : s ≠ lowerSlot ctx) (hu : s ≠ upperSlot ctx)
    (hbl : U256.eqCheck (lowerSame W ctx) 0 ≠ 0 →
      s ≠ keccakTwoWords (PoolManager.flipWordPos (U256.signextend 2 (cw ctx 0xa4))
        (U256.signextend 2 (U256.signextend 2 (cw ctx 0x64)))) (poolSlot ctx + 5))
    (hbu : U256.eqCheck (upperSame W ctx) 0 ≠ 0 →
      s ≠ keccakTwoWords (PoolManager.flipWordPos (U256.signextend 2 (cw ctx 0xc4))
        (U256.signextend 2 (U256.signextend 2 (cw ctx 0x64)))) (poolSlot ctx + 5)) :
    sget (tickFlagsWorld W ctx) ctx s = sget W ctx s := by
  have hT : sget (worldTicks W ctx) ctx s = sget W ctx s := by
    unfold worldTicks worldLower
    rw [sget_sstoreWorld_ne _ _ hu, sget_sstoreWorld_ne _ _ hl]
  have hF : ∀ (U : World) (tick spacing : U256),
      s ≠ keccakTwoWords (PoolManager.flipWordPos tick spacing) (poolSlot ctx + 5) →
      sget (flipTickWorld U ctx (poolSlot ctx + 5) tick spacing) ctx s = sget U ctx s := by
    intro U tick spacing h
    unfold flipTickWorld
    exact sget_sstoreWorld_ne _ _ h _
  unfold tickFlagsWorld
  dsimp only
  by_cases fu : U256.eqCheck (upperSame W ctx) 0 = 0
  · rw [ite_eq_left fu]
    by_cases fl : U256.eqCheck (lowerSame W ctx) 0 = 0
    · rw [ite_eq_left fl]; exact hT
    · rw [ite_eq_right fl]; exact (hF _ _ _ (hbl fl)).trans hT
  · rw [ite_eq_right fu]
    refine (hF _ _ _ (hbu fu)).trans ?_
    by_cases fl : U256.eqCheck (lowerSame W ctx) 0 = 0
    · rw [ite_eq_left fl]; exact hT
    · rw [ite_eq_right fl]; exact (hF _ _ _ (hbl fl)).trans hT

/-! ### The conditional clears and the active-liquidity store -/

/-- A tick record cleared on a condition leaves every word but, when it clears, its three. -/
theorem sget_ite_clearTickWorld_ne (p : Prop) [Decidable p] (Q : World) (ctx : CallContext)
    {s key : U256} (h : ¬ p → s ≠ key ∧ s ≠ key + 1 ∧ s ≠ key + 2) :
    sget (if p then Q else clearTickWorld Q ctx.recipient key) ctx s = sget Q ctx s := by
  by_cases hp : p
  · rw [ite_eq_left hp]
  · rw [ite_eq_right hp]
    obtain ⟨h0, h1, h2⟩ := h hp
    exact sget_clearTickWorld_ne Q ctx h0 h1 h2

/-- A tick record cleared on a condition that fails has a zero first word. -/
theorem sget_ite_clearTickWorld_self (p : Prop) [Decidable p] (Q : World) (ctx : CallContext)
    (key : U256) (hp : ¬ p) :
    sget (if p then Q else clearTickWorld Q ctx.recipient key) ctx key = 0 := by
  rw [ite_eq_right hp, sget_clearTickWorld]
  exact ite_eq_left (Or.inl rfl)

/-- The pool's active-liquidity store, made only when the price is inside the range, leaves every
other word. -/
theorem sget_activeStore_ne (a b : Prop) [Decidable a] [Decidable b] (Q : World)
    (ctx : CallContext) {s key : U256} (hk : s ≠ key) (v : U256) :
    sget (if a then Q else if b then sstoreWorld Q ctx.recipient key v else Q) ctx s =
      sget Q ctx s := by
  by_cases ha : a
  · rw [ite_eq_left ha]
  · rw [ite_eq_right ha]
    by_cases hb : b
    · rw [ite_eq_left hb]; exact sget_sstoreWorld_ne Q ctx hk v
    · rw [ite_eq_right hb]

/-! ### Words kept apart, as a list -/

/-- Two entries of a duplicate-free list at different places differ. -/
theorem ne_of_nodup {l : List U256} (h : l.Nodup) (i j : Nat) {a b : U256}
    (hi : l[i]? = some a) (hj : l[j]? = some b) (hij : i ≠ j) : a ≠ b := by
  intro e
  obtain ⟨hi', ea⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj', eb⟩ := List.getElem?_eq_some_iff.mp hj
  exact hij ((h.getElem_inj_iff).mp (ea.trans (e.trans eb.symm)))

/-- An entry of a list differs from a word not in it. -/
theorem ne_of_not_mem {l : List U256} {b : U256} (h : b ∉ l) (i : Nat) {a : U256}
    (hi : l[i]? = some a) : a ≠ b := fun e => h (e ▸ List.mem_of_getElem? hi)

/-! ### The fee growth inside a range -/

/-- The fee growth inside a range is a function of four words: the pool's first word, its global
growth on the side, and the two ticks' outside growths on the side. -/
theorem insideWord_congr {W W' : World} {ctx : CallContext} {base lo up i : U256}
    (h0 : sget W' ctx base = sget W ctx base)
    (hl : sget W' ctx (PoolManager.tickSlot base lo + i) =
      sget W ctx (PoolManager.tickSlot base lo + i))
    (hu : sget W' ctx (PoolManager.tickSlot base up + i) =
      sget W ctx (PoolManager.tickSlot base up + i))
    (hg : sget W' ctx (base + i) = sget W ctx (base + i)) :
    PoolManager.insideWord W' ctx.recipient base lo up i =
      PoolManager.insideWord W ctx.recipient base lo up i := by
  change PoolManager.sget W' ctx.recipient base = PoolManager.sget W ctx.recipient base at h0
  change PoolManager.sget W' ctx.recipient _ = PoolManager.sget W ctx.recipient _ at hl hu hg
  unfold PoolManager.insideWord
  rw [h0, hl, hu, hg]

end Blanc.V4
