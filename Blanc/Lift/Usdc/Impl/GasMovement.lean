import Blanc.Lift.Usdc.Impl.GasMoveCredit

/-! # From the V2.2 transfer's internal entry back to its ABI wrapper -/

namespace Blanc.Lift.Usdc.Impl.Payment

open Jaune Blanc.Lift

variable {ctx : CallContext} {W : World} {x : U256} {y : Address} {P : Frame.Running → Prop}

/-- A warm destination may be set from zero; otherwise the warm reset price bounds the write. -/
def destinationCharge (ctx : CallContext) (W : World) (y : Address) : Nat :=
  if balanceWord ctx W y = 0 then 20000 else 2900

/-- The two wrapper stretches cost at most 7025, including the cold reads;
the movement costs 6338 plus the destination write. -/
theorem budget_covers (ctx : CallContext) (W : World) (y : Address) :
    7025 + 6338 + destinationCharge ctx W y ≤ budget ctx W y := by
  by_cases clear : balanceWord ctx W y = 0
  · simp only [destinationCharge, budget, ite_eq_left clear]
    decide
  · simp only [destinationCharge, budget, ite_eq_right clear]
    decide

private theorem creditWord_afterDebit (R : Request ctx W y x) :
    balanceWord ctx (sstoreWorld W ctx.recipient (balanceKey ctx.caller)
      (balanceWord ctx W ctx.caller - x)) y = balanceWord ctx W y := by
  unfold balanceWord word sstoreWorld
  dsimp only
  rw [State.setStorageValue_get_self]
  exact Storage.get_set_ne _ R.distinct _

private theorem creditWord_written (Wd : World) (v : U256) :
    balanceWord ctx (sstoreWorld Wd ctx.recipient (balanceKey y) v) y = v := by
  unfold balanceWord word sstoreWorld
  dsimp only
  rw [State.setStorageValue_get_self]
  exact Storage.get_set_self _ _ _

/-- Execute the ordered debit and credit in the same frame. Its two warmed slots avoid
repeated cold charges throughout the internal calls and stores. -/
theorem move {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    (R : Request ctx W y x)
    (h : Sh W s (x :: y.toU256 :: ctx.caller.toU256 :: 0x30fe :: S) m G c)
    (size : m.size = 96) (free : m.wordAt 64 = 128) (room : S.length < 960)
    (sourceHot : (ctx.recipient, balanceKey ctx.caller) ∈ s.accessedStorageKeys)
    (targetHot : (ctx.recipient, balanceKey y) ∈ s.accessedStorageKeys)
    (gas : c + 6338 + destinationCharge ctx W y ≤ G)
    (k : ∀ t m' W' G', G ≤ G' → m'.size = 160 → m'.wordAt 64 = 128 →
      Sh W' t S m' G' (c + 6338 + destinationCharge ctx W y) →
      W'.transientStorage = W.transientStorage →
      (balanceWord ctx W' y).toNat = (balanceWord ctx W y).toNat + x.toNat →
      Reach ⟨0x30fe, ctx, t⟩ P) : Reach ⟨0x3f98, ctx, s⟩ P := by
  let Wd := sstoreWorld W ctx.recipient (balanceKey ctx.caller) (balanceWord ctx W ctx.caller - x)
  refine Sh.warm (pc' := 0x40e8) (R := fun t => ∃ m' G', G ≤ G' ∧ m'.size = 96 ∧
    m'.wordAt 64 = m.wordAt 64 ∧
    Sh Wd t (x :: y.toU256 :: ctx.caller.toU256 :: 0x30fe :: S) m' G' (c + 3829))
    targetHot (fun back => moveDebit R.runtime R.fork R.nonstatic h R.sender R.receiver
      size room R.sourceBound R.fits sourceHot (by omega) fun t m' G' lo size' free' h =>
      back t ⟨m', G', lo, size', free', h⟩) ?_
  rintro t ⟨md, Gd, lo, sizeD, freeD, h⟩ hot
  have targetEq : balanceWord ctx Wd y = balanceWord ctx W y := creditWord_afterDebit R
  have fits : (balanceWord ctx Wd y).toNat + x.toNat < 2 ^ 255 := by
    rw [targetEq]
    exact R.creditBound
  have price : destinationCharge ctx W y = 20000 ∨ destinationCharge ctx W y = 2900 ∧
      ¬ (balanceWord ctx Wd y = 0 ∧ x + balanceWord ctx Wd y ≠ 0) := by
    rw [targetEq]
    unfold destinationCharge
    split
    · exact Or.inl rfl
    · rename_i nonzero
      exact Or.inr ⟨rfl, fun p => nonzero p.1⟩
  refine moveCredit R.runtime R.fork R.nonstatic h sizeD room fits hot price (by omega)
    fun t mc Gc lo' sizeC freeC h => ?_
  refine moveReturn R.runtime R.nonstatic h sizeC (freeC.trans (freeD.trans free)) room (by omega)
    fun t m' size' free' h => ?_
  have spent :
      c + 3829 + 659 + destinationCharge ctx W y + 1850 = c + 6338 + destinationCharge ctx W y := by omega
  rw [spent] at h
  refine k t m' _ Gc (lo.trans lo') size' free' h rfl ?_
  have fitsWord : x.toNat + (balanceWord ctx W y).toNat < 2 ^ 256 := by
    have := R.creditBound
    omega
  rw [creditWord_written, targetEq, U256.toNat_add_eq_of_add_no_overflow _ _ fitsWord]
  omega

end Blanc.Lift.Usdc.Impl.Payment
