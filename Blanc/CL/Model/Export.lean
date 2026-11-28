import Blanc.CL.Model.ModifyWF
import Blanc.CL.Model.Controls

/-!
# The model's theorem, in the form the bytecode proof instantiates

`statements/paper/model-join.md` section 6: per pool, per side,

1. the potential is a nonnegative rational (`potential_nonneg`);
2. it is zero at the pool's initialisation (`initPool` leaves no live position);
3. each operation on the pool (`PoolOp.run`: a liquidity change, a donation, a swap, either fee
   setter) raises it, plus what it hands the protocol, by at most what it charges, and keeps the
   invariant `Inv` (`WellFormed` and valid fees);
4. the floored, wrapped claims the contract computes from storage that refines the pool, summed
   over any distinct positions, are at most it; a position without liquidity claims `0`;
5. the refinement itself (`Refines`) is the bytecode proof's to keep (stated in `State.lean`).

`model_export` bundles 1–4 (`ModelExport`). A swap's amount is an `int256` (`PoolOp.Valid`): the
manager decodes it so. Operations on the manager's ledger leave every pool unchanged (the entry
point tables of `c2-model.md`), so they need no law here.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath SwapMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

/-- The invariant the model keeps: the storage facts and valid fees. -/
def Inv (s : Pool K) : Prop := WellFormed s ∧ FeesValid s

/-- An operation on one pool. -/
inductive PoolOp (K : Type) where
  | modify (k : K) (d : Int)
  | donate (a0 a1 : Nat)
  | swap (q : SwapParams)
  | setProtocolFee (packed : Nat)
  | setLPFee (fee : Nat)

/-- A swap's amount is an `int256`. -/
def PoolOp.Valid : PoolOp K → Prop
  | .swap q => -2 ^ 255 ≤ q.amountSpecified ∧ q.amountSpecified < 2 ^ 255
  | _ => True

/-- The charge of an operation that moves no tokens. -/
def Charge.zero : Charge := ⟨0, 0, 0, 0⟩

/-- Running an operation: the pool after it and its charge, or a revert. -/
def PoolOp.run (s : Pool K) : PoolOp K → Option (Pool K × Charge)
  | .modify k d => modifyLiquidity s k d
  | .donate a0 a1 => Blanc.CL.Model.donate s a0 a1
  | .swap q => match Blanc.CL.Model.swap s q with
    | Outcome.ok o => some (o.pool, o.charge)
    | _ => none
  | .setProtocolFee p => (Blanc.CL.Model.setProtocolFee s p).map fun s' => (s', Charge.zero)
  | .setLPFee f => (Blanc.CL.Model.setLPFee s f).map fun s' => (s', Charge.zero)

theorem potential_nonneg {s : Pool K} (wf : WellFormed s) (i : Fin 2) : 0 ≤ s.potential i :=
  Finset.sum_nonneg (fun k hk => Pool.value_nonneg wf hk i)

theorem initPool_potential {keyFee : Nat} {sp : Int} {p : Nat} {s : Pool K}
    (h : initPool keyFee sp p = some s) (i : Fin 2) : s.potential i = 0 := by
  unfold initPool at h
  split at h
  · cases h
  dsimp only at h
  split at h
  · rw [Option.some.injEq] at h
    subst h
    exact Finset.sum_empty
  · cases h

theorem zero_law {s s' : Pool K} (e : s'.potential = s.potential) (i : Fin 2) :
    s'.potential i + (Charge.zero.protocol i : ℚ) ≤ s.potential i + (Charge.zero.amount i : ℚ) := by
  rw [e]
  unfold Charge.protocol Charge.amount Charge.zero
  split <;> simp only [Nat.cast_zero, Int.cast_zero, add_zero, le_refl]

/-- **Fact (i) for every operation on a pool, and the invariant kept.** -/
theorem poolOp_law {s s' : Pool K} {c : Charge} {op : PoolOp K} (I : Inv s) (hv : op.Valid)
    (h : op.run s = some (s', c)) :
    Inv s' ∧ ∀ i, s'.potential i + c.protocol i ≤ s.potential i + c.amount i := by
  obtain ⟨wf, fv⟩ := I
  cases op with
  | modify k d =>
    obtain ⟨wf', fv'⟩ := modifyLiquidity_wellFormed wf h
    exact ⟨⟨wf', fv' fv⟩, modifyLiquidity_law wf h⟩
  | donate a0 a1 =>
    obtain ⟨wf', fv'⟩ := donate_wellFormed wf h
    exact ⟨⟨wf', fv' fv⟩, donate_law wf h⟩
  | swap q =>
    change (match Blanc.CL.Model.swap s q with
      | Outcome.ok o => some (o.pool, o.charge)
      | _ => none) = some (s', c) at h
    split at h
    · rename_i o ho
      rw [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨wf', law⟩ := swapWith_law wf fv hv.1 hv.2 ho
      exact ⟨⟨wf', swapWith_feesValid fv ho⟩, law⟩
    · cases h
  | setProtocolFee p =>
    change (Blanc.CL.Model.setProtocolFee s p).map (fun s' => (s', Charge.zero)) = some (s', c) at h
    obtain ⟨s1, h1, he⟩ := Option.map_eq_some_iff.mp h
    rw [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨wf', fv'⟩ := setProtocolFee_wellFormed wf fv h1
    refine ⟨⟨wf', fv'⟩, zero_law ?_⟩
    unfold setProtocolFee at h1
    split at h1
    · rw [Option.some.injEq] at h1; subst h1; rfl
    · cases h1
  | setLPFee f =>
    change (Blanc.CL.Model.setLPFee s f).map (fun s' => (s', Charge.zero)) = some (s', c) at h
    obtain ⟨s1, h1, he⟩ := Option.map_eq_some_iff.mp h
    rw [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨wf', fv'⟩ := setLPFee_wellFormed wf fv h1
    refine ⟨⟨wf', fv'⟩, zero_law ?_⟩
    unfold setLPFee at h1
    split at h1
    · rw [Option.some.injEq] at h1; subst h1; rfl
    · cases h1

/-- **The model's export** (`model-join.md` section 6, items 1–4), per pool and per side. -/
structure ModelExport (K : Type) [PositionKey K] [DecidableEq K] : Prop where
  nonneg : ∀ (s : Pool K) (i : Fin 2), Inv s → 0 ≤ s.potential i
  start : ∀ (keyFee : Nat) (sp : Int) (p : Nat) (s : Pool K), initPool keyFee sp p = some s →
    Inv s ∧ ∀ i, s.potential i = 0
  law : ∀ (s s' : Pool K) (c : Charge) (op : PoolOp K), Inv s → op.Valid →
    op.run s = some (s', c) →
      Inv s' ∧ ∀ i, s'.potential i + c.protocol i ≤ s.potential i + c.amount i
  bridge : ∀ (st : Store K) (s : Pool K) (i : Fin 2) (keys : List K), Inv s → Refines st s →
    keys.Nodup → (((keys.map (st.claim i)).sum : Nat) : ℚ) ≤ s.potential i
  unseen : ∀ (st : Store K) (s : Pool K) (k : K) (i : Fin 2), Inv s → Refines st s →
    (s.pos k).liquidity = 0 → st.claim i k = 0

/-- **The model's theorem.** -/
theorem model_export : ModelExport K where
  nonneg := fun _ i I => potential_nonneg I.1 i
  start := fun _ _ _ _ h => ⟨initPool_wellFormed h, initPool_potential h⟩
  law := fun _ _ _ _ I hv h => poolOp_law I hv h
  bridge := fun _ _ i keys I R hd => claims_le_potential I.1 R i keys hd
  unseen := fun _ _ k i I R hL => claim_eq_zero I.1 R
    (fun hk => absurd ((I.1.live k).mp hk) (by omega)) i

end Blanc.CL.Model
