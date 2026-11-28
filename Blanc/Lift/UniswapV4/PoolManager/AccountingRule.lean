import Blanc.Uniswap.V4.Solvency
import Blanc.CL.Model.ModifyLiquidityLaw
import Blanc.CL.Model.Bridge
import Blanc.Lift.CallBoundary

/-!
# Slice-level accounting rule and child-boundary invariant (Unit 3 Slice 2)

Abstracts the currency `tok` accounting ledger (`SliceLedger`) from `statements/paper/accounting.md`
over Jaune's `World` and a token `tk : Token` (its address and balance layout), proving:

1. `ChildAccountingRule` / `child_boundary_preserves_inv`: composition with an arbitrary child
   call (both committing children via `resume_success` and rolling-back children via `resume_failed`),
   preserving unposted after-hook amounts `U` and both invariants **I1** (backing) and **I2**
   (reserve).
2. Operation rules: `sync_preserves_inv` and `settle_preserves_inv` (carrying arbitrary open
   transfer allowances `T ≥ 0` per Appendix J1), `take_call_preserves_inv`,
   `transfer_fall_preserves_inv`, `transfer_return_preserves_inv`.
3. `afterAdd_hook_boundary_preserves_inv`: suspends `-c_mod.amount i` into `U` using
   `Blanc.CL.Model.modifyLiquidity_law`, crosses an arbitrary committing/reverting child, and posts
   `hookDelta + callerDelta = -c_mod.amount i` after resumption.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Chain Blanc.V4 Blanc.CL.Model

/-- The currency `tok` accounting ledger at a slice boundary (`statements/paper/accounting.md` §1,
§3). `O` carries obligations (rational pool potential plus claims and accrued fees), `D` the posted
deltas, `U` the unposted amounts suspended at active after-hooks, and `allow` the active manager
transfers in progress (`path, remaining allowance`). -/
structure SliceLedger where
  O : ℚ
  D : Int
  U : Int
  allow : List (List Nat × Nat)

namespace SliceLedger

/-- Remaining allowance summed over all manager transfers currently in progress (`T`). -/
def T (L : SliceLedger) : Nat :=
  (L.allow.map Prod.snd).sum

/-- Total ledger obligations `O + D + U + T` in `ℚ`. -/
def sum (L : SliceLedger) : ℚ :=
  L.O + (L.D : ℚ) + (L.U : ℚ) + (L.T : ℚ)

/-- **Accounting invariants I1 & I2** for token `tk` in world `w`:
- **I1 (`backed`)**: `O + D + U + T ≤ tk.balance w manager`.
- **I2 (`reserve`)**: while `tk.addr` is synced, `O + D + U + T ≤ syncedReserve w`. -/
structure Inv (tk : Token) (w : World) (L : SliceLedger) : Prop where
  backed : L.sum ≤ (tk.balance w manager : ℚ)
  reserve : syncedCurrency w = tk.addr → L.sum ≤ (syncedReserve w : ℚ)

/-- When deltas, unposted amounts, and transfers in progress are zero (locked point) and rational
`O` dominates `V4.obligations`, I1 yields the F4 solvency inequality. -/
theorem Inv.obligations_le_of_locked {tk : Token} {w : World}
    {L : SliceLedger} (hinv : L.Inv tk w) (hD : L.D = 0) (hU : L.U = 0) (hT : L.T = 0)
    {holders : Finset Address} {positions : Finset Pos}
    (hO : (V4.obligations w tk.addr holders positions : ℚ) ≤ L.O) :
    V4.obligations w tk.addr holders positions ≤ tk.balance w manager := by
  have hsum : L.sum = L.O := by
    unfold SliceLedger.sum
    rw [hD, hU, hT]
    simp only [Int.cast_zero, Nat.cast_zero, add_zero]
  have hle : (V4.obligations w tk.addr holders positions : ℚ) ≤ (tk.balance w manager : ℚ) := by
    have hb := hinv.backed
    linarith
  exact_mod_cast hle

end SliceLedger

/-! ### Reusable child-boundary rule (commit and rollback) -/

/-- A child execution contract across a `CALL` boundary:
- If the child commits (`res = .ok (.success _ _ _ w' _ _)`), whenever `L_in.Inv tk w_in`,
  the post-child world `w_out = w'` satisfies `L_out.Inv tk w'` with `L_out.U = L_in.U`.
- If the child reverts or halts (`res` failed), EVM rollback restores `w_out = w_in` and `L_out = L_in`. -/
def ChildAccountingRule (tk : Token) (w_in : World) (L_in : SliceLedger)
    (res : Except Fault Frame.Result) (w_out : World) (L_out : SliceLedger) : Prop :=
  (∀ out gas sg w' sub trail,
    res = .ok (.success out gas sg w' sub trail) →
    w_out = w' ∧ (L_in.Inv tk w_in → L_out.Inv tk w' ∧ L_out.U = L_in.U)) ∧
  ((∃ r : Frame.Result, res = .ok r ∧ r.failed = true) →
    w_out = w_in ∧ L_out = L_in)

/-- Crossing **any** child (committing or reverting) satisfying `ChildAccountingRule` preserves
`SliceLedger.Inv` and the caller's suspended unposted balance `U`. -/
theorem child_boundary_preserves_inv {tk : Token}
    {w_in w_out : World} {L_in L_out : SliceLedger} {res : Except Fault Frame.Result}
    (hres_ok : ∃ r : Frame.Result, res = .ok r)
    (hrule : ChildAccountingRule tk w_in L_in res w_out L_out)
    (hinv : L_in.Inv tk w_in) :
    L_out.Inv tk w_out ∧ L_out.U = L_in.U := by
  obtain ⟨r, hr⟩ := hres_ok
  cases r with
  | success out gas sg w' sub trail =>
    obtain ⟨hw, hpost⟩ := hrule.1 out gas sg w' sub trail hr
    rw [hw]
    exact hpost hinv
  | revert out gas sg tr =>
    obtain ⟨hw, hL⟩ := hrule.2 ⟨_, hr, rfl⟩
    rw [hw, hL]
    exact ⟨hinv, rfl⟩
  | halt reason sg tr =>
    obtain ⟨hw, hL⟩ := hrule.2 ⟨_, hr, rfl⟩
    rw [hw, hL]
    exact ⟨hinv, rfl⟩

/-! ### Manager operation preservation rules -/

/-- `sync(tok)` preserves **I1** and establishes **I2** (`syncedReserve := tk.balance w' manager`),
with arbitrary active transfers `L.allow` (`L.T ≥ 0`) and unposted amounts `L.U`. -/
theorem sync_preserves_inv {tk : Token} {w w' : World}
    {L : SliceLedger} (hinv : L.Inv tk w)
    (hbal : tk.balance w' manager = tk.balance w manager)
    (_hcur : syncedCurrency w' = tk.addr)
    (hres : syncedReserve w' = tk.balance w manager) :
    L.Inv tk w' where
  backed := by rw [hbal]; exact hinv.backed
  reserve _ := by rw [hres]; exact hinv.backed

/-- `settle()` when `tok` is synced adds `tk.balance w manager - syncedReserve w` to `D` (relying on
I2 at entry) and clears the synced currency (`syncedCurrency w' ≠ tk.addr`), preserving I1 and I2. -/
theorem settle_preserves_inv {tk : Token} {w w' : World}
    {L : SliceLedger} (hinv : L.Inv tk w)
    (hsync : syncedCurrency w = tk.addr)
    (_hge : syncedReserve w ≤ tk.balance w manager)
    (hbal : tk.balance w' manager = tk.balance w manager)
    (hclr : syncedCurrency w' ≠ tk.addr) :
    { L with D := L.D + ((tk.balance w manager : Int) - (syncedReserve w : Int)) }.Inv tk w' where
  backed := by
    have hres := hinv.reserve hsync
    have hdiff :
        (({ L with D := L.D + ((tk.balance w manager : Int) - (syncedReserve w : Int)) }).sum : ℚ) =
          L.sum + ((tk.balance w manager : ℚ) - (syncedReserve w : ℚ)) := by
      unfold SliceLedger.sum SliceLedger.T
      dsimp only
      push_cast
      ring
    rw [hdiff, hbal]
    linarith
  reserve h := absurd h hclr

/-- `take(tok, to, amount)`: posting `-amount` to `D` and opening an allowance entry `(path, amount)`
keeps `L.sum` unchanged, preserving I1 and I2. -/
theorem take_call_preserves_inv {tk : Token} {w w' : World}
    {L : SliceLedger} (hinv : L.Inv tk w)
    (path : List Nat) (amount : Nat)
    (hbal : tk.balance w' manager = tk.balance w manager)
    (hsync : syncedCurrency w' = tk.addr → syncedCurrency w = tk.addr ∧ syncedReserve w' = syncedReserve w) :
    { L with D := L.D - (amount : Int), allow := (path, amount) :: L.allow }.Inv tk w' where
  backed := by
    have hsum :
        ({ L with D := L.D - (amount : Int), allow := (path, amount) :: L.allow }).sum = L.sum := by
      unfold SliceLedger.sum SliceLedger.T
      simp only [List.map_cons, List.sum_cons]
      push_cast
      ring
    rw [hsum, hbal]
    exact hinv.backed
  reserve h := by
    obtain ⟨hc, hr⟩ := hsync h
    have hsum :
        ({ L with D := L.D - (amount : Int), allow := (path, amount) :: L.allow }).sum = L.sum := by
      unfold SliceLedger.sum SliceLedger.T
      simp only [List.map_cons, List.sum_cons]
      push_cast
      ring
    rw [hsum, hr]
    exact hinv.reserve hc

/-\- Charging a balance drop `f ≤ a` inside an active transfer `(p, a)` reduces both `tk.balance` and
`L.T` by `f`, preserving I1 and strictly tightening/preserving I2. -/
theorem transfer_fall_preserves_inv {tk : Token} {w w' : World}
    {L : SliceLedger} {p : List Nat} {a f : Nat} {tl : List (List Nat × Nat)}
    (hallow : L.allow = (p, a) :: tl) (hf : f ≤ a)
    (hinv : L.Inv tk w)
    (hbal : tk.balance w' manager + f = tk.balance w manager)
    (hsync : syncedCurrency w' = tk.addr → syncedCurrency w = tk.addr ∧ syncedReserve w' = syncedReserve w) :
    { L with allow := (p, a - f) :: tl }.Inv tk w' where
  backed := by
    have hT : ({ L with allow := (p, a - f) :: tl }).T + f = L.T := by
      unfold SliceLedger.T
      rw [hallow]
      simp only [List.map_cons, List.sum_cons]
      omega
    have hsum : ({ L with allow := (p, a - f) :: tl }).sum + (f : ℚ) = L.sum := by
      unfold SliceLedger.sum
      dsimp only
      have hTq : (({ L with allow := (p, a - f) :: tl }).T : ℚ) + (f : ℚ) = (L.T : ℚ) := by
        exact_mod_cast hT
      linarith
    have hbalq : (tk.balance w' manager : ℚ) + (f : ℚ) = (tk.balance w manager : ℚ) := by
      exact_mod_cast hbal
    have hb := hinv.backed
    linarith
  reserve h := by
    obtain ⟨hc, hr⟩ := hsync h
    have hT : ({ L with allow := (p, a - f) :: tl }).T ≤ L.T := by
      unfold SliceLedger.T
      rw [hallow]
      simp only [List.map_cons, List.sum_cons]
      omega
    have hsum : ({ L with allow := (p, a - f) :: tl }).sum ≤ L.sum := by
      unfold SliceLedger.sum
      dsimp only
      have hTq : (({ L with allow := (p, a - f) :: tl }).T : ℚ) ≤ (L.T : ℚ) := by
        exact_mod_cast hT
      linarith
    have hres := hinv.reserve hc
    rw [hr]
    exact le_trans hsum hres

/-- Dropping the innermost transfer allowance `(p, a)` upon return lowers `L.sum` by `a ≥ 0`. -/
theorem transfer_return_preserves_inv {tk : Token} {w : World}
    {L : SliceLedger} {p : List Nat} {a : Nat} {tl : List (List Nat × Nat)}
    (hallow : L.allow = (p, a) :: tl) (hinv : L.Inv tk w) :
    { L with allow := tl }.Inv tk w where
  backed := by
    have hT : ({ L with allow := tl }).T ≤ L.T := by
      unfold SliceLedger.T
      rw [hallow]
      simp only [List.map_cons, List.sum_cons]
      omega
    have hsum : ({ L with allow := tl }).sum ≤ L.sum := by
      unfold SliceLedger.sum
      dsimp only
      have hTq : (({ L with allow := tl }).T : ℚ) ≤ (L.T : ℚ) := by
        exact_mod_cast hT
      linarith
    exact le_trans hsum hinv.backed
  reserve h := by
    have hT : ({ L with allow := tl }).T ≤ L.T := by
      unfold SliceLedger.T
      rw [hallow]
      simp only [List.map_cons, List.sum_cons]
      omega
    have hsum : ({ L with allow := tl }).sum ≤ L.sum := by
      unfold SliceLedger.sum
      dsimp only
      have hTq : (({ L with allow := tl }).T : ℚ) ≤ (L.T : ℚ) := by
        exact_mod_cast hT
      linarith
    exact le_trans hsum (hinv.reserve h)

/-! ### `modifyLiquidity` with after-add hook boundary -/

/-- **Full after-add hook boundary invariant rule (`modifyLiquidity`):**
1. Book update (before hook): `L_pre` updates `O` from `s.potential i` to `s'.potential i` and
   suspends `U_pre = L.U - c_mod.amount i` (preserving I1 & I2 by `modifyLiquidity_law`).
2. Child execution (`afterAddLiquidity`): an arbitrary child `res` (commit OR rollback!) satisfying
   `ChildAccountingRule tk w_mid L_pre res w_after L_after` preserves `L_after.Inv tk w_after`
   with `L_after.U = U_pre`.
3. Resumption posting (after hook): posting `hookDelta + callerDelta = -c_mod.amount i` to `D` and
   clearing the suspended amount restores `U_post = L.U` and preserves `L_post.Inv tk w_post`. -/
theorem afterAdd_hook_boundary_preserves_inv {K : Type} [PositionKey K] [DecidableEq K]
    {s s' : Pool K} {k : K} {d : Int} {c_mod : Charge}
    (wf : WellFormed s) (hmod : Blanc.CL.Model.modifyLiquidity s k d = some (s', c_mod))
    (i : Fin 2) {tk : Token}
    {w_in w_mid w_after w_post : World} {L : SliceLedger} {O_rest : ℚ}
    (hO : L.O = O_rest + s.potential i)
    (hinv : L.Inv tk w_in)
    (hbal_pre : tk.balance w_mid manager = tk.balance w_in manager)
    (hsync_pre : syncedCurrency w_mid = tk.addr →
      syncedCurrency w_in = tk.addr ∧ syncedReserve w_mid = syncedReserve w_in)
    {res : Except Fault Frame.Result} {L_after : SliceLedger}
    (hres_ok : ∃ r : Frame.Result, res = .ok r)
    (hchild : ChildAccountingRule tk w_mid
      { L with O := O_rest + s'.potential i, U := L.U - c_mod.amount i }
      res w_after L_after)
    (hookDelta callerDelta : Int) (hsum_delta : hookDelta + callerDelta = -c_mod.amount i)
    (hbal_post : tk.balance w_post manager = tk.balance w_after manager)
    (hsync_post : syncedCurrency w_post = tk.addr →
      syncedCurrency w_after = tk.addr ∧ syncedReserve w_post = syncedReserve w_after) :
    let L_pre := { L with O := O_rest + s'.potential i, U := L.U - c_mod.amount i }
    let L_post := { L_after with D := L_after.D + hookDelta + callerDelta, U := L_after.U + c_mod.amount i }
    L_pre.Inv tk w_mid ∧
      L_after.Inv tk w_after ∧
      L_pre.U = L.U - c_mod.amount i ∧
      L_post.Inv tk w_post ∧
      L_post.U = L.U := by
  have hlaw := modifyLiquidity_law wf hmod i
  have hpot_le : s'.potential i - (c_mod.amount i : ℚ) ≤ s.potential i := by
    have hp0 : (0 : ℚ) ≤ (c_mod.protocol i : ℚ) := Nat.cast_nonneg _
    linarith
  have hpre_sum_le :
      ({ L with O := O_rest + s'.potential i, U := L.U - c_mod.amount i }).sum ≤ L.sum := by
    unfold SliceLedger.sum SliceLedger.T
    dsimp only
    rw [hO]
    push_cast
    linarith
  have hinv_pre :
      { L with O := O_rest + s'.potential i, U := L.U - c_mod.amount i }.Inv tk w_mid :=
    { backed := by rw [hbal_pre]; exact le_trans hpre_sum_le hinv.backed
      reserve := fun h => by
        obtain ⟨hc, hr⟩ := hsync_pre h
        rw [hr]
        exact le_trans hpre_sum_le (hinv.reserve hc) }
  obtain ⟨hinv_after, hU_after⟩ := child_boundary_preserves_inv hres_ok hchild hinv_pre
  have hpost_sum_eq :
      { L_after with
        D := L_after.D + hookDelta + callerDelta
        U := L_after.U + c_mod.amount i }.sum = L_after.sum := by
    unfold SliceLedger.sum SliceLedger.T
    dsimp only
    have hq : (hookDelta : ℚ) + (callerDelta : ℚ) = -(c_mod.amount i : ℚ) := by
      exact_mod_cast hsum_delta
    push_cast
    linarith
  have hinv_post :
      { L_after with
        D := L_after.D + hookDelta + callerDelta
        U := L_after.U + c_mod.amount i }.Inv tk w_post :=
    { backed := by rw [hbal_post, hpost_sum_eq]; exact hinv_after.backed
      reserve := fun h => by
        obtain ⟨hc, hr⟩ := hsync_post h
        rw [hr, hpost_sum_eq]
        exact hinv_after.reserve hc }
  refine ⟨hinv_pre, hinv_after, rfl, hinv_post, ?_⟩
  rw [hU_after]
  dsimp only
  omega

end Blanc.Lift.UniswapV4.PoolManager
