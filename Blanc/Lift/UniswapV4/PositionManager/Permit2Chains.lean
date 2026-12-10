import Blanc.Lift.SpinePredTable
import Blanc.Lift.UniswapV4.PositionManager.CallSites

/-! # Walking back along straight-line code

A predecessor table checked over every instruction start of the deployed code walks a spine node
back along straight-line code (no jump destination in between) to a named program point. `runSpine_end_mem` puts the local return of a certified callee run on the caller's spine.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.Permit2

open Jaune Blanc.Lift

/-- The local return a certified tree run reaches lies on the spine of its first node. -/
theorem runSpine_end_mem {c : Cert} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node} (hs : SFunc.RunSpine c nd f endN) :
    ∀ mid, endN = some mid → mid ∈ Frame.Run.spine nd.run := by
  induction hs with
  | @zero _ _ _ _ _ _ _ hpn _ _ ih | @succ _ _ _ _ _ _ _ _ _ hpn _ _ ih
  | @toZero _ _ _ _ _ _ _ hpn _ _ ih | @toSucc _ _ _ _ _ _ _ _ _ _ _ hpn _ _ ih
  | @next _ _ _ _ _ _ _ hpn _ _ ih | @dest _ _ _ _ _ hpn _ _ ih
  | @jump _ _ _ _ _ _ _ _ hpn _ _ ih | @pcAt _ _ _ _ _ _ _ hpn _ _ _ ih =>
    intro mid h
    rw [spine_of_parentNext_some hpn]
    exact List.mem_cons_of_mem _ (ih mid h)
  | last => intro mid h; cases h
  | callHalt => intro mid h; cases h
  | @ret _ nx _ _ hpn _ =>
    intro mid h
    cases h
    rw [spine_of_parentNext_some hpn]
    exact List.mem_cons_of_mem _ (spine_self_mem nx)
  | @callRet _ _ _ _ _ _ _ _ _ _ _ _ hpn _ _ _ _ ih₁ ih₂ =>
    intro mid h
    rw [spine_of_parentNext_some hpn]
    exact List.mem_cons_of_mem _ (spine_mem_spine_trans (ih₁ _ rfl) (ih₂ mid h))

/-- `tablePredecessorAt`, consulting the table only for successors in `[lo, hi]`. -/
def tableWithinAt (tbl : List (Nat × Nat)) (lo hi p : Nat) (b : UInt8) : Bool :=
  if lo ≤ p + 1 + pushWidth b ∧ p + 1 + pushWidth b ≤ hi then tablePredecessorAt tbl p b else true

private theorem lookup_outside {lo hi k : Nat} :
    ∀ tbl : List (Nat × Nat), tbl.all (fun e => decide (lo ≤ e.1 ∧ e.1 ≤ hi)) = true →
      ¬(lo ≤ k ∧ k ≤ hi) → tbl.lookup k = none
  | [], _, _ => rfl
  | (q, p) :: rest, within, outside => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at within
    have differ : (k == q) = false := by
      rw [beq_eq_false_iff_ne]
      rintro rfl
      exact outside within.1
    simp only [List.lookup, differ]
    exact lookup_outside rest within.2 outside

/-- A table whose keys lie in `[lo, hi]` needs checking only there. -/
theorem tableWithinAt_eq {tbl : List (Nat × Nat)} {lo hi : Nat}
    (within : tbl.all (fun e => decide (lo ≤ e.1 ∧ e.1 ≤ hi)) = true) :
    tableWithinAt tbl lo hi = tablePredecessorAt tbl := by
  funext p b
  unfold tableWithinAt
  split
  · rfl
  · rename_i outside
    unfold tablePredecessorAt
    rw [lookup_outside tbl within outside]
    rfl

/-- A walk back along `tbl` from `q` reaches `target` without a jump destination in between. -/
def chainOk (tbl : List (Nat × Nat)) (target : Nat) : Nat → Nat → Bool
  | _, 0 => false
  | q, fuel + 1 =>
    if q = target then true
    else if q ≠ 0 ∧ jumpable code q = false then
      match tbl.lookup q with
      | some p => chainOk tbl target p fuel
      | none => false
    else false

/-- **The straight-line walk back**: a spine node at the start of a checked chain follows a
spine node at the chain's target. -/
theorem chain_back {tbl : List (Nat × Nat)}
    (checked : startsAllAt (tablePredecessorAt tbl) 0 (starts code.data.toList 0)
      code.data.toList = true) {target : Nat} :
    ∀ (fuel q : Nat) {F x : Frame.Run.Node}, chainOk tbl target q fuel = true →
      F.start.context.code = code → F.start.pc = 0 → x ∈ Frame.Run.spine F.run →
      x.start.pc = q → ∃ y ∈ Frame.Run.spine F.run, y.start.pc = target ∧ x ∈ Frame.Run.spine y.run
  | 0, _, _, _, ok, _, _, _, _ => by simp only [chainOk, Bool.false_eq_true] at ok
  | fuel + 1, q, F, x, ok, hcode, hpc, hx, hq => by
    unfold chainOk at ok
    split at ok
    · rename_i reached
      exact ⟨x, hx, hq.trans reached, spine_self_mem x⟩
    split at ok
    · rename_i guard
      cases lookup : tbl.lookup q with
      | none => simp only [lookup, Bool.false_eq_true] at ok
      | some p =>
        simp only [lookup] at ok
        obtain ⟨y, hy, next, ypc, _⟩ := spine_predecessor_of_table CallSites.code_startClosed
          checked hcode hpc hx hq guard.1 lookup guard.2
        obtain ⟨z, hz, zpc, yz⟩ := chain_back checked fuel p ok hcode hpc hy ypc
        have xy : x ∈ Frame.Run.spine y.run := by
          rw [spine_of_parentNext_some next]
          exact List.mem_cons_of_mem _ (spine_self_mem x)
        exact ⟨z, hz, zpc, spine_mem_spine_trans yz xy⟩
    · exact absurd ok Bool.false_ne_true

end Blanc.Lift.UniswapV4.PositionManager.Permit2
