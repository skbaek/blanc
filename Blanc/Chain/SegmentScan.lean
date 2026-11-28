import Blanc.Chain.ScanAllow

/-! Token allowance accounting across a contiguous interval of arrivals. -/

namespace Blanc.Chain

open Jaune

/-- On a non-restored interval that opens allowances only at its last point, the final
allowances and the holder's net loss fit within the initial allowances and the last opening. -/
theorem scan_interval_allowance {hist : History} {m : Address} {c : Token} {p q a b : hist.Place}
    (honest : Token.HonestOn m c hist p q) (hpa : p ≤ a) (hab : a ≤ b) (hbq : b ≤ q)
    (hclear : ∀ j : hist.Place, a < j → j ≤ b → (hist.pt j).restored = false)
    (u : Nat) (hpush : ∀ (j : hist.Place) (s : Scan), a < j → j ≤ b →
      pushedAllow m c.addr p.val s (hist.pt j) ≤ if j = b then u else 0) :
    let bal := fun w => c.balance w m
    let total := fun j : hist.Place => allowSum (scanAt m c.addr bal p.val hist.points j.val).stack
    total b ≤ total a + u ∧ total b + bal (hist.world a) ≤ total a + bal (hist.world b) + u := by
  let bal := fun w => c.balance w m
  let total := fun j : hist.Place => allowSum (scanAt m c.addr bal p.val hist.points j.val).stack
  change total b ≤ total a + u ∧ total b + bal (hist.world a) ≤ total a + bal (hist.world b) + u
  rcases eq_or_lt_of_le hab with rfl | hlt
  · omega
  let r : hist.Place := ⟨b.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩
  have hnx : b.val = r.val + 1 := by
    have h : a.val < b.val := hlt
    dsimp only [r]
    omega
  have har : a ≤ r := by
    have h : a.val < b.val := hlt
    change a.val ≤ r.val
    omega
  have hrb : r < b := by change r.val < b.val; omega
  have hpre := scan_interval_allowance honest hpa har (le_trans (le_of_lt hrb) hbq)
    (fun j haj hjr => hclear j haj (le_trans hjr (le_of_lt hrb))) 0 (by
      intro j s haj hjr
      have h := hpush j s haj (le_trans hjr (le_of_lt hrb))
      rw [ite_eq_right (ne_of_lt (lt_of_le_of_lt hjr hrb))] at h
      rw [ite_self]
      exact h)
  have hpb : p < b := lt_of_le_of_lt hpa hlt
  let s := scanBefore m c.addr bal p.val hist.points b.val
  have hprev : s.prev = some (hist.world r) := by
    dsimp only [s]
    rw [hnx]
    exact scanBefore_prev _ _ _ _ _ _ _ (List.getElem?_eq_getElem r.isLt)
  have hpos : p.val < s.pos := by
    dsimp only [s]
    rw [scanBefore_pos _ _ _ _ _ _ (Nat.le_of_lt b.isLt)]
    exact hpb
  have hres := hclear b hlt (le_refl _)
  have hsum := arrive_allowSum m c.addr bal p.val s (hist.pt b) (hist.world r) hprev hres hpos
    ((honest b hpb hbq).1 _ hprev hres)
  have hopen := arrive_allowSum_le m c.addr bal p.val s (hist.pt b) hres
  have hcap := hpush b s hlt (le_refl _)
  rw [ite_eq_left rfl] at hcap
  have hbefore : allowSum s.stack = total r := by
    dsimp only [s, total]
    rw [hnx, scanBefore_succ]
  have hafter : allowSum (arrive m c.addr bal p.val s (hist.pt b)).stack = total b := by
    dsimp only [s, total]
    exact congrArg (fun t : Scan => allowSum t.stack)
      (scanAt_succ _ _ _ _ _ _ _ (List.getElem?_eq_getElem b.isLt)).symm
  rw [hbefore, hafter] at hsum hopen
  change total r ≤ total a + 0 ∧ total r + bal (hist.world a) ≤ total a + bal (hist.world r) + 0 at hpre
  obtain ⟨hl, hb⟩ := hpre
  change total b + bal (hist.world r) ≤ total r + bal (hist.world b) + _ at hsum
  exact ⟨by omega, by omega⟩
termination_by b.val

end Blanc.Chain
