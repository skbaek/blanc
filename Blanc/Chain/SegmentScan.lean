import Blanc.Chain.ScanAllow
import Blanc.Chain.ScanMarkers
import Blanc.Chain.PointPairs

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

/-- A quiet visit leaves no marker on the stack and closes no non-marker entry. -/
theorem scan_quiet_entries {hist : History} {j : hist.Place} {v : Frame.Run.Visit}
    (hv : (hist.pt j).visit = some v) (hspawn : spawnOf v = none)
    (m tok : Address) (bal : World → Nat) (start : Nat) :
    let s := scanAt m tok bal start hist.points j.val
    s.stack.takeWhile (·.sp.atEntry) = [] ∧ s.closed.filter (fun e => !e.sp.atEntry) = [] := by
  dsimp only
  constructor
  · apply List.eq_nil_iff_forall_not_mem.mpr
    intro e he
    obtain ⟨_, _, v', hv', hsp, _⟩ := scan_takeWhile_markers m tok bal start hist j e he
    have eq := Option.some.inj (hv'.symm.trans hv)
    subst v'
    rw [hspawn] at hsp
    cases hsp
  · rw [scanAt_succ _ _ _ _ _ _ _ (List.getElem?_eq_getElem j.isLt)]
    exact arrive_closed_filter m tok bal start _ _ ((point_shape hist j).visitCloses v hv)

/-- On a non-restored interval with quiet visits in its interior, weights change only through
the entries removed at the start and the entry opened at the end. -/
theorem scan_interval_weight {hist : History} {a b : hist.Place} (hab : a < b)
    (m tok : Address) (bal : World → Nat) (start : Nat) (g : Open → Int)
    (hg : ∀ e e' : Open, e'.core = e.core → g e' = g e)
    (hclear : ∀ j : hist.Place, a < j → j ≤ b → (hist.pt j).restored = false)
    (hquiet : ∀ j : hist.Place, a < j → j < b → ∃ v, (hist.pt j).visit = some v ∧ spawnOf v = none)
    (u : Int) (hpush : ∀ s T, ((pushedOpen? m tok start s (hist.pt b) T).map g).getD 0 = u) :
    let S := fun j : hist.Place => scanAt m tok bal start hist.points j.val
    let total := fun s : Scan => gSum g s.stack + gSum g (s.closed.filter fun e => !e.sp.atEntry)
    let lost := fun s : Scan => gSum g (s.stack.takeWhile (·.sp.atEntry)) +
      gSum g (s.closed.filter fun e => !e.sp.atEntry)
    total (S b) + lost (S a) = total (S a) + u := by
  let S := fun j : hist.Place => scanAt m tok bal start hist.points j.val
  let total := fun s : Scan => gSum g s.stack + gSum g (s.closed.filter fun e => !e.sp.atEntry)
  let lost := fun s : Scan => gSum g (s.stack.takeWhile (·.sp.atEntry)) +
    gSum g (s.closed.filter fun e => !e.sp.atEntry)
  change total (S b) + lost (S a) = total (S a) + u
  let r : hist.Place := ⟨b.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩
  have hnx : b.val = r.val + 1 := by
    have h : a.val < b.val := hab
    dsimp only [r]
    omega
  have har : a ≤ r := by
    have h : a.val < b.val := hab
    change a.val ≤ r.val
    omega
  have hrb : r < b := by change r.val < b.val; omega
  have hscan : S b = arrive m tok bal start (S r) (hist.pt b) := by
    dsimp only [S]
    rw [scanAt_succ _ _ _ _ _ _ _ (List.getElem?_eq_getElem b.isLt)]
    have hpre : scanBefore m tok bal start hist.points b.val = scanAt m tok bal start hist.points r.val := by
      rw [hnx, scanBefore_succ]
    rw [hpre]
    rfl
  obtain ⟨T, hstep⟩ := arrive_gSum m tok bal start (S r) (hist.pt b) hg (hclear b hab (le_refl _))
  rw [← hscan, hpush _ T] at hstep
  have ht : total (S b) + lost (S r) = total (S r) + u := by
    dsimp only [total, lost]
    omega
  rcases eq_or_lt_of_le har with rfl | har
  · exact ht
  obtain ⟨v, hv, hspawn⟩ := hquiet r har hrb
  have hpre := scan_interval_weight har m tok bal start g hg
    (fun j haj hjr => hclear j haj (le_trans hjr (le_of_lt hrb)))
    (fun j haj hjr => hquiet j haj (lt_trans hjr hrb)) 0 (by
      intro s T
      unfold pushedOpen?
      rw [hv]
      dsimp only
      rw [hspawn]
      rfl)
  change total (S r) + lost (S a) = total (S a) + 0 at hpre
  obtain ⟨markers, closed⟩ := scan_quiet_entries hv hspawn m tok bal start
  have hzero : lost (S r) = 0 := by
    dsimp only [lost, S]
    rw [markers, closed]
    rfl
  omega
termination_by b.val

end Blanc.Chain
