import Blanc.Uniswap.V4.Proof.FeeBoundaryClass

/-! Ordinary cuts and the eligible entries indexed by a fee interval. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open Classical

/-- The first ordinary boundary after a place, bounded by a known ordinary boundary. -/
theorem first_ordinary_cut {hist : History} {p a b : hist.Place}
    (hab : a < b) (hb : Boundary hist p b) :
    ∃ c : hist.Place, c ≤ b ∧ NextBoundary hist p a c := by
  classical
  let P := fun j : Nat => ∃ c : hist.Place, c.val = j ∧ a < c ∧ Boundary hist p c
  have hP : ∃ j, P j := ⟨b.val, b, rfl, hab, hb⟩
  obtain ⟨c, hc, hac, hcb⟩ := Nat.find_spec hP
  refine ⟨c, ?_, hac, hcb, ?_⟩
  · change c.val ≤ b.val
    rw [hc]
    exact Nat.find_min' hP ⟨b, rfl, hab, hb⟩
  · intro q haq hqc hqb
    have hmin := Nat.find_min' hP ⟨q, rfl, haq, hqb⟩
    have hqv : q.val < c.val := hqc
    omega

/-- An indexed entry with a nonempty or failed fee outcome is a kept, committing manager frame
of the queried pool, with an applicable selector and paying side. -/
theorem eligible_of_frameCredits_ne_empty {pts : List Point} {j : Nat} {pt : Point}
    {key : PoolKey} {side : Side} (h : frameCredits pts key side j pt ≠ .ok []) :
    ∃ v, pt.visit = some v ∧ v.frameStart = true ∧ v.kept = true ∧ pt.rootCommits = true ∧
      RunsAs manager v.node.start.context = true ∧ (frameKey v.node).id = key.id ∧
      ((calldataSelector v.node.start.context.calldata = selSwap ∧
        paidOf v.node.start.context.calldata = side.idx) ∨
        calldataSelector v.node.start.context.calldata = selDonate) := by
  unfold frameCredits at h
  cases hv : pt.visit with
  | none => rw [hv] at h; exact (h rfl).elim
  | some v =>
    rw [hv] at h
    dsimp only at h
    split at h
    next eligible =>
      obtain ⟨hs, hk, hc, hm, hid⟩ := eligible
      refine ⟨v, rfl, hs, hk, hc, hm, hid, ?_⟩
      split at h
      next hs =>
        left
        refine ⟨hs, ?_⟩
        by_contra hpaid
        unfold paidOf at hpaid
        rw [ite_eq_left hpaid] at h
        exact h rfl
      next =>
        split at h
        next hd => exact Or.inr hd
        next => exact (h rfl).elim
    next => exact (h rfl).elim

/-- A first call selected from the window stays strictly before its computed return index.
This includes a call that finishes at entry. -/
private theorem site_lt_returnPlace (pts : List Point) (j : Nat) (path : List Nat) (k : Nat) (sp : Spawn) :
    k < returnPlace pts j path k sp := by
  unfold returnPlace
  split
  · exact Nat.lt_succ_self _
  · split
    next point index hret =>
      have hmem := List.mem_of_find?_eq_some hret
      exact of_decide_eq_true (List.mem_filter.mp hmem).2
    next => exact Nat.lt_succ_self _

/-- The update index is strictly after the entry, regardless of the selected callback. -/
theorem entry_lt_updatePlace (pts : List Point) (j : Nat) (path : List Nat) (sel : Nat) :
    j < updatePlace pts j path sel := by
  unfold updatePlace
  cases h : beforeCallback pts j path sel with
  | none => exact Nat.lt_succ_self _
  | some pair =>
    rcases pair with ⟨sp, u⟩
    change j < u
    unfold beforeCallback at h
    cases hfirst : firstCall pts j path with
    | none => rw [hfirst] at h; cases h
    | some pair =>
      rcases pair with ⟨pt, site⟩
      rw [hfirst] at h
      change (match pt.visit.bind spawnOf with
        | some s => if calldataSelector s.child.message.context.calldata = sel then
            some (s, returnPlace pts j path site s) else none
        | none => none) = some (sp, u) at h
      split at h
      next s hs =>
        split at h
        next heq =>
          have hu := congrArg Prod.snd (Option.some.inj h)
          have hfirst' := List.mem_of_find?_eq_some hfirst
          obtain ⟨offset, hat⟩ := List.getElem?_of_mem hfirst'
          have hindex := (frameWindow_point hat).2
          have hret := site_lt_returnPlace pts j path site s
          change site = j + 1 + offset at hindex
          change returnPlace pts j path site s = u at hu
          omega
        next => cases h
      next => cases h

theorem entry_lt_frameUpdate (pts : List Point) (j : Nat) (v : Frame.Run.Visit) :
    j < frameUpdate pts j v := by
  unfold frameUpdate
  dsimp only
  split
  · exact entry_lt_updatePlace _ _ _ _
  · split
    · exact entry_lt_updatePlace _ _ _ _
    · exact Nat.lt_succ_self _

/-- Between consecutive fee boundaries, the first ordinary cut is either the right endpoint
or a real update point of an eligible entry. The entry itself precedes that cut. -/
theorem first_cut_of_fee_hop {hist : History} {p a b : hist.Place} {key : PoolKey} {side : Side}
    (hyps : FeeHyps) (hr : ManagerRooted hist p) (hpa : p ≤ a) (hab : a < b)
    (hb : FeeBoundary hist key side p.val b.val)
    (hno : ∀ s, a.val < s → s < b.val → ¬ FeeBoundary hist key side p.val s) :
    ∃ c : hist.Place, c ≤ b ∧ NextBoundary hist p a c ∧
      (c = b ∨ ∃ (entry : hist.Place) (v : Frame.Run.Visit), p ≤ entry ∧ entry < c ∧
        (hist.pt entry).visit = some v ∧ v.frameStart = true ∧ v.kept = true ∧
        (hist.pt entry).rootCommits = true ∧ RunsAs manager v.node.start.context = true ∧
        (frameKey v.node).id = key.id ∧ frameUpdate hist.points entry.val v = c.val ∧
        ((calldataSelector v.node.start.context.calldata = selSwap ∧
          paidOf v.node.start.context.calldata = side.idx) ∨
          calldataSelector v.node.start.context.calldata = selDonate)) := by
  have hb' := ((feeBoundary_iff_ordinary hyps hr (le_trans hpa hab.le)).mp hb).1
  obtain ⟨c, hcb, hnc⟩ := first_ordinary_cut hab hb'
  refine ⟨c, hcb, hnc, ?_⟩
  rcases eq_or_lt_of_le hcb with rfl | hlt
  · exact Or.inl rfl
  · obtain ⟨entry, he, hup, hcredit⟩ := update_of_skipped_ordinary_boundary hyps hr
      (le_trans hpa hnc.1.le) hnc.2.1 (hno c.val hnc.1 hlt)
    obtain ⟨v, hv, hs, hk, hc, hm, hid, hsel⟩ := eligible_of_frameCredits_ne_empty hcredit
    have hupdate : frameUpdate hist.points entry.val v = c.val := by
      simpa only [updOf, hv, Option.map_some, Option.some.injEq] using hup
    have hec : entry < c := by
      change entry.val < c.val
      rw [← hupdate]
      exact entry_lt_frameUpdate hist.points entry.val v
    exact Or.inr ⟨entry, v, he, hec, hv, hs, hk, hc, hm, hid, hupdate, hsel⟩

end Blanc.V4.Proof
