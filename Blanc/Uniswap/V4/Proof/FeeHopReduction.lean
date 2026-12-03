import Blanc.Uniswap.V4.Proof.FeeCreditSegment

/-! Convert the local growth laws to the interval sum once the updating entries have been located. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

noncomputable section

open Classical

private theorem zipIdx_at_place (hist : History) (q : hist.Place) :
    (hist.points.zipIdx.filter fun x => decide (x.2 = q.val)) = [(hist.pt q, q.val)] := by
  let x := (hist.pt q, q.val)
  have hx : x ∈ hist.points.zipIdx := List.mk_mem_zipIdx_iff_getElem?.mpr (getElem?_pt hist q)
  have huniq (y : Point × Nat) (hy : y ∈ hist.points.zipIdx) (heq : y.2 = q.val) : y = x := by
    have hp := List.mem_zipIdx_iff_getElem?.mp hy
    rw [heq, getElem?_pt hist q, Option.some.injEq] at hp
    exact Prod.ext hp.symm heq
  have hnodup : hist.points.zipIdx.Nodup := List.Nodup.of_map Prod.snd (by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range' _)
  obtain ⟨before, after, hsplit⟩ := List.append_of_mem hx
  have hsplitNd := List.nodup_append.mp (hsplit ▸ hnodup : (before ++ x :: after).Nodup)
  apply List.filter_eq_cons_iff.mpr
  refine ⟨before, after, hsplit, ?_, decide_eq_true rfl, List.filter_eq_nil_iff.mpr ?_⟩
  · intro y hy hd
    have heq := huniq y (hsplit ▸ List.mem_append_left _ hy) (of_decide_eq_true hd)
    exact hsplitNd.2.2 y hy x List.mem_cons_self heq
  · intro y hy hd
    have heq := huniq y (hsplit ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hy))
      (of_decide_eq_true hd)
    exact (List.nodup_cons.mp hsplitNd.2.1).1 (heq ▸ hy)

/-- A range-preserving interval with no credit-bearing update satisfies the hop equation. -/
theorem feeJump_of_no_credits {hist : History} {key : PoolKey} {r : TickRange} {side : Side}
    {p a b : Nat} (hab : a ≤ b)
    (hgrowth : growthAt hist key r side b = growthAt hist key r side a)
    (hcredit : ∀ j pt, hist.points[j]? = some pt → UpdIn hist.points p a b j pt →
      frameCredits hist.points key side j pt = .ok []) :
    FeeJump hist key r side p a b := by
  have hsum : gainIn hist key r side p a b = 0 := by
    unfold gainIn
    apply sum_filter_zero
    intro x hx hu
    rw [hcredit x.2 x.1 (List.mem_zipIdx_iff_getElem?.mp hx) hu]
    rfl
  refine ⟨hab, fun j pt hj hu => ⟨[], hcredit j pt hj hu⟩, ?_⟩
  rw [hsum, Nat.add_zero, Nat.mod_eq_of_lt (growthAt_lt hist key r side a)]
  exact hgrowth

/-- When one actual history entry accounts for the growth across a segment, and all other
updating entries contribute empty lists, its segment law is the full interval jump. -/
theorem feeJump_of_one_credit {hist : History} {key : PoolKey} {r : TickRange} {side : Side}
    {p entry a b : hist.Place} (hab : a ≤ b)
    (hin : UpdIn hist.points p.val a.val b.val entry.val (hist.pt entry))
    (hlocal : FeeCreditJump hist key r side entry a b)
    (hother : ∀ j pt, hist.points[j]? = some pt → UpdIn hist.points p.val a.val b.val j pt →
      j ≠ entry.val → frameCredits hist.points key side j pt = .ok []) :
    FeeJump hist key r side p.val a.val b.val := by
  obtain ⟨cs, hcs, hgrowth⟩ := hlocal
  let R : Point × Nat → Prop := fun x => UpdIn hist.points p.val a.val b.val x.2 x.1
  let P : Point × Nat → Prop := fun x => x.2 = entry.val
  let Q : Point × Nat → Prop := fun x => R x ∧ ¬ P x
  let g : Point × Nat → Nat := fun x => gainOf r (frameCredits hist.points key side x.2 x.1)
  have claims : ∀ x ∈ hist.points.zipIdx, R x ↔ P x ∨ Q x := by
    intro x hx
    constructor
    · intro hr
      by_cases hp : P x
      · exact Or.inl hp
      · exact Or.inr ⟨hr, hp⟩
    · rintro (hp | ⟨hr, _⟩)
      · have hat := List.mem_zipIdx_iff_getElem?.mp hx
        change x.2 = entry.val at hp
        rw [hp, getElem?_pt hist entry, Option.some.injEq] at hat
        change UpdIn hist.points p.val a.val b.val x.2 x.1
        rw [hp, ← hat]
        exact hin
      · exact hr
  have sumSplit := sum_filter_split hist.points.zipIdx g P Q R claims (fun _ _ hp hq => hq.2 hp)
  have sumOther : ((hist.points.zipIdx.filter fun x => decide (Q x)).map g).sum = 0 := by
    apply sum_filter_zero
    intro x hx hq
    change gainOf r (frameCredits hist.points key side x.2 x.1) = 0
    rw [hother x.2 x.1 (List.mem_zipIdx_iff_getElem?.mp hx) hq.1 hq.2]
    rfl
  have onlyEntry : (hist.points.zipIdx.filter fun x => decide (P x)) = [(hist.pt entry, entry.val)] :=
    zipIdx_at_place hist entry
  rw [onlyEntry, sumOther, Nat.add_zero, List.map_singleton, List.sum_singleton] at sumSplit
  change gainIn hist key r side p.val a.val b.val = gainOf r (frameCredits hist.points key side entry.val
    (hist.pt entry)) at sumSplit
  rw [hcs] at sumSplit
  refine ⟨hab, ?_, by rw [sumSplit]; exact hgrowth⟩
  intro j pt hpt hu
  by_cases eq : j = entry.val
  · rw [eq, getElem?_pt hist entry, Option.some.injEq] at hpt
    subst pt
    rw [eq]
    exact ⟨cs, hcs⟩
  · exact ⟨[], hother j pt hpt hu eq⟩

private theorem parentNext_exists_of_continuing {n : Frame.Run.Node}
    (h : StaysIn n = true ∨ (IsCallNode n = true ∧ EndsOnCall n = false)) :
    ∃ u, n.parentNext = some u := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | halt step =>
    rcases h with hs | ⟨hc, _⟩
    · cases hs
    · cases hc
  | next step rest | callDone step enter resume rest | callRan step enter child resume rest =>
    exact ⟨⟨_, _, rest⟩, rfl⟩
  | callDoneEnd step enter resume | callRanEnd step enter child resume =>
    rcases h with hs | ⟨_, he⟩
    · cases hs
    · cases he

/-- The selected update node exists for every kept manager entry, including when the selected
callback is absent or completed during entry. -/
theorem fee_updateNode_exists {hist : History} {p entry : hist.Place} {v : Frame.Run.Visit}
    (hyps : FeeHyps) (hr : ManagerRooted hist p) (hcov : UnderManagerForks hist) (hpe : p ≤ entry)
    (hv : (hist.pt entry).visit = some v) (hstart : v.frameStart = true) (hk : v.kept = true)
    (hroot : (hist.pt entry).rootCommits = true)
    (hruns : RunsAs manager v.node.start.context = true) (sel : Nat) :
    ∃ u, updateNode v.node sel = some u := by
  obtain ⟨hmanager, hfin, _⟩ := hyps.frames hist hcov p entry.val v hr
    ⟨hpe, hist.pt entry, getElem?_pt hist entry, hv, hstart, hk, hroot, hruns⟩
  have hquiet := hyps.entryNotCall v.node hmanager
  cases hb : beforeCall v.node sel with
  | none =>
    obtain ⟨u, hu⟩ := parentNext_exists_of_continuing
      (Or.inl (finished_stays_of_quiet hfin hquiet (hyps.entryNotFinish v.node hmanager)))
    exact ⟨u, by rw [updateNode, hb]; exact hu⟩
  | some c =>
    cases hf : firstCall hist.points entry.val v.path with
    | none =>
      rw [beforeCall, firstCallNode_of_history hv hstart hquiet, hf] at hb
      cases hb
    | some pair =>
      obtain ⟨site, caller, sp, rfl, hvisit, _, hspawn, hkept, _⟩ :=
        firstCall_at_entry hv hstart hk hroot hf
      have hbc := beforeCall_of_history_site hv hstart hquiet hf hvisit hspawn (sel := sel)
      rw [hb] at hbc
      split at hbc
      · rw [Option.some.injEq] at hbc
        subst c
        have hflag : IsCallNode caller.node = (spawnOf caller).isSome := by
          unfold IsCallNode spawnOf
          cases caller.node.head <;> rfl
        rw [hspawn] at hflag
        obtain ⟨u, hu⟩ := parentNext_exists_of_continuing
          (Or.inr ⟨hflag, kept_not_endsOnCall hist site hvisit hkept⟩)
        exact ⟨u, by rw [updateNode, hb]; exact hu⟩
      · cases hbc

end

end Blanc.V4.Proof
