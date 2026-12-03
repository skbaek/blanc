import Blanc.Uniswap.V4.Proof.FeeAccrualHistory
import Blanc.Uniswap.V4.Proof.SegmentLink

/-! # Fee observations and the interior of a manager segment -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- Every place strictly inside one of the fee proof's manager segments is unobservable. -/
theorem observed_outside_segment {hist : History} {p : Nat} {j : hist.Place}
    (obs : hist.Observed j) : ¬ InManagerSegment hist p j.val := by
  rintro ⟨entry, v, _, he, hstart, _, _, _, i, k, last, hi, hk, hlast, hlo, hhi⟩
  obtain ⟨_, _, d, hd, hend, _, _, _, _, _, _, _, _⟩ :=
    segment_bridge hist entry v he hstart i k hi hk
  have hpos := Option.some.inj (hlast.symm.trans hend)
  rw [hpos, ← Nat.add_assoc] at hhi
  obtain ⟨l, node, _, _, hne, _, visit, _⟩ := segment_interior_visit he hstart hi hk hd hlo hhi
  exact not_observed_of_nonentry visit (by simp only [spineVisit, ite_eq_right hne]) obs

/-- An observed place satisfies the first three fee-boundary conditions. The remaining condition
concerns frames whose update index is that place. -/
theorem observed_fee_boundary_of_credits {hist : History} {key : PoolKey} {side : Side}
    {p j : hist.Place} (obs : hist.Observed j)
    (hc : ∀ k pt, hist.points[k]? = some pt → p.val ≤ k → updOf hist.points k pt = some j.val →
      frameCredits hist.points key side k pt = .ok []) : FeeBoundary hist key side p.val j.val := by
  refine ⟨j.isLt, ?_, observed_outside_segment obs, hc⟩
  intro pt hp
  rw [getElem?_pt hist j, Option.some.injEq] at hp
  subst pt
  exact hist.observed_kept obs

/-- The frozen callback index is either one place after a kept call that finished at entry,
or a return boundary of a child that ran code. -/
def BeforeCallbackLocated : Prop :=
  ∀ (hist : History) (entry : hist.Place) (v : Frame.Run.Visit), (hist.pt entry).visit = some v →
    v.frameStart = true → v.kept = true → (hist.pt entry).rootCommits = true →
    RunsAs manager v.node.start.context = true →
    ∀ sel sp u, beforeCallback hist.points entry.val v.path sel = some (sp, u) →
      (∃ (site : hist.Place) (caller : Frame.Run.Visit), u = site.val + 1 ∧ (hist.pt site).visit = some caller ∧
        spawnOf caller = some sp ∧ sp.atEntry = true ∧ (hist.pt site).kept = true) ∨
      ∃ ret : hist.Place, ret.val = u ∧ (hist.pt ret).closes = true

private theorem updatePlace_not_observed (loc : BeforeCallbackLocated) (hyps : FeeHyps)
    {hist : History} {p entry j : hist.Place} {v : Frame.Run.Visit} (hr : ManagerRooted hist p)
    (hcov : UnderManagerForks hist) (hp : p ≤ entry) (hv : (hist.pt entry).visit = some v) (hstart : v.frameStart = true)
    (hk : v.kept = true) (hroot : (hist.pt entry).rootCommits = true)
    (hrun : RunsAs manager v.node.start.context = true) {sel : Nat}
    (hu : updatePlace hist.points entry.val v.path sel = j.val) : ¬ hist.Observed j := by
  have noAfter {site : hist.Place} {caller : Frame.Run.Visit} (hs : (hist.pt site).visit = some caller)
      (hn : j.val = site.val + 1) (hstay : StaysIn caller.node = true) : ¬ hist.Observed j := by
    obtain ⟨next, hnext, hfs⟩ := (point_pairs hist site j hn).stays caller hs hstay
    exact not_observed_of_nonentry hnext hfs
  unfold updatePlace at hu
  cases hb : beforeCallback hist.points entry.val v.path sel with
  | none =>
    rw [hb] at hu
    obtain ⟨frame, finished, _⟩ := hyps.frames hist hcov p entry.val v hr
      ⟨hp, hist.pt entry, getElem?_pt hist entry, hv, hstart, hk, hroot, hrun⟩
    exact noAfter hv hu.symm (finished_stays_of_quiet finished
      (hyps.entryNotCall _ frame) (hyps.entryNotFinish _ frame))
  | some pair =>
    rcases pair with ⟨sp, u⟩
    rw [hb] at hu
    change u = j.val at hu
    rcases loc hist entry v hv hstart hk hroot hrun sel sp u hb with
      ⟨site, caller, hsucc, hver, hspawn, hd, hkept⟩ | ⟨ret, heq, hcl⟩
    · rcases atEntry_cases hspawn hd with stay | ended
      · exact noAfter hver (hu.symm.trans hsucc) stay
      · rw [kept_not_endsOnCall hist site hver hkept] at ended
        cases ended
    · have eq : ret = j := Fin.ext (heq.trans hu)
      subst ret
      exact not_observed_of_closes hcl

/-- The callback placement is the remaining history fact for observed fee endpoints. -/
theorem feeObservedBoundary_of_callback (loc : BeforeCallbackLocated) : FeeObservedBoundaryStatement := by
  intro hyps hist hcov key side p j hr hp obs
  apply observed_fee_boundary_of_credits obs
  intro k pt hpt hpk hupd
  cases hv : pt.visit with
  | none => simp only [frameCredits, hv]
  | some v =>
    have hu : frameUpdate hist.points k v = j.val := by
      simpa only [updOf, hv, Option.map_some, Option.some.injEq] using hupd
    let entry : hist.Place := ⟨k, (List.getElem?_eq_some_iff.mp hpt).1⟩
    have hentry : hist.pt entry = pt := pt_of_getElem? hpt entry.isLt
    have hva : (hist.pt entry).visit = some v := hentry ▸ hv
    unfold frameCredits
    rw [hv]
    dsimp only
    split
    next active =>
      obtain ⟨hstart, hk, hroot, hrun, _⟩ := active
      rw [← hentry] at hroot
      have hnot {sel : Nat} (hs : updatePlace hist.points k v.path sel = j.val) :=
        updatePlace_not_observed loc hyps hr hcov (show p ≤ entry from hpk) hva hstart hk hroot hrun hs obs
      unfold frameUpdate at hu
      dsimp only at hu
      split
      next hs =>
        rw [ite_eq_left hs] at hu
        exact (hnot hu).elim
      next hs =>
        split
        next hd =>
          rw [ite_eq_right hs, ite_eq_left hd] at hu
          exact (hnot hu).elim
        next => rfl
    next => rfl

end Blanc.V4.Proof
