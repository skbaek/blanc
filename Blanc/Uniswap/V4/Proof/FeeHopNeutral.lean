import Blanc.Uniswap.V4.Proof.FeeHopReduction
import Blanc.Uniswap.V4.Proof.SolvencyStepAssembly
import Blanc.Uniswap.V4.Proof.SolvencyUndo

/-! Neutral fee hops at ordinary successor steps and restored execution intervals. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- An update index that lies at an unkept point cannot contribute frozen credits. -/
theorem frameCredits_empty_of_unkept_update {hist : History} {p q : hist.Place}
    {key : PoolKey} {side : Side} {j : Nat} {pt : Point}
    (hyps : FeeHyps) (hr : ManagerRooted hist p) (hp : p.val ≤ j)
    (hpt : hist.points[j]? = some pt) (hupd : updOf hist.points j pt = some q.val)
    (hnotKept : (hist.pt q).kept = false) :
    frameCredits hist.points key side j pt = .ok [] := by
  apply frameCredits_empty_of_no_swap_or_donate
  intro v hv hstart hk hroot hruns _
  let entry : hist.Place := ⟨j, (List.getElem?_eq_some_iff.mp hpt).1⟩
  have hentry := pt_of_getElem? hpt entry.isLt
  have hv' : (hist.pt entry).visit = some v := hentry ▸ hv
  have hroot' : (hist.pt entry).rootCommits = true := hentry ▸ hroot
  have hfin : frameUpdate hist.points entry.val v = q.val := by
    simpa only [updOf, hv, Option.map_some, Option.some.injEq] using hupd
  obtain ⟨hmanager, _, _⟩ := hyps.frames hist p j v hr ⟨hp, pt, hpt, hv, hstart, hk, hroot, hruns⟩
  have impossible (sel : Nat) (he : updatePlace hist.points entry.val v.path sel = q.val) : False := by
    obtain ⟨u, hu⟩ := fee_updateNode_exists hyps hr hp hv' hstart hk hroot' hruns sel
    obtain ⟨q', hq', _, hkeep⟩ := updatePlace_world_kept_of_updateNode hv' hstart hk hroot'
      (hyps.entryNotCall v.node hmanager) hu
    have hq : q' = q := Fin.ext (hq'.trans he)
    rw [hq, hnotKept] at hkeep
    cases hkeep
  have hswap : calldataSelector v.node.start.context.calldata ≠ selSwap := by
    intro hs
    exact impossible selBeforeSwap (by simpa only [frameUpdate, hs, ↓reduceIte] using hfin)
  refine ⟨hswap, fun hd => impossible selBeforeDonate ?_⟩
  unfold frameUpdate at hfin
  dsimp only at hfin
  rw [ite_eq_right hswap, ite_eq_left hd] at hfin
  exact hfin

private theorem growthAt_eq_of_words {hist : History} {a b : hist.Place}
    {key : PoolKey} {r : TickRange} {side : Side}
    (hw : ∀ k, sload manager (hist.world b) k = sload manager (hist.world a) k) :
    growthAt hist key r side b.val = growthAt hist key r side a.val := by
  unfold growthAt
  rw [worldAt_place, worldAt_place]
  exact feeGrowthInsideAt_congr hw _ _ _ _

/-- A single successor with unchanged words contributes no credits at its starting fee boundary. -/
theorem feeJump_at_successor {hist : History} {p a b : hist.Place}
    {key : PoolKey} {r : TickRange} {side : Side}
    (hn : b.val = a.val + 1) (ha : FeeBoundary hist key side p.val a.val)
    (hw : ∀ k, sload manager (hist.world b) k = sload manager (hist.world a) k) :
    FeeJump hist key r side p.val a.val b.val := by
  apply feeJump_of_no_credits (by omega) (growthAt_eq_of_words hw)
  intro j pt hpt hup
  obtain ⟨hp, u, hu, hua, hub⟩ := hup
  have eq : u = a.val := by omega
  rw [eq] at hu
  exact ha.2.2.2 j pt hpt hp hu

/-- An actual nonrestored continuation of a different frame is a neutral fee hop by J1. -/
theorem feeJump_other_continuation {hist : History} {p a b : hist.Place}
    {key : PoolKey} {r : TickRange} {side : Side}
    (cfg : OtherConfig hist p a b) (ha : FeeBoundary hist key side p.val a.val)
    (hc : ManagerCoded hist a) {v : Frame.Run.Visit}
    (hv : (hist.pt b).visit = some v) (hfs : v.frameStart = false) :
    FeeJump hist key r side p.val a.val b.val := by
  have hw := (cfg.worlds_cont hc hv hfs).1.1
  exact feeJump_at_successor cfg.next ha hw

/-- A return boundary and the caller visit immediately after it have the same world. If the
return is a fee boundary, this step contributes no update. -/
theorem feeJump_after_return {hist : History} {p a b : hist.Place}
    {key : PoolKey} {r : TickRange} {side : Side} {v : Frame.Run.Visit}
    (hn : b.val = a.val + 1) (ha : FeeBoundary hist key side p.val a.val)
    (hc : (hist.pt a).closes = true) (hv : (hist.pt b).visit = some v) (hs : v.frameStart = false) :
    FeeJump hist key r side p.val a.val b.val := by
  obtain ⟨_, hnone⟩ := exit_point_shape hist a.val (hist.pt a) (getElem?_pt hist a) hc
  rcases (point_pairs hist a b hn).cont v hv hs with ⟨w, hw, _⟩ | ⟨_, hworld⟩
  · rw [hnone] at hw
    cases hw
  · apply feeJump_at_successor hn ha
    intro k
    change sload manager (hist.pt b).world k = sload manager (hist.pt a).world k
    rw [hworld]

private theorem feeJump_unkept_interval {hist : History} {p a b : hist.Place}
    {key : PoolKey} {r : TickRange} {side : Side}
    (hyps : FeeHyps) (hr : ManagerRooted hist p) (hab : a < b)
    (ha : FeeBoundary hist key side p.val a.val)
    (hun : ∀ q : hist.Place, a < q → q < b → (hist.pt q).kept = false)
    (hw : ∀ k, sload manager (hist.world b) k = sload manager (hist.world a) k) :
    FeeJump hist key r side p.val a.val b.val := by
  apply feeJump_of_no_credits (le_of_lt hab) (growthAt_eq_of_words hw)
  intro j pt hpt hUpd
  obtain ⟨hp, u, hu, hlo, hhi⟩ := hUpd
  by_cases he : u = a.val
  · rw [he] at hu
    exact ha.2.2.2 j pt hpt hp hu
  · let q : hist.Place := ⟨u, Nat.lt_trans hhi b.isLt⟩
    have hqlo : a < q := by
      change a.val < u
      omega
    exact frameCredits_empty_of_unkept_update hyps hr hp hpt hu (hun q hqlo hhi)

/-- The actual call and restored return form a neutral fee hop. The open interval consists of
unkept child events, and H7 supplies the caller's original persistent words. -/
theorem feeJump_restored_child {hist : History} {p a b : hist.Place}
    {key : PoolKey} {r : TickRange} {side : Side}
    (hyps : FeeHyps) (hr : ManagerRooted hist p)
    (ha : FeeBoundary hist key side p.val a.val) (hnext : NextBoundary hist p a b)
    (hc : (hist.pt b).closes = true) (hres : (hist.pt b).restored = true) :
    FeeJump hist key r side p.val a.val b.val := by
  obtain ⟨site, v, f, cr, raw, pc, st, hsite, hv, hhead, hf, ks, hw, _, hbetween, _⟩ :=
    undo_scan manager 0 etherBalance p.val hist b hc hres (boundary_kept hr hnext.2.1)
  have siteBoundary : Boundary hist p site := by
    right
    left
    refine ⟨ks, ?_⟩
    unfold Named
    split
    · trivial
    · refine Or.inr (Or.inr ⟨v, hv, Or.inr (Or.inl ?_)⟩)
      rw [spawnOf, hhead]
      rfl
  have eq : a = site := by
    apply le_antisymm
    · by_contra hn
      have hf := (hbetween a (not_le.mp hn) hnext.1).1
      rw [ha.2.1 (hist.pt a) (getElem?_pt hist a)] at hf
      cases hf
    · by_contra hn
      exact hnext.2.2 site (not_le.mp hn) hsite siteBoundary
  subst site
  have hwa := visit_world hist a.val (hist.pt a) v (getElem?_pt hist a) hv
  have storage := (undo_accounts_all hist a b v f cr raw pc st hv hhead hf ks hwa hw).2 manager
  apply feeJump_unkept_interval hyps hr hsite ha (fun q hq₁ hq₂ => (hbetween q hq₁ hq₂).1)
  intro k
  unfold sload
  rw [storage.1]

/-- A failed root's rollback is a neutral fee hop from its own starting point. The two endpoints
have the same world and every intervening point is unkept. -/
theorem feeJump_root_rollback {hist : History} {p a b : hist.Place}
    {key : PoolKey} {r : TickRange} {side : Side}
    (hyps : FeeHyps) (hr : ManagerRooted hist p)
    (ha : FeeBoundary hist key side p.val a.val) (hnext : NextBoundary hist p a b)
    (hc : (hist.pt b).closes = false) (hres : (hist.pt b).restored = true) :
    FeeJump hist key r side p.val a.val b.val := by
  obtain ⟨i, pt, hi, hpt, ⟨_, hframe, _, hk, hw, _, _, _⟩, hbetween⟩ :=
    rollback_fits hist b.val (hist.pt b) (getElem?_pt hist b) hres hc
  let site : hist.Place := ⟨i, (List.getElem?_eq_some_iff.mp hpt).1⟩
  have atSite := pt_of_getElem? hpt site.isLt
  have siteBoundary : Boundary hist p site := by
    right
    left
    refine ⟨atSite ▸ hk, ?_⟩
    unfold Named
    rw [atSite, hframe]
    trivial
  have unkept : ∀ q : hist.Place, site < q → q < b → (hist.pt q).kept = false := by
    intro q hlo hhi
    obtain ⟨pq, hpq, hno, _⟩ := hbetween q.val hlo hhi
    rw [getElem?_pt hist q, Option.some.injEq] at hpq
    exact hpq ▸ hno
  have eq : a = site := by
    apply le_antisymm
    · by_contra hn
      have hf := unkept a (not_le.mp hn) hnext.1
      rw [ha.2.1 (hist.pt a) (getElem?_pt hist a)] at hf
      cases hf
    · by_contra hn
      exact hnext.2.2 site (not_le.mp hn) hi siteBoundary
  apply feeJump_unkept_interval hyps hr hnext.1 ha (fun q hlo hhi => unkept q (eq ▸ hlo) hhi)
  intro k
  have hw' : hist.world a = hist.world b := by
    unfold History.world
    rw [eq, atSite, hw]
  rw [hw']

end Blanc.V4.Proof
