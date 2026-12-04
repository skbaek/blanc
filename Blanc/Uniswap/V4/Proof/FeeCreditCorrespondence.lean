import Blanc.Uniswap.V4.Proof.FeeAccrualHistoryFacts
import Blanc.Uniswap.V4.Proof.FeeCallbackLocationUpdate

/-! Match the computed credits of actual history visits to the range's change across their update segments. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- The contribution of one entry to the jump across its update segment. -/
def FeeCreditJump (hist : History) (key : PoolKey) (r : TickRange) (side : Side)
    (entry a b : hist.Place) : Prop :=
  ∃ cs, frameCredits hist.points key side entry.val (hist.pt entry) = .ok cs ∧
    growthAt hist key r side b.val =
      (growthAt hist key r side a.val + gainOf r (.ok cs)) % 2 ^ 256

/-- The reader is empty if its visit fails one of the eligibility tests or has a different selector. -/
theorem frameCredits_empty_of_no_swap_or_donate {pts : List Point} {pt : Point} {j : Nat}
    {key : PoolKey} {side : Side}
    (h : ∀ v, pt.visit = some v →
      v.frameStart = true → v.kept = true → pt.rootCommits = true →
      RunsAs manager v.node.start.context = true → (frameKey v.node).id = key.id →
      calldataSelector v.node.start.context.calldata ≠ selSwap ∧
      calldataSelector v.node.start.context.calldata ≠ selDonate) :
    frameCredits pts key side j pt = .ok [] := by
  unfold frameCredits
  cases hv : pt.visit with
  | none => rfl
  | some v =>
    dsimp only
    split
    next active =>
      obtain ⟨hs, hd⟩ := h v hv active.1 active.2.1 active.2.2.1 active.2.2.2.1 active.2.2.2.2
      rw [ite_eq_right hs, ite_eq_right hd]
    next => rfl

private theorem gainOf_steps (r : TickRange) (u : Nat) (cs : List Blanc.CL.StepCredit) :
    gainOf r (.ok (cs.map fun c => ⟨u, c.tick, c.growth.toNat⟩)) =
      Blanc.CL.creditsIn r.lo r.hi cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [Blanc.CL.creditsIn_cons, List.map_cons]
    by_cases h : r.Contains c.tick
    · have h' : (r.lo : Int) ≤ c.tick ∧ c.tick < (r.hi : Int) := h
      simp only [gainOf, List.filter_cons, decide_eq_true h, ↓reduceIte, List.map_cons, List.sum_cons, h']
      exact congrArg (c.growth.toNat + ·) ih
    · have h' : ¬ ((r.lo : Int) ≤ c.tick ∧ c.tick < (r.hi : Int)) := h
      simp only [gainOf, List.filter_cons, decide_eq_false h, ↓reduceIte, h', Nat.zero_add]
      exact ih

private theorem gainOf_one (r : TickRange) (c : Credit) :
    gainOf r (.ok [c]) = if r.Contains c.tick then c.growth else 0 := by
  by_cases h : r.Contains c.tick
  · simp only [gainOf, List.filter_cons, List.filter_nil, decide_eq_true h, ↓reduceIte,
      ite_eq_left h, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  · simp only [gainOf, List.filter_cons, List.filter_nil, decide_eq_false h, Bool.false_eq_true,
      ↓reduceIte, ite_eq_right h, List.map_nil, List.sum_nil]

private theorem growthAt_node {hist : History} {a : hist.Place} {n : Frame.Run.Node}
    {key : PoolKey} {r : TickRange} {side : Side} (h : hist.world a = nodeWorldN n) :
    growthAt hist key r side a.val = feeGrowthInsideAt (nodeWorldN n) key side.idx r.lo r.hi := by
  unfold growthAt
  rw [worldAt_place, h]

/-- The swap law's successful evaluation computes the frozen credits at the historical update place,
on the paying side. On the other side it computes the empty contribution. -/
theorem swap_feeCreditJump {hist : History} {p entry a b : hist.Place}
    {v : Frame.Run.Visit} {n m u : Frame.Run.Node} {key : PoolKey} {r : TickRange} {side : Side}
    (hv : (hist.pt entry).visit = some v) (hstart : v.frameStart = true) (hk : v.kept = true)
    (hroot : (hist.pt entry).rootCommits = true) (hruns : RunsAs manager v.node.start.context = true)
    (hmanager : ManagerFrame v.node) (hsel : calldataSelector v.node.start.context.calldata = selSwap)
    (hid : (frameKey v.node).id = key.id) (hu : updateNode v.node selBeforeSwap = some u)
    (link : SegLink hist p a b n m) {q : Blanc.CL.SwapParams} {res : Blanc.CL.SwapResult}
    (hq : swapParams v.node.start.context.calldata key ((beforeSpawn v.node selBeforeSwap).map (·.result)) = some q)
    (hres : Blanc.CL.swap (poolView (nodeWorldN u) key) q = .ok res)
    (hjump : ∀ i, feeGrowthInsideAt (nodeWorldN m) key i r.lo r.hi =
      (feeGrowthInsideAt (nodeWorldN n) key i r.lo r.hi +
        if i = paidOf v.node.start.context.calldata then Blanc.CL.creditsIn r.lo r.hi res.credits else 0)
        % 2 ^ 256) :
    FeeCreditJump hist key r side entry a b := by
  obtain ⟨atUpdate, hupdate, hworld⟩ := manager_updatePlace_world_of_updateNode hv hstart hk hroot hmanager hu
  have hw : worldAt hist.points (updatePlace hist.points entry.val v.path selBeforeSwap) = nodeWorldN u := by
    rw [← hupdate, worldAt_place]
    exact hworld
  have hbefore := manager_beforeSpawn_of_history hv hstart hmanager selBeforeSwap
  have hcredit :
      frameCredits hist.points key side entry.val (hist.pt entry) =
        if side.idx = paidOf v.node.start.context.calldata then .ok (res.credits.map fun c =>
          ⟨updatePlace hist.points entry.val v.path selBeforeSwap, c.tick, c.growth.toNat⟩) else .ok [] := by
    unfold frameCredits
    rw [hv]
    dsimp only
    rw [ite_eq_left ⟨hstart, hk, hroot, hruns, hid⟩, ite_eq_left hsel]
    by_cases hpaid : side.idx = paidOf v.node.start.context.calldata
    · have hs : ¬ (paidOf v.node.start.context.calldata ≠ side.idx) := fun h => h hpaid.symm
      unfold paidOf at hs
      rw [ite_eq_right hs, ite_eq_left hpaid]
      rw [hbefore, hq]
      simp only [Blanc.CL.swapCredits, hw, hres, Blanc.CL.Outcome.map]
    · have hs : paidOf v.node.start.context.calldata ≠ side.idx := fun e => hpaid e.symm
      unfold paidOf at hs
      rw [ite_eq_left hs, ite_eq_right hpaid]
  have ha := growthAt_node (key := key) (r := r) (side := side) link.worldA
  have hb := growthAt_node (key := key) (r := r) (side := side) link.worldB
  by_cases hp : side.idx = paidOf v.node.start.context.calldata
  · rw [ite_eq_left hp] at hcredit
    refine ⟨_, hcredit, ?_⟩
    rw [ha, hb, gainOf_steps, hjump, ite_eq_left hp]
  · rw [ite_eq_right hp] at hcredit
    refine ⟨[], hcredit, ?_⟩
    rw [ha, hb, hjump, ite_eq_right hp]
    rfl

/-- The donation law computes the one credit on the chosen side at the actual update world. -/
theorem donate_feeCreditJump {hist : History} {p entry a b : hist.Place}
    {v : Frame.Run.Visit} {n m u : Frame.Run.Node} {key : PoolKey} {r : TickRange} {side : Side}
    (hv : (hist.pt entry).visit = some v) (hstart : v.frameStart = true) (hk : v.kept = true)
    (hroot : (hist.pt entry).rootCommits = true) (hruns : RunsAs manager v.node.start.context = true)
    (hmanager : ManagerFrame v.node) (hsel : calldataSelector v.node.start.context.calldata = selDonate)
    (hid : (frameKey v.node).id = key.id) (hu : updateNode v.node selBeforeDonate = some u)
    (link : SegLink hist p a b n m) {cr : Blanc.CL.StepCredit}
    (hcr : Blanc.CL.donateCredit (poolView (nodeWorldN u) key) (calldataWord v.node.start.context.calldata 5)
      (calldataWord v.node.start.context.calldata 6) side.idx = some cr)
    (hjump : feeGrowthInsideAt (nodeWorldN m) key side.idx r.lo r.hi =
      (feeGrowthInsideAt (nodeWorldN n) key side.idx r.lo r.hi +
        if r.Contains cr.tick then cr.growth.toNat else 0) % 2 ^ 256) :
    FeeCreditJump hist key r side entry a b := by
  obtain ⟨atUpdate, hupdate, hworld⟩ :=
    manager_updatePlace_world_of_updateNode hv hstart hk hroot hmanager hu
  have hw : worldAt hist.points (updatePlace hist.points entry.val v.path selBeforeDonate) = nodeWorldN u := by
    rw [← hupdate, worldAt_place]
    exact hworld
  let c : Credit := ⟨updatePlace hist.points entry.val v.path selBeforeDonate, cr.tick, cr.growth.toNat⟩
  refine ⟨[c], ?_, ?_⟩
  · have hne : calldataSelector v.node.start.context.calldata ≠ selSwap := by
      rw [hsel]
      decide +kernel
    unfold frameCredits
    rw [hv]
    dsimp only
    rw [ite_eq_left ⟨hstart, hk, hroot, hruns, hid⟩, ite_eq_right hne, ite_eq_left hsel, hw, hcr]
  · rw [growthAt_node link.worldA, growthAt_node link.worldB, gainOf_one]
    exact hjump

end Blanc.V4.Proof
