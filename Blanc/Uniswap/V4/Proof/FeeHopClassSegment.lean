import Blanc.Uniswap.V4.Proof.FeeHopClassOwnership

/-! Apply the fee laws to actual indexed segments, with the other entries excluded by ownership. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- Entries other than the owner contribute no credits in an indexed manager segment's
half-open history interval. -/
theorem frameCredits_other_empty_on_segment {hist : History} {p entry a b : hist.Place}
    {key : PoolKey} {side : Side} {v : Frame.Run.Visit} {i k d j : Nat} {pt : Point}
    (hyps : FeeHyps) (hr : ManagerRooted hist p) (hcov : UnderManagerForks hist)
    (hv : (hist.pt entry).visit = some v) (hs : v.frameStart = true)
    (hi : SegStart (Frame.Run.spine v.node.run) i) (hk : SegEnd (Frame.Run.spine v.node.run) i k)
    (hd : (spinePos v.node.run)[i]? = some d)
    (ha : a.val = entry.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) i)
    (hb : b.val = entry.val + d + (k - i))
    (hpt : hist.points[j]? = some pt) (hup : UpdIn hist.points p.val a.val b.val j pt)
    (hne : j ≠ entry.val) : frameCredits hist.points key side j pt = .ok [] := by
  classical
  by_contra hcredit
  obtain ⟨hc, u, hu, ulo, uhi⟩ := hup
  let candidate : hist.Place := ⟨j, (List.getElem?_eq_some_iff.mp hpt).1⟩
  let q : hist.Place := ⟨u, Nat.lt_trans uhi b.isLt⟩
  have hpoint : hist.pt candidate = pt := pt_of_getElem? hpt candidate.isLt
  have he := fee_credit_entry_on_manager_segment hyps hr hcov (show p ≤ candidate from hc)
    hv hs hi hk hd ha hb (show a ≤ q from ulo) (show q < b from uhi)
    (hpoint ▸ hu) (hpoint ▸ hcredit)
  exact hne (congrArg Fin.val he)

/-- An actual swap or donation segment with its update in the half-open interval satisfies the full
fee jump. The interval sum is identified using the actual history rather than a no-other-credit
premise. -/
theorem FeeSegmentLocation.update_feeJump {hist : History} {p entry a b r₁ r₂ : hist.Place}
    {v : Frame.Run.Visit} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    {key : PoolKey} {r : TickRange} {side : Side} {i k d : Nat}
    (located : FeeSegmentLocation hist p entry a b v n m) (hyps : FeeHyps)
    (prem : FeePremises hist key r p r₁ r₂) (ha : r₁ ≤ a) (hb : b ≤ r₂)
    (hstart : SegStart (Frame.Run.spine v.node.run) i) (hend : SegEnd (Frame.Run.spine v.node.run) i k)
    (hd : (spinePos v.node.run)[i]? = some d)
    (hA : a.val = entry.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) i)
    (hB : b.val = entry.val + d + (k - i))
    (hupdate : UpdIn hist.points p.val a.val b.val entry.val (hist.pt entry))
    (hid : (frameKey v.node).id = key.id)
    (hkind : (calldataSelector v.node.start.context.calldata = selSwap ∧ IsUpdateStart v.node selBeforeSwap prev n) ∨
      (calldataSelector v.node.start.context.calldata = selDonate ∧ IsUpdateStart v.node selBeforeDonate prev n)) :
    FeeJump hist key r side p.val a.val b.val := by
  have hnode (sel : Nat) : ∃ u, updateNode v.node sel = some u :=
    fee_updateNode_exists hyps prem.rooted prem.covered located.afterRoot located.visit located.frameStart
      located.kept located.rootCommits located.runs sel
  have hlocal : FeeCreditJump hist key r side entry a b := by
    rcases hkind with ⟨hsel, hs⟩ | ⟨hsel, hs⟩
    · obtain ⟨u, hu⟩ := hnode selBeforeSwap
      exact located.swap_credit hyps prem ha hb hsel hid hs hu
    · obtain ⟨u, hu⟩ := hnode selBeforeDonate
      exact located.donate_credit hyps prem hb hsel hid hs hu
  exact feeJump_of_one_credit located.link.le hupdate hlocal (fun j pt hp hu hne =>
    frameCredits_other_empty_on_segment hyps prem.rooted prem.covered located.visit located.frameStart
      hstart hend hd hA hB hp hu hne)

/-- A manager segment outside this pool's update start satisfies the neutral fee jump when its
own entry either updates elsewhere or has an empty credit outcome. -/
theorem FeeSegmentLocation.nonupdate_feeJump {hist : History} {p entry a b r₁ r₂ : hist.Place}
    {v : Frame.Run.Visit} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    {key : PoolKey} {r : TickRange} {side : Side} {i k d : Nat}
    (located : FeeSegmentLocation hist p entry a b v n m) (hyps : FeeHyps)
    (prem : FeePremises hist key r p r₁ r₂) (ha : r₁ ≤ a) (hb : b ≤ r₂)
    (hkept : (hist.pt b).kept = true)
    (hstart : SegStart (Frame.Run.spine v.node.run) i) (hend : SegEnd (Frame.Run.spine v.node.run) i k)
    (hd : (spinePos v.node.run)[i]? = some d)
    (hA : a.val = entry.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) i)
    (hB : b.val = entry.val + d + (k - i))
    (hst : SegStartAt v.node prev n) (hnot : ¬ IsUpdateSegment v.node prev n key)
    (prior : PriorFrameHashes v.node n (spanPre manager hist p a)) (coded : ManagerCoded hist a)
    (hown : UpdIn hist.points p.val a.val b.val entry.val (hist.pt entry) →
      frameCredits hist.points key side entry.val (hist.pt entry) = .ok []) :
    FeeJump hist key r side p.val a.val b.val := by
  apply feeJump_of_no_credits located.link.le (located.growth_unchanged hyps prem ha hb hkept hst hnot prior coded)
  intro j pt hp hu
  by_cases hne : j = entry.val
  · subst j
    rw [getElem?_pt hist entry, Option.some.injEq] at hp
    subst pt
    exact hown hu
  · exact frameCredits_other_empty_on_segment hyps prem.rooted prem.covered located.visit located.frameStart
      hstart hend hd hA hB hp hu hne

end Blanc.V4.Proof
