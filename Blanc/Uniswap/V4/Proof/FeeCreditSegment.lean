import Blanc.Uniswap.V4.Proof.FeeCreditCorrespondence
import Blanc.Chain.RecipientsFacts

/-! Supply the fee segment laws from an actual kept manager frame and its history prefixes. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

private theorem spine_offsets_mono {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) {i k d e : Nat} (hi : (spinePos t)[i]? = some d)
    (hk : (spinePos t)[k]? = some e) (hik : i ≤ k) : d ≤ e := by
  induction k generalizing e with
  | zero =>
    have eq : i = 0 := Nat.eq_zero_of_le_zero hik
    rw [eq, hk, Option.some.injEq] at hi
    exact Nat.le_of_eq hi.symm
  | succ k ih =>
    by_cases eq : i = k + 1
    · rw [eq, hk, Option.some.injEq] at hi
      exact Nat.le_of_eq hi.symm
    · have hk' : k < (spinePos t).length := by
        have h := (List.getElem?_eq_some_iff.mp hk).1
        omega
      have hn' : k < (Frame.Run.spine t).length := by rw [← spinePos_length]; exact hk'
      let offset := (spinePos t)[k]
      let n := (Frame.Run.spine t)[k]
      have hprev : (spinePos t)[k]? = some offset := List.getElem?_eq_getElem hk'
      have hn : (Frame.Run.spine t)[k]? = some n := List.getElem?_eq_getElem hn'
      have hlow := ih hprev (by omega)
      have hf := (spine_events t [] true true [] 0 k n offset hn hprev).2 e hk
      have hhigh : offset ≤ e := by
        cases hr : IsRanCall n with
        | false => rw [hf.1 hr]; omega
        | true => have h := (hf.2 hr).1; omega
      exact le_trans hlow hhigh

/-- The whole spine prefix to a segment end is covered by the finite hash prefix of the history,
even when previous calls ran code and inserted other frames' events. -/
theorem framePrefix_preimages {hist : History} {p entry b : hist.Place} {v : Frame.Run.Visit}
    {m : Frame.Run.Node} {k e : Nat}
    (hv : (hist.pt entry).visit = some v) (hstart : v.frameStart = true)
    (hruns : RunsAs manager v.node.start.context = true) (hpe : p ≤ entry)
    (hm : (Frame.Run.spine v.node.run)[k]? = some m) (he : (spinePos v.node.run)[k]? = some e)
    (hb : b.val = entry.val + e) :
    ∀ x ∈ segPreN v.node m, x ∈ spanPre manager hist p b := by
  intro x hx
  obtain ⟨n, hmem, hhash⟩ := List.mem_filterMap.mp hx
  have hlen := spine_drop_length v.node.run hm
  have hk := (List.getElem?_eq_some_iff.mp hm).1
  unfold segNodes at hmem
  rw [hlen, show (Frame.Run.spine v.node.run).length - ((Frame.Run.spine v.node.run).length - k) + 1 =
    k + 1 by omega] at hmem
  obtain ⟨i, hi, hn⟩ := List.mem_take_iff_getElem.mp hmem
  have hib : i < (Frame.Run.spine v.node.run).length := Nat.lt_of_lt_of_le hi (Nat.min_le_right ..)
  have hik : i ≤ k := by
    have h := Nat.lt_of_lt_of_le hi (Nat.min_le_left ..)
    omega
  have hn' : (Frame.Run.spine v.node.run)[i]? = some n := (List.getElem?_eq_getElem hib).trans (congrArg some hn)
  obtain ⟨len, placed, _⟩ := spine_bridge hist entry.val (hist.pt entry) v (getElem?_pt hist entry) hv hstart
  have hip : i < (spinePos v.node.run).length := by rw [len]; exact hib
  let d := (spinePos v.node.run)[i]
  have hd : (spinePos v.node.run)[i]? = some d := List.getElem?_eq_getElem hip
  have hde := spine_offsets_mono v.node.run hd he hik
  obtain ⟨pt, atPt, hat, _⟩ := placed i n d hn' hd
  have hpeq : p.val ≤ entry.val := hpe
  have hctx := spine_context v.node.run n (List.mem_of_getElem? hn')
  unfold spanPre
  apply List.mem_filterMap.mpr
  refine ⟨(pt, entry.val + d), List.mem_filter.mpr ⟨List.mk_mem_zipIdx_iff_getElem?.mpr atPt, ?_⟩, ?_⟩
  · exact decide_eq_true (show p.val ≤ entry.val + d ∧ entry.val + d ≤ b.val by omega)
  · change (match pt.visit with
      | some w => if RunsAs manager w.node.start.context = true then hashedAt? w else none
      | none => none) = some x
    rw [hat]
    change (if RunsAs manager n.start.context = true
      then hashedAt? (spineVisit n v.path v.kept true v.enclosing i) else none) = some x
    rw [hctx, ite_eq_left hruns]
    exact hhash

/-- Actual history positions and nodes of an update candidate. The end index identifies the full
parent-spine prefix used by the two fee laws. -/
structure FeeSegmentLocation (hist : History) (p entry a b : hist.Place) (v : Frame.Run.Visit)
    (n m : Frame.Run.Node) : Prop where
  afterRoot : p ≤ entry
  afterEntry : entry ≤ a
  visit : (hist.pt entry).visit = some v
  frameStart : v.frameStart = true
  kept : v.kept = true
  rootCommits : (hist.pt entry).rootCommits = true
  runs : RunsAs manager v.node.start.context = true
  startKept : (hist.pt a).kept = true
  startBoundary : Boundary hist p a
  finish : SegEndN n m
  link : SegLink hist p a b n m
  finishIndex : ∃ k e : Nat, (Frame.Run.spine v.node.run)[k]? = some m ∧ (spinePos v.node.run)[k]? = some e ∧
    b.val = entry.val + e

private theorem FeeSegmentLocation.managerFacts {hist : History} {p entry a b : hist.Place}
    {v : Frame.Run.Visit} {n m : Frame.Run.Node} (h : FeeSegmentLocation hist p entry a b v n m)
    (hyps : FeeHyps) (hr : ManagerRooted hist p) (hcov : UnderManagerForks hist) :
    ManagerFrame v.node ∧ RecipientOK v.node.start ∧ Frame.rawFinished v.node.exit = true ∧
      AllStaticProtectedKept v.node ∧ FrameSized v.node := by
  obtain ⟨hmanager, hfin, hstatic⟩ :=
    hyps.frames hist hcov p entry.val v hr
      ⟨h.afterRoot, hist.pt entry, getElem?_pt hist entry, h.visit, h.frameStart, h.kept, h.rootCommits, h.runs⟩
  exact ⟨hmanager, history_recipients hist entry v h.visit, hfin, hstatic, hyps.sized hist hcov p entry v hr
    h.afterRoot h.visit h.frameStart h.runs⟩

/-- The history's world at the frame's entry place is the world of its entry node. -/
private theorem FeeSegmentLocation.entryWorld {hist : History} {p entry a b : hist.Place}
    {v : Frame.Run.Visit} {n m : Frame.Run.Node} (h : FeeSegmentLocation hist p entry a b v n m) :
    hist.world entry = nodeWorldN v.node := by
  obtain ⟨_, placed, _⟩ := spine_bridge hist entry.val (hist.pt entry) v (getElem?_pt hist entry)
    h.visit h.frameStart
  obtain ⟨pt, hpt, _, hw, _⟩ := placed 0 v.node 0 (spine_zero v.node.run) (spinePos_zero v.node.run)
  rw [Nat.add_zero, getElem?_pt hist entry, Option.some.injEq] at hpt
  change (hist.pt entry).world = _
  rw [hpt]
  exact hw

private theorem seed_members (key : PoolKey) (r : TickRange) :
    key.idPre ∈ (feeSeeds key r).toList ∧ poolPre key ∈ (feeSeeds key r).toList ∧
      tickPre key r.lo ∈ (feeSeeds key r).toList ∧ tickPre key r.hi ∈ (feeSeeds key r).toList := by
  simp only [feeSeeds, Finset.mem_toList, Finset.mem_insert, Finset.mem_singleton, true_or, or_true, and_self]

/-- The finite hash premise over the given history supplies separation and H2 freshness at the
frame's actual entry, against every preimage of its spine up to the update segment's end. -/
theorem FeeSegmentLocation.frameAntecedents {hist : History} {p entry a b q : hist.Place}
    {v : Frame.Run.Visit} {n m : Frame.Run.Node} {key : PoolKey} {r : TickRange}
    (h : FeeSegmentLocation hist p entry a b v n m) (hyps : FeeHyps) (hr : ManagerRooted hist p)
    (hcov : UnderManagerForks hist) (hapart : HashesApart hist p q (feeSeeds key r)) (hbq : b ≤ q) :
    PreApart (seeded hist p (feeSeeds key r) entry ++ segPreN v.node m ++ constantPres) ∧
      FreshZero (seeded hist p (feeSeeds key r) entry) (segPreN v.node m) (nodeWorldN v.node) := by
  obtain ⟨k, e, hm, he, hb⟩ := h.finishIndex
  have prefixHashes := framePrefix_preimages h.visit h.frameStart h.runs h.afterRoot hm he hb
  have heq := le_trans h.afterEntry (le_trans h.link.le hbq)
  have hobserved : hist.Observed entry := .inr ⟨v, h.visit, h.frameStart, h.kept, h.rootCommits⟩
  have hkept := hyps.unattributed hist hcov p q (feeSeeds key r) hr hapart entry h.afterRoot heq (Or.inr (Or.inr hobserved))
  have entryWorld := h.entryWorld
  refine ⟨preApart_sub (preApart_seeded hapart hbq) ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · apply List.mem_append_left
      rcases List.mem_append.mp hx with hx | hx
      · rw [seeded] at hx ⊢
        exact (List.mem_append.mp hx).elim (List.mem_append_left _)
          (fun hs => List.mem_append_right _ (spanPre_mono manager hist (le_trans h.afterEntry h.link.le) x hs))
      · exact List.mem_append_right _ (prefixHashes x hx)
    · exact List.mem_append_right _ hx
  · intro x hx hf hc j hj
    rw [← entryWorld]
    exact freshZero_at hist p entry q (feeSeeds key r) hr h.afterRoot heq hapart hkept x
      (List.mem_append_left _ (spanPre_mono manager hist hbq x (prefixHashes x hx)))
      (fun hs => hf (List.mem_append_right _ hs)) hc j hj

/-- The fee swap law on the actual segment, with the seeded ghost and range initialization obtained
at the segment's starting place. -/
theorem FeeSegmentLocation.swap_credit {hist : History} {p entry a b r₁ r₂ : hist.Place}
    {v : Frame.Run.Visit} {prev : Option Frame.Run.Node} {n m u : Frame.Run.Node} {key : PoolKey}
    {r : TickRange} {side : Side} (h : FeeSegmentLocation hist p entry a b v n m) (hyps : FeeHyps)
    (prem : FeePremises hist key r p r₁ r₂) (ha : r₁ ≤ a) (hb : b ≤ r₂)
    (hsel : calldataSelector v.node.start.context.calldata = selSwap) (hid : (frameKey v.node).id = key.id)
    (hst : IsUpdateStart v.node selBeforeSwap prev n) (hu : updateNode v.node selBeforeSwap = some u) :
    FeeCreditJump hist key r side entry a b := by
  obtain ⟨hm, hrec, hfin, hstatic, hsz⟩ := h.managerFacts hyps prem.rooted prem.covered
  obtain ⟨hapart, hfresh⟩ := h.frameAntecedents hyps prem.rooted prem.covered prem.apart hb
  let L := feeSeeds key r
  let S := seeded hist p L entry
  let S' := spanPre manager hist p a ++ L.toList
  have hpa := le_trans h.afterRoot h.afterEntry
  have haq := le_trans h.link.le hb
  obtain ⟨G, hghost⟩ := hyps.ghost hist prem.covered p r₂ L prem.rooted prem.apart a hpa haq h.startBoundary
  rw [h.link.worldA] at hghost
  obtain ⟨hlo, hhi⟩ := prem.ticks a ha haq h.startKept
  rw [h.link.worldA] at hlo hhi
  obtain ⟨hk, hpool, hseedLo, hseedHi⟩ := seed_members key r
  obtain ⟨G₀, hghost₀⟩ := hyps.ghost hist prem.covered p r₂ L prem.rooted prem.apart entry h.afterRoot
    (le_trans h.afterEntry haq) (Or.inr (Or.inr (.inr ⟨v, h.visit, h.frameStart, h.kept, h.rootCommits⟩)))
  rw [h.entryWorld] at hghost₀
  obtain ⟨q, hq, res, hres, hjump⟩ := hyps.swapLaw v.node S S' (spanPre manager hist p entry ++ L.toList)
    prev n m u G G₀ key r
    hm hrec hfin hstatic hsz hsel hid hst h.finish hu hapart hfresh
    (List.mem_append_left _ hk) (List.mem_append_left _ hseedLo) (List.mem_append_left _ hseedHi)
    (List.mem_append_right _ hk) (List.mem_append_right _ hpool) (List.mem_append_right _ hseedLo)
    (List.mem_append_right _ hseedHi) hghost
    (List.mem_append_right _ hk) (List.mem_append_right _ hpool) hghost₀ hlo hhi
  exact swap_feeCreditJump h.visit h.frameStart h.kept h.rootCommits h.runs hm hsel hid hu h.link hq hres hjump

/-- The fee donation law on the actual segment, under the given history's finite hash premise. -/
theorem FeeSegmentLocation.donate_credit {hist : History} {p entry a b r₁ r₂ : hist.Place}
    {v : Frame.Run.Visit} {prev : Option Frame.Run.Node} {n m u : Frame.Run.Node} {key : PoolKey}
    {r : TickRange} {side : Side} (h : FeeSegmentLocation hist p entry a b v n m) (hyps : FeeHyps)
    (prem : FeePremises hist key r p r₁ r₂) (hb : b ≤ r₂)
    (hsel : calldataSelector v.node.start.context.calldata = selDonate) (hid : (frameKey v.node).id = key.id)
    (hst : IsUpdateStart v.node selBeforeDonate prev n) (hu : updateNode v.node selBeforeDonate = some u) :
    FeeCreditJump hist key r side entry a b := by
  obtain ⟨hm, hrec, hfin, hstatic, hsz⟩ := h.managerFacts hyps prem.rooted prem.covered
  obtain ⟨hapart, hfresh⟩ := h.frameAntecedents hyps prem.rooted prem.covered prem.apart hb
  obtain ⟨_, _, hseedLo, hseedHi⟩ := seed_members key r
  obtain ⟨cr, hcr, hjump⟩ := hyps.donateLaw v.node (seeded hist p (feeSeeds key r) entry) prev n m u key r
    hm hrec hfin hstatic hsz hsel hid hst h.finish hu hapart hfresh
    (List.mem_append_left _ hseedLo) (List.mem_append_left _ hseedHi) side.idx
  exact donate_feeCreditJump h.visit h.frameStart h.kept h.rootCommits h.runs hm hsel hid hu h.link hcr hjump


/-- A kept manager segment that is not the chosen pool's update segment keeps the range growth.
The ghost and all four liquidity reads come from the two history places. -/
theorem FeeSegmentLocation.growth_unchanged {hist : History} {p entry a b r₁ r₂ : hist.Place}
    {v : Frame.Run.Visit} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    {key : PoolKey} {r : TickRange} {side : Side} (h : FeeSegmentLocation hist p entry a b v n m)
    (hyps : FeeHyps) (prem : FeePremises hist key r p r₁ r₂) (ha : r₁ ≤ a) (hb : b ≤ r₂)
    (hkept : (hist.pt b).kept = true) (hst : SegStartAt v.node prev n)
    (hnot : ¬ IsUpdateSegment v.node prev n key)
    (prior : PriorFrameHashes v.node n (spanPre manager hist p a)) (coded : ManagerCoded hist a) :
    growthAt hist key r side b.val = growthAt hist key r side a.val := by
  obtain ⟨hm, _, hfin, hstatic, hsz⟩ := h.managerFacts hyps prem.rooted prem.covered
  let L := feeSeeds key r
  let S := spanPre manager hist p a ++ L.toList
  have hpa := le_trans h.afterRoot h.afterEntry
  have haq := le_trans h.link.le hb
  have hwords := hyps.unattributed hist prem.covered p r₂ L prem.rooted prem.apart a hpa haq h.startBoundary
  obtain ⟨hapart, hfresh, _, _⟩ := h.link.antecedents prem.rooted hpa hb prem.apart hwords
  have hperm : ∀ x, x ∈ S ↔ x ∈ seeded hist p L a := by
    intro x
    unfold S seeded
    rw [List.mem_append, List.mem_append, or_comm]
  have hapart' : PreApart (S ++ segPreN n m ++ constantPres) := preApart_sub hapart fun x hx => by
    simp only [List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl ((hperm x).1 hx))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  have hfresh' : FreshZero S (segPreN n m) (nodeWorldN n) :=
    fun x hx hs => hfresh x hx (fun hm => hs ((hperm x).2 hm))
  obtain ⟨G, hghost⟩ := hyps.ghost hist prem.covered p r₂ L prem.rooted prem.apart a hpa haq h.startBoundary
  rw [h.link.worldA] at hghost
  obtain ⟨alo, ahi⟩ := prem.ticks a ha haq h.startKept
  obtain ⟨blo, bhi⟩ := prem.ticks b (le_trans ha h.link.le) hb hkept
  rw [h.link.worldA] at alo ahi
  rw [h.link.worldB] at blo bhi
  obtain ⟨hk, hp, hlo, hhi⟩ := seed_members key r
  have hpid : key.idPre ∈ S := List.mem_append_right _ hk
  have hbase : poolPre key ∈ S := List.mem_append_right _ hp
  unfold growthAt
  rw [worldAt_place, worldAt_place, h.link.worldA, h.link.worldB]
  have code := coded.size_ne
  rw [h.link.worldA] at code
  exact hyps.growth v.node S prev n m G hm hfin hstatic hsz hst h.finish
    (fun P hp x hx => List.mem_append_left _ (prior P hp x hx)) code hapart' hfresh' hghost
    key r side.idx hnot (mem_poolKeysOf_iff.mpr ⟨hpid, hbase⟩) hbase
    (List.mem_append_right _ hlo) (List.mem_append_right _ hhi)
    alo ahi blo bhi

end Blanc.V4.Proof
