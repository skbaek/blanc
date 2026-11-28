import Blanc.Chain.SegmentScan
import Blanc.Uniswap.V4.Proof.SegmentAssembly
import Blanc.Uniswap.V4.Proof.SolvencyStep

/-! The scan and the ether ledger at the actual spine visits of a manager segment. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- The last place is a non-entry visit, whose spawn belongs to the enclosing manager frame. -/
theorem LocatedSegment.endVisit {hist : History} {p a b entry : hist.Place} {v : Frame.Run.Visit}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node} (h : LocatedSegment hist p a b entry v prev n m)
    (hab : a < b) :
    ∃ w, (hist.pt b).visit = some w ∧ w.frameStart = false ∧
      w.node.start.context = v.node.start.context ∧ spawnOf w = nodeSpawn m := by
  obtain ⟨i, k, d, placed⟩ := h.spine
  obtain ⟨_, _, d', hd', _, _, _, _, _, _, visits, _, _⟩ := segment_bridge hist entry v h.entryVisit
    h.entryStart i k placed.segStart placed.segEnd
  have same := Option.some.inj (hd'.symm.trans placed.offset)
  subst d'
  obtain ⟨pt, wherePt, visitPt, _⟩ := visits k m placed.segEnd.1 (le_refl _) placed.last
  rw [← placed.atEnd, getElem?_pt hist b, Option.some.injEq] at wherePt
  have hk : k ≠ 0 := by
    intro hz
    have hi : i = 0 := by have := placed.segEnd.1; omega
    have hd : d = 0 := Option.some.inj ((by rw [hi] at placed; exact placed.offset :
      (spinePos v.node.run)[0]? = some d).symm.trans (spinePos_zero v.node.run))
    have ha := placed.atStart
    have hb := placed.atEnd
    have hlt : a.val < b.val := hab
    omega
  refine ⟨spineVisit m v.path v.kept true v.enclosing k, wherePt ▸ visitPt, ?_,
    spine_context v.node.run m (List.mem_of_getElem? placed.last), rfl⟩
  simp only [spineVisit, ite_eq_right hk]

/-- Interior places are non-entry visits without a call. -/
theorem LocatedSegment.quietInside {hist : History} {p a b entry : hist.Place} {v : Frame.Run.Visit}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node} (h : LocatedSegment hist p a b entry v prev n m)
    {j : hist.Place} (ha : a < j) (hb : j < b) :
    ∃ w, (hist.pt j).visit = some w ∧ w.frameStart = false ∧ spawnOf w = none := by
  obtain ⟨i, k, d, placed⟩ := h.spine
  have hlo : entry.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) i < j.val := by
    rw [← placed.atStart]; exact ha
  have hhi : j.val < entry.val + d + (k - i) := by rw [← placed.atEnd]; exact hb
  obtain ⟨l, node, hil, hlk, hl0, hn, hv, hpos⟩ :=
    segment_interior_visit h.entryVisit h.entryStart placed.segStart placed.segEnd placed.offset hlo hhi
  have quiet : IsCallNode node = false := by
    rcases placed.segEnd.2.2 l node hil hlk hn with hquiet | ⟨rfl, hd⟩
    · exact (Bool.or_eq_false_iff.mp hquiet).1
    · have eq := Option.some.inj (hn.symm.trans placed.first)
      subst node
      have hAt := placed.doneAtStart hd
      have hlt : a.val < j.val := ha
      omega
  have hspawn : spawnOf (spineVisit node v.path v.kept true v.enclosing l) = none := by
    change nodeSpawn node = none
    unfold IsCallNode at quiet
    unfold nodeSpawn spawnOf bare
    cases hn : node.head <;> first | rfl | (rw [hn] at quiet; cases quiet)
  exact ⟨_, hv, by simp only [spineVisit, ite_eq_right hl0], hspawn⟩

/-- An arriving visit cannot be a restoration. -/
private theorem visit_not_restored {hist : History} {j : hist.Place} {w : Frame.Run.Visit}
    (hv : (hist.pt j).visit = some w) : (hist.pt j).restored = false := by
  apply Bool.eq_false_iff.mpr
  intro hr
  have shape := point_shape hist j
  rcases shape.restoredAt hr with close | outside
  · rw [shape.visitCloses w hv] at close
    cases close
  · rw [shape.visitFrame w hv] at outside
    cases outside

/-- The total token allowance and net loss across a manager segment, from the actual arrivals. -/
theorem LocatedSegment.tokenFall {hist : History} {p q a b entry : hist.Place} {v : Frame.Run.Visit}
    {c : Token} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (h : LocatedSegment hist p a b entry v prev n m) (hpa : p ≤ a) (hab : a < b) (hbq : b ≤ q)
    (honest : Token.HonestOn manager c hist p q) :
    ∃ f : Nat, inProgress hist c.addr (fun w => c.balance w manager) p b + f ≤
        inProgress hist c.addr (fun w => c.balance w manager) p a + openedAllow c.addr v.node.start.context (nodeSpawn m) ∧
      c.balance (hist.world a) manager ≤ c.balance (hist.world b) manager + f := by
  obtain ⟨endV, endVisit, _, endCtx, endSpawn⟩ := h.endVisit hab
  let u := openedAllow c.addr v.node.start.context (nodeSpawn m)
  obtain ⟨hallow, hbal⟩ := scan_interval_allowance honest hpa (le_of_lt hab) hbq (by
    intro j haj hjb
    rcases eq_or_lt_of_le hjb with rfl | hjb
    · exact visit_not_restored endVisit
    · obtain ⟨w, hw, _, _⟩ := h.quietInside haj hjb
      exact visit_not_restored hw) u (by
    intro j s haj hjb
    rcases eq_or_lt_of_le hjb with rfl | hjb
    · rw [ite_eq_left rfl]
      unfold pushedAllow
      rw [endVisit]
      dsimp only
      rw [endSpawn, endCtx]
      unfold u openedAllow
      cases nodeSpawn m with
      | none => exact le_refl _
      | some sp =>
        dsimp only
        rw [ite_eq_right c.addr_ne_zero]
        split
        · exact le_refl _
        · exact Nat.zero_le _
    · obtain ⟨w, hv, _, hs⟩ := h.quietInside haj hjb
      rw [ite_eq_right (ne_of_lt hjb)]
      unfold pushedAllow
      rw [hv]
      dsimp only
      rw [hs])
  change inProgress hist c.addr _ p b ≤ inProgress hist c.addr _ p a + u at hallow
  change inProgress hist c.addr _ p b + c.balance (hist.world a) manager ≤
    inProgress hist c.addr _ p a + c.balance (hist.world b) manager + u at hbal
  refine ⟨c.balance (hist.world a) manager - c.balance (hist.world b) manager, ?_, by omega⟩
  change inProgress hist c.addr _ p b + _ ≤ inProgress hist c.addr _ p a + u
  omega

/-- At the last place the only ether in flight is the value of that visit's new call. -/
theorem LocatedSegment.etherEnd {hist : History} {p a b entry : hist.Place} {v : Frame.Run.Visit}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node} (h : LocatedSegment hist p a b entry v prev n m)
    (hab : a < b) :
    etherInFlight hist b + etherSlack hist b = openedAllow 0 v.node.start.context (nodeSpawn m) := by
  obtain ⟨w, hv, hs, hc, hp⟩ := h.endVisit hab
  have run : RunsAs manager w.node.start.context = true := by rw [hc]; exact h.runsAs
  unfold etherInFlight etherSlack
  rw [hv]
  dsimp only
  rw [ite_eq_left run, ite_eq_right (fun hh => by rw [hs] at hh; exact Bool.false_ne_true hh.1), Nat.add_zero, hp]
  unfold openedAllow
  cases nodeSpawn m with
  | none => rfl
  | some sp => dsimp only; rw [ite_eq_left rfl]

/-- Native settle credit can use the value at the segment start only when it is the frame entry. -/
theorem LocatedSegment.etherCredit {hist : History} {p a b entry : hist.Place} {v : Frame.Run.Visit}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node} (h : LocatedSegment hist p a b entry v prev n m) :
    creditStatic v.node prev n (nodeWorldN n) (nodeWorldN m) 0 ≤ (etherSlack hist a : ℚ) := by
  unfold creditStatic
  have hx : ¬ ((0 : Address) ≠ 0 ∧ syncedCurrency (nodeWorldN n) = 0 ∧ syncedCurrency (nodeWorldN m) ≠ 0) :=
    fun hh => hh.1 rfl
  rw [ite_eq_right hx, add_zero]
  split
  · rename_i he
    have ha := h.atEntry he.2.1
    rw [ha]
    unfold etherSlack
    rw [h.entryVisit]
    dsimp only
    rw [ite_eq_left ⟨h.entryStart, h.runsAs⟩]
  · exact Nat.cast_nonneg _

end Blanc.V4.Proof
