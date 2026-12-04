import Blanc.Chain.EtherHistoryFrames
import Blanc.Uniswap.V4.Proof.EtherNextOuter
import Blanc.Uniswap.V4.Proof.NextWorldsReturn

/-! Ether accounting at the actual continuation, child entry and return inside a frame. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

private theorem EtherMove.of_quiet_target {a : Address} {p q : Point}
    (hf : pointEtherFlight a q = 0) (hs : pointEtherSlack a q = 0)
    (hb : bal p.world.state a ≤ bal q.world.state a) : EtherMove a p q := by
  unfold EtherMove
  rw [hf, hs]
  omega

private theorem history_visit_etherBound {hist : History} (hcov : UnderManagerForks hist) {p j : hist.Place}
    (hB : hist.EtherBelowFrom p) (hj : p ≤ j) {v : Frame.Run.Visit}
    (hv : (hist.pt j).visit = some v) : totalEther v.node.start.state.world.state < 2 ^ 256 := by
  have hw := visit_world hist j.val (hist.pt j) v (getElem?_pt hist j) hv
  rw [← hw]
  exact hist.totalEther_lt_of_le hcov.rules hB hj (.inl (visit_not_tip hv))

/-- Outside a manager segment, a visit that continues its own frame starts no manager
transfer and adds no entry slack. -/
theorem OtherConfig.ether_cont {hist : History} {p a b : hist.Place} (h : OtherConfig hist p a b)
    (hB : hist.EtherBelowFrom p) {v' : Frame.Run.Visit} (hv' : (hist.pt b).visit = some v')
    (hfs : v'.frameStart = false) : EtherMove manager (hist.pt a) (hist.pt b) := by
  have hother := h.not_manager_cont hv' hfs
  have hf : pointEtherFlight manager (hist.pt b) = 0 := by
    simp only [pointEtherFlight, hv', hother, Bool.false_eq_true, ↓reduceIte]
  have hs : pointEtherSlack manager (hist.pt b) = 0 := by
    simp only [pointEtherSlack, hv', hfs, Bool.false_eq_true, false_and, ↓reduceIte]
  apply EtherMove.of_quiet_target hf hs
  rcases h.pair.cont v' hv' hfs with ⟨v, hv, hctx, hcont⟩ | ⟨_, hw⟩
  · have hne : v.node.start.context.recipient ≠ manager := by
      intro hm
      rw [hctx, RunsAs, hm, beq_self_eq_true] at hother
      cases hother
    have ha := visit_world hist a.val (hist.pt a) v (getElem?_pt hist a) hv
    have hb := visit_world hist b.val (hist.pt b) v' (getElem?_pt hist b) hv'
    rw [ha, hb]
    rcases hcont with ⟨pc, st, hh, hst⟩ | ⟨f, res, pc, st, hh, hst⟩
    · rw [hst, next_node_balance hh]
    · rw [hst]
      exact callDone_balance_mono hh (hist.visit_noStateGas h.covered.noStateGas hv)
        (history_visit_etherBound h.covered hB h.pa hv) hne
  · rw [hw]

/-- Native entry accounts for the caller's in-flight value and the recipient's actual slack,
including self-transfers and rollbacks that occur after this edge. -/
theorem OtherConfig.ether_child {hist : History} {p a b : hist.Place} (h : OtherConfig hist p a b)
    (hB : hist.EtherBelowFrom p) {v : Frame.Run.Visit} (hv : (hist.pt a).visit = some v)
    {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State}
    (head : v.node.head = .callRan f cr raw pc s) : EtherMove manager (hist.pt a) (hist.pt b) := by
  obtain ⟨j, w, hj, hw, _, _, hstart, _⟩ := history_child_entry_at hv head h.kept
  have eq : j = b := Fin.ext (hj.trans h.next.symm)
  subst j
  have ha := visit_world hist a.val (hist.pt a) v (getElem?_pt hist a) hv
  have hb := visit_world hist b.val (hist.pt b) w (getElem?_pt hist b) hw
  rw [hstart] at hb
  obtain ⟨pending, hsp, he⟩ := callRan_entry_native head
  have hdelegate (ha : v.node.start.context.recipient = manager) :
      v.node.start.getOp ≠ some (.next (.message .delegatecall)) :=
    ((Owed.manager_code_at_or_after_root hist h.covered p a h.rooted h.pa).2 v hv (beq_iff_eq.mpr ha)).2.2.1
  have hmove := spawn_entry_balance_ledger hsp he (hist.visit_noStateGas h.covered.noStateGas hv)
    (history_visit_etherBound h.covered hB h.pa hv) hdelegate
  have hout : pointEtherFlight manager (hist.pt a) =
      (if v.node.start.context.recipient = manager then messageEther f.message else 0) := by
    simp only [pointEtherFlight, hv, spawnOf, head, RunsAs, beq_iff_eq, messageEther]
  have hquiet : pointEtherFlight manager (hist.pt b) = 0 := by
    unfold pointEtherFlight
    rw [hw]
    dsimp only
    split
    · rename_i hm
      rw [h.no_manager_spawn hw hm]
    · rfl
  have hin : pointEtherSlack manager (hist.pt b) ≤
      (if cr.context.recipient = manager then cr.context.value.toNat else 0) := by
    unfold pointEtherSlack
    rw [hw]
    dsimp only
    rw [hstart]
    split
    · rename_i hm
      rw [ite_eq_left (beq_iff_eq.mp hm.2)]
    · exact Nat.zero_le _
  unfold EtherMove
  rw [hout, hquiet, ha, hb]
  omega

/-- A committed nested return receives the native exit balance after any exact
SELFDESTRUCT credit, and has zero terms of its own. -/
theorem OtherConfig.ether_return {hist : History} {p a b : hist.Place} (h : OtherConfig hist p a b)
    (hB : hist.EtherBelowFrom p) (hcloses : (hist.pt b).closes = true) (hkept : (hist.pt b).kept = true) :
    EtherMove manager (hist.pt a) (hist.pt b) := by
  obtain ⟨v, caller, f, cr, out, raw, pc, st, hv, halt, call, cm, _, resumed⟩ :=
    history_committed_return h.next hcloses hkept h.notRestored
  have start := visit_world hist a.val (hist.pt a) v (getElem?_pt hist a) hv
  have hsafe (ha : v.node.start.context.recipient = manager) : v.node.start.getOp ≠ some (.halt .selfdestruct) :=
    ((Owed.manager_code_at_or_after_root hist h.covered p a h.rooted h.pa).2 v hv (beq_iff_eq.mpr ha)).2.1
  obtain ⟨_, hnovisit⟩ := exit_point_shape hist b.val (hist.pt b) (getElem?_pt hist b) hcloses
  apply EtherMove.of_marker hnovisit
  change bal (hist.world a).state manager ≤ bal (hist.world b).state manager
  change hist.world a = _ at start
  rw [start, resumed, callRan_return_balance call cm]
  exact finished_node_balance_mono (hist.visit_noStateGas h.covered.noStateGas hv)
    (history_visit_etherBound h.covered hB h.pa hv) hsafe halt

end Blanc.V4.Proof
