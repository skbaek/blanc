import Blanc.Uniswap.V4.Proof.FeeHopClassAlignment
import Blanc.Uniswap.V4.Proof.FeeHopClassPath
import Blanc.Uniswap.V4.Proof.SegmentPriorHashes
import Blanc.Uniswap.V4.Proof.SegmentCover
import Blanc.Uniswap.V4.Proof.NextWorldsHistory

/-! Compose the ordinary jump laws below the frozen fee boundaries. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4
open Blanc.Lift.UniswapV4.PoolManager

private theorem ordinary_edges_overlap {hist : History} {p a b c d : hist.Place} {t : Nat}
    (ha : Boundary hist p a) (hc : Boundary hist p c)
    (hab : NextBoundary hist p a b) (hcd : NextBoundary hist p c d)
    (hla : a.val ≤ t) (hlc : c.val ≤ t) (hrb : t < b.val) (hrd : t < d.val) :
    a = c ∧ b = d := by
  have hsame : a = c := by
    rcases lt_trichotomy a c with h | h | h
    · exact (hab.2.2 c h (Nat.lt_of_le_of_lt hlc hrb) hc).elim
    · exact h
    · exact (hcd.2.2 a h (Nat.lt_of_le_of_lt hla hrd) ha).elim
  subst c
  refine ⟨rfl, ?_⟩
  rcases lt_trichotomy b d with h | h | h
  · exact (hcd.2.2 b hab.1 h hab.2.1).elim
  · exact h
  · exact (hab.2.2 d hcd.1 h hcd.2.1).elim

private theorem update_start_node_unique {F n m : Frame.Run.Node} {prev prev' : Option Frame.Run.Node}
    {sel : Nat} (h : IsUpdateStart F sel prev n) (h' : IsUpdateStart F sel prev' m) : n = m := by
  cases hc : beforeCall F sel with
  | none =>
    rw [IsUpdateStart, hc] at h h'
    exact h.2.trans h'.2.symm
  | some c =>
    cases hr : IsRanCall c with
    | false =>
      simp only [IsUpdateStart, hc, hr, Bool.false_eq_true, ↓reduceIte] at h h'
      exact h.2.trans h'.2.symm
    | true =>
      simp only [IsUpdateStart, hc, hr, ↓reduceIte] at h h'
      exact Frame.Run.Node.parentNext_unique h.2 h'.2

private theorem aligned_edge_of_update_start {hist : History} {p a b c d entry : hist.Place}
    {v : Frame.Run.Visit} {prev prevCore prev' : Option Frame.Run.Node} {n m n' m' : Frame.Run.Node}
    {sel : Nat}
    (h : LocatedSegment hist p a b entry v prev n m) (hn : NextBoundary hist p a b)
    (hb : Boundary hist p a) (hu : IsUpdateStart v.node sel prevCore n)
    (align : FeeUpdateSegment hist p entry c d v sel prev' n' m') : a = c ∧ b = d := by
  have eq := update_start_node_unique hu align.updateStart
  subst n'
  obtain ⟨i, k, off, hal⟩ := h.spine
  obtain ⟨j, l, off', har⟩ := align.spine
  have sameIndex := spine_index_unique v.node.run hal.first har.first
  have aEq : a = c := Fin.ext (by rw [hal.atStart, har.atStart, sameIndex])
  subst c
  exact ordinary_edges_overlap (t := a.val) hb align.located.startBoundary hn align.next
    le_rfl le_rfl hn.1 align.next.1

private theorem frameUpdate_eq {hist : History} {entry : hist.Place} {v : Frame.Run.Visit} {sel : Nat}
    (hsel : (calldataSelector v.node.start.context.calldata = selSwap ∧ sel = selBeforeSwap) ∨
      (calldataSelector v.node.start.context.calldata = selDonate ∧ sel = selBeforeDonate)) :
    frameUpdate hist.points entry.val v = updatePlace hist.points entry.val v.path sel := by
  unfold frameUpdate
  dsimp only
  rcases hsel with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · rw [ite_eq_left h]
  · have hn : calldataSelector v.node.start.context.calldata ≠ selSwap := by
      rw [h]
      decide +kernel
    rw [ite_eq_right hn, ite_eq_left h]

private theorem aligned_feeJump {hist : History} {p a b entry r₁ r₂ : hist.Place}
    {key : PoolKey} {r : TickRange} {side : Side} {v : Frame.Run.Visit} {sel : Nat}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (hyps : FeeHyps) (prem : FeePremises hist key r p r₁ r₂) (ha : r₁ ≤ a) (hb : b ≤ r₂)
    (align : FeeUpdateSegment hist p entry a b v sel prev n m)
    (hid : (frameKey v.node).id = key.id)
    (hsel : (calldataSelector v.node.start.context.calldata = selSwap ∧ sel = selBeforeSwap) ∨
      (calldataSelector v.node.start.context.calldata = selDonate ∧ sel = selBeforeDonate)) :
    FeeJump hist key r side p.val a.val b.val := by
  obtain ⟨i, k, off, hsp⟩ := align.spine
  have hu : UpdIn hist.points p.val a.val b.val entry.val (hist.pt entry) := by
    refine ⟨align.located.afterRoot, updatePlace hist.points entry.val v.path sel, ?_, align.updateBounds⟩
    rw [updOf, align.located.visit, Option.map_some, frameUpdate_eq hsel]
  apply align.located.update_feeJump hyps prem ha hb hsp.segStart hsp.segEnd hsp.offset hsp.atStart hsp.atEnd hu hid
  rcases hsel with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · exact .inl ⟨h, align.updateStart⟩
  · exact .inr ⟨h, align.updateStart⟩

private theorem restored_storage {hist : History} {p a b : hist.Place}
    (hr : ManagerRooted hist p) (hp : p ≤ a) (ha : Boundary hist p a)
    (hn : NextBoundary hist p a b) (hrest : (hist.pt b).restored = true) :
    ∀ k, sload manager (hist.world b) k = sload manager (hist.world a) k := by
  cases hc : (hist.pt b).closes with
  | false =>
    obtain ⟨_, _, hw⟩ := rollback_site hr hp ha hn hc hrest
    rw [hw]
    intro
    rfl
  | true =>
    obtain ⟨w, f, cr, raw, pc, st, hv, hhead, hcommits, hkeep, hwa, hwb, _, _⟩ :=
      undo_site hr hp ha hn hc hrest
    have hs := (undo_accounts_all hist a b w f cr raw pc st hv hhead hcommits hkeep hwa hwb).2 manager
    intro
    unfold sload
    rw [hs.1]

private theorem neutral_of_storage {hist : History} {p a b : hist.Place}
    {key : PoolKey} {r : TickRange} {side : Side} (hab : a ≤ b)
    (hw : ∀ k, sload manager (hist.world b) k = sload manager (hist.world a) k)
    (hc : ∀ j pt, hist.points[j]? = some pt → UpdIn hist.points p.val a.val b.val j pt →
      frameCredits hist.points key side j pt = .ok []) :
    FeeJump hist key r side p.val a.val b.val := by
  apply feeJump_of_no_credits hab _ hc
  unfold growthAt
  rw [worldAt_place, worldAt_place]
  exact feeGrowthInsideAt_congr hw _ _ _ _

private theorem ordinary_feeJump {hist : History} {p a b r₁ r₂ : hist.Place}
    {key : PoolKey} {r : TickRange} {side : Side}
    (stored : ManagerStoredCodeStatement) (worlds : NextWorldsStatement)
    (hyps : FeeHyps) (prem : FeePremises hist key r p r₁ r₂) (ha : r₁ ≤ a) (hb : b ≤ r₂)
    (hA : Boundary hist p a) (hn : NextBoundary hist p a b) :
    FeeJump hist key r side p.val a.val b.val := by
  classical
  have hpa := le_trans prem.le₁ ha
  by_cases active : ∃ e : hist.Place, UpdIn hist.points p.val a.val b.val e.val (hist.pt e) ∧
      frameCredits hist.points key side e.val (hist.pt e) ≠ .ok []
  · obtain ⟨entry, ⟨hp, j, hj, hlo, hhi⟩, hcredit⟩ := active
    obtain ⟨v, hv, hs, hk, hc, rm, hid, kind⟩ := eligible_of_frameCredits_ne_empty hcredit
    have hup : frameUpdate hist.points entry.val v = j := by
      simpa only [updOf, hv, Option.map_some, Option.some.injEq] using hj
    have hcase (sel : Nat) (hknd : (calldataSelector v.node.start.context.calldata = selSwap ∧ sel = selBeforeSwap) ∨
        (calldataSelector v.node.start.context.calldata = selDonate ∧ sel = selBeforeDonate)) :
        FeeJump hist key r side p.val a.val b.val := by
      obtain ⟨c, d, prev, n, m, align⟩ := fee_updateSegment hyps prem.rooted prem.covered hp hv hs hk hc rm sel
      have ht : updatePlace hist.points entry.val v.path sel = j := (frameUpdate_eq hknd).symm.trans hup
      have bounds := align.updateBounds
      rw [ht] at bounds
      obtain ⟨ea, eb⟩ := ordinary_edges_overlap hA align.located.startBoundary hn align.next
        hlo bounds.1 hhi bounds.2
      subst c
      subst d
      exact aligned_feeJump hyps prem ha hb align hid hknd
    rcases kind with ⟨h, _⟩ | h
    · exact hcase selBeforeSwap (.inl ⟨h, rfl⟩)
    · exact hcase selBeforeDonate (.inr ⟨h, rfl⟩)
  have empty : ∀ j pt, hist.points[j]? = some pt → UpdIn hist.points p.val a.val b.val j pt →
      frameCredits hist.points key side j pt = .ok [] := by
    intro j pt hj hu
    by_contra h
    let e : hist.Place := ⟨j, (List.getElem?_eq_some_iff.mp hj).1⟩
    have he : hist.pt e = pt := pt_of_getElem? hj e.isLt
    exact active ⟨e, he ▸ hu, he ▸ h⟩
  cases hres : (hist.pt b).restored with
  | true => exact neutral_of_storage hn.1.le (restored_storage prem.rooted hpa hA hn hres) empty
  | false =>
    by_cases same : SameManagerFrame hist a b
    · obtain ⟨entry, v, prev, n, m, located⟩ := segLink_of_same_manager prem.covered prem.rooted hpa hA hn hres same
        (Owed.manager_frames Owed.manager_code_statement) hyps.entryNotCall
        (fun _ hF => managerFrame_resume_not_call hF)
      have hflags := located.entryKept
      rw [(point_shape hist entry).visitKept v located.entryVisit, Bool.and_eq_true_iff] at hflags
      obtain ⟨i, k, off, sp⟩ := located.spine
      obtain ⟨_, _, off', hoff, hend, _⟩ :=
        segment_bridge hist entry v located.entryVisit located.entryStart i k sp.segStart sp.segEnd
      rw [sp.offset, Option.some.injEq] at hoff
      subst off'
      have hentryA : entry ≤ a := by have h := sp.atStart; change entry.val ≤ a.val; omega
      have hloc : FeeSegmentLocation hist p entry a b v n m :=
        ⟨located.fromRoot, hentryA, located.entryVisit, located.entryStart, hflags.1, hflags.2,
          located.runsAs, boundary_kept prem.rooted hA, hA, located.finish, located.link,
          ⟨k, off + (k - i), sp.last, hend, by rw [← Nat.add_assoc]; exact sp.atEnd⟩⟩
      have hstarts : ∃ prevCore, SegStartAt v.node prevCore n := by
        rcases located.start with h | h | ⟨_, hn, hd⟩
        · exact ⟨prev, .inl h⟩
        · exact ⟨prev, .inr (.inl h)⟩
        · exact ⟨none, .inr (.inr ⟨rfl, hn, hd⟩)⟩
      obtain ⟨prevCore, hst⟩ := hstarts
      by_cases isUpdate : IsUpdateSegment v.node prevCore n key
      · obtain ⟨hid, hkind⟩ := isUpdate
        have hcase (sel : Nat) (hstart : IsUpdateStart v.node sel prevCore n)
            (hsel : (calldataSelector v.node.start.context.calldata = selSwap ∧ sel = selBeforeSwap) ∨
              (calldataSelector v.node.start.context.calldata = selDonate ∧ sel = selBeforeDonate)) :
            FeeJump hist key r side p.val a.val b.val := by
          obtain ⟨c, d, pre', n', m', align⟩ := fee_updateSegment hyps prem.rooted prem.covered located.fromRoot located.entryVisit
            located.entryStart hflags.1 hflags.2 located.runsAs sel
          obtain ⟨ha', hb'⟩ := aligned_edge_of_update_start located hn hA hstart align
          subst c
          subst d
          exact aligned_feeJump hyps prem ha hb align hid hsel
        rcases hkind with ⟨hsel, hst⟩ | ⟨hsel, hst⟩
        · exact hcase selBeforeSwap hst (.inl ⟨hsel, rfl⟩)
        · exact hcase selBeforeDonate hst (.inr ⟨hsel, rfl⟩)
      · exact hloc.nonupdate_feeJump hyps prem ha hb (boundary_kept prem.rooted hn.2.1) sp.segStart sp.segEnd
          sp.offset sp.atStart sp.atEnd hst isUpdate located.priorSpineHashes
          (stored hist prem.covered p a prem.rooted hpa) (empty _ _ (getElem?_pt hist entry))
    · have next := next_boundary_succ prem.rooted hn hres same
      have config : OtherConfig hist p a b := ⟨prem.covered, prem.rooted, hpa, hA, next, hres, same⟩
      rcases worlds hist p a b config (stored hist prem.covered p a prem.rooted hpa) with ⟨hw, _⟩ | ⟨_, _, hw, _, _⟩
      · exact neutral_of_storage hn.1.le hw.1 empty
      · exact neutral_of_storage hn.1.le hw empty

/-- The fee-hop law follows by composing the actual ordinary edges. -/
theorem feeHop_of_nextWorlds (worlds : NextWorldsStatement) : FeeHopStatement := by
  intro hyps hist key r side p r₁ r₂ prem t t' ht htt' ht' ha hb hno
  let a : hist.Place := ⟨t, ha.1⟩
  let b : hist.Place := ⟨t', hb.1⟩
  have hpa : p ≤ a := le_trans prem.le₁ ht
  obtain ⟨ba, _, cuts, _⟩ := fee_hop_ordinary_path hyps prem.rooted prem.covered hpa (show a < b from htt') ha hb hno
  have go {q : hist.Place}
      (steps : Relation.ReflTransGen (fun x y : hist.Place =>
        a ≤ x ∧ y ≤ b ∧ NextBoundary hist p x y) a q) :
      Boundary hist p q ∧ FeeJump hist key r side p.val a.val q.val := by
    induction steps with
    | refl => exact ⟨ba, feeJump_refl hist key r side p.val a.val⟩
    | tail steps last ih =>
      obtain ⟨hal, hbb, hn⟩ := last
      exact ⟨hn.2.1, feeJump_trans ih.2
        (ordinary_feeJump Owed.manager_stored_code_statement worlds hyps prem
          (le_trans ht hal) (le_trans hbb ht') ih.1 hn)⟩
  exact (go cuts).2

/-- The frozen fee-hop law for actual histories. -/
theorem feeHop : FeeHopStatement :=
  feeHop_of_nextWorlds nextWorlds_history

end Blanc.V4.Proof
