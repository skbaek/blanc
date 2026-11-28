import Blanc.Uniswap.V4.Proof.SolvencyStatements

/-!
# The solvency induction, conditional on the interface: what is proved (history part D)

Goal `blanc-uniswap-line-v1`, unit hist-d. Statements in `SolvencyStatements.lean`. Proved here:

* the base (`solvBase_token`, `solvBase_ether`), from H9's pieces (`BookFacts.lean`, `Root.lean`);
* the step from its three cases (`step_token_of_cases`, `step_ether_of_cases`);
* the induction from base and step (`induction_token_of_step`, `induction_ether_of_step`): from
  each boundary to the next, the last boundary before `b` being the greatest one;
* the targets from the induction and H4 (`solvent_of_induction`, `solvent_ether_of_induction`).

Not proved: the three step cases, H4, H6, and the owed facts (`OwedFacts`); see the report.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open Classical

/-! ## The base -/

/-- At a rooted place nothing counted as unposted is pending (no manager site is in the scan). -/
theorem effUnposted_root {hist : History} {p : hist.Place} (hr : ManagerRooted hist p) (tok : Address)
    (bal : World → Nat) (c : Address) : effUnposted hist tok bal p p c = 0 := by
  unfold effUnposted
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  have he' : e ∈ (scan hist tok bal p p).stack ++ (scan hist tok bal p p).closed := by
    rcases List.mem_append.mp he with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_of_mem_filter h)
  unfold pendingAmount
  dsimp only
  rw [ite_eq_left (scanQuietRoot hist tok bal p hr e he')]

/-- At a rooted place every transient word of the manager below `2^256` reads zero. -/
theorem tload_root {hist : History} {p : hist.Place} (hr : ManagerRooted hist p) {k : Nat}
    (hk : k < 2 ^ 256) : tload manager (hist.world p) k = 0 := hr.1.2.2 k hk

theorem hashSlot_lt (x : Bytes) (j : Nat) : hashSlot x j < 2 ^ 256 := Nat.mod_lt _ (by norm_num only)

/-- The lock facts at a rooted place: the count and every delta word read zero. -/
theorem lockFacts_root {hist : History} {p : hist.Place} (hr : ManagerRooted hist p) : LockFacts hist p p where
  count := by
    have h1 : deltaCount (hist.world p) = 0 := tload_root hr (Nat.mod_lt _ (by norm_num only))
    rw [h1]
    unfold nonzeroDeltas
    rw [List.filter_eq_nil_iff.mpr fun x _ => by
      rw [tload_root hr (hashSlot_lt x 0)]; exact fun h => (of_decide_eq_true h) rfl]
    rfl
  lockedZero := fun _ x _ => tload_root hr (hashSlot_lt x 0)

/-- **The base for a token** (`SolvBaseTokenStatement`). -/
theorem solvBase_token : SolvBaseTokenStatement := by
  intro hist c p hr
  refine ⟨fun _ _ _ => ⟨rfl, rfl⟩, lockFacts_root hr, fun _ => effUnposted_root hr _ _ _, emptyGhost, ?_, ?_, ?_⟩
  · rw [spanPre_root hr]; exact relOn_nil _ _
  · unfold lhsToken
    rw [spanPre_root hr, book_nil, effUnposted_root hr, inProgress_root hr]
    simp only [Int.cast_zero, Nat.cast_zero, add_zero]
    exact Nat.cast_nonneg _
  · intro hs
    rw [synced_root hr] at hs
    exact absurd hs.symm c.addr_ne_zero

/-- **The base for ether** (`SolvBaseEtherStatement`). -/
theorem solvBase_ether : SolvBaseEtherStatement := by
  intro hist p hr
  have hfl : etherInFlight hist p = 0 := by
    unfold etherInFlight
    rcases hv : (hist.pt p).visit with _ | v
    · rfl
    · dsimp only
      rw [root_not_manager hr hv]
      rfl
  have hsl : etherSlack hist p = 0 := by
    unfold etherSlack
    rcases hv : (hist.pt p).visit with _ | v
    · rfl
    · dsimp only
      rw [root_not_manager hr hv]
      exact ite_eq_right (fun h => absurd h.2 Bool.false_ne_true)
  refine ⟨fun _ _ _ => ⟨rfl, rfl⟩, lockFacts_root hr, fun _ => effUnposted_root hr _ _ _, emptyGhost, ?_, ?_⟩
  · rw [spanPre_root hr]; exact relOn_nil _ _
  · unfold lhsEther
    rw [spanPre_root hr, book_nil, effUnposted_root hr, hfl, hsl]
    simp only [Int.cast_zero, Nat.cast_zero, add_zero]
    exact Nat.cast_nonneg _

/-! ## The step from its cases -/

/-- The token step, from its three cases. -/
theorem step_token_of_cases (hs : StepSegmentTokenStatement) (hu : StepUndoTokenStatement)
    (ho : StepOtherTokenStatement) : StepTokenStatement := by
  intro hI hO hist c p q a b L
  by_cases hm : SameManagerFrame hist a b
  · exact hs hI hO hist c p q a b L hm
  · cases hr : (hist.pt b).restored
    · exact ho hI hO hist c p q a b L hm hr
    · exact hu hI hO hist c p q a b L hm hr

/-- The ether step, from its three cases. -/
theorem step_ether_of_cases (hs : StepSegmentEtherStatement) (hu : StepUndoEtherStatement)
    (ho : StepOtherEtherStatement) : StepEtherStatement := by
  intro hI hO hist p q a b L
  by_cases hm : SameManagerFrame hist a b
  · exact hs hI hO hist p q a b L hm
  · cases hr : (hist.pt b).restored
    · exact ho hI hO hist p q a b L hm hr
    · exact hu hI hO hist p q a b L hm hr

/-! ## The induction -/

/-- Below a boundary `b` after `p`, the greatest boundary at or after `p` is followed by `b`. -/
theorem exists_prev_boundary {hist : History} {p b : hist.Place} (hpb : p < b) (hb : Boundary hist p b) :
    ∃ a : hist.Place, p ≤ a ∧ a < b ∧ Boundary hist p a ∧ NextBoundary hist p a b := by
  let A : Finset hist.Place := Finset.univ.filter fun j => p ≤ j ∧ j < b ∧ Boundary hist p j
  have hpA : p ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl p, hpb, Or.inl rfl⟩
  have hne : A.Nonempty := ⟨p, hpA⟩
  have haA := (Finset.mem_filter.mp (A.max'_mem hne)).2
  refine ⟨A.max' hne, haA.1, haA.2.1, haA.2.2, haA.2.1, hb, fun j hj hjb hbj => ?_⟩
  have hjA : j ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans haA.1 (le_of_lt hj), hjb, hbj⟩
  exact absurd (A.le_max' j hjA) (not_le.mpr hj)

/-- **The token induction** from the base and the step. -/
theorem induction_token_of_step (hb : SolvBaseTokenStatement) (hs : StepTokenStatement) :
    SolvInductionTokenStatement := by
  intro hI hO hist c p q L hr _hpq hhon hsep b
  induction b using WellFoundedLT.induction with
  | _ b ih =>
    intro hpb hbq hbd
    rcases eq_or_lt_of_le hpb with heq | hlt
    · rw [← heq]; exact hb hist c p hr
    · obtain ⟨a, hpa, hab, had, hnext⟩ := exists_prev_boundary hlt hbd
      exact hs hI hO hist c p q a b L hr hpa had hnext hbq hhon hsep
        (ih a hab hpa (le_trans (le_of_lt hab) hbq) had)

/-- **The ether induction** from the base and the step. -/
theorem induction_ether_of_step (hb : SolvBaseEtherStatement) (hs : StepEtherStatement) :
    SolvInductionEtherStatement := by
  intro hI hO hist p q L hr _hpq heth hsep b
  induction b using WellFoundedLT.induction with
  | _ b ih =>
    intro hpb hbq hbd
    rcases eq_or_lt_of_le hpb with heq | hlt
    · rw [← heq]; exact hb hist p hr
    · obtain ⟨a, hpa, hab, had, hnext⟩ := exists_prev_boundary hlt hbd
      exact hs hI hO hist p q a b L hr hpa had hnext hbq heth hsep
        (ih a hab hpa (le_trans (le_of_lt hab) hbq) had)

/-! ## The targets -/

/-- **`v4_solvent` from the induction and H4**: at an observed locked `q` nothing is unposted and
every touched delta is zero, so the obligations are within the book, the book within the left side,
and the left side within the balance. -/
theorem solvent_of_induction (hI : SolvInductionTokenStatement) (h4 : ObligationsLeBookStatement) :
    SolventOfInterfaceStatement := by
  intro hif hO hist c p q hr hpq hobs hlock hhon holders positions hs
  have inv := hI hif hO hist c p q _ hr hpq hhon hs q hpq (le_refl q) (Or.inr (Or.inr hobs))
  obtain ⟨G, hrel, hle, -⟩ := inv.backed
  have hob := h4 hist c.addr p q holders positions G hr hpq hs inv.kept hrel (inv.lock.lockedZero hlock)
  have hu := inv.lockedQuiet hlock
  unfold lhsToken at hle
  rw [hu, Int.cast_zero, add_zero] at hle
  have h0 : (0 : ℚ) ≤ (inProgress hist c.addr (fun w => c.balance w manager) p q : ℚ) := Nat.cast_nonneg _
  have hq : (obligations (hist.world q) c.addr holders positions : ℚ) ≤ (c.balance (hist.world q) manager : ℚ) := by
    linarith
  exact_mod_cast hq

/-- **`v4_solvent_ether` from the induction and H4.** -/
theorem solvent_ether_of_induction (hI : SolvInductionEtherStatement) (h4 : ObligationsLeBookStatement) :
    SolventEtherOfInterfaceStatement := by
  intro hif hO hist p q hr hpq hobs hlock heth holders positions hs
  have inv := hI hif hO hist p q _ hr hpq heth hs q hpq (le_refl q) (Or.inr (Or.inr hobs))
  obtain ⟨G, hrel, hle⟩ := inv.backed
  have hob := h4 hist 0 p q holders positions G hr hpq hs inv.kept hrel (inv.lock.lockedZero hlock)
  have hu := inv.lockedQuiet hlock
  unfold lhsEther at hle
  rw [hu, Int.cast_zero, add_zero] at hle
  have h0 : (0 : ℚ) ≤ (etherInFlight hist q : ℚ) := Nat.cast_nonneg _
  have h1 : (0 : ℚ) ≤ (etherSlack hist q : ℚ) := Nat.cast_nonneg _
  have hq : (obligations (hist.world q) 0 holders positions : ℚ) ≤ (etherBalance (hist.world q) : ℚ) := by
    linarith
  exact_mod_cast hq

/-- **The token target from its parts**: base proved; the three step cases and H4 owed. -/
theorem solvent_of_parts (hs : StepSegmentTokenStatement) (hu : StepUndoTokenStatement)
    (ho : StepOtherTokenStatement) (h4 : ObligationsLeBookStatement) : SolventOfInterfaceStatement :=
  solvent_of_induction (induction_token_of_step solvBase_token (step_token_of_cases hs hu ho)) h4

/-- **The ether target from its parts.** -/
theorem solvent_ether_of_parts (hs : StepSegmentEtherStatement) (hu : StepUndoEtherStatement)
    (ho : StepOtherEtherStatement) (h4 : ObligationsLeBookStatement) : SolventEtherOfInterfaceStatement :=
  solvent_ether_of_induction (induction_ether_of_step solvBase_ether (step_ether_of_cases hs hu ho)) h4

end Blanc.V4.Proof
