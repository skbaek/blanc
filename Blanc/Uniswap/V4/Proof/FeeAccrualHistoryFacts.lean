import Blanc.Uniswap.V4.Proof.FeeCallbackLocation
import Blanc.Uniswap.V4.Proof.NextWorldsHistory
import Blanc.Uniswap.V4.Proof.HistoryKeepsPrice
import Blanc.Uniswap.V4.Proof.OwedFrames
import Blanc.Uniswap.V4.Proof.OwedCodeHistory
import Blanc.Uniswap.V4.Proof.OwedSizes
import Blanc.Lift.UniswapV4.PoolManager.FeeWalkFacts
import Blanc.Lift.UniswapV4.PoolManager.FeeSwapKeyFacts

/-!
# Fee accrual (F11): the composition of the hops (history part E2)

Goal `blanc-uniswap-line-v1`, episode mac-uni-hist-e2-20261128. Proves
`feeHistory_of_hops : FeeObservedBoundaryStatement → FeeHopStatement → FeeHistoryStatement`: the
strong induction over boundaries from `r₁` to `r₂` (each hop to the next boundary is a
`FeeJump`, and jumps compose), then the frozen form (the credits' `seqOutcomes` is `ok` when every
credit is, its sum is the gains', and a frame updating at the boundary `r₁` adds nothing).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open Classical
open Blanc.Lift.UniswapV4.PoolManager

/-! ## Sums over filters -/

theorem sum_filter_split {α : Type} (L : List α) (g : α → Nat) (P Q R : α → Prop)
    [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hR : ∀ x ∈ L, R x ↔ P x ∨ Q x) (hPQ : ∀ x ∈ L, P x → ¬ Q x) :
    ((L.filter fun x => decide (R x)).map g).sum =
      ((L.filter fun x => decide (P x)).map g).sum + ((L.filter fun x => decide (Q x)).map g).sum := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have ih' := ih (fun y hy => hR y (List.mem_cons_of_mem _ hy))
      (fun y hy => hPQ y (List.mem_cons_of_mem _ hy))
    have hx := hR x List.mem_cons_self
    have hpq := hPQ x List.mem_cons_self
    rw [List.filter_cons, List.filter_cons, List.filter_cons]
    by_cases hp : P x
    · have hr : R x := hx.2 (Or.inl hp)
      rw [if_pos (decide_eq_true hr), if_pos (decide_eq_true hp), if_neg (by
        rw [decide_eq_true_iff]; exact hpq hp)]
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih']
      omega
    · by_cases hq : Q x
      · have hr : R x := hx.2 (Or.inr hq)
        rw [if_pos (decide_eq_true hr), if_neg (by rw [decide_eq_true_iff]; exact hp),
          if_pos (decide_eq_true hq)]
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih']
        omega
      · have hr : ¬ R x := fun h => (hx.1 h).elim hp hq
        rw [if_neg (by rw [decide_eq_true_iff]; exact hr), if_neg (by rw [decide_eq_true_iff]; exact hp),
          if_neg (by rw [decide_eq_true_iff]; exact hq)]
        exact ih'

theorem sum_filter_zero {α : Type} (L : List α) (g : α → Nat) (P : α → Prop) [DecidablePred P]
    (h : ∀ x ∈ L, P x → g x = 0) : ((L.filter fun x => decide (P x)).map g).sum = 0 := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [List.filter_cons]
    by_cases hp : P x
    · rw [if_pos (decide_eq_true hp), List.map_cons, List.sum_cons, ih', h x List.mem_cons_self hp]
    · rw [if_neg (by rw [decide_eq_true_iff]; exact hp)]
      exact ih'

theorem sum_filter_congr {α : Type} (L : List α) (g : α → Nat) (P Q : α → Prop) [DecidablePred P]
    [DecidablePred Q] (h : ∀ x ∈ L, P x ↔ Q x) :
    ((L.filter fun x => decide (P x)).map g).sum = ((L.filter fun x => decide (Q x)).map g).sum := by
  have e : (L.filter fun x => decide (P x)) = (L.filter fun x => decide (Q x)) :=
    List.filter_congr fun x hx => by rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff]; exact h x hx
  rw [e]

/-! ## Jumps compose -/

theorem growthAt_lt (hist : History) (key : PoolKey) (r : TickRange) (side : Side) (j : Nat) :
    growthAt hist key r side j < 2 ^ 256 := feeGrowthInsideAt_lt _ _ _ _ _

theorem feeJump_refl (hist : History) (key : PoolKey) (r : TickRange) (side : Side) (p t : Nat) :
    FeeJump hist key r side p t t := by
  have h0 : gainIn hist key r side p t t = 0 :=
    sum_filter_zero _ _ _ fun x _ hx => absurd hx (by
      rintro ⟨-, u, -, h1, h2⟩; omega)
  refine ⟨Nat.le_refl t, fun j pt _ hx => absurd hx (by rintro ⟨-, u, -, h1, h2⟩; omega), ?_⟩
  rw [h0, Nat.add_zero, Nat.mod_eq_of_lt (growthAt_lt hist key r side t)]

theorem gainIn_split (hist : History) (key : PoolKey) (r : TickRange) (side : Side) (p : Nat)
    {a b c : Nat} (hab : a ≤ b) (hbc : b ≤ c) :
    gainIn hist key r side p a c = gainIn hist key r side p a b + gainIn hist key r side p b c := by
  unfold gainIn
  refine sum_filter_split _ _ _ _ _ (fun x _ => ⟨?_, ?_⟩) (fun x _ h1 h2 => ?_)
  · rintro ⟨hp, u, hu, h1, h2⟩
    by_cases hb : u < b
    · exact Or.inl ⟨hp, u, hu, h1, hb⟩
    · exact Or.inr ⟨hp, u, hu, by omega, h2⟩
  · rintro (⟨hp, u, hu, h1, h2⟩ | ⟨hp, u, hu, h1, h2⟩)
    · exact ⟨hp, u, hu, h1, by omega⟩
    · exact ⟨hp, u, hu, by omega, h2⟩
  · obtain ⟨-, u, hu, -, hlt⟩ := h1
    obtain ⟨-, u', hu', hge, -⟩ := h2
    rw [hu] at hu'
    cases hu'
    omega

theorem feeJump_trans {hist : History} {key : PoolKey} {r : TickRange} {side : Side} {p t t' t'' : Nat}
    (h₁ : FeeJump hist key r side p t t') (h₂ : FeeJump hist key r side p t' t'') :
    FeeJump hist key r side p t t'' := by
  obtain ⟨le₁, ok₁, g₁⟩ := h₁
  obtain ⟨le₂, ok₂, g₂⟩ := h₂
  refine ⟨Nat.le_trans le₁ le₂, fun j pt hj hx => ?_, ?_⟩
  · obtain ⟨hp, u, hu, h1, h2⟩ := hx
    by_cases hb : u < t'
    · exact ok₁ j pt hj ⟨hp, u, hu, h1, hb⟩
    · exact ok₂ j pt hj ⟨hp, u, hu, by omega, h2⟩
  · rw [g₂, g₁, gainIn_split hist key r side p le₁ le₂, Nat.mod_add_mod, Nat.add_assoc]

/-! ## The telescoping -/

theorem telescope (hyps : FeeHyps) (hhop : FeeHopStatement) {hist : History} {key : PoolKey}
    {r : TickRange} {side : Side} {p r₁ r₂ : hist.Place} (hP : FeePremises hist key r p r₁ r₂)
    (hb₂ : FeeBoundary hist key side p.val r₂.val) :
    ∀ n t, r₂.val - t = n → r₁.val ≤ t → t ≤ r₂.val → FeeBoundary hist key side p.val t →
      FeeJump hist key r side p.val t r₂.val := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t hn ht₁ ht₂ hbt
    by_cases he : t = r₂.val
    · rw [he]; exact feeJump_refl _ _ _ _ _ _
    · have hex : ∃ s, t < s ∧ FeeBoundary hist key side p.val s := ⟨r₂.val, by omega, hb₂⟩
      let s := Nat.find hex
      have hs : t < s ∧ FeeBoundary hist key side p.val s := Nat.find_spec hex
      have hs₂ : s ≤ r₂.val := Nat.find_min' hex ⟨by omega, hb₂⟩
      have hmin : ∀ s', t < s' → s' < s → ¬ FeeBoundary hist key side p.val s' :=
        fun s' h1 h2 hb => Nat.find_min hex h2 ⟨h1, hb⟩
      have hj := hhop hyps hist key r side p r₁ r₂ hP t s ht₁ hs.1 hs₂ hbt hs.2 hmin
      exact feeJump_trans hj (ih (r₂.val - s) (by omega) s rfl (by omega) hs₂ hs.2)

/-! ## The frozen form -/

theorem seqOutcomes_ok (r : TickRange) :
    ∀ os : List (Blanc.CL.Outcome (List Credit)), (∀ o ∈ os, ∃ cs, o = .ok cs) →
      ∃ cs, seqOutcomes os = .ok cs ∧ gainOf r (.ok cs) = (os.map (gainOf r)).sum
  | [], _ => ⟨[], rfl, rfl⟩
  | o :: os, h => by
    obtain ⟨c, rfl⟩ := h o List.mem_cons_self
    obtain ⟨cs, e, g⟩ := seqOutcomes_ok r os fun o' ho' => h o' (List.mem_cons_of_mem _ ho')
    refine ⟨c ++ cs, ?_, ?_⟩
    · show (seqOutcomes os).map (c ++ ·) = _
      rw [e]; rfl
    · rw [List.map_cons, List.sum_cons, ← g]
      show gainOf r (.ok (c ++ cs)) = gainOf r (.ok c) + gainOf r (.ok cs)
      simp only [gainOf, List.filter_append, List.map_append, List.sum_append]

theorem worldAt_place (hist : History) (q : hist.Place) : worldAt hist.points q.val = hist.world q := by
  unfold worldAt History.world
  rw [getElem?_pt]

theorem updatesBetween_iff (pts : List Point) (a b j : Nat) (pt : Point) :
    UpdatesBetween pts a b j pt ↔ ∃ u, updOf pts j pt = some u ∧ a < u ∧ u < b := by
  unfold UpdatesBetween updOf
  rcases hv : pt.visit with _ | v
  · exact ⟨False.elim, fun ⟨u, hu, _⟩ => by rw [Option.map_none] at hu; cases hu⟩
  · rw [Option.map_some]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨u, hu, h⟩ => by cases hu; exact h⟩

/-- **The history assembly from the hops.** -/
theorem feeHistory_of_hops (hobs : FeeObservedBoundaryStatement) (hhop : FeeHopStatement) :
    FeeHistoryStatement := by
  intro hswap hdon hgrowth hmf hsize hghost hun hko hnc hnf
  have hyps : FeeHyps := ⟨hswap, hdon, hgrowth, hmf, hsize, hghost, hun, hko, hnc, hnf⟩
  intro hist hcov key r side p r₁ r₂ hroot hp h12 ho₁ ho₂ hticks happ
  have hP : FeePremises hist key r p r₁ r₂ := ⟨hcov, hroot, hp, h12, ho₁, ho₂, hticks, happ⟩
  have hb₁ := hobs hyps hist hcov key side p r₁ hroot hp ho₁
  have hb₂ := hobs hyps hist hcov key side p r₂ hroot (le_trans hp h12) ho₂
  obtain ⟨-, hok, hg⟩ := telescope hyps hhop hP hb₂ _ r₁.val rfl (Nat.le_refl _) h12 hb₁
  -- the frozen list of credits
  let F : List (Point × Nat) := (hist.points.zipIdx).filter fun x =>
    decide (p.val ≤ x.2) && decide (UpdatesBetween hist.points r₁.val r₂.val x.2 x.1)
  have hmemF : ∀ x ∈ F, hist.points[x.2]? = some x.1 ∧ p.val ≤ x.2 ∧
      UpdatesBetween hist.points r₁.val r₂.val x.2 x.1 := by
    intro x hx
    obtain ⟨hz, hd⟩ := List.mem_filter.mp hx
    rw [Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff] at hd
    exact ⟨List.mem_zipIdx_iff_getElem?.mp hz, hd⟩
  obtain ⟨cs, hcs, hsum⟩ := seqOutcomes_ok r (F.map fun x => frameCredits hist.points key side x.2 x.1)
    (by
      intro o ho
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ho
      obtain ⟨hj, hpj, hub⟩ := hmemF x hx
      obtain ⟨u, hu, h1, h2⟩ := (updatesBetween_iff _ _ _ _ _).mp hub
      exact hok x.2 x.1 hj ⟨hpj, u, hu, Nat.le_of_lt h1, h2⟩)
  refine ⟨cs, hcs, ?_⟩
  -- the gains between the boundaries are the frozen credits' sum
  have hgain : gainIn hist key r side p.val r₁.val r₂.val =
      ((cs.filter fun c => decide (r.Contains c.tick)).map (·.growth)).sum := by
    have e1 : gainIn hist key r side p.val r₁.val r₂.val =
        ((hist.points.zipIdx.filter fun x => decide (UpdIn hist.points p.val r₁.val r₂.val x.2 x.1 ∧ updOf hist.points x.2 x.1 = some r₁.val)).map
            fun x => gainOf r (frameCredits hist.points key side x.2 x.1)).sum +
          ((hist.points.zipIdx.filter fun x => decide (p.val ≤ x.2 ∧
              UpdatesBetween hist.points r₁.val r₂.val x.2 x.1)).map
            fun x => gainOf r (frameCredits hist.points key side x.2 x.1)).sum := by
      unfold gainIn
      refine sum_filter_split _ _ _ _ _ (fun x _ => ⟨?_, ?_⟩) (fun x _ h1 h2 => ?_)
      · rintro ⟨hpj, u, hu, h1, h2⟩
        by_cases hr : u = r₁.val
        · exact Or.inl ⟨⟨hpj, u, hu, h1, h2⟩, by rw [hu, hr]⟩
        · exact Or.inr ⟨hpj, (updatesBetween_iff _ _ _ _ _).mpr ⟨u, hu, by omega, h2⟩⟩
      · rintro (⟨hin, -⟩ | ⟨hpj, hub⟩)
        · exact hin
        · obtain ⟨u, hu, h1, h2⟩ := (updatesBetween_iff _ _ _ _ _).mp hub
          exact ⟨hpj, u, hu, Nat.le_of_lt h1, h2⟩
      · obtain ⟨-, hr⟩ := h1
        obtain ⟨-, hub⟩ := h2
        obtain ⟨u', hu', h1', -⟩ := (updatesBetween_iff _ _ _ _ _).mp hub
        rw [hr] at hu'
        cases hu'
        omega
    have e2 : ((hist.points.zipIdx.filter fun x =>
        decide (UpdIn hist.points p.val r₁.val r₂.val x.2 x.1 ∧ updOf hist.points x.2 x.1 = some r₁.val)).map
          fun x => gainOf r (frameCredits hist.points key side x.2 x.1)).sum = 0 := by
      refine sum_filter_zero _ _ _ fun x hx hu => ?_
      obtain ⟨⟨hpj, -⟩, hu'⟩ := hu
      rw [hb₁.2.2.2 x.2 x.1 (List.mem_zipIdx_iff_getElem?.mp hx) hpj hu']
      rfl
    have e3 : ((hist.points.zipIdx.filter fun x => decide (p.val ≤ x.2 ∧
        UpdatesBetween hist.points r₁.val r₂.val x.2 x.1)).map
          fun x => gainOf r (frameCredits hist.points key side x.2 x.1)).sum =
        ((F.map fun x => frameCredits hist.points key side x.2 x.1).map (gainOf r)).sum := by
      rw [List.map_map]
      have eF : (hist.points.zipIdx.filter fun x => decide (p.val ≤ x.2 ∧
          UpdatesBetween hist.points r₁.val r₂.val x.2 x.1)) = F :=
        List.filter_congr fun x _ => by
          rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, decide_eq_true_iff]
      rw [eF]
      rfl
    rw [e1, e2, e3, Nat.zero_add, ← hsum]
    rfl
  have hg' : feeGrowthInsideAt (hist.world r₂) key side.idx r.lo r.hi =
      (feeGrowthInsideAt (hist.world r₁) key side.idx r.lo r.hi +
        ((cs.filter fun c => decide (r.Contains c.tick)).map (·.growth)).sum) % 2 ^ 256 := by
    have := hg
    unfold growthAt at this
    rw [worldAt_place, worldAt_place, hgain] at this
    exact this
  unfold feeGrowthInside
  exact (growth_iff _ _ _ (feeGrowthInsideAt_lt _ _ _ _ _)).mpr hg'

/-- Fee accrual from the swap, donation and growth walks and fee hops between consecutive boundaries. -/
theorem fees_accrue_of_segments_and_hops (hswap : SwapRefines) (hdon : DonateRefines) (hgrowth : GrowthFrame)
    (rules : SegmentRulesDone)
    (hhops : FeeHopStatement) : v4_fees_accrue := by
  have hcode := Owed.manager_code_statement
  have hghost := ghostInduction_of_segments Owed.manager_stored_code_statement nextWorlds_history
    (priorKeepsPrice_of_rules rules)
  exact fees_accrue_of_interface hswap hdon hgrowth Owed.frame_sized
    fee_swapKeyHashed keyOfPre_holds
    (Owed.kept_manager_frames (Owed.manager_frames hcode))
    (ghostAt_of_induction hghost rules solvency_owed_facts)
    (unattributedAt_of_induction hghost rules solvency_owed_facts)
    fee_entryNotCall fee_entryNotFinish
    (feeHistory_of_hops (feeObservedBoundary_of_callback beforeCallback_located) hhops)

/-- Fee accrual from the complete solvency interface and the fee walks. -/
theorem fees_accrue_of_walks_and_hops (hswap : SwapRefines) (hdon : DonateRefines) (hgrowth : GrowthFrame)
    (interface : InterfaceHyps) (hops : FeeHopStatement) : v4_fees_accrue :=
  fees_accrue_of_segments_and_hops hswap hdon hgrowth interface.1 hops

end Blanc.V4.Proof
