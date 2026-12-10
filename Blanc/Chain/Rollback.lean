import Blanc.Chain.ScanUndoPlaces

/-!
# A root's rollback, at the places of a history

Goal `blanc-uniswap-line-v1`, unit hist-d4 (the other undoing). Contract-neutral.

A point reached by an undoing that is not a return boundary is a top-level run's last point: the
settled world of a root whose settlement does not commit, or the result of a top-level frame that
finished at entry and failed. Either is preceded, in its top-level run, by the run's first point
(the frame's checkpoint), outside every frame, with the same world; every point in between belongs
to the failed root, so none is kept and none is observed (`rollback_fits`).
-/

namespace Blanc.Chain

open Jaune

/-- A point that is neither kept nor observable: not kept, no tip, and no visit that is kept in a
committing root. -/
def Unseen (pt : Point) : Prop :=
  pt.kept = false ∧ pt.tip = false ∧ ∀ v, pt.visit = some v → (v.kept && pt.rootCommits) = false

/-- The two ends of a rollback: both outside every frame and kept, with the same world. -/
def RollbackEnds (pa pt : Point) : Prop :=
  pa.visit = none ∧ pa.frame = none ∧ pa.openFrames = [] ∧ pa.kept = true ∧ pa.world = pt.world ∧
    pt.visit = none ∧ pt.openFrames = [] ∧ pt.kept = true

/-- Every point of `L` reached by an undoing that is not a return boundary has, earlier in `L`, the
start of its rollback, with only unseen points in between. -/
def RollbackFits (L : List Point) : Prop :=
  ∀ (j : Nat) (pt : Point), L[j]? = some pt → pt.restored = true → pt.closes = false →
    ∃ i pa, i < j ∧ L[i]? = some pa ∧ RollbackEnds pa pt ∧
      ∀ k, i < k → k < j → ∃ pk, L[k]? = some pk ∧ Unseen pk

theorem rf_of_none {L : List Point} (h : ∀ pt ∈ L, pt.restored = false) : RollbackFits L := by
  intro j pt hj hr _
  rw [h pt (List.mem_of_getElem? hj)] at hr
  cases hr

theorem rf_append {A B : List Point} (hA : RollbackFits A) (hB : RollbackFits B) : RollbackFits (A ++ B) := by
  intro j pt hj hr hc
  by_cases hl : j < A.length
  · rw [List.getElem?_append_left hl] at hj
    obtain ⟨i, pa, hij, hpa, he, hbet⟩ := hA j pt hj hr hc
    refine ⟨i, pa, hij, by rw [List.getElem?_append_left (by omega)]; exact hpa, he, fun k hik hkj => ?_⟩
    obtain ⟨pk, hpk, hu⟩ := hbet k hik hkj
    exact ⟨pk, by rw [List.getElem?_append_left (by omega)]; exact hpk, hu⟩
  · rw [List.getElem?_append_right (by omega)] at hj
    obtain ⟨i, pa, hij, hpa, he, hbet⟩ := hB (j - A.length) pt hj hr hc
    refine ⟨i + A.length, pa, by omega, by rw [getElem?_append_shift]; exact hpa, he, fun k hik hkj => ?_⟩
    obtain ⟨pk, hpk, hu⟩ := hbet (k - A.length) (by omega) (by omega)
    exact ⟨pk, by rw [List.getElem?_append_right (by omega)]; exact hpk, hu⟩

theorem rf_cons_none {pt : Point} {L : List Point} (hp : pt.restored = false) (h : RollbackFits L) :
    RollbackFits (pt :: L) := by
  rw [← List.singleton_append]
  exact rf_append (rf_of_none fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hp) h

theorem rf_flatMap {α : Type} (f : α → List Point) :
    ∀ (l : List α), (∀ x ∈ l, RollbackFits (f x)) → RollbackFits (l.flatMap f)
  | [], _ => by rw [List.flatMap_nil]; exact rf_of_none fun _ h => nomatch h
  | x :: l, h => by
    rw [List.flatMap_cons]
    exact rf_append (h x (List.mem_cons_self ..)) (rf_flatMap f l fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A root whose settlement does not commit settles at its checkpoint. -/
theorem settledWorld_of_not_commits {root : TopLevel.Execution} (h : Frame.settlementCommits root.frame root.outcome = false) :
    settledWorld root = root.frame.checkpoint.world := by
  unfold settledWorld
  rcases hs : root.settled with _ | ⟨o, g, m, w, sub, tr⟩ | _ | _
  · rfl
  · exfalso
    have : Frame.settlementCommits root.frame root.outcome = true :=
      Frame.settlementCommits_iff.mpr ⟨o, g, m, w, sub, tr, hs⟩
    rw [h] at this; cases this
  · rfl
  · rfl

theorem eventPoint_restored (b : Nat) (c : Bool) (o : List (List Address)) (ev : Frame.Run.Event)
    (hr : (eventPoint b c o ev).1.restored = true) : (eventPoint b c o ev).1.closes = true := by
  cases ev with
  | visit v => cases hr
  | exit w => unfold eventPoint; dsimp only; split <;> rfl

theorem eventPoint_unseen (b : Nat) (o : List (List Address)) (ev : Frame.Run.Event) :
    Unseen (eventPoint b false o ev).1 := by
  cases ev with
  | visit v => exact ⟨Bool.and_false _, rfl, fun v' hv => by cases hv; exact Bool.and_false _⟩
  | exit w =>
    unfold eventPoint
    dsimp only
    split
    · exact ⟨Bool.and_false _, rfl, fun _ h => nomatch h⟩
    · exact ⟨Bool.and_false _, rfl, fun _ h => nomatch h⟩
    · exact ⟨rfl, rfl, fun _ h => nomatch h⟩

theorem rf_topPoints (b : Nat) (run : TopLevel.Result) : RollbackFits (topPoints b run) := by
  cases run with
  | refused => exact rf_of_none fun _ h => nomatch h
  | frame f refund top =>
    unfold topPoints
    intro j pt hj hr hc
    rcases j with _ | j
    · rw [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj; cases hr
    rw [List.getElem?_cons_succ] at hj
    revert hj
    cases hroot : f.topLevelExecution? with
    | none =>
      intro hj
      rcases j with _ | j
      · rw [List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        refine ⟨0, _, Nat.zero_lt_succ _, rfl, ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩, fun k h1 h2 => by omega⟩
        show f.checkpoint.world = resultWorld f top
        have hf : top.failed = true := hr
        cases top with
        | success => cases hf
        | revert => rfl
        | halt => rfl
      · rw [List.getElem?_cons_succ, List.getElem?_nil] at hj; cases hj
    | some r =>
      obtain ⟨running, entered, rfl⟩ := Frame.topLevelExecution?_eq_some hroot
      intro hj
      unfold rootPoints at hj
      dsimp only at hj
      set c := Frame.settlementCommits (TopLevel.Execution.ofEntry f running entered).frame
        (TopLevel.Execution.ofEntry f running entered).outcome with hcdef
      set EP := eventPoints b c [] (Frame.Run.events (TopLevel.Execution.ofEntry f running entered).run)
      by_cases hl : j < EP.length
      · rw [List.getElem?_append_left hl] at hj
        obtain ⟨o', ev, -, rfl⟩ := eventPoints_getElem _ _ _ _ _ _ hj
        rw [eventPoint_restored _ _ _ _ hr] at hc; cases hc
      obtain ⟨d, rfl⟩ : ∃ d, j = EP.length + d := ⟨j - EP.length, by omega⟩
      rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left] at hj
      rcases d with _ | _ | d
      · rw [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj; cases hr
      · rw [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hj
        subst hj
        have hc0 : c = false := by simpa only [Bool.not_eq_true'] using hr
        refine ⟨0, _, by omega, rfl, ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩, fun k h1 h2 => ?_⟩
        · show f.checkpoint.world = settledWorld (TopLevel.Execution.ofEntry f running entered)
          rw [settledWorld_of_not_commits hc0]; rfl
        · rcases k with _ | k
          · omega
          rw [List.getElem?_cons_succ, hroot]
          unfold rootPoints
          dsimp only
          rw [← hcdef]
          by_cases hk : k < EP.length
          · rw [List.getElem?_append_left hk]
            obtain ⟨pk, hpk⟩ : ∃ pk, EP[k]? = some pk := ⟨_, List.getElem?_eq_getElem hk⟩
            obtain ⟨o', ev, -, rfl⟩ := eventPoints_getElem _ _ _ _ _ _ hpk
            refine ⟨_, hpk, ?_⟩
            rw [hc0]; exact eventPoint_unseen b o' ev
          · rw [List.getElem?_append_right (Nat.le_of_not_lt hk), show k - EP.length = 0 by omega,
              List.getElem?_cons_zero]
            exact ⟨_, rfl, by show c = false; exact hc0, rfl, fun _ h => nomatch h⟩
      · rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_nil] at hj; cases hj

theorem rf_txPoints (b : Nat) (run : Transaction.Result) : RollbackFits (txPoints b run) := by
  unfold txPoints
  dsimp only
  refine rf_cons_none rfl (rf_cons_none rfl ?_)
  refine rf_append (rf_append (rf_append (rf_topPoints b _) ?_) ?_) ?_
  · exact rf_of_none fun pt hpt => by
      rcases List.mem_cons.mp hpt with rfl | hpt
      · rfl
      rcases List.mem_singleton.mp hpt with rfl
      rfl
  · exact rf_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl
  · exact rf_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl

theorem rf_opsPoints (b : Nat) :
    ∀ (rs : List Body.OperationResult) (σ : State), RollbackFits (opsPoints b σ rs)
  | [], _ => by rw [opsPoints]; exact rf_of_none fun _ h => nomatch h
  | r :: rs, σ => by
    rw [opsPoints]
    refine rf_append ?_ (rf_opsPoints b rs _)
    cases r with
    | systemCall _ _ sr =>
      unfold opPoints sysPoints
      exact rf_cons_none rfl (rf_topPoints b _)
    | requestCall _ _ _ sr =>
      unfold opPoints sysPoints
      exact rf_cons_none rfl (rf_topPoints b _)
    | transaction run => exact rf_txPoints b run
    | withdrawals _ ws =>
      unfold opPoints
      exact rf_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl
    | rewards =>
      unfold opPoints
      exact rf_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl
    | depositRequests => exact rf_of_none fun _ h => nomatch h
    | buildAccessList => exact rf_of_none fun _ h => nomatch h
    | checkAccessListLimit => exact rf_of_none fun _ h => nomatch h

/-- **Every rollback of a history, located**: a point reached by an undoing that is not a return
boundary is preceded by its top-level run's first point, outside every frame with the same world,
and every point in between is unseen. -/
theorem rollback_fits (hist : History) : RollbackFits hist.points := by
  unfold History.points
  rw [← List.singleton_append]
  refine rf_append (rf_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl) ?_
  refine rf_flatMap _ _ fun x _ => ?_
  exact rf_append (rf_opsPoints _ _ _)
    (rf_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl)

end Blanc.Chain
