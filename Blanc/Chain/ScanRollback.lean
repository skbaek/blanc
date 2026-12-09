import Blanc.Chain.ScanUndoPlaces
import Blanc.Chain.RecipientsFacts

/-!
# Every undoing returns the storage of an earlier point

Goal `blanc-uniswap-line-v1`, unit F6 (`ScanFacts.rollback`). Contract-neutral. At every point of
a history reached by an undoing (`Point.restored`), every account's persistent storage is the
storage at an earlier point, and every point strictly between the two is unkept
(`history_rollback`):

* a failed child's return boundary (`callRan` whose settlement does not commit, or `callRanEnd`)
  restores the storage of the call site (`undo_world_all`; for `callRanEnd`, the resumption's
  halt keeps the child's checkpoint, `resumeCaller_error_world`), and every event of the child is
  unkept (`eventsFrom_kept`), found by `exit_rollback`, a form of `exit_site` without its kept
  premise;
* a failed root's settled world is its checkpoint, the first point of its top-level run, and a
  failed root keeps none of its points;
* a top-level frame that finished at entry and failed leaves its checkpoint, the point before.
-/

namespace Blanc.Chain

open Jaune

/-! ## The events of a failed child -/

/-- The return boundary of `w` is an undoing of a child that ran code. -/
def RanUndone (w : Frame.Run.Visit) : Prop :=
  match w.node.head with
  | .callRan f _ raw _ _ => Frame.settlementCommits f raw = false
  | .callRanEnd .. => True
  | _ => False

private theorem pre_shift {α : Type} (x y : α) (A pre0 mid : List α) (v : α) :
    x :: (A ++ y :: (pre0 ++ v :: mid)) = (x :: (A ++ y :: pre0)) ++ v :: mid := by
  simp only [List.cons_append, List.append_assoc]

/-- **The site of an undone return boundary** (events): a return boundary `.exit w` closing an
undone child is preceded by `w`'s own visit and then only unkept events. -/
theorem exit_rollback : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    (out : Except Fault Frame.Exit) (he : e = .exit out) (path : List Nat) (kept fs : Bool)
    (enc : List CallContext) (counter : Nat) (pre post : List Frame.Run.Event) (w : Frame.Run.Visit),
    Frame.Run.eventsFrom (he ▸ t) path kept fs enc counter = pre ++ .exit w :: post → RanUndone w →
    ∃ pre0 mid, pre = pre0 ++ .visit w :: mid ∧ ∀ ev ∈ mid, eventKept ev = false := by
  intro r e t
  induction t with
  | stop => intro _ he; cases he
  | halt hs =>
    intro out he path kept fs enc counter pre post w hl _
    cases he
    rw [Frame.Run.eventsFrom] at hl
    rcases split_cons hl.symm with ⟨-, hx, -⟩ | ⟨pre', -, h⟩
    · cases hx
    · rcases pre' with _ | ⟨_, _⟩ <;> cases h
  | next hs rest ih =>
    intro out he path kept fs enc counter pre post w hl hw
    subst he
    rw [Frame.Run.eventsFrom] at hl
    rcases split_cons hl.symm with ⟨-, hx, -⟩ | ⟨pre', rfl, h⟩
    · cases hx
    · obtain ⟨pre0, mid, rfl, hmid⟩ := ih out rfl path kept false enc counter pre' post w h.symm hw
      exact ⟨_ :: pre0, mid, rfl, hmid⟩
  | callDone hs he' hr rest ih =>
    intro out he path kept fs enc counter pre post w hl hw
    subst he
    rw [Frame.Run.eventsFrom] at hl
    rcases split_cons hl.symm with ⟨-, hx, -⟩ | ⟨pre', rfl, h⟩
    · cases hx
    · obtain ⟨pre0, mid, rfl, hmid⟩ := ih out rfl path kept false enc (counter + 1) pre' post w h.symm hw
      exact ⟨_ :: pre0, mid, rfl, hmid⟩
  | @callRan r0 f pend pc cr raw st e0 hs he' child hr rest ihc ih =>
    intro out he path kept fs enc counter pre post w hl hw
    subst he
    rw [Frame.Run.eventsFrom] at hl
    rcases split_cons hl.symm with ⟨-, hx, -⟩ | ⟨pre', rfl, h⟩
    · cases hx
    rcases split_append h with ⟨postA, hA, -⟩ | ⟨preB, rfl, hB⟩
    · obtain ⟨pre0, mid, rfl, hmid⟩ := ihc raw rfl _ _ true _ 0 pre' postA w hA hw
      exact ⟨_ :: pre0, mid, rfl, hmid⟩
    · rcases split_cons hB.symm with ⟨rfl, hx, -⟩ | ⟨preB', rfl, h2⟩
      · cases hx
        have hcommit : Frame.settlementCommits f raw = false := hw
        refine ⟨[], _, rfl, fun ev hev => ?_⟩
        cases hk : eventKept ev
        · rfl
        · rw [List.append_nil] at hev
          have := eventsFrom_kept child raw rfl _ _ true _ 0 ev hev hk
          rw [hcommit, Bool.and_false] at this
          cases this
      · obtain ⟨pre0, mid, heq, hmid⟩ := ih out rfl path kept false enc (counter + 1) preB' post w h2.symm hw
        subst heq
        exact ⟨_, mid, pre_shift _ _ _ _ _ _, hmid⟩
  | callDoneEnd hs he' hr =>
    intro out he path kept fs enc counter pre post w hl _
    cases he
    rw [Frame.Run.eventsFrom] at hl
    rcases split_cons hl.symm with ⟨-, hx, -⟩ | ⟨pre', -, h⟩
    · cases hx
    · rcases pre' with _ | ⟨_, _⟩ <;> cases h
  | @callRanEnd r0 f pend pc cr raw o0 hs he' child hr ihc =>
    intro out he path kept fs enc counter pre post w hl hw
    cases he
    rw [Frame.Run.eventsFrom] at hl
    rcases split_cons hl.symm with ⟨-, hx, -⟩ | ⟨pre', rfl, h⟩
    · cases hx
    rcases split_append h with ⟨postA, hA, -⟩ | ⟨preB, rfl, hB⟩
    · obtain ⟨pre0, mid, rfl, hmid⟩ := ihc raw rfl _ _ true _ 0 pre' postA w hA hw
      exact ⟨_ :: pre0, mid, rfl, hmid⟩
    · rcases split_cons hB.symm with ⟨rfl, hx, -⟩ | ⟨preB', -, h2⟩
      · cases hx
        refine ⟨[], _, by rw [List.append_nil]; rfl, fun ev hev => ?_⟩
        cases hk : eventKept ev
        · rfl
        · exact absurd (eventsFrom_kept child raw rfl _ _ true _ 0 ev hev hk) Bool.false_ne_true
      · rcases preB' with _ | ⟨_, _⟩ <;> cases h2

/-! ## The world an undoing returns -/

/-- The storage an undone return boundary leaves is the call site's. -/
theorem exit_point_storage (b : Nat) (c : Bool) (o : List (List Address)) (w : Frame.Run.Visit)
    (hres : (eventPoint b c o (.exit w)).1.restored = true) :
    RanUndone w ∧ ∀ x, (((eventPoint b c o (.exit w)).1.world.state.get x).storage =
      (w.node.start.state.world.state.get x).storage) := by
  obtain ⟨⟨st, ex, run⟩, path, kept, fs, enc⟩ := w
  cases run with
  | halt _ => cases hres
  | next _ _ => cases hres
  | callDone _ _ _ _ => cases hres
  | callDoneEnd _ _ _ => cases hres
  | @callRan _ f pend pc cr raw s e0 hs he child hr rest =>
    have hc : Frame.settlementCommits f raw = false := by
      have h : (!Frame.settlementCommits f raw) = true := hres
      simpa only [Bool.not_eq_true'] using h
    refine ⟨hc, fun x => ?_⟩
    have := (undo_world_all ⟨st, ex, .callRan hs he child hr rest⟩ f cr raw pc s rfl hc).2 x
    exact this.1
  | @callRanEnd _ f pend pc cr raw o0 hs he child hr =>
    have hc : Frame.settlementCommits f raw = false := by
      have h : (!Frame.settlementCommits f raw) = true := hres
      simpa only [Bool.not_eq_true'] using h
    refine ⟨trivial, fun x => ?_⟩
    show (((exitWorld? ex).getD st.state.world).state.get x).storage = (st.state.world.state.get x).storage
    have hcp := (spawn_checkpoint_accounts hs).2 x
    rcases ex with fault | ex
    · rfl
    · obtain ⟨res, hres', hw⟩ := resumeCaller_error_world hr
      have hfail : afterWorld f.checkpoint res = f.checkpoint.world := by
        unfold Frame.settlementCommits at hc
        rw [hres'] at hc
        cases res with
        | success => cases hc
        | revert => rfl
        | halt => rfl
      have hx : (exitWorld? (.ok ex)).getD st.state.world = ex.state.world := by
        rcases ex with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl
      rw [hx, hw, hfail]
      exact hcp.1

/-! ## Undoings along point lists -/

/-- **Every undoing in `L` returns an earlier point's storage**, with only unkept points between. -/
def RollbackFrom (L : List Point) : Prop :=
  ∀ (j : Nat) (pt : Point), L[j]? = some pt → pt.restored = true →
    ∃ (i : Nat) (pi : Point), i < j ∧ L[i]? = some pi ∧
      (∀ x, (pt.world.state.get x).storage = (pi.world.state.get x).storage) ∧
      ∀ (k : Nat) (pk : Point), i < k → k < j → L[k]? = some pk → pk.kept = false

theorem rollback_of_none {L : List Point} (h : ∀ pt ∈ L, pt.restored = false) : RollbackFrom L := by
  intro j pt hj hr
  rw [h pt (List.mem_of_getElem? hj)] at hr
  cases hr

theorem rollback_append {A B : List Point} (hA : RollbackFrom A) (hB : RollbackFrom B) :
    RollbackFrom (A ++ B) := by
  intro j pt hj hr
  by_cases hl : j < A.length
  · rw [List.getElem?_append_left hl] at hj
    obtain ⟨i, pi, hij, hi, hs, hk⟩ := hA j pt hj hr
    refine ⟨i, pi, hij, by rw [List.getElem?_append_left (by omega)]; exact hi, hs, fun k pk hik hkj hk' => ?_⟩
    rw [List.getElem?_append_left (by omega)] at hk'
    exact hk k pk hik hkj hk'
  · rw [List.getElem?_append_right (by omega)] at hj
    obtain ⟨i, pi, hij, hi, hs, hk⟩ := hB (j - A.length) pt hj hr
    refine ⟨A.length + i, pi, by omega, ?_, hs, fun k pk hik hkj hk' => ?_⟩
    · rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
      exact hi
    · rw [List.getElem?_append_right (by omega)] at hk'
      exact hk (k - A.length) pk (by omega) (by omega) hk'

theorem rollback_flatMap {α : Type} (f : α → List Point) :
    ∀ (l : List α), (∀ x ∈ l, RollbackFrom (f x)) → RollbackFrom (l.flatMap f)
  | [], _ => by rw [List.flatMap_nil]; exact rollback_of_none (fun _ h => nomatch h)
  | x :: l, h => by
    rw [List.flatMap_cons]
    exact rollback_append (h x (List.mem_cons_self ..))
      (rollback_flatMap f l fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem split_at {α : Type} {E : List α} {j : Nat} {x : α} (h : E[j]? = some x) :
    E = E.take j ++ x :: E.drop (j + 1) ∧ (E.take j).length = j := by
  have hlt := (List.getElem?_eq_some_iff.mp h).1
  have hx : E[j] = x := (List.getElem?_eq_some_iff.mp h).2
  refine ⟨?_, List.length_take_of_le (Nat.le_of_lt hlt)⟩
  conv => lhs; rw [← List.take_append_drop j E]
  rw [List.drop_eq_getElem_cons hlt, hx]

/-- The undoings of a root's event points. -/
theorem rollback_eventPoints (b : Nat) (c : Bool) (root : TopLevel.Execution) :
    RollbackFrom (eventPoints b c [] (Frame.Run.events root.run)) := by
  intro j pt hj hr
  obtain ⟨o', ev, hev, rfl⟩ := eventPoints_getElem _ _ _ _ _ _ hj
  cases ev with
  | visit v => cases hr
  | exit w =>
    obtain ⟨hund, hstore⟩ := exit_point_storage b c o' w hr
    obtain ⟨hsplit, hlen⟩ := split_at hev
    obtain ⟨pre0, mid, hpre, hmid⟩ := exit_rollback root.run root.outcome rfl [] true true [] 0 _ _ w
      hsplit hund
    have hE : Frame.Run.events root.run = pre0 ++ .visit w :: (mid ++ .exit w ::
        (Frame.Run.events root.run).drop (j + 1)) := by
      conv_lhs => rw [hsplit]
      rw [hpre]
      simp only [List.append_assoc, List.cons_append]
    have hj' : j = pre0.length + 1 + mid.length := by
      rw [← hlen, hpre]
      simp only [List.length_append, List.length_cons]
      omega
    have hvis : (Frame.Run.events root.run)[pre0.length]? = some (.visit w) := by
      rw [hE, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    obtain ⟨o2, hpv⟩ := eventPoints_getElem' b c _ [] _ _ hvis
    refine ⟨pre0.length, _, by omega, hpv, hstore, fun k pk hik hkj hk => ?_⟩
    obtain ⟨o3, ev3, hev3, rfl⟩ := eventPoints_getElem _ _ _ _ _ _ hk
    have hmem : ev3 ∈ mid := by
      rw [hE, List.getElem?_append_right (by omega)] at hev3
      rw [show k - pre0.length = (k - pre0.length - 1) + 1 by omega, List.getElem?_cons_succ,
        List.getElem?_append_left (by omega)] at hev3
      exact List.mem_of_getElem? hev3
    cases hkk : (eventPoint b c o3 ev3).1.kept
    · rfl
    · have h1 := (eventPoint_kept b c o3 ev3 hkk).1
      rw [hmid ev3 hmem] at h1
      cases h1

/-- The undoings of a top-level run, whose first point is its checkpoint. -/
theorem rollback_topPoints (b : Nat) (run : TopLevel.Result) : RollbackFrom (topPoints b run) := by
  cases run with
  | refused => exact rollback_of_none (fun _ h => nomatch h)
  | frame f refund top =>
    unfold topPoints
    dsimp only
    rcases htr : top.root with _ | r
    · intro j pt hj hres
      rcases j with _ | _ | j
      · cases (Option.some.inj hj).symm ▸ hres
      · have hpt := Option.some.inj hj
        subst hpt
        refine ⟨0, _, by omega, rfl, fun x => ?_, fun k pk h1 h2 _ => absurd h2 (by omega)⟩
        have hfail : top.result.failed = true := hres
        show ((resultWorld f top.result).state.get x).storage = _
        unfold resultWorld
        cases hres' : top.result with
        | success => rw [hres'] at hfail; cases hfail
        | revert => rfl
        | halt => rfl
      · rw [List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_nil] at hj
        cases hj
    · dsimp only
      have hframe : (TopLevel.Execution.ofEntry f r).frame = f := rfl
      generalize TopLevel.Execution.ofEntry f r = root at hframe ⊢
      unfold rootPoints
      dsimp only
      have hset : ∀ x, ((settledWorld root).state.get x).storage = (f.checkpoint.world.state.get x).storage ∨
          Frame.settlementCommits root.frame root.outcome = true := by
        intro x
        unfold settledWorld TopLevel.Execution.settled
        unfold Frame.settlementCommits
        split
        · rename_i heq
          rw [heq]
          exact .inr rfl
        · rw [hframe]
          exact .inl rfl
      generalize Frame.settlementCommits root.frame root.outcome = commits at hset ⊢
      generalize hE : eventPoints b commits [] (Frame.Run.events root.run) = E
      have hEroll : RollbackFrom E := hE ▸ rollback_eventPoints b commits root
      have hEkept : commits = false → ∀ (k : Nat) (pk : Point), E[k]? = some pk → pk.kept = false := by
        intro hc k pk hk
        rw [← hE] at hk
        obtain ⟨o3, ev3, -, rfl⟩ := eventPoints_getElem _ _ _ _ _ _ hk
        cases hkk : (eventPoint b commits o3 ev3).1.kept
        · rfl
        · have := (eventPoint_kept b commits o3 ev3 hkk).2
          rw [hc] at this
          cases this
      intro j pt hj hres
      rcases j with _ | j
      · cases (Option.some.inj hj).symm ▸ hres
      rw [List.getElem?_cons_succ] at hj
      by_cases hl : j < E.length
      · rw [List.getElem?_append_left hl] at hj
        obtain ⟨i, pi, hij, hi, hs, hk⟩ := hEroll j pt hj hres
        refine ⟨i + 1, pi, by omega, ?_, hs, fun k pk hik hkj hk' => ?_⟩
        · rw [List.getElem?_cons_succ, List.getElem?_append_left (by omega)]
          exact hi
        · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [List.getElem?_cons_succ, List.getElem?_append_left (by omega)] at hk'
          exact hk k' pk (by omega) (by omega) hk'
      · rw [List.getElem?_append_right (by omega)] at hj
        rcases hd : j - E.length with _ | _ | d
        · rw [hd] at hj
          cases (Option.some.inj hj).symm ▸ hres
        · rw [hd] at hj
          have hpt := Option.some.inj hj
          subst hpt
          have hc : commits = false := by
            have h : (!commits) = true := hres
            simpa only [Bool.not_eq_true'] using h
          refine ⟨0, _, by omega, rfl, fun x => ?_, fun k pk h1 h2 hk' => ?_⟩
          · rcases hset x with h | h
            · exact h
            · rw [hc] at h
              cases h
          · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
            rw [List.getElem?_cons_succ] at hk'
            by_cases hkl : k' < E.length
            · rw [List.getElem?_append_left hkl] at hk'
              exact hEkept hc k' pk hk'
            · rw [List.getElem?_append_right (by omega), show k' - E.length = 0 by omega] at hk'
              have hpk := Option.some.inj hk'
              subst hpk
              exact hc
        · rw [hd, List.getElem?_cons_succ, List.getElem?_cons_succ, List.getElem?_nil] at hj
          cases hj

theorem rollback_cons_none {pt : Point} {L : List Point} (hp : pt.restored = false) (h : RollbackFrom L) :
    RollbackFrom (pt :: L) := by
  rw [← List.singleton_append]
  exact rollback_append (rollback_of_none fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hp) h

theorem rollback_txPoints (b : Nat) (run : Transaction.Result) : RollbackFrom (txPoints b run) := by
  unfold txPoints
  dsimp only
  refine rollback_cons_none rfl (rollback_cons_none rfl ?_)
  refine rollback_append (rollback_append (rollback_append (rollback_topPoints b _) ?_) ?_) ?_
  · exact rollback_of_none fun pt hpt => by
      rcases List.mem_cons.mp hpt with rfl | hpt
      · rfl
      rcases List.mem_singleton.mp hpt with rfl
      rfl
  · exact rollback_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl
  · exact rollback_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl

theorem rollback_opsPoints (b : Nat) :
    ∀ (rs : List Body.OperationResult) (σ : State), RollbackFrom (opsPoints b σ rs)
  | [], _ => by rw [opsPoints]; exact rollback_of_none (fun _ h => nomatch h)
  | r :: rs, σ => by
    rw [opsPoints]
    refine rollback_append ?_ (rollback_opsPoints b rs _)
    cases r with
    | systemCall _ _ sr =>
      unfold opPoints sysPoints
      exact rollback_cons_none rfl (rollback_topPoints b _)
    | requestCall _ _ _ sr =>
      unfold opPoints sysPoints
      exact rollback_cons_none rfl (rollback_topPoints b _)
    | transaction run => exact rollback_txPoints b run
    | withdrawals _ ws =>
      unfold opPoints
      exact rollback_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl
    | rewards =>
      unfold opPoints
      exact rollback_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl
    | depositRequests => exact rollback_of_none (fun _ h => nomatch h)
    | buildAccessList => exact rollback_of_none (fun _ h => nomatch h)
    | checkAccessListLimit => exact rollback_of_none (fun _ h => nomatch h)

/-- **Every undoing of a history returns an earlier point's storage**, with only unkept points
strictly between the two. -/
theorem history_rollback (hist : History) : RollbackFrom hist.points := by
  unfold History.points
  refine rollback_cons_none rfl ?_
  refine rollback_flatMap _ _ fun x _ => ?_
  exact rollback_append (rollback_opsPoints _ _ _)
    (rollback_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl)

end Blanc.Chain
