import Blanc.Chain.SpineStep

/-!
# Pending deletion at frame entry, resumption, and the settlement fold

A child starts with a fresh or inherited deletion set. A successful child
contributes its set to its caller; a failed child leaves the caller's set.
Erasing the accounts on a list that excludes an address preserves its code.
-/

namespace Blanc.Chain

open Jaune

/-- An interpreter entry carries the start state's substate. -/
theorem enterWith_substate {f : Frame} {start : Frame.State} {r : Frame.Running}
    (he : enterWith f start = .run r) : r.state.substate = start.substate := by
  unfold enterWith at he
  rcases ht : f.message.transfer f.enteredWorld with fault | world <;> simp only [ht] at he
  · cases he
  · rcases hc : f.message.codeAddress with _ | address <;> simp only [hc] at he
    · cases he
      rfl
    · split at he
      · cases he
      · cases he
        rfl

/-- An interpreter entry carries the start state's pending deletions. -/
theorem enterWith_selfDestructs {f : Frame} {start : Frame.State} {r : Frame.Running}
    (he : enterWith f start = .run r) :
    r.state.substate.selfDestructs = start.substate.selfDestructs :=
  congrArg Substate.selfDestructs (enterWith_substate he)

/-- A nested interpreter entry carries no pending deletion of an address absent from its
checkpoint's deletion set. -/
theorem enter_noDelete {f : Frame} {r : Frame.Running} {a : Address}
    (ha : a ∉ f.checkpoint.substate.selfDestructs) (he : enter f = .run r) :
    a ∉ r.state.substate.selfDestructs := by
  rw [enterWith_selfDestructs he]
  unfold Frame.startState
  dsimp only
  split
  · exact Std.HashSet.not_mem_emptyWithCapacity
  · exact ha

/-- The deletion set a caller gets from its child's result. -/
def resumedSelfDestructs (saved : Frame.State) : Frame.Result → AddressSet
  | .success _ _ _ _ sub _ => saved.substate.selfDestructs.union sub.selfDestructs
  | _ => saved.substate.selfDestructs

/-- The logs a caller gets from its child's result. -/
def resumedLogs (saved : Frame.State) : Frame.Result → List Log
  | .success _ _ _ _ sub _ => saved.substate.logs ++ sub.logs
  | _ => saved.substate.logs

/-- On either state-bearing outcome of resumption, the pending deletions and the logs come from the
saved caller and, on success, the child. -/
theorem resume_records {rules : ForkRules} {p : Pending} {saved : Frame.State}
    {r : Frame.Result} {x} (h : resume rules p saved r = .ok x) :
    let kept := fun s : Frame.State => s.substate.selfDestructs = resumedSelfDestructs saved r ∧
      s.substate.logs = resumedLogs saved r
    Walk kept kept x := by
  cases r <;>
  · unfold resume at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals cases h
    all_goals exact ⟨rfl, rfl⟩

/-- A resumed call keeps an address off the deletion list if the checkpoint and every successful
child result leave it off. -/
theorem resumeCaller_noDelete {rules : ForkRules} {f : Frame} {p : Pending}
    {res : Except Fault Frame.Result} {s : Frame.State} {a : Address}
    (h : resumeCaller rules f p res = .ok s) (hc : a ∉ f.checkpoint.substate.selfDestructs)
    (hres : ∀ out gas meter w sub trail, res = .ok (.success out gas meter w sub trail) →
      a ∉ sub.selfDestructs) : a ∉ s.substate.selfDestructs := by
  unfold resumeCaller at h
  split at h
  · cases h
  · rename_i result
    split at h
    · cases h
    · cases h
    · rename_i next hr
      have hn : next.substate.selfDestructs = _ := (resume_records hr).1
      cases h
      rw [hn]
      cases result with
      | success out gas meter w sub trail =>
        intro ha
        exact (Std.HashSet.mem_union_iff.mp ha).elim hc (hres _ _ _ _ _ _ rfl)
      | revert | halt => exact hc

private theorem selfDestructStep_code {rules : ForkRules} {s : State} {a erased : Address}
    (hne : erased ≠ a) : (selfDestructStep rules s erased).getCode a = s.getCode a := by
  unfold selfDestructStep
  split
  · unfold destroyAccount State.getCode
    unfold State.get
    rw [Std.TreeMap.getD_erase, ite_eq_right (by
      intro hm
      exact hne (compare_eq_iff_eq.mp hm))]
  · exact congrArg Account.code (State.get_set_ne _ hne _)

/-- Each erasure point in a transaction's deletion scan preserves code at an address excluded from
the list of scheduled deletions. -/
theorem selfDestructScan_keep_code {rules : ForkRules} {s : State} {a : Address}
    {addresses : List Address} (ha : a ∉ addresses) :
    ∀ st ∈ addresses.scanl (selfDestructStep rules) s, st.getCode a = s.getCode a := by
  induction addresses generalizing s with
  | nil =>
    intro st hs
    simp only [List.scanl_nil, List.mem_singleton] at hs
    rw [hs]
  | cons erased rest ih =>
    intro st hs
    rw [List.scanl_cons] at hs
    rcases List.mem_cons.mp hs with rfl | hs
    · rfl
    · have hne : erased ≠ a := fun h => ha (h ▸ List.mem_cons_self ..)
      exact (ih (fun h => ha (List.mem_cons_of_mem _ h)) _ hs).trans (selfDestructStep_code hne)

end Blanc.Chain
