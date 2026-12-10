import Blanc.Chain.TransientKept
import Blanc.Lift.CallKeepRun

/-!
# The one call a run makes is the call of every spawn site it reaches (contract-neutral)

A walk that keeps its calls (`RunKeeps`, `RunKeeps.single`) gives a whole run whose calls at its
own level are exactly one item. A statement about the child a walk spawns quantifies instead over
every site some prefix of the frame reaches whose step spawns a child. The two meet here: Jaune's
runs to an exit are unique, so a prefix reaching such a site is a prefix of the run, and the
child it spawns is the one call the run lists (`CallView.callItem_of_site`): made in the site's
context, with the child's message, and its item the child's (`CallItemOf`).
-/

namespace Blanc.Chain

open Jaune Blanc.Lift

/-- **The one call a run makes is that of every spawn site a prefix reaches.** If a whole run of
the frame from `r` makes exactly one call at its own level, `.call made inside after`, then for
any site `s` some prefix from `r` reaches whose step spawns `child`, that call is made in `s`'s
context with `child`'s message, and its item is `child`'s (`CallItemOf`). -/
theorem CallView.callItem_at_site {r s : Frame.Running} {E : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit E)) (p : Frame.Run.Prefix r s)
    {child : Frame} {pending : Pending} {pc : Nat}
    (spawn : step s = .ok (.spawn child pending pc))
    {made : CallView.Call} {inside : List CallView.Item} {after : World}
    (single : CallView.calls (CallView.tried t) = [.call made inside after]) :
    made.caller = some s.context ∧ made.message = child.message ∧
      CallItemOf child made inside ∧
      ∃ pre post, CallView.tried t = pre ++ .step s :: .call made inside after :: post := by
  have hs : Frame.run s = E :=
    (Frame.Run.run_eq_of_prefix p).symm.trans ((Frame.run_iff r E).mp ⟨t⟩)
  obtain ⟨u⟩ : Nonempty (Frame.Run s (.exit E)) := (Frame.run_iff s E).mpr hs
  have joined : CallView.tried t = CallView.tried p ++ CallView.tried u :=
    (congrArg CallView.tried (Subsingleton.elim t (Frame.Run.append p u))).trans (CallView.tried_append p u)
  rw [joined, CallView.calls_append] at single
  have first : ∀ {x : CallView.Item} {rest : List CallView.Item},
      CallView.calls (CallView.tried u) = x :: rest → x = .call made inside after := by
    intro x rest h
    rw [h] at single
    rcases List.append_eq_singleton_iff.mp single with ⟨_, same⟩ | ⟨_, empty⟩
    · exact (List.cons.inj same).1
    · cases empty
  cases u with
  | halt h =>
    rw [spawn] at h
    cases E <;> cases h
  | next h rest => cases spawn.symm.trans h
  | @callDone _ child' pending' pc' result state _ h entered resumed rest =>
    cases spawn.symm.trans h
    have item := first (by rw [CallView.tried]; rfl)
    rw [CallView.Item.call.injEq] at item
    obtain ⟨rfl, rfl, rfl⟩ := item
    exact ⟨rfl, rfl, .inl ⟨rfl, entered, rfl, rfl⟩, CallView.tried p, CallView.tried rest, by simpa only [CallView.tried] using joined⟩
  | @callDoneEnd _ child' pending' pc' result _ h entered resumed =>
    cases spawn.symm.trans h
    have item := first (by rw [CallView.tried]; rfl)
    rw [CallView.Item.call.injEq] at item
    obtain ⟨rfl, rfl, rfl⟩ := item
    exact ⟨rfl, rfl, .inl ⟨rfl, entered, rfl, rfl⟩, CallView.tried p, [], by simpa only [CallView.tried] using joined⟩
  | @callRan _ child' pending' pc' cr raw state _ h entered c resumed rest =>
    cases spawn.symm.trans h
    have item := first (by rw [CallView.tried]; rfl)
    rw [CallView.Item.call.injEq] at item
    obtain ⟨rfl, rfl, rfl⟩ := item
    exact ⟨rfl, rfl, .inr ⟨rfl, cr, raw, c, entered, rfl, rfl, rfl⟩, CallView.tried p, CallView.tried rest, by simpa only [CallView.tried] using joined⟩
  | @callRanEnd _ child' pending' pc' cr raw _ h entered c resumed =>
    cases spawn.symm.trans h
    have item := first (by rw [CallView.tried]; rfl)
    rw [CallView.Item.call.injEq] at item
    obtain ⟨rfl, rfl, rfl⟩ := item
    exact ⟨rfl, rfl, .inr ⟨rfl, cr, raw, c, entered, rfl, rfl, rfl⟩, CallView.tried p, [], by simpa only [CallView.tried] using joined⟩

/-- The call at the reached site has the spawned child's message and entry record. -/
theorem CallView.callItem_of_site {r s : Frame.Running} {E : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit E)) (p : Frame.Run.Prefix r s)
    {child : Frame} {pending : Pending} {pc : Nat}
    (spawn : step s = .ok (.spawn child pending pc))
    {made : CallView.Call} {inside : List CallView.Item} {after : World}
    (single : CallView.calls (CallView.tried t) = [.call made inside after]) :
    made.caller = some s.context ∧ made.message = child.message ∧
      CallItemOf child made inside := by
  obtain ⟨caller, message, item, _⟩ := CallView.callItem_at_site t p spawn single
  exact ⟨caller, message, item⟩

/-- Every immediate message in a frame's run was sent in that frame's context.
Calls made by a callee belong to the callee's own interior. -/
theorem CallView.caller_of_mem_calls_tried {r : Frame.Running} {e : Frame.Run.End} (run : Frame.Run r e)
    {made : CallView.Call} {inside : List CallView.Item} {after : World}
    (seen : CallView.Item.call made inside after ∈ CallView.calls (CallView.tried run)) :
    made.caller = some r.context := by
  cases run with
  | stop | halt => simp only [CallView.tried, CallView.calls, List.not_mem_nil] at seen
  | next _ rest =>
    rw [CallView.tried, CallView.calls] at seen
    exact CallView.caller_of_mem_calls_tried rest seen
  | callDone _ _ _ rest | callRan _ _ _ _ rest =>
    simp only [CallView.tried, CallView.calls] at seen
    rcases List.mem_cons.mp seen with first | later
    · cases first
      rfl
    · exact CallView.caller_of_mem_calls_tried rest later
  | callDoneEnd | callRanEnd =>
    simp only [CallView.tried, CallView.calls] at seen
    have first := List.mem_singleton.mp seen
    cases first
    rfl
termination_by sizeOf run

end Blanc.Chain

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- If no successful call inside the item runs code as `a`, the same holds of the calls
kept by any run of the child's code. -/
theorem CallItemOf.noCodeRunsAs {a : Address} {child : Frame} {made : CallView.Call}
    {inside : List CallView.Item} (item : CallItemOf child made inside)
    (quiet : NoCodeRunsAs a inside) :
    ∀ (running : Frame.Running) (raw : Frame.Exit) (t : Frame.Run running (.exit (.ok raw))),
      enter child = .run running → NoCodeRunsAs a (CallView.did t) := by
  intro running raw t entered
  rcases item with ⟨_, done, _, _⟩ | ⟨_, cr, raw', c, ran, _, _, rfl⟩
  · cases done.symm.trans entered
  · cases ran.symm.trans entered
    cases Frame.Run.exit_unique c t
    cases Subsingleton.elim c t
    exact NoCodeRunsAs.did_of_tried quiet

end Blanc.Lift
