import Blanc.Chain.StaticCallFacts

/-!
# What a static call leaves of the world, whatever code it ran

`WorldKept w w'`: the accounts with a nonce or code keep their storage, code and nonce, transient
storage is the same (`ProtectedKept`), and no account without code got any. `static_child_worldKept`:
a static child that succeeds hands back such a world. Equality of worlds is not claimed: inside a
static call a `CALLCODE` may still send value from an account to itself.
-/

namespace Blanc.Chain

open Jaune

/-- No account without code got any. -/
def CodelessKept (w w' : World) : Prop :=
  ∀ a, (w.state.get a).code.size = 0 → (w'.state.get a).code.size = 0

/-- What a static call keeps, whatever code it runs. -/
structure WorldKept (w w' : World) : Prop where
  accounts : ProtectedKept w w'
  codeless : CodelessKept w w'

theorem WorldKept.refl (w : World) : WorldKept w w := ⟨.refl w, fun _ h => h⟩

theorem WorldKept.trans {u v w : World} (first : WorldKept u v) (second : WorldKept v w) :
    WorldKept u w :=
  ⟨first.accounts.trans second.accounts, fun a h => second.codeless a (first.codeless a h)⟩

/-- Every account has the same code. -/
theorem WorldKept.code {w w' : World} (kept : WorldKept w w') (a : Address) :
    (w'.state.get a).code = (w.state.get a).code := by
  by_cases coded : (w.state.get a).code.size = 0
  · have none := kept.codeless a coded
    exact (ByteArray.size_eq_zero_iff.mp none).trans (ByteArray.size_eq_zero_iff.mp coded).symm
  · exact (kept.accounts.2 a (.inr coded)).2.1

/-- An account with code keeps its storage. -/
theorem WorldKept.storage {w w' : World} (kept : WorldKept w w') {a : Address}
    (coded : (w.state.get a).code.size ≠ 0) : (w'.state.get a).storage = (w.state.get a).storage :=
  (kept.accounts.2 a (.inr coded)).1

private theorem setBalance_codeless (st : State) (b : Address) (v : U256) {a : Address}
    (none : (st.get a).code.size = 0) : ((st.setBalance b v).get a).code.size = 0 := by
  by_cases same : b = a
  · subst same
    unfold State.setBalance State.writeAccount
    dsimp only
    split
    · rw [State.get_erase_self]
      rfl
    · rw [State.get_insert_self]
      exact none
  · unfold State.setBalance
    rw [State.get_writeAccount_ne _ _ same]
    exact none

private theorem transfer_codeless {m : Message} {w w' : World} (moved : m.transfer w = .ok w') :
    CodelessKept w w' := by
  intro a none
  unfold Message.transfer at moved
  split at moved
  · split at moved
    · cases moved
    · rename_i w₁ taken
      cases moved
      unfold World.subtractBalance State.subtractBalance at taken
      split at taken
      · cases taken
      · cases taken
        exact setBalance_codeless _ _ _ (setBalance_codeless _ _ _ none)
  · cases moved
    exact none

/-- The entry of a call child, and its success at entry. -/
private theorem enter_codeless {f : Frame} (call : f.message.kind = .call) :
    (∀ cr, enter f = .run cr → CodelessKept f.checkpoint.world cr.state.world) ∧
      (∀ out gas meters w sub trail, enter f = .done (.ok (.success out gas meters w sub trail)) →
        CodelessKept f.checkpoint.world w) :=
  ⟨fun cr h => transfer_codeless ((enter_call_world call).1 cr h),
    fun out gas meters w sub trail h =>
      transfer_codeless ((enter_call_world call).2 out gas meters w sub trail h)⟩

/-- A step of a static frame writes nothing, so its outcome carries the very same accounts. -/
private theorem static_step_codeless {r : Frame.Running} {out : Step}
    (static : r.context.isStatic = true) (stepped : step r = .ok out) :
    match out with
    | .next _ s => CodelessKept r.state.world s.world
    | .exit e => CodelessKept r.state.world e.state.world
    | .spawn child _ _ => CodelessKept r.state.world child.checkpoint.world := by
  have h := step_wk (R := fun st _ => st = r.state.world.state) (closed_of_static static) rfl stepped
  cases out
  all_goals
    intro a none
    rw [show _ = _ from h]
    exact none

/-- The caller's world after a call child handed back `res`. -/
private theorem resume_codeless {saved : Frame.State} {w : World} (before : CodelessKept w saved.world)
    {res : Frame.Result}
    (success : ∀ o g m w' sub tr, res = .success o g m w' sub tr → CodelessKept saved.world w') :
    CodelessKept w (afterWorld saved res) := by
  cases res with
  | success o g m w' sub tr => exact fun a h => success o g m w' sub tr rfl a (before a h)
  | revert | halt => exact before

/-- A static run gives no account code. -/
theorem static_run_codeless {r : Frame.Running} {out : Except Fault Frame.Exit}
    (run : Frame.Run r (.exit out)) (static : r.context.isStatic = true) {x : Frame.Exit}
    (ended : out = .ok x) : CodelessKept r.state.world x.state.world := by
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
      (out : Except Fault Frame.Exit), e = .exit out → r.context.isStatic = true →
      ∀ x, out = .ok x → CodelessKept r.state.world x.state.world from
    aux run out rfl static x ended
  clear ended x static run out r
  intro r e t
  -- A call child that settled to a success ends in the world of its own exit.
  have settled : ∀ {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit},
      f.message.kind = .call → f.message.context.isStatic = true → enter f = .run cr →
      (cr.context.isStatic = true → ∀ x, raw = .ok x → CodelessKept cr.state.world x.state.world) →
      ∀ o g m w sub tr, raw >>= settle f = .ok (.success o g m w sub tr) →
        CodelessKept f.checkpoint.world w := by
    intro f cr raw call child entered inside o g m w sub tr result
    obtain ⟨x, ended, settles⟩ := Except.bind_eq_ok result
    rw [(settle_world settles).1 call]
    have kept := inside (by rw [Frame.enter_run_context entered]; exact child) x ended
    exact fun a h => kept a ((enter_codeless call).1 _ entered a h)
  induction t with
  | stop => intro out h; cases h
  | halt stepped =>
    intro out h static x ended
    cases h
    subst ended
    exact static_step_codeless static stepped
  | next stepped rest ih =>
    intro out h static x ended
    exact fun a none => ih out h static x ended a (static_step_codeless static stepped a none)
  | callDone stepped entered resumed rest ih =>
    intro out h static x ended
    obtain ⟨res, rfl, after⟩ := resumeCaller_ok_world resumed
    refine fun a none => ih out h static x ended a ?_
    rw [after]
    exact resume_codeless (static_step_codeless static stepped) (fun o g m w sub tr same =>
      (enter_codeless (step_spawn_static stepped static).1).2 o g m w sub tr (same ▸ entered)) a none
  | callRan stepped entered child resumed rest childIH ih =>
    intro out h static x ended
    obtain ⟨call, inner⟩ := step_spawn_static stepped static
    obtain ⟨res, result, after⟩ := resumeCaller_ok_world resumed
    refine fun a none => ih out h static x ended a ?_
    rw [after]
    exact resume_codeless (static_step_codeless static stepped) (fun o g m w sub tr same =>
      settled call inner entered (childIH _ rfl) o g m w sub tr (same ▸ result)) a none
  | callDoneEnd stepped entered resumed =>
    intro out h static x ended
    cases h
    subst ended
    obtain ⟨res, rfl, after⟩ := resumeCaller_error_world resumed
    rw [after]
    exact resume_codeless (static_step_codeless static stepped) (fun o g m w sub tr same =>
      (enter_codeless (step_spawn_static stepped static).1).2 o g m w sub tr (same ▸ entered))
  | callRanEnd stepped entered child resumed childIH =>
    intro out h static x ended
    cases h
    subst ended
    obtain ⟨call, inner⟩ := step_spawn_static stepped static
    obtain ⟨res, result, after⟩ := resumeCaller_error_world resumed
    rw [after]
    exact resume_codeless (static_step_codeless static stepped) (fun o g m w sub tr same =>
      settled call inner entered (childIH _ rfl) o g m w sub tr (same ▸ result))

/-- **A static child that succeeds, whatever its code**, hands back a world that keeps the world it
was entered in. It finished at entry with `res`, or ran and settled to it. -/
theorem static_child_worldKept {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (stepped : step r = .ok (.spawn child p pc)) (static : child.message.context.isStatic = true)
    {res : Except Fault Frame.Result}
    (ran : enter child = .done res ∨
      ∃ (cr : Frame.Running) (raw : Except Fault Frame.Exit), Nonempty (Frame.Run cr (.exit raw)) ∧
        enter child = .run cr ∧ res = raw >>= settle child)
    {out : Bytes} {gas : Nat} {sg : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (success : res = .ok (.success out gas sg w sub trail)) :
    WorldKept child.enteredWorld w := by
  refine ⟨static_child_keeps stepped static ran success, ?_⟩
  have call := static_spawn_call stepped static
  have entry : child.enteredWorld = child.checkpoint.world := by
    unfold Frame.enteredWorld
    rw [call]
  rw [entry]
  rcases ran with done | ⟨cr, raw, ⟨run⟩, entered, result⟩
  · exact (enter_codeless call).2 out gas sg w sub trail (done.trans (congrArg _ success))
  · rw [success] at result
    obtain ⟨x, ended, settles⟩ := Except.bind_eq_ok result.symm
    rw [(settle_world settles).1 call]
    have inside := static_run_codeless run (by rw [Frame.enter_run_context entered]; exact static) ended
    exact fun a h => inside a ((enter_codeless call).1 _ entered a h)

end Blanc.Chain
