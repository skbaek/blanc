import Blanc.Chain.CodeKeeps
import Blanc.Chain.RecipientsFacts
import Blanc.Chain.ScanUndoPlaces
import Blanc.Chain.SpineStep

/-!
# Storage at a call that finishes during entry

A caller resuming from a result produced at entry spawned a call. A creation
that passes its entry checks enters the interpreter. The call checkpoint
preserves the site's state and transient storage, and the child can move
balances while keeping protected accounts.
-/

namespace Blanc.Chain

open Jaune

private theorem spawn_enter_done_kind {r : Frame.Running} {child : Frame} {p : Pending}
    {pc : Nat} {result : Frame.Result} (hs : step r = .ok (.spawn child p pc))
    (he : enter child = .done (.ok result)) : child.message.kind = .call := by
  cases hk : child.message.kind with
  | call => rfl
  | create =>
    have ha := (step_spawn_kindCoherent hs).mp hk
    unfold enter enterWith at he
    dsimp only at he
    rw [ha] at he
    split at he <;> cases he

/-- On child entry, every account with code keeps its persistent and transient words and its code.
The child can be a call or a creation, and the spawning frame can itself own the account. -/
theorem callRan_entry_words {n : Frame.Run.Node} {f : Frame} {cr : Frame.Running}
    {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State} {a : Address}
    (head : n.head = .callRan f cr raw pc s) (coded : (n.start.state.world.state.get a).code.size ≠ 0) :
    (∀ k, sload a cr.state.world k = sload a n.start.state.world k) ∧
    (∀ k, tload a cr.state.world k = tload a n.start.state.world k) ∧
    (cr.state.world.state.get a).code = (n.start.state.world.state.get a).code := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | callRan hs he child resume rest =>
    simp only [Frame.Run.Node.head, Frame.Run.Head.callRan.injEq] at head
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := head
    obtain ⟨ht, accounts⟩ := spawn_checkpoint_accounts hs
    obtain ⟨hstorage, hcode, _⟩ := accounts a
    have hp := protected_of_code (hcode ▸ coded)
    have kept := (enter_keeps a _ hp (create_recipient_ne hs coded)).1 _ he
    exact ⟨fun k => by rw [kept.sload_eq, sload, hstorage]; rfl,
      fun k => by rw [kept.tload_eq, tload, ht]; rfl, kept.code.trans hcode⟩
  | halt | next | callDone | callDoneEnd | callRanEnd => cases head

/-- The entry world recorded for an immediate call keeps each persistent slot at the call site. -/
theorem callDone_entry_words {n : Frame.Run.Node} {f : Frame} {res : Except Fault Frame.Result}
    {pc : Nat} {s : Frame.State} {a : Address} (head : n.head = .callDone f res pc s) :
    ∀ k, sload a f.enteredWorld k = sload a n.start.state.world k := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | callDone stepped entered returned rest =>
    simp only [Frame.Run.Node.head, Frame.Run.Head.callDone.injEq] at head
    obtain ⟨rfl, rfl, rfl, rfl⟩ := head
    obtain ⟨result, rfl, _⟩ := resumeCaller_ok_world returned
    have kind := spawn_enter_done_kind stepped entered
    obtain ⟨state, _⟩ := checkpoint_call_world stepped kind
    intro k
    unfold Frame.enteredWorld sload
    rw [kind, state]
  | halt | next | callRan | callDoneEnd | callRanEnd => cases head

/-- A caller that resumes after a child finished at entry keeps every protected account at the
call site, including its own. -/
theorem parentNext_done_keeps {n next : Frame.Run.Node} {a : Address}
    (hd : IsDoneCall n = true) (hn : n.parentNext = some next)
    (ha : n.start.state.world.state.Protected a) :
    AccountKept a n.start.state.world next.start.state.world := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | callDone hs he hres rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hn
    subst next
    obtain ⟨result, rfl, hworld⟩ := resumeCaller_ok_world hres
    have hk := spawn_enter_done_kind hs he
    obtain ⟨hstate, htransient⟩ := checkpoint_call_world hs hk
    have hck : AccountKept a r.state.world _ :=
      AccountKept.of_get (congrArg (fun s : State => s.get a) hstate) htransient
    change AccountKept a r.state.world _
    rw [hworld]
    cases result with
    | success bytes gas meter w sub trail =>
      exact hck.trans ((enter_keeps a _ (hck.prot ha) (.inl hk)).2 bytes gas meter w sub trail he)
    | revert => exact hck
    | halt => exact hck
  | halt | next | callRan | callDoneEnd | callRanEnd =>
    simp only [IsDoneCall, Frame.Run.Node.head, reduceCtorEq] at hd

/-- A frame entered with a protected recipient or empty code has the same property at each node
on its spine. -/
theorem spine_recipientOK {F n : Frame.Run.Node} (hF : RecipientOK F.start)
    (hn : n ∈ Frame.Run.spine F.run) : RecipientOK n.start := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hn
  have hd : i < (spinePos F.run).length := by
    rw [spinePos_length]
    exact (List.getElem?_eq_some_iff.mp hi).1
  have hv := (spine_events F.run [] true true [] 0 i n _ hi (List.getElem?_eq_getElem hd)).1
  exact eventsFrom_recipientOK F.run [] true true [] 0 hF _ (List.mem_of_getElem? hv)

end Blanc.Chain
