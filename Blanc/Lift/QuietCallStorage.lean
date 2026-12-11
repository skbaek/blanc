import Blanc.Lift.QuietFrameStorage
import Blanc.Lift.CallKeepRun
import Blanc.Lift.CodeStarts
import Blanc.Chain.StaticSubtree
import Blanc.Lift.SpineTransient

/-!
# A value-free call whose code is quiet keeps every storage word

Contract-neutral. A call listed in what a run tried (`CallView.calls (CallView.tried t)`) ends in
the world its caller resumed in. For a value-free `CALL` that world holds every storage word of the
world the call started in, unless the call succeeded, and then it is the world the success names
(`tried_call_after`). When the callee's code, if it ran, is quiet (`QuietNode`: no `SSTORE`, no
message operation) and, if it finished, executes no `SELFDESTRUCT`, a success keeps every storage
word too (`callItemOf_wordsKept`). Code with no `SELFDESTRUCT` byte at an instruction start runs none
on the spine of a frame entered at pc `0` (`frame_spine_not_selfdestruct`).

The same holds of one account's transient storage (`TransientKept`): the world after a listed
value-free `CALL` is the world it started in unless the call succeeded (`tried_call_ends`), and a
success keeps account `a`'s transient storage when the callee's code, if it ran, executes no message
operation and a `TSTORE` only in a frame whose recipient is not `a` (`TransientQuietNode`), and no
`SELFDESTRUCT` when it finishes (`transientQuiet_finished`, `callItemOf_transientKept`). A revert
or halt resumes the caller in the call's checkpoint, transient storage included.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- **The world after a listed value-free call**: for a `CALL` with value `0` among the calls a run
tried at its own level, the world after it is the world it started in, or the call succeeded and
the world after it is the one its success names. -/
theorem tried_call_ends {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    {made : CallView.Call} {inside : List CallView.Item} {after : World}
    (mem : CallView.Item.call made inside after ∈ CallView.calls (CallView.tried t))
    (kind : made.message.kind = .call) (value : made.message.context.value = 0) :
    made.start = after ∨ ∃ out gas meter sub trail,
      made.result = .ok (.success out gas meter after sub trail) := by
  -- The world a value-free `CALL` resumes its caller in, from the child's result.
  have resumed : ∀ {child : Frame} {pending : Pending} {res : Except Fault Frame.Result}
      {s : Frame.State} {start : World}, start = child.checkpoint.world →
      resumeCaller r.context.block.rules child pending res = .ok s →
      start = s.world ∨ ∃ out gas meter sub trail,
        res = .ok (.success out gas meter s.world sub trail) := by
    intro child pending res s start startEq hr
    obtain ⟨res', rfl, hw⟩ := resumeCaller_ok_world hr
    cases res' with
    | success out gas meter w sub trail =>
      refine .inr ⟨out, gas, meter, sub, trail, ?_⟩
      rw [hw]
      rfl
    | revert => exact .inl (hw ▸ startEq)
    | halt => exact .inl (hw ▸ startEq)
  cases t with
  | stop => simp only [CallView.tried, CallView.calls, List.not_mem_nil] at mem
  | halt => simp only [CallView.tried, CallView.calls, List.not_mem_nil] at mem
  | next hs rest =>
    simp only [CallView.tried, CallView.calls] at mem
    exact tried_call_ends rest mem kind value
  | @callDone r child pending pc result s e hs he hr rest =>
    simp only [CallView.tried, CallView.calls] at mem
    rcases List.mem_cons.mp mem with h | h
    · cases h
      have entered : child.enteredWorld = child.checkpoint.world := by
        unfold Frame.enteredWorld
        rw [kind]
      exact resumed entered hr
    · exact tried_call_ends rest h kind value
  | @callRan r child pending pc cr raw s e hs he run hr rest =>
    simp only [CallView.tried, CallView.calls] at mem
    rcases List.mem_cons.mp mem with h | h
    · cases h
      have moved := (enter_call_world kind).1 cr he
      unfold Message.transfer at moved
      rw [ite_eq_right (fun h => h.2 value)] at moved
      exact resumed (Except.ok.inj moved).symm hr
    · exact tried_call_ends rest h kind value
  | callDoneEnd =>
    simp only [CallView.tried, CallView.calls, List.mem_singleton] at mem
    cases mem
    exact .inl rfl
  | callRanEnd =>
    simp only [CallView.tried, CallView.calls, List.mem_singleton] at mem
    cases mem
    exact .inl rfl
termination_by sizeOf t

/-- **The world after a listed value-free call**: for a `CALL` with value `0` among the calls a run
tried at its own level, the world after it holds every storage word of the world it started in, or
the call succeeded and the world after it is the one its success names. -/
theorem tried_call_after {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    {made : CallView.Call} {inside : List CallView.Item} {after : World}
    (mem : CallView.Item.call made inside after ∈ CallView.calls (CallView.tried t))
    (kind : made.message.kind = .call) (value : made.message.context.value = 0) :
    WordsKept made.start after ∨ ∃ out gas meter sub trail,
      made.result = .ok (.success out gas meter after sub trail) :=
  (tried_call_ends t mem kind value).imp_left fun (h : made.start = after) => h ▸ WordsKept.refl _

/-- **A value-free call whose code is quiet keeps every storage word**: for the call item of a
`CALL` with value `0` (`CallItemOf`), whose code, if it ran, executes no `SSTORE` and no message
operation, and no `SELFDESTRUCT` when it finishes, the world after it holds every storage word of
the world it started in, given what `tried_call_after` says of that world. -/
theorem callItemOf_wordsKept {child : Frame} {made : CallView.Call} {inside : List CallView.Item}
    {after : World} (item : CallItemOf child made inside) (kind : child.message.kind = .call)
    (value : child.message.context.value = 0)
    (quiet : ∀ {cr : Frame.Running} {raw : Except Fault Frame.Exit} (c : Frame.Run cr (.exit raw)),
      enter child = .run cr → ∀ x ∈ Frame.Run.spine c, QuietNode x)
    (noDestruct : ∀ {cr : Frame.Running} {bytes : Bytes} {s : Frame.State}
      (c : Frame.Run cr (.exit (.ok (.finished bytes s)))), enter child = .run cr →
      ∀ x ∈ Frame.Run.spine c, x.start.context.code.getOp x.start.pc ≠ some (.halt .selfdestruct))
    (ended : WordsKept made.start after ∨ ∃ out gas meter sub trail,
      made.result = .ok (.success out gas meter after sub trail)) :
    WordsKept made.start after := by
  rcases ended with kept | ⟨out, gas, meter, sub, trail, res⟩
  · exact kept
  rcases item with ⟨_, done, start, _⟩ | ⟨_, cr, raw, c, he, start, result, _⟩
  · rw [res] at done
    have moved := (enter_call_world kind).2 out gas meter after sub trail done
    have entered : child.enteredWorld = child.checkpoint.world := by
      unfold Frame.enteredWorld
      rw [kind]
    intro a k
    rw [start, entered, (transfer_storageKept moved fun _ hne => absurd value hne).2 a]
  · rw [res] at result
    obtain ⟨ex, hraw, hsettle⟩ := Except.bind_eq_ok result.symm
    have hw := (settle_world hsettle).1 kind
    subst hw
    rw [start]
    rcases ex with ⟨bytes, s⟩ | ⟨bytes, s⟩ | ⟨reason, s⟩
    · subst hraw
      exact (quiet_points_words c _ rfl (quiet c he)).2 bytes s rfl (noDestruct c he)
    · simp only [settle] at hsettle
      cases hsettle
    · simp only [settle] at hsettle
      cases hsettle

/-! ### An account's transient storage across a value-free call -/

/-- An account's transient storage is the same in two worlds. -/
def TransientKept (a : Address) (w w' : World) : Prop :=
  w'.transientStorage.getD a .empty = w.transientStorage.getD a .empty

/-- The node executes no message operation, and a `TSTORE` only in a frame whose recipient is not
`a`. -/
def TransientQuietNode (a : Address) (x : Frame.Run.Node) : Prop :=
  (∀ op, x.start.context.code.getOp x.start.pc ≠ some (.next (.message op))) ∧
    (x.start.context.code.getOp x.start.pc = some (.next (.plain .tstore)) →
      x.start.context.recipient ≠ a)

/-- A `TSTORE` keeps every other account's transient storage. -/
theorem tstore_other_transient {ctx : CallContext} {s s' : Frame.State}
    (run : NextOp.Run ctx s (.plain .tstore) s') {a : Address} (ha : a ≠ ctx.recipient) :
    s'.world.transientStorage.getD a .empty = s.world.transientStorage.getD a .empty := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftStore] at h
  split at h
  · cases h
  · rename_i m t hm
    obtain ⟨key, val, rest, -, -, hstk, -⟩ := TstoreRow.step_ok hm
    exact (step_tstore_world hstk run).2.2.2.2.2 a ha

/-- **A frame run that writes no transient word of `a` keeps `a`'s transient storage**: at a
finished exit, when its spine executes no message operation, a `TSTORE` only in a frame whose
recipient is not `a` (`TransientQuietNode`), and no `SELFDESTRUCT`. -/
theorem transientQuiet_finished (a : Address) : ∀ {r : Frame.Running} {e : Frame.Run.End}
    (t : Frame.Run r e) (out : Except Fault Frame.Exit) (he : e = .exit out),
    (∀ x ∈ Frame.Run.spine (he ▸ t), TransientQuietNode a x) →
    ∀ bytes s, out = .ok (.finished bytes s) →
      (∀ x ∈ Frame.Run.spine (he ▸ t), x.start.context.code.getOp x.start.pc ≠ some (.halt .selfdestruct)) →
      TransientKept a r.state.world s.world := by
  intro r e t
  induction t with
  | stop => intro _ he; cases he
  | @halt r0 o0 hs =>
    intro out he _ bytes s hout hsd
    cases he
    subst hout
    have hsd0 := hsd ⟨r0, _, .halt hs⟩ (by rw [Frame.Run.spine]; exact List.mem_singleton_self _)
    unfold TransientKept
    rw [(finished_step_state hsd0 hs).2]
  | @next r0 pc0 st0 e0 hs rest ih =>
    intro out he hq bytes s hout hsd
    subst he
    have hq0 := hq ⟨r0, _, .next hs rest⟩ (by rw [Frame.Run.spine]; exact List.mem_cons_self)
    have hrest : ∀ x ∈ Frame.Run.spine rest, TransientQuietNode a x := fun x hx =>
      hq x (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hx)
    have hstep : TransientKept a r0.state.world st0.world := by
      by_cases tstore : r0.context.code.getOp r0.pc = some (.next (.plain .tstore))
      · have hn : NextOp.step r0 (.plain .tstore) = .next pc0 st0 :=
          Except.ok.inj ((step_of_next tstore).symm.trans hs)
        exact tstore_other_transient ⟨r0.pc, pc0, .inl hn⟩ (Ne.symm (hq0.2 tstore))
      · unfold TransientKept
        rw [quiet_parentNext_transient (n := ⟨r0, _, .next hs rest⟩) (m := ⟨_, _, rest⟩) rfl rfl
          tstore]
    exact (ih out rfl hrest bytes s hout fun x hx =>
      hsd x (by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hx)).trans hstep
  | @callDone r0 _ _ _ _ _ _ hs he hr rest =>
    intro out heq hq
    subst heq
    obtain ⟨op, hop, -⟩ := spawn_opcode hs
    exact ((hq ⟨r0, _, .callDone hs he hr rest⟩ (by rw [Frame.Run.spine]; exact List.mem_cons_self)).1 op hop).elim
  | @callRan r0 _ _ _ _ _ _ _ hs he child hr rest =>
    intro out heq hq
    subst heq
    obtain ⟨op, hop, -⟩ := spawn_opcode hs
    exact ((hq ⟨r0, _, .callRan hs he child hr rest⟩ (by rw [Frame.Run.spine]; exact List.mem_cons_self)).1
      op hop).elim
  | @callDoneEnd r0 _ _ _ _ _ hs he hr =>
    intro out heq hq
    cases heq
    obtain ⟨op, hop, -⟩ := spawn_opcode hs
    exact ((hq ⟨r0, _, .callDoneEnd hs he hr⟩ (by rw [Frame.Run.spine]; exact List.mem_singleton_self _)).1
      op hop).elim
  | @callRanEnd r0 _ _ _ _ _ _ hs he child hr =>
    intro out heq hq
    cases heq
    obtain ⟨op, hop, -⟩ := spawn_opcode hs
    exact ((hq ⟨r0, _, .callRanEnd hs he child hr⟩ (by rw [Frame.Run.spine]; exact List.mem_singleton_self _)).1
      op hop).elim

/-- **A value-free call that writes no transient word of `a` keeps `a`'s transient storage**: for
the call item of a `CALL` with value `0` (`CallItemOf`), whose code, if it ran, executes no message
operation and a `TSTORE` only in a frame whose recipient is not `a`, and no `SELFDESTRUCT` when it
finishes, `a`'s transient storage in the world after it is as in the world it started in, given
what `tried_call_ends` says of that world. -/
theorem callItemOf_transientKept (a : Address) {child : Frame} {made : CallView.Call}
    {inside : List CallView.Item} {after : World} (item : CallItemOf child made inside)
    (kind : child.message.kind = .call) (value : child.message.context.value = 0)
    (quiet : ∀ {cr : Frame.Running} {raw : Except Fault Frame.Exit} (c : Frame.Run cr (.exit raw)),
      enter child = .run cr → ∀ x ∈ Frame.Run.spine c, TransientQuietNode a x)
    (noDestruct : ∀ {cr : Frame.Running} {bytes : Bytes} {s : Frame.State}
      (c : Frame.Run cr (.exit (.ok (.finished bytes s)))), enter child = .run cr →
      ∀ x ∈ Frame.Run.spine c, x.start.context.code.getOp x.start.pc ≠ some (.halt .selfdestruct))
    (ended : made.start = after ∨ ∃ out gas meter sub trail,
      made.result = .ok (.success out gas meter after sub trail)) :
    TransientKept a made.start after := by
  rcases ended with same | ⟨out, gas, meter, sub, trail, res⟩
  · rw [same]
    exact rfl
  rcases item with ⟨_, done, start, _⟩ | ⟨_, cr, raw, c, he, start, result, _⟩
  · rw [res] at done
    have moved := (enter_call_world kind).2 out gas meter after sub trail done
    unfold Message.transfer at moved
    rw [ite_eq_right (fun h => h.2 value)] at moved
    have entered : child.enteredWorld = child.checkpoint.world := by
      unfold Frame.enteredWorld
      rw [kind]
    rw [start, entered, Except.ok.inj moved]
    exact rfl
  · rw [res] at result
    obtain ⟨ex, hraw, hsettle⟩ := Except.bind_eq_ok result.symm
    have hw := (settle_world hsettle).1 kind
    subst hw
    rw [start]
    rcases ex with ⟨bytes, s⟩ | ⟨bytes, s⟩ | ⟨reason, s⟩
    · subst hraw
      exact transientQuiet_finished a c _ rfl (quiet c he) bytes s rfl (noDestruct c he)
    · simp only [settle] at hsettle
      cases hsettle
    · simp only [settle] at hsettle
      cases hsettle

/-- **Code with no `SELFDESTRUCT` byte at an instruction start runs none**: on the spine of a frame
of start-closed code `C`, entered at pc `0`, when no instruction start of `C` holds `0xFF`. -/
theorem frame_spine_not_selfdestruct {C : ByteArray} (hC : StartClosed C)
    (noFF : startsAll (fun b _ => b != 0xFF) (starts C.data.toList 0) C.data.toList = true)
    {F : Frame.Run.Node} (hcode : F.start.context.code = C) (hpc : F.start.pc = 0) :
    ∀ x ∈ Frame.Run.spine F.run,
      x.start.context.code.getOp x.start.pc ≠ some (.halt .selfdestruct) := by
  intro x hx hop
  obtain ⟨hxc, hxs⟩ := frame_spine_startAt hC hcode hpc x hx
  rw [hxc] at hop
  have hlt : x.start.pc < C.size := by
    by_contra hge
    rw [getOp_of_size_le (by omega)] at hop
    cases hop
  have hbyte := selfdestruct_byte _ ((getOp_spec _ _ hlt).2.1 _ hop)
  rcases hxs with hge | hs
  · omega
  · have hp : x.start.pc < C.data.toList.length := by
      rw [← ByteArray.size_eq_length]
      exact hlt
    have hP := startsAll_spec _ _ noFF _ hp hs
    rw [← ByteArray.getElem_eq_toList _ _ hlt, hbyte] at hP
    exact absurd hP (by decide)

end Blanc.Lift
