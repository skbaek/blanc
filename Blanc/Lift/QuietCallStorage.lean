import Blanc.Lift.QuietFrameStorage
import Blanc.Lift.CallKeepRun
import Blanc.Lift.CodeStarts
import Blanc.Chain.StaticSubtree

/-!
# A value-free call whose code is quiet keeps every storage word

Contract-neutral. A call listed in what a run tried (`CallView.calls (CallView.tried t)`) ends in
the world its caller resumed in. For a value-free `CALL` that world holds every storage word of the
world the call started in, unless the call succeeded, and then it is the world the success names
(`tried_call_after`). When the callee's code, if it ran, is quiet (`QuietNode`: no `SSTORE`, no
message operation) and, if it finished, executes no `SELFDESTRUCT`, a success keeps every storage
word too (`callItemOf_wordsKept`). Code with no `SELFDESTRUCT` byte at an instruction start runs none
on the spine of a frame entered at pc `0` (`frame_spine_not_selfdestruct`).
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- **The world after a listed value-free call**: for a `CALL` with value `0` among the calls a run
tried at its own level, the world after it holds every storage word of the world it started in, or
the call succeeded and the world after it is the one its success names. -/
theorem tried_call_after {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    {made : CallView.Call} {inside : List CallView.Item} {after : World}
    (mem : CallView.Item.call made inside after ∈ CallView.calls (CallView.tried t))
    (kind : made.message.kind = .call) (value : made.message.context.value = 0) :
    WordsKept made.start after ∨ ∃ out gas meter sub trail,
      made.result = .ok (.success out gas meter after sub trail) := by
  -- The world a value-free `CALL` resumes its caller in, from the child's result.
  have resumed : ∀ {child : Frame} {pending : Pending} {res : Except Fault Frame.Result}
      {s : Frame.State} {start : World}, child.message.kind = .call →
      WordsKept start child.checkpoint.world →
      resumeCaller r.context.block.rules child pending res = .ok s →
      WordsKept start s.world ∨ ∃ out gas meter sub trail,
        res = .ok (.success out gas meter s.world sub trail) := by
    intro child pending res s start _ startKept hr
    obtain ⟨res', rfl, hw⟩ := resumeCaller_ok_world hr
    cases res' with
    | success out gas meter w sub trail =>
      refine .inr ⟨out, gas, meter, sub, trail, ?_⟩
      rw [hw]
      rfl
    | revert => exact .inl (hw ▸ startKept)
    | halt => exact .inl (hw ▸ startKept)
  cases t with
  | stop => simp only [CallView.tried, CallView.calls, List.not_mem_nil] at mem
  | halt => simp only [CallView.tried, CallView.calls, List.not_mem_nil] at mem
  | next hs rest =>
    simp only [CallView.tried, CallView.calls] at mem
    exact tried_call_after rest mem kind value
  | @callDone r child pending pc result s e hs he hr rest =>
    simp only [CallView.tried, CallView.calls] at mem
    rcases List.mem_cons.mp mem with h | h
    · cases h
      have entered : child.enteredWorld = child.checkpoint.world := by
        unfold Frame.enteredWorld
        rw [kind]
      exact resumed kind (entered ▸ WordsKept.refl _) hr
    · exact tried_call_after rest h kind value
  | @callRan r child pending pc cr raw s e hs he run hr rest =>
    simp only [CallView.tried, CallView.calls] at mem
    rcases List.mem_cons.mp mem with h | h
    · cases h
      have moved := (enter_call_world kind).1 cr he
      exact resumed kind (fun a k => by
        rw [(transfer_storageKept moved fun _ hne => absurd value hne).2 a]) hr
    · exact tried_call_after rest h kind value
  | callDoneEnd =>
    simp only [CallView.tried, CallView.calls, List.mem_singleton] at mem
    cases mem
    exact .inl (WordsKept.refl _)
  | callRanEnd =>
    simp only [CallView.tried, CallView.calls, List.mem_singleton] at mem
    cases mem
    exact .inl (WordsKept.refl _)
termination_by sizeOf t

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
