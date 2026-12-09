import Blanc.Chain.SpineStep

/-!
# Nonempty account code inside frame execution

A frame step keeps nonempty code. A spawned creation cannot enter at its
address, and its code deposit is at a different address. Each return keeps the
code, whether it takes the child's successful world or the spawning checkpoint.
-/

namespace Blanc.Chain

open Jaune

private def ResultCode (a : Address) (code : ByteArray) : Except Fault Frame.Result → Prop
  | .ok (.success _ _ _ w _ _) => w.state.getCode a = code
  | _ => True

private theorem success_code_of_done {a : Address} {code : ByteArray} {r : Frame.Running}
    {child : Frame} {p : Pending} {pc : Nat} {res : Except Fault Frame.Result}
    (hsize : code.size ≠ 0) (hcode : r.state.world.state.getCode a = code)
    (hs : step r = .ok (.spawn child p pc)) (he : enter child = .done res) :
    ResultCode a code res := by
  have hc : (r.state.world.state.get a).code.size ≠ 0 := by
    change (r.state.world.state.getCode a).size ≠ 0
    rwa [hcode]
  rcases res with fault | result
  · trivial
  cases result with
  | success bytes gas meter world sub trail =>
    exact ((enter_code hs hc).2 bytes gas meter world sub trail he).trans hcode
  | revert | halt => trivial

private theorem success_code_of_run {a : Address} {code : ByteArray} {r : Frame.Running}
    {child : Frame} {p : Pending} {pc : Nat} {raw : Except Fault Frame.Exit}
    (hsize : code.size ≠ 0) (hcode : r.state.world.state.getCode a = code)
    (hs : step r = .ok (.spawn child p pc))
    (hraw : ∀ e, raw = .ok e → e.state.world.state.getCode a = code) :
    ResultCode a code (raw >>= settle child) := by
  generalize hsettled : (raw >>= settle child) = res
  rcases res with fault | result
  · trivial
  cases result with
  | success bytes gas meter world sub trail =>
    obtain ⟨e, he, hsettle⟩ := Except.bind_eq_ok hsettled
    have hc : (r.state.world.state.get a).code.size ≠ 0 := by
      change (r.state.world.state.getCode a).size ≠ 0
      rwa [hcode]
    exact ((settle_world hsettle).2 a (create_recipient_ne hs hc)).code.trans (hraw e he)
  | revert | halt => trivial

private theorem afterWorld_keeps_code {a : Address} {code : ByteArray}
    {saved : Frame.State} {res : Frame.Result}
    (hck : saved.world.state.getCode a = code) (hres : ResultCode a code (.ok res)) :
    (afterWorld saved res).state.getCode a = code := by
  cases res with
  | success => exact hres
  | revert | halt => exact hck

private theorem resume_keeps_code {a : Address} {code : ByteArray} {r : Frame.Running}
    {child : Frame} {p : Pending} {pc : Nat} {res : Except Fault Frame.Result}
    (hsize : code.size ≠ 0) (hcode : r.state.world.state.getCode a = code)
    (hs : step r = .ok (.spawn child p pc)) (hres : ResultCode a code res) :
    (∀ s, resumeCaller r.context.block.rules child p res = .ok s → s.world.state.getCode a = code) ∧
      (∀ e, resumeCaller r.context.block.rules child p res = .error (.ok e) →
        e.state.world.state.getCode a = code) := by
  have hc : (r.state.world.state.get a).code.size ≠ 0 := by
    change (r.state.world.state.getCode a).size ≠ 0
    rwa [hcode]
  have hck : child.checkpoint.world.state.getCode a = code :=
    (step_code (out := .spawn child p pc) hc hs : _ = _).trans hcode
  constructor
  · intro s hr
    obtain ⟨result, rfl, hw⟩ := resumeCaller_ok_world hr
    rw [hw]
    exact afterWorld_keeps_code hck hres
  · intro e hr
    obtain ⟨result, rfl, hw⟩ := resumeCaller_error_world hr
    rw [hw]
    exact afterWorld_keeps_code hck hres

/-- A continuation after a child that finished at entry keeps the caller's nonempty code. -/
theorem spawn_resume_done_code {a : Address} {code : ByteArray} {r : Frame.Running}
    {child : Frame} {p : Pending} {pc : Nat} {res : Except Fault Frame.Result} {s : Frame.State}
    (hsize : code.size ≠ 0) (hcode : r.state.world.state.getCode a = code)
    (hs : step r = .ok (.spawn child p pc)) (he : enter child = .done res)
    (hres : resumeCaller r.context.block.rules child p res = .ok s) :
    s.world.state.getCode a = code :=
  (resume_keeps_code hsize hcode hs (success_code_of_done hsize hcode hs he)).1 _ hres

/-- A continuation after a child that ran inherits the code from its successful outcome or the
caller checkpoint. -/
theorem spawn_resume_ran_code {a : Address} {code : ByteArray} {r : Frame.Running}
    {child : Frame} {p : Pending} {pc : Nat} {raw : Except Fault Frame.Exit} {s : Frame.State}
    (hsize : code.size ≠ 0) (hcode : r.state.world.state.getCode a = code)
    (hs : step r = .ok (.spawn child p pc))
    (hraw : ∀ e, raw = .ok e → e.state.world.state.getCode a = code)
    (hres : resumeCaller r.context.block.rules child p (raw >>= settle child) = .ok s) :
    s.world.state.getCode a = code :=
  (resume_keeps_code hsize hcode hs (success_code_of_run hsize hcode hs hraw)).1 _ hres

/-- Every event and every available raw exit world of the run keeps the code held at its start.
The event assertion applies before or after any ancestor's settlement decision. -/
theorem frame_events_keep_code {a : Address} {code : ByteArray} {r : Frame.Running}
    {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) (hsize : code.size ≠ 0)
    (hcode : r.state.world.state.getCode a = code) (path : List Nat) (kept start : Bool)
    (enc : List CallContext) (counter : Nat) :
    (∀ e, out = .ok e → e.state.world.state.getCode a = code) ∧
      ∀ ev ∈ Frame.Run.eventsFrom t path kept start enc counter,
        ∀ b c outer, (eventPoint b c outer ev).1.world.state.getCode a = code := by
  have hc : (r.state.world.state.get a).code.size ≠ 0 := by
    change (r.state.world.state.getCode a).size ≠ 0
    rwa [hcode]
  cases t with
  | halt hs =>
    refine ⟨?_, ?_⟩
    · intro e he
      subst out
      exact (step_code (out := .exit e) hc hs : _ = _).trans hcode
    · intro ev hm b c outer
      rw [Frame.Run.eventsFrom] at hm
      rcases List.mem_singleton.mp hm with rfl
      exact hcode
  | next hs rest =>
    have hnext : _ = code := (step_code hc hs : _ = _).trans hcode
    obtain ⟨hout, hrest⟩ := frame_events_keep_code rest hsize hnext path kept false enc counter
    refine ⟨hout, fun ev hm b c outer => ?_⟩
    rw [Frame.Run.eventsFrom] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hcode
    · exact hrest ev hm b c outer
  | callDone hs he hres rest =>
    have hnext := (resume_keeps_code hsize hcode hs (success_code_of_done hsize hcode hs he)).1 _ hres
    obtain ⟨hout, hrest⟩ := frame_events_keep_code rest hsize hnext path kept false enc (counter + 1)
    refine ⟨hout, fun ev hm b c outer => ?_⟩
    rw [Frame.Run.eventsFrom] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hcode
    · exact hrest ev hm b c outer
  | @callRan _ f _ _ _ raw _ _ hs he child hres rest =>
    have hchild := ((enter_code hs hc).1 _ he).trans hcode
    obtain ⟨hraw, hchildren⟩ := frame_events_keep_code child hsize hchild (path ++ [counter])
      (kept && Frame.settlementCommits f raw) true (r.context :: enc) 0
    have hnext := (resume_keeps_code hsize hcode hs (success_code_of_run hsize hcode hs hraw)).1 _ hres
    obtain ⟨hout, hrest⟩ := frame_events_keep_code rest hsize hnext path kept false enc (counter + 1)
    refine ⟨hout, fun ev hm b c outer => ?_⟩
    rw [Frame.Run.eventsFrom] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hcode
    · rcases List.mem_append.mp hm with hm | hm
      · exact hchildren ev hm b c outer
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact hnext
        · exact hrest ev hm b c outer
  | callDoneEnd hs he hres =>
    have hout := (resume_keeps_code hsize hcode hs (success_code_of_done hsize hcode hs he)).2
    refine ⟨fun e he' => hout e (hres.trans (congrArg Except.error he')), fun ev hm b c outer => ?_⟩
    rw [Frame.Run.eventsFrom] at hm
    rcases List.mem_singleton.mp hm with rfl
    exact hcode
  | callRanEnd hs he child hres =>
    have hchild := ((enter_code hs hc).1 _ he).trans hcode
    obtain ⟨hraw, hchildren⟩ := frame_events_keep_code child hsize hchild (path ++ [counter])
      false true (r.context :: enc) 0
    have hresume := (resume_keeps_code hsize hcode hs (success_code_of_run hsize hcode hs hraw)).2
    have hout : ∀ e, out = .ok e → e.state.world.state.getCode a = code :=
      fun e he' => hresume e (hres.trans (congrArg Except.error he'))
    refine ⟨hout, fun ev hm b c outer => ?_⟩
    rw [Frame.Run.eventsFrom] at hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hcode
    · rcases List.mem_append.mp hm with hm | hm
      · exact hchildren ev hm b c outer
      · rcases List.mem_singleton.mp hm with rfl
        change ((exitWorld? out).getD r.state.world).state.getCode a = code
        cases h : out with
        | error => exact hcode
        | ok e =>
          cases e <;> exact hout _ h
termination_by sizeOf t

/-- Every point of a root preserves nonempty code present at both checkpoint and interpreter
entry, provided any code deposit is at a different address. -/
theorem root_points_keep_code {a : Address} {code : ByteArray} (root : TopLevel.Execution) (b : Nat)
    (hsize : code.size ≠ 0) (hck : root.frame.checkpoint.world.state.getCode a = code)
    (hentry : root.running.state.world.state.getCode a = code)
    (hdeposit : root.frame.message.kind = .call ∨ root.frame.message.context.recipient ≠ a) :
    ∀ point ∈ rootPoints b root, point.world.state.getCode a = code := by
  obtain ⟨hout, hev⟩ := frame_events_keep_code root.run hsize hentry [] true true [] 0
  intro point hp
  unfold rootPoints at hp
  dsimp only at hp
  rcases List.mem_append.mp hp with hm | hm
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hm
    obtain ⟨outer, event, hs, rfl⟩ := eventPoints_getElem _ _ _ _ _ _ hj
    exact hev _ (List.mem_of_getElem? hs) _ _ _
  · rcases List.mem_cons.mp hm with rfl | hm
    · change ((exitWorld? root.outcome).getD root.running.state.world).state.getCode a = code
      cases he : root.outcome with
      | error => exact hentry
      | ok e => cases e <;> exact hout _ he
    · rcases List.mem_singleton.mp hm with rfl
      change (settledWorld root).state.getCode a = code
      unfold settledWorld
      split
      · rename_i output gas meter w sub trail hs
        unfold TopLevel.Execution.settled at hs
        obtain ⟨e, he, hsettle⟩ := Except.bind_eq_ok hs
        exact ((settle_world hsettle).2 a hdeposit).code.trans (hout e he)
      · exact hck

end Blanc.Chain
