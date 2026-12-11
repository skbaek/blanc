import Blanc.Chain.PlaceDestruct

/-!
# The place carry at every visit, `SELFDESTRUCT` allowed

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC proxy's upgraders, which self-destruct).
`visits_place` for `PlaceRulesD`: the per-frame carry is `place_carry_frameD`, which needs no
`noDestruct` obligation under forks without state gas. The traversal is `PlaceVisits`' own.
-/

namespace Blanc.Chain.PlaceCarry

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift

variable {a : Address} {Inv : (U256 → U256) → Prop} {Frm : Frame.Run.Node → Prop} {C : ByteArray}

/-- The general form: a tail `t` of the spine of a frame `F` that `Frm` admits. -/
private theorem visits_place_fromD (rules : PlaceRulesD a Inv Frm) (all : DescendAll a Inv Frm)
    (hC : C.size ≠ 0) (F : Frame.Run.Node) (frm : Frm F)
    (code : ∀ m ∈ Frame.Run.spine F.run, m.start.state.world.state.getCode a = C)
    (spineInv : ∀ m ∈ Frame.Run.spine F.run, Inv (wordsOf a m.start.state.world))
    {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (onSpine : (⟨r, out, t⟩ : Frame.Run.Node) ∈ Frame.Run.spine F.run)
    (path : List Nat) (kept start : Bool) (enc : List CallContext) (counter : Nat)
    (headFrm : start = true → Frm ⟨r, out, t⟩) :
    ∀ v, Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept start enc counter →
      Inv (wordsOf a v.node.start.state.world) ∧ (v.frameStart = true → Frm v.node) := by
  have here : Inv (wordsOf a r.state.world) := spineInv _ onSpine
  have hereV : ∀ v, Frame.Run.Event.visit v =
      Frame.Run.Event.visit ⟨⟨r, out, t⟩, path, kept, start, enc⟩ →
      Inv (wordsOf a v.node.start.state.world) ∧ (v.frameStart = true → Frm v.node) := by
    intro v hv
    cases hv
    exact ⟨here, headFrm⟩
  cases t with
  | halt | callDoneEnd =>
    intro v hv
    simp only [Frame.Run.eventsFrom, List.mem_singleton] at hv
    exact hereV v hv
  | next hs rest =>
    intro v hv
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · exact hereV v hv
    · exact visits_place_fromD rules all hC F frm code spineInv rest
        (spine_mem_parentNext onSpine rfl) path kept false enc counter (fun h => nomatch h) v hv
  | callDone hs he hres rest =>
    intro v hv
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · exact hereV v hv
    · exact visits_place_fromD rules all hC F frm code spineInv rest
        (spine_mem_parentNext onSpine rfl) path kept false enc (counter + 1) (fun h => nomatch h) v hv
  | callRan hs he ct hres rest =>
    intro v hv
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · exact hereV v hv
    · rcases List.mem_append.mp hv with hv | hv
      · have frmG : Frm ⟨_, _, ct⟩ := all F frm spineInv _ onSpine _ rfl
        obtain ⟨wordsEq, codeG⟩ := child_start_words hC hs he (code _ onSpine)
        have startInv : Inv (wordsOf a (Frame.Run.Node.start ⟨_, _, ct⟩).state.world) :=
          (congrArg Inv wordsEq).mpr here
        exact visits_place_fromD rules all hC ⟨_, _, ct⟩ frmG
          (spine_keep_code ct hC codeG).1 (place_carry_frameD rules hC ⟨_, _, ct⟩ frmG codeG startInv).1 ct
          (by cases ct <;> simp only [Frame.Run.spine, List.mem_cons_self]) _ _ true _ 0
          (fun _ => frmG) v hv
      · rcases List.mem_cons.mp hv with hv | hv
        · cases hv
        · exact visits_place_fromD rules all hC F frm code spineInv rest
            (spine_mem_parentNext onSpine rfl) path kept false enc (counter + 1) (fun h => nomatch h) v hv
  | callRanEnd hs he ct hres =>
    intro v hv
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · exact hereV v hv
    · rcases List.mem_append.mp hv with hv | hv
      · have frmG : Frm ⟨_, _, ct⟩ := all F frm spineInv _ onSpine _ rfl
        obtain ⟨wordsEq, codeG⟩ := child_start_words hC hs he (code _ onSpine)
        have startInv : Inv (wordsOf a (Frame.Run.Node.start ⟨_, _, ct⟩).state.world) :=
          (congrArg Inv wordsEq).mpr here
        exact visits_place_fromD rules all hC ⟨_, _, ct⟩ frmG
          (spine_keep_code ct hC codeG).1 (place_carry_frameD rules hC ⟨_, _, ct⟩ frmG codeG startInv).1 ct
          (by cases ct <;> simp only [Frame.Run.spine, List.mem_cons_self]) _ _ true _ 0
          (fun _ => frmG) v hv
      · simp only [List.mem_singleton] at hv
        cases hv

/-- **`Inv` at every visit, and `Frm` at every frame start, rolled-back frames included**
(`visits_place` for `PlaceRulesD`: frames running as `a` may end at a `SELFDESTRUCT`). For a
frame `Frm` admits, entered where `a` holds code `C` and `Inv` of `a`'s words holds, with the place
rules and `DescendAll`: every visit of its run sees `Inv` where it starts, and every visit that
starts a frame (`frameStart`) is admitted by `Frm`. -/
theorem visits_placeD (rules : PlaceRulesD a Inv Frm) (all : DescendAll a Inv Frm) (hC : C.size ≠ 0)
    (F : Frame.Run.Node) (frm : Frm F) (code : F.start.state.world.state.getCode a = C)
    (start : Inv (wordsOf a F.start.state.world)) :
    ∀ v ∈ Frame.Run.visits F.run, Inv (wordsOf a v.node.start.state.world) ∧
      (v.frameStart = true → Frm v.node) := by
  intro v hv
  obtain ⟨e, he, hx⟩ := List.mem_filterMap.mp hv
  cases e with
  | exit => cases hx
  | visit w =>
    simp only [Frame.Run.Event.visit?, Option.some.injEq] at hx
    subst hx
    rcases F with ⟨r, out, t⟩
    exact visits_place_fromD rules all hC ⟨r, out, t⟩ frm (spine_keep_code t hC code).1
      (place_carry_frameD rules hC _ frm code start).1 t
      (by cases t <;> simp only [Frame.Run.spine, List.mem_cons_self]) [] true true [] 0
      (fun _ => frm) w he

end Blanc.Chain.PlaceCarry
