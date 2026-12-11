import Blanc.Chain.PlaceCarry
import Blanc.Chain.DidCallSites
import Blanc.Chain.RecipientsFacts

/-!
# The place carry at every visit, rolled-back frames included

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC proxy's slots). `PlaceCarry` gives `Inv`
of `a`'s words before every *committed* instruction. A guard or a frame census reads every visit
of a root, including the frames of calls that are later rolled back (`Frame.Run.visits`). Inside
a rolled-back child the words evolve by the same steps, so the per-point rules give `Inv` there
too: each child frame, committed or not, is entered with `a`'s words as at the call site
(`enter_keeps`), and `place_carry_frame` applies to it on its own, provided the frame predicate
passes to every child that ran code (`descendAll`, not only to committed ones).

`visits_place`: for a frame `Frm` admits, entered where `a` holds `C` and `Inv` holds, every visit
of its run sees `Inv` of `a`'s words where it starts, and every visit that starts a frame is
admitted by `Frm`.
-/

namespace Blanc.Chain.PlaceCarry

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift

/-- The child frame of a node that calls a child which runs code (committed or not). -/
def childNode? : Frame.Run.Node → Option Frame.Run.Node
  | ⟨_, _, .callRan (cr := cr) (raw := raw) _ _ child _ _⟩ => some ⟨cr, raw, child⟩
  | ⟨_, _, .callRanEnd (cr := cr) (raw := raw) _ _ child _⟩ => some ⟨cr, raw, child⟩
  | _ => none

/-- **The frame predicate passes to every child that ran code**, rolled back or not: given `Frm`
of the frame, `Inv` at every node of its spine, and a node of its spine calling the child. -/
def DescendAll (a : Address) (Inv : (U256 → U256) → Prop) (Frm : Frame.Run.Node → Prop) : Prop :=
  ∀ F : Frame.Run.Node, Frm F → (∀ m ∈ Frame.Run.spine F.run, Inv (wordsOf a m.start.state.world)) →
    ∀ n ∈ Frame.Run.spine F.run, ∀ G, childNode? n = some G → Frm G

variable {a : Address} {Inv : (U256 → U256) → Prop} {Frm : Frame.Run.Node → Prop} {C : ByteArray}

private theorem words_eq_of_storage' {w w' : World}
    (h : (w'.state.get a).storage = (w.state.get a).storage) : wordsOf a w' = wordsOf a w := by
  funext k
  unfold wordsOf
  rw [h]

/-- A child entered from a node where `a` holds code `C` starts with `a`'s words and code as
there. -/
theorem child_start_words {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    {cr : Frame.Running} (hC : C.size ≠ 0) (stepped : step r = .ok (.spawn f p pc))
    (entered : enter f = .run cr) (code : r.state.world.state.getCode a = C) :
    wordsOf a cr.state.world = wordsOf a r.state.world ∧ cr.state.world.state.getCode a = C := by
  have coded : (r.state.world.state.get a).code.size ≠ 0 := by
    change (r.state.world.state.getCode a).size ≠ 0
    rw [code]
    exact hC
  obtain ⟨-, accounts⟩ := spawn_checkpoint_accounts stepped
  obtain ⟨hstorage, hcode, -⟩ := accounts a
  have hp := protected_of_code (hcode ▸ coded)
  have kept := (enter_keeps a _ hp (create_recipient_ne stepped coded)).1 _ entered
  refine ⟨words_eq_of_storage' (kept.storage.trans hstorage), ?_⟩
  unfold State.getCode
  rw [(enter_code stepped coded).1 cr entered]
  exact code

/-- The general form: a tail `t` of the spine of a frame `F` that `Frm` admits. -/
private theorem visits_place_from (rules : PlaceRules a Inv Frm) (all : DescendAll a Inv Frm)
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
    · exact visits_place_from rules all hC F frm code spineInv rest
        (spine_mem_parentNext onSpine rfl) path kept false enc counter (fun h => nomatch h) v hv
  | callDone hs he hres rest =>
    intro v hv
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · exact hereV v hv
    · exact visits_place_from rules all hC F frm code spineInv rest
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
        exact visits_place_from rules all hC ⟨_, _, ct⟩ frmG
          (spine_keep_code ct hC codeG).1 (place_carry_frame rules hC ⟨_, _, ct⟩ frmG codeG startInv).1 ct
          (by cases ct <;> simp only [Frame.Run.spine, List.mem_cons_self]) _ _ true _ 0
          (fun _ => frmG) v hv
      · rcases List.mem_cons.mp hv with hv | hv
        · cases hv
        · exact visits_place_from rules all hC F frm code spineInv rest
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
        exact visits_place_from rules all hC ⟨_, _, ct⟩ frmG
          (spine_keep_code ct hC codeG).1 (place_carry_frame rules hC ⟨_, _, ct⟩ frmG codeG startInv).1 ct
          (by cases ct <;> simp only [Frame.Run.spine, List.mem_cons_self]) _ _ true _ 0
          (fun _ => frmG) v hv
      · simp only [List.mem_singleton] at hv
        cases hv

/-- **`Inv` at every visit, and `Frm` at every frame start, rolled-back frames included.** For a
frame `Frm` admits, entered where `a` holds code `C` and `Inv` of `a`'s words holds, with the place
rules and `DescendAll`: every visit of its run sees `Inv` where it starts, and every visit that
starts a frame (`frameStart`) is admitted by `Frm`. -/
theorem visits_place (rules : PlaceRules a Inv Frm) (all : DescendAll a Inv Frm) (hC : C.size ≠ 0)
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
    exact visits_place_from rules all hC ⟨r, out, t⟩ frm (spine_keep_code t hC code).1
      (place_carry_frame rules hC _ frm code start).1 t
      (by cases t <;> simp only [Frame.Run.spine, List.mem_cons_self]) [] true true [] 0
      (fun _ => frm) w he

end Blanc.Chain.PlaceCarry
