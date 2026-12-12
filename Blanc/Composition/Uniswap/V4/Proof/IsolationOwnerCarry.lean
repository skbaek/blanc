import Blanc.Composition.Uniswap.V4.Proof.IsolationRecord
import Blanc.Composition.Uniswap.V4.Proof.IsolationLockedWalk
import Blanc.Composition.Uniswap.V4.Proof.RequestOwnerKept

/-!
# The owner word's carry: the record carry over the frames the unlocked walk enters (WP5, R3)

Goal `blanc-uniswap-line-v1`, WP5 (request isolation), item (c), the transfer guard's step (3).
`OwnerFrm` restricts the record carry's frames (`RecFrm`) to those whose quiet frames the unlocked
walk enters: a frame of the record carry that is finished and entered unlocked (with all its kept
descendants, `UnlockFrm.child`), or a request's own frame that stores nothing and whose kept calls run
such frames (the request's hops, entered locked). A quiet frame of the position manager among them
spares every owner word (`OwnerFrm.sparesOwner`: rows B2a–B2d, B2g, B2h by their store
classifications, B2c because the manager is unlocked, the callback because it stores nothing), so
the record carry with the owner word as its extra slot (`ownerCarry`, an instance of
`recordCarryOn`) keeps the owner of `t` at every node of every such frame.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

section
variable {L : List Item}

/-- **The frames of the owner carry, below lock holder `s`**: frames of the record carry finished and
entered unlocked, and a request's own frames (storing nothing, if of the position manager) whose
kept calls run frames of the owner carry. -/
inductive OwnerFrm (L : List Item) (s : Address) : Frame.Run.Node → Prop
  | unlocked {F : Frame.Run.Node} : RecFrm L s F → Frame.rawFinished F.exit = true →
      Unlocked F.start.state.world → OwnerFrm L s F
  | own {F : Frame.Run.Node} : ScopeFrame L F →
      (F.start.context.recipient = Posm.addr →
        ∀ x ∈ Frame.Run.spine F.run, ¬ Blanc.Lift.IsSStoreNode x) →
      (∀ {k : Nat} (d : RanAt F k), succeeded d.made.result = true → OwnerFrm L s d.childNode) →
      OwnerFrm L s F

/-- A frame of the owner carry is a frame of the record carry. -/
theorem OwnerFrm.toRec {s : Address} : ∀ {F : Frame.Run.Node}, OwnerFrm L s F → RecFrm L s F
  | _, .unlocked rec _ _ => rec
  | _, .own scope noStore children => .own scope noStore fun d kept => (children d kept).toRec

/-- A kept call of a frame of the owner carry runs a frame of the owner carry. -/
theorem OwnerFrm.descend (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    (apartC : ManagerConstApartIn L) {s : Address} (nonzero : s ≠ 0) {F : Frame.Run.Node} {i : Nat}
    (c : RanAt F i) (frm : OwnerFrm L s F) (kept : succeeded c.made.result = true) :
    OwnerFrm L s c.childNode := by
  cases frm with
  | unlocked rec fin start =>
    obtain ⟨child, entered⟩ := UnlockFrm.child runs apartC ⟨rec.scope, fin⟩ start c kept
    exact .unlocked (rec.descend runs callsBack nonzero c kept) child.finished entered
  | own _ _ children => exact children c kept

/-- **A quiet frame of the position manager the owner carry walks spares every owner word**, under
the record carry's hash premise. -/
theorem OwnerFrm.sparesOwner (runs : PosmCodeRunsIn L) (apartC : ManagerConstApartIn L) {s : Address}
    {key : World} {t : U256} (apart : PosmRecordApartIn L key t) {F : Frame.Run.Node}
    (frm : OwnerFrm L s F) (q : QuietFrm L s F) (frame : PosmFrame F) : SparesOwner F t := by
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  cases frm with
  | own _ noStore _ => exact fun w st => noStore recipient w st.1 st.2.1
  | unlocked _ fin start =>
    by_cases callback : entrySelector F = selCallbackEntry
    · have none := callback_noSStore_of_notManager callback frame q.scope.facts.frameSized_core
        (q.callback recipient callback)
      exact fun w st => none w st.1 st.2.1
    · obtain ⟨a, ap⟩ := apart F q.scope.listed frame
      refine posm_sparesOwner_of_unlocked runs apartC ⟨q.scope, fin⟩ start frame ?_ ap
      intro row
      simp only [rowB2ef, List.mem_cons, List.not_mem_nil, or_false] at row
      rcases row with entry | entry | entry
      · exact q.notShell ⟨recipient, by
          change entrySelector F ∈ shellSelectors
          simp only [shellSelectors, List.mem_cons, List.not_mem_nil, or_false]
          exact .inl entry⟩
      · exact q.notShell ⟨recipient, by
          change entrySelector F ∈ shellSelectors
          simp only [shellSelectors, List.mem_cons, List.not_mem_nil, or_false]
          exact .inr entry⟩
      · exact callback entry

/-- **The owner carry**: the frames of `OwnerFrm` keep `t`'s record as in `ref` and the owner word
of `t`, at every node, at every call's end, and at their finished exits. -/
theorem ownerCarry (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    (apartC : ManagerConstApartIn L) {key : World} {t : U256} (apart : PosmRecordApartIn L key t)
    {s : Address} (nonzero : s ≠ 0) (ref : World) :
    SpineCarry (OwnerFrm L s) (fun _ => False)
      (RecordKeptIn key t [tokenSlot t Posm.ownerOfBase] ref)
      (RecordSeen key t [tokenSlot t Posm.ownerOfBase] ref) :=
  recordCarryOn (fun frm => frm.toRec) (fun c frm kept => frm.descend runs callsBack apartC nonzero c kept)
    apart (fun _ h => by
      rw [List.mem_singleton.mp h]
      unfold tokenSlot hashSlot
      exact Nat.mod_lt _ (by decide))
    (fun F frm q frame w k hk store => by
      rw [List.mem_singleton.mp hk] at store
      exact frm.sparesOwner runs apartC apart q frame w store)
    ref

/-- The owner word of `t` is the word `Lp.owner` reads. -/
theorem owner_of_recordKeptIn {key ref w : World} {t : U256}
    (h : RecordKeptIn key t [tokenSlot t Posm.ownerOfBase] ref w) : Lp.owner w t = Lp.owner ref t := by
  have same := h.2 _ List.mem_cons_self
  unfold tokenSlot at same
  unfold Lp.owner
  rw [same]

end

end Blanc.V4.Proof
