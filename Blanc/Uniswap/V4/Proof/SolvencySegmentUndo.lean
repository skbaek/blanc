import Blanc.Uniswap.V4.Proof.SolvencyUndo
import Blanc.Chain.SegmentPlaces

/-!
# The step inside one manager frame that is an undoing (history part D7)

Goal `blanc-uniswap-line-v1`, unit hist-d7. `StepSegmentTokenStatement` covers every step between
two boundaries of one manager frame, among them the step from a call the frame makes to the return
boundary of a child that did not commit (every place of the child is unkept, so no boundary lies
between). That step is an undoing: H7 restores the site's world. `stepUndoChild_token` carries the
invariant across it under `CreatorCoded`, which it needs only for the site's own account when the
child is a creation; here the site runs as the manager, whose code persists (`ManagerCoded`), so no
`CreatorCoded` premise is needed (`stepSameUndo_token`, `stepSameUndo_ether`, `stepSameUndo_ghost`).
A rollback of a root is handled as in `SolvencyUndo.lean`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open Classical

/-- At an undone child whose site lies in a frame running as the manager, every account's storage
and balance, and the transient storage, are as at the site. -/
theorem undo_accounts_manager {hist : History} {a b : hist.Place} {ctx : CallContext}
    (hfa : (hist.pt a).frame = some ctx) (hrun : RunsAs manager ctx = true) (hcode : ManagerCoded hist a)
    {w : Frame.Run.Visit} {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit} {pc : Nat}
    {st : Frame.State} (hva : (hist.pt a).visit = some w) (hhead : w.node.head = .callRan f cr raw pc st)
    (hcom : Frame.settlementCommits f raw = false)
    (hwa : hist.world a = w.node.start.state.world) (hwb : hist.world b = st.world) :
    (hist.world b).transientStorage = (hist.world a).transientStorage ∧
      ∀ x, ((hist.world b).state.get x).storage = ((hist.world a).state.get x).storage ∧
        ((hist.world b).state.get x).balance = ((hist.world a).state.get x).balance := by
  obtain ⟨h1, h2⟩ := undo_world hhead hcom
  have hctx : w.node.start.context = ctx := by
    have := (visit_frame hist a.val (hist.pt a) w (getElem?_pt hist a) hva).1
    rw [hfa, Option.some.injEq] at this
    exact this.symm
  have hrec : w.node.start.context.recipient = manager := by
    rw [hctx]
    unfold RunsAs at hrun
    exact beq_iff_eq.mp hrun
  have hsz : (w.node.start.state.world.state.get w.node.start.context.recipient).code.size ≠ 0 := by
    rw [hrec, ← hwa]
    exact hcode.size_ne
  rw [hwa, hwb]
  exact ⟨h1, fun x => h2 x (Or.inr (Or.inr hsz))⟩

/-- **The token step at an undone child of a manager frame's call** (no `CreatorCoded`). -/
theorem stepSameUndo_token (hO : OwedFacts) {hist : History} {c : Token} {p q a b : hist.Place}
    {L : Finset Bytes} (hm : SameManagerFrame hist a b) (hres : (hist.pt b).restored = true) :
    TokenStepFrom hist c p q a b L := by
  cases hc : (hist.pt b).closes
  · exact stepRollback_token hO hc hres
  intro hr hpa ha hnext hbq _ hs inv
  obtain ⟨ctx, hfa, hrun, -⟩ := hm
  obtain ⟨w, f, cr, raw, pc, st, hva, hhead, hcom, hka, hwa, hwb, hof, hsc⟩ := undo_site hr hpa ha hnext hc hres
  have hab := le_of_lt hnext.1
  obtain ⟨ht, hacc⟩ := undo_accounts_manager hfa hrun inv.code hva hhead hcom hwa hwb
  have hw : WordsEq (hist.world a) (hist.world b) := wordsEq_of_accounts ht (hacc manager).1
  have hbal : c.balance (hist.world b) manager = c.balance (hist.world a) manager := by
    rw [c.balance_local (hist.world b) (hist.world a) fun x _ k => by rw [(hacc x).1]]
  have hU := hsc c.addr fun w => c.balance w manager
  exact solvInvToken_transport hab inv hw (freshIn_seeded hr hpa hab hbq hs inv.kept)
    (parseZero_seeded hr hpa (le_trans hab hbq) hs inv.kept (hO.1.2.2.2 hist p a hr hpa))
    (stackLocks_undo hU inv.locks (locked_words hw) hof) (le_of_eq (effUnposted_undo hU c.addr))
    (inProgress_undo hU) (le_of_eq hbal.symm) (undo_coded hhead hcom hwa hwb inv.code)

/-- **The ether step at an undone child of a manager frame's call.** -/
theorem stepSameUndo_ether (hO : OwedFacts) {hist : History} {p q a b : hist.Place} {L : Finset Bytes}
    (hm : SameManagerFrame hist a b) (hres : (hist.pt b).restored = true) : EtherStepFrom hist p q a b L := by
  cases hc : (hist.pt b).closes
  · exact stepRollback_ether hO hc hres
  intro hr hpa ha hnext hbq _ hs inv
  obtain ⟨ctx, hfa, hrun, -⟩ := hm
  obtain ⟨w, f, cr, raw, pc, st, hva, hhead, hcom, hka, hwa, hwb, hof, hsc⟩ := undo_site hr hpa ha hnext hc hres
  have hab := le_of_lt hnext.1
  obtain ⟨ht, hacc⟩ := undo_accounts_manager hfa hrun inv.code hva hhead hcom hwa hwb
  have hw : WordsEq (hist.world a) (hist.world b) := wordsEq_of_accounts ht (hacc manager).1
  have hbal : etherBalance (hist.world b) = etherBalance (hist.world a) := by
    unfold etherBalance State.balance; rw [(hacc manager).2]
  have hU := hsc 0 etherBalance
  have hvb : (hist.pt b).visit = none :=
    (exit_point_shape hist b.val (hist.pt b) (getElem?_pt hist b) hc).2
  have hfl : etherInFlight hist b + etherSlack hist b = 0 := by
    unfold etherInFlight etherSlack; rw [hvb]; rfl
  exact solvInvEther_transport hab inv hw (freshIn_seeded hr hpa hab hbq hs inv.kept)
    (parseZero_seeded hr hpa (le_trans hab hbq) hs inv.kept (hO.1.2.2.2 hist p a hr hpa))
    (stackLocks_undo hU inv.locks (locked_words hw) hof) (le_of_eq (effUnposted_undo hU 0))
    (by rw [hfl]; exact Nat.zero_le _) (le_of_eq hbal.symm) (undo_coded hhead hcom hwa hwb inv.code)

/-- **The ghost step at an undone child of a manager frame's call.** -/
theorem stepSameUndo_ghost (hO : OwedFacts) {hist : History} {p q a b : hist.Place} {L : Finset Bytes}
    (hm : SameManagerFrame hist a b) (hres : (hist.pt b).restored = true) : GhostStepFrom hist p q a b L := by
  cases hc : (hist.pt b).closes
  · exact stepRollback_ghost hO hc hres
  intro hr hpa ha hnext hbq hs inv
  obtain ⟨ctx, hfa, hrun, -⟩ := hm
  obtain ⟨w, f, cr, raw, pc, st, hva, hhead, hcom, hka, hwa, hwb, -, -⟩ := undo_site hr hpa ha hnext hc hres
  have hab := le_of_lt hnext.1
  obtain ⟨ht, hacc⟩ := undo_accounts_manager hfa hrun inv.code hva hhead hcom hwa hwb
  exact ghostInv_transport hab inv (wordsEq_of_accounts ht (hacc manager).1)
    (freshIn_seeded hr hpa hab hbq hs inv.kept)
    (parseZero_seeded hr hpa (le_trans hab hbq) hs inv.kept (hO.1.2.2.2 hist p a hr hpa))
    (undo_coded hhead hcom hwa hwb inv.code)

end Blanc.V4.Proof
