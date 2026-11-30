import Blanc.Lift.CheckFast
import Blanc.Lift.SpinePrefix

/-! # Straight-line traces on a frame spine

Recover the actual next-operation runs along a checked list of predecessor
positions. Each edge must be certified before the walk uses it.
-/

namespace Blanc.Lift

open Jaune

def NextTrace : List NextOp → Frame.Run.Node → Frame.Run.Node → Prop
  | [], nd, last => nd = last
  | op :: ops, nd, last =>
    ∃ nx, nd.parentNext = some nx ∧
      NextOp.At nd.start.context.code nd.start.pc op ∧
      NextOp.Run nd.start.context nd.start.state op nx.start.state ∧
      NextTrace ops nx last

def nextTraceOk (dec : Nat → Option Op) (pred : Nat → Nat → Bool) (last : Nat) :
    List (Nat × NextOp) → Bool
  | [] => true
  | (pc, op) :: path =>
    pred ((path.head?.map Prod.fst).getD last) pc && nextAtD dec pc op &&
      nextTraceOk dec pred last path

/-- Recover each selected continuing step from the actual frame. The
predecessor premise supplies the certified predecessor whenever the walk
queries the checked table. -/
theorem nextTrace_back {code : ByteArray} {dec : Nat → Option Op} {pred : Nat → Nat → Bool}
    (hdec : ∀ p, dec p = code.getOp p)
    {F x : Frame.Run.Node} {last : Nat} (hcode : F.start.context.code = code)
    (hx : x ∈ Frame.Run.spine F.run) (hxPc : x.start.pc = last)
    (hpred : ∀ y ∈ Frame.Run.spine F.run, ∀ q p, y.start.pc = q → pred q p = true →
      ∃ nd ∈ Frame.Run.spine F.run, nd.parentNext = some y ∧ nd.start.pc = p)
    {path : List (Nat × NextOp)} (hcheck : nextTraceOk dec pred last path = true) :
    ∃ first ∈ Frame.Run.spine F.run, first.start.pc = (path.head?.map Prod.fst).getD last ∧
      NextTrace (path.map Prod.snd) first x := by
  induction path with
  | nil => exact ⟨x, hx, hxPc, rfl⟩
  | cons edge path ih =>
    obtain ⟨pc, op⟩ := edge
    simp only [nextTraceOk, Bool.and_eq_true] at hcheck
    obtain ⟨nx, hnx, hnxPc, hr⟩ := ih hcheck.2
    obtain ⟨nd, hnd, hpn, hpc⟩ := hpred nx hnx _ _ hnxPc hcheck.1.1
    have hOp : nd.start.context.code.getOp nd.start.pc = some (.next op) := by
      rw [spine_context_of_mem hnd, hcode, hpc, ← hdec]
      have occurs := hcheck.1.2
      unfold nextAtD at occurs
      split at occurs
      · rename_i op' hdecoded
        simp only [decide_eq_true_eq] at occurs
        subst op'
        exact hdecoded
      · cases occurs
    obtain ⟨run, _, _⟩ := parentNext_nextOp hOp hpn
    exact ⟨nd, hnd, hpc, nx, hpn, hOp, run.toNextOpRun, hr⟩

/-- Attach a certified tail to a straight-line trace of continuing steps. -/
theorem NextTrace.toRunSpine {c : Cert} {ops : List NextOp} {nd last : Frame.Run.Node}
    {tail : SFunc} {endN : Option Frame.Run.Node} (h : NextTrace ops nd last)
    (htail : SFunc.RunSpine c last tail endN) :
    SFunc.RunSpine c nd (ops.foldr SFunc.next tail) endN := by
  induction ops generalizing nd with
  | nil =>
    change nd = last at h
    subst nd
    exact htail
  | cons op ops ih =>
    obtain ⟨nx, hpn, hop, hn, rest⟩ := h
    exact .next hop hn hpn (step_of_next hop) (ih rest)

/-- Use an observed unconditional jump as the local return of a straight-line
segment. The enclosing frame can have any outcome. -/
theorem NextTrace.toJumpSpine {c : Cert} {ops : List NextOp} {nd last after : Frame.Run.Node}
    {dest : U256} {rest : List U256} (h : NextTrace ops nd last)
    (hop : last.start.context.code.getOp last.start.pc = some (.jump .jump))
    (hpn : last.parentNext = some after) (hst : last.start.state.stack = dest :: rest) :
    SFunc.RunSpine c nd (ops.foldr SFunc.next .ret) (some after) := by
  obtain ⟨running, run, _, state⟩ := parentNext_jumpOp hop hpn
  obtain ⟨_, _, burn⟩ := jump_run hst run
  exact h.toRunSpine (.ret dest hop hpn (by rw [← state]; exact burn))

/-- The endpoint of a continuing trace is on its starting frame spine. -/
theorem NextTrace.end_mem {ops : List NextOp} {nd last : Frame.Run.Node}
    (h : NextTrace ops nd last) : last ∈ Frame.Run.spine nd.run := by
  induction ops generalizing nd with
  | nil =>
    change nd = last at h
    subst nd
    exact spine_self_mem last
  | cons op ops ih =>
    obtain ⟨nx, hpn, _, _, tail⟩ := h
    rw [spine_of_parentNext_some hpn]
    exact List.mem_cons_of_mem _ (ih tail)


/-- Split a continuing trace at the boundary between two instruction lists. -/
theorem NextTrace.split {xs ys : List NextOp} {first last : Frame.Run.Node}
    (h : NextTrace (xs ++ ys) first last) :
    ∃ mid, NextTrace xs first mid ∧ NextTrace ys mid last := by
  induction xs generalizing first with
  | nil => exact ⟨first, rfl, h⟩
  | cons op xs ih =>
    obtain ⟨nx, hn, hop, hr, tail⟩ := h
    obtain ⟨mid, head, lastPart⟩ := ih tail
    exact ⟨mid, ⟨nx, hn, hop, hr, head⟩, lastPart⟩

end Blanc.Lift
