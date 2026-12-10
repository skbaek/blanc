import Blanc.Lift.NextTrace
import Blanc.Lift.UniswapV4.PoolManager.CallSites

/-! # Checked straight-line packet traces

Instantiate the shared next-operation trace with the PoolManager's checked
instruction starts and predecessor table.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

def hookTraceTable (last : Nat) : List (Nat × NextOp) → List (Nat × Nat)
  | [] => []
  | (pc, _) :: path => (((path.head?.map Prod.fst).getD last), pc) :: hookTraceTable last path

def hookTracePred (table : List (Nat × Nat)) (q p : Nat) : Bool :=
  table.lookup q == some p && q != 0 && !(jumpable code q)

/-- Recover a straight-line trace of the actual frame at a packet site. -/
theorem hookNextTrace_back {F x : Frame.Run.Node} {last : Nat}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = last)
    {table : List (Nat × Nat)} {path : List (Nat × NextOp)}
    (htbl : startsAllAt (predOkT table) 0 (starts code.data.toList 0) code.data.toList = true)
    (hcheck : nextTraceOk decT (hookTracePred table) last path = true) :
    ∃ first ∈ Frame.Run.spine F.run, first.start.pc = (path.head?.map Prod.fst).getD last ∧
      NextTrace (path.map Prod.snd) first x := by
  refine nextTrace_back decT_apply hcode hx hxp ?_ hcheck
  intro y hy q p hp hpred
  simp only [hookTracePred, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hpred
  obtain ⟨prev, hprev, hnext, hp', _⟩ :=
    spine_backT htbl (hcode.trans code_eq_managerCode) hpc hy hp hpred.1.2 ⟨hpred.1.1, hpred.2⟩
  exact ⟨prev, hprev, hnext, hp'⟩


/-- Check tabled predecessors only inside the observed segment's range. -/
def hookTracePredWindowOk (lo hi : Nat) (table : List (Nat × Nat)) (p : Nat) (byte : UInt8) : Bool :=
  let q := p + 1 + pushWidth byte
  if lo ≤ q ∧ q ≤ hi then predOkT table p byte else true

def hookTracePredWindow (lo hi : Nat) (table : List (Nat × Nat)) (q p : Nat) : Bool :=
  decide (lo ≤ q ∧ q ≤ hi) && (table.lookup q == some p && q != 0) &&
    (LTrie.get? 15 codeTrie.bytes q).getD 0 != JumpOp.toUInt8 .jumpdest

private theorem hookTrace_no_dest {q : Nat}
    (h : (LTrie.get? 15 codeTrie.bytes q).getD 0 ≠ JumpOp.toUInt8 .jumpdest) :
    jumpable code q = false := by
  unfold jumpable
  split
  · rename_i hq
    have hqList : q < code.data.toList.length := by
      rw [← ByteArray.size_eq_length]
      exact hq
    rw [codeTrie.bytes_eq, List.getElem?_eq_getElem hqList, Option.getD_some,
      ← ByteArray.getElem_eq_toList code q hq] at h
    rw [if_neg h]
  · rfl

/-- A checked predecessor inside the trace's bytecode range. -/
theorem hookTrace_back_window {lo hi : Nat} {table : List (Nat × Nat)}
    (htable : startsAllAt (hookTracePredWindowOk lo hi table) 0
      (starts code.data.toList 0) code.data.toList = true)
    {F x : Frame.Run.Node} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) {q p : Nat} (hxp : x.start.pc = q)
    (hcheck : hookTracePredWindow lo hi table q p = true) :
    ∃ prev ∈ Frame.Run.spine F.run, prev.parentNext = some x ∧ prev.start.pc = p := by
  simp only [hookTracePredWindow, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    bne_iff_ne, ne_eq] at hcheck
  obtain ⟨⟨bounds, hlookup, hq0⟩, noDest⟩ := hcheck
  have hjump := hookTrace_no_dest noDest
  have hne : x ≠ F := fun same => hq0 (by rw [← hxp, same, hpc])
  obtain ⟨prev, hprev, hnext⟩ := spine_pred_node hx hne
  obtain ⟨hc, hstart⟩ := frame_spine_startAt managerCode_startClosed
    (hcode.trans code_eq_managerCode) hpc prev hprev
  have hall : startsAllAt (hookTracePredWindowOk lo hi table) 0
      (starts Blanc.V4.managerCode.data.toList 0) Blanc.V4.managerCode.data.toList = true := by
    rw [← code_eq_managerCode]
    exact htable
  obtain ⟨byte, hsucc, hok⟩ := parentNext_startsAllAt managerCode_startClosed hall hnext hc hstart
    (by rw [hxp, ← code_eq_managerCode]; exact hjump)
  unfold hookTracePredWindowOk at hok
  rw [← hsucc, hxp, if_pos bounds] at hok
  unfold predOkT tablePredecessorAt at hok
  rw [← hsucc, hxp, hlookup, Option.map_some, Option.getD_some, beq_iff_eq] at hok
  exact ⟨prev, hprev, hnext, hok.symm⟩

/-- Recover a straight-line trace using a range-limited predecessor check. -/
theorem hookNextTrace_back_window {F x : Frame.Run.Node} {lo hi last : Nat}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = last)
    {table : List (Nat × Nat)} {path : List (Nat × NextOp)}
    (htbl : startsAllAt (hookTracePredWindowOk lo hi table) 0
      (starts code.data.toList 0) code.data.toList = true)
    (hcheck : nextTraceOk decT (hookTracePredWindow lo hi table) last path = true) :
    ∃ first ∈ Frame.Run.spine F.run, first.start.pc = (path.head?.map Prod.fst).getD last ∧
      NextTrace (path.map Prod.snd) first x :=
  nextTrace_back decT_apply hcode hx hxp
    (fun y hy _ _ hq hpred => hookTrace_back_window htbl hcode hpc hy hq hpred) hcheck

end Blanc.Lift.UniswapV4.PoolManager
