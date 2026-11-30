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

end Blanc.Lift.UniswapV4.PoolManager
