import Blanc.Chain.HistoryFrameSizes
import Blanc.Lift.UniswapV4.PoolManager.CallClassified
import Blanc.Uniswap.V4.Proof.OwedCodeHistory
import Blanc.Uniswap.V4.RuleBook

/-!
# The manager's outgoing messages are classified or static, in every covered history

Goal `blanc-uniswap-line-v1`, unit F6 (`RuleBook.CallFacts.classifies`), at history level. From
the manager's root on, every actual call site whose frame runs as the manager lies on the spine of
an actual manager frame entry (`History.visit_sized_frame`), which executes the manager's runtime
(`Owed.manager_code_at_or_after_root`), starts entered, has no state gas and keeps every spine
node's memory potential below `2 ^ 63`: the premises of the frame-level
`managerFrame_classified`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- **Every message the manager sends from its root on is classified or static.** -/
theorem manager_call_classified {hist : History} (hcov : UnderManagerForks hist) {p : hist.Place}
    (rooted : ManagerRooted hist p) {k : Nat} {v : Frame.Run.Visit} {sp : Spawn} (hp : p.val ≤ k)
    (call : RuleBook.CallAt hist.points k v sp) (hrec : v.node.start.context.recipient = manager) :
    (∃ role : Sent, role.Matches v sp) ∨ sp.child.message.context.isStatic = true := by
  obtain ⟨pt, hpt, hv, hsp⟩ := call
  have hk := (List.getElem?_eq_some_iff.mp hpt).1
  have hvK : (hist.pt ⟨k, hk⟩).visit = some v := by
    rw [pt_of_getElem? hpt hk]
    exact hv
  obtain ⟨-, F, -, -, -, hx, hentered, hn, hpot⟩ := hist.visit_sized_frame hcov.noStateGas hvK
  have hctx : v.node.start.context = F.node.start.context := Lift.spine_context_of_mem hx
  have hcode : F.node.start.context.code = managerCode := by
    rw [← hctx]
    exact ((Owed.manager_code_at_or_after_root hist hcov p ⟨k, hk⟩ rooted hp).2 v hvK
      (beq_iff_eq.mpr hrec)).1
  have hrecF : F.node.start.context.recipient = manager := by
    rw [← hctx]
    exact hrec
  exact Lift.UniswapV4.PoolManager.managerFrame_classified hcode hentered.pc hn hrecF hpot
    v.node hx v sp rfl hsp

end Blanc.V4.Proof
