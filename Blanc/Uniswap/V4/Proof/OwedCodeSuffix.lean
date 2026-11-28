import Blanc.Chain.CodeHistoryBody
import Blanc.Chain.HistoryFrames
import Blanc.Uniswap.V4.Proof.OwedCodeRoot

/-! Manager code after native message settlement and across a suffix of accepted body operations. -/

namespace Blanc.V4.Proof.Owed

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

/-- The facts recorded for each operation in a suffix whose initial prefix carries manager code. -/
def OperationManagerCode (rec : BodyOperationRun) : Prop :=
  manager ∉ operationDeletions rec ∧
    ∀ root, rec.enteredRoot = some root →
      (∀ b point, point ∈ rootPoints b root → point.world.state.getCode manager = managerCode) ∧
        ∀ v ∈ root.run.visits, RunsAs manager v.node.start.context = true →
          v.node.start.context.code = managerCode ∧ NoDelegateOrDestruct v.node

/-- The record of an accepted operation preserves manager code at each of its root points. Every
manager visit uses that code and has the three opcode exclusions. The reported deletion set
excludes the manager, and its next operation prefix still holds the same code. -/
theorem manager_code_after_operation {block : BlockContext} {q next : Jaune.Body.Prefix}
    {op : BodyOperation} {rec : BodyOperationRun}
    (hn : block.rules.stateGas = none) (hc : q.state.getCode manager = managerCode)
    (h : Body.stepRun block q op = .ok (rec, next)) :
    next.state.getCode manager = managerCode ∧ OperationManagerCode rec := by
  have roots (root : Root) (hr : rec.enteredRoot = some root) :=
    manager_code_in_operation_root hn hc h hr
  obtain ⟨hnext, hd⟩ := stepRun_code_noDeletion managerCode_size_ne managerCode_not_designator hn hc h
    (fun root hr v hv ha => ((roots root hr).2 v hv (beq_iff_eq.mpr ha)).2.1)
  exact ⟨hnext, hd, roots⟩

/-- An accepted suffix from any body prefix carrying the manager code preserves it through every
later operation and at its final prefix. The record assertion includes all entered roots. -/
theorem manager_code_body_suffix {block : BlockContext} {q final : Jaune.Body.Prefix}
    {ops : List BodyOperation} {records : List BodyOperationRun}
    (hn : block.rules.stateGas = none) (hc : q.state.getCode manager = managerCode)
    (h : Body.run block q ops = .ok (records, final)) :
    final.state.getCode manager = managerCode ∧ ∀ rec ∈ records, OperationManagerCode rec := by
  induction ops generalizing q records with
  | nil =>
    cases h
    exact ⟨hc, fun _ hn => (List.not_mem_nil hn).elim⟩
  | cons op ops ih =>
    unfold Body.run at h
    obtain ⟨⟨rec, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨records, _⟩, hbody, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hnext, hrec⟩ := manager_code_after_operation hn hc hstep
    obtain ⟨hfinal, hrest⟩ := ih hnext hbody
    refine ⟨hfinal, fun one hone => ?_⟩
    rcases List.mem_cons.mp hone with rfl | hm
    · exact hrec
    · exact hrest _ hm

/-- A covered block preserves manager code from its parent to its accepted tip and throughout
every root of every recorded operation. -/
theorem manager_code_kept_block (kb : KeptBlock) (hf : kb.fork ∈ forks)
    (hc : kb.parent.state.getCode manager = managerCode) :
    kb.post.state.getCode manager = managerCode ∧ ∀ rec ∈ kb.run.operationRuns, OperationManagerCode rec := by
  have h := kb.executed
  unfold BlockRun.run at h
  obtain ⟨decoded, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨⟨records, final⟩, hbody, h⟩ := Except.bind_eq_ok h
  have hrun := (Except.ok.inj h).symm
  have hn : (initBlockContext kb.fork kb.parent kb.block.header).rules.stateGas = none := by
    simp only [forks, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with hf | hf | hf | hf | hf <;> rw [hf] <;> rfl
  obtain ⟨hfinal, hrecords⟩ := manager_code_body_suffix hn hc hbody
  rw [← kb.finalState, hrun]
  exact ⟨hfinal, hrecords⟩

/-- A kept suffix that starts at a tip carrying manager code preserves it at its final tip and
satisfies the operation assertion on every intervening block. -/
theorem manager_code_kept_suffix {cfg : ChainConfig} {start final : BlockChain} {blocks : List KeptBlock}
    (h : KeptHistory cfg start blocks final) (covered : ∀ kb ∈ blocks, kb.fork ∈ forks)
    (hc : start.state.getCode manager = managerCode) :
    final.state.getCode manager = managerCode ∧
      ∀ kb ∈ blocks, ∀ rec ∈ kb.run.operationRuns, OperationManagerCode rec := by
  induction h with
  | refl => exact ⟨hc, fun _ hm => (List.not_mem_nil hm).elim⟩
  | @step blocks last hprefix _ ih =>
    have hcovered : ∀ kb ∈ blocks, kb.fork ∈ forks :=
      fun kb hm => covered kb (List.mem_append_left _ hm)
    obtain ⟨hparent, hrecords⟩ := ih hcovered
    have hlast := manager_code_kept_block last (covered last (List.mem_append_right _ (List.mem_singleton_self _))) hparent
    refine ⟨hlast.1, fun kb hm => ?_⟩
    rcases List.mem_append.mp hm with hm | hm
    · exact hrecords _ hm
    · rw [List.mem_singleton] at hm
      subst kb
      exact hlast.2

/-- At any visit of a covered history that starts at a tip holding manager code, a manager
storage recipient runs that code. -/
theorem manager_code_history_start (hist : History)
    (hc : hist.start.state.getCode manager = managerCode) {j : hist.Place} {v : Frame.Run.Visit}
    (hv : (hist.pt j).visit = some v) (ha : RunsAs manager v.node.start.context = true) :
    v.node.start.context.code = managerCode ∧ NoDelegateOrDestruct v.node := by
  obtain ⟨kb, hkb, root, hroot, hvisit⟩ := hist.visit_mem_roots hv
  obtain ⟨rec, hrec, hentry⟩ := List.mem_filterMap.mp hroot
  exact (((manager_code_kept_suffix hist.kept hist.covered hc).2 kb hkb rec hrec).2 root hentry).2 v hvisit ha

end Blanc.V4.Proof.Owed
