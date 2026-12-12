import Blanc.Chain.HistoryFrames
import Blanc.Chain.CodeHistoryTopCut

/-! # Block context and timestamp bounds for recorded executions -/

namespace Blanc.Chain

open Jaune

/-- A root in a recorded body execution uses the block context supplied to the body. -/
theorem body_recorded_block {block : BlockContext} {start : Body.InterimResult}
    {ops : List BodyOperation} {res : Body.RecordedResult} {root : TopLevel.Execution}
    (hn : block.rules.stateGas = none) (ran : Body.runRecorded block start ops = .ok res)
    (mem : root ∈ res.executions) : root.running.context.block = block := by
  obtain ⟨rec, hrec, hentry⟩ := List.mem_filterMap.mp mem
  obtain ⟨q, op, next, hstep⟩ := body_run_records ran rec hrec
  obtain ⟨input, run, hrun, hroot, hb⟩ := stepRun_root_with_block hstep hentry
  obtain ⟨⟨refund, hp⟩, he⟩ := topLevel_root_prepared hrun hroot
  obtain ⟨_, hctx, _⟩ := Frame.enterWith_run he
  rw [hctx]
  exact (prepare_checkpoint_block (hb ▸ hn) hp).trans hb

/-- Every top-level execution uses the block context of its record. -/
theorem execution_block {cfg : ChainConfig} {r : Block.Run cfg}
    {root : TopLevel.Execution} (hr : root ∈ r.body.executions)
    (hf : r.fork.ruleSet.stateGas = none) :
    root.running.context.block = initBlockContext r.fork r.parent r.block.header := by
  have hex := r.run_eq
  unfold Block.runBodyRecorded at hex
  obtain ⟨decoded, _, hex⟩ := Except.bind_eq_ok hex
  obtain ⟨⟨ops, final⟩, hbody, hex⟩ := Except.bind_eq_ok hex
  unfold Block.BodyRecord.executions at hr
  rw [← Except.ok.inj hex] at hr
  exact body_recorded_block hf hbody hr

/-- An upper bound on the timestamp at one index applies to the preceding
records of the same history. -/
theorem timestamp_le_of_index (hist : History) {i j : Nat} (le : i ≤ j)
    (inside : j < hist.runs.length) :
    (hist.runs[i]'(by omega)).block.header.timestamp ≤ hist.runs[j].block.header.timestamp := by
  induction j, le using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j hj ih =>
    have bound : j < hist.runs.length := by omega
    refine Nat.le_trans (ih bound) (Nat.le_of_lt (hist.runs[j + 1].timestamp_lt ?_))
    rw [← CallView.consecutive_block_boundary hist.isHistory j inside]
    obtain ⟨_, _, _, window, _⟩ := BlockChain.runBlock_eq_ok hist.runs[j].ran
    rw [window, advanceWindow_getLast?]

end Blanc.Chain
