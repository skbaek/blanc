import Blanc.Chain.CodelessBody
import Blanc.Chain.HistoryFrames
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Codeless-account invariance and nonce accounting between block ends -/

namespace Blanc.Chain

open Jaune CallView

/-- Number of roots with caller `a` at the indexed block, or zero outside the history. -/
def blockSentCount (hist : History) (a : Address) (i : Nat) : Nat :=
  ((hist.runs[i]?).map fun r => sentCount a r.body.executions).getD 0

/-- Number of roots with caller `a` in the history-index interval `(first, last]`. -/
def sentCountBetween (hist : History) (a : Address) (first last : Nat) : Nat :=
  ∑ i ∈ Finset.Ioc first last, blockSentCount hist a i

/-- A codeless account that is never created at stays codeless through the interval, and its
nonce cannot increase by less than the number of recorded roots it sends. Each root also
records the block context and runs empty code at every visit running as the account. -/
theorem history_bare {hist : History} {a : Address} {k first last : Nat}
    (order : first ≤ last) (hlast : last < hist.runs.length) (hsys : systemAddress ≠ a)
    (hf : ∀ i (hi : i < hist.runs.length), first < i → i ≤ last →
      let rules := hist.runs[i].fork.ruleSet
      rules.stateGas = none ∧ rules.delegationEnabled = false ∧ ¬ rules.isPrecompile a)
    (hnc : ∀ i (hi : i < hist.runs.length), first < i → i ≤ last →
      ∀ root ∈ hist.runs[i].body.executions, RootNoCreateAt a root)
    (hb : Bare a k (hist.runs[first]'(by omega)).post.state) :
    ∀ i (hi : i < hist.runs.length), first ≤ i → i ≤ last →
      Bare a (k + sentCountBetween hist a first i) hist.runs[i].post.state ∧
        (first < i → ∀ root ∈ hist.runs[i].body.executions,
          root.running.context.block =
            initBlockContext hist.runs[i].fork hist.runs[i].parent hist.runs[i].block.header ∧
          ∀ v ∈ root.run.visits, v.node.start.context.recipient = a → v.node.start.context.code.size = 0) := by
  intro i hi hfi hli
  induction i, hfi using Nat.le_induction with
  | base =>
    refine ⟨?_, fun h => (Nat.lt_irrefl _ h).elim⟩
    simpa only [sentCountBetween, Finset.Ioc_self, Finset.sum_empty, Nat.add_zero] using hb
  | succ i hfi ih =>
    have hip : i < hist.runs.length := by omega
    obtain ⟨hprev, _⟩ := ih hip (by omega)
    have hparent := consecutive_block_boundary hist.isHistory i hi
    have hstart : Bare a (k + sentCountBetween hist a first i) hist.runs[i + 1].parent.state := by
      rw [← hparent]
      exact hprev
    obtain ⟨hn, hd, hpre⟩ := hf (i + 1) hi (by omega) hli
    obtain ⟨hpost, hvisits⟩ := blockRun_bare hist.runs[i + 1] hn hd hpre hsys
      (hnc (i + 1) hi (by omega) hli) hstart
    refine ⟨?_, fun _ => hvisits⟩
    have hnew : i + 1 ∉ Finset.Ioc first i := fun hm => Nat.not_succ_le_self i (Finset.mem_Ioc.mp hm).2
    have hinterval : Finset.Ioc first (i + 1) = insert (i + 1) (Finset.Ioc first i) := by
      ext j
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [sentCountBetween, hinterval, Finset.sum_insert hnew]
    rw [blockSentCount, List.getElem?_eq_getElem hi]
    simpa only [sentCountBetween, Option.map_some, Option.getD_some, Nat.add_left_comm, Nat.add_comm,
      Nat.add_assoc] using hpost

/-- Timestamps are monotone by index in a history of accepted blocks. -/
theorem history_timestamp_le (hist : History) {first last : Nat}
    (order : first ≤ last) (hlast : last < hist.runs.length) :
    (hist.runs[first]'(by omega)).block.header.timestamp ≤ hist.runs[last].block.header.timestamp := by
  induction last, order using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ j hj ih =>
    have hj' : j < hist.runs.length := by omega
    have hlink := consecutive_block_boundary hist.isHistory j hlast
    obtain ⟨_, _, _, hwindow, _⟩ := BlockChain.runBlock_eq_ok hist.runs[j].ran
    have htip : hist.runs[j + 1].parent.window.getLast? = some hist.runs[j].block := by
      rw [← hlink, hwindow, advanceWindow_getLast?]
    exact (ih hj').trans (Nat.le_of_lt (hist.runs[j + 1].timestamp_lt htip))

end Blanc.Chain
