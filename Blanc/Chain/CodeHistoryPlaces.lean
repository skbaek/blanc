import Blanc.Chain.CodeHistoryOperationCut
import Blanc.Chain.Root

/-! Steady code at every point and visit of a covered history after a quiet root. -/

namespace Blanc.Chain

open Jaune Blanc.Lift

variable {a : Address} {code : ByteArray}

variable [SteadyCode code]

/-- The trace of an accepted sequence of body operations can be seeded from the body prefix or
from any quiet coded point in its operation records. -/
theorem body_code_propagates {block : BlockContext} (b : Nat) {q final : Jaune.Body.Prefix}
    {ops : List BodyOperation} {records : List Body.OperationResult}
    (hn : block.rules.stateGas = none) (h : Body.runRecorded block q ops = .ok (records, final)) :
    CodePropagation a code (opsPoints b q.state records) q.state final.state := by
  induction ops generalizing q records with
  | nil =>
    cases h
    exact CodePropagation.nil _
  | cons op ops ih =>
    unfold Body.runRecorded at h
    obtain ⟨⟨rec, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨tail, endPrefix⟩, hbody, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hnxt, hp⟩ := stepRun_code_propagates (a := a) (code := code) b hn hstep
    have ht := ih hbody
    rw [hnxt] at hp ht
    exact hp.append ht

private def keptBlockPoints (x : KeptBlock × Nat) : List Point :=
  opsPoints x.2 x.1.parent.state x.1.run.operationResults ++
    [tipPoint (x.2 + 1) x.1.post.state]

/-- The recorded block operations followed by the tip give one continuous trace. -/
theorem keptBlock_code_propagates (kb : KeptBlock) (b : Nat) (hf : kb.fork ∈ forks) :
    CodePropagation a code (keptBlockPoints (kb, b)) kb.parent.state kb.post.state := by
  have hb := kb.executed
  unfold Block.runBodyRecorded at hb
  obtain ⟨_, _, hb⟩ := Except.bind_eq_ok hb
  obtain ⟨⟨records, final⟩, hbody, hb⟩ := Except.bind_eq_ok hb
  have hr := (Except.ok.inj hb).symm
  have hn : (initBlockContext kb.fork kb.parent kb.block.header).rules.stateGas = none := by
    simp only [forks, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with hf | hf | hf | hf | hf <;> rw [hf] <;> rfl
  have hstate := kb.finalState
  rw [hr] at hstate
  have htrace := body_code_propagates (a := a) (code := code) b hn hbody
  change CodePropagation a code (opsPoints b kb.parent.state records) kb.parent.state final.state at htrace
  rw [hstate] at htrace
  unfold keptBlockPoints
  rw [hr]
  exact htrace.append (CodePropagation.mark (tipPoint (b + 1) kb.post.state) rfl)

private theorem keptHistory_code_propagates {cfg : ChainConfig} {start final : BlockChain}
    {blocks : List KeptBlock} (h : IsHistory cfg start blocks final)
    (covered : ∀ kb ∈ blocks, kb.fork ∈ forks) :
    CodePropagation a code (blocks.zipIdx.flatMap keptBlockPoints) start.state final.state := by
  induction h with
  | refl => exact CodePropagation.nil _
  | @step blocks last hpre _ ih =>
    have hcovered : ∀ kb ∈ blocks, kb.fork ∈ forks :=
      fun kb hm => covered kb (List.mem_append_left _ hm)
    have hlast := keptBlock_code_propagates (a := a) (code := code) last blocks.length
      (covered last (List.mem_append_right _ (List.mem_singleton_self _)))
    rw [List.zipIdx_append, List.flatMap_append]
    simp only [Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact (ih hcovered).append hlast

private theorem history_code_propagates (hist : History) :
    CodePropagation a code hist.points hist.start.state hist.now.state := by
  unfold History.points
  exact (CodePropagation.mark (tipPoint 0 hist.start.state) rfl).append
    (keptHistory_code_propagates hist.kept hist.covered)

/-- Both the stored-code and visit assertions hold at every place from the actual quiet root,
including points of subsequently rolled-back frames. -/
theorem code_at_or_after_root {store : Nat → Nat → Prop} (hist : History) (p j : hist.Place)
    (hr : Rooted a code store hist p) (hle : p ≤ j) : PointCode a code (hist.pt j) := by
  have hp : hist.points[p.val]? = some (hist.pt p) := List.getElem?_eq_getElem p.isLt
  have hj : hist.points[j.val]? = some (hist.pt j) := List.getElem?_eq_getElem j.isLt
  obtain ⟨hs, _⟩ := (history_code_propagates hist).fromQuiet p.val (hist.pt p) hp hr.2 hr.1.1
  apply hs
  apply List.mem_of_getElem? (i := j.val - p.val)
  rw [List.getElem?_drop, Nat.add_sub_of_le hle]
  exact hj

end Blanc.Chain
