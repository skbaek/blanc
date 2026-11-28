import Blanc.Lift.UniswapV4.PoolManager.WalkCore

/-! The immediate fee update successors of manager entry and callback sites are nonterminal. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

private theorem code_entry_size :
    (match code.getOp 0 with | some (.next n) => n.size | _ => 0) = 2 := by
  decide +kernel

private theorem code_entry_successor_quiet : OpQuiet (code.getOp 2) = true := by
  decide +kernel

/-- The node immediately after a manager frame's entry neither calls out nor finishes it. -/
theorem managerFrame_entry_next_quiet {F u : Frame.Run.Node} (hF : Blanc.V4.Proof.ManagerFrame F)
    (hu : F.parentNext = some u) : IsCallNode u = false ∧ IsFinishNode u = false := by
  have pcZero := hF.entered.pc
  have hnextPc : u.start.pc = 2 := by
    rcases parentNext_step hu with h | ⟨child, pending, h⟩
    · rcases step_next_pc h with ⟨n, hop, hpc⟩ | ⟨j, hop, hpc⟩
      · rw [hF.code, ← code_eq_managerCode, pcZero] at hop
        have hsz := code_entry_size
        rw [hop] at hsz
        change n.size = 2 at hsz
        rw [hpc, pcZero, hsz]
      · rw [hF.code, ← code_eq_managerCode, pcZero] at hop
        have hsz := code_entry_size
        rw [hop] at hsz
        cases hsz
    · obtain ⟨x, hop, _⟩ := step_spawn_pc h
      rw [hF.code, ← code_eq_managerCode, pcZero] at hop
      have hq := code_getOp_zero
      rw [hop] at hq
      cases hq
  have hc : u.start.context.code = code := by
    rw [(parentNext_context hu).1, hF.code, code_eq_managerCode]
  have hq : OpQuiet (u.start.context.code.getOp u.start.pc) = true := by
    rw [hc, hnextPc]
    exact code_entry_successor_quiet
  exact ⟨isCallNode_of_opQuiet hq, isFinishNode_of_opQuiet hq⟩

/-- At every message instruction start, the following byte exists and does not decode as a halt. -/
private def resumeNonHalt (b : UInt8) (next : Option UInt8) : Bool :=
  !msgByte b || (next.map fun x => x.toHaltOp.isNone).getD false

private theorem code_resumeNonHalt : startsAll resumeNonHalt (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem resume_nonhalt {pc : Nat} (hs : StartAt code pc) {x : MessageOp}
    (hm : code.getOp pc = some (.next (.message x))) :
    ∀ h, code.getOp (pc + 1) ≠ some (.halt h) := by
  rcases hs with hge | hstart
  · rw [getOp_of_size_le hge] at hm
    cases hm
  · obtain ⟨hpc, _⟩ := starts_next _ 0 pc hstart
    have hpc' : pc < code.size := by rw [ByteArray.size_eq_length]; exact hpc
    have hscan := startsAll_spec _ _ code_resumeNonHalt pc hpc hstart
    rw [← ByteArray.getElem_eq_toList code pc hpc'] at hscan
    have hmsg : msgByte code[pc] = true := by
      simp only [msgByte, (getOp_spec code pc hpc').1 _ hm, Option.isSome_some]
    simp only [resumeNonHalt, hmsg, Bool.not_true, Bool.false_or] at hscan
    have hafter : pc + 1 < code.size := by
      by_contra hnone
      have he : code.data.toList[pc + 1]? = none := by
        apply List.getElem?_eq_none
        rw [← ByteArray.size_eq_length]
        omega
      rw [he] at hscan
      cases hscan
    have hafter' : pc + 1 < code.data.toList.length := by
      rw [← ByteArray.size_eq_length]
      exact hafter
    rw [List.getElem?_eq_getElem hafter', ← ByteArray.getElem_eq_toList code (pc + 1) hafter] at hscan
    intro l hl
    rw [Option.map_some, Option.getD_some, (getOp_spec code (pc + 1) hafter).2.1 _ hl] at hscan
    cases hscan

/-- A manager node that resumes after a call neither immediately calls out nor finishes. -/
theorem managerFrame_resume_quiet {F c u : Frame.Run.Node} (hF : Blanc.V4.Proof.ManagerFrame F)
    (hc : c ∈ Frame.Run.spine F.run) (hcall : IsCallNode c = true) (hu : c.parentNext = some u) :
    IsCallNode u = false ∧ IsFinishNode u = false := by
  refine ⟨managerFrame_resume_not_call hF c hc hcall u hu, Bool.eq_false_iff.mpr ?_⟩
  intro hfin
  obtain ⟨hcode, hstart⟩ := frame_spine_startAt managerCode_startClosed hF.code hF.entered.pc c hc
  have pc : u.start.pc = c.start.pc + 1 := by
    rcases parentNext_step hu with h | ⟨child, pending, h⟩
    · obtain ⟨ch, q, n, hspawn⟩ := isCallNode_step hcall
      rw [hspawn] at h
      cases h
    · exact (step_spawn_pc h).choose_spec.2
  obtain ⟨x, hm⟩ := isCallNode_getOp hcall
  obtain ⟨l, hl⟩ := isFinishNode_getOp hfin
  have huc : u.start.context.code = code := by
    rw [(parentNext_context hu).1, hcode, code_eq_managerCode]
  rw [huc, pc] at hl
  rw [hcode, ← code_eq_managerCode] at hm
  rw [← code_eq_managerCode] at hstart
  exact resume_nonhalt hstart hm l hl

end Blanc.Lift.UniswapV4.PoolManager
