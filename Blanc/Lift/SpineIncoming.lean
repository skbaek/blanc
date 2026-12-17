import Blanc.Lift.SpineJumpIn

/-! # Checked incoming instruction sites, including fallthrough -/

namespace Blanc.Lift

open Jaune

/-- Every continuing edge into `p` must come from an allowed site.
An allowed site can enter by fallthrough, as well as by a jump. -/
def incomingSiteOk (dec : Nat → Option Op) (p : Nat) (sites : List Nat) (pc : Nat)
    (words : List AVal) : Bool :=
  noRetTo p words && (sites.contains pc || jumpInAt dec p [] pc words)

private theorem incomingSite_retsIn {dec : Nat → Option Op} {p : Nat} {sites : List Nat} :
    RetsIn (fun pc words => incomingSiteOk dec p sites pc words = true) (fun ret => ret.toNat ≠ p) := by
  intro pc tv words i ret checked member
  simp only [incomingSiteOk, Bool.and_eq_true] at checked
  have noReturn := checked.1
  simp only [noRetTo, List.all_eq_true] at noReturn
  simpa only [bne_iff_ne, ne_eq] using noReturn _ (List.mem_of_getElem? member)

private theorem no_incoming_jump_word {p pc : Nat} {a : List AVal} {ret : U256} {words base stack : List U256}
    (checked : jumpTopOk p [] pc a = true) (hs : stack = words ++ base)
    (matching : FrameMatches ret a words) (hret : AVal.ret ∈ a → ret.toNat ≠ p) :
    ∃ word rest, stack = word :: rest ∧ word.toNat ≠ p := by
  match a, matching, checked with
  | .const t :: _, .cons hw _, check =>
    simp only [AVal.Matches] at hw
    refine ⟨_, _, hs, ?_⟩
    rw [hw]
    simpa only [jumpTopOk, List.contains_nil, Bool.or_false, bne_iff_ne] using check
  | .ret :: _, .cons hw _, _ =>
    simp only [AVal.Matches] at hw
    refine ⟨_, _, hs, ?_⟩
    rw [hw]
    exact hret List.mem_cons_self
  | [], _, check => simp only [jumpTopOk, Bool.false_eq_true] at check
  | .unk :: _, _, check => simp only [jumpTopOk, Bool.false_eq_true] at check
  | .nonzero :: _, _, check => simp only [jumpTopOk, Bool.false_eq_true] at check

/-- Recover an actual predecessor from its checked allowed sites. -/
theorem spine_incomingSite {code : ByteArray} {c : Cert} (cert : Cert.check code c = true)
    {dec : Nat → Option Op} (decode : ∀ pc, dec pc = code.getOp pc) {p : Nat} {sites K : List Nat}
    (closed : ScanClosed c (fun pc a => incomingSiteOk dec p sites pc a = true) K) (root : 0 ∈ K)
    {F x : Frame.Run.Node} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hp : x.start.pc = p) (nonzero : p ≠ 0) :
    ∃ prev ∈ Frame.Run.spine F.run, prev.parentNext = some x ∧ sites.contains prev.start.pc = true := by
  obtain ⟨prev, hprev, next⟩ := spine_pred_node hx (fun same => nonzero (by rw [← hp, same, hpc]))
  refine ⟨prev, hprev, next, ?_⟩
  by_contra notAllowed
  obtain ⟨a, ret, words, base, checked, stack, matched, hret⟩ :=
    frame_spine_scan_ret cert closed incomingSite_retsIn root hcode hpc prev hprev
  simp only [incomingSiteOk, Bool.and_eq_true, Bool.or_eq_true] at checked
  have bad := checked.2.resolve_left notAllowed
  have prevCode : prev.start.context.code = code := by
    rw [spine_context_of_mem hprev]
    exact hcode
  simp only [jumpInAt, Bool.and_eq_true, decode] at bad
  have checkedOp := bad.2
  rcases op : code.getOp prev.start.pc with _ | halt | n | jumpOp
  · rw [← prevCode] at op
    rw [parentNext_undefined op] at next
    cases next
  · rw [← prevCode] at op
    rw [parentNext_halt op] at next
    cases next
  · rw [op] at checkedOp
    rw [← prevCode] at op
    obtain ⟨_, pcNext, _⟩ := parentNext_nextOp op next
    simp only [bne_iff_ne, ne_eq] at checkedOp
    exact checkedOp (pcNext.symm.trans hp)
  · have actual : prev.start.context.code.getOp prev.start.pc  = some (.jump jumpOp) := by
      rw [prevCode]
      exact op
    obtain ⟨_, ran, pcNext, _⟩ := parentNext_jumpOp actual next
    rw [op] at checkedOp
    cases jumpOp with
    | jumpdest =>
      obtain ⟨pcStep, _, _⟩ := jumpdest_run ran
      simp only [bne_iff_ne, ne_eq] at checkedOp
      exact checkedOp (by rw [← hp, ← pcNext, pcStep])
    | jump =>
      obtain ⟨word, _, input, away⟩ := no_incoming_jump_word checkedOp stack matched hret
      obtain ⟨pcStep, _, _⟩ := jump_run input ran
      exact away (by rw [← pcStep, pcNext, hp])
    | jumpi =>
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at checkedOp
      obtain ⟨word, _, input, away⟩ := no_incoming_jump_word checkedOp.2 stack matched hret
      obtain ⟨dest, cond, _, actualStack⟩ := jumpi_run_words ran
      have headEq := (List.cons.inj (input.symm.trans actualStack)).1
      obtain ⟨pcStep, _, _⟩ := jumpi_run actualStack ran
      by_cases zero : cond = 0
      · rw [if_pos zero] at pcStep
        exact checkedOp.1 (by rw [← hp, ← pcNext, pcStep])
      · rw [if_neg zero] at pcStep
        exact away (by rw [headEq, ← pcStep, pcNext, hp])

end Blanc.Lift
