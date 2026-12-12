import Blanc.Lift.UniswapV4.PoolManager.UnlockDecoder2

/-! # The unlock decoder's callers and return addresses -/

namespace Blanc.Lift.UniswapV4.PoolManager.UnlockForward

open Jaune Blanc.Lift Blanc.Chain

theorem decIn_b10 : scanClosedOnB cert (decIn false) allEntries (List.range' 190 32) = true := by
  decide +kernel

theorem decIn_b11 : scanClosedOnB cert (decIn false) allEntries (List.range' 222 16) = true := by
  decide +kernel

/-- The mode-`true` closure: the decoder's entry. -/
theorem decIn_true : scanClosedOnB cert (decIn true) [134] [134] = true := by
  decide +kernel

theorem decIn_false_closed : ScanClosed cert (fun p a => decIn false p a = true) allEntries := by
  refine scanClosed_of_batches _ allEntries_batches ?_
  intro Ks hKs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hKs
  rcases hKs with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact decIn_b0
  · exact decIn_b1
  · exact decIn_b2
  · exact decIn_b3
  · exact decIn_b4
  · exact decIn_b5
  · exact decIn_b6
  · exact decIn_b7
  · exact decIn_b8
  · exact decIn_b9
  · exact decIn_b10
  · exact decIn_b11

/-- The closures of the two modes. -/
def decK (m : Bool) : List Nat := if m then [134] else allEntries

/-- **The decoder census, closed in both modes.** -/
theorem decIn_closed (m : Bool) :
    ScanClosed cert (fun p a => decIn m p a = true) (decK m) := by
  cases m
  · exact decIn_false_closed
  · exact scanClosed_of_batches [[134]] (fun k hk => ⟨[134], List.mem_singleton_self _, hk⟩)
      (fun Ks hKs => by rw [List.mem_singleton.mp hKs]; exact decIn_true)

/-- The only entry at `0x2f4d` is `134`. -/
theorem entry_2f4d :
    (List.range 238).all (fun k => match cert.entries[k]? with
      | some e => !(e.pc == 0x2f4d) || k == 134
      | none => true) = true := by
  decide +kernel

/-- Calls enter the mode of their return address. -/
theorem decIn_calls :
    CallsIn code cert (fun m p a => decIn m p a = true) decK
      (fun ρ => decide (ρ.toNat = 0x22b9)) := by
  refine callsIn_retMode (dec := decT) (tpcs := [0x2f4d]) decT_apply ?_ ?_ ?_
  · intro m pc a h
    simp only [decIn, Bool.and_eq_true] at h
    exact h.2
  · intro k e he
    have hk : k < cert.entries.length := (List.getElem?_eq_some_iff.mp he).1
    simp only [decK, ite_false, Bool.false_eq_true, allEntries, List.mem_range]
    rw [← cert_entries_length]; exact hk
  · intro k e he hpc
    have hk : k < cert.entries.length := (List.getElem?_eq_some_iff.mp he).1
    have h := List.all_eq_true.mp entry_2f4d k (by rw [List.mem_range, ← cert_entries_length]; exact hk)
    simp only [he] at h
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hpc
    simp only [hpc, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
    simp only [decK, ite_true, List.mem_singleton]
    exact h

/-- Return addresses avoid `0x2f4d`. -/
theorem decIn_rets (m : Bool) :
    RetsIn (fun p a => decIn m p a = true) (fun ρ => ρ.toNat ≠ 0x2f4d) := by
  intro pc tv a' i rr hq hi
  simp only [decIn, Bool.and_eq_true] at hq
  exact jumpIn_retsIn decT 0x2f4d decSites pc tv a' i rr hq.1.1.2 hi

/-- **The way back to `0x22b9`**: a node there follows the decoder's return `JUMP` at `0x2f7a`,
whose top word is `0x22b9`. -/
theorem dec_ret_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x22b9) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x2f7a ∧
      ∃ t rest, y.start.state.stack = t :: rest ∧ t.toNat = 0x22b9 := by
  obtain ⟨y, hy, hyx, hsite, hj⟩ := spine_jumpIn_mode cert_check decT_apply decIn_closed
    decIn_rets decIn_calls
    (fun m pc a h => by simp only [decIn, Bool.and_eq_true] at h; exact h.1.1.1)
    (by decide +kernel) hcode hpc hx hxp (by decide)
  have hyp : y.start.pc = 0x2f7a := by
    simpa only [List.nil_append, List.contains_cons, List.contains_nil, Bool.or_false,
      beq_iff_eq] using hsite
  refine ⟨y, hy, hyx, hyp, ?_⟩
  rcases hj with ⟨-, h⟩ | ⟨hop, -⟩
  · exact h
  · have hj : code.getOp 0x2f7a = some (.jump .jump) := op_jump (by decide +kernel)
    rw [hyp, hj] at hop
    cases hop

/-- The decoder's callers are `JUMP`s. -/
theorem decSites_jump : ∀ p ∈ decSites, code.getOp p = some (.jump .jump) := by
  intro p hp
  simp only [decSites, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> exact op_jump (by decide +kernel)

/-- **Every node of a manager frame is in the decoder census**, read in the mode of its return
address. -/
theorem decIn_nodes {F : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) :
    ∀ x ∈ Frame.Run.spine F.run, NodeInM (fun m p a => decIn m p a = true)
      (fun ρ => decide (ρ.toNat = 0x22b9)) (fun ρ => ρ.toNat ≠ 0x2f4d) x :=
  frame_spine_scan_mode cert_check decIn_closed decIn_rets decIn_calls
    (by decide +kernel) hcode hpc

/-- **The way into the decoder**: a node at `0x2f4d` follows a `JUMP` at one of its callers. -/
theorem dec_entry_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x2f4d) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ decSites.contains y.start.pc = true ∧
      ∃ t rest, y.start.state.stack = t :: rest ∧ t.toNat = 0x2f4d := by
  have hK : ScanClosed cert (fun pc a => jumpInAt decT 0x2f4d decSites pc a = true) allEntries :=
    fun k hk e g he hg => by
      have h := decIn_false_closed k hk e g he hg
      exact ⟨fun pa hpa => by
        have := h.1 pa hpa
        simp only [decIn, Bool.and_eq_true] at this
        exact this.1.1.2, h.2⟩
  obtain ⟨y, hy, hyx, hsite, hj⟩ := spine_jumpIn cert_check decT_apply hK
    (by decide +kernel) hcode hpc hx hxp (by decide)
  refine ⟨y, hy, hyx, hsite, ?_⟩
  rcases hj with ⟨-, h⟩ | ⟨hop, -⟩
  · exact h
  · have hmem : y.start.pc ∈ decSites := by simpa only [List.contains_iff_mem] using hsite
    rw [decSites_jump _ hmem] at hop
    cases hop

end Blanc.Lift.UniswapV4.PoolManager.UnlockForward
