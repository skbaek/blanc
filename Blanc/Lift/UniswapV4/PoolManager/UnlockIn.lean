import Blanc.Lift.UniswapV4.PoolManager.UnlockIn3
import Blanc.Lift.UniswapV4.PoolManager.TransferBranchIn

/-!
# The unlock census over the whole certificate

The batches (`UnlockIn0`..`3`) assembled, in the two modes of the return address
(`ρ.toNat = 0x2345`): every entry in mode `false`, the encoder's entry (`44`, at `0x306c`) in mode
`true`. `unlockIn_nodes`: every node of a manager frame's spine is in the census, read in the mode
of its return address. `unlock_ret_pred`: a node at `0x2345` follows the encoder's return
(`0x30a9`). `unlock_enc_pred`: a node at `0x306c` follows one of the encoder's six callers.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- The closures of the two modes. -/
def unlockK (m : Bool) : List Nat := if m then [44] else allEntries

theorem unlockIn_false_closed : ScanClosed cert (fun p a => unlockIn false p a = true) allEntries := by
  refine scanClosed_of_batches _ allEntries_batches ?_
  intro Ks hKs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hKs
  rcases hKs with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  · exact unlockIn_b0
  · exact unlockIn_b1
  · exact unlockIn_b2
  · exact unlockIn_b3
  · exact unlockIn_b4
  · exact unlockIn_b5
  · exact unlockIn_b6
  · exact unlockIn_b7
  · exact unlockIn_b8
  · exact unlockIn_b9
  · exact unlockIn_b10
  · exact unlockIn_b11

/-- **The census, closed in both modes.** -/
theorem unlockIn_closed (m : Bool) :
    ScanClosed cert (fun p a => unlockIn m p a = true) (unlockK m) := by
  cases m
  · exact unlockIn_false_closed
  · exact scanClosed_of_batches [[44]] (fun k hk => ⟨[44], List.mem_singleton_self _, hk⟩)
      (fun Ks hKs => by rw [List.mem_singleton.mp hKs]; exact unlockIn_true)

/-- The only entry at `0x306c` is `44`. -/
theorem entry_306c :
    (List.range 238).all (fun k => match cert.entries[k]? with
      | some e => !(e.pc == 0x306c) || k == 44
      | none => true) = true := by
  decide +kernel

theorem cert_entries_length : cert.entries.length = 238 := by decide +kernel

/-- Calls enter the mode of their return address. -/
theorem unlockIn_calls :
    CallsIn code cert (fun m p a => unlockIn m p a = true) unlockK
      (fun ρ => decide (ρ.toNat = 0x2345)) := by
  refine callsIn_retMode (dec := decT) (tpcs := [0x306c]) decT_apply ?_ ?_ ?_
  · intro m pc a h
    simp only [unlockIn, Bool.and_eq_true] at h
    exact h.2
  · intro k e he
    have hk : k < cert.entries.length := (List.getElem?_eq_some_iff.mp he).1
    simp only [unlockK, ite_false, Bool.false_eq_true, allEntries, List.mem_range]
    rw [← cert_entries_length]; exact hk
  · intro k e he hpc
    have hk : k < cert.entries.length := (List.getElem?_eq_some_iff.mp he).1
    have h := List.all_eq_true.mp entry_306c k (by rw [List.mem_range, ← cert_entries_length]; exact hk)
    simp only [he] at h
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at hpc
    simp only [hpc, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h
    simp only [unlockK, ite_true, List.mem_singleton]
    exact h

/-- Return addresses avoid `0x306c`. -/
theorem unlockIn_rets (m : Bool) :
    RetsIn (fun p a => unlockIn m p a = true) (fun ρ => ρ.toNat ≠ 0x306c) := by
  intro pc tv a' i rr hq hi
  simp only [unlockIn, Bool.and_eq_true] at hq
  exact jumpIn_retsIn decT 0x306c encSites pc tv a' i rr hq.1.1.2 hi

/-- **Every node of a manager frame is in the census**, read in the mode of its return address. -/
theorem unlockIn_nodes {F : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) :
    ∀ x ∈ Frame.Run.spine F.run, NodeInM (fun m p a => unlockIn m p a = true)
      (fun ρ => decide (ρ.toNat = 0x2345)) (fun ρ => ρ.toNat ≠ 0x306c) x :=
  frame_spine_scan_mode cert_check unlockIn_closed unlockIn_rets unlockIn_calls
    (by decide +kernel) hcode hpc

/-- **The way back to `0x2345`**: a node there follows the encoder's return `JUMP` at `0x30a9`. -/
theorem unlock_ret_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x2345) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x30a9 ∧
      ∃ t rest, y.start.state.stack = t :: rest ∧ t.toNat = 0x2345 := by
  obtain ⟨y, hy, hyx, hsite, hj⟩ := spine_jumpIn_mode cert_check decT_apply unlockIn_closed
    unlockIn_rets unlockIn_calls
    (fun m pc a h => by simp only [unlockIn, Bool.and_eq_true] at h; exact h.1.1.1)
    (by decide +kernel) hcode hpc hx hxp (by decide)
  have hyp : y.start.pc = 0x30a9 := by
    simpa only [List.nil_append, List.contains_cons, List.contains_nil, Bool.or_false,
      beq_iff_eq] using hsite
  refine ⟨y, hy, hyx, hyp, ?_⟩
  rcases hj with ⟨-, h⟩ | ⟨hop, -⟩
  · exact h
  · have hj : code.getOp 0x30a9 = some (.jump .jump) := op_jump (by decide +kernel)
    rw [hyp, hj] at hop
    cases hop

/-- The encoder's callers are `JUMP`s. -/
theorem encSites_jump : ∀ p ∈ encSites, code.getOp p = some (.jump .jump) := by
  intro p hp
  simp only [encSites, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact op_jump (by decide +kernel)

/-- **The way into the encoder**: a node at `0x306c` follows a `JUMP` at one of its callers. -/
theorem unlock_enc_pred {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x306c) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ encSites.contains y.start.pc = true ∧
      ∃ t rest, y.start.state.stack = t :: rest ∧ t.toNat = 0x306c := by
  have hK : ScanClosed cert (fun pc a => jumpInAt decT 0x306c encSites pc a = true) allEntries :=
    fun k hk e g he hg => by
      have h := unlockIn_false_closed k hk e g he hg
      exact ⟨fun pa hpa => by
        have := h.1 pa hpa
        simp only [unlockIn, Bool.and_eq_true] at this
        exact this.1.1.2, h.2⟩
  obtain ⟨y, hy, hyx, hsite, hj⟩ := spine_jumpIn cert_check decT_apply hK
    (by decide +kernel) hcode hpc hx hxp (by decide)
  refine ⟨y, hy, hyx, hsite, ?_⟩
  rcases hj with ⟨-, h⟩ | ⟨hop, -⟩
  · exact h
  · have hmem : y.start.pc ∈ encSites := by simpa only [List.contains_iff_mem] using hsite
    rw [encSites_jump _ hmem] at hop
    cases hop

end Blanc.Lift.UniswapV4.PoolManager
