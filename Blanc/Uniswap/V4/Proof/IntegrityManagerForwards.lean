import Blanc.Uniswap.V4.Proof.IntegrityManagerSpan
import Blanc.Uniswap.V4.Proof.IntegrityRequestReach

/-!
# H-fwd: the manager forwards the unlock data, and calls the position manager only back

Goal `blanc-uniswap-line-v1`, unit C2 U6 (Option A, H-fwd).
-/

namespace Blanc.Lift.UniswapV4.PoolManager.UnlockForward

open Jaune Blanc.Lift Blanc.Chain

/-! ## The decoder census: who returns to `0x22b9`, and who calls the `bytes` decoder -/

/-- The `bytes` decoder's four callers (their `JUMP`s). -/
def decSites : List Nat := [0x5cf, 0x1511, 0x22b8, 0x275b]

/-- At a decoder caller, the return address it passes (the frame's fourth word) is `0x22b9` only
at `0x22b8`; a caller's own return address is passed only in mode `false`. -/
def decRetOk (m : Bool) (pc : Nat) (a : List AVal) : Bool :=
  !decSites.contains pc ||
    match (a[3]? : Option AVal) with
    | some (.const r) => r.toNat != 0x22b9 || pc == 0x22b8
    | some .ret => !m
    | _ => false

/-- **The decoder census**, in mode `m` (`ρ.toNat = 0x22b9`). -/
def decIn (m : Bool) (pc : Nat) (a : List AVal) : Bool :=
  jumpInAtM decT 0x22b9 [] [0x2f7a] m pc a && jumpInAt decT 0x2f4d decSites pc a &&
    decRetOk m pc a && retModeOk decT 0x22b9 [0x2f4d] pc a

theorem decIn_b0 : scanClosedOnB cert (decIn false) allEntries (List.range' 0 19) = true := by
  decide +kernel

theorem decIn_b1 : scanClosedOnB cert (decIn false) allEntries (List.range' 19 48) = true := by
  decide +kernel

theorem decIn_b2 : scanClosedOnB cert (decIn false) allEntries (List.range' 67 18) = true := by
  decide +kernel

theorem decIn_b3 : scanClosedOnB cert (decIn false) allEntries (List.range' 85 2) = true := by
  decide +kernel

theorem decIn_b4 : scanClosedOnB cert (decIn false) allEntries (List.range' 87 2) = true := by
  decide +kernel

theorem decIn_b5 : scanClosedOnB cert (decIn false) allEntries (List.range' 89 3) = true := by
  decide +kernel

theorem decIn_b6 : scanClosedOnB cert (decIn false) allEntries (List.range' 92 7) = true := by
  decide +kernel

theorem decIn_b7 : scanClosedOnB cert (decIn false) allEntries (List.range' 99 55) = true := by
  decide +kernel

theorem decIn_b8 : scanClosedOnB cert (decIn false) allEntries (List.range' 154 21) = true := by
  decide +kernel

theorem decIn_b9 : scanClosedOnB cert (decIn false) allEntries (List.range' 175 15) = true := by
  decide +kernel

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

/-! ## The straight stretches around the decoder -/

/-- Straight-line predecessors: `unlock` from the decoder's return to the lock flag's write
(`0x22b9`..`0x22e4`), the decoder (`0x2f4d`..`0x2f7a`), and `unlock`'s call of it
(`0x229a`..`0x22b8`). -/
def fwdTable : List (Nat × Nat) :=
  [(0x22e4, 0x22e3), (0x22e3, 0x22e0), (0x22e0, 0x22df), (0x22df, 0x22dc), (0x22dc, 0x22db),
   (0x22db, 0x22ba), (0x22ba, 0x22b9),
   (0x2f7a, 0x2f79), (0x2f79, 0x2f76), (0x2f76, 0x2f75), (0x2f75, 0x2f74), (0x2f74, 0x2f73),
   (0x2f73, 0x2f72), (0x2f72, 0x2f71), (0x2f71, 0x2f70), (0x2f70, 0x2f6f), (0x2f6f, 0x2f6e),
   (0x2f6e, 0x2f6c), (0x2f6c, 0x2f6b), (0x2f6b, 0x2f68), (0x2f68, 0x2f67), (0x2f67, 0x2f66),
   (0x2f66, 0x2f5d), (0x2f5d, 0x2f5c), (0x2f5c, 0x2f5b), (0x2f5b, 0x2f5a), (0x2f5a, 0x2f59),
   (0x2f59, 0x2f56), (0x2f56, 0x2f55), (0x2f55, 0x2f54), (0x2f54, 0x2f53), (0x2f53, 0x2f52),
   (0x2f52, 0x2f50), (0x2f50, 0x2f4f), (0x2f4f, 0x2f4e), (0x2f4e, 0x2f4d),
   (0x22b8, 0x22b5), (0x22b5, 0x22b4), (0x22b4, 0x22b2), (0x22b2, 0x22b1), (0x22b1, 0x22b0),
   (0x22b0, 0x22af), (0x22af, 0x22ac), (0x22ac, 0x22ab), (0x22ab, 0x22a8), (0x22a8, 0x22a7),
   (0x22a7, 0x22a6), (0x22a6, 0x229d), (0x229d, 0x229c), (0x229c, 0x229a)]

theorem code_predFwd :
    startsAllAt (predOkT fwdTable) 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

theorem fb_22e4 : fwdTable.lookup 0x22e4 = some 0x22e3 ∧ jumpable code 0x22e4 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22e3 : fwdTable.lookup 0x22e3 = some 0x22e0 ∧ jumpable code 0x22e3 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22e0 : fwdTable.lookup 0x22e0 = some 0x22df ∧ jumpable code 0x22e0 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22df : fwdTable.lookup 0x22df = some 0x22dc ∧ jumpable code 0x22df = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22dc : fwdTable.lookup 0x22dc = some 0x22db ∧ jumpable code 0x22dc = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22db : fwdTable.lookup 0x22db = some 0x22ba ∧ jumpable code 0x22db = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22ba : fwdTable.lookup 0x22ba = some 0x22b9 ∧ jumpable code 0x22ba = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f7a : fwdTable.lookup 0x2f7a = some 0x2f79 ∧ jumpable code 0x2f7a = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f79 : fwdTable.lookup 0x2f79 = some 0x2f76 ∧ jumpable code 0x2f79 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f76 : fwdTable.lookup 0x2f76 = some 0x2f75 ∧ jumpable code 0x2f76 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f75 : fwdTable.lookup 0x2f75 = some 0x2f74 ∧ jumpable code 0x2f75 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f74 : fwdTable.lookup 0x2f74 = some 0x2f73 ∧ jumpable code 0x2f74 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f73 : fwdTable.lookup 0x2f73 = some 0x2f72 ∧ jumpable code 0x2f73 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f72 : fwdTable.lookup 0x2f72 = some 0x2f71 ∧ jumpable code 0x2f72 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f71 : fwdTable.lookup 0x2f71 = some 0x2f70 ∧ jumpable code 0x2f71 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f70 : fwdTable.lookup 0x2f70 = some 0x2f6f ∧ jumpable code 0x2f70 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f6f : fwdTable.lookup 0x2f6f = some 0x2f6e ∧ jumpable code 0x2f6f = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f6e : fwdTable.lookup 0x2f6e = some 0x2f6c ∧ jumpable code 0x2f6e = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f6c : fwdTable.lookup 0x2f6c = some 0x2f6b ∧ jumpable code 0x2f6c = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f6b : fwdTable.lookup 0x2f6b = some 0x2f68 ∧ jumpable code 0x2f6b = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f68 : fwdTable.lookup 0x2f68 = some 0x2f67 ∧ jumpable code 0x2f68 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f67 : fwdTable.lookup 0x2f67 = some 0x2f66 ∧ jumpable code 0x2f67 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f66 : fwdTable.lookup 0x2f66 = some 0x2f5d ∧ jumpable code 0x2f66 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f5d : fwdTable.lookup 0x2f5d = some 0x2f5c ∧ jumpable code 0x2f5d = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f5c : fwdTable.lookup 0x2f5c = some 0x2f5b ∧ jumpable code 0x2f5c = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f5b : fwdTable.lookup 0x2f5b = some 0x2f5a ∧ jumpable code 0x2f5b = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f5a : fwdTable.lookup 0x2f5a = some 0x2f59 ∧ jumpable code 0x2f5a = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f59 : fwdTable.lookup 0x2f59 = some 0x2f56 ∧ jumpable code 0x2f59 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f56 : fwdTable.lookup 0x2f56 = some 0x2f55 ∧ jumpable code 0x2f56 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f55 : fwdTable.lookup 0x2f55 = some 0x2f54 ∧ jumpable code 0x2f55 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f54 : fwdTable.lookup 0x2f54 = some 0x2f53 ∧ jumpable code 0x2f54 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f53 : fwdTable.lookup 0x2f53 = some 0x2f52 ∧ jumpable code 0x2f53 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f52 : fwdTable.lookup 0x2f52 = some 0x2f50 ∧ jumpable code 0x2f52 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f50 : fwdTable.lookup 0x2f50 = some 0x2f4f ∧ jumpable code 0x2f50 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f4f : fwdTable.lookup 0x2f4f = some 0x2f4e ∧ jumpable code 0x2f4f = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_2f4e : fwdTable.lookup 0x2f4e = some 0x2f4d ∧ jumpable code 0x2f4e = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22b8 : fwdTable.lookup 0x22b8 = some 0x22b5 ∧ jumpable code 0x22b8 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22b5 : fwdTable.lookup 0x22b5 = some 0x22b4 ∧ jumpable code 0x22b5 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22b4 : fwdTable.lookup 0x22b4 = some 0x22b2 ∧ jumpable code 0x22b4 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22b2 : fwdTable.lookup 0x22b2 = some 0x22b1 ∧ jumpable code 0x22b2 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22b1 : fwdTable.lookup 0x22b1 = some 0x22b0 ∧ jumpable code 0x22b1 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22b0 : fwdTable.lookup 0x22b0 = some 0x22af ∧ jumpable code 0x22b0 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22af : fwdTable.lookup 0x22af = some 0x22ac ∧ jumpable code 0x22af = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22ac : fwdTable.lookup 0x22ac = some 0x22ab ∧ jumpable code 0x22ac = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22ab : fwdTable.lookup 0x22ab = some 0x22a8 ∧ jumpable code 0x22ab = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22a8 : fwdTable.lookup 0x22a8 = some 0x22a7 ∧ jumpable code 0x22a8 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22a7 : fwdTable.lookup 0x22a7 = some 0x22a6 ∧ jumpable code 0x22a7 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_22a6 : fwdTable.lookup 0x22a6 = some 0x229d ∧ jumpable code 0x22a6 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_229d : fwdTable.lookup 0x229d = some 0x229c ∧ jumpable code 0x229d = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem fb_229c : fwdTable.lookup 0x229c = some 0x229a ∧ jumpable code 0x229c = false :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- One step back along `fwdTable`. -/
theorem fwd_back {F x : Frame.Run.Node} (hcode : F.start.context.code = Blanc.V4.managerCode)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) {q p : Nat} (hq : x.start.pc = q)
    (hq0 : q ≠ 0) (hb : fwdTable.lookup q = some p ∧ jumpable code q = false) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = p ∧
      y.start.context.code = Blanc.V4.managerCode :=
  spine_backT code_predFwd hcode hpc hx hq hq0 hb

/-- A `JUMPI` that fell through: its two words popped, memory kept. -/
theorem jumpi_fell {y x : Frame.Run.Node} (hc : y.start.context.code = Blanc.V4.managerCode)
    (hop : jumpAtD decT y.start.pc .jumpi = true) (hyx : y.parentNext = some x) {d w : U256}
    {rest : List U256} (hs : y.start.state.stack = d :: w :: rest) :
    x.start.state.stack = rest ∧ x.start.state.memory = y.start.state.memory := by
  obtain ⟨r', hr, -, hst⟩ := parentNext_jumpOp (by rw [hc]; exact getOp_managerCode_jump hop) hyx
  obtain ⟨-, -, pb⟩ := jumpi_run hs hr
  have hstack := pb.machine.stack
  change y.start.state.stack = [d, w] ++ r'.state.stack at hstack
  rw [hs, hst] at hstack
  exact ⟨(List.cons.inj (List.cons.inj hstack).2).2.symm, by rw [← hst]; exact pb.machine.memory.symm⟩

/-- A `JUMPDEST`: stack and memory kept. -/
theorem jumpdest_kept {y x : Frame.Run.Node} (hc : y.start.context.code = Blanc.V4.managerCode)
    (hop : jumpAtD decT y.start.pc .jumpdest = true) (hyx : y.parentNext = some x) :
    x.start.state.stack = y.start.state.stack ∧ x.start.state.memory = y.start.state.memory := by
  obtain ⟨r', hr, -, hst⟩ := parentNext_jumpOp (by rw [hc]; exact getOp_managerCode_jump hop) hyx
  obtain ⟨-, -, b⟩ := jumpdest_run hr
  rw [← hst]
  exact ⟨b.machine.stack.symm, b.machine.memory.symm⟩

/-- **`unlock` calls the decoder** (`0x229a`..`0x22b8`): with the offset word `4` past the
selector's, the call data size and the return address `0x22b9`. -/
theorem dec_caller_args {F j : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hj : j ∈ Frame.Run.spine F.run) (hjp : j.start.pc = 0x22b8) :
    ∃ a ∈ Frame.Run.spine F.run, j.start.state.stack = Bytes.toU256 [0x2f, 0x4d] ::
      (Bytes.toU256 [0x04] + Bytes.toU256 (F.start.context.calldata.sliceD
        (Bytes.toU256 [0x04]).toNat 32 0)) ::
      F.start.context.calldata.length.toU256 :: Bytes.toU256 [0x22, 0xb9] :: a.start.state.stack := by
  obtain ⟨a13, s13, e13, p13, c13⟩ := fwd_back hcode hpc hj hjp (by decide) fb_22b8
  obtain ⟨a12, s12, e12, p12, c12⟩ := fwd_back hcode hpc s13 p13 (by decide) fb_22b5
  obtain ⟨a11, s11, e11, p11, c11⟩ := fwd_back hcode hpc s12 p12 (by decide) fb_22b4
  obtain ⟨a10, s10, e10, p10, c10⟩ := fwd_back hcode hpc s11 p11 (by decide) fb_22b2
  obtain ⟨a9, s9, e9, p9, c9⟩ := fwd_back hcode hpc s10 p10 (by decide) fb_22b1
  obtain ⟨a8, s8, e8, p8, c8⟩ := fwd_back hcode hpc s9 p9 (by decide) fb_22b0
  obtain ⟨a7, s7, e7, p7, c7⟩ := fwd_back hcode hpc s8 p8 (by decide) fb_22af
  obtain ⟨a6, s6, e6, p6, c6⟩ := fwd_back hcode hpc s7 p7 (by decide) fb_22ac
  obtain ⟨a5, s5, e5, p5, c5⟩ := fwd_back hcode hpc s6 p6 (by decide) fb_22ab
  obtain ⟨a4, s4, e4, p4, c4⟩ := fwd_back hcode hpc s5 p5 (by decide) fb_22a8
  obtain ⟨a3, s3, e3, p3, c3⟩ := fwd_back hcode hpc s4 p4 (by decide) fb_22a7
  obtain ⟨a2, s2, e2, p2, c2⟩ := fwd_back hcode hpc s3 p3 (by decide) fb_22a6
  obtain ⟨a1, s1, e1, p1, c1⟩ := fwd_back hcode hpc s2 p2 (by decide) fb_229d
  obtain ⟨a0, s0, e0, p0, c0⟩ := fwd_back hcode hpc s1 p1 (by decide) fb_229c
  have cd : a1.start.context = F.start.context := spine_context_of_mem s1
  generalize hR : a0.start.state.stack = R
  have t0 := step_push (run_of_parentNext e0 c0 (n := .push [0x04] (by decide)) (by rw [p0]; decide +kernel))
  rw [hR] at t0
  have t1 := step_calldataload t0.1 (run_of_parentNext e1 c1 (n := .plain .calldataload) (by rw [p1]; decide +kernel))
  rw [cd] at t1
  generalize Bytes.toU256 (F.start.context.calldata.sliceD (Bytes.toU256 [0x04]).toNat 32 0) = v at t1 ⊢
  have t2 := step_push (run_of_parentNext e2 c2 (n := .push [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)) (by rw [p2]; decide +kernel))
  rw [t1.1] at t2
  have t3 := step_dup (v := v) (by rw [t2.1]; rfl) (run_of_parentNext e3 c3 (n := .plain (.dup 1)) (by rw [p3]; decide +kernel))
  rw [t2.1] at t3
  have t4 := step_binary (op := .gt) rfl t3.1 (run_of_parentNext e4 c4 (n := .plain .gt) (by rw [p4]; decide +kernel))
  have t5 := step_push (run_of_parentNext e5 c5 (n := .push [0x03, 0x30] (by decide)) (by rw [p5]; decide +kernel))
  rw [t4.1] at t5
  have t6 := jumpi_fell c6 (by rw [p6]; decide +kernel) e6 t5.1
  have t7 := step_push (run_of_parentNext e7 c7 (n := .push [0x22, 0xb9] (by decide)) (by rw [p7]; decide +kernel))
  rw [t6.1] at t7
  have t8 := step_swap (i := 0) t7.1 rfl (run_of_parentNext e8 c8 (n := .plain (.swap 0)) (by rw [p8]; decide +kernel))
  have t9 := step_calldatasize (run_of_parentNext e9 c9 (n := .plain .calldatasize) (by rw [p9]; decide +kernel))
  rw [t8.1, spine_context_of_mem s9] at t9
  have t10 := step_swap (i := 0) t9.1 rfl (run_of_parentNext e10 c10 (n := .plain (.swap 0)) (by rw [p10]; decide +kernel))
  have t11 := step_push (run_of_parentNext e11 c11 (n := .push [0x04] (by decide)) (by rw [p11]; decide +kernel))
  rw [t10.1] at t11
  have t12 := step_binary (op := .add) rfl t11.1 (run_of_parentNext e12 c12 (n := .plain .add) (by rw [p12]; decide +kernel))
  have t13 := step_push (run_of_parentNext e13 c13 (n := .push [0x2f, 0x4d] (by decide)) (by rw [p13]; decide +kernel))
  rw [t12.1] at t13
  exact ⟨a0, s0, by rw [t13.1, hR]; rfl⟩


/-- **The `bytes` decoder** (`0x2f4d`..`0x2f7a`): entered with the offset `o`, the call data size
and the return address, it returns the length word at `o` and the data's offset `o + 0x20`. -/
theorem dec_body {F r : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hr : r ∈ Frame.Run.spine F.run) (hrp : r.start.pc = 0x2f7a) :
    ∃ d ∈ Frame.Run.spine F.run, d.start.pc = 0x2f4d ∧ ∀ (o cs ret : U256) (R : List U256),
      d.start.state.stack = o :: cs :: ret :: R →
      r.start.state.stack = ret :: Bytes.toU256 (F.start.context.calldata.sliceD o.toNat 32 0) ::
        (o + Bytes.toU256 [0x20]) :: R := by
  obtain ⟨d28, s28, e28, p28, c28⟩ := fwd_back hcode hpc hr hrp (by decide) fb_2f7a
  obtain ⟨d27, s27, e27, p27, c27⟩ := fwd_back hcode hpc s28 p28 (by decide) fb_2f79
  obtain ⟨d26, s26, e26, p26, c26⟩ := fwd_back hcode hpc s27 p27 (by decide) fb_2f76
  obtain ⟨d25, s25, e25, p25, c25⟩ := fwd_back hcode hpc s26 p26 (by decide) fb_2f75
  obtain ⟨d24, s24, e24, p24, c24⟩ := fwd_back hcode hpc s25 p25 (by decide) fb_2f74
  obtain ⟨d23, s23, e23, p23, c23⟩ := fwd_back hcode hpc s24 p24 (by decide) fb_2f73
  obtain ⟨d22, s22, e22, p22, c22⟩ := fwd_back hcode hpc s23 p23 (by decide) fb_2f72
  obtain ⟨d21, s21, e21, p21, c21⟩ := fwd_back hcode hpc s22 p22 (by decide) fb_2f71
  obtain ⟨d20, s20, e20, p20, c20⟩ := fwd_back hcode hpc s21 p21 (by decide) fb_2f70
  obtain ⟨d19, s19, e19, p19, c19⟩ := fwd_back hcode hpc s20 p20 (by decide) fb_2f6f
  obtain ⟨d18, s18, e18, p18, c18⟩ := fwd_back hcode hpc s19 p19 (by decide) fb_2f6e
  obtain ⟨d17, s17, e17, p17, c17⟩ := fwd_back hcode hpc s18 p18 (by decide) fb_2f6c
  obtain ⟨d16, s16, e16, p16, c16⟩ := fwd_back hcode hpc s17 p17 (by decide) fb_2f6b
  obtain ⟨d15, s15, e15, p15, c15⟩ := fwd_back hcode hpc s16 p16 (by decide) fb_2f68
  obtain ⟨d14, s14, e14, p14, c14⟩ := fwd_back hcode hpc s15 p15 (by decide) fb_2f67
  obtain ⟨d13, s13, e13, p13, c13⟩ := fwd_back hcode hpc s14 p14 (by decide) fb_2f66
  obtain ⟨d12, s12, e12, p12, c12⟩ := fwd_back hcode hpc s13 p13 (by decide) fb_2f5d
  obtain ⟨d11, s11, e11, p11, c11⟩ := fwd_back hcode hpc s12 p12 (by decide) fb_2f5c
  obtain ⟨d10, s10, e10, p10, c10⟩ := fwd_back hcode hpc s11 p11 (by decide) fb_2f5b
  obtain ⟨d9, s9, e9, p9, c9⟩ := fwd_back hcode hpc s10 p10 (by decide) fb_2f5a
  obtain ⟨d8, s8, e8, p8, c8⟩ := fwd_back hcode hpc s9 p9 (by decide) fb_2f59
  obtain ⟨d7, s7, e7, p7, c7⟩ := fwd_back hcode hpc s8 p8 (by decide) fb_2f56
  obtain ⟨d6, s6, e6, p6, c6⟩ := fwd_back hcode hpc s7 p7 (by decide) fb_2f55
  obtain ⟨d5, s5, e5, p5, c5⟩ := fwd_back hcode hpc s6 p6 (by decide) fb_2f54
  obtain ⟨d4, s4, e4, p4, c4⟩ := fwd_back hcode hpc s5 p5 (by decide) fb_2f53
  obtain ⟨d3, s3, e3, p3, c3⟩ := fwd_back hcode hpc s4 p4 (by decide) fb_2f52
  obtain ⟨d2, s2, e2, p2, c2⟩ := fwd_back hcode hpc s3 p3 (by decide) fb_2f50
  obtain ⟨d1, s1, e1, p1, c1⟩ := fwd_back hcode hpc s2 p2 (by decide) fb_2f4f
  obtain ⟨d0, s0, e0, p0, c0⟩ := fwd_back hcode hpc s1 p1 (by decide) fb_2f4e
  refine ⟨d0, s0, p0, fun o cs ret R h0 => ?_⟩
  have h1 := (jumpdest_kept c0 (by rw [p0]; decide +kernel) e0).1.trans h0
  have h2 := (step_swap (i := 1) h1 rfl (run_of_parentNext e1 c1 (n := .plain (.swap 1)) (by rw [p1]; decide +kernel))).1
  have h3 := (step_dup (i := 1) (by rw [h2]; rfl) (run_of_parentNext e2 c2 (n := .plain (.dup 1)) (by rw [p2]; decide +kernel))).1.trans (by rw [h2])
  have h4 := (step_push (run_of_parentNext e3 c3 (n := .push [0x1f] (by decide)) (by rw [p3]; decide +kernel))).1.trans (by rw [h3])
  have h5 := (step_dup (i := 4) (by rw [h4]; rfl) (run_of_parentNext e4 c4 (n := .plain (.dup 4)) (by rw [p4]; decide +kernel))).1.trans (by rw [h4])
  have h6 := (step_binary (op := .add) rfl h5 (run_of_parentNext e5 c5 (n := .plain .add) (by rw [p5]; decide +kernel))).1
  have h7 := (step_binary (op := .slt) rfl h6 (run_of_parentNext e6 c6 (n := .plain .slt) (by rw [p6]; decide +kernel))).1
  have h8 := (step_unary (op := .iszero) rfl h7 (run_of_parentNext e7 c7 (n := .plain .iszero) (by rw [p7]; decide +kernel))).1
  have h9 := (step_push (run_of_parentNext e8 c8 (n := .push [0x03, 0x30] (by decide)) (by rw [p8]; decide +kernel))).1.trans (by rw [h8])
  have h10 := (jumpi_fell c9 (by rw [p9]; decide +kernel) e9 h9).1
  have h11 := (step_dup (i := 2) (by rw [h10]; rfl) (run_of_parentNext e10 c10 (n := .plain (.dup 2)) (by rw [p10]; decide +kernel))).1.trans (by rw [h10])
  have h12 := (step_calldataload h11 (run_of_parentNext e11 c11 (n := .plain .calldataload) (by rw [p11]; decide +kernel))).1
  have h13 := (step_swap (i := 1) h12 rfl (run_of_parentNext e12 c12 (n := .plain (.swap 1)) (by rw [p12]; decide +kernel))).1
  have h14 := (step_push (run_of_parentNext e13 c13 (n := .push [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)) (by rw [p13]; decide +kernel))).1.trans (by rw [h13])
  have h15 := (step_dup (i := 3) (by rw [h14]; rfl) (run_of_parentNext e14 c14 (n := .plain (.dup 3)) (by rw [p14]; decide +kernel))).1.trans (by rw [h14])
  have h16 := (step_binary (op := .gt) rfl h15 (run_of_parentNext e15 c15 (n := .plain .gt) (by rw [p15]; decide +kernel))).1
  have h17 := (step_push (run_of_parentNext e16 c16 (n := .push [0x03, 0x30] (by decide)) (by rw [p16]; decide +kernel))).1.trans (by rw [h16])
  have h18 := (jumpi_fell c17 (by rw [p17]; decide +kernel) e17 h17).1
  have h19 := (step_push (run_of_parentNext e18 c18 (n := .push [0x20] (by decide)) (by rw [p18]; decide +kernel))).1.trans (by rw [h18])
  have h20 := (step_dup (i := 3) (by rw [h19]; rfl) (run_of_parentNext e19 c19 (n := .plain (.dup 3)) (by rw [p19]; decide +kernel))).1.trans (by rw [h19])
  have h21 := (step_dup (i := 1) (by rw [h20]; rfl) (run_of_parentNext e20 c20 (n := .plain (.dup 1)) (by rw [p20]; decide +kernel))).1.trans (by rw [h20])
  have h22 := (step_dup (i := 6) (by rw [h21]; rfl) (run_of_parentNext e21 c21 (n := .plain (.dup 6)) (by rw [p21]; decide +kernel))).1.trans (by rw [h21])
  have h23 := (step_binary (op := .add) rfl h22 (run_of_parentNext e22 c22 (n := .plain .add) (by rw [p22]; decide +kernel))).1
  have h24 := (step_swap (i := 5) h23 rfl (run_of_parentNext e23 c23 (n := .plain (.swap 5)) (by rw [p23]; decide +kernel))).1
  have h25 := (step_binary (op := .add) rfl h24 (run_of_parentNext e24 c24 (n := .plain .add) (by rw [p24]; decide +kernel))).1
  have h26 := (step_binary (op := .add) rfl h25 (run_of_parentNext e25 c25 (n := .plain .add) (by rw [p25]; decide +kernel))).1
  have h27 := (step_binary (op := .gt) rfl h26 (run_of_parentNext e26 c26 (n := .plain .gt) (by rw [p26]; decide +kernel))).1
  have h28 := (step_push (run_of_parentNext e27 c27 (n := .push [0x03, 0x30] (by decide)) (by rw [p27]; decide +kernel))).1.trans (by rw [h27])
  have h29 := (jumpi_fell c28 (by rw [p28]; decide +kernel) e28 h28).1
  rw [h29, spine_context_of_mem s11]
  rfl


/-- **`unlock` from the decoder's return to the encoder** (`0x22b9`..`0x2344`): the lock flag is
checked and set, the selector stored at the free pointer and the `bytes` offset `0x20` after it,
and the encoder is entered with the data's offset and length the decoder returned. -/
theorem unlock_head {F y : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hy : y ∈ Frame.Run.spine F.run) (hyp : y.start.pc = 0x2344) :
    ∃ b ∈ Frame.Run.spine F.run, b.start.pc = 0x22b9 ∧ ∀ (L D : U256) (R : List U256),
      b.start.state.stack = L :: D :: R → ∃ (fmp : U256) (M : Memory),
        y.start.state.stack = Bytes.toU256 [0x30, 0x6c] :: D :: L :: (fmp + Bytes.toU256 [0x24]) ::
          Bytes.toU256 [0x23, 0x45] :: fmp :: fmp :: Bytes.toU256 [] :: fmp :: R ∧
        y.start.state.memory = (M.write fmp.toNat unlockSelW.toBytes).write
          (fmp + Bytes.toU256 [0x04]).toNat (Bytes.toU256 [0x20]).toBytes ∧
        ∃ z ∈ Frame.Run.spine F.run, z.start.state.memory = M.write fmp.toNat unlockSelW.toBytes := by
  obtain ⟨d31, s31, e31, p31, c31⟩ := spine_backT code_predUnlock hcode hpc hy hyp (by decide) tb_2344
  obtain ⟨d30, s30, e30, p30, c30⟩ := spine_backT code_predUnlock hcode hpc s31 p31 (by decide) tb_2341
  obtain ⟨d29, s29, e29, p29, c29⟩ := spine_backT code_predUnlock hcode hpc s30 p30 (by decide) tb_2340
  obtain ⟨d28, s28, e28, p28, c28⟩ := spine_backT code_predUnlock hcode hpc s29 p29 (by decide) tb_233f
  obtain ⟨d27, s27, e27, p27, c27⟩ := spine_backT code_predUnlock hcode hpc s28 p28 (by decide) tb_233e
  obtain ⟨d26, s26, e26, p26, c26⟩ := spine_backT code_predUnlock hcode hpc s27 p27 (by decide) tb_233c
  obtain ⟨d25, s25, e25, p25, c25⟩ := spine_backT code_predUnlock hcode hpc s26 p26 (by decide) tb_233b
  obtain ⟨d24, s24, e24, p24, c24⟩ := spine_backT code_predUnlock hcode hpc s25 p25 (by decide) tb_233a
  obtain ⟨d23, s23, e23, p23, c23⟩ := spine_backT code_predUnlock hcode hpc s24 p24 (by decide) tb_2339
  obtain ⟨d22, s22, e22, p22, c22⟩ := spine_backT code_predUnlock hcode hpc s23 p23 (by decide) tb_2337
  obtain ⟨d21, s21, e21, p21, c21⟩ := spine_backT code_predUnlock hcode hpc s22 p22 (by decide) tb_2335
  obtain ⟨d20, s20, e20, p20, c20⟩ := spine_backT code_predUnlock hcode hpc s21 p21 (by decide) tb_2334
  obtain ⟨d19, s19, e19, p19, c19⟩ := spine_backT code_predUnlock hcode hpc s20 p20 (by decide) tb_2333
  obtain ⟨d18, s18, e18, p18, c18⟩ := spine_backT code_predUnlock hcode hpc s19 p19 (by decide) tb_2312
  obtain ⟨d17, s17, e17, p17, c17⟩ := spine_backT code_predUnlock hcode hpc s18 p18 (by decide) tb_2311
  obtain ⟨d16, s16, e16, p16, c16⟩ := spine_backT code_predUnlock hcode hpc s17 p17 (by decide) tb_2310
  obtain ⟨d15, s15, e15, p15, c15⟩ := spine_backT code_predUnlock hcode hpc s16 p16 (by decide) tb_230f
  obtain ⟨d14, s14, e14, p14, c14⟩ := spine_backT code_predUnlock hcode hpc s15 p15 (by decide) tb_230e
  obtain ⟨d13, s13, e13, p13, c13⟩ := spine_backT code_predUnlock hcode hpc s14 p14 (by decide) tb_230d
  obtain ⟨d12, s12, e12, p12, c12⟩ := spine_backT code_predUnlock hcode hpc s13 p13 (by decide) tb_230c
  obtain ⟨d11, s11, e11, p11, c11⟩ := spine_backT code_predUnlock hcode hpc s12 p12 (by decide) tb_230a
  obtain ⟨d10, s10, e10, p10, c10⟩ := spine_backT code_predUnlock hcode hpc s11 p11 (by decide) tb_2309
  obtain ⟨d9, s9, e9, p9, c9⟩ := spine_backT code_predUnlock hcode hpc s10 p10 (by decide) tb_22e8
  obtain ⟨d8, s8, e8, p8, c8⟩ := spine_backT code_predUnlock hcode hpc s9 p9 (by decide) tb_22e6
  obtain ⟨d7, s7, e7, p7, c7⟩ := spine_backT code_predUnlock hcode hpc s8 p8 (by decide) tb_22e5
  obtain ⟨d6, s6, e6, p6, c6⟩ := fwd_back hcode hpc s7 p7 (by decide) fb_22e4
  obtain ⟨d5, s5, e5, p5, c5⟩ := fwd_back hcode hpc s6 p6 (by decide) fb_22e3
  obtain ⟨d4, s4, e4, p4, c4⟩ := fwd_back hcode hpc s5 p5 (by decide) fb_22e0
  obtain ⟨d3, s3, e3, p3, c3⟩ := fwd_back hcode hpc s4 p4 (by decide) fb_22df
  obtain ⟨d2, s2, e2, p2, c2⟩ := fwd_back hcode hpc s3 p3 (by decide) fb_22dc
  obtain ⟨d1, s1, e1, p1, c1⟩ := fwd_back hcode hpc s2 p2 (by decide) fb_22db
  obtain ⟨d0, s0, e0, p0, c0⟩ := fwd_back hcode hpc s1 p1 (by decide) fb_22ba
  refine ⟨d0, s0, p0, fun L D R h0 => ?_⟩
  have t0 := jumpdest_kept c0 (by rw [p0]; decide +kernel) e0
  have h1 := t0.1.trans h0
  have t1 := step_push (run_of_parentNext e1 c1 (n := .push [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38, 0x84, 0xe9, 0xd8, 0xde, 0x5e, 0xca, 0x13, 0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7, 0x5d, 0x43, 0xc0, 0x46, 0x5d, 0x5c, 0xee, 0xab, 0x23] (by decide)) (by rw [p1]; decide +kernel))
  have h2 := t1.1.trans (by rw [h1])
  have t2 := step_tload h2 (run_of_parentNext e2 c2 (n := .plain .tload) (by rw [p2]; decide +kernel))
  have h3 := t2.1
  have t3 := step_push (run_of_parentNext e3 c3 (n := .push [0x24, 0xcd] (by decide)) (by rw [p3]; decide +kernel))
  have h4 := t3.1.trans (by rw [h3])
  have t4 := jumpi_fell c4 (by rw [p4]; decide +kernel) e4 h4
  have h5 := t4.1
  have t5 := step_push (run_of_parentNext e5 c5 (n := .push [0x23, 0x45] (by decide)) (by rw [p5]; decide +kernel))
  have h6 := t5.1.trans (by rw [h5])
  have t6 := step_swap (i := 1) h6 rfl (run_of_parentNext e6 c6 (n := .plain (.swap 1)) (by rw [p6]; decide +kernel))
  have h7 := t6.1
  have t7 := step_push (run_of_parentNext e7 c7 (n := .push [] (by decide)) (by rw [p7]; decide +kernel))
  have h8 := t7.1.trans (by rw [h7])
  have t8 := step_swap (i := 1) h8 rfl (run_of_parentNext e8 c8 (n := .plain (.swap 1)) (by rw [p8]; decide +kernel))
  have h9 := t8.1
  have t9 := step_push (run_of_parentNext e9 c9 (n := .push [0x01] (by decide)) (by rw [p9]; decide +kernel))
  have h10 := t9.1.trans (by rw [h9])
  have t10 := step_push (run_of_parentNext e10 c10 (n := .push [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38, 0x84, 0xe9, 0xd8, 0xde, 0x5e, 0xca, 0x13, 0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7, 0x5d, 0x43, 0xc0, 0x46, 0x5d, 0x5c, 0xee, 0xab, 0x23] (by decide)) (by rw [p10]; decide +kernel))
  have h11 := t10.1.trans (by rw [h10])
  have t11 := step_tstore h11 (run_of_parentNext e11 c11 (n := .plain .tstore) (by rw [p11]; decide +kernel))
  have h12 := t11.1
  have t12 := step_push (run_of_parentNext e12 c12 (n := .push [0x40] (by decide)) (by rw [p12]; decide +kernel))
  have h13 := t12.1.trans (by rw [h12])
  have t13 := step_mload h13 (run_of_parentNext e13 c13 (n := .plain .mload) (by rw [p13]; decide +kernel))
  have h14 := t13.1
  have t14 := step_swap (i := 3) h14 rfl (run_of_parentNext e14 c14 (n := .plain (.swap 3)) (by rw [p14]; decide +kernel))
  have h15 := t14.1
  have t15 := step_dup (i := 4) (by rw [h15]; rfl) (run_of_parentNext e15 c15 (n := .plain (.dup 4)) (by rw [p15]; decide +kernel))
  have h16 := t15.1.trans (by rw [h15])
  have t16 := step_swap (i := 2) h16 rfl (run_of_parentNext e16 c16 (n := .plain (.swap 2)) (by rw [p16]; decide +kernel))
  have h17 := t16.1
  have t17 := step_dup (i := 3) (by rw [h17]; rfl) (run_of_parentNext e17 c17 (n := .plain (.dup 3)) (by rw [p17]; decide +kernel))
  have h18 := t17.1.trans (by rw [h17])
  have t18 := step_swap (i := 2) h18 rfl (run_of_parentNext e18 c18 (n := .plain (.swap 2)) (by rw [p18]; decide +kernel))
  have h19 := t18.1
  have t19 := step_push (run_of_parentNext e19 c19 (n := .push [0x91, 0xdd, 0x73, 0x46, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) (by rw [p19]; decide +kernel))
  have h20 := t19.1.trans (by rw [h19])
  have t20 := step_dup (i := 4) (by rw [h20]; rfl) (run_of_parentNext e20 c20 (n := .plain (.dup 4)) (by rw [p20]; decide +kernel))
  have h21 := t20.1.trans (by rw [h20])
  have t21 := step_mstore h21 (run_of_parentNext e21 c21 (n := .plain .mstore) (by rw [p21]; decide +kernel))
  have h22 := t21.1
  have t22 := step_push (run_of_parentNext e22 c22 (n := .push [0x20] (by decide)) (by rw [p22]; decide +kernel))
  have h23 := t22.1.trans (by rw [h22])
  have t23 := step_push (run_of_parentNext e23 c23 (n := .push [0x04] (by decide)) (by rw [p23]; decide +kernel))
  have h24 := t23.1.trans (by rw [h23])
  have t24 := step_dup (i := 5) (by rw [h24]; rfl) (run_of_parentNext e24 c24 (n := .plain (.dup 5)) (by rw [p24]; decide +kernel))
  have h25 := t24.1.trans (by rw [h24])
  have t25 := step_binary (op := .add) rfl h25 (run_of_parentNext e25 c25 (n := .plain .add) (by rw [p25]; decide +kernel))
  have h26 := t25.1
  have t26 := step_mstore h26 (run_of_parentNext e26 c26 (n := .plain .mstore) (by rw [p26]; decide +kernel))
  have h27 := t26.1
  have t27 := step_push (run_of_parentNext e27 c27 (n := .push [0x24] (by decide)) (by rw [p27]; decide +kernel))
  have h28 := t27.1.trans (by rw [h27])
  have t28 := step_dup (i := 4) (by rw [h28]; rfl) (run_of_parentNext e28 c28 (n := .plain (.dup 4)) (by rw [p28]; decide +kernel))
  have h29 := t28.1.trans (by rw [h28])
  have t29 := step_binary (op := .add) rfl h29 (run_of_parentNext e29 c29 (n := .plain .add) (by rw [p29]; decide +kernel))
  have h30 := t29.1
  have t30 := step_swap (i := 1) h30 rfl (run_of_parentNext e30 c30 (n := .plain (.swap 1)) (by rw [p30]; decide +kernel))
  have h31 := t30.1
  have t31 := step_push (run_of_parentNext e31 c31 (n := .push [0x30, 0x6c] (by decide)) (by rw [p31]; decide +kernel))
  have h32 := t31.1.trans (by rw [h31])
  refine ⟨d13.start.state.memory.wordAt (Bytes.toU256 [0x40]).toNat, d14.start.state.memory, by rw [h32]; rfl, by rw [t31.2.1, t30.2.1, t29.2.1, t28.2.1, t27.2.1, t26.2.1, t25.2.1, t24.2.1, t23.2.1, t22.2.1, t21.2.1, t20.2.1, t19.2.1, t18.2.1, t17.2.1, t16.2.1, t15.2.1, t14.2.1], d22, s22, by rw [t21.2.1, t20.2.1, t19.2.1, t18.2.1, t17.2.1, t16.2.1, t15.2.1, t14.2.1]⟩


/-! ## `unlock`'s data, decoded -/

/-- The offset of `unlock`'s `bytes` argument (its length word), as the decoder is called with it:
`4` past the word after the selector. -/
def unlockDataOffset (cd : Bytes) : U256 :=
  Bytes.toU256 [0x04] + Bytes.toU256 (cd.sliceD (Bytes.toU256 [0x04]).toNat 32 0)

/-- The length of `unlock`'s `bytes` argument: the word at its offset. -/
def unlockDataLength (cd : Bytes) : U256 :=
  Bytes.toU256 (cd.sliceD (unlockDataOffset cd).toNat 32 0)

/-- **`unlock`'s encoder call** (`0x2344`): the encoder is passed the data's offset and length as
the decoder reads them from the call data. -/
theorem unlock_encoder_args {F y : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hy : y ∈ Frame.Run.spine F.run) (hyp : y.start.pc = 0x2344) :
    ∃ (fmp : U256) (M : Memory) (R : List U256),
      y.start.state.stack = Bytes.toU256 [0x30, 0x6c] ::
        (unlockDataOffset F.start.context.calldata + Bytes.toU256 [0x20]) ::
        unlockDataLength F.start.context.calldata :: (fmp + Bytes.toU256 [0x24]) ::
        Bytes.toU256 [0x23, 0x45] :: fmp :: fmp :: Bytes.toU256 [] :: fmp :: R ∧
      y.start.state.memory = (M.write fmp.toNat unlockSelW.toBytes).write
        (fmp + Bytes.toU256 [0x04]).toNat (Bytes.toU256 [0x20]).toBytes ∧
      ∃ z ∈ Frame.Run.spine F.run, z.start.state.memory = M.write fmp.toNat unlockSelW.toBytes := by
  have hcode' : F.start.context.code = code := by rw [hcode, code_eq_managerCode]
  obtain ⟨b, hb, hbp, hB⟩ := unlock_head hcode hpc hy hyp
  -- the decoder's return to `0x22b9`
  obtain ⟨r, hr, hrb, hrp, t, rest, hrst, ht⟩ := dec_ret_pred hcode' hpc hb hbp
  obtain ⟨jr, jh, -, js⟩ := parentNext_jumpOp
    (by rw [spine_context_of_mem hr, hcode, hrp]; exact getOp_managerCode_jump (j := .jump) (by decide +kernel))
    hrb
  obtain ⟨-, -, jpb⟩ := jump_run hrst jh
  have hbst : b.start.state.stack = rest := by
    have hstack := jpb.machine.stack
    change r.start.state.stack = [t] ++ jr.state.stack at hstack
    rw [js, hrst] at hstack
    exact (List.cons.inj hstack).2.symm
  -- the decoder, and its caller
  obtain ⟨d, hd, hdp, hD⟩ := dec_body hcode hpc hr hrp
  obtain ⟨j, hj, hjd, hsite, t', rest', hjst, ht'⟩ := dec_entry_pred hcode' hpc hd hdp
  obtain ⟨jr', jh', -, js'⟩ := parentNext_jumpOp
    (by
      rw [spine_context_of_mem hj, hcode, ← code_eq_managerCode]
      exact decSites_jump _ (by simpa only [List.contains_iff_mem] using hsite))
    hjd
  obtain ⟨-, -, jpb'⟩ := jump_run hjst jh'
  have hdst : d.start.state.stack = rest' := by
    have hstack := jpb'.machine.stack
    change j.start.state.stack = [t'] ++ jr'.state.stack at hstack
    rw [js', hjst] at hstack
    exact (List.cons.inj hstack).2.symm
  -- the census at the caller: the return address it passed
  obtain ⟨a, ρ, S, base, hq, hs, hm, -⟩ := decIn_nodes hcode' hpc j hj
  simp only [decIn, Bool.and_eq_true] at hq
  have hret := hq.1.2
  have hsite' : decSites.contains j.start.pc = true := hsite
  simp only [decRetOk, hsite', Bool.not_true, Bool.false_or] at hret
  obtain ⟨v3, hv3, hret⟩ : ∃ v3, a[3]? = some v3 ∧
      (match v3 with
        | .const r => r.toNat ≠ 0x22b9 ∨ j.start.pc = 0x22b8
        | .ret => decide (ρ.toNat = 0x22b9) = false
        | .unk => False) := by
    rcases h3 : a[3]? with _ | v3
    · rw [h3] at hret; simp only [Bool.false_eq_true] at hret
    · rw [h3] at hret
      refine ⟨v3, rfl, ?_⟩
      cases v3 with
      | const r =>
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hret
        exact hret
      | ret => simpa only [Bool.not_eq_true'] using hret
      | unk => simp only [Bool.false_eq_true] at hret
  obtain ⟨s3, hs3, hmv⟩ := frameMatches_getElem? hm hv3
  have hst3 : j.start.state.stack[3]? = some s3 := by
    rw [hs, List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hs3).1)]
    exact hs3
  rw [hjst, ← hdst] at hst3
  obtain ⟨o, cs, R, hdR⟩ : ∃ o cs R, d.start.state.stack = o :: cs :: s3 :: R := by
    rcases hds : d.start.state.stack with _ | ⟨o, _ | ⟨cs, _ | ⟨s, R⟩⟩⟩ <;>
      rw [hds] at hst3 <;> simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq,
        List.getElem?_cons_zero, Option.some.injEq] at hst3
    exact ⟨o, cs, R, by rw [hst3]⟩
  have hrst' := hD o cs s3 R hdR
  rw [hrst] at hrst'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hrst'
  -- the caller is `0x22b8`
  have hjp : j.start.pc = 0x22b8 := by
    cases v3 with
    | const r =>
      simp only [AVal.Matches] at hmv
      subst hmv
      exact hret.resolve_left (fun h => h ht)
    | ret =>
      simp only [AVal.Matches] at hmv
      subst hmv
      simp only [ht, decide_true, Bool.true_eq_false] at hret
    | unk => exact hret.elim
  obtain ⟨aN, -, hjargs⟩ := dec_caller_args hcode hpc hj hjp
  rw [hjst, ← hdst, hdR] at hjargs
  obtain ⟨-, hargs⟩ := List.cons.inj hjargs
  simp only [List.cons.injEq] at hargs
  obtain ⟨rfl, -, -, rfl⟩ := hargs
  obtain ⟨fmp, M, hyst, hym, z, hz, hzm⟩ := hB _ _ _ hbst
  exact ⟨fmp, M, _, hyst, hym, z, hz, hzm⟩


/-! ## The forwarded call data -/

/-- `n` with its low five bits cleared. -/
theorem nat_and_align32 {n : Nat} (hn : n < 2 ^ 256) : n &&& (2 ^ 256 - 32) = n / 32 * 32 := by
  have hm : (2 : Nat) ^ 256 - 32 = (2 ^ 251 - 1) * 2 ^ 5 := by decide
  rw [hm, show n / 32 * 32 = n / 2 ^ 5 * 2 ^ 5 by rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow]
  by_cases hi : 5 ≤ i
  · rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel hi, Nat.testBit_two_pow_sub_one]
    by_cases h256 : i < 256
    · rw [decide_eq_true (by omega : i - 5 < 251)]
      simp only [hi, decide_true, Bool.true_and, Bool.and_true]
    · rw [decide_eq_false (by omega : ¬ i - 5 < 251),
        Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp only [Bool.and_false]
  · simp only [hi, decide_false, Bool.false_and, Bool.and_false]

/-- The rounded length the encoder pads to: the length plus its padding to a word. -/
theorem toNat_round32_eq {x : U256} (hx : x.toNat + 31 < 2 ^ 256) :
    ((x + Bytes.toU256 [0x1f]).and notMask31W).toNat = x.toNat + (32 - x.toNat % 32) % 32 := by
  rw [U256.toNat_and, show notMask31W.toNat = 2 ^ 256 - 32 by decide,
    show Bytes.toU256 [0x1f] = Nat.toU256 0x1f by decide, U256.toNat_add_toU256_of_lt (by omega),
    nat_and_align32 (by omega)]
  omega


/-- Reading back the encoder's packet: the selector's first four bytes, the offset word, the length
word, the data, and the first `p` bytes of the zero word after it. -/
theorem read_write_prefix (m : Memory) (a : Nat) (bs : Bytes) {n : Nat} (hn : n ≤ bs.length) :
    ((m.write a bs).read a n).1 = bs.take n := by
  have h := Memory.read_write_exact m a bs
  obtain ⟨k, hk⟩ : ∃ k, bs.length = n + k := ⟨bs.length - n, by omega⟩
  rw [hk, Memory.read_append] at h
  have := congrArg (List.take n) h
  rwa [List.take_left' (Memory.read_length _ _ _)] at this

theorem forward_read (M : Memory) (f L : Nat) (sel w20 lw S z : Bytes) (h1 : sel.length = 32)
    (h2 : w20.length = 32) (h3 : lw.length = 32) (hS : S.length = L) (h5 : z.length = 32)
    {p : Nat} (hp : p ≤ 32) :
    ((((((M.write f sel).write (f + 4) w20).write (f + 36) lw).write (f + 68) S).write
      (f + 68 + L) z).read f (68 + L + p)).1 = sel.take 4 ++ w20 ++ lw ++ S ++ z.take p := by
  rw [show 68 + L + p = 4 + (32 + (32 + (L + p))) by omega, Memory.read_append,
    Memory.read_append, Memory.read_append, Memory.read_append,
    show f + 4 + 32 = f + 36 by omega, show f + 36 + 32 = f + 68 by omega]
  have e1 : ((((((M.write f sel).write (f + 4) w20).write (f + 36) lw).write (f + 68) S).write
      (f + 68 + L) z).read f 4).1 = sel.take 4 := by
    rw [Memory.read_eq_of_agreeOn (m₂ := M.write f sel), read_write_prefix _ _ _ (by omega)]
    exact (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega))).trans
      ((Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega))).trans
        ((Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega))).trans
          (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega)))))
  have e2 : ((((((M.write f sel).write (f + 4) w20).write (f + 36) lw).write (f + 68) S).write
      (f + 68 + L) z).read (f + 4) 32).1 = w20 := by
    rw [Memory.read_eq_of_agreeOn (m₂ := (M.write f sel).write (f + 4) w20), ← h2,
      Memory.read_write_exact]
    exact (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega))).trans
      ((Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega))).trans
        (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega))))
  have e3 : ((((((M.write f sel).write (f + 4) w20).write (f + 36) lw).write (f + 68) S).write
      (f + 68 + L) z).read (f + 36) 32).1 = lw := by
    rw [Memory.read_eq_of_agreeOn (m₂ := ((M.write f sel).write (f + 4) w20).write (f + 36) lw),
      ← h3, Memory.read_write_exact]
    exact (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega))).trans
      (Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega)))
  have e4 : ((((((M.write f sel).write (f + 4) w20).write (f + 36) lw).write (f + 68) S).write
      (f + 68 + L) z).read (f + 68) L).1 = S := by
    rw [Memory.read_eq_of_agreeOn
      (m₂ := (((M.write f sel).write (f + 4) w20).write (f + 36) lw).write (f + 68) S), ← hS,
      Memory.read_write_exact]
    exact Memory.agreeOn_write_of_disjoint _ _ _ _ _ (.inr (by omega))
  rw [e1, e2, e3, e4, read_write_prefix _ _ _ (by omega)]
  simp only [List.append_assoc]

/-- The call data `unlock` forwards, read from the call data it was entered with: the
`unlockCallback(bytes)` selector, the offset `0x20`, the data's length word, the data, and its zero
padding to a word. -/
def forwardedCalldata (cd : Bytes) : Bytes :=
  unlockSelW.toBytes.take 4 ++ (Bytes.toU256 [0x20]).toBytes ++ (unlockDataLength cd).toBytes ++
    cd.sliceD (unlockDataOffset cd + Bytes.toU256 [0x20]).toNat (unlockDataLength cd).toNat 0 ++
    List.replicate ((32 - (unlockDataLength cd).toNat % 32) % 32) 0

/-- **The `unlockCallback` site forwards `unlock`'s data**: in every run of a manager frame whose
visits' memory potentials are below `2 ^ 63`, the child of the `CALL` at `0x234b` is sent
`forwardedCalldata` of the frame's call data. -/
theorem managerFrame_unlock_forwarded {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hx : x ∈ Frame.Run.spine F.run) (hp : x.start.pc = 0x234b)
    (hn : x.start.context.block.rules.stateGas = none) (hsp : nodeSpawn x = some sp) :
    sp.child.message.context.calldata = forwardedCalldata F.start.context.calldata := by
  have hcode' : F.start.context.code = code := by rw [hcode, code_eq_managerCode]
  -- the call's tail, and the encoder's return
  obtain ⟨z, hz, hzp, hA⟩ := unlock_segA hcode hpc hx hp
  obtain ⟨y, hy, hyz, hyp, t, rest, hyst, ht⟩ := unlock_ret_pred hcode' hpc hz hzp
  obtain ⟨jr, jh, jp, js⟩ := parentNext_jumpOp
    (by rw [spine_context_of_mem hy, hcode, hyp]; exact getOp_managerCode_jump (j := .jump) (by decide +kernel))
    hyz
  obtain ⟨-, -, jpb⟩ := jump_run hyst jh
  have hzst : z.start.state.stack = rest := by
    have hstack := jpb.machine.stack
    change y.start.state.stack = [t] ++ jr.state.stack at hstack
    rw [js, hyst] at hstack
    exact (List.cons.inj hstack).2.symm
  have hzm : z.start.state.memory = y.start.state.memory := by
    rw [← js]; exact jpb.machine.memory.symm
  -- the encoder, and its caller
  obtain ⟨w, hw, hwp, hC⟩ := unlock_segC hcode hpc hy hyp
  obtain ⟨y', hy', hy'w, hsite, t', rest', hy'st, ht'⟩ := unlock_enc_pred hcode' hpc hw hwp
  obtain ⟨jr', jh', jp', js'⟩ := parentNext_jumpOp
    (by
      rw [spine_context_of_mem hy', hcode, ← code_eq_managerCode]
      exact encSites_jump _ (by simpa only [List.contains_iff_mem] using hsite))
    hy'w
  obtain ⟨-, -, jpb'⟩ := jump_run hy'st jh'
  have hwst : w.start.state.stack = rest' := by
    have hstack := jpb'.machine.stack
    change y'.start.state.stack = [t'] ++ jr'.state.stack at hstack
    rw [js', hy'st] at hstack
    exact (List.cons.inj hstack).2.symm
  have hwm : w.start.state.memory = y'.start.state.memory := by
    rw [← js']; exact jpb'.machine.memory.symm
  -- the census at the caller: the return address it passed
  obtain ⟨a, ρ, S, base, hq, hs, hm, -⟩ := unlockIn_nodes hcode' hpc y' hy'
  simp only [unlockIn, Bool.and_eq_true] at hq
  have hret := hq.1.2
  have hsite' : encSites.contains y'.start.pc = true := hsite
  simp only [encRetOk, hsite', Bool.not_true, Bool.false_or] at hret
  obtain ⟨v4, hv4, hret⟩ : ∃ v4, a[4]? = some v4 ∧
      (match v4 with
        | .const r => r.toNat ≠ 0x2345 ∨ y'.start.pc = 0x2344
        | .ret => decide (ρ.toNat = 0x2345) = false
        | .unk => False) := by
    rcases h4 : a[4]? with _ | v4
    · rw [h4] at hret; simp only [Bool.false_eq_true] at hret
    · rw [h4] at hret
      refine ⟨v4, rfl, ?_⟩
      cases v4 with
      | const r =>
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hret
        exact hret
      | ret => simpa only [Bool.not_eq_true'] using hret
      | unk => simp only [Bool.false_eq_true] at hret
  obtain ⟨s4, hs4, hmv⟩ := frameMatches_getElem? hm hv4
  have hst4 : y'.start.state.stack[4]? = some s4 := by
    rw [hs, List.getElem?_append_left ((List.getElem?_eq_some_iff.mp hs4).1)]
    exact hs4
  rw [hy'st, ← hwst] at hst4
  obtain ⟨off, len, dst, ra, R, hwR⟩ : ∃ off len dst ra R,
      w.start.state.stack = off :: len :: dst :: ra :: R ∧ ra = s4 := by
    rcases hws : w.start.state.stack with _ | ⟨off, _ | ⟨len, _ | ⟨dst, _ | ⟨ra, R⟩⟩⟩⟩ <;>
      rw [hws] at hst4 <;> simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq,
        List.getElem?_cons_zero, Option.some.injEq] at hst4
    exact ⟨off, len, dst, ra, R, rfl, hst4⟩
  obtain ⟨hwst', rfl⟩ := hwR
  obtain ⟨hyst', hym, zc, hzc, hzcm⟩ := hC off len dst ra R hwst'
  rw [hyst] at hyst'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hyst'
  -- the caller is `0x2344`
  have hy'p : y'.start.pc = 0x2344 := by
    cases v4 with
    | const r =>
      simp only [AVal.Matches] at hmv
      subst hmv
      exact hret.resolve_left (fun h => h ht)
    | ret =>
      simp only [AVal.Matches] at hmv
      subst hmv
      simp only [ht, decide_true, Bool.true_eq_false] at hret
    | unk => exact hret.elim
  -- before the encoder: the data's offset and length, as decoded
  obtain ⟨fmp, M, R0, hy'st', hy'm, z0, hz0, hz0m⟩ := unlock_encoder_args hcode hpc hy' hy'p
  rw [hy'st] at hy'st'
  obtain ⟨-, hrest'⟩ := List.cons.inj hy'st'
  rw [← hwst, hwst'] at hrest'
  simp only [List.cons.injEq] at hrest'
  obtain ⟨hoff, hlenEq, rfl, -, rfl⟩ := hrest'
  obtain ⟨⟨g, hxst⟩, hxm⟩ := hA _ fmp fmp (Bytes.toU256 []) (fmp :: R0) (by rw [hzst])
  -- the bounds
  have hf63 : fmp.toNat + 32 < 2 ^ 63 := by
    have hsz := memory_size_write_ge M fmp.toNat (bs := unlockSelW.toBytes) (by decide)
    rw [← hz0m, U256.length_toBytes] at hsz
    have := memory_size_lt_of_potential (hpot _ hz0)
    have : z0.start.state.memory.size < 2 ^ 63 := this
    omega
  have hdst : (fmp + Bytes.toU256 [0x24]).toNat = fmp.toNat + 0x24 := by
    rw [show Bytes.toU256 [0x24] = Nat.toU256 0x24 by decide,
      U256.toNat_add_toU256_of_lt (by omega)]
  have hdst20 : (fmp + Bytes.toU256 [0x24] + Bytes.toU256 [0x20]).toNat = fmp.toNat + 0x44 := by
    rw [show Bytes.toU256 [0x20] = Nat.toU256 0x20 by decide,
      U256.toNat_add_toU256_of_lt (by omega), hdst]
  have hslice : (F.start.context.calldata.sliceD off.toNat len.toNat 0).length = len.toNat := by
    generalize len.toNat = n
    generalize off.toNat = i
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [List.sliceD_succ, List.length_cons, ih]
  have hlen : len.toNat < 2 ^ 63 := by
    by_cases h0 : len.toNat = 0
    · omega
    · have hsz := memory_size_write_ge
        ((M.write fmp.toNat unlockSelW.toBytes).write (fmp + Bytes.toU256 [0x04]).toNat
          (Bytes.toU256 [0x20]).toBytes |>.write (fmp + Bytes.toU256 [0x24]).toNat len.toBytes)
        (fmp + Bytes.toU256 [0x24] + Bytes.toU256 [0x20]).toNat
        (bs := F.start.context.calldata.sliceD off.toNat len.toNat 0)
        (by
          intro he
          have hnil := congrArg List.length he
          rw [hslice] at hnil
          exact h0 hnil)
      rw [hwm, hy'm] at hzcm
      rw [← hzcm, hslice, hdst20] at hsz
      have hlt : zc.start.state.memory.size < 2 ^ 63 := memory_size_lt_of_potential (hpot _ hzc)
      omega
  let rounded := (len + Bytes.toU256 [0x1f]).and notMask31W
  let endPtr := rounded + (fmp + Bytes.toU256 [0x24]) + Bytes.toU256 [0x20]
  have hrounded : rounded.toNat ≤ len.toNat + 0x1f := by
    dsimp only [rounded]
    rw [U256.toNat_and, show Bytes.toU256 [0x1f] = Nat.toU256 0x1f by decide,
      U256.toNat_add_toU256_of_lt (by omega)]
    exact Nat.and_le_left
  have hsum : (rounded + (fmp + Bytes.toU256 [0x24])).toNat = rounded.toNat + fmp.toNat + 0x24 := by
    rw [toNat_add_of_lt (by rw [hdst]; omega), hdst, Nat.add_assoc]
  have hend : endPtr.toNat = rounded.toNat + fmp.toNat + 0x44 := by
    dsimp only [endPtr]
    rw [show Bytes.toU256 [0x20] = Nat.toU256 0x20 by decide,
      U256.toNat_add_toU256_of_lt (by rw [hsum]; omega), hsum]
  have hL : 4 ≤ (endPtr - fmp).toNat := by
    rw [U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr (by omega))]
    omega
  have h4 : (fmp + Bytes.toU256 [0x04]).toNat = fmp.toNat + 4 := by
    rw [show Bytes.toU256 [0x04] = Nat.toU256 4 by decide,
      U256.toNat_add_toU256_of_lt (by omega)]
  have hclear : (fmp + Bytes.toU256 [0x24] + len + Bytes.toU256 [0x20]).toNat =
      fmp.toNat + 0x44 + len.toNat := by
    have hadd : (fmp + Bytes.toU256 [0x24] + len).toNat = fmp.toNat + 0x24 + len.toNat := by
      rw [toNat_add_of_lt (by rw [hdst]; omega), hdst]
    rw [show Bytes.toU256 [0x20] = Nat.toU256 0x20 by decide,
      U256.toNat_add_toU256_of_lt (by rw [hadd]; omega), hadd]
    omega
  have hop : x.start.context.code.getOp x.start.pc = some (.next (.message .call)) := by
    rw [spine_context_of_mem hx, hcode, hp]
    exact op_234b
  obtain ⟨gas, target, value, input, size, output, outSize, rest, hstack, -, -, -, -, -, -, hcd⟩ :=
    call_site_message hop hn hsp
  rw [hxst] at hstack
  simp only [List.cons.injEq] at hstack
  obtain ⟨-, -, -, rfl, rfl, -⟩ := hstack
  have hp32 : (32 - len.toNat % 32) % 32 ≤ 32 := by omega
  have hround : rounded.toNat = len.toNat + (32 - len.toNat % 32) % 32 :=
    toNat_round32_eq (by omega)
  have hsize : (endPtr - fmp).toNat = 68 + len.toNat + (32 - len.toNat % 32) % 32 := by
    rw [U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr (by omega))]
    omega
  rw [hcd, hxm, hzm, hym, hwm, hy'm, hsize, h4, hdst, hdst20, hclear,
    show fmp.toNat + 0x24 = fmp.toNat + 36 by rfl, show fmp.toNat + 0x44 = fmp.toNat + 68 by rfl,
    forward_read _ _ _ _ _ _ _ _ (U256.length_toBytes _) (U256.length_toBytes _)
      (U256.length_toBytes _) hslice (U256.length_toBytes _) hp32,
    show (Bytes.toU256 []).toBytes = List.replicate 32 0 by decide, List.take_replicate,
    Nat.min_eq_left hp32, forwardedCalldata, ← hoff, ← hlenEq]


theorem st_3ae9 : staticTable.lookup 0x3ae9 = some 0x3ae8 ∧ jumpable code 0x3ae9 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ae8 : staticTable.lookup 0x3ae8 = some 0x3ae7 ∧ jumpable code 0x3ae8 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ae7 : staticTable.lookup 0x3ae7 = some 0x3ae6 ∧ jumpable code 0x3ae7 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ae6 : staticTable.lookup 0x3ae6 = some 0x3ae5 ∧ jumpable code 0x3ae6 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ae5 : staticTable.lookup 0x3ae5 = some 0x3ae3 ∧ jumpable code 0x3ae5 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ae3 : staticTable.lookup 0x3ae3 = some 0x3ae2 ∧ jumpable code 0x3ae3 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ae2 : staticTable.lookup 0x3ae2 = some 0x3ae1 ∧ jumpable code 0x3ae2 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ae1 : staticTable.lookup 0x3ae1 = some 0x3ae0 ∧ jumpable code 0x3ae1 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ae0 : staticTable.lookup 0x3ae0 = some 0x3abf ∧ jumpable code 0x3ae0 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3abf : staticTable.lookup 0x3abf = some 0x3abe ∧ jumpable code 0x3abf = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3abe : staticTable.lookup 0x3abe = some 0x3abd ∧ jumpable code 0x3abe = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3abd : staticTable.lookup 0x3abd = some 0x3abc ∧ jumpable code 0x3abd = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3abc : staticTable.lookup 0x3abc = some 0x3abb ∧ jumpable code 0x3abc = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3abb : staticTable.lookup 0x3abb = some 0x3aba ∧ jumpable code 0x3abb = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3aba : staticTable.lookup 0x3aba = some 0x3ab8 ∧ jumpable code 0x3aba = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ab8 : staticTable.lookup 0x3ab8 = some 0x3ab7 ∧ jumpable code 0x3ab8 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ab7 : staticTable.lookup 0x3ab7 = some 0x3ab5 ∧ jumpable code 0x3ab7 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ab5 : staticTable.lookup 0x3ab5 = some 0x3ab3 ∧ jumpable code 0x3ab5 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **The `STATICCALL` site's input, exactly** (`0x3ae9`): in every run of a manager frame, its
child's calldata carries `balanceOf(address)`'s selector. (`static_site_selector`'s walk, read to
the selector itself.) -/
theorem static_site_balanceOf {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hp : x.start.pc = 0x3ae9)
    (hn : x.start.context.block.rules.stateGas = none) (hsp : nodeSpawn x = some sp) :
    calldataSelector sp.child.message.context.calldata =
      (Bytes.toU256 (balanceSelW.toBytes.take 4)).toNat := by
  obtain ⟨y1, s1, e1, p1, c1⟩ := spine_backT code_predStatic hcode hpc hx hp (by decide)
    st_3ae9
  obtain ⟨y2, s2, e2, p2, c2⟩ := spine_backT code_predStatic hcode hpc s1 p1 (by decide)
    st_3ae8
  obtain ⟨y3, s3, e3, p3, c3⟩ := spine_backT code_predStatic hcode hpc s2 p2 (by decide)
    st_3ae7
  obtain ⟨y4, s4, e4, p4, c4⟩ := spine_backT code_predStatic hcode hpc s3 p3 (by decide)
    st_3ae6
  obtain ⟨y5, s5, e5, p5, c5⟩ := spine_backT code_predStatic hcode hpc s4 p4 (by decide)
    st_3ae5
  obtain ⟨y6, s6, e6, p6, c6⟩ := spine_backT code_predStatic hcode hpc s5 p5 (by decide)
    st_3ae3
  obtain ⟨y7, s7, e7, p7, c7⟩ := spine_backT code_predStatic hcode hpc s6 p6 (by decide)
    st_3ae2
  obtain ⟨y8, s8, e8, p8, c8⟩ := spine_backT code_predStatic hcode hpc s7 p7 (by decide)
    st_3ae1
  obtain ⟨y9, s9, e9, p9, c9⟩ := spine_backT code_predStatic hcode hpc s8 p8 (by decide)
    st_3ae0
  obtain ⟨y10, s10, e10, p10, c10⟩ := spine_backT code_predStatic hcode hpc s9 p9 (by decide)
    st_3abf
  obtain ⟨y11, s11, e11, p11, c11⟩ := spine_backT code_predStatic hcode hpc s10 p10 (by decide)
    st_3abe
  obtain ⟨y12, s12, e12, p12, c12⟩ := spine_backT code_predStatic hcode hpc s11 p11 (by decide)
    st_3abd
  obtain ⟨y13, s13, e13, p13, c13⟩ := spine_backT code_predStatic hcode hpc s12 p12 (by decide)
    st_3abc
  obtain ⟨y14, s14, e14, p14, c14⟩ := spine_backT code_predStatic hcode hpc s13 p13 (by decide)
    st_3abb
  obtain ⟨y15, s15, e15, p15, c15⟩ := spine_backT code_predStatic hcode hpc s14 p14 (by decide)
    st_3aba
  obtain ⟨y16, s16, e16, p16, c16⟩ := spine_backT code_predStatic hcode hpc s15 p15 (by decide)
    st_3ab8
  obtain ⟨y17, s17, e17, p17, c17⟩ := spine_backT code_predStatic hcode hpc s16 p16 (by decide)
    st_3ab7
  obtain ⟨y18, -, e18, p18, c18⟩ := spine_backT code_predStatic hcode hpc s17 p17 (by decide)
    st_3ab5
  -- forwards from `0x3ab3`
  have r18 := run_of_parentNext e18 c18 (n := .push [0x20] (by decide)) (by rw [p18]; decide +kernel)
  have t17 := step_push r18
  have r17 := run_of_parentNext e17 c17 (n := .push [0x24] (by decide)) (by rw [p17]; decide +kernel)
  have t16 := step_push r17
  rw [t17.1] at t16
  have r16 := run_of_parentNext e16 c16 (n := .plain (.swap 1)) (by rw [p16]; decide +kernel)
  obtain ⟨a, r0, hs0⟩ : ∃ a r0, y18.start.state.stack = a :: r0 := by
    obtain ⟨_, _, _, hs, hy⟩ := swap_run_words r16
    rw [t16.1] at hs
    obtain ⟨-, rfl⟩ := List.cons.inj hs
    rcases h : y18.start.state.stack with _ | ⟨a, r0⟩
    · rw [h] at hy; simp only [Fin.isValue, Fin.val_one, List.getElem?_cons_succ, List.getElem?_nil,
        reduceCtorEq] at hy
    · exact ⟨a, r0, rfl⟩
  rw [hs0] at t16
  have t15 := step_swap (i := 1) t16.1 (by rfl) r16
  have r15 := run_of_parentNext e15 c15 (n := .push [0x40] (by decide)) (by rw [p15]; decide +kernel)
  have t14 := step_push r15
  rw [t15.1] at t14
  have r14 := run_of_parentNext e14 c14 (n := .plain .mload) (by rw [p14]; decide +kernel)
  have t13 := step_mload t14.1 r14
  generalize y14.start.state.memory.wordAt (Bytes.toU256 [0x40]).toNat = m at t13
  have r13 := run_of_parentNext e13 c13 (n := .plain (.swap 2)) (by rw [p13]; decide +kernel)
  have t12 := step_swap (i := 2) t13.1 (by rfl) r13
  have r12 := run_of_parentNext e12 c12 (n := .plain (.dup 3)) (by rw [p12]; decide +kernel)
  have t11 := step_dup (by rw [t12.1]; rfl) r12
  rw [t12.1] at t11
  have r11 := run_of_parentNext e11 c11 (n := .plain (.dup 0)) (by rw [p11]; decide +kernel)
  have t10 := step_dup (by rw [t11.1]; rfl) r11
  rw [t11.1] at t10
  have r10 := run_of_parentNext e10 c10 (n := .plain (.swap 2)) (by rw [p10]; decide +kernel)
  have t9 := step_swap (i := 2) t10.1 (by rfl) r10
  have r9 := run_of_parentNext e9 c9 (n := .push [0x70, 0xa0, 0x82, 0x31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide)) (by rw [p9]; decide +kernel)
  have t8 := step_push r9
  rw [t9.1] at t8
  have r8 := run_of_parentNext e8 c8 (n := .plain (.dup 2)) (by rw [p8]; decide +kernel)
  have t7 := step_dup (by rw [t8.1]; rfl) r8
  rw [t8.1] at t7
  have r7 := run_of_parentNext e7 c7 (n := .plain .mstore) (by rw [p7]; decide +kernel)
  have t6 := step_mstore t7.1 r7
  have r6 := run_of_parentNext e6 c6 (n := .plain .address) (by rw [p6]; decide +kernel)
  have t5 := step_address r6
  rw [t6.1] at t5
  have r5 := run_of_parentNext e5 c5 (n := .push [0x04] (by decide)) (by rw [p5]; decide +kernel)
  have t4 := step_push r5
  rw [t5.1] at t4
  have r4 := run_of_parentNext e4 c4 (n := .plain (.dup 3)) (by rw [p4]; decide +kernel)
  have t3 := step_dup (by rw [t4.1]; rfl) r4
  rw [t4.1] at t3
  have r3 := run_of_parentNext e3 c3 (n := .plain .add) (by rw [p3]; decide +kernel)
  have t2 := step_binary (op := .add) rfl t3.1 r3
  have r2 := run_of_parentNext e2 c2 (n := .plain .mstore) (by rw [p2]; decide +kernel)
  have t1 := step_mstore t2.1 r2
  have r1 := run_of_parentNext e1 c1 (n := .plain .gas) (by rw [p1]; decide +kernel)
  have t0 := step_gas r1
  rw [t1.1] at t0
  -- the call
  have hop : x.start.context.code.getOp x.start.pc = some (.next (.message .staticcall)) := by
    rw [(Blanc.Lift.parentNext_context e1).1, c1, hp]; exact op_3ae9
  obtain ⟨pending, hm⟩ := message_spawn_of_nodeSpawn hop hsp
  obtain ⟨-, -, -, -, hcd, -⟩ := message_step_spawn_eq_of_staticcall t0.1 hn hm
  have hmem : x.start.state.memory =
      (y7.start.state.memory.write m.toNat balanceSelW.toBytes).write
        (m + Bytes.toU256 [0x04]).toNat y6.start.context.recipient.toU256.toBytes := by
    rw [t0.2.1, t1.2.1, t2.2.1, t3.2.1, t4.2.1, t5.2.1, t6.2.1]
  rw [hcd, hmem]
  have hlen : 4 ≤ ((((y7.start.state.memory.write m.toNat balanceSelW.toBytes).write
      (m + Bytes.toU256 [0x04]).toNat y6.start.context.recipient.toU256.toBytes).read m.toNat
      (Bytes.toU256 [0x24]).toNat).1).length := by
    rw [Memory.read_length]; decide
  rw [calldataSelector_of_take hlen, read_head_of_write2 _ _ _ _ ?_ (by decide)]
  · have hlt := U256.toNat_lt m
    rw [U256.toNat_add, U256.length_toBytes]
    change (m.toNat + 4) % 2 ^ 256 + 32 ≤ m.toNat ∨ m.toNat + 4 ≤ (m.toNat + 4) % 2 ^ 256
    by_cases hw : m.toNat + 4 < 2 ^ 256
    · right; rw [Nat.mod_eq_of_lt hw]
    · left
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega


/-- The position manager's row selectors (B2a to B2h). -/
abbrev posmRowSelectors : List Nat :=
  Blanc.V4.Proof.rowB2a ++ Blanc.V4.Proof.rowB2b ++ Blanc.V4.Proof.rowB2c ++
    Blanc.V4.Proof.rowB2d ++ Blanc.V4.Proof.rowB2ef ++ Blanc.V4.Proof.rowB2h

/-- The row selectors, as numbers. -/
theorem posmRowSelectors_eq : posmRowSelectors = [157198259, 2720838757, 96595488, 257372401, 988438768, 599290589, 1115958798, 3096268766,
    731013598, 2903189499, 3712372879, 1258174780, 2447209286, 2895532248] := by
  decide +kernel

theorem balanceOf_not_row : (Bytes.toU256 (balanceSelW.toBytes.take 4)).toNat ∉ posmRowSelectors := by
  rw [posmRowSelectors_eq]
  decide +kernel

theorem empty_not_row : calldataSelector [] ∉ posmRowSelectors := by
  rw [posmRowSelectors_eq]
  decide +kernel

theorem transfer_not_row (rest : Bytes) :
    calldataSelector ((wordOf selTransfer).drop 28 ++ rest) ∉ posmRowSelectors := by
  have hlen : ((wordOf selTransfer).drop 28).length = 4 := by decide +kernel
  rw [calldataSelector_of_take (by rw [List.length_append, hlen]; omega), List.take_left' hlen,
    posmRowSelectors_eq]
  decide +kernel

/-- The hook callbacks' selectors, as numbers. -/
theorem hookCallback_selector_mem (cb : Blanc.V4.HookCallback) :
    cb.selector ∈ ([3700962638, 1877468907, 630817509, 2667986684, 567340656, 1814806142, 1465787572,
    3027972017, 3064508666, 3786714985] : List Nat) := by
  cases cb <;> decide +kernel

theorem hookCallback_not_row (cb : Blanc.V4.HookCallback) : cb.selector ∉ posmRowSelectors := by
  have apart : ∀ n ∈ ([3700962638, 1877468907, 630817509, 2667986684, 567340656, 1814806142, 1465787572,
    3027972017, 3064508666, 3786714985] : List Nat), n ∉ ([157198259, 2720838757, 96595488, 257372401, 988438768, 599290589, 1115958798, 3096268766,
    731013598, 2903189499, 3712372879, 1258174780, 2447209286, 2895532248] : List Nat) := by
    decide
  rw [posmRowSelectors_eq]
  exact apart _ (hookCallback_selector_mem cb)

/-- **A manager frame's children carry `unlockCallback`'s selector or one no position-manager row
licenses**, in every run: the callback site sends `unlockCallback`; the ether site no call data,
the ERC-20 site `transfer`'s, the `STATICCALL` site `balanceOf`'s, and the hook site a hook
callback's, none of them in rows B2a to B2h. -/
theorem managerFrame_spawn_rows {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hn : F.start.context.block.rules.stateGas = none)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hx : x ∈ Frame.Run.spine F.run) (hsp : nodeSpawn x = some sp) :
    calldataSelector sp.child.message.context.calldata = selector "unlockCallback(bytes)" ∨
      calldataSelector sp.child.message.context.calldata ∉ posmRowSelectors := by
  have hcode' : F.start.context.code = code := by rw [hcode, code_eq_managerCode]
  have hctx : x.start.context = F.start.context := spine_context_of_mem hx
  have hxn : x.start.context.block.rules.stateGas = none := by rw [hctx]; exact hn
  rcases managerFrame_spawn_site hcode hpc hx hsp with hp | hp | hp | hp | hp
  · exact .inl (managerFrame_unlock_input hcode hpc hpot hx hp hxn hsp).2.2.2.2.2.2
  · rw [(managerFrame_payEther_input hcode hpc hx hp hxn hsp).1]
    exact .inr empty_not_row
  · obtain ⟨recipient, amount, -, -, -, -, -, -, hcd⟩ := managerFrame_transfer_input hcode hpc hpot
      (fun z hz hzp => transferBranch_pred hcode' hpc hz hzp) hx hp hxn hsp
    rw [hcd]
    exact .inr (transfer_not_row _)
  · rw [static_site_balanceOf hcode hpc hx hp hxn hsp]
    exact .inr balanceOf_not_row
  · obtain ⟨entry, he, hepc, fields⟩ := managerFrame_hook_input_from_entry hcode hpc hx hp hxn hsp
    obtain ⟨callback, target, data, ret, rest, hs, hcb, -⟩ :=
      managerFrame_hookPackets hcode' hpc hpot entry he hepc
    obtain ⟨-, -, -, -, -, hcd⟩ := fields target data ret rest hs
    rw [hcd, hcb]
    exact .inr (hookCallback_not_row callback)

/-- **The `unlockCallback` child carries the forwarded data**: a child of a manager frame whose
call data carries `unlockCallback(bytes)`'s selector is spawned at `0x234b`, and is sent
`forwardedCalldata` of the frame's call data. -/
theorem managerFrame_callback_forwarded {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hn : F.start.context.block.rules.stateGas = none)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hx : x ∈ Frame.Run.spine F.run) (hsp : nodeSpawn x = some sp)
    (hsel : calldataSelector sp.child.message.context.calldata = selector "unlockCallback(bytes)") :
    sp.child.message.context.calldata = forwardedCalldata F.start.context.calldata := by
  have hcode' : F.start.context.code = code := by rw [hcode, code_eq_managerCode]
  have hctx : x.start.context = F.start.context := spine_context_of_mem hx
  have hxn : x.start.context.block.rules.stateGas = none := by rw [hctx]; exact hn
  rcases managerFrame_spawn_site hcode hpc hx hsp with hp | hp | hp | hp | hp
  · exact managerFrame_unlock_forwarded hcode hpc hpot hx hp hxn hsp
  · exfalso
    rw [(managerFrame_payEther_input hcode hpc hx hp hxn hsp).1] at hsel
    exact absurd hsel (by decide +kernel)
  · exfalso
    obtain ⟨recipient, amount, -, -, -, -, -, -, hcd⟩ := managerFrame_transfer_input hcode hpc hpot
      (fun z hz hzp => transferBranch_pred hcode' hpc hz hzp) hx hp hxn hsp
    rw [hcd] at hsel
    exact transfer_selector_ne_callback _ hsel
  · exact absurd hsel (static_site_selector hcode hpc hx hp hxn hsp)
  · exfalso
    obtain ⟨entry, he, hepc, fields⟩ := managerFrame_hook_input_from_entry hcode hpc hx hp hxn hsp
    obtain ⟨callback, target, data, ret, rest, hs, hcb, -⟩ :=
      managerFrame_hookPackets hcode' hpc hpot entry he hepc
    obtain ⟨-, -, -, -, -, hcd⟩ := fields target data ret rest hs
    rw [hcd] at hsel
    exact hookCallback_selector_ne callback (hcb.symm.trans hsel)


end Blanc.Lift.UniswapV4.PoolManager.UnlockForward

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline
  Blanc.Lift.UniswapV4.PoolManager Blanc.Lift.UniswapV4.PoolManager.UnlockForward

/-! ## H-fwd, stated -/

/-- **H-fwd.** In `items`, a call the manager's code makes (i) forwards the data of the `unlock`
it serves: from a frame entered with `unlockRequest acts`, a call with `unlockCallback`'s selector
is sent `callbackRequest acts`; (ii) to the position manager carries `unlockCallback`'s selector
or one no row licenses. -/
def ManagerForwardsTo (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items → ∀ ctx : CallContext,
    made.caller = some ctx → ctx.recipient = manager → ctx.code = managerCode →
    (∀ acts, ctx.calldata = unlockRequest acts →
        calldataSelector made.message.context.calldata = selCallbackEntry →
        made.message.context.calldata = callbackRequest acts) ∧
    (made.message.context.recipient = Posm.addr →
        calldataSelector made.message.context.calldata = selCallbackEntry ∨
        calldataSelector made.message.context.calldata ∉
          rowB2a ++ rowB2b ++ rowB2c ++ rowB2d ++ rowB2ef ++ rowB2h)

/-- **H-fwd over the withdrawal's block**, in the form of `ManagerCallbackInSpanStatement`. -/
def ManagerForwardsInSpanStatement : Prop :=
  ∀ (gasFigure : Lp.GasFigure) (hist : History) (freshAt posmFreshAt readAt : Nat) (held : Holding)
    (ask : Ask) (landing : BlockInProgress hist) (tx : Jaune.Transaction)
    (admitted : Transaction.Admitted) (execution : TopLevel.Execution),
    UnderManagerForks hist → ReadAtBlockEnds hist freshAt posmFreshAt readAt held →
    SendsAs gasFigure landing tx admitted held ask → IsRunAs landing tx admitted execution →
    ManagerForwardsTo (didSoFar landing ++ [attempt execution])

/-- **H-fwd in block form**: from the manager fresh at the end of block `freshAt`, in every later
block. -/
def ManagerForwardsStatement : Prop :=
  ∀ (hist : History) (freshAt posmFreshAt readAt : Nat),
    UnderManagerForks hist → ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    ∀ blk ∈ hist.runs.drop (freshAt + 1), ManagerForwardsTo (blockDid blk)

/-! ## The request's data, forwarded -/

/-- A window of exactly the middle list's length, at its start. -/
theorem sliceD_window (A W B : Bytes) {m n : Nat} (hm : A.length = m) (hn : W.length = n) :
    (A ++ (W ++ B)).sliceD m n 0 = W := by
  subst hm hn
  unfold List.sliceD
  rw [List.drop_left, List.takeD_eq_take 0 (by rw [List.length_append]; omega),
    List.take_left]

/-- **`unlock`'s forwarding of a plain request is the plain callback**: the data of
`unlockRequest acts`, as the manager decodes and re-encodes it, is `callbackRequest acts`. -/
theorem forwardedCalldata_unlockRequest (acts : List PosmAction)
    (short : (unlockRequest acts).length < 2 ^ 63) :
    forwardedCalldata (unlockRequest acts) = callbackRequest acts := by
  have hlen4 : ((wordOf selUnlockSent).drop 28).length = 4 := by decide +kernel
  generalize hE : encodeActions acts = E at short
  have hshort : E.length < 2 ^ 63 := by
    unfold unlockRequest Lp.abiBytes at short
    rw [hE] at short
    simp only [List.length_append] at short
    omega
  have hcd : unlockRequest acts = (wordOf selUnlockSent).drop 28 ++ (wordOf 32 ++
      (wordOf E.length ++ (E ++ List.replicate ((32 - E.length % 32) % 32) 0))) := by
    unfold unlockRequest Lp.abiBytes
    rw [hE]
    simp only [List.append_assoc]
  have hword : ∀ k : Nat, (wordOf k).length = 32 := fun k => U256.length_toBytes _
  -- the offset word, and the data's offset
  have hoffWord : (unlockRequest acts).sliceD (Bytes.toU256 [0x04]).toNat 32 0 = wordOf 32 := by
    rw [hcd]
    exact sliceD_window _ _ _ (by rw [hlen4]; rfl) (hword 32)
  have hoff : unlockDataOffset (unlockRequest acts) = Bytes.toU256 [0x04] + Nat.toU256 32 := by
    unfold unlockDataOffset
    rw [hoffWord, wordOf, U256.toU256_toBytes]
  have hoffNat : (unlockDataOffset (unlockRequest acts)).toNat = 36 := by
    rw [hoff]
    decide +kernel
  -- the length word
  have hlenWord : (unlockRequest acts).sliceD 36 32 0 = wordOf E.length := by
    rw [hcd, ← List.append_assoc]
    exact sliceD_window _ _ _ (by rw [List.length_append, hlen4, hword]) (hword _)
  have hlen : unlockDataLength (unlockRequest acts) = Nat.toU256 E.length := by
    unfold unlockDataLength
    rw [hoffNat, hlenWord, wordOf, U256.toU256_toBytes]
  have hlenNat : (unlockDataLength (unlockRequest acts)).toNat = E.length := by
    rw [hlen, U256.toNat_toU256_of_lt (by omega)]
  -- the data
  have hdataNat : (unlockDataOffset (unlockRequest acts) + Bytes.toU256 [0x20]).toNat = 68 := by
    rw [hoff]
    decide +kernel
  have hdata : (unlockRequest acts).sliceD 68 E.length 0 = E := by
    rw [hcd, ← List.append_assoc, ← List.append_assoc]
    exact sliceD_window _ _ _ (by simp only [List.length_append, hlen4, hword]) rfl
  unfold forwardedCalldata
  rw [hdataNat, hlenNat, hdata, hlen]
  unfold callbackRequest Lp.abiBytes
  rw [hE, show unlockSelW.toBytes.take 4 = (wordOf selCallbackEntry).drop 28 by decide +kernel,
    show (Bytes.toU256 [0x20]).toBytes = wordOf 32 by decide +kernel]
  simp only [wordOf, List.append_assoc]

/-! ## H-fwd in a frame -/

/-- **H-fwd for one call**: a call the manager's code makes, from a frame with the entry facts. -/
theorem forwards_of_site {G w : Frame.Run.Node} {sp : Spawn} {made : Call} (hG : FrameEntryFacts G)
    (hw : w ∈ Frame.Run.spine G.run) (hsp : nodeSpawn w = some sp)
    (hcaller : made.caller = some w.start.context) (hmsg : made.message = sp.child.message) :
    ∀ ctx : CallContext, made.caller = some ctx → ctx.recipient = manager → ctx.code = managerCode →
      (∀ acts, ctx.calldata = unlockRequest acts →
          calldataSelector made.message.context.calldata = selCallbackEntry →
          made.message.context.calldata = callbackRequest acts) ∧
      (made.message.context.recipient = Posm.addr →
          calldataSelector made.message.context.calldata = selCallbackEntry ∨
          calldataSelector made.message.context.calldata ∉
            rowB2a ++ rowB2b ++ rowB2c ++ rowB2d ++ rowB2ef ++ rowB2h) := by
  intro ctx hc hrec _
  rw [hcaller, Option.some.injEq] at hc
  subst hc
  have wctx : w.start.context = G.start.context := spine_context G.run w hw
  have grec : G.start.context.recipient = manager := by rw [← wctx]; exact hrec
  have hcode := hG.executes grec
  have hpot := entryFacts_spine_memPotential hG
  rw [hmsg]
  refine ⟨fun acts hreq hsel => ?_, fun _ => ?_⟩
  · rw [managerFrame_callback_forwarded hcode hG.entered.pc hG.noStateGas hpot hw hsp hsel,
      ← wctx, hreq]
    apply forwardedCalldata_unlockRequest
    rw [← hreq, wctx]
    exact hG.calldata
  · exact managerFrame_spawn_rows hcode hG.entered.pc hG.noStateGas hpot hw hsp

/-- **H-fwd over what a frame did.** -/
theorem frame_didForwards {F : Frame.Run.Node} (facts : FrameEntryFacts F) :
    ManagerForwardsTo (did F.run) := by
  intro made inside after hm
  obtain ⟨G, w, sp, hG, hw, hsp, hcaller, hmsg⟩ :=
    did_call_site (P := FrameEntryFacts)
      (fun run hP hw hs hen => hP.childAt hw run hs hen) F facts made inside after hm
  exact forwards_of_site hG hw hsp hcaller hmsg

/-- **H-fwd over what a frame tried**, kept or not. -/
theorem frame_triedForwards {F : Frame.Run.Node} (facts : FrameEntryFacts F) :
    ManagerForwardsTo (tried F.run) := by
  intro made inside after hm
  obtain ⟨G, w, sp, hG, hw, hsp, hcaller, hmsg⟩ :=
    tried_call_site (P := FrameEntryFacts)
      (fun run hP hw hs hen => hP.childAt hw run hs hen) F facts made inside after hm
  exact forwards_of_site hG hw hsp hcaller hmsg

/-! ## H-fwd over the withdrawal's block -/

private theorem rootForwards {root : TopLevel.Execution}
    (facts : FrameEntryFacts ⟨root.running, root.outcome, root.run⟩) :
    ManagerForwardsTo [executionDid root] := by
  intro made inside after hm
  simp only [executionDid, everywhere, List.append_nil] at hm
  rcases List.mem_cons.mp hm with h | hin
  · cases h
    intro ctx hc
    cases hc
  · by_cases hsucc : succeeded root.settled = true
    · rw [ite_eq_left hsucc] at hin
      exact frame_didForwards facts made inside after hin
    · rw [ite_eq_right hsucc, everywhere] at hin
      cases hin

/-- **H-fwd over the withdrawal's block, proved.** -/
theorem managerForwardsInSpan : ManagerForwardsInSpanStatement := by
  intro _ hist freshAt _ _ _ _ landing tx admitted execution forks read sends run
  have fresh : FreshAtBlockEnd hist freshAt := read.1.1.1
  obtain ⟨landingCode, rootsCode⟩ := landing_rootCode forks fresh landing
  have entered : ∀ root ∈ landing.pre.executions ++ landing.txs.executions,
      root.running.Entered := by
    intro root member
    obtain ⟨record, hrec, entry⟩ := List.mem_filterMap.mp
      (show root ∈ (⟨landing.pre.records ++ landing.txs.records, landing.txs.final⟩ :
        Body.RecordedResult).executions by rw [executions_joined]; exact member)
    rcases List.mem_append.mp hrec with inPre | inTxs
    · exact Body.runRecorded_preExecution_entered landing.gasLimit_lt landing.preRan record inPre
        root entry
    · exact Body.runRecorded_transactionOperations_entered landing.gasLimit_lt landing.earlier
        landing.txsRan record inTxs root entry
  have short : ∀ root ∈ landing.pre.executions ++ landing.txs.executions,
      root.running.context.calldata.length < 2 ^ 63 := by
    intro root member
    obtain ⟨record, hrec, entry⟩ := List.mem_filterMap.mp
      (show root ∈ (⟨landing.pre.records ++ landing.txs.records, landing.txs.final⟩ :
        Body.RecordedResult).executions by rw [executions_joined]; exact member)
    rcases List.mem_append.mp hrec with inPre | inTxs
    · exact Body.runRecorded_preExecution_calldata_length_lt_two_pow_63 landing.gasLimit_lt
        landing.preRan record inPre root entry
    · exact Body.runRecorded_transactionOperations_calldata_length_lt_two_pow_63
        landing.gasLimit_lt landing.earlier landing.txsRan record inTxs root entry
  have rootsOK := Lp.rootsOK_of_landing landing entered short
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have executionFacts : FrameEntryFacts ⟨execution.running, execution.outcome, execution.run⟩ := by
    obtain ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩ := run
    exact (execution_rootEntry sends.2.2.1 ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩).facts
      (transactionStart_rootCode noGas landingCode hp framed entry).1
  intro made inside after hm
  rcases mem_everywhere_append.mp hm with inSoFar | inAttempt
  · obtain ⟨root, member, inRoot⟩ := mem_everywhere_executions inSoFar
    exact rootForwards ((rootsOK root member).facts (rootsCode root member)) made inside after
      inRoot
  · rw [attempt, CallMade.attempt, everywhere, everywhere, List.append_nil] at inAttempt
    rcases List.mem_cons.mp inAttempt with h | inKept
    · cases h
      intro ctx hc
      cases hc
    · obtain ⟨inside', inTried⟩ := mem_everywhere_keeping Lp.Ours _ inKept
      exact frame_triedForwards executionFacts made inside' after inTried

/-- **H-fwd in block form, proved.** -/
theorem managerForwards : ManagerForwardsStatement := by
  intro hist freshAt _ _ forks inPlace blk hblk
  have fresh : FreshAtBlockEnd hist freshAt := inPlace.1.1
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hblk
  rw [List.length_drop] at hi
  rw [List.getElem_drop] at hget
  subst hget
  have hn : freshAt + 1 + i < hist.runs.length := by omega
  intro made inside after hm
  obtain ⟨root, hroot, hin⟩ := mem_everywhere_blockDid.mp hm
  simp only [executionDid, everywhere, List.append_nil] at hin
  rcases List.mem_cons.mp hin with h | hin
  · cases h
    intro ctx hc
    cases hc
  · by_cases hsucc : succeeded root.settled = true
    · rw [ite_eq_left hsucc] at hin
      have hcode := (managerCodeFromFresh forks fresh _ hn (by omega)).2 (by omega) root hroot
      have hfacts := FrameEntryFacts.ofRoot (List.getElem_mem hn) hroot hcode
      exact frame_didForwards hfacts made inside after hin
    · rw [ite_eq_right hsucc, everywhere] at hin
      cases hin



end Blanc.V4.Proof
