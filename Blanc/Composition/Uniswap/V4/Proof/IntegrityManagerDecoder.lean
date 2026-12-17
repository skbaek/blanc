import Blanc.Composition.Uniswap.V4.Proof.IntegrityManagerSpan
import Blanc.Composition.Uniswap.V4.Proof.IntegrityRequestReach
import Blanc.Lift.ReturnDataWord
import Blanc.Lift.UniswapV4.PoolManager.UnlockDecoder

/-! # The data passed from unlock to the callback encoder -/

namespace Blanc.Lift.UniswapV4.PoolManager.UnlockForward

open Jaune Blanc.Lift Blanc.Chain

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
        | .unk | .nonzero => False) := by
    rcases h3 : a[3]? with _ | v3
    · rw [h3] at hret; simp only [Bool.false_eq_true] at hret
    · rw [h3] at hret
      refine ⟨v3, rfl, ?_⟩
      cases v3 with
      | const r =>
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hret
        exact hret
      | ret => simpa only [Bool.not_eq_true'] using hret
      | unk | nonzero => simp only [Bool.false_eq_true] at hret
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
    | unk | nonzero => exact hret.elim
  obtain ⟨aN, -, hjargs⟩ := dec_caller_args hcode hpc hj hjp
  rw [hjst, ← hdst, hdR] at hjargs
  obtain ⟨-, hargs⟩ := List.cons.inj hjargs
  simp only [List.cons.injEq] at hargs
  obtain ⟨rfl, -, -, rfl⟩ := hargs
  obtain ⟨fmp, M, hyst, hym, z, hz, hzm⟩ := hB _ _ _ hbst
  exact ⟨fmp, M, _, hyst, hym, z, hz, hzm⟩

end Blanc.Lift.UniswapV4.PoolManager.UnlockForward
