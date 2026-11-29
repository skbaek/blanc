import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers
import Blanc.Lift.SpineJumpIn
import Blanc.Lift.UniswapV4.PoolManager.Check

/-! # A local bytes-encoder return on any enclosing frame outcome -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def c44Visit (pc : Nat) (_ : List AVal) : Bool :=
  pc != 0x38ef

private theorem c44Closure :
    ScanClosed cert (fun pc a => c44Visit pc a = true) [44] :=
  scanClosedOnB_spec (by decide +kernel)

private theorem c44Entry :
    cert.entries[44]? = some ⟨0x306c, [.unk, .unk, .unk, .ret], 1⟩ := rfl

private theorem c44Tree : cert.prog[44]? = some t_306c_c44 := rfl

/-- If an execution of the bytes encoder reaches the packet finalizer, the
encoder has a local return. The actual return preserves the memory prefix
before the output, even when the enclosing frame faults later. -/
theorem bytesEncoder_returnAtFinalizer {encoder finalizer : Frame.Run.Node}
    (hcode : encoder.start.context.code = code) (hpc : encoder.start.pc = 0x306c)
    (hfinalizer : finalizer ∈ Frame.Run.spine encoder.run) (hfinPc : finalizer.start.pc = 0x38ef)
    {off len destination ret : U256} {rest : List U256}
    (stack : encoder.start.state.stack = off :: len :: destination :: ret :: rest)
    (retPc : ret.toNat = 0x38ef) (destinationBound : destination.toNat < 2 ^ 100)
    (lengthBound : len.toNat < 2 ^ 100) :
    ∃ returned ∈ Frame.Run.spine encoder.run, returned.start.pc = 0x38ef ∧
      finalizer ∈ Frame.Run.spine returned.run ∧
      ∃ endPtr : U256, returned.start.state.stack = endPtr :: rest ∧
        destination.toNat ≤ endPtr.toNat ∧ endPtr.toNat ≤ destination.toNat + len.toNat + 0x40 ∧
        returned.start.state.memory.AgreeOn 0 destination.toNat encoder.start.state.memory := by
  have checked := Cert.checked_of_check cert_check
  have node := checked 44 _ _ c44Entry c44Tree
  have scan := c44Closure 44 (List.mem_singleton_self _) _ _ c44Entry c44Tree
  rw [← hpc] at node scan
  have matched : FrameMatches ret [.unk, .unk, .unk, .ret] [off, len, destination, ret] :=
    .cons trivial (.cons trivial (.cons trivial (.cons rfl .nil)))
  have outside : ¬ NodeInM (fun (_ : Unit) pc a => c44Visit pc a = true) (fun _ => ()) (fun _ => True)
      finalizer := by
    rintro ⟨a, _, _, _, h, _, _, _⟩
    rw [hfinPc] at h
    simp only [c44Visit, bne_self_eq_false, Bool.false_eq_true] at h
  rcases prefix_scan_mode_withReturn (c := cert) (M := Unit)
      (Q := fun _ pc a => c44Visit pc a = true) (μ := fun _ => ()) (R := fun _ => True)
      (K := fun _ => [44]) checked (fun _ => c44Closure) (fun _ _ _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk => hk)
      _ encoder (Nat.lt_succ_self _) hcode 1 [.unk, .unk, .unk, .ret] t_306c_c44
      ret [off, len, destination, ret] rest node stack matched (fun _ => trivial) scan with
    covered | ⟨_, returned, mem, pc, _, localRun, covered⟩
  · exact absurd (covered finalizer hfinalizer) outside
  · have reaches := (covered finalizer hfinalizer).resolve_left outside
    have post := (c44_prefix_spec (P := fun _ => True) localRun rfl stack
      (Memory.ByteEq.refl _) destinationBound lengthBound).2 returned rfl
    exact ⟨returned, mem, pc.trans retPc, reaches, post⟩

end Blanc.Lift.UniswapV4.PoolManager
