import Blanc.Lift.GasWalkReply
import Blanc.Lift.Usdc.Proxy.GasRoute

/-! # Returning the implementation's word through the USDC proxy -/

namespace Blanc.Lift.Usdc.Proxy.Payment

open Jaune Blanc.Lift

variable {ctx : CallContext} {W : World}

theorem requestMem_size (ctx : CallContext) : (requestMem ctx).size = 96 :=
  size_write_of_inside (n := 96) (by decide +kernel) (by decide) _ _
    (by rw [sliceD_length]; decide)

theorem requestMem_bytes (h : ctx.calldata.length = 68) :
    Array.sliceD (requestMem ctx).data 0 68 0 = ctx.calldata := by
  rw [← read_fst, requestMem, ← h, bytes_window_all, Memory.read_write_exact]

/-- The success flag bypasses the revert path. The second RETURNDATASIZE still
sees the word that was copied, and RETURN reads that very word. -/
theorem proxyReturn {s : Frame.State} {G : Nat} {S : List U256} {m : Memory} {output : Bytes}
    (hc : ctx.code = code) (h : Sh W s (1 :: S) m G 0) (size : m.size = 96)
    (room : S.length + 4 < 1024) (reply : s.machine.returnData = output)
    (len : output.length = 32) (hg : 44 ≤ G) :
    Reach ⟨0x691, ctx, s⟩ fun q => ∃ out,
      Nonempty (Frame.Run q (.exit (.ok (.finished output out)))) ∧
      out.world = W ∧ out.machine.gasLeft = G - 44 := by
  refine h.returndatasize hc (pc := 0x691) (by decide +kernel) (by omega)
    (by simp only [List.length_cons]; omega) 2 rfl fun _ h r1 => ?_
  rw [reply, len] at h
  refine h.pushR hc [0] (by decide) (pc := 0x692) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons]; omega) 0 5 (by decide) rfl fun _ h r2 => ?_
  refine h.dupR hc 0 (v := 0) rfl (pc := 0x694) (by decide +kernel) (by omega)
    (by simp only [List.length_cons]; omega) 8 rfl fun _ h r3 => ?_
  refine h.returndatacopyR (dec_plain hc (pc := 0x695) (by decide +kernel))
    (r3.trans (r2.trans (r1.trans reply))) (by rw [len]; decide) (charge := 6) (c' := 14)
    (by rw [size]; decide) (by omega) rfl fun _ h copy => ?_
  have whole : output.sliceD 0 32 0 = output := by rw [← len, bytes_window_all]
  change Sh W _ (1 :: S) (m.write 0 (output.sliceD 0 32 0)) G 14 at h
  rw [whole] at h
  refine h.dupR hc 0 (v := 1) rfl (pc := 0x696) (by decide +kernel) (by omega)
    (by simp only [List.length_cons]; omega) 17 rfl fun _ h r4 => ?_
  refine h.pushR hc [0] (by decide) (pc := 0x697) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons]; omega) 0 20 (by decide) rfl fun _ h r5 => ?_
  refine h.dupR hc 1 (v := 1) rfl (pc := 0x699) (by decide +kernel) (by omega)
    (by simp only [List.length_cons]; omega) 23 rfl fun _ h r6 => ?_
  refine h.binR hc (op := .eq) rfl (pc := 0x69a) (by decide +kernel) (by omega)
    (by simp only [List.length_cons]; omega) 0 (by decide) 26 rfl fun _ h r7 => ?_
  refine h.pushR hc [6, 0xa3] (by decide) (pc := 0x69b) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons]; omega) 0x6a3 29 (by decide) rfl fun _ h r8 => ?_
  refine h.jumpi_fallR hc (pc := 0x69e) (by decide +kernel) (by omega) 39 rfl fun _ h r9 => ?_
  refine h.returndatasize hc (pc := 0x69f) (by decide +kernel) (by omega)
    (by simp only [List.length_cons]; omega) 41 rfl fun _ h _ => ?_
  rw [r9, r8, r7, r6, r5, r4, copy, len] at h
  refine h.push hc [0] (by decide) (pc := 0x6a0) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons]; omega) 0 44 (by decide) rfl fun _ h => Reach.here ?_
  have paid : (m.write 0 output).size = 96 :=
    size_write_of_inside size (by decide) 0 output (by rw [len]; decide)
  have decoded : HaltOp.At ctx.code 0x6a2 .return_ := by
    rw [HaltOp.At, hc]
    exact getOp_of_haltAt (by decide +kernel)
  exact h.returnBytes decoded (by rw [paid]; decide) (by
    change ((m.write 0 output).read 0 32).1 = output
    rw [← len, Memory.read_write_exact])

end Blanc.Lift.Usdc.Proxy.Payment
