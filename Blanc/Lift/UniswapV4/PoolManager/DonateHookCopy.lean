import Blanc.Lift.SpineStraight
import Blanc.Lift.UniswapV4.PoolManager.DonateHookKey
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRead

/-! # The donate packet's dynamic calldata copy -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def donateCopySetup : List NextOp :=
  [.push [0xc0] (by decide), .plain (.dup 3), .plain .add, .plain .mstore,
   .push [0xe0] (by decide), .plain (.dup 2), .plain .add, .plain .mstore,
   .plain (.dup 1), .push [0x01, 0x00] (by decide), .plain (.dup 2), .plain .add, .plain .mstore,
   .plain .add, .plain (.swap 1), .push [0x30, 0x6c] (by decide)]

private def donateCopyRun : SFunc :=
  .dest (donateCopySetup.foldr SFunc.next .ret)

private theorem donateCopy_callee {first back : Frame.Run.Node}
    (body : SFunc.RunSpine cert first t_3637_c194 (some back)) :
    ∃ copy ∈ Frame.Run.spine first.run,
      SFunc.RunSpine cert first donateCopyRun (some copy) ∧
      SFunc.RunSpine cert copy t_306c_c44 (some back) := by
  change SFunc.RunSpine cert first (.dest (donateCopySetup.foldr SFunc.next (.jump 44))) (some back) at body
  cases body with
  | dest decoded enter burn run =>
    obtain ⟨jump, trace, tail⟩ := run.splitNexts
    cases tail with
    | jump dest found op next popped copied =>
      rw [show cert.prog[44]? = some t_306c_c44 from rfl, Option.some.injEq] at found
      subst found
      exact ⟨_, spine_mem_spine_trans (hookPacketNext_mem enter)
        (spine_mem_spine_trans trace.end_mem (hookPacketNext_mem next)),
        .dest decoded enter burn (trace.toRunSpine (.ret dest op next popped)), copied⟩

private theorem donateCopy_prepare {first copy : Frame.Run.Node} {a0 a1 dst rel len off ret : U256}
    {rest : List U256}
    (hs : SFunc.RunSpine cert first donateCopyRun (some copy))
    (hst : first.start.state.stack = a0 :: a1 :: dst :: rel :: len :: off :: ret :: rest) :
    copy.start.state.stack = off :: len :: (dst + rel) :: ret :: rest ∧
      copy.start.state.memory.ByteEq (((first.start.state.memory.write
        (dst + Bytes.toU256 [0xc0]).toNat a0.toBytes).write
        (dst + Bytes.toU256 [0xe0]).toNat a1.toBytes).write
        (dst + Bytes.toU256 [0x01, 0x00]).toNat rel.toBytes) := by
  let Q : Frame.Run.Node → Prop := fun node =>
    node.start.state.stack = off :: len :: (dst + rel) :: ret :: rest ∧
    node.start.state.memory.ByteEq (((first.start.state.memory.write
      (dst + Bytes.toU256 [0xc0]).toNat a0.toBytes).write
      (dst + Bytes.toU256 [0xe0]).toNat a1.toBytes).write
      (dst + Bytes.toU256 [0x01, 0x00]).toNat rel.toBytes)
  have hc : first.start.context = first.start.context := rfl
  have hm := Memory.ByteEq.refl first.start.state.memory
  have proof : SpineSeg (fun _ => True) Q first (some copy) := by
    simp only [donateCopyRun, donateCopySetup, List.foldr_cons, List.foldr_nil] at hs
    step_cps_all
    apply cps_ret hs hst hm
    intro _ _ _ stack memory
    exact ⟨stack, memory⟩
  exact proof.2 copy rfl

private theorem donateCopy_return {back final : Frame.Run.Node} {last ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert back t_364f_c137 (some final))
    (hst : back.start.state.stack = last :: ret :: rest) :
    final.start.state.stack = last :: rest ∧ final.start.state.memory.ByteEq back.start.state.memory := by
  have hc : back.start.context = back.start.context := rfl
  have hm := Memory.ByteEq.refl back.start.state.memory
  have proof : SpineSeg (fun _ => True) (fun finish =>
      finish.start.state.stack = last :: rest ∧ finish.start.state.memory.ByteEq back.start.state.memory)
      back (some final) := by
    dsimp only [t_364f_c137] at hs
    step_cps_all
    apply cps_ret hs hst hm
    intro _ _ _ stack memory
    exact ⟨stack, memory⟩
  exact proof.2 final rfl

/-- The actual copy preserves the selector and key prefix of the donate
packet and constructs a bounded end pointer. -/
theorem donateCopy_of_run {first back final : Frame.Run.Node} {a0 a1 ptr len off ret : U256}
    {rest : List U256}
    (copyBody : SFunc.RunSpine cert first t_3637_c194 (some back))
    (returnBody : SFunc.RunSpine cert back t_364f_c137 (some final))
    (stack : first.start.state.stack = a0 :: a1 :: (ptr + Bytes.toU256 [0x24]) :: Bytes.toU256 [0x01, 0x20] ::
      len :: off :: Bytes.toU256 [0x36, 0x4f] :: ret :: rest)
    (hi : ptr.toNat < 2 ^ 64)
    (hpot : ∀ z ∈ Frame.Run.spine first.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63) :
    ∃ last, final.start.state.stack = last :: rest ∧
      ptr.toNat + 0x144 ≤ last.toNat ∧ last.toNat < 2 ^ 101 + 64 ∧
      final.start.state.memory.AgreeOn (ptr.toNat + 32) (ptr.toNat + 0xe4) first.start.state.memory := by
  obtain ⟨copy, onSpine, prelude, run⟩ := donateCopy_callee copyBody
  obtain ⟨args, bytes⟩ := donateCopy_prepare prelude stack
  obtain ⟨smallDst, smallLen⟩ := c44_bounds_lt_100 run args
    (fun z hz => hpot z (spine_mem_spine_trans onSpine hz))
  obtain ⟨last, lastStack, lastLo, lastHi, keeps⟩ :=
    (c44_prefix_spec (P := fun _ => True) run rfl args (Memory.ByteEq.refl _) smallDst smallLen).2 back rfl
  obtain ⟨result, preserved⟩ := donateCopy_return returnBody lastStack
  let dst := ptr + Bytes.toU256 [0x24]
  have dnat : dst.toNat = ptr.toNat + 0x24 := by
    unfold dst
    rw [WordBits.toNat_add_lt, show (Bytes.toU256 [0x24]).toNat = 0x24 by decide,
      Nat.mod_eq_of_lt (by omega)]
  have addr (raw : Bytes) (small : raw.toU256.toNat < 0x200) :
      (dst + raw.toU256).toNat = dst.toNat + raw.toU256.toNat := by
    rw [WordBits.toNat_add_lt, Nat.mod_eq_of_lt (by omega)]
  have copyNat : (dst + Bytes.toU256 [0x01, 0x20]).toNat = ptr.toNat + 0x144 := by
    rw [addr _ (by decide), dnat]
    rfl
  change (dst + Bytes.toU256 [0x01, 0x20]).toNat ≤ last.toNat at lastLo
  rw [copyNat] at lastLo
  have keepWrites : copy.start.state.memory.AgreeOn (ptr.toNat + 32) (ptr.toNat + 0xe4)
      first.start.state.memory := by
    apply Memory.agreeOn_of_byteEq_left bytes
    apply Memory.AgreeOn.trans (Memory.agreeOn_write_of_ge _ _ _ _ _ ?_)
    · apply Memory.AgreeOn.trans (Memory.agreeOn_write_of_ge _ _ _ _ _ ?_)
      · apply Memory.agreeOn_write_of_ge
        change ptr.toNat + 0xe4 ≤ (dst + Bytes.toU256 [0xc0]).toNat
        rw [addr _ (by decide), dnat]
        rfl
      · change ptr.toNat + 0xe4 ≤ (dst + Bytes.toU256 [0xe0]).toNat
        rw [addr _ (by decide), dnat, show (Bytes.toU256 [0xe0]).toNat = 0xe0 by decide]
        omega
    · change ptr.toNat + 0xe4 ≤ (dst + Bytes.toU256 [0x01, 0x00]).toNat
      rw [addr _ (by decide), dnat, show (Bytes.toU256 [0x01, 0x00]).toNat = 0x100 by decide]
      omega
  refine ⟨last, result, ?_, by omega, Memory.agreeOn_of_byteEq_left preserved
    ((keeps.mono (Nat.zero_le _) (by change _ ≤ (dst + Bytes.toU256 [0x01, 0x20]).toNat; rw [copyNat]; omega)).trans
      keepWrites)⟩
  exact lastLo

end Blanc.Lift.UniswapV4.PoolManager
