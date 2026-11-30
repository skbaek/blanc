import Blanc.Lift.SpineStraight
import Blanc.Lift.UniswapV4.PoolManager.HookKeyEncode
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRuns

/-! # Key encoding before the liquidity callbacks -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def beforeLiquidityKeySetup : List NextOp :=
  [.plain (.swap 0), .push [0x36, 0x4f] (by decide), .plain (.swap 5),
   .plain (.swap 3), .push [0x37, 0x48] (by decide), .push [0x01, 0x60] (by decide),
   .plain (.swap 4), .push (List.replicate 20 0xff) (by decide), .push [0x37, 0x77] (by decide),
   .plain (.swap 4), .plain .and, .plain (.dup 5), .plain .mstore, .push [0x20] (by decide),
   .plain (.dup 5), .plain .add, .plain (.swap 0)]

private def beforeLiquidityKeyRun : SFunc :=
  .dest (beforeLiquidityKeySetup.foldr SFunc.next (hookKeyOps.foldr SFunc.next .ret))

private theorem beforeLiquidityKey_callee {first final : Frame.Run.Node}
    (body : SFunc.RunSpine cert first t_36cb_c171 (some final)) :
    ∃ inner ∈ Frame.Run.spine first.run,
      SFunc.RunSpine cert first beforeLiquidityKeyRun (some inner) ∧
      SFunc.RunSpine cert inner t_3748_c200 (some final) := by
  change SFunc.RunSpine cert first (.dest
    ((beforeLiquidityKeySetup ++ hookKeyOps).foldr SFunc.next (.jump 200))) (some final) at body
  cases body with
  | dest decoded enter burn run =>
    obtain ⟨call, trace, continuation⟩ := run.splitNexts
    cases continuation with
    | jump dest found op next popped copied =>
      rw [show cert.prog[200]? = some t_3748_c200 from rfl, Option.some.injEq] at found
      subst found
      have setup := trace.toRunSpine (SFunc.RunSpine.ret (c := cert) dest op next popped)
      rw [List.foldr_append] at setup
      exact ⟨_, spine_mem_spine_trans (hookPacketNext_mem enter)
        (spine_mem_spine_trans trace.end_mem (hookPacketNext_mem next)),
        .dest decoded enter burn setup, copied⟩

private theorem beforeLiquidityKey_effect {first inner : Frame.Run.Node}
    {ptr caller key params off len ret sel : U256} {rest : List U256} {M : Memory}
    (hs : SFunc.RunSpine cert first beforeLiquidityKeyRun (some inner))
    (hst : first.start.state.stack = (ptr + Bytes.toU256 [0x24]) :: caller :: key :: params :: off :: len :: ret :: rest)
    (hm : first.start.state.memory.ByteEq (M.write (ptr + Bytes.toU256 [0x20]).toNat sel.toBytes))
    (keyNat : key.toNat = 0xa0) (lo : 0x140 ≤ ptr.toNat) (hi : ptr.toNat < 2 ^ 64) :
    inner.start.state.stack = params :: Bytes.toU256 [0x37, 0x77] :: (ptr + Bytes.toU256 [0x24]) ::
      Bytes.toU256 [0x01, 0x60] :: len :: off :: Bytes.toU256 [0x36, 0x4f] :: ret :: rest ∧
    (inner.start.state.memory.read (ptr.toNat + 0x20) 4).1 = sel.toBytes.take 4 ∧
    inner.start.state.memory.wordAt (ptr.toNat + 0xc4) =
      (M.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)) := by
  let Q : Frame.Run.Node → Prop := fun out =>
    out.start.state.stack = params :: Bytes.toU256 [0x37, 0x77] :: (ptr + Bytes.toU256 [0x24]) ::
      Bytes.toU256 [0x01, 0x60] :: len :: off :: Bytes.toU256 [0x36, 0x4f] :: ret :: rest ∧
    (out.start.state.memory.read (ptr.toNat + 0x20) 4).1 = sel.toBytes.take 4 ∧
    out.start.state.memory.wordAt (ptr.toNat + 0xc4) =
      (M.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff))
  have hc : first.start.context = first.start.context := rfl
  have proof : SpineSeg (fun _ => True) Q first (some inner) := by
    simp only [beforeLiquidityKeyRun, beforeLiquidityKeySetup, List.foldr_cons, List.foldr_nil] at hs
    step_cps_nom_all
    try norm_stack hst
    apply cps_mstore hs hc hst hm
    intro nx hs hc hst hm
    iterate 4 step_cps
    try norm_stack hst
    rw [WordBits.U256.add_assoc,
      show Bytes.toU256 [0x24] + Bytes.toU256 [0x20] = Bytes.toU256 [0x44] from rfl] at hst
    obtain ⟨stack, selector, word⟩ := hookKey_encode_prepared hs hst hm keyNat lo hi
    exact SpineSeg.of_noSStore (fun _ _ _ => trivial) (by
      intro out h
      cases Option.some.inj h
      exact ⟨stack, selector, word⟩)
  exact proof.2 inner rfl

/-- The actual key writer hands the two selector fields to the argument encoder. -/
theorem beforeLiquidityKey_from_encoder {first final : Frame.Run.Node}
    {ptr caller key params off len ret sel : U256} {rest : List U256} {M : Memory}
    (body : SFunc.RunSpine cert first t_36cb_c171 (some final))
    (stack : first.start.state.stack = (ptr + Bytes.toU256 [0x24]) :: caller :: key :: params :: off :: len :: ret :: rest)
    (mem : first.start.state.memory.ByteEq (M.write (ptr + Bytes.toU256 [0x20]).toNat sel.toBytes))
    (keyNat : key.toNat = 0xa0) (lo : 0x140 ≤ ptr.toNat) (hi : ptr.toNat < 2 ^ 64) :
    ∃ inner ∈ Frame.Run.spine first.run,
      SFunc.RunSpine cert inner t_3748_c200 (some final) ∧
      inner.start.state.stack = params :: Bytes.toU256 [0x37, 0x77] :: (ptr + Bytes.toU256 [0x24]) ::
        Bytes.toU256 [0x01, 0x60] :: len :: off :: Bytes.toU256 [0x36, 0x4f] :: ret :: rest ∧
      (inner.start.state.memory.read (ptr.toNat + 0x20) 4).1 = sel.toBytes.take 4 ∧
      inner.start.state.memory.wordAt (ptr.toNat + 0xc4) =
        (M.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)) := by
  obtain ⟨inner, onSpine, header, encoder⟩ := beforeLiquidityKey_callee body
  exact ⟨inner, onSpine, encoder, beforeLiquidityKey_effect header stack mem keyNat lo hi⟩

end Blanc.Lift.UniswapV4.PoolManager
