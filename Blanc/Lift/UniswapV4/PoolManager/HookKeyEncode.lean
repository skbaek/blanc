import Blanc.Lift.UniswapV4.PoolManager.SwapHookPacket
import Blanc.Lift.WordBits

/-! # The shared pool-key ABI encoder

Both swap headers and both initialization headers use this key writer.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

def hookKeyOps : List NextOp :=
  [
    .push (List.replicate 20 0xff) (by decide),
    .push [0x80] (by decide),
    .plain (.dup 0),
    .plain (.swap 2),
    .plain (.dup 2),
    .plain (.dup 1),
    .plain .mload,
    .plain .and,
    .plain (.dup 5),
    .plain .mstore,
    .plain (.dup 2),
    .push [0x20] (by decide),
    .plain (.dup 2),
    .plain .add,
    .plain .mload,
    .plain .and,
    .push [0x20] (by decide),
    .plain (.dup 6),
    .plain .add,
    .plain .mstore,
    .push [0xff, 0xff, 0xff] (by decide),
    .push [0x40] (by decide),
    .plain (.dup 2),
    .plain .add,
    .plain .mload,
    .plain .and,
    .push [0x40] (by decide),
    .plain (.dup 6),
    .plain .add,
    .plain .mstore,
    .push [0x60] (by decide),
    .plain (.dup 1),
    .plain .add,
    .plain .mload,
    .push [0x02] (by decide),
    .plain .signextend,
    .push [0x60] (by decide),
    .plain (.dup 6),
    .plain .add,
    .plain .mstore,
    .plain .add,
    .plain .mload,
    .plain .and,
    .plain (.swap 1),
    .plain .add,
    .plain .mstore
  ]

private theorem hookKey_add_nat {p : U256} (hp : p.toNat < 2 ^ 64) {bs : Bytes}
    (hbs : bs.toU256.toNat < 0x400) :
    (p + bs.toU256).toNat = p.toNat + bs.toU256.toNat := by
  rw [WordBits.toNat_add_lt, Nat.mod_eq_of_lt (by omega)]

private theorem hookKey_store {M N O : Memory} {i value : U256} {start : Nat}
    (heq : N.ByteEq (M.write i.toNat value.toBytes)) (haddr : start + 4 ≤ i.toNat)
    (hp : M.AgreeOn 0x120 (start + 4) O) : N.AgreeOn 0x120 (start + 4) O :=
  (Memory.agreeOn_of_byteEq_left heq (Memory.agreeOn_write_of_ge _ _ _ _ _ haddr)).trans hp


/-- The common key encoder preserves the selector bytes and loads the hook
word from the original key. Its observed jump consumes the destination. -/
theorem hookKey_encode {first last : Frame.Run.Node} {key ptr dest : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert first (hookKeyOps.foldr SFunc.next .ret) (some last))
    (hst : first.start.state.stack = key :: (ptr + Bytes.toU256 [0x44]) :: dest :: rest)
    (hkey : key.toNat = 0xa0) (lo : 0x140 ≤ ptr.toNat) (hi : ptr.toNat < 2 ^ 64) :
    last.start.state.stack = rest ∧
      last.start.state.memory.AgreeOn 0x120 (ptr.toNat + 0x24) first.start.state.memory ∧
      last.start.state.memory.wordAt (ptr.toNat + 0xc4) =
        (first.start.state.memory.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)) := by
  let M := first.start.state.memory
  let output : Frame.Run.Node → Prop := fun out =>
    out.start.state.stack = rest ∧ out.start.state.memory.AgreeOn 0x120 (ptr.toNat + 0x24) M ∧
      out.start.state.memory.wordAt (ptr.toNat + 0xc4) =
        (M.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff))
  have hc : first.start.context = first.start.context := rfl
  have hm : first.start.state.memory.ByteEq M := Memory.ByteEq.refl _
  have addr44 : (ptr + Bytes.toU256 [0x44]).toNat = ptr.toNat + 0x44 :=
    hookKey_add_nat hi (by decide)
  have nextHi : (ptr + Bytes.toU256 [0x44]).toNat < 2 ^ 65 := by rw [addr44]; omega
  have addrNext {bs : Bytes} (bound : bs.toU256.toNat < 0x400) :
      (ptr + Bytes.toU256 [0x44] + bs.toU256).toNat = ptr.toNat + 0x44 + bs.toU256.toNat := by
    rw [WordBits.toNat_add_lt, Nat.mod_eq_of_lt (by omega), addr44]
  have keyHook : (key + Bytes.toU256 [0x80]).toNat = 0x120 := by
    rw [WordBits.toNat_add_lt, hkey]
    decide

  have hseg : SpineSeg (fun _ => True) output first (some last) := by
    simp only [hookKeyOps, List.foldr_cons, List.foldr_nil] at hs
    have keep2 : M.AgreeOn 0x120 (ptr.toNat + 0x24) M := fun _ _ _ => rfl
    step_cps_nom_all
    try norm_stack hst
    refine cps_mstore_opaque hs hc hst hm fun nx M3 hs hc hst hm store3 => ?_
    have keep3 : M3.AgreeOn 0x120 (ptr.toNat + 0x24) M := by
      apply hookKey_store store3 _ keep2
      rw [addr44]
      omega
    step_cps_nom_all
    try norm_stack hst
    refine cps_mstore_opaque hs hc hst hm fun nx M4 hs hc hst hm store4 => ?_
    have keep4 : M4.AgreeOn 0x120 (ptr.toNat + 0x24) M := by
      apply hookKey_store store4 _ keep3
      rw [addrNext (bs := [0x20]) (by decide)]
      exact Nat.le_trans (by omega : ptr.toNat + 0x24 ≤ ptr.toNat + 0x44) (Nat.le_add_right _ _)
    step_cps_nom_all
    try norm_stack hst
    refine cps_mstore_opaque hs hc hst hm fun nx M5 hs hc hst hm store5 => ?_
    have keep5 : M5.AgreeOn 0x120 (ptr.toNat + 0x24) M := by
      apply hookKey_store store5 _ keep4
      rw [addrNext (bs := [0x40]) (by decide)]
      exact Nat.le_trans (by omega : ptr.toNat + 0x24 ≤ ptr.toNat + 0x44) (Nat.le_add_right _ _)
    step_cps_nom_all
    try norm_stack hst
    refine cps_mstore_opaque hs hc hst hm fun nx M6 hs hc hst hm store6 => ?_
    have keep6 : M6.AgreeOn 0x120 (ptr.toNat + 0x24) M := by
      apply hookKey_store store6 _ keep5
      rw [addrNext (bs := [0x60]) (by decide)]
      exact Nat.le_trans (by omega : ptr.toNat + 0x24 ≤ ptr.toNat + 0x44) (Nat.le_add_right _ _)
    step_cps_nom_all
    try norm_stack hst
    refine cps_mstore_opaque hs hc hst hm fun nx M7 hs hc hst hm store7 => ?_
    have addrHook : (ptr + Bytes.toU256 [0x44] + Bytes.toU256 [0x80]).toNat =
        ptr.toNat + 0xc4 := addrNext (by decide)
    have keep7 : M7.AgreeOn 0x120 (ptr.toNat + 0x24) M := by
      apply hookKey_store store7 _ keep6
      rw [addrHook]
      omega
    have keyWord : M6.wordAt 0x120 = M.wordAt 0x120 :=
      Memory.wordAt_eq_of_agreeOn (keep6.mono (Nat.le_refl _) (by omega))
    apply cps_ret hs hst hm
    intro out _ _ outStack outMem
    refine ⟨outStack, Memory.agreeOn_of_byteEq_left outMem keep7, ?_⟩
    rw [Memory.wordAt_eq_of_byteEq outMem, Memory.wordAt_eq_of_byteEq store7, ← addrHook,
      Memory.wordAt_write_self, keyHook, keyWord]
  exact hseg.2 last rfl


/-- The key writer keeps the preceding selector and sender stores in the
packet while sourcing the hook word from the input key. -/
theorem hookKey_encode_prepared {first last : Frame.Run.Node} {key ptr dest : U256} {rest : List U256}
    {M : Memory} {sel sender : U256}
    (hs : SFunc.RunSpine cert first (hookKeyOps.foldr SFunc.next .ret) (some last))
    (hst : first.start.state.stack = key :: (ptr + Bytes.toU256 [0x44]) :: dest :: rest)
    (hmem : first.start.state.memory.ByteEq
      ((M.write (ptr + Bytes.toU256 [0x20]).toNat sel.toBytes).write
        (ptr + Bytes.toU256 [0x24]).toNat sender.toBytes))
    (hkey : key.toNat = 0xa0) (lo : 0x140 ≤ ptr.toNat) (hi : ptr.toNat < 2 ^ 64) :
    last.start.state.stack = rest ∧
      (last.start.state.memory.read (ptr.toNat + 0x20) 4).1 = sel.toBytes.take 4 ∧
      last.start.state.memory.wordAt (ptr.toNat + 0xc4) =
        (M.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)) := by
  have addr20 : (ptr + Bytes.toU256 [0x20]).toNat = ptr.toNat + 0x20 :=
    hookKey_add_nat hi (by decide)
  have addr24 : (ptr + Bytes.toU256 [0x24]).toNat = ptr.toNat + 0x24 :=
    hookKey_add_nat hi (by decide)
  let S := M.write (ptr.toNat + 0x20) sel.toBytes
  rw [addr20, addr24] at hmem
  have keepSender : first.start.state.memory.AgreeOn 0x120 (ptr.toNat + 0x24) S :=
    Memory.agreeOn_of_byteEq_left hmem (Memory.agreeOn_write_of_ge _ _ _ _ _ (Nat.le_refl _))
  have keepKey : first.start.state.memory.AgreeOn 0x120 0x140 M :=
    (keepSender.mono (Nat.le_refl _) (by omega)).trans
      (Memory.agreeOn_write_of_ge _ _ _ _ _ (by omega))
  obtain ⟨stack, keep, hook⟩ := hookKey_encode hs hst hkey lo hi
  have selectorKeep : last.start.state.memory.AgreeOn (ptr.toNat + 0x20) (ptr.toNat + 0x20 + 4) S :=
    (keep.trans keepSender).mono (by omega) (by omega)
  refine ⟨stack, (Memory.read_eq_of_agreeOn selectorKeep).trans (hookSelector_write _ _ _), ?_⟩
  rw [hook, Memory.wordAt_eq_of_agreeOn keepKey]

end Blanc.Lift.UniswapV4.PoolManager
