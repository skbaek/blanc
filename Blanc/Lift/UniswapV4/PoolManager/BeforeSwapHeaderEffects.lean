import Blanc.Lift.UniswapV4.PoolManager.BeforeSwapHeader
import Blanc.Lift.UniswapV4.PoolManager.SwapHookPacket

/-! # BeforeSwap header memory effects -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private theorem packetHeader_add_nat {p : U256} (hp : p.toNat < 2 ^ 64) {bs : Bytes}
    (hbs : bs.toU256.toNat < 0x400) :
    (p + bs.toU256).toNat = p.toNat + bs.toU256.toNat := by
  rw [WordBits.toNat_add_lt, Nat.mod_eq_of_lt (by omega)]

private theorem packetHeader_store {M N O : Memory} {i value : U256} {start : Nat}
    (heq : N.ByteEq (M.write i.toNat value.toBytes)) (haddr : start + 4 ≤ i.toNat)
    (hp : M.AgreeOn 0x120 (start + 4) O) : N.AgreeOn 0x120 (start + 4) O :=
  (Memory.agreeOn_of_byteEq_left heq (Memory.agreeOn_write_of_ge _ _ _ _ _ haddr)).trans hp

/-- The beforeSwap header writes its selector and copies the masked hook address
from the original pool key. The parameter encoder receives the old free
pointer in both packet-pointer slots. -/
theorem beforeSwap_header_effect {start paramsNode : Frame.Run.Node}
    {off len params hook key : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert start (.dest ((beforeSwapHeaderPath.map Prod.snd).foldr SFunc.next .ret))
      (some paramsNode))
    (hst : start.start.state.stack = off :: len :: params :: hook :: key :: rest)
    (hkey : key.toNat = 0xa0)
    (lo : 0x140 ≤ (start.start.state.memory.wordAt 64).toNat)
    (hi : (start.start.state.memory.wordAt 64).toNat < 2 ^ 64) :
    let M := start.start.state.memory
    let ptr := M.wordAt 64
    paramsNode.start.state.stack =
        params :: Bytes.toU256 [0x3c, 0x4c] :: len :: off :: Bytes.toU256 [0x38, 0xef] ::
          ptr :: Bytes.toU256 [0x3c, 0x60] :: ptr :: Bytes.toU256 [0x3c, 0x66] :: hook :: key :: rest ∧
      (paramsNode.start.state.memory.read (ptr.toNat + 0x20) 4).1 = [0x57, 0x5e, 0x24, 0xb4] ∧
      paramsNode.start.state.memory.wordAt (ptr.toNat + 0xc4) =
        (M.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)) := by
  let M := start.start.state.memory
  let ptr := M.wordAt 64
  change 0x140 ≤ ptr.toNat at lo
  change ptr.toNat < 2 ^ 64 at hi
  let output : Frame.Run.Node → Prop := fun out =>
    out.start.state.stack =
        params :: Bytes.toU256 [0x3c, 0x4c] :: len :: off :: Bytes.toU256 [0x38, 0xef] ::
          ptr :: Bytes.toU256 [0x3c, 0x60] :: ptr :: Bytes.toU256 [0x3c, 0x66] :: hook :: key :: rest ∧
      (out.start.state.memory.read (ptr.toNat + 0x20) 4).1 = [0x57, 0x5e, 0x24, 0xb4] ∧
      out.start.state.memory.wordAt (ptr.toNat + 0xc4) =
        (M.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff))
  change output paramsNode
  have hc : start.start.context = start.start.context := rfl
  have hm : start.start.state.memory.ByteEq M := Memory.ByteEq.refl _
  have addr20 : (ptr + Bytes.toU256 [0x20]).toNat = ptr.toNat + 0x20 :=
    packetHeader_add_nat hi (by decide)
  have addr24 : (ptr + Bytes.toU256 [0x24]).toNat = ptr.toNat + 0x24 :=
    packetHeader_add_nat hi (by decide)
  have addr44 : (ptr + Bytes.toU256 [0x44]).toNat = ptr.toNat + 0x44 :=
    packetHeader_add_nat hi (by decide)
  have nextHi : (ptr + Bytes.toU256 [0x44]).toNat < 2 ^ 65 := by rw [addr44]; omega
  have addrNext {bs : Bytes} (bound : bs.toU256.toNat < 0x400) :
      (ptr + Bytes.toU256 [0x44] + bs.toU256).toNat = ptr.toNat + 0x44 + bs.toU256.toNat := by
    rw [WordBits.toNat_add_lt, Nat.mod_eq_of_lt (by omega), addr44]
  have keyHook : (key + Bytes.toU256 [0x80]).toNat = 0x120 := by
    rw [WordBits.toNat_add_lt, hkey]
    decide
  have hseg : SpineSeg (fun _ => True) output start (some paramsNode) := by
    simp only [beforeSwapHeaderPath, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hs
    step_cps_nom_all
    try norm_stack hst
    rw [show M.wordAt (Bytes.toU256 [0x40]).toNat = ptr from rfl] at hst
    refine cps_mstore_opaque hs hc hst hm fun nx M1 hs hc hst hm store1 => ?_
    have firstSelector : (M1.read (ptr.toNat + 0x20) 4).1 = [0x57, 0x5e, 0x24, 0xb4] := by
      rw [Memory.read_eq_of_byteEq store1, ← addr20]
      exact (hookSelector_write _ _ _).trans (by decide)
    have firstKey : M1.AgreeOn 0x120 0x140 M := by
      apply Memory.agreeOn_of_byteEq_left store1
      apply Memory.agreeOn_write_of_ge
      rw [addr20]
      omega
    step_cps_nom_all
    try norm_stack hst
    refine cps_mstore_opaque hs hc hst hm fun nx M2 hs hc hst hm store2 => ?_
    have keep2 : M2.AgreeOn 0x120 (ptr.toNat + 0x24) M1 := by
      apply Memory.agreeOn_of_byteEq_left store2
      apply Memory.agreeOn_write_of_ge
      exact Nat.le_of_eq addr24.symm
    step_cps_nom_all
    try norm_stack hst
    refine cps_mstore_opaque hs hc hst hm fun nx M3 hs hc hst hm store3 => ?_
    have keep3 : M3.AgreeOn 0x120 (ptr.toNat + 0x24) M1 := by
      apply packetHeader_store store3 _ keep2
      rw [addr44]
      omega
    step_cps_nom_all
    try norm_stack hst
    refine cps_mstore_opaque hs hc hst hm fun nx M4 hs hc hst hm store4 => ?_
    have keep4 : M4.AgreeOn 0x120 (ptr.toNat + 0x24) M1 := by
      apply packetHeader_store store4 _ keep3
      rw [addrNext (bs := [0x20]) (by decide)]
      exact Nat.le_trans (by omega : ptr.toNat + 0x24 ≤ ptr.toNat + 0x44) (Nat.le_add_right _ _)
    step_cps_nom_all
    try norm_stack hst
    refine cps_mstore_opaque hs hc hst hm fun nx M5 hs hc hst hm store5 => ?_
    have keep5 : M5.AgreeOn 0x120 (ptr.toNat + 0x24) M1 := by
      apply packetHeader_store store5 _ keep4
      rw [addrNext (bs := [0x40]) (by decide)]
      exact Nat.le_trans (by omega : ptr.toNat + 0x24 ≤ ptr.toNat + 0x44) (Nat.le_add_right _ _)
    step_cps_nom_all
    try norm_stack hst
    refine cps_mstore_opaque hs hc hst hm fun nx M6 hs hc hst hm store6 => ?_
    have keep6 : M6.AgreeOn 0x120 (ptr.toNat + 0x24) M1 := by
      apply packetHeader_store store6 _ keep5
      rw [addrNext (bs := [0x60]) (by decide)]
      exact Nat.le_trans (by omega : ptr.toNat + 0x24 ≤ ptr.toNat + 0x44) (Nat.le_add_right _ _)
    step_cps_nom_all
    try norm_stack hst
    refine cps_mstore_opaque hs hc hst hm fun nx M7 hs hc hst hm store7 => ?_
    have addrHook : (ptr + Bytes.toU256 [0x44] + Bytes.toU256 [0x80]).toNat =
        ptr.toNat + 0xc4 := addrNext (by decide)
    have keep7 : M7.AgreeOn 0x120 (ptr.toNat + 0x24) M1 := by
      apply packetHeader_store store7 _ keep6
      rw [addrHook]
      omega
    have keyWord : M6.wordAt 0x120 = M.wordAt 0x120 :=
      Memory.wordAt_eq_of_agreeOn ((keep6.mono (Nat.le_refl _) (by omega)).trans firstKey)
    apply cps_ret hs hst hm
    intro out _ _ outStack outMem
    refine ⟨outStack, ?_, ?_⟩
    · rw [Memory.read_eq_of_byteEq outMem]
      have agreeSelector : M7.AgreeOn (ptr.toNat + 0x20) (ptr.toNat + 0x20 + 4) M1 :=
        keep7.mono (by omega) (Nat.le_refl _)
      exact (Memory.read_eq_of_agreeOn agreeSelector).trans firstSelector
    · rw [Memory.wordAt_eq_of_byteEq outMem, Memory.wordAt_eq_of_byteEq store7, ← addrHook,
        Memory.wordAt_write_self, keyHook, keyWord]
  exact hseg.2 paramsNode rfl

end Blanc.Lift.UniswapV4.PoolManager
