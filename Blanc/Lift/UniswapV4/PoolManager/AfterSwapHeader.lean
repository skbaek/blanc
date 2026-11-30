import Blanc.Lift.UniswapV4.PoolManager.HookKeyEncode
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRuns
import Blanc.Lift.UniswapV4.PoolManager.HookOriginIn

/-! # Selector and key words of the afterSwap packet -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def afterSwapHeaderSetup : List (Nat × NextOp) :=
  [
    (0x3e41, .push [0x3e, 0xfc] (by decide)),
    (0x3e44, .push [0x3f, 0x08] (by decide)),
    (0x3e47, .plain (.swap 4)),
    (0x3e48, .push [0x38, 0xef] (by decide)),
    (0x3e4b, .push [0x18, 0xed] (by decide)),
    (0x3e4e, .plain (.swap 5)),
    (0x3e4f, .push [0x3f, 0x0e] (by decide)),
    (0x3e52, .plain (.swap 9)),
    (0x3e53, .plain (.swap 8)),
    (0x3e54, .plain (.swap 5)),
    (0x3e55, .push [0x3e, 0xe1] (by decide)),
    (0x3e58, .push [0x3c, 0x16] (by decide)),
    (0x3e5b, .plain (.swap 6)),
    (0x3e5c, .push [0x40] (by decide)),
    (0x3e5e, .plain .mload),
    (0x3e5f, .plain (.swap 7)),
    (0x3e60, .plain (.dup 8)),
    (0x3e61, .plain (.swap 6)),
    (0x3e62, .push ([0xb4, 0x7b, 0x2f, 0xb1] ++ List.replicate 28 0) (by decide)),
    (0x3e83, .push [0x20] (by decide)),
    (0x3e85, .plain (.dup 9)),
    (0x3e86, .plain .add),
    (0x3e87, .plain .mstore),
    (0x3e88, .plain .caller),
    (0x3e89, .push [0x24] (by decide)),
    (0x3e8b, .plain (.dup 9)),
    (0x3e8c, .plain .add),
    (0x3e8d, .plain .mstore),
    (0x3e8e, .push [0x44] (by decide)),
    (0x3e90, .plain (.dup 8)),
    (0x3e91, .plain .add),
    (0x3e92, .plain (.swap 0))
  ]

private def afterSwapHeaderKey : List (Nat × NextOp) :=
  [
    (0x3e93, .push (List.replicate 20 0xff) (by decide)),
    (0x3ea8, .push [0x80] (by decide)),
    (0x3eaa, .plain (.dup 0)),
    (0x3eab, .plain (.swap 2)),
    (0x3eac, .plain (.dup 2)),
    (0x3ead, .plain (.dup 1)),
    (0x3eae, .plain .mload),
    (0x3eaf, .plain .and),
    (0x3eb0, .plain (.dup 5)),
    (0x3eb1, .plain .mstore),
    (0x3eb2, .plain (.dup 2)),
    (0x3eb3, .push [0x20] (by decide)),
    (0x3eb5, .plain (.dup 2)),
    (0x3eb6, .plain .add),
    (0x3eb7, .plain .mload),
    (0x3eb8, .plain .and),
    (0x3eb9, .push [0x20] (by decide)),
    (0x3ebb, .plain (.dup 6)),
    (0x3ebc, .plain .add),
    (0x3ebd, .plain .mstore),
    (0x3ebe, .push [0xff, 0xff, 0xff] (by decide)),
    (0x3ec2, .push [0x40] (by decide)),
    (0x3ec4, .plain (.dup 2)),
    (0x3ec5, .plain .add),
    (0x3ec6, .plain .mload),
    (0x3ec7, .plain .and),
    (0x3ec8, .push [0x40] (by decide)),
    (0x3eca, .plain (.dup 6)),
    (0x3ecb, .plain .add),
    (0x3ecc, .plain .mstore),
    (0x3ecd, .push [0x60] (by decide)),
    (0x3ecf, .plain (.dup 1)),
    (0x3ed0, .plain .add),
    (0x3ed1, .plain .mload),
    (0x3ed2, .push [0x02] (by decide)),
    (0x3ed4, .plain .signextend),
    (0x3ed5, .push [0x60] (by decide)),
    (0x3ed7, .plain (.dup 6)),
    (0x3ed8, .plain .add),
    (0x3ed9, .plain .mstore),
    (0x3eda, .plain .add),
    (0x3edb, .plain .mload),
    (0x3edc, .plain .and),
    (0x3edd, .plain (.swap 1)),
    (0x3ede, .plain .add),
    (0x3edf, .plain .mstore)
  ]

private def afterSwapHeaderPath : List (Nat × NextOp) := afterSwapHeaderSetup ++ afterSwapHeaderKey

private def afterSwapHeaderTable : List (Nat × Nat) :=
  (0x3e41, 0x3e40) :: hookTraceTable 0x3ee0 afterSwapHeaderPath

private theorem afterSwapHeaderTable_ok :
    startsAllAt (hookTracePredWindowOk 0x3e41 0x3ee0 afterSwapHeaderTable) 0
      (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem afterSwapHeaderPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x3e41 0x3ee0 afterSwapHeaderTable) 0x3ee0 afterSwapHeaderPath = true := by
  decide +kernel

def afterSwapHeaderRun : SFunc :=
  .dest ((afterSwapHeaderSetup.map Prod.snd).foldr SFunc.next (hookKeyOps.foldr SFunc.next .ret))

/-- Recover the observed selector and key writer for afterSwap. -/
theorem afterSwap_header_trace {F jump tail : Frame.Run.Node} {dest : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hjump : jump ∈ Frame.Run.spine F.run) (hpJump : jump.start.pc = 0x3ee0)
    (enters : jump.parentNext = some tail) (stack : jump.start.state.stack = dest :: rest) :
    ∃ head ∈ Frame.Run.spine F.run, head.start.pc = 0x3e40 ∧
      SFunc.RunSpine cert head afterSwapHeaderRun (some tail) ∧ tail ∈ Frame.Run.spine head.run := by
  obtain ⟨head, hhead, hpHead, body, reached, _⟩ :=
    hookTrace_dest_jumpSpine (startPc := 0x3e40) afterSwapHeaderTable_ok afterSwapHeaderPath_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
      hcode hpc hjump hpJump enters stack
  exact ⟨head, hhead, hpHead, body, reached⟩

/-- The actual afterSwap header copies its key and encodes its selector at
the old free pointer. -/
theorem afterSwap_header_effect {head tail : Frame.Run.Node} {params len off key hook unspec spec delta ret originalParams : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert head afterSwapHeaderRun (some tail))
    (hst : head.start.state.stack = params :: len :: off :: key :: hook :: unspec :: spec :: delta :: ret :: originalParams :: rest)
    (hkey : key.toNat = 0xa0)
    (lo : 0x140 ≤ (head.start.state.memory.wordAt 64).toNat)
    (hi : (head.start.state.memory.wordAt 64).toNat < 2 ^ 64) :
    let M := head.start.state.memory
    let ptr := M.wordAt 64
    tail.start.state.stack = params :: Bytes.toU256 [0x3e, 0xe1] :: len :: off :: Bytes.toU256 [0x38, 0xef] :: ptr :: Bytes.toU256 [0x3e, 0xfc] :: ptr :: hook :: Bytes.toU256 [0x18, 0xed] :: Bytes.toU256 [0x3f, 0x08] :: unspec :: Bytes.toU256 [0x3f, 0x0e] :: spec :: delta :: ret :: originalParams :: rest ∧
    (tail.start.state.memory.read (ptr.toNat + 0x20) 4).1 = [0xb4, 0x7b, 0x2f, 0xb1] ∧
    tail.start.state.memory.wordAt (ptr.toNat + 0xc4) =
      (M.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)) := by
  let M := head.start.state.memory
  let ptr := M.wordAt 64
  let Q : Frame.Run.Node → Prop := fun out =>
    out.start.state.stack = params :: Bytes.toU256 [0x3e, 0xe1] :: len :: off :: Bytes.toU256 [0x38, 0xef] :: ptr :: Bytes.toU256 [0x3e, 0xfc] :: ptr :: hook :: Bytes.toU256 [0x18, 0xed] :: Bytes.toU256 [0x3f, 0x08] :: unspec :: Bytes.toU256 [0x3f, 0x0e] :: spec :: delta :: ret :: originalParams :: rest ∧
    (out.start.state.memory.read (ptr.toNat + 0x20) 4).1 = [0xb4, 0x7b, 0x2f, 0xb1] ∧
    out.start.state.memory.wordAt (ptr.toNat + 0xc4) =
      (M.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff))
  have hc : head.start.context = head.start.context := rfl
  have hm : head.start.state.memory.ByteEq M := Memory.ByteEq.refl _
  have hseg : SpineSeg (fun _ => True) Q head (some tail) := by
    simp only [afterSwapHeaderRun, afterSwapHeaderSetup, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hs
    step_cps_nom_all
    try norm_stack hst
    rw [show M.wordAt (Bytes.toU256 [0x40]).toNat = ptr from rfl] at hst
    apply cps_mstore hs hc hst hm
    intro nx hs hc hst hm
    step_cps_nom_all
    try norm_stack hst
    apply cps_mstore hs hc hst hm
    intro nx hs hc hst hm
    iterate 4 step_cps
    try norm_stack hst
    obtain ⟨stack, selector, word⟩ := hookKey_encode_prepared hs hst hm hkey lo hi
    exact SpineSeg.of_noSStore (fun _ _ _ => trivial) (by
      intro out h
      cases Option.some.inj h
      exact ⟨stack, selector.trans (by decide), word⟩)
  exact hseg.2 tail rfl

end Blanc.Lift.UniswapV4.PoolManager
