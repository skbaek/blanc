import Blanc.Lift.UniswapV4.PoolManager.HookKeyEncode
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRuns
import Blanc.Lift.UniswapV4.PoolManager.HookOriginIn

/-! # Selector and key words of the initialization packets -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def beforeInitHeaderSetup : List (Nat × NextOp) :=
  [
    (0x12f0, .push [0x13, 0x90] (by decide)),
    (0x12f3, .plain (.swap 0)),
    (0x12f4, .push [0x40] (by decide)),
    (0x12f6, .plain .mload),
    (0x12f7, .plain (.swap 0)),
    (0x12f8, .push ([0xdc, 0x98, 0x35, 0x4e] ++ List.replicate 28 0) (by decide)),
    (0x1319, .push [0x20] (by decide)),
    (0x131b, .plain (.dup 3)),
    (0x131c, .plain .add),
    (0x131d, .plain .mstore),
    (0x131e, .plain .caller),
    (0x131f, .push [0x24] (by decide)),
    (0x1321, .plain (.dup 3)),
    (0x1322, .plain .add),
    (0x1323, .plain .mstore),
    (0x1324, .push [0x13, 0x7a] (by decide)),
    (0x1327, .push [0x44] (by decide)),
    (0x1329, .plain (.dup 3)),
    (0x132a, .plain .add),
    (0x132b, .plain (.dup 9))
  ]

private def beforeInitHeaderKey : List (Nat × NextOp) :=
  [
    (0x132c, .push (List.replicate 20 0xff) (by decide)),
    (0x1341, .push [0x80] (by decide)),
    (0x1343, .plain (.dup 0)),
    (0x1344, .plain (.swap 2)),
    (0x1345, .plain (.dup 2)),
    (0x1346, .plain (.dup 1)),
    (0x1347, .plain .mload),
    (0x1348, .plain .and),
    (0x1349, .plain (.dup 5)),
    (0x134a, .plain .mstore),
    (0x134b, .plain (.dup 2)),
    (0x134c, .push [0x20] (by decide)),
    (0x134e, .plain (.dup 2)),
    (0x134f, .plain .add),
    (0x1350, .plain .mload),
    (0x1351, .plain .and),
    (0x1352, .push [0x20] (by decide)),
    (0x1354, .plain (.dup 6)),
    (0x1355, .plain .add),
    (0x1356, .plain .mstore),
    (0x1357, .push [0xff, 0xff, 0xff] (by decide)),
    (0x135b, .push [0x40] (by decide)),
    (0x135d, .plain (.dup 2)),
    (0x135e, .plain .add),
    (0x135f, .plain .mload),
    (0x1360, .plain .and),
    (0x1361, .push [0x40] (by decide)),
    (0x1363, .plain (.dup 6)),
    (0x1364, .plain .add),
    (0x1365, .plain .mstore),
    (0x1366, .push [0x60] (by decide)),
    (0x1368, .plain (.dup 1)),
    (0x1369, .plain .add),
    (0x136a, .plain .mload),
    (0x136b, .push [0x02] (by decide)),
    (0x136d, .plain .signextend),
    (0x136e, .push [0x60] (by decide)),
    (0x1370, .plain (.dup 6)),
    (0x1371, .plain .add),
    (0x1372, .plain .mstore),
    (0x1373, .plain .add),
    (0x1374, .plain .mload),
    (0x1375, .plain .and),
    (0x1376, .plain (.swap 1)),
    (0x1377, .plain .add),
    (0x1378, .plain .mstore)
  ]

private def beforeInitHeaderPath : List (Nat × NextOp) := beforeInitHeaderSetup ++ beforeInitHeaderKey

private def beforeInitHeaderTable : List (Nat × Nat) :=
  (0x12f0, 0x12ef) :: hookTraceTable 0x1379 beforeInitHeaderPath

private theorem beforeInitHeaderTable_ok :
    startsAllAt (hookTracePredWindowOk 0x12f0 0x1379 beforeInitHeaderTable) 0
      (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem beforeInitHeaderPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x12f0 0x1379 beforeInitHeaderTable) 0x1379 beforeInitHeaderPath = true := by
  decide +kernel

def beforeInitHeaderRun : SFunc :=
  .dest ((beforeInitHeaderSetup.map Prod.snd).foldr SFunc.next (hookKeyOps.foldr SFunc.next .ret))

/-- Recover the observed selector and key writer for beforeInit. -/
theorem beforeInit_header_trace {F tail : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (htail : tail ∈ Frame.Run.spine F.run) (hpTail : tail.start.pc = 0x137a) :
    ∃ head ∈ Frame.Run.spine F.run, head.start.pc = 0x12ef ∧
      SFunc.RunSpine cert head beforeInitHeaderRun (some tail) ∧ tail ∈ Frame.Run.spine head.run := by
  obtain ⟨jump, hjump, enters, jumpPc, dest, rest, stack, _, _, _⟩ :=
    jumpIn_137a_pred hcode hpc htail hpTail
  obtain ⟨head, hhead, hpHead, body, reached, _⟩ :=
    hookTrace_dest_jumpSpine (startPc := 0x12ef) beforeInitHeaderTable_ok beforeInitHeaderPath_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hcode hpc hjump jumpPc enters stack
  exact ⟨head, hhead, hpHead, body, reached⟩

/-- The actual beforeInit header copies its key and encodes its selector at
the old free pointer. -/
theorem beforeInit_header_effect {head tail : Frame.Run.Node} {target rawPrice currency1Ptr feePtr hookPtr key : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert head beforeInitHeaderRun (some tail))
    (hst : head.start.state.stack = target :: rawPrice :: currency1Ptr :: feePtr :: hookPtr :: key :: rest)
    (hkey : key.toNat = 0xa0)
    (lo : 0x140 ≤ (head.start.state.memory.wordAt 64).toNat)
    (hi : (head.start.state.memory.wordAt 64).toNat < 2 ^ 64) :
    let M := head.start.state.memory
    let ptr := M.wordAt 64
    tail.start.state.stack = target :: ptr :: Bytes.toU256 [0x13, 0x90] :: rawPrice :: currency1Ptr :: feePtr :: hookPtr :: key :: rest ∧
    (tail.start.state.memory.read (ptr.toNat + 0x20) 4).1 = [0xdc, 0x98, 0x35, 0x4e] ∧
    tail.start.state.memory.wordAt (ptr.toNat + 0xc4) =
      (M.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)) := by
  let M := head.start.state.memory
  let ptr := M.wordAt 64
  let Q : Frame.Run.Node → Prop := fun out =>
    out.start.state.stack = target :: ptr :: Bytes.toU256 [0x13, 0x90] :: rawPrice :: currency1Ptr :: feePtr :: hookPtr :: key :: rest ∧
    (out.start.state.memory.read (ptr.toNat + 0x20) 4).1 = [0xdc, 0x98, 0x35, 0x4e] ∧
    out.start.state.memory.wordAt (ptr.toNat + 0xc4) =
      (M.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff))
  have hc : head.start.context = head.start.context := rfl
  have hm : head.start.state.memory.ByteEq M := Memory.ByteEq.refl _
  have hseg : SpineSeg (fun _ => True) Q head (some tail) := by
    simp only [beforeInitHeaderRun, beforeInitHeaderSetup, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hs
    step_cps_nom_all
    try norm_stack hst
    rw [show M.wordAt (Bytes.toU256 [0x40]).toNat = ptr from rfl] at hst
    apply cps_mstore hs hc hst hm
    intro nx hs hc hst hm
    step_cps_nom_all
    try norm_stack hst
    apply cps_mstore hs hc hst hm
    intro nx hs hc hst hm
    iterate 5 step_cps
    try norm_stack hst
    obtain ⟨stack, selector, word⟩ := hookKey_encode_prepared hs hst hm hkey lo hi
    exact SpineSeg.of_noSStore (fun _ _ _ => trivial) (by
      intro out h
      cases Option.some.inj h
      exact ⟨stack, selector.trans (by decide), word⟩)
  exact hseg.2 tail rfl

private def afterInitHeaderSetup : List (Nat × NextOp) :=
  [
    (0x1204, .push [0x12, 0xaf] (by decide)),
    (0x1207, .plain (.swap 2)),
    (0x1208, .push [0x12, 0x8d] (by decide)),
    (0x120b, .push [0x40] (by decide)),
    (0x120d, .plain .mload),
    (0x120e, .plain (.swap 3)),
    (0x120f, .push ([0x6f, 0xe7, 0xe6, 0xeb] ++ List.replicate 28 0) (by decide)),
    (0x1230, .plain (.dup 8)),
    (0x1231, .plain (.dup 6)),
    (0x1232, .plain .add),
    (0x1233, .plain .mstore),
    (0x1234, .plain .caller),
    (0x1235, .push [0x24] (by decide)),
    (0x1237, .plain (.dup 6)),
    (0x1238, .plain .add),
    (0x1239, .plain .mstore),
    (0x123a, .push [0x44] (by decide)),
    (0x123c, .plain (.dup 5)),
    (0x123d, .plain .add),
    (0x123e, .plain (.swap 0))
  ]

private def afterInitHeaderKey : List (Nat × NextOp) :=
  [
    (0x123f, .push (List.replicate 20 0xff) (by decide)),
    (0x1254, .push [0x80] (by decide)),
    (0x1256, .plain (.dup 0)),
    (0x1257, .plain (.swap 2)),
    (0x1258, .plain (.dup 2)),
    (0x1259, .plain (.dup 1)),
    (0x125a, .plain .mload),
    (0x125b, .plain .and),
    (0x125c, .plain (.dup 5)),
    (0x125d, .plain .mstore),
    (0x125e, .plain (.dup 2)),
    (0x125f, .push [0x20] (by decide)),
    (0x1261, .plain (.dup 2)),
    (0x1262, .plain .add),
    (0x1263, .plain .mload),
    (0x1264, .plain .and),
    (0x1265, .push [0x20] (by decide)),
    (0x1267, .plain (.dup 6)),
    (0x1268, .plain .add),
    (0x1269, .plain .mstore),
    (0x126a, .push [0xff, 0xff, 0xff] (by decide)),
    (0x126e, .push [0x40] (by decide)),
    (0x1270, .plain (.dup 2)),
    (0x1271, .plain .add),
    (0x1272, .plain .mload),
    (0x1273, .plain .and),
    (0x1274, .push [0x40] (by decide)),
    (0x1276, .plain (.dup 6)),
    (0x1277, .plain .add),
    (0x1278, .plain .mstore),
    (0x1279, .push [0x60] (by decide)),
    (0x127b, .plain (.dup 1)),
    (0x127c, .plain .add),
    (0x127d, .plain .mload),
    (0x127e, .push [0x02] (by decide)),
    (0x1280, .plain .signextend),
    (0x1281, .push [0x60] (by decide)),
    (0x1283, .plain (.dup 6)),
    (0x1284, .plain .add),
    (0x1285, .plain .mstore),
    (0x1286, .plain .add),
    (0x1287, .plain .mload),
    (0x1288, .plain .and),
    (0x1289, .plain (.swap 1)),
    (0x128a, .plain .add),
    (0x128b, .plain .mstore)
  ]

private def afterInitHeaderPath : List (Nat × NextOp) := afterInitHeaderSetup ++ afterInitHeaderKey

private def afterInitHeaderTable : List (Nat × Nat) :=
  (0x1204, 0x1203) :: hookTraceTable 0x128c afterInitHeaderPath

private theorem afterInitHeaderTable_ok :
    startsAllAt (hookTracePredWindowOk 0x1204 0x128c afterInitHeaderTable) 0
      (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem afterInitHeaderPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x1204 0x128c afterInitHeaderTable) 0x128c afterInitHeaderPath = true := by
  decide +kernel

def afterInitHeaderRun : SFunc :=
  .dest ((afterInitHeaderSetup.map Prod.snd).foldr SFunc.next (hookKeyOps.foldr SFunc.next .ret))

/-- Recover the observed selector and key writer for afterInit. -/
theorem afterInit_header_trace {F tail : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (htail : tail ∈ Frame.Run.spine F.run) (hpTail : tail.start.pc = 0x128d) :
    ∃ head ∈ Frame.Run.spine F.run, head.start.pc = 0x1203 ∧
      SFunc.RunSpine cert head afterInitHeaderRun (some tail) ∧ tail ∈ Frame.Run.spine head.run := by
  obtain ⟨jump, hjump, enters, jumpPc, dest, rest, stack, _, _, _⟩ :=
    jumpIn_128d_pred hcode hpc htail hpTail
  obtain ⟨head, hhead, hpHead, body, reached, _⟩ :=
    hookTrace_dest_jumpSpine (startPc := 0x1203) afterInitHeaderTable_ok afterInitHeaderPath_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hcode hpc hjump jumpPc enters stack
  exact ⟨head, hhead, hpHead, body, reached⟩

/-- The actual afterInit header copies its key and encodes its selector at
the old free pointer. -/
theorem afterInit_header_effect {head tail : Frame.Run.Node} {target key tick price : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert head afterInitHeaderRun (some tail))
    (hst : head.start.state.stack = target :: key :: tick :: price :: Bytes.toU256 [0x20] :: rest)
    (hkey : key.toNat = 0xa0)
    (lo : 0x140 ≤ (head.start.state.memory.wordAt 64).toNat)
    (hi : (head.start.state.memory.wordAt 64).toNat < 2 ^ 64) :
    let M := head.start.state.memory
    let ptr := M.wordAt 64
    tail.start.state.stack = tick :: target :: ptr :: Bytes.toU256 [0x12, 0xaf] :: price :: Bytes.toU256 [0x20] :: rest ∧
    (tail.start.state.memory.read (ptr.toNat + 0x20) 4).1 = [0x6f, 0xe7, 0xe6, 0xeb] ∧
    tail.start.state.memory.wordAt (ptr.toNat + 0xc4) =
      (M.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)) := by
  let M := head.start.state.memory
  let ptr := M.wordAt 64
  let Q : Frame.Run.Node → Prop := fun out =>
    out.start.state.stack = tick :: target :: ptr :: Bytes.toU256 [0x12, 0xaf] :: price :: Bytes.toU256 [0x20] :: rest ∧
    (out.start.state.memory.read (ptr.toNat + 0x20) 4).1 = [0x6f, 0xe7, 0xe6, 0xeb] ∧
    out.start.state.memory.wordAt (ptr.toNat + 0xc4) =
      (M.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff))
  have hc : head.start.context = head.start.context := rfl
  have hm : head.start.state.memory.ByteEq M := Memory.ByteEq.refl _
  have hseg : SpineSeg (fun _ => True) Q head (some tail) := by
    simp only [afterInitHeaderRun, afterInitHeaderSetup, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hs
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
