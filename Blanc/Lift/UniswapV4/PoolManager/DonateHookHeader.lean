import Blanc.Lift.UniswapV4.PoolManager.HookPacketRuns
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers

/-! # Selector writes for the two donate callbacks -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

def donateHeaderPc (after : Bool) : Nat := if after then 0x28a5 else 0x2951

def donateEncoderPc (after : Bool) : Nat := if after then 0x28e5 else 0x2993

def donateSelectorBytes (after : Bool) : Bytes :=
  if after then [0xe1, 0xb4, 0xaf, 0x69] else [0xb6, 0xa8, 0xb0, 0xfa]

def donateHeaderStack (after : Bool) (target key off len a0 a1 extra : U256) (rest : List U256) : List U256 :=
  if after then a1 :: key :: off :: target :: a0 :: len :: extra :: Bytes.toU256 [32] :: rest
  else target :: extra :: key :: off :: a1 :: a0 :: len :: rest

def donateHelperTail (after : Bool) (key off len a0 a1 extra : U256) (rest : List U256) : List U256 :=
  if after then extra :: Bytes.toU256 [32] :: rest else extra :: key :: off :: a1 :: a0 :: len :: rest

def donateHelperRet (after : Bool) : U256 :=
  if after then Bytes.toU256 [0x28, 0xe6] else Bytes.toU256 [0x29, 0x94]

private def donateAfterPath : List (Nat × NextOp) :=
  [
    (0x28a6, .push [0x28, 0xe6] (by decide)),
    (0x28a9, .plain (.swap 5)),
    (0x28aa, .push [0x12, 0xaa] (by decide)),
    (0x28ad, .plain (.swap 3)),
    (0x28ae, .push [0x1f, 0x36] (by decide)),
    (0x28b1, .plain (.swap 2)),
    (0x28b2, .push [0x40] (by decide)),
    (0x28b4, .plain .mload),
    (0x28b5, .plain (.swap 7)),
    (0x28b6, .plain (.dup 8)),
    (0x28b7, .plain (.swap 5)),
    (0x28b8, .push ([0xe1, 0xb4, 0xaf, 0x69] ++ List.replicate 28 0) (by decide)),
    (0x28d9, .plain (.dup 13)),
    (0x28da, .plain (.dup 8)),
    (0x28db, .plain .add),
    (0x28dc, .plain .mstore),
    (0x28dd, .plain .caller),
    (0x28de, .push [0x24] (by decide)),
    (0x28e0, .plain (.dup 8)),
    (0x28e1, .plain .add),
    (0x28e2, .push [0x35, 0xbc] (by decide))
  ]

private def donateBeforePath : List (Nat × NextOp) :=
  [
    (0x2952, .push [0x40] (by decide)),
    (0x2954, .plain .mload),
    (0x2955, .push ([0xb6, 0xa8, 0xb0, 0xfa] ++ List.replicate 28 0) (by decide)),
    (0x2976, .push [0x20] (by decide)),
    (0x2978, .plain (.dup 2)),
    (0x2979, .plain .add),
    (0x297a, .plain .mstore),
    (0x297b, .push [0x29, 0x94] (by decide)),
    (0x297e, .plain (.swap 1)),
    (0x297f, .push [0x12, 0xaa] (by decide)),
    (0x2982, .plain (.dup 2)),
    (0x2983, .push [0x1f, 0x36] (by decide)),
    (0x2986, .plain (.dup 11)),
    (0x2987, .plain (.dup 9)),
    (0x2988, .plain (.dup 11)),
    (0x2989, .plain (.dup 13)),
    (0x298a, .plain (.dup 11)),
    (0x298b, .plain .caller),
    (0x298c, .push [0x24] (by decide)),
    (0x298e, .plain (.dup 8)),
    (0x298f, .plain .add),
    (0x2990, .push [0x35, 0xbc] (by decide))
  ]

private def donateAfterTable : List (Nat × Nat) :=
  (0x28a6, 0x28a5) :: hookTraceTable 0x28e5 donateAfterPath

private def donateBeforeTable : List (Nat × Nat) :=
  (0x2952, 0x2951) :: hookTraceTable 0x2993 donateBeforePath

private theorem donateAfterTable_ok :
    startsAllAt (hookTracePredWindowOk 0x28a6 0x28e5 donateAfterTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem donateBeforeTable_ok :
    startsAllAt (hookTracePredWindowOk 0x2952 0x2993 donateBeforeTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem donateAfterPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x28a6 0x28e5 donateAfterTable) 0x28e5 donateAfterPath = true := by
  decide +kernel

private theorem donateBeforePath_ok :
    nextTraceOk decT (hookTracePredWindow 0x2952 0x2993 donateBeforeTable) 0x2993 donateBeforePath = true := by
  decide +kernel

def donateHeaderRun (after : Bool) : SFunc :=
  .dest (((if after then donateAfterPath else donateBeforePath).map Prod.snd).foldr SFunc.next .ret)

/-- Recover the observed selector writer of either donate callback. -/
theorem donateHeader_trace {F jump inner : Frame.Run.Node} {after : Bool} {dest : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hj : jump ∈ Frame.Run.spine F.run) (hp : jump.start.pc = donateEncoderPc after)
    (next : jump.parentNext = some inner) (stack : jump.start.state.stack = dest :: rest) :
    ∃ header ∈ Frame.Run.spine F.run, header.start.pc = donateHeaderPc after ∧
      SFunc.RunSpine cert header (donateHeaderRun after) (some inner) ∧
      inner ∈ Frame.Run.spine header.run ∧ jump ∈ Frame.Run.spine header.run := by
  cases after
  · exact hookTrace_dest_jumpSpine (startPc := 0x2951) donateBeforeTable_ok donateBeforePath_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hcode hpc hj hp next stack
  · exact hookTrace_dest_jumpSpine (startPc := 0x28a5) donateAfterTable_ok donateAfterPath_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hcode hpc hj hp next stack

/-- Both headers write the selector at the packet pointer plus 32 and pass
the original selected target alongside the allocator and helper continuations. -/
theorem donateHeader_effect {header inner : Frame.Run.Node} {after : Bool}
    {target key off len a0 a1 extra : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert header (donateHeaderRun after) (some inner))
    (hst : header.start.state.stack = donateHeaderStack after target key off len a0 a1 extra rest) :
    let M := header.start.state.memory
    let ptr := M.wordAt 64
    inner.start.state.stack = (ptr + Bytes.toU256 [0x24]) :: header.start.context.caller.toU256 ::
      key :: a0 :: a1 :: off :: len :: Bytes.toU256 [0x1f, 0x36] :: ptr ::
      Bytes.toU256 [0x12, 0xaa] :: target :: ptr :: donateHelperRet after ::
      donateHelperTail after key off len a0 a1 extra rest ∧
    inner.start.state.memory.ByteEq (M.write (ptr + Bytes.toU256 [32]).toNat
      (Bytes.toU256 (donateSelectorBytes after ++ List.replicate 28 0)).toBytes) := by
  let M := header.start.state.memory
  let ptr := M.wordAt 64
  let Q : Frame.Run.Node → Prop := fun out =>
    out.start.state.stack = (ptr + Bytes.toU256 [0x24]) :: header.start.context.caller.toU256 ::
      key :: a0 :: a1 :: off :: len :: Bytes.toU256 [0x1f, 0x36] :: ptr ::
      Bytes.toU256 [0x12, 0xaa] :: target :: ptr :: donateHelperRet after ::
      donateHelperTail after key off len a0 a1 extra rest ∧
    out.start.state.memory.ByteEq (M.write (ptr + Bytes.toU256 [32]).toNat
      (Bytes.toU256 (donateSelectorBytes after ++ List.replicate 28 0)).toBytes)
  have hc : header.start.context = header.start.context := rfl
  have hm := Memory.ByteEq.refl M
  have proof : SpineSeg (fun _ => True) Q header (some inner) := by
    cases after <;>
      simp only [donateHeaderRun, donateHeaderStack, donateAfterPath, donateBeforePath,
        Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.map_nil,
        List.foldr_cons, List.foldr_nil] at hs hst
    all_goals
      step_cps_nom_all
      try norm_stack hst
      rw [show M.wordAt (Bytes.toU256 [0x40]).toNat = ptr from rfl] at hst
      apply cps_mstore hs hc hst hm
      intro nx hs hc hst hm
      step_cps_all
      try norm_stack hst
      apply cps_ret hs hst hm
      intro _ _ _ stack memory
      exact ⟨stack, memory⟩
  exact proof.2 inner rfl

end Blanc.Lift.UniswapV4.PoolManager
