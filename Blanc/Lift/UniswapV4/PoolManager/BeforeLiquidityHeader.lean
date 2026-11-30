import Blanc.Lift.UniswapV4.PoolManager.HookPacketRuns
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers

/-! # Before-liquidity selector writes on the actual frame spine -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

def beforeLiquidityHeaderPc (add : Bool) : Nat := if add then 0x1ef3 else 0x1f7f

def beforeLiquidityEncoderPc (add : Bool) : Nat := if add then 0x1f35 else 0x1fc0

def beforeLiquiditySelectorBytes (add : Bool) : Bytes :=
  if add then [0x25, 0x99, 0x82, 0xe5] else [0x21, 0xd0, 0xee, 0x70]

def beforeLiquidityHeaderStack (add : Bool) (x raw hook off params len key pid sel : U256)
    (rest : List U256) : List U256 :=
  (if add then [x, raw] else []) ++ hook :: off :: params :: len :: key :: pid :: sel :: rest

def beforeLiquidityHelperRet (add : Bool) : U256 :=
  if add then Bytes.toU256 [0x1f, 0x62] else Bytes.toU256 [0x1f, 0xc1]

private def beforeAddHeaderPath : List (Nat × NextOp) :=
  [
    (0x1ef3, .plain .pop),
    (0x1ef4, .plain .pop),
    (0x1ef5, .push [0x40] (by decide)),
    (0x1ef7, .plain .mload),
    (0x1ef8, .push ([0x25, 0x99, 0x82, 0xe5] ++ List.replicate 28 0) (by decide)),
    (0x1f19, .push [0x20] (by decide)),
    (0x1f1b, .plain (.dup 2)),
    (0x1f1c, .plain .add),
    (0x1f1d, .plain .mstore),
    (0x1f1e, .push [0x1f, 0x62] (by decide)),
    (0x1f21, .plain (.swap 1)),
    (0x1f22, .push [0x12, 0xaa] (by decide)),
    (0x1f25, .plain (.dup 2)),
    (0x1f26, .push [0x1f, 0x36] (by decide)),
    (0x1f29, .plain (.dup 8)),
    (0x1f2a, .plain (.dup 7)),
    (0x1f2b, .plain (.dup 9)),
    (0x1f2c, .plain (.dup 12)),
    (0x1f2d, .plain .caller),
    (0x1f2e, .push [0x24] (by decide)),
    (0x1f30, .plain (.dup 7)),
    (0x1f31, .plain .add),
    (0x1f32, .push [0x36, 0xcb] (by decide))
  ]

private def beforeRemoveHeaderPath : List (Nat × NextOp) :=
  [
    (0x1f80, .push [0x40] (by decide)),
    (0x1f82, .plain .mload),
    (0x1f83, .push ([0x21, 0xd0, 0xee, 0x70] ++ List.replicate 28 0) (by decide)),
    (0x1fa4, .push [0x20] (by decide)),
    (0x1fa6, .plain (.dup 2)),
    (0x1fa7, .plain .add),
    (0x1fa8, .plain .mstore),
    (0x1fa9, .push [0x1f, 0xc1] (by decide)),
    (0x1fac, .plain (.swap 1)),
    (0x1fad, .push [0x12, 0xaa] (by decide)),
    (0x1fb0, .plain (.dup 2)),
    (0x1fb1, .push [0x1f, 0x36] (by decide)),
    (0x1fb4, .plain (.dup 8)),
    (0x1fb5, .plain (.dup 7)),
    (0x1fb6, .plain (.dup 9)),
    (0x1fb7, .plain (.dup 12)),
    (0x1fb8, .plain .caller),
    (0x1fb9, .push [0x24] (by decide)),
    (0x1fbb, .plain (.dup 7)),
    (0x1fbc, .plain .add),
    (0x1fbd, .push [0x36, 0xcb] (by decide))
  ]

private def beforeAddHeaderTable : List (Nat × Nat) := hookTraceTable 0x1f35 beforeAddHeaderPath

private def beforeRemoveHeaderTable : List (Nat × Nat) :=
  (0x1f80, 0x1f7f) :: hookTraceTable 0x1fc0 beforeRemoveHeaderPath

private theorem beforeAddHeaderTable_ok :
    startsAllAt (hookTracePredWindowOk 0x1ef4 0x1f35 beforeAddHeaderTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem beforeRemoveHeaderTable_ok :
    startsAllAt (hookTracePredWindowOk 0x1f80 0x1fc0 beforeRemoveHeaderTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem beforeAddHeaderPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x1ef4 0x1f35 beforeAddHeaderTable)
      0x1f35 beforeAddHeaderPath = true := by decide +kernel

private theorem beforeRemoveHeaderPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x1f80 0x1fc0 beforeRemoveHeaderTable)
      0x1fc0 beforeRemoveHeaderPath = true := by decide +kernel

def beforeLiquidityHeaderRun (add : Bool) : SFunc :=
  if add then (beforeAddHeaderPath.map Prod.snd).foldr SFunc.next .ret
  else .dest ((beforeRemoveHeaderPath.map Prod.snd).foldr SFunc.next .ret)

/-- Recover the actual selector writer for either before-liquidity callback. -/
theorem beforeLiquidity_header_trace {F jump inner : Frame.Run.Node} {dest : U256} {rest : List U256}
    {add : Bool} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hj : jump ∈ Frame.Run.spine F.run) (hp : jump.start.pc = beforeLiquidityEncoderPc add)
    (next : jump.parentNext = some inner) (stack : jump.start.state.stack = dest :: rest) :
    ∃ header ∈ Frame.Run.spine F.run, header.start.pc = beforeLiquidityHeaderPc add ∧
      SFunc.RunSpine cert header (beforeLiquidityHeaderRun add) (some inner) ∧
      jump ∈ Frame.Run.spine header.run := by
  cases add
  · obtain ⟨header, hh, hpHead, body, _, jumpOn⟩ :=
      hookTrace_dest_jumpSpine (startPc := 0x1f7f) beforeRemoveHeaderTable_ok beforeRemoveHeaderPath_ok
        (by decide +kernel) (by decide +kernel) (by decide +kernel) hcode hpc hj hp next stack
    exact ⟨header, hh, hpHead, body, jumpOn⟩
  · obtain ⟨header, hh, hpHead, trace⟩ :=
      hookNextTrace_back_window hcode hpc hj hp beforeAddHeaderTable_ok beforeAddHeaderPath_ok
    have op : jump.start.context.code.getOp jump.start.pc = some (.jump .jump) := by
      rw [spine_context_of_mem hj, hcode, hp]
      exact op_jump (by decide +kernel)
    exact ⟨header, hh, hpHead, trace.toJumpSpine op next stack, trace.end_mem⟩

/-- The selector write and handoff retain the actual hook address, ABI
arguments, and direct-route continuations. -/
theorem beforeLiquidity_header_effect {header inner : Frame.Run.Node} {add : Bool}
    {x raw hook off params len key pid sel : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert header (beforeLiquidityHeaderRun add) (some inner))
    (hst : header.start.state.stack = beforeLiquidityHeaderStack add x raw hook off params len key pid sel rest) :
    let M := header.start.state.memory
    let ptr := M.wordAt 64
    inner.start.state.stack = (ptr + Bytes.toU256 [0x24]) :: header.start.context.caller.toU256 ::
      key :: params :: off :: len :: Bytes.toU256 [0x1f, 0x36] :: ptr :: Bytes.toU256 [0x12, 0xaa] ::
      hook :: ptr :: beforeLiquidityHelperRet add :: off :: params :: len :: key :: pid :: sel :: rest ∧
    inner.start.state.memory.ByteEq (M.write (ptr + Bytes.toU256 [32]).toNat
      (Bytes.toU256 (beforeLiquiditySelectorBytes add ++ List.replicate 28 0)).toBytes) := by
  let M := header.start.state.memory
  let ptr := M.wordAt 64
  let Q : Frame.Run.Node → Prop := fun out =>
    out.start.state.stack = (ptr + Bytes.toU256 [0x24]) :: header.start.context.caller.toU256 ::
      key :: params :: off :: len :: Bytes.toU256 [0x1f, 0x36] :: ptr :: Bytes.toU256 [0x12, 0xaa] ::
      hook :: ptr :: beforeLiquidityHelperRet add :: off :: params :: len :: key :: pid :: sel :: rest ∧
    out.start.state.memory.ByteEq (M.write (ptr + Bytes.toU256 [32]).toNat
      (Bytes.toU256 (beforeLiquiditySelectorBytes add ++ List.replicate 28 0)).toBytes)
  have hc : header.start.context = header.start.context := rfl
  have hm := Memory.ByteEq.refl M
  have proof : SpineSeg (fun _ => True) Q header (some inner) := by
    cases add <;>
      simp only [beforeLiquidityHeaderRun, beforeLiquidityHeaderStack, beforeAddHeaderPath, beforeRemoveHeaderPath,
        Bool.false_eq_true, ite_false, ite_true, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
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
