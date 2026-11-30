import Blanc.Lift.UniswapV4.PoolManager.AfterLiquidityCopy
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRuns
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers

/-! # The selectors of the two after-liquidity packets -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

def afterLiquidityHeaderPc (add : Bool) : Nat :=
  if add then 0x38a2 else 0x3953

def afterLiquiditySelectorBytes (add : Bool) : Bytes :=
  if add then [0x9f, 0x06, 0x3e, 0xfc] else [0x6c, 0x2b, 0xbe, 0x7e]

def afterLiquidityRetWord (add : Bool) : U256 :=
  if add then Bytes.toU256 [0x39, 0x1b] else Bytes.toU256 [0x39, 0xa0]

def afterLiquidityHeaderStack (add : Bool) (hook key params delta fees off len ret : U256)
    (rest : List U256) : List U256 :=
  if add then delta :: fees :: off :: len :: key :: params :: hook :: ret :: 0 :: delta :: rest
  else fees :: off :: len :: key :: params :: hook :: delta :: ret :: 0 :: delta :: rest

private def afterAddHeaderPath : List (Nat × NextOp) :=
[
    (0x38a3, .push [0x39, 0x2e] (by decide)),
    (0x38a6, .plain (.swap 7)),
    (0x38a7, .plain (.swap 9)),
    (0x38a8, .plain (.swap 8)),
    (0x38a9, .plain .pop),
    (0x38aa, .plain (.swap 2)),
    (0x38ab, .push [0x39, 0x27] (by decide)),
    (0x38ae, .plain (.swap 6)),
    (0x38af, .plain (.swap 5)),
    (0x38b0, .plain (.swap 4)),
    (0x38b1, .plain (.swap 2)),
    (0x38b2, .push [0x38, 0xef] (by decide)),
    (0x38b5, .plain (.swap 2)),
    (0x38b6, .push [0x39, 0x1b] (by decide)),
    (0x38b9, .plain (.swap 5)),
    (0x38ba, .push [0x40] (by decide)),
    (0x38bc, .plain .mload),
    (0x38bd, .plain (.swap 7)),
    (0x38be, .plain (.dup 8)),
    (0x38bf, .plain (.swap 6)),
    (0x38c0, .push ([0x9f, 0x06, 0x3e, 0xfc] ++ List.replicate 28 0) (by decide)),
    (0x38e1, .push [0x20] (by decide)),
    (0x38e3, .plain (.dup 9)),
    (0x38e4, .plain .add),
    (0x38e5, .plain .mstore),
    (0x38e6, .plain .caller),
    (0x38e7, .push [0x24] (by decide)),
    (0x38e9, .plain (.dup 9)),
    (0x38ea, .plain .add),
    (0x38eb, .push [0x37, 0x93] (by decide))
  ]

private def afterRemoveHeaderPath : List (Nat × NextOp) :=
  [
    (0x3954, .push [0x39, 0x2e] (by decide)),
    (0x3957, .plain (.swap 7)),
    (0x3958, .plain (.swap 9)),
    (0x3959, .plain .pop),
    (0x395a, .plain (.dup 6)),
    (0x395b, .plain (.swap 8)),
    (0x395c, .plain .pop),
    (0x395d, .plain (.swap 1)),
    (0x395e, .push [0x38, 0xef] (by decide)),
    (0x3961, .plain (.swap 1)),
    (0x3962, .push [0x39, 0xa0] (by decide)),
    (0x3965, .plain (.swap 4)),
    (0x3966, .plain (.swap 3)),
    (0x3967, .push [0x39, 0x27] (by decide)),
    (0x396a, .plain (.swap 8)),
    (0x396b, .push [0x40] (by decide)),
    (0x396d, .plain .mload),
    (0x396e, .plain (.swap 7)),
    (0x396f, .plain (.dup 8)),
    (0x3970, .plain (.swap 6)),
    (0x3971, .push ([0x6c, 0x2b, 0xbe, 0x7e] ++ List.replicate 28 0) (by decide)),
    (0x3992, .push [0x20] (by decide)),
    (0x3994, .plain (.dup 9)),
    (0x3995, .plain .add),
    (0x3996, .plain .mstore),
    (0x3997, .plain .caller),
    (0x3998, .push [0x24] (by decide)),
    (0x399a, .plain (.dup 9)),
    (0x399b, .plain .add),
    (0x399c, .push [0x37, 0x93] (by decide))
  ]

private def afterAddHeaderTable : List (Nat × Nat) :=
  (0x38a3, 0x38a2) :: hookTraceTable 0x38ee afterAddHeaderPath

private def afterRemoveHeaderTable : List (Nat × Nat) :=
  (0x3954, 0x3953) :: hookTraceTable 0x399f afterRemoveHeaderPath

private theorem afterAddHeaderTable_ok :
    startsAllAt (hookTracePredWindowOk 0x38a3 0x38ee afterAddHeaderTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem afterRemoveHeaderTable_ok :
    startsAllAt (hookTracePredWindowOk 0x3954 0x399f afterRemoveHeaderTable) 0
      (starts code.data.toList 0) code.data.toList = true := by decide +kernel

private theorem afterAddHeaderPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x38a3 0x38ee afterAddHeaderTable)
      0x38ee afterAddHeaderPath = true := by decide +kernel

private theorem afterRemoveHeaderPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x3954 0x399f afterRemoveHeaderTable)
      0x399f afterRemoveHeaderPath = true := by decide +kernel

def afterLiquidityHeaderRun (add : Bool) : SFunc :=
  .dest (((if add then afterAddHeaderPath else afterRemoveHeaderPath).map Prod.snd).foldr SFunc.next .ret)

/-- Recover the actual selector writer for the observed liquidity branch. -/
theorem afterLiquidity_header_trace {F jump inner : Frame.Run.Node} {dest : U256} {rest : List U256} {add : Bool}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hj : jump ∈ Frame.Run.spine F.run) (hp : jump.start.pc = afterLiquidityEncoderSite add)
    (next : jump.parentNext = some inner) (stack : jump.start.state.stack = dest :: rest) :
    ∃ header ∈ Frame.Run.spine F.run, header.start.pc = afterLiquidityHeaderPc add ∧
      SFunc.RunSpine cert header (afterLiquidityHeaderRun add) (some inner) ∧
      inner ∈ Frame.Run.spine header.run ∧ jump ∈ Frame.Run.spine header.run := by
  cases add
  · exact hookTrace_dest_jumpSpine (startPc := 0x3953) afterRemoveHeaderTable_ok afterRemoveHeaderPath_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hcode hpc hj hp next stack
  · exact hookTrace_dest_jumpSpine (startPc := 0x38a2) afterAddHeaderTable_ok afterAddHeaderPath_ok
      (by decide +kernel) (by decide +kernel) (by decide +kernel) hcode hpc hj hp next stack

/-- Each branch writes its selector at the free pointer plus 32, then passes
the original key and target alongside the allocation continuation. -/
theorem afterLiquidity_header_effect {header inner : Frame.Run.Node} {add : Bool}
    {hook key params delta fees off len ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert header (afterLiquidityHeaderRun add) (some inner))
    (hst : header.start.state.stack = afterLiquidityHeaderStack add hook key params delta fees off len ret rest) :
    let M := header.start.state.memory
    let ptr := M.wordAt 64
    inner.start.state.stack = (ptr + Bytes.toU256 [36]) :: header.start.context.caller.toU256 ::
      key :: params :: delta :: fees :: off :: len :: Bytes.toU256 [0x38, 0xef] :: ptr ::
      afterLiquidityRetWord add :: ptr :: hook :: Bytes.toU256 [0x39, 0x27] ::
      Bytes.toU256 [0x39, 0x2e] :: delta :: ret :: rest ∧
    inner.start.state.memory.ByteEq (M.write (ptr + Bytes.toU256 [32]).toNat
      (Bytes.toU256 (afterLiquiditySelectorBytes add ++ List.replicate 28 0)).toBytes) := by
  let M := header.start.state.memory
  let ptr := M.wordAt 64
  let Q : Frame.Run.Node → Prop := fun out =>
    out.start.state.stack = (ptr + Bytes.toU256 [36]) :: header.start.context.caller.toU256 ::
      key :: params :: delta :: fees :: off :: len :: Bytes.toU256 [0x38, 0xef] :: ptr ::
      afterLiquidityRetWord add :: ptr :: hook :: Bytes.toU256 [0x39, 0x27] ::
      Bytes.toU256 [0x39, 0x2e] :: delta :: ret :: rest ∧
    out.start.state.memory.ByteEq (M.write (ptr + Bytes.toU256 [32]).toNat
      (Bytes.toU256 (afterLiquiditySelectorBytes add ++ List.replicate 28 0)).toBytes)
  have hc : header.start.context = header.start.context := rfl
  have hm := Memory.ByteEq.refl M
  have proof : SpineSeg (fun _ => True) Q header (some inner) := by
    cases add <;>
      simp only [afterLiquidityHeaderRun, afterLiquidityHeaderStack, afterAddHeaderPath, afterRemoveHeaderPath,
        Bool.false_eq_true, if_false, if_true, List.map_cons, List.map_nil,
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
