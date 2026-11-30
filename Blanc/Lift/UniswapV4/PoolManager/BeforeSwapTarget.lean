import Blanc.Lift.UniswapV4.PoolManager.HookPacketTrace
import Blanc.Lift.UniswapV4.PoolManager.HookPacketOrigin
import Blanc.Lift.ShuffleInputs
import Blanc.Lift.WordInputs
import Blanc.Lift.WordBits
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers

/-! # Origin of the beforeSwap call target

Identify the masked load of the pool key's hook address in the calling
swap frame, with the two actual guard instructions on the frame spine.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

private def beforeSwapTargetPath : List (Nat × NextOp) :=
  [
    (0x0624, .push [0x80] (by decide)),
    (0x0626, .plain (.dup 4)),
    (0x0627, .plain .add),
    (0x0628, .plain (.swap 5)),
    (0x0629, .plain (.dup 4)),
    (0x062a, .plain (.dup 2)),
    (0x062b, .plain (.dup 2)),
    (0x062c, .plain (.dup 10)),
    (0x062d, .plain (.dup 10)),
    (0x062e, .plain .mload),
    (0x062f, .push (List.replicate 20 0xff) (by decide)),
    (0x0644, .plain .and),
    (0x0645, .plain (.swap 3)),
    (0x0646, .push [0x06, 0x4e] (by decide)),
    (0x0649, .plain (.swap 4)),
    (0x064a, .push [0x3b, 0x44] (by decide))
  ]

private def beforeSwapDispatchShuffles : List (Nat × NextOp) :=
  [
    (0x3b45, .push [0x20] (by decide)),
    (0x3b47, .plain (.dup 3)),
    (0x3b48, .plain .add),
    (0x3b49, .plain .mload),
    (0x3b4a, .plain (.swap 5)),
    (0x3b4b, .push [] (by decide)),
    (0x3b4c, .plain (.swap 5)),
    (0x3b4d, .plain (.dup 6)),
    (0x3b4e, .plain (.swap 5)),
    (0x3b4f, .plain (.swap 1)),
    (0x3b50, .plain (.swap 4)),
    (0x3b51, .plain (.swap 1))
  ]

private def beforeSwapDispatchGuard : List (Nat × NextOp) :=
  [
    (0x3b52, .plain .caller),
    (0x3b53, .push (List.replicate 20 0xff) (by decide)),
    (0x3b68, .plain (.dup 5)),
    (0x3b69, .plain .and),
    (0x3b6a, .plain .eq),
    (0x3b6b, .push [0x3d, 0x2d] (by decide))
  ]

private def beforeSwapDispatchPath : List (Nat × NextOp) :=
  beforeSwapDispatchShuffles ++ beforeSwapDispatchGuard

private def beforeSwapFlagPath : List (Nat × NextOp) :=
  [
    (0x3b6f, .push [0x80] (by decide)),
    (0x3b71, .plain (.dup 4)),
    (0x3b72, .plain .and),
    (0x3b73, .push [0x3b, 0x7e] (by decide))
  ]


private def targetTable : List (Nat × Nat) :=
  (0x0624, 0x0623) :: hookTraceTable 0x064d beforeSwapTargetPath

private def dispatchTable : List (Nat × Nat) :=
  (0x3b45, 0x3b44) :: (0x3b6f, 0x3b6e) ::
    hookTraceTable 0x3b6e beforeSwapDispatchPath ++ hookTraceTable 0x3b76 beforeSwapFlagPath

private theorem targetTable_ok :
    startsAllAt (hookTracePredWindowOk 0x0624 0x064d targetTable) 0
      (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem dispatchTable_ok :
    startsAllAt (hookTracePredWindowOk 0x3b45 0x3b76 dispatchTable) 0
      (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem targetPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x0624 0x064d targetTable)
      0x064d beforeSwapTargetPath = true := by
  decide +kernel

private theorem dispatchPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x3b45 0x3b76 dispatchTable)
      0x3b6e beforeSwapDispatchPath = true := by
  decide +kernel

private theorem flagPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x3b45 0x3b76 dispatchTable)
      0x3b76 beforeSwapFlagPath = true := by
  decide +kernel

private theorem beforeSwap_dest_state {F src dst : Frame.Run.Node} {pc : Nat}
    (hcode : F.start.context.code = code) (hfrom : src ∈ Frame.Run.spine F.run)
    (hp : src.start.pc = pc) (hn : src.parentNext = some dst)
    (hdecoded : jumpAtD decT pc .jumpdest = true) :
    dst.start.state.stack = src.start.state.stack ∧ dst.start.state.memory = src.start.state.memory := by
  have hop : src.start.context.code.getOp src.start.pc = some (.jump .jumpdest) := by
    rw [spine_context_of_mem hfrom, hcode, hp]
    exact op_jump hdecoded
  obtain ⟨_, run, _, state⟩ := parentNext_jumpOp hop hn
  rw [← state]
  exact ⟨(jumpdest_run run).2.2.stack_eq, (jumpdest_run run).2.2.memory_eq⟩

private theorem beforeSwap_guard_state {F src dst : Frame.Run.Node} {pc : Nat}
    (hcode : F.start.context.code = code) (hfrom : src ∈ Frame.Run.spine F.run)
    (hp : src.start.pc = pc) (hn : src.parentNext = some dst)
    (hdecoded : jumpAtD decT pc .jumpi = true) :
    ∃ d w, src.start.state.stack = d :: w :: dst.start.state.stack ∧
      dst.start.state.memory = src.start.state.memory := by
  have hop : src.start.context.code.getOp src.start.pc = some (.jump .jumpi) := by
    rw [spine_context_of_mem hfrom, hcode, hp]
    exact op_jump hdecoded
  obtain ⟨_, run, _, state⟩ := parentNext_jumpOp hop hn
  obtain ⟨d, w, rest, stack⟩ := jumpi_run_words run
  obtain ⟨_, _, keep⟩ := jumpi_run stack run
  refine ⟨d, w, ?_, ?_⟩ <;> rw [← state]
  · exact keep.stack_eq
  · exact keep.memory_eq

/-- Eliminate a copy-free prefix step using the concrete stack and memory
equalities returned by the shared instruction lemmas. -/
local macro "step_target_trace" : tactic => do
  let trace := Lean.mkIdent `trace
  let stack := Lean.mkIdent `stack
  let memory := Lean.mkIdent `memory
  `(tactic|
    (obtain ⟨_, _, _, run, tail⟩ := $trace
     first
     | have effect := step_push run
       rw [($stack)] at effect
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_caller run
       rw [($stack)] at effect
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_dup (by rw [($stack)]; rfl) run
       rw [($stack)] at effect
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_swap $stack rfl run
       simp only [fin16_1, fin16_3, fin16_4, fin16_5, List.set] at effect
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_binary rfl $stack run
       replace $stack := effect.1
       replace $memory := fun i : Nat =>
         (congrArg (fun M => M.byteAt i) effect.2.1).trans ($memory i)
     | have effect := step_mload $stack run
       rw [Memory.wordAt_eq_of_byteEq $memory] at effect
       replace $stack := effect.1
       replace $memory := Memory.byteEq_trans effect.2.1 $memory
     clear run
     replace $trace := tail))

private theorem flag_effect {first last : Frame.Run.Node} {off len params hook : U256}
    {rest : List U256} (trace : NextTrace (beforeSwapFlagPath.map Prod.snd) first last)
    (stack : first.start.state.stack = off :: len :: params :: hook :: rest) :
    ∃ d w, last.start.state.stack = d :: w :: off :: len :: params :: hook :: rest ∧
      last.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [beforeSwapFlagPath, List.map_cons, List.map_nil] at trace
  repeat step_target_trace
  change _ = last at trace
  subst last
  exact ⟨_, _, stack, memory⟩


private theorem dispatch_shuffles {first last : Frame.Run.Node} {hook key params off len ret : U256}
    {rest : List U256} (trace : NextTrace (beforeSwapDispatchShuffles.map Prod.snd) first last)
    (stack : first.start.state.stack = hook :: key :: params :: off :: len :: ret :: rest) :
    ∃ amt, last.start.state.stack = off :: len :: params :: hook :: key :: ret :: 0 :: 0 :: amt :: rest ∧
      last.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [beforeSwapDispatchShuffles, List.map_cons, List.map_nil] at trace
  repeat step_target_trace
  change _ = last at trace
  subst last
  exact ⟨_, stack, memory⟩

private theorem dispatch_guard {first last : Frame.Run.Node} {hook key params off len : U256}
    {rest : List U256} (trace : NextTrace (beforeSwapDispatchGuard.map Prod.snd) first last)
    (stack : first.start.state.stack = off :: len :: params :: hook :: key :: rest) :
    ∃ dest cond, last.start.state.stack = dest :: cond :: off :: len :: params :: hook :: key :: rest ∧
      last.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [beforeSwapDispatchGuard, List.map_cons, List.map_nil] at trace
  repeat step_target_trace
  change _ = last at trace
  subst last
  exact ⟨_, _, stack, memory⟩

private theorem dispatch_effect {first last : Frame.Run.Node} {hook key params off len ret : U256}
    {rest : List U256} (trace : NextTrace (beforeSwapDispatchPath.map Prod.snd) first last)
    (stack : first.start.state.stack = hook :: key :: params :: off :: len :: ret :: rest) :
    ∃ dest cond amt, last.start.state.stack = dest :: cond :: off :: len :: params ::
      hook :: key :: ret :: 0 :: 0 :: amt :: rest ∧
      last.start.state.memory.ByteEq first.start.state.memory := by
  simp only [beforeSwapDispatchPath, List.map_append] at trace
  obtain ⟨mid, shuffles, guard⟩ := trace.split
  obtain ⟨amt, midStack, midMem⟩ := dispatch_shuffles shuffles stack
  obtain ⟨dest, cond, lastStack, lastMem⟩ := dispatch_guard guard midStack
  exact ⟨dest, cond, amt, lastStack, Memory.byteEq_trans lastMem midMem⟩

private theorem target_effect {first last : Frame.Run.Node}
    {len base limit key pool off params : U256} {tail : List U256}
    (trace : NextTrace (beforeSwapTargetPath.map Prod.snd) first last)
    (stack : first.start.state.stack = len :: base :: limit :: key :: pool :: off :: params :: tail) :
    ∃ dest ret rest, last.start.state.stack = dest ::
      (Bytes.toU256 (List.replicate 20 0xff)).and
        (first.start.state.memory.wordAt (key + Bytes.toU256 [0x80]).toNat) ::
      key :: params :: off :: len :: ret :: rest ∧
      last.start.state.memory.ByteEq first.start.state.memory := by
  have memory := Memory.ByteEq.refl first.start.state.memory
  simp only [beforeSwapTargetPath, List.map_cons, List.map_nil] at trace
  repeat step_target_trace
  change _ = last at trace
  subst last
  exact ⟨_, _, _, stack, memory⟩

private theorem target_input_length {first last : Frame.Run.Node}
    (trace : NextTrace (beforeSwapTargetPath.map Prod.snd) first last) :
    7 ≤ first.start.state.stack.length := by
  simp only [beforeSwapTargetPath, List.map_cons, List.map_nil] at trace
  obtain ⟨p1, _, _, push, trace⟩ := trace
  obtain ⟨p2, _, _, dup4a, trace⟩ := trace
  obtain ⟨p3, _, _, add, trace⟩ := trace
  obtain ⟨p4, _, _, swap5, trace⟩ := trace
  obtain ⟨p5, _, _, dup4b, trace⟩ := trace
  obtain ⟨p6, _, _, dup2a, trace⟩ := trace
  obtain ⟨p7, _, _, dup2b, trace⟩ := trace
  obtain ⟨_, _, _, dup10, _⟩ := trace
  have h1 := congrArg List.length (step_push push).1
  obtain ⟨_, hdup4a⟩ := step_dup_input dup4a
  have h2 := congrArg List.length (step_dup hdup4a dup4a).1
  obtain ⟨_, _, rest, hadd⟩ := step_binary_inputs (op := .add) rfl add
  have h3in := congrArg List.length hadd
  have h3 := congrArg List.length (step_binary (op := .add) rfl hadd add).1
  obtain ⟨_, _, _, hswap, slot⟩ := step_swap_inputs swap5
  have h4in := congrArg List.length hswap
  have h4 := congrArg List.length (step_swap hswap slot swap5).1
  obtain ⟨_, hdup4b⟩ := step_dup_input dup4b
  have h5 := congrArg List.length (step_dup hdup4b dup4b).1
  obtain ⟨_, hdup2a⟩ := step_dup_input dup2a
  have h6 := congrArg List.length (step_dup hdup2a dup2a).1
  obtain ⟨_, hdup2b⟩ := step_dup_input dup2b
  have h7 := congrArg List.length (step_dup hdup2b dup2b).1
  obtain ⟨_, index⟩ := step_dup_input dup10
  have hi := (List.getElem?_eq_some_iff.mp index).1
  simp only [List.length_cons, List.length_set] at h1 h2 h3in h3 h4in h4 h5 h6 h7
  change 10 < p7.start.state.stack.length at hi
  omega

private theorem target_fromDispatch {F dispatch : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hdispatch : dispatch ∈ Frame.Run.spine F.run) (hp : dispatch.start.pc = 0x3b44) :
    ∃ key params off len ret rest, dispatch.start.state.stack =
      (Bytes.toU256 (List.replicate 20 0xff)).and
        (dispatch.start.state.memory.wordAt (key + Bytes.toU256 [0x80]).toNat) ::
      key :: params :: off :: len :: ret :: rest := by
  obtain ⟨jump, hjump, _, hpJump, dest, tail, jumpStack, _, dispatchStack, dispatchMem⟩ :=
    jumpIn_3b44_pred hcode hpc hdispatch hp
  obtain ⟨first, _, _, trace⟩ :=
    hookNextTrace_back_window hcode hpc hjump hpJump targetTable_ok targetPath_ok
  have hlen := target_input_length trace
  generalize hs : first.start.state.stack = stack at hlen
  rcases stack with _ | ⟨len, _ | ⟨base, _ | ⟨limit, _ | ⟨key, _ | ⟨pool, _ |
    ⟨off, _ | ⟨params, tail⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;> try omega
  obtain ⟨dest', ret, rest, atJump, keep⟩ := target_effect trace hs
  have actual := jumpStack.symm.trans atJump
  have tailEq := (List.cons.inj actual).2
  refine ⟨key, params, off, len, ret, rest, ?_⟩
  rw [dispatchStack, tailEq, dispatchMem, Memory.wordAt_eq_of_byteEq keep]

/-- The hook selected for the beforeSwap encoder is the masked address loaded
from the key at its observed fixed memory position. -/
theorem beforeSwap_target_fromHeader {F header : Frame.Run.Node}
    {off len params hook key : U256} {rest : List U256}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hheader : header ∈ Frame.Run.spine F.run) (hpHeader : header.start.pc = 0x3b7e)
    (hstack : header.start.state.stack = off :: len :: params :: hook :: key :: rest)
    (hkey : key.toNat = 0xa0) :
    hook = (header.start.state.memory.wordAt 0x120).and (Bytes.toU256 (List.replicate 20 0xff)) := by
  obtain ⟨flagJump, hFlagJump, _, hpFlagJump, flagDest, flagWord, flagTail, flagStack, _, _,
    hHeaderStack, hHeaderMem⟩ := jumpIn_3b7e_pred hcode hpc hheader hpHeader
  obtain ⟨flag, hflag, hpFlag, flagTrace⟩ :=
    hookNextTrace_back_window hcode hpc hFlagJump hpFlagJump dispatchTable_ok flagPath_ok
  change flag.start.pc = 0x3b6f at hpFlag
  obtain ⟨guardJump, hguard, guardNext, hpGuard⟩ :=
    hookTrace_back_window dispatchTable_ok hcode hpc hflag hpFlag
      (p := 0x3b6e) (by decide +kernel)
  obtain ⟨guardDest, guardWord, guardStack, guardMem⟩ :=
    beforeSwap_guard_state hcode hguard hpGuard guardNext (by decide +kernel)
  obtain ⟨first, hfirst, hpFirst, dispatchTrace⟩ :=
    hookNextTrace_back_window hcode hpc hguard hpGuard dispatchTable_ok dispatchPath_ok
  change first.start.pc = 0x3b45 at hpFirst
  obtain ⟨dispatch, hdispatch, dispNext, hpDispatch⟩ :=
    hookTrace_back_window dispatchTable_ok hcode hpc hfirst hpFirst
      (p := 0x3b44) (by decide +kernel)
  obtain ⟨firstStack, firstMem⟩ :=
    beforeSwap_dest_state hcode hdispatch hpDispatch dispNext (by decide +kernel)
  obtain ⟨key', params', off', len', ret', rest', dispStack⟩ :=
    target_fromDispatch hcode hpc hdispatch hpDispatch
  let hook' := (Bytes.toU256 (List.replicate 20 0xff)).and
    (dispatch.start.state.memory.wordAt (key' + Bytes.toU256 [0x80]).toNat)
  have dispatchInputs : first.start.state.stack = hook' :: key' :: params' :: off' :: len' :: ret' :: rest' :=
    firstStack.trans dispStack
  obtain ⟨actDest, actWord, amount, atGuard, beforeGuard⟩ := dispatch_effect dispatchTrace dispatchInputs
  have sameGuard := guardStack.symm.trans atGuard
  have flagInputs := (List.cons.inj (List.cons.inj sameGuard).2).2
  obtain ⟨_, _, afterFlag, beforeFlag⟩ := flag_effect flagTrace flagInputs
  have sameFlag := flagStack.symm.trans afterFlag
  have actualHeader := hstack.symm.trans (hHeaderStack.trans (List.cons.inj (List.cons.inj sameFlag).2).2)
  simp only [List.cons.injEq] at actualHeader
  obtain ⟨_, _, _, hookEq, keyEq, _⟩ := actualHeader
  have haddr : (key' + Bytes.toU256 [0x80]).toNat = 0x120 := by
    rw [← keyEq, WordBits.toNat_add_lt, hkey]
    decide
  have allKeep : header.start.state.memory.ByteEq dispatch.start.state.memory := by
    rw [hHeaderMem]
    apply Memory.byteEq_trans beforeFlag
    rw [guardMem]
    apply Memory.byteEq_trans beforeGuard
    rw [firstMem]
    exact Memory.ByteEq.refl _
  change hook = hook' at hookEq
  rw [hookEq]
  dsimp only [hook']
  rw [haddr, Memory.wordAt_eq_of_byteEq allKeep]
  exact WordBits.U256.and_comm _ _

end Blanc.Lift.UniswapV4.PoolManager
