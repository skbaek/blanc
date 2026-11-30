import Blanc.Lift.ShuffleInputs
import Blanc.Lift.UniswapV4.PoolManager.HookPacketRuns
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers

/-! # Suffixes of the initialization packet builders -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

def beforeInitTailPath : List (Nat × NextOp) :=
  [
    (0x137b, .plain (.dup 8)),
    (0x137c, .push [0xe4] (by decide)),
    (0x137e, .plain (.dup 3)),
    (0x137f, .plain .add),
    (0x1380, .plain .mstore),
    (0x1381, .push [0xe4] (by decide)),
    (0x1383, .plain (.dup 2)),
    (0x1384, .plain .mstore),
    (0x1385, .push [0x12, 0xaa] (by decide)),
    (0x1388, .push [0x01, 0x04] (by decide)),
    (0x138b, .plain (.dup 3)),
    (0x138c, .push [0x2e, 0x2e] (by decide))
  ]

private def beforeInitTailTable : List (Nat × Nat) :=
  (0x137b, 0x137a) :: hookTraceTable 0x138f beforeInitTailPath

private theorem beforeInitTailTable_ok :
    startsAllAt (hookTracePredWindowOk 0x137b 0x138f beforeInitTailTable) 0
      (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem beforeInitTailPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x137b 0x138f beforeInitTailTable) 0x138f beforeInitTailPath = true := by
  decide +kernel

/-- Recover the actual beforeInit tail through its allocator jump. -/
theorem beforeInit_tail_trace {F alloc inner : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (halloc : alloc ∈ Frame.Run.spine F.run) (allocPc : alloc.start.pc = 0x138f)
    (hinner : alloc.parentNext = some inner) {dest : U256} {rest : List U256}
    (hstack : alloc.start.state.stack = dest :: rest) :
    ∃ tail ∈ Frame.Run.spine F.run, tail.start.pc = 0x137a ∧
      SFunc.RunSpine cert tail (.dest ((beforeInitTailPath.map Prod.snd).foldr SFunc.next .ret))
        (some inner) ∧ inner ∈ Frame.Run.spine tail.run ∧ alloc ∈ Frame.Run.spine tail.run :=
  hookTrace_dest_jumpSpine beforeInitTailTable_ok beforeInitTailPath_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hcode hpc halloc allocPc hinner hstack

def afterInitTailPath : List (Nat × NextOp) :=
  [
    (0x128e, .push [0xe4] (by decide)),
    (0x1290, .plain (.dup 3)),
    (0x1291, .plain .add),
    (0x1292, .plain .mstore),
    (0x1293, .plain (.dup 3)),
    (0x1294, .push [0x01, 0x04] (by decide)),
    (0x1297, .plain (.dup 3)),
    (0x1298, .plain .add),
    (0x1299, .plain .mstore),
    (0x129a, .push [0x01, 0x04] (by decide)),
    (0x129d, .plain (.dup 2)),
    (0x129e, .plain .mstore),
    (0x129f, .push [0x12, 0xaa] (by decide)),
    (0x12a2, .push [0x01, 0x24] (by decide)),
    (0x12a5, .plain (.dup 3)),
    (0x12a6, .push [0x2e, 0x2e] (by decide))
  ]

private def afterInitTailTable : List (Nat × Nat) :=
  (0x128e, 0x128d) :: hookTraceTable 0x12a9 afterInitTailPath

private theorem afterInitTailTable_ok :
    startsAllAt (hookTracePredWindowOk 0x128e 0x12a9 afterInitTailTable) 0
      (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem afterInitTailPath_ok :
    nextTraceOk decT (hookTracePredWindow 0x128e 0x12a9 afterInitTailTable) 0x12a9 afterInitTailPath = true := by
  decide +kernel

/-- Recover the actual afterInit tail through its allocator jump. -/
theorem afterInit_tail_trace {F alloc inner : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (halloc : alloc ∈ Frame.Run.spine F.run) (allocPc : alloc.start.pc = 0x12a9)
    (hinner : alloc.parentNext = some inner) {dest : U256} {rest : List U256}
    (hstack : alloc.start.state.stack = dest :: rest) :
    ∃ tail ∈ Frame.Run.spine F.run, tail.start.pc = 0x128d ∧
      SFunc.RunSpine cert tail (.dest ((afterInitTailPath.map Prod.snd).foldr SFunc.next .ret))
        (some inner) ∧ inner ∈ Frame.Run.spine tail.run ∧ alloc ∈ Frame.Run.spine tail.run :=
  hookTrace_dest_jumpSpine afterInitTailTable_ok afterInitTailPath_ok
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hcode hpc halloc allocPc hinner hstack

/-- Append the starting price and store the beforeInitialize packet length. -/
theorem beforeInit_tail_effect {first last : Frame.Run.Node}
    {target data ret rawPrice currency1Ptr feePtr hookPtr keyPtr price : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert first (.dest ((beforeInitTailPath.map Prod.snd).foldr SFunc.next .ret))
      (some last))
    (hst : first.start.state.stack =
      target :: data :: ret :: rawPrice :: currency1Ptr :: feePtr :: hookPtr :: keyPtr :: price :: rest) :
    last.start.state.stack = data :: Bytes.toU256 [0x01, 0x04] :: Bytes.toU256 [0x12, 0xaa] ::
      target :: data :: ret :: rawPrice :: currency1Ptr :: feePtr :: hookPtr :: keyPtr :: price :: rest ∧
    last.start.state.memory.ByteEq ((first.start.state.memory.write (data + Bytes.toU256 [0xe4]).toNat price.toBytes).write
        data.toNat (Bytes.toU256 [0xe4]).toBytes) := by
  let M := first.start.state.memory
  let result : Frame.Run.Node → Prop := fun out =>
    out.start.state.stack = data :: Bytes.toU256 [0x01, 0x04] :: Bytes.toU256 [0x12, 0xaa] ::
      target :: data :: ret :: rawPrice :: currency1Ptr :: feePtr :: hookPtr :: keyPtr :: price :: rest ∧
    out.start.state.memory.ByteEq ((M.write (data + Bytes.toU256 [0xe4]).toNat price.toBytes).write
        data.toNat (Bytes.toU256 [0xe4]).toBytes)
  have hc : first.start.context = first.start.context := rfl
  have hm : first.start.state.memory.ByteEq M := Memory.ByteEq.refl _
  have effect : SpineSeg (fun _ => True) result first (some last) := by
    simp only [beforeInitTailPath, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hs
    step_cps_all
    apply cps_ret hs hst hm
    intro out _ _ stk mem
    exact ⟨stk, mem⟩
  exact effect.2 last rfl

/-- Append the tick and starting price and store the afterInitialize packet length. -/
theorem afterInit_tail_effect {first last : Frame.Run.Node}
    {tick target data ret price : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert first (.dest ((afterInitTailPath.map Prod.snd).foldr SFunc.next .ret))
      (some last))
    (hst : first.start.state.stack =
      tick :: target :: data :: ret :: price :: rest) :
    last.start.state.stack = data :: Bytes.toU256 [0x01, 0x24] :: Bytes.toU256 [0x12, 0xaa] ::
      target :: data :: ret :: price :: rest ∧
    last.start.state.memory.ByteEq (((first.start.state.memory.write (data + Bytes.toU256 [0xe4]).toNat tick.toBytes).write
        (data + Bytes.toU256 [0x01, 0x04]).toNat price.toBytes).write
        data.toNat (Bytes.toU256 [0x01, 0x04]).toBytes) := by
  let M := first.start.state.memory
  let result : Frame.Run.Node → Prop := fun out =>
    out.start.state.stack = data :: Bytes.toU256 [0x01, 0x24] :: Bytes.toU256 [0x12, 0xaa] ::
      target :: data :: ret :: price :: rest ∧
    out.start.state.memory.ByteEq (((M.write (data + Bytes.toU256 [0xe4]).toNat tick.toBytes).write
        (data + Bytes.toU256 [0x01, 0x04]).toNat price.toBytes).write
        data.toNat (Bytes.toU256 [0x01, 0x04]).toBytes)
  have hc : first.start.context = first.start.context := rfl
  have hm : first.start.state.memory.ByteEq M := Memory.ByteEq.refl _
  have effect : SpineSeg (fun _ => True) result first (some last) := by
    simp only [afterInitTailPath, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hs
    step_cps_all
    apply cps_ret hs hst hm
    intro out _ _ stk mem
    exact ⟨stk, mem⟩
  exact effect.2 last rfl


/-- The first price duplication reads the ninth incoming word. -/
theorem beforeInit_tail_length {first last : Frame.Run.Node}
    (hs : SFunc.RunSpine cert first (.dest ((beforeInitTailPath.map Prod.snd).foldr SFunc.next .ret))
      (some last)) :
    9 ≤ first.start.state.stack.length := by
  simp only [beforeInitTailPath, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hs
  cases hs with
  | dest _ _ burn body =>
    cases body with
    | next _ dup _ _ _ =>
      obtain ⟨_, read⟩ := step_dup_input dup
      rw [burn.stack_eq] at read
      have bound := (List.getElem?_eq_some_iff.mp read).1
      change 8 < first.start.state.stack.length at bound
      omega

/-- After the tick store, the next price duplication needs the fifth
original word. -/
theorem afterInit_tail_length {first last : Frame.Run.Node}
    (hs : SFunc.RunSpine cert first (.dest ((afterInitTailPath.map Prod.snd).foldr SFunc.next .ret))
      (some last)) :
    5 ≤ first.start.state.stack.length := by
  simp only [afterInitTailPath, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil] at hs
  cases hs with
  | dest _ _ burn body =>
    cases body with
    | next _ push _ _ body =>
      cases body with
      | next _ dupData _ _ body =>
        obtain ⟨data, dataAt⟩ := step_dup_input dupData
        have dupEffect := step_dup dataAt dupData
        have pushEffect := step_push push
        rw [pushEffect.1, burn.stack_eq] at dataAt
        change first.start.state.stack[2]? = some data at dataAt
        generalize stack : first.start.state.stack = words at dataAt
        rcases words with _ | ⟨tick, _ | ⟨target, _ | ⟨word, rest⟩⟩⟩ <;>
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, List.getElem?_nil,
            Option.some.injEq, reduceCtorEq] at dataAt
        subst word
        cases body with
        | next _ add _ _ body =>
          have addEffect := step_binary (op := .add) rfl
            (dupEffect.1.trans (congrArg (data :: ·) (pushEffect.1.trans
              (congrArg (Bytes.toU256 [0xe4] :: ·) (burn.stack_eq.trans stack))))) add
          cases body with
          | next _ store _ _ body =>
            have storeEffect := step_mstore addEffect.1 store
            cases body with
            | next _ dupPrice _ _ _ =>
              obtain ⟨_, priceAt⟩ := step_dup_input dupPrice
              rw [storeEffect.1] at priceAt
              have hprice := (List.getElem?_eq_some_iff.mp priceAt).1
              change 3 < (target :: data :: rest).length at hprice
              simp only [List.length_cons] at hprice ⊢
              omega

end Blanc.Lift.UniswapV4.PoolManager
