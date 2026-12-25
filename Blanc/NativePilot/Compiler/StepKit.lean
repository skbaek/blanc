import Blanc.NativePilot.Compiler.Soundness

/-!
# Reusable `Func.RunExact` step combinators for native Blanc proofs

Provides clean, uniform forward step combinators for `Func.RunExact` so native slice proofs
reason directly over `Func` terms without touching raw program counters, byte offsets, or
decoded jump tables — `Prog.compile_sound` and `Prog.compile_run_eq` transport the result
to Jaune's `Frame.Run` and `Frame.run`.
-/

namespace Blanc.NativePilot.Compiler

open Jaune Blanc.Lift

section StepCombinators

variable {fs : List Func} {ctx : CallContext} {e : Frame.Run.End}

theorem run_stop {s : Frame.State} :
    Func.RunExact fs ctx s (.last .stop) (.exit (.ok (.finished [] s))) :=
  .last rfl

theorem run_push {s : Frame.State} {bs : Bytes} {hb : bs.length ≤ 32} {f : Func}
    (hne : bs ≠ []) (hg : Gas.veryLow ≤ s.machine.gasLeft) (hr : s.machine.stack.length < 1024)
    (k : Func.RunExact fs ctx (wordPost s (bs.toU256 :: s.machine.stack) Gas.veryLow) f e) :
    Func.RunExact fs ctx s (.next (.push bs hb) f) e := by
  refine .nextStep (fun pc => ?_) k
  have hc : SymbolicPush.cost bs = Gas.veryLow := by
    simp only [SymbolicPush.cost, hne, ↓reduceIte]
  have h := SymbolicPush.step_success ⟨pc, ctx, s⟩ bs hb (hc ▸ hg) hr (.inl hne)
  simpa only [SymbolicPush.post, wordPost, hc, NextOp.size, Nat.add_assoc, Nat.add_comm 1] using h

theorem run_pushU256_nz {s : Frame.State} {w : U256} {f : Func}
    (hne : w.toBytes.dropWhile (· == 0) ≠ [])
    (hg : Gas.veryLow ≤ s.machine.gasLeft) (hr : s.machine.stack.length < 1024)
    (k : Func.RunExact fs ctx (wordPost s (w :: s.machine.stack) Gas.veryLow) f e) :
    Func.RunExact fs ctx s (.next (Op.pushU256 w) f) e := by
  refine run_push hne hg hr ?_
  rwa [pushU256_toU256 w]

theorem run_state_eq {s s' : Frame.State} {f : Func} (h : s = s')
    (k : Func.RunExact fs ctx s' f e) : Func.RunExact fs ctx s f e :=
  h ▸ k

theorem run_push0 {s : Frame.State} {hb : ([] : Bytes).length ≤ 32} {f : Func}
    (hon : ctx.block.rules.opcodes.push0 = true)
    (hg : Gas.base ≤ s.machine.gasLeft) (hr : s.machine.stack.length < 1024)
    (k : Func.RunExact fs ctx (wordPost s (0 :: s.machine.stack) Gas.base) f e) :
    Func.RunExact fs ctx s (.next (.push [] hb) f) e := by
  refine .nextStep (fun pc => ?_) k
  have h := SymbolicPush.step_success ⟨pc, ctx, s⟩ [] hb hg hr (.inr hon)
  exact h

theorem run_binary {s : Frame.State} {op : PlainOp} {fn : U256 → U256 → U256} {c : Nat} {f : Func}
    (hf : PlainOp.family op = .word (WordRow.binary fn c))
    {x y : U256} {rest : List U256} (hs : s.machine.stack = x :: y :: rest)
    (hg : c ≤ s.machine.gasLeft) (hr : rest.length < 1024)
    (k : Func.RunExact fs ctx (wordPost s (fn x y :: rest) c) f e) :
    Func.RunExact fs ctx s (.next (.plain op) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, hf, Family.step, WordRow.step,
    WordRow.binary, Frame.State.liftMachine, NextOp.size, ite_true, Machine.popWords, Machine.pop,
    hs, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, Machine.chargeGas, safeSub,
    Step.ofHalt, hg, Machine.push, hr]
  rfl

theorem run_unary {s : Frame.State} {op : PlainOp} {fn : U256 → U256} {c : Nat} {f : Func}
    (hf : PlainOp.family op = .word (WordRow.unary fn c))
    {x : U256} {rest : List U256} (hs : s.machine.stack = x :: rest)
    (hg : c ≤ s.machine.gasLeft) (hr : rest.length < 1024)
    (k : Func.RunExact fs ctx (wordPost s (fn x :: rest) c) f e) :
    Func.RunExact fs ctx s (.next (.plain op) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, hf, Family.step, WordRow.step,
    WordRow.unary, Frame.State.liftMachine, NextOp.size, ite_true, Machine.popWords, Machine.pop,
    hs, bind, Except.bind, Frame.State.withMachine, Machine.chargeGas, safeSub,
    Step.ofHalt, hg, Machine.push, hr]
  rfl

theorem run_shl {s : Frame.State} {f : Func}
    (hon : ctx.block.rules.opcodes.shifts = true)
    {x y : U256} {rest : List U256} (hs : s.machine.stack = x :: y :: rest)
    (hg : Gas.veryLow ≤ s.machine.gasLeft) (hr : rest.length < 1024)
    (k : Func.RunExact fs ctx (wordPost s ((y <<< x.toNat) :: rest) Gas.veryLow) f e) :
    Func.RunExact fs ctx s (.next (.plain .shl) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, WordRow.step,
    WordRow.binary, Frame.State.liftMachine, NextOp.size, hon, Machine.popWords,
    Machine.pop, hs, bind, Except.bind, pure, Except.pure, Frame.State.withMachine,
    Machine.chargeGas, safeSub, Step.ofHalt, hg, Machine.push, hr, ↓reduceIte]
  rfl

theorem run_shr {s : Frame.State} {f : Func}
    (hon : ctx.block.rules.opcodes.shifts = true)
    {x y : U256} {rest : List U256} (hs : s.machine.stack = x :: y :: rest)
    (hg : Gas.veryLow ≤ s.machine.gasLeft) (hr : rest.length < 1024)
    (k : Func.RunExact fs ctx (wordPost s ((y >>> x.toNat) :: rest) Gas.veryLow) f e) :
    Func.RunExact fs ctx s (.next (.plain .shr) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, WordRow.step,
    WordRow.binary, Frame.State.liftMachine, NextOp.size, hon, Machine.popWords,
    Machine.pop, hs, bind, Except.bind, pure, Except.pure, Frame.State.withMachine,
    Machine.chargeGas, safeSub, Step.ofHalt, hg, Machine.push, hr, ↓reduceIte]
  rfl

theorem run_sar {s : Frame.State} {f : Func}
    (hon : ctx.block.rules.opcodes.shifts = true)
    {x y : U256} {rest : List U256} (hs : s.machine.stack = x :: y :: rest)
    (hg : Gas.veryLow ≤ s.machine.gasLeft) (hr : rest.length < 1024)
    (k : Func.RunExact fs ctx
      (wordPost s (U256.arithmeticShiftRight y x.toNat :: rest) Gas.veryLow) f e) :
    Func.RunExact fs ctx s (.next (.plain .sar) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, WordRow.step,
    WordRow.binary, Frame.State.liftMachine, NextOp.size, hon, Machine.popWords,
    Machine.pop, hs, bind, Except.bind, pure, Except.pure, Frame.State.withMachine,
    Machine.chargeGas, safeSub, Step.ofHalt, hg, Machine.push, hr, ↓reduceIte]
  rfl

theorem run_dup {s : Frame.State} {n : Fin 16} {v : U256} {f : Func}
    (hv : s.machine.stack[n.val]? = some v)
    (hg : Gas.veryLow ≤ s.machine.gasLeft) (hr : s.machine.stack.length < 1024)
    (k : Func.RunExact fs ctx (wordPost s (v :: s.machine.stack) Gas.veryLow) f e) :
    Func.RunExact fs ctx s (.next (.plain (.dup n)) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    ShuffleRow.step, Shuffle.step, Frame.State.liftMachine, NextOp.size, ite_true, bind,
    Except.bind, Machine.chargeGas, safeSub, Step.ofHalt, hg, Machine.push, hv, hr]
  rfl

theorem run_swap {s : Frame.State} {n : Fin 16} {S' : List U256} {f : Func}
    (hsw : Jaune.List.swap s.machine.stack n.val = some S')
    (hg : Gas.veryLow ≤ s.machine.gasLeft)
    (k : Func.RunExact fs ctx (wordPost s S' Gas.veryLow) f e) :
    Func.RunExact fs ctx s (.next (.plain (.swap n)) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    ShuffleRow.step, Shuffle.step, Frame.State.liftMachine, NextOp.size, ite_true, bind,
    Except.bind, Machine.chargeGas, safeSub, Step.ofHalt, hg, hsw]
  rfl

theorem run_pop {s : Frame.State} {x : U256} {rest : List U256} {f : Func}
    (hs : s.machine.stack = x :: rest) (hg : Gas.base ≤ s.machine.gasLeft)
    (k : Func.RunExact fs ctx (wordPost s rest Gas.base) f e) :
    Func.RunExact fs ctx s (.next (.plain .pop) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, WordRow.step,
    Frame.State.liftMachine, NextOp.size, ite_true, Machine.popWords, Machine.pop, hs, bind,
    Except.bind, pure, Except.pure, Frame.State.withMachine, Machine.chargeGas, safeSub,
    Step.ofHalt, hg]
  rfl

theorem run_address {s : Frame.State} {f : Func}
    (hg : Gas.base ≤ s.machine.gasLeft) (hr : s.machine.stack.length < 1024)
    (k : Func.RunExact fs ctx (wordPost s (ctx.recipient.toU256 :: s.machine.stack) Gas.base) f e) :
    Func.RunExact fs ctx s (.next (.plain .address) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, WordRow.step,
    WordRow.context, Frame.State.liftMachine, NextOp.size, ite_true, Machine.popWords, bind,
    Except.bind, Machine.chargeGas, safeSub, Step.ofHalt, hg, Machine.push, hr]
  rfl

theorem run_caller {s : Frame.State} {f : Func}
    (hg : Gas.base ≤ s.machine.gasLeft) (hr : s.machine.stack.length < 1024)
    (k : Func.RunExact fs ctx (wordPost s (ctx.caller.toU256 :: s.machine.stack) Gas.base) f e) :
    Func.RunExact fs ctx s (.next (.plain .caller) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, WordRow.step,
    WordRow.context, Frame.State.liftMachine, NextOp.size, ite_true, Machine.popWords, bind,
    Except.bind, Machine.chargeGas, safeSub, Step.ofHalt, hg, Machine.push, hr]
  rfl

theorem run_callvalue {s : Frame.State} {f : Func}
    (hg : Gas.base ≤ s.machine.gasLeft) (hr : s.machine.stack.length < 1024)
    (k : Func.RunExact fs ctx (wordPost s (ctx.value :: s.machine.stack) Gas.base) f e) :
    Func.RunExact fs ctx s (.next (.plain .callvalue) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, WordRow.step,
    WordRow.context, Frame.State.liftMachine, NextOp.size, ite_true, Machine.popWords, bind,
    Except.bind, Machine.chargeGas, safeSub, Step.ofHalt, hg, Machine.push, hr]
  rfl

theorem run_calldatasize {s : Frame.State} {f : Func}
    (hg : Gas.base ≤ s.machine.gasLeft) (hr : s.machine.stack.length < 1024)
    (k : Func.RunExact fs ctx (wordPost s (ctx.calldata.length.toU256 :: s.machine.stack) Gas.base) f e) :
    Func.RunExact fs ctx s (.next (.plain .calldatasize) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, WordRow.step,
    WordRow.context, Frame.State.liftMachine, NextOp.size, ite_true, Machine.popWords, bind,
    Except.bind, Machine.chargeGas, safeSub, Step.ofHalt, hg, Machine.push, hr]
  rfl

theorem run_timestamp {s : Frame.State} {f : Func}
    (hg : Gas.base ≤ s.machine.gasLeft) (hr : s.machine.stack.length < 1024)
    (k : Func.RunExact fs ctx (wordPost s (ctx.block.timestamp :: s.machine.stack) Gas.base) f e) :
    Func.RunExact fs ctx s (.next (.plain .timestamp) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, WordRow.step,
    WordRow.context, Frame.State.liftMachine, NextOp.size, ite_true, Machine.popWords, bind,
    Except.bind, Machine.chargeGas, safeSub, Step.ofHalt, hg, Machine.push, hr]
  rfl

theorem run_calldataload {s : Frame.State} {x : U256} {rest : List U256} {f : Func}
    (hs : s.machine.stack = x :: rest)
    (hg : Gas.veryLow ≤ s.machine.gasLeft) (hr : rest.length < 1024)
    (k : Func.RunExact fs ctx
      (wordPost s (Bytes.toU256 (ctx.calldata.sliceD x.toNat 32 0) :: rest) Gas.veryLow) f e) :
    Func.RunExact fs ctx s (.next (.plain .calldataload) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, WordRow.step,
    Frame.State.liftMachine, NextOp.size, ite_true, Machine.popWords, Machine.pop, hs, bind,
    Except.bind, Frame.State.withMachine, Machine.chargeGas, safeSub, Step.ofHalt,
    hg, Machine.push, hr]
  rfl

theorem run_mload {s : Frame.State} {i : U256} {rest : List U256} {c : Nat} {f : Func}
    (hs : s.machine.stack = i :: rest)
    (hc : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses s.machine.memory.size [(i.toNat, 32)]) -
        calculateMemoryGasCost s.machine.memory.size) = c)
    (hg : c ≤ s.machine.gasLeft) (hr : rest.length < 1024)
    (k : Func.RunExact fs ctx { s with machine := { s.machine with
      stack := Bytes.toU256 (Array.sliceD s.machine.memory.data i.toNat 32 0) :: rest,
      gasLeft := s.machine.gasLeft - c,
      memory := s.machine.memory.extend i.toNat 32 } } f e) :
    Func.RunExact fs ctx s (.next (.plain .mload) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    MemoryRow.step, Frame.State.liftMachine, NextOp.size, Machine.popWords, Machine.pop,
    hs, bind, Except.bind, Frame.State.withMachine, MemoryEffect.ranges,
    MemoryEffect.apply, Memory.read, Machine.memoryExpansionCost, hc, Machine.chargeGas, safeSub,
    hg, ↓reduceIte, Machine.push, hr, Step.ofHalt]

theorem run_mstore {s : Frame.State} {i y : U256} {rest : List U256} {c : Nat} {f : Func}
    (hs : s.machine.stack = i :: y :: rest)
    (hc : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses s.machine.memory.size [(i.toNat, 32)]) -
        calculateMemoryGasCost s.machine.memory.size) = c)
    (hg : c ≤ s.machine.gasLeft)
    (k : Func.RunExact fs ctx { s with machine := { s.machine with
      stack := rest,
      gasLeft := s.machine.gasLeft - c,
      memory := s.machine.memory.write i.toNat y.toBytes } } f e) :
    Func.RunExact fs ctx s (.next (.plain .mstore) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    MemoryRow.step, Frame.State.liftMachine, NextOp.size, Machine.popWords, Machine.pop,
    hs, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, MemoryEffect.ranges,
    MemoryEffect.apply, Machine.memoryExpansionCost, hc, Machine.chargeGas, safeSub, hg, ↓reduceIte,
    Step.ofHalt]

theorem run_tload {s : Frame.State} {kWord : U256} {rest : List U256} {f : Func}
    (hon : ctx.block.rules.opcodes.transient = true)
    (hs : s.machine.stack = kWord :: rest)
    (hg : Gas.warmStorageReadCost ≤ s.machine.gasLeft) (hr : rest.length < 1024)
    (k : Func.RunExact fs ctx
      (wordPost s (((s.world.transientStorage.getD ctx.recipient .empty).get kWord) :: rest)
        Gas.warmStorageReadCost) f e) :
    Func.RunExact fs ctx s (.next (.plain .tload) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    ReadRow.step, ReadTarget.pop, ReadPrice.quote, ReadResult.finish, ReadTarget.readKey,
    Frame.State.liftRead, Frame.State.readView, Frame.State.applyReadTouch, NextOp.size, hon,
    Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub, hg, ↓reduceIte,
    Machine.push, hr, Step.ofHalt, Bool.not_true, Bool.false_eq_true]
  rfl

theorem run_tstore {s : Frame.State} {kWord vWord : U256} {rest : List U256} {f : Func}
    (hon : ctx.block.rules.opcodes.transient = true)
    (hst : ctx.isStatic = false)
    (hs : s.machine.stack = kWord :: vWord :: rest)
    (hg : Gas.warmStorageReadCost ≤ s.machine.gasLeft)
    (k : Func.RunExact fs ctx (tstorePost s ctx.recipient kWord vWord rest) f e) :
    Func.RunExact fs ctx s (.next (.plain .tstore) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    TstoreRow.step, TstoreRow.ofRules, Frame.State.liftStore, Frame.State.applyStoreTouch,
    NextOp.size, hon, hst, Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub,
    hg, ↓reduceIte, Step.ofHalt, Bool.not_true, Bool.and_false, Bool.false_eq_true]
  rfl

theorem run_revert {s : Frame.State} {start size : U256} {rest : List U256} {c : Nat}
    (hs : s.machine.stack = start :: size :: rest)
    (hc : calculateMemoryGasCost
      (memorySizeAfterAccesses s.machine.memory.size [(start.toNat, size.toNat)]) -
        calculateMemoryGasCost s.machine.memory.size = c)
    (hg : c ≤ s.machine.gasLeft) :
    Func.RunExact fs ctx s (.last .revert)
      (.exit (.ok (.reverted (Array.sliceD s.machine.memory.data start.toNat size.toNat 0)
        { s with machine := { s.machine with
          stack := rest,
          gasLeft := s.machine.gasLeft - c,
          memory := s.machine.memory.extend start.toNat size.toNat } }))) := by
  refine .last ?_
  simp only [HaltOp.step, Frame.Exit.catchHalt, Frame.State.popToNat,
    Frame.State.liftMachineValue, Frame.State.chargeGas, Frame.State.liftMachine,
    Frame.State.withMachine, Frame.State.memoryExpansionCost,
    Machine.popToNat, Machine.readMemory, Machine.memoryExpansionCost, Memory.read, Machine.pop,
    hs, hc, Machine.chargeGas, safeSub, hg, bind, Except.bind, pure, Except.pure, ↓reduceIte]

theorem run_return {s : Frame.State} {start size : U256} {rest : List U256} {c : Nat}
    (hs : s.machine.stack = start :: size :: rest)
    (hc : calculateMemoryGasCost
      (memorySizeAfterAccesses s.machine.memory.size [(start.toNat, size.toNat)]) -
        calculateMemoryGasCost s.machine.memory.size = c)
    (hg : c ≤ s.machine.gasLeft) :
    Func.RunExact fs ctx s (.last .return_)
      (.exit (.ok (.finished (Array.sliceD s.machine.memory.data start.toNat size.toNat 0)
        { s with machine := { s.machine with
          stack := rest,
          gasLeft := s.machine.gasLeft - c,
          memory := s.machine.memory.extend start.toNat size.toNat } }))) := by
  refine .last ?_
  simp only [HaltOp.step, Frame.Exit.catchHalt, Frame.State.popToNat,
    Frame.State.liftMachineValue, Frame.State.chargeGas, Frame.State.liftMachine,
    Frame.State.withMachine, Frame.State.memoryExpansionCost,
    Machine.popToNat, Machine.readMemory, Machine.memoryExpansionCost, Memory.read, Machine.pop,
    hs, hc, Machine.chargeGas, safeSub, hg, bind, Except.bind, pure, Except.pure, ↓reduceIte]

theorem run_keccak256 {s : Frame.State} {i n : U256} {rest : List U256} {c : Nat} {f : Func}
    (hs : s.machine.stack = i :: n :: rest)
    (hc : Gas.keccak256 + Gas.keccak256Word * ceilDiv n.toNat 32 +
      (calculateMemoryGasCost
        (memorySizeAfterAccesses s.machine.memory.size [(i.toNat, n.toNat)]) -
          calculateMemoryGasCost s.machine.memory.size) = c)
    (hg : c ≤ s.machine.gasLeft) (hr : rest.length < 1024)
    (k : Func.RunExact fs ctx { s with machine := { s.machine with
      stack := (s.machine.memory.read i.toNat n.toNat).1.keccak :: rest,
      gasLeft := s.machine.gasLeft - c,
      memory := s.machine.memory.extend i.toNat n.toNat } } f e) :
    Func.RunExact fs ctx s (.next (.plain .keccak256) f) e := by
  refine .nextStep (fun pc => ?_) k
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    MemoryRow.step, Frame.State.liftMachine, NextOp.size, Machine.popWords, Machine.pop,
    hs, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, MemoryEffect.ranges,
    MemoryEffect.apply_digest, Memory.read, Machine.memoryExpansionCost, hc, Machine.chargeGas,
    safeSub, hg, ↓reduceIte, Machine.push, hr, Step.ofHalt]

theorem run_sload {s : Frame.State} {kWord : U256} {rest : List U256} {f : Func}
    (hacc : ctx.block.rules.access = .eip2929)
    (hs : s.machine.stack = kWord :: rest)
    (hg : Gas.coldSloadCost ≤ s.machine.gasLeft) (hr : rest.length < 1024)
    (k : ∀ s' acc, (acc = Gas.warmStorageReadCost ∨ acc = Gas.coldSloadCost) →
      s'.machine.stack = (Jaune.State.get s.world.state ctx.recipient).storage.get kWord :: rest →
      s'.machine.memory = s.machine.memory →
      s'.machine.gasLeft = s.machine.gasLeft - acc →
      s'.world = s.world →
      Func.RunExact fs ctx s' f e) :
    Func.RunExact fs ctx s (.next (.plain .sload) f) e := by
  have hwarm : Gas.warmStorageReadCost ≤ s.machine.gasLeft := Nat.le_trans (by decide) hg
  by_cases hk : ((ctx.recipient, kWord) : Address × U256) ∈ s.accessedStorageKeys
  · let s' := (Frame.State.recordStorageRead ctx.block.rules ctx.recipient kWord
      { s with machine := { s.machine with
        stack := (Jaune.State.get s.world.state ctx.recipient).storage.get kWord :: rest,
        gasLeft := s.machine.gasLeft - Gas.warmStorageReadCost } })
    refine .nextStep (s' := s') (fun pc => ?_) (k s' Gas.warmStorageReadCost (.inl rfl) rfl rfl rfl rfl)
    simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
      ReadRow.step, ReadTarget.pop, ReadPrice.quote, ReadResult.finish, ReadTarget.readKey,
      Frame.State.liftRead, Frame.State.readView, Frame.State.applyReadTouch, NextOp.size, hacc, hk,
      Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub, hwarm, ↓reduceIte,
      Machine.push, hr, Step.ofHalt, Bool.not_true, Bool.false_eq_true, s']
  · let s' := (Frame.State.recordStorageRead ctx.block.rules ctx.recipient kWord
      ({ s with machine := { s.machine with
        stack := (Jaune.State.get s.world.state ctx.recipient).storage.get kWord :: rest,
        gasLeft := s.machine.gasLeft - Gas.coldSloadCost } }.addAccessedStorageKey ctx.recipient kWord))
    refine .nextStep (s' := s') (fun pc => ?_) (k s' Gas.coldSloadCost (.inr rfl) rfl rfl rfl rfl)
    simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
      ReadRow.step, ReadTarget.pop, ReadPrice.quote, ReadResult.finish, ReadTarget.readKey,
      Frame.State.liftRead, Frame.State.readView, Frame.State.applyReadTouch, NextOp.size, hacc, hk,
      Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub, hg, ↓reduceIte,
      Machine.push, hr, Step.ofHalt, Bool.not_true, Bool.false_eq_true, s']

theorem run_sstore {s : Frame.State} {kWord vWord : U256} {rest : List U256} {f : Func}
    (hf : WalkRules ctx.block.fork)
    (hst : ctx.isStatic = false)
    (hs : s.machine.stack = kWord :: vWord :: rest)
    (hg : 22100 ≤ s.machine.gasLeft)
    (k : ∀ s' cost, cost ≤ 22100 →
      s'.machine.stack = rest →
      s'.machine.memory = s.machine.memory →
      s'.machine.gasLeft = s.machine.gasLeft - cost →
      s'.world = sstoreWorld s.world ctx.recipient kWord vWord →
      Func.RunExact fs ctx s' f e) :
    Func.RunExact fs ctx s (.next (.plain .sstore) f) e := by
  have hsg : ctx.block.rules.stateGas = none := hf.noStateGas
  have hacc : ctx.block.rules.access = .eip2929 := hf.access
  have hss : ctx.block.rules.sstore = istanbulSstore := hf.sstore
  have hcost := sstoreCost_le
    (decide ((ctx.recipient, kWord) ∉ s.accessedStorageKeys)) vWord
    (s.originalStorageValue ctx.tx.originalState ctx.recipient kWord)
    (s.storageValue ctx.recipient kWord)
  have hC := Nat.le_trans hcost hg
  have hsentry : ¬ s.machine.gasLeft < Gas.callStipend + 1 := by
    unfold Gas.callStipend; omega
  have hex : ∃ s' cost, cost ≤ 22100 ∧
      (∀ pc, PlainOp.stepCore pc ctx s .sstore = .ok s') ∧
      s'.machine.stack = rest ∧ s'.machine.memory = s.machine.memory ∧
      s'.machine.gasLeft = s.machine.gasLeft - cost ∧
      s'.world = sstoreWorld s.world ctx.recipient kWord vWord := by
    have h0 : ∃ s' cost, cost ≤ 22100 ∧
        PlainOp.stepCore 0 ctx s .sstore = .ok s' ∧
        s'.machine.stack = rest ∧ s'.machine.memory = s.machine.memory ∧
        s'.machine.gasLeft = s.machine.gasLeft - cost ∧
        s'.world = sstoreWorld s.world ctx.recipient kWord vWord := by
      refine ⟨?s, _, hcost, ?h1, ?h2⟩
      case h1 =>
        simp only [PlainOp.stepCore, PlainOp.family, Family.step,
          SstoreRow.step, SstoreRow.ofRules, Frame.State.liftStore, Frame.State.slotView, hsg, hacc,
          hss, hst, Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub,
          ↓reduceIte, Bool.true_and, Bool.false_eq_true, Bool.not_false,
          Bool.and_false, show istanbulSstore.stipendSentry = true from rfl,
          show istanbulSstore.netMetering = true from rfl, Machine.creditStateGasRefund, Nat.zero_min,
          Nat.add_zero, Nat.sub_zero, hsentry, hC, Machine.chargeStateGas, Nat.zero_le]
        rfl
      case h2 =>
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [Frame.State.applyStoreTouch_machine]
        · rw [Frame.State.applyStoreTouch_machine]
        · rw [Frame.State.applyStoreTouch_machine]
        · cases decide ((ctx.recipient, kWord) ∉ s.accessedStorageKeys) <;> rfl
    obtain ⟨s', cost, hc, hstep0, hstk, hmem, hgas, hw⟩ := h0
    refine ⟨s', cost, hc, fun pc => ?_, hstk, hmem, hgas, hw⟩
    simpa only [PlainOp.stepCore, PlainOp.family, Family.step] using hstep0
  obtain ⟨s', cost, hcost', hcore, hstk, hmem, hgas, hw⟩ := hex
  refine .nextStep (fun pc => ?_) (k s' cost hcost' hstk hmem hgas hw)
  simp only [NextOp.step, PlainOp.step, hcore pc, Step.ofHalt, NextOp.size]

end StepCombinators

end Blanc.NativePilot.Compiler
