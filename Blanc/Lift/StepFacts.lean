import Blanc.Lift.MemFacts
import Blanc.Lift.Sound
import Jaune.MessageCall.KeccakFacts
import Jaune.MessageCall.MemoryAccounting
import Jaune.MessageCall.StaticcallEffects

/-!
# Instruction step inversion over `NextOp.Run`

Reusable effect lemmas extracted from Jaune's family laws (`WordRow.step_ok`, `ShuffleRow.step_ok`,
`MemoryRow.step_ok`, `MemoryEffect.apply_digest`, `ReadRow.step_ok`, `LogRow.step_ok`,
`SstoreRow.step_ok`, `TstoreRow.step_ok`, `NextOp.call_run_effects`) for walking lifted bytecode
along `SFunc.RunSpine`.
-/

namespace Blanc.Lift

open Jaune

/-! ### `Burn` and `PopBurn` preservation -/

theorem Burn.memory_eq {s s' : Frame.State} (h : Burn s s') : s'.memory = s.memory :=
  h.machine.memory.symm

private theorem world_eq_of_related_eq {w w' : World} (h : World.Related {} w w') : w' = w := by
  rcases w with ⟨a, b, c⟩
  rcases w' with ⟨a', b', c'⟩
  have h1 : a = a' := h.state
  have h2 : b = b' := h.transientStorage
  have h3 : c = c' := h.storageWrites
  subst h1 h2 h3
  rfl

theorem Burn.world_eq {s s' : Frame.State} (h : Burn s s') : s'.world = s.world :=
  world_eq_of_related_eq h.world

theorem Burn.stack_eq {s s' : Frame.State} (h : Burn s s') : s'.stack = s.stack :=
  h.machine.stack.symm

theorem PopBurn.memory_eq {xs : List U256} {s s' : Frame.State} (h : PopBurn xs s s') :
    s'.memory = s.memory :=
  h.machine.memory.symm

theorem PopBurn.world_eq {xs : List U256} {s s' : Frame.State} (h : PopBurn xs s s') :
    s'.world = s.world :=
  world_eq_of_related_eq h.world

theorem PopBurn.stack_eq {xs : List U256} {s s' : Frame.State} (h : PopBurn xs s s') :
    s.stack = xs ++ s'.stack :=
  h.machine.stack

/-! ### Word operations -/

theorem step_push {ctx : CallContext} {s s' : Frame.State} {bs : Bytes} {hb : bs.length ≤ 32}
    (run : NextOp.Run ctx s (.push bs hb) s') :
    s'.stack = bs.toU256 :: s.stack ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  have nr := NodeRun.of_nextOpRun run
  refine ⟨nodeRun_push nr, ?_⟩
  cases nr with
  | next _ h =>
    obtain ⟨m, hm, rfl⟩ := liftMachine_ok (ofHalt_next h).1
    obtain ⟨_, _, _, _, -, -, hmem, _, _⟩ := WordRow.step_ok hm
    exact ⟨hmem, rfl⟩
  | callDone _ h => exact absurd h ofHalt_ne_spawn
  | callRan _ h => exact absurd h ofHalt_ne_spawn

theorem step_word_ok {ctx : CallContext} {s s' : Frame.State} {op : PlainOp} {row : WordRow}
    (hf : PlainOp.family op = .word row) (run : NextOp.Run ctx s (.plain op) s') :
    ∃ pc args rest,
      s.stack = Words.toList row.arity args ++ rest ∧
      s'.memory = s.memory ∧ s'.world = s.world ∧
      s'.stack = (match row.result with
        | none => rest
        | some f => f args ⟨⟨pc, ctx⟩, s.memory.size, s.machine.returnData, s'.gasLeft⟩ :: rest) := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, hf, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, args, rest, hs, _, hout, hmem, _, _⟩ := WordRow.step_ok hm
  exact ⟨pc, args, rest, hs, hmem, rfl, by rw [withMachine_stack, hout]; rfl⟩

theorem step_caller {ctx : CallContext} {s s' : Frame.State}
    (run : NextOp.Run ctx s (.plain .caller) s') :
    s'.stack = ctx.caller.toU256 :: s.stack ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, args, rest, hs, hmem, hworld, hout⟩ := step_word_ok (op := .caller) rfl run
  dsimp only [WordRow.context, Words.toList] at hs hout
  rw [List.nil_append] at hs
  rw [← hs] at hout
  exact ⟨hout, hmem, hworld⟩

theorem step_address {ctx : CallContext} {s s' : Frame.State}
    (run : NextOp.Run ctx s (.plain .address) s') :
    s'.stack = ctx.recipient.toU256 :: s.stack ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, args, rest, hs, hmem, hworld, hout⟩ := step_word_ok (op := .address) rfl run
  dsimp only [WordRow.context, Words.toList] at hs hout
  rw [List.nil_append] at hs
  rw [← hs] at hout
  exact ⟨hout, hmem, hworld⟩

theorem step_callvalue {ctx : CallContext} {s s' : Frame.State}
    (run : NextOp.Run ctx s (.plain .callvalue) s') :
    s'.stack = ctx.value :: s.stack ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, args, rest, hs, hmem, hworld, hout⟩ := step_word_ok (op := .callvalue) rfl run
  dsimp only [WordRow.context, Words.toList] at hs hout
  rw [List.nil_append] at hs
  rw [← hs] at hout
  exact ⟨hout, hmem, hworld⟩

theorem step_calldatasize {ctx : CallContext} {s s' : Frame.State}
    (run : NextOp.Run ctx s (.plain .calldatasize) s') :
    s'.stack = ctx.calldata.length.toU256 :: s.stack ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, args, rest, hs, hmem, hworld, hout⟩ := step_word_ok (op := .calldatasize) rfl run
  dsimp only [WordRow.context, Words.toList] at hs hout
  rw [List.nil_append] at hs
  rw [← hs] at hout
  exact ⟨hout, hmem, hworld⟩

theorem step_returndatasize {ctx : CallContext} {s s' : Frame.State}
    (run : NextOp.Run ctx s (.plain .returndatasize) s') :
    s'.stack = s.machine.returnData.length.toU256 :: s.stack ∧
      s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, args, rest, hs, hmem, hworld, hout⟩ := step_word_ok (op := .returndatasize) rfl run
  dsimp only [WordRow.context, Words.toList] at hs hout
  rw [List.nil_append] at hs
  rw [← hs] at hout
  exact ⟨hout, hmem, hworld⟩

theorem step_gas {ctx : CallContext} {s s' : Frame.State}
    (run : NextOp.Run ctx s (.plain .gas) s') :
    s'.stack = s'.gasLeft.toU256 :: s.stack ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, args, rest, hs, hmem, hworld, hout⟩ := step_word_ok (op := .gas) rfl run
  dsimp only [WordRow.context, Words.toList] at hs hout
  rw [List.nil_append] at hs
  rw [← hs] at hout
  exact ⟨hout, hmem, hworld⟩

theorem step_pop {ctx : CallContext} {s s' : Frame.State} {x : U256} {rest : List U256}
    (hs : s.stack = x :: rest) (run : NextOp.Run ctx s (.plain .pop) s') :
    s'.stack = rest ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, args, rest', hs', hmem, hworld, hout⟩ := step_word_ok (op := .pop) rfl run
  dsimp only [Words.toList, List.cons_append, List.nil_append] at hs'
  have heq : x :: rest = args :: rest' := hs.symm.trans hs'
  obtain ⟨_, rfl⟩ := List.cons.inj heq
  exact ⟨hout, hmem, hworld⟩

theorem step_unary {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {f : U256 → U256} {cost : Nat} (hf : PlainOp.family op = .word (.unary f cost))
    {x : U256} {rest : List U256} (hs : s.stack = x :: rest)
    (run : NextOp.Run ctx s (.plain op) s') :
    s'.stack = f x :: rest ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, a, rest', hs', hmem, hworld, hout⟩ := step_word_ok hf run
  dsimp only [WordRow.unary, Words.toList] at hs' hout
  change s.stack = a :: rest' at hs'
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hs'
  exact ⟨hout, hmem, hworld⟩

theorem step_calldataload {ctx : CallContext} {s s' : Frame.State} {x : U256} {rest : List U256}
    (hs : s.stack = x :: rest) (run : NextOp.Run ctx s (.plain .calldataload) s') :
    s'.stack = Bytes.toU256 (ctx.calldata.sliceD x.toNat 32 0) :: rest ∧
      s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, a, rest', hs', hmem, hworld, hout⟩ := step_word_ok (op := .calldataload) rfl run
  dsimp only [Words.toList] at hs' hout
  change s.stack = a :: rest' at hs'
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hs'
  exact ⟨hout, hmem, hworld⟩

theorem step_binary {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {f : U256 → U256 → U256} {cost : Nat} (hf : PlainOp.family op = .word (.binary f cost))
    {x y : U256} {rest : List U256} (hs : s.stack = x :: y :: rest)
    (run : NextOp.Run ctx s (.plain op) s') :
    s'.stack = f x y :: rest ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, args, rest', hs', hmem, hworld, hout⟩ := step_word_ok hf run
  rcases args with ⟨a, b⟩
  simp only [WordRow.binary, Words.toList, List.cons_append, List.nil_append] at hs' hout
  rw [hs] at hs'
  obtain ⟨rfl, hyb⟩ := List.cons.inj hs'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hyb
  exact ⟨hout, hmem, hworld⟩

theorem step_binary_shift {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {f : U256 → U256 → U256} {cost : Nat}
    (hf : PlainOp.family op = .word { WordRow.binary f cost with available := OpcodeRules.shifts })
    {x y : U256} {rest : List U256} (hs : s.stack = x :: y :: rest)
    (run : NextOp.Run ctx s (.plain op) s') :
    s'.stack = f x y :: rest ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, args, rest', hs', hmem, hworld, hout⟩ := step_word_ok hf run
  rcases args with ⟨a, b⟩
  simp only [WordRow.binary, Words.toList, List.cons_append, List.nil_append] at hs' hout
  rw [hs] at hs'
  obtain ⟨rfl, hyb⟩ := List.cons.inj hs'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hyb
  exact ⟨hout, hmem, hworld⟩

theorem step_ternary {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {f : U256 → U256 → U256 → U256} {cost : Nat} (hf : PlainOp.family op = .word (.ternary f cost))
    {x y z : U256} {rest : List U256} (hs : s.stack = x :: y :: z :: rest)
    (run : NextOp.Run ctx s (.plain op) s') :
    s'.stack = f x y z :: rest ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, args, rest', hs', hmem, hworld, hout⟩ := step_word_ok hf run
  rcases args with ⟨a, b, c⟩
  simp only [WordRow.ternary, Words.toList, List.cons_append, List.nil_append] at hs' hout
  rw [hs] at hs'
  obtain ⟨rfl, hyb⟩ := List.cons.inj hs'
  obtain ⟨rfl, hzc⟩ := List.cons.inj hyb
  obtain ⟨rfl, rfl⟩ := List.cons.inj hzc
  exact ⟨hout, hmem, hworld⟩

/-! ### Shuffle operations -/

theorem step_dup {ctx : CallContext} {s s' : Frame.State} {i : Fin 16} {v : U256}
    (hv : s.stack[i.val]? = some v) (run : NextOp.Run ctx s (.plain (.dup i)) s') :
    s'.stack = v :: s.stack ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, _, sh', stack, hrow, happ, _, rfl⟩ := ShuffleRow.step_ok hm
  simp only [Option.some.injEq] at hrow
  subst hrow
  simp only [Shuffle.apply, hv, Option.map_some, Option.some.injEq] at happ
  exact ⟨by rw [withMachine_stack, ← happ], rfl, rfl⟩

theorem step_swap {ctx : CallContext} {s s' : Frame.State} {i : Fin 16} {x y : U256}
    {xs : List U256} (hs : s.stack = x :: xs) (hy : xs[i.val]? = some y)
    (run : NextOp.Run ctx s (.plain (.swap i)) s') :
    s'.stack = y :: xs.set i.val x ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, _, sh', stack, hrow, happ, _, rfl⟩ := ShuffleRow.step_ok hm
  simp only [Option.some.injEq] at hrow
  subst hrow
  change Shuffle.apply (.swap i.val) s.machine.stack = some stack at happ
  have hmstack : s.machine.stack = x :: xs := hs
  rw [hmstack] at happ
  simp only [Shuffle.apply, Jaune.List.swap, Option.bind_eq_bind, hy, Option.bind_some,
    Option.some.injEq] at happ
  exact ⟨by rw [withMachine_stack, ← happ], rfl, rfl⟩

/-! ### Memory operations -/

theorem step_mload {ctx : CallContext} {s s' : Frame.State} {i : U256} {rest : List U256}
    (hs : s.stack = i :: rest) (run : NextOp.Run ctx s (.plain .mload) s') :
    s'.stack = s.memory.wordAt i.toNat :: rest ∧
      s'.memory.ByteEq s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, args, rest', pushed, hs', _, happ, hout, _⟩ := MemoryRow.step_ok hm
  dsimp only [Words.toList] at hs'
  change s.stack = args :: rest' at hs'
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hs'
  simp only [MemoryEffect.apply, Option.some.injEq, Prod.mk.injEq] at happ
  obtain ⟨hmem, hp⟩ := happ
  subst hp
  exact ⟨by rw [withMachine_stack, hout]; rfl,
    fun j => by simp only [Frame.State.memory, Frame.State.withMachine_machine, ← hmem]; rfl, rfl⟩

theorem step_mstore {ctx : CallContext} {s s' : Frame.State} {i x : U256} {rest : List U256}
    (hs : s.stack = i :: x :: rest) (run : NextOp.Run ctx s (.plain .mstore) s') :
    s'.stack = rest ∧ s'.memory = s.memory.write i.toNat x.toBytes ∧ s'.world = s.world := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, args, rest', pushed, hs', _, happ, hout, _⟩ := MemoryRow.step_ok hm
  rcases args with ⟨a, b⟩
  change s.stack = a :: b :: rest' at hs'
  rw [hs] at hs'
  obtain ⟨rfl, hbr⟩ := List.cons.inj hs'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hbr
  simp only [MemoryEffect.apply, Option.some.injEq, Prod.mk.injEq] at happ
  obtain ⟨hmem, hp⟩ := happ
  subst hp
  exact ⟨by rw [withMachine_stack, hout]; rfl,
    by simp only [Frame.State.memory, Frame.State.withMachine_machine, ← hmem], rfl⟩

theorem step_keccak256 {ctx : CallContext} {s s' : Frame.State} {i sz : U256} {rest : List U256}
    (hs : s.stack = i :: sz :: rest) (run : NextOp.Run ctx s (.plain .keccak256) s') :
    s'.stack = (s.memory.read i.toNat sz.toNat).1.keccak :: rest ∧
      s'.memory.ByteEq s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, args, rest', pushed, hs', _, happ, hout, _⟩ := MemoryRow.step_ok hm
  rcases args with ⟨a, b⟩
  change s.stack = a :: b :: rest' at hs'
  rw [hs] at hs'
  obtain ⟨rfl, hbr⟩ := List.cons.inj hs'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hbr
  rw [MemoryEffect.apply_digest] at happ
  simp only [Option.some.injEq, Prod.mk.injEq] at happ
  obtain ⟨hmem, hp⟩ := happ
  subst hp
  exact ⟨by rw [withMachine_stack, hout]; rfl,
    fun j => by simp only [Frame.State.memory, Frame.State.withMachine_machine, ← hmem]; rfl, rfl⟩

theorem step_returndatacopy {ctx : CallContext} {s s' : Frame.State} {d o sz : U256}
    {rest : List U256} (hs : s.stack = d :: o :: sz :: rest)
    (run : NextOp.Run ctx s (.plain .returndatacopy) s') :
    s'.stack = rest ∧
      s'.memory = s.memory.write d.toNat (s.machine.returnData.sliceD o.toNat sz.toNat 0) ∧
      s'.world = s.world := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, args, rest', pushed, hs', _, happ, hout, _⟩ := MemoryRow.step_ok hm
  rcases args with ⟨a, b, c⟩
  change s.stack = a :: b :: c :: rest' at hs'
  rw [hs] at hs'
  obtain ⟨rfl, hbc⟩ := List.cons.inj hs'
  obtain ⟨rfl, hcr⟩ := List.cons.inj hbc
  obtain ⟨rfl, rfl⟩ := List.cons.inj hcr
  simp only [MemoryEffect.apply] at happ
  split at happ
  · cases happ
  · simp only [Option.some.injEq, Prod.mk.injEq] at happ
    obtain ⟨hmem, hp⟩ := happ
    subst hp
    exact ⟨by rw [withMachine_stack, hout]; rfl,
      by simp only [Frame.State.memory, Frame.State.withMachine_machine, ← hmem], rfl⟩

theorem step_calldatacopy {ctx : CallContext} {s s' : Frame.State} {d o sz : U256}
    {rest : List U256} (hs : s.stack = d :: o :: sz :: rest)
    (run : NextOp.Run ctx s (.plain .calldatacopy) s') :
    s'.stack = rest ∧
      s'.memory = s.memory.write d.toNat (ctx.calldata.sliceD o.toNat sz.toNat 0) ∧
      s'.world = s.world := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, args, rest', pushed, hs', _, happ, hout, _⟩ := MemoryRow.step_ok hm
  rcases args with ⟨a, b, c⟩
  change s.stack = a :: b :: c :: rest' at hs'
  rw [hs] at hs'
  obtain ⟨rfl, hbc⟩ := List.cons.inj hs'
  obtain ⟨rfl, hcr⟩ := List.cons.inj hbc
  obtain ⟨rfl, rfl⟩ := List.cons.inj hcr
  simp only [MemoryEffect.apply, Option.some.injEq, Prod.mk.injEq] at happ
  obtain ⟨hmem, hp⟩ := happ
  subst hp
  exact ⟨by rw [withMachine_stack, hout]; rfl,
    by simp only [Frame.State.memory, Frame.State.withMachine_machine, ← hmem], rfl⟩

/-! ### Read, log, store, and `CALL` operations -/

theorem step_sload {ctx : CallContext} {s s' : Frame.State} {k : U256} {rest : List U256}
    (hs : s.stack = k :: rest) (run : NextOp.Run ctx s (.plain .sload) s') :
    s'.stack = (Jaune.State.get s.world.state ctx.recipient).storage.get k :: rest ∧
      s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftRead] at h
  split at h
  · cases h
  · rename_i m t hm
    cases h
    obtain ⟨-, key, m1, hpop, -, hsg, hrd, hdone⟩ := ReadRow.step_ok hm
    obtain ⟨rest', hs', rfl⟩ := InstructionStep.pop_eq_ok hpop
    change s.stack = (key : U256) :: rest' at hs'
    rw [hs] at hs'
    obtain ⟨hkk, rfl⟩ := List.cons.inj hs'
    obtain ⟨_, _, hm1⟩ := hdone
    have hkeeps := Frame.State.applyReadTouch_keeps ctx.block.rules t (s.withMachine m)
    refine ⟨?_, ?_, hkeeps.2.1⟩
    · rw [Frame.State.stack, hkeeps.1, Frame.State.withMachine_machine, hm1]
      change (s.world.state.get ctx.recipient).storage.get (key : U256) :: rest =
        (s.world.state.get ctx.recipient).storage.get k :: rest
      rw [← hkk]
    · rw [Frame.State.memory, hkeeps.1, Frame.State.withMachine_machine, hm1]

theorem step_tload {ctx : CallContext} {s s' : Frame.State} {k : U256} {rest : List U256}
    (hs : s.stack = k :: rest) (run : NextOp.Run ctx s (.plain .tload) s') :
    s'.stack = (s.world.transientStorage.getD ctx.recipient .empty).get k :: rest ∧
      s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftRead] at h
  split at h
  · cases h
  · rename_i m t hm
    cases h
    obtain ⟨-, key, m1, hpop, -, -, -, hdone⟩ := ReadRow.step_ok hm
    obtain ⟨rest', hs', rfl⟩ := InstructionStep.pop_eq_ok hpop
    change s.stack = (key : U256) :: rest' at hs'
    rw [hs] at hs'
    obtain ⟨hkk, rfl⟩ := List.cons.inj hs'
    obtain ⟨_, _, hm1⟩ := hdone
    have hkeeps := Frame.State.applyReadTouch_keeps ctx.block.rules t (s.withMachine m)
    refine ⟨?_, ?_, hkeeps.2.1⟩
    · rw [Frame.State.stack, hkeeps.1, Frame.State.withMachine_machine, hm1]
      change (s.world.transientStorage.getD ctx.recipient .empty).get (key : U256) :: rest =
        (s.world.transientStorage.getD ctx.recipient .empty).get k :: rest
      rw [← hkk]
    · rw [Frame.State.memory, hkeeps.1, Frame.State.withMachine_machine, hm1]

theorem step_log {ctx : CallContext} {s s' : Frame.State} {n : Fin 5}
    {off sz : U256} {topics rest : List U256}
    (hs : s.stack = off :: sz :: topics ++ rest) (hlen : topics.length = n.val)
    (run : NextOp.Run ctx s (.plain (.log n)) s') :
    s'.stack = rest ∧ s'.memory.ByteEq s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftLog] at h
  split at h
  · cases h
  · rename_i m log hm
    cases h
    obtain ⟨-, off', sz', topics', rest', hs', hlen', -, -, rfl⟩ := LogRow.step_ok hm
    change s.stack = off' :: sz' :: topics' ++ rest' at hs'
    rw [hs] at hs'
    obtain ⟨rfl, hst⟩ := List.cons.inj hs'
    obtain ⟨rfl, htr⟩ := List.cons.inj hst
    have htr' := List.append_inj htr (by rw [hlen, hlen'])
    exact ⟨by simp only [Frame.State.stack, Frame.State.withSubstate_machine,
      Frame.State.withMachine_machine, htr'.2],
      fun j => by simp only [Frame.State.memory, Frame.State.withSubstate_machine,
        Frame.State.withMachine_machine]; rfl,
      rfl⟩

theorem step_sstore {ctx : CallContext} {s s' : Frame.State} {key val : U256} {rest : List U256}
    (hs : s.stack = key :: val :: rest) (run : NextOp.Run ctx s (.plain .sstore) s') :
    s'.stack = rest ∧ s'.memory = s.memory := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftStore] at h
  split at h
  · cases h
  · rename_i m t hm
    cases h
    obtain ⟨key', val', rest', -, hs', -, -, hout, hmem, -⟩ := SstoreRow.step_ok hm
    change s.stack = key' :: val' :: rest' at hs'
    rw [hs] at hs'
    obtain ⟨rfl, hvr⟩ := List.cons.inj hs'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hvr
    exact ⟨by simp only [Frame.State.stack, Frame.State.applyStoreTouch_machine,
      Frame.State.withMachine_machine, hout],
      by simp only [Frame.State.memory, Frame.State.applyStoreTouch_machine,
        Frame.State.withMachine_machine, hmem]⟩

theorem step_tstore {ctx : CallContext} {s s' : Frame.State} {key val : U256} {rest : List U256}
    (hs : s.stack = key :: val :: rest) (run : NextOp.Run ctx s (.plain .tstore) s') :
    s'.stack = rest ∧ s'.memory = s.memory := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftStore] at h
  split at h
  · cases h
  · rename_i m t hm
    cases h
    obtain ⟨key', val', rest', -, -, hs', -, rfl, -⟩ := TstoreRow.step_ok hm
    change s.stack = key' :: val' :: rest' at hs'
    rw [hs] at hs'
    obtain ⟨rfl, hvr⟩ := List.cons.inj hs'
    obtain ⟨rfl, rfl⟩ := List.cons.inj hvr
    exact ⟨by simp only [Frame.State.stack, Frame.State.applyStoreTouch_machine,
      Frame.State.withMachine_machine],
      by simp only [Frame.State.memory, Frame.State.applyStoreTouch_machine,
        Frame.State.withMachine_machine]⟩

private theorem transientStorage_getD_set (τ : TransientStorage) (a b : Address) (st : Storage) :
    (τ.set a st).getD b .empty = if a = b then st else τ.getD b .empty := by
  rw [Std.TreeMap.getD_eq_getD_getElem?, TransientStorage.getElem?_set]
  split
  · split
    · rename_i he
      exact (Std.TreeMap.eq_empty_iff_isEmpty.mpr he).symm
    · rfl
  · rw [← Std.TreeMap.getD_eq_getD_getElem?]

private theorem transientStorage_getD_setStorageValue_self (τ : TransientStorage)
    (a : Address) (k v : U256) :
    ((τ.setStorageValue a k v).getD a .empty) = (τ.getD a .empty).set k v := by
  unfold TransientStorage.setStorageValue
  rw [transientStorage_getD_set, ite_eq_left rfl]

private theorem transientStorage_getD_setStorageValue_ne (τ : TransientStorage)
    {a b : Address} (hne : a ≠ b) (k v : U256) :
    (τ.setStorageValue a k v).getD b .empty = τ.getD b .empty := by
  unfold TransientStorage.setStorageValue
  rw [transientStorage_getD_set, ite_eq_right hne]

private theorem applyStoreTouch_world_of_transient (rules : ForkRules) (recipient : Address)
    (k v : U256) (s : Frame.State) :
    (s.applyStoreTouch rules recipient { write := some (.transient k v) }).world =
      { s.world with transientStorage := s.world.transientStorage.setStorageValue recipient k v } := by
  unfold Frame.State.applyStoreTouch Frame.State.recordStorageRead Frame.State.recordAccountRead
    Frame.State.setTransientValue Frame.State.withTransientStorage Frame.State.withWorld
    Frame.State.transientStorage
  rfl

theorem step_tstore_world {ctx : CallContext} {s s' : Frame.State} {key val : U256}
    {rest : List U256} (hs : s.stack = key :: val :: rest)
    (run : NextOp.Run ctx s (.plain .tstore) s') :
    s'.stack = rest ∧ s'.memory = s.memory ∧ s'.world.state = s.world.state ∧
      (s'.world.transientStorage.getD ctx.recipient .empty).get key = val ∧
      (∀ k', k' ≠ key →
        (s'.world.transientStorage.getD ctx.recipient .empty).get k' =
          (s.world.transientStorage.getD ctx.recipient .empty).get k') ∧
      (∀ a', a' ≠ ctx.recipient →
        s'.world.transientStorage.getD a' .empty = s.world.transientStorage.getD a' .empty) := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftStore] at h
  split at h
  · cases h
  · rename_i m t hm
    have hs' := Except.ok.inj h
    subst hs'
    obtain ⟨key', val', rest', -, -, hstk, -, rfl, ht⟩ := TstoreRow.step_ok hm
    change s.stack = key' :: val' :: rest' at hstk
    rw [hs] at hstk
    obtain ⟨rfl, hvr⟩ := List.cons.inj hstk
    obtain ⟨rfl, rfl⟩ := List.cons.inj hvr
    have hw : ((s.withMachine { s.machine with stack := rest, gasLeft := s.machine.gasLeft - (TstoreRow.ofRules ctx.block.rules).gasCost }).applyStoreTouch
        ctx.block.rules ctx.recipient t).world =
        { s.world with transientStorage := s.world.transientStorage.setStorageValue ctx.recipient key val } := by
      rw [ht, applyStoreTouch_world_of_transient]
      rfl
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [Frame.State.stack, Frame.State.applyStoreTouch_machine,
        Frame.State.withMachine_machine]
    · simp only [Frame.State.memory, Frame.State.applyStoreTouch_machine,
        Frame.State.withMachine_machine]
    · rw [hw]
    · rw [hw, transientStorage_getD_setStorageValue_self]
      exact Storage.get_set_self _ _ _
    · intro k' hk'
      rw [hw, transientStorage_getD_setStorageValue_self]
      exact Storage.get_set_ne _ hk'.symm _
    · intro a' ha'
      rw [hw, transientStorage_getD_setStorageValue_ne _ ha'.symm]

private theorem applyStoreTouch_world_of_storage (rules : ForkRules) (recipient : Address)
    {touch : StoreTouch} {k v : U256} (hw : touch.write = some (.storage k v)) (s : Frame.State) :
    (s.applyStoreTouch rules recipient touch).world =
      { s.world with
        state := s.world.state.setStorageValue recipient k v
        storageWrites := s.world.storageWrites.insert (recipient, k) } := by
  unfold Frame.State.applyStoreTouch
  rcases touch with ⟨rs, wk, nr, ra, wr⟩
  dsimp only at hw ⊢
  subst hw
  cases rs <;> cases wk <;> cases nr <;> cases ra <;> rfl

theorem step_sstore_world {ctx : CallContext} {s s' : Frame.State} {key val : U256}
    {rest : List U256} (hs : s.stack = key :: val :: rest)
    (run : NextOp.Run ctx s (.plain .sstore) s') :
    s'.stack = rest ∧ s'.memory = s.memory ∧
      s'.world.transientStorage = s.world.transientStorage ∧
      (s'.world.state.get ctx.recipient).storage.get key = val ∧
      (∀ k', k' ≠ key →
        (s'.world.state.get ctx.recipient).storage.get k' =
          (s.world.state.get ctx.recipient).storage.get k') ∧
      (∀ a', a' ≠ ctx.recipient → s'.world.state.get a' = s.world.state.get a') ∧
      (∀ a', (s'.world.state.get a').balance = (s.world.state.get a').balance) := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftStore] at h
  split at h
  · cases h
  · rename_i m t hm
    have hs' := Except.ok.inj h
    subst hs'
    obtain ⟨key', val', rest', -, hstk, -, -, hout, hmem, -, -, ht⟩ := SstoreRow.step_ok hm
    change s.stack = key' :: val' :: rest' at hstk
    rw [hs] at hstk
    obtain ⟨rfl, hvr⟩ := List.cons.inj hstk
    obtain ⟨rfl, rfl⟩ := List.cons.inj hvr
    have hw : ((s.withMachine m).applyStoreTouch ctx.block.rules ctx.recipient t).world =
        { s.world with
          state := s.world.state.setStorageValue ctx.recipient key val
          storageWrites := s.world.storageWrites.insert (ctx.recipient, key) } := by
      rw [applyStoreTouch_world_of_storage _ _ (by rw [ht])]
      rfl
    have htr : ((s.withMachine m).applyStoreTouch ctx.block.rules ctx.recipient t).world.transientStorage =
        s.world.transientStorage := by
      rw [hw]
    refine ⟨by simp only [Frame.State.stack, Frame.State.applyStoreTouch_machine,
        Frame.State.withMachine_machine, hout],
      by simp only [Frame.State.memory, Frame.State.applyStoreTouch_machine,
        Frame.State.withMachine_machine, hmem],
      htr, ?_, ?_, ?_, ?_⟩
    · rw [hw]; dsimp only; rw [State.setStorageValue_get_self]; exact Storage.get_set_self _ _ _
    · intro k' hk'
      rw [hw]; dsimp only; rw [State.setStorageValue_get_self]; exact Storage.get_set_ne _ hk'.symm _
    · intro a' ha'
      rw [hw]; dsimp only; rw [State.setStorageValue_get_ne _ ha'.symm]
    · intro a'
      by_cases ha : a' = ctx.recipient
      · subst ha; rw [hw]; dsimp only; rw [State.setStorageValue_get_self]
      · rw [hw]; dsimp only; rw [State.setStorageValue_get_ne _ (Ne.symm ha)]

theorem step_call {ctx : CallContext} {s s' : Frame.State}
    {gas target value ii size oi os : U256} {rest : List U256}
    (hs : s.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (run : NextOp.Run ctx s (.message .call) s') :
    (∃ flag, s'.stack = flag :: rest) ∧
      s'.memory.AgreeOn 0 oi.toNat s.memory ∧
      (∀ j, oi.toNat + os.toNat ≤ j → s'.memory.byteAt j = s.memory.byteAt j) := by
  obtain ⟨hstack, bytes, hlen, hmem⟩ := NextOp.call_run_effects hs run
  refine ⟨hstack, ?_, ?_⟩
  · intro j _ hj2
    rw [hmem, Memory.byteAt_write_of_lt hj2, Memory.byteAt_extends]
  · intro j hj
    rw [hmem, Memory.byteAt_write_of_ge (by omega), Memory.byteAt_extends]

theorem step_call_zero_os {ctx : CallContext} {s s' : Frame.State}
    {gas target value ii size oi : U256} {rest : List U256}
    (hs : s.stack = gas :: target :: value :: ii :: size :: oi :: 0 :: rest)
    (run : NextOp.Run ctx s (.message .call) s') :
    (∃ flag, s'.stack = flag :: rest) ∧ s'.memory.ByteEq s.memory := by
  obtain ⟨hstack, h1, h2⟩ := step_call hs run
  refine ⟨hstack, fun j => ?_⟩
  by_cases hj : j < oi.toNat
  · exact h1 j (Nat.zero_le _) hj
  · exact h2 j (by have h0 : (0 : U256).toNat = 0 := rfl; rw [h0]; omega)

private theorem exec_eq_ok_of_execFueled {r : Frame.Running} {fuel : Nat} {e : Frame.Exit}
    (h : (Frame.runFueled r fuel).run = some (.ok e)) : Frame.run r = .ok e := by
  have h1 := Frame.runFueled_run_mono fuel r (Nat.le_max_left fuel (sufficientFuel r.state.machine.gasMeasure)) h
  have h2 := Frame.runFueled_run_mono (sufficientFuel r.state.machine.gasMeasure) r
    (Nat.le_max_right fuel (sufficientFuel r.state.machine.gasMeasure)) (Frame.runFueled_run_sufficientFuel r)
  rw [h1] at h2
  exact (Option.some.inj h2).symm

theorem step_call_returnData_lt {ctx : CallContext} {s s' : Frame.State}
    {gas target value ii size oi os : U256} {rest : List U256}
    (hs : s.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hn : ctx.block.rules.stateGas = none) (hsize : size.toNat < 2 ^ 160)
    (run : NextOp.Run ctx s (.message .call) s') :
    s'.returnData.length < 2 ^ 160 := by
  have hbound :=
    MessageOp.step_call_returnData_length_lt_two_pow_160_of_input_size ctx s gas target value ii
      size oi os rest hs hn hsize
  obtain ⟨pc, pc', h | ⟨child, p, r, h, hret, hr⟩⟩ := run
  · simp only [NextOp.step] at h
    rcases ho : MessageOp.step ctx s .call with ex | ⟨child, p⟩ <;> rw [ho] at h
    · rw [ho] at hbound
      cases ex <;> simp only [MessageOp.Outcome.toStep, Step.ofHalt, reduceCtorEq,
        Step.next.injEq] at h
      exact hbound s' (congrArg Except.ok h.2)
    · cases h
  · simp only [NextOp.step] at h
    rcases ho : MessageOp.step ctx s .call with ex | ⟨child', p'⟩ <;> rw [ho] at h
    · cases ex <;> cases h
    · cases h
      rw [ho] at hbound
      apply hbound s'
      cases hret with
      | done hd =>
        rw [hd]
        simp only [bind, Except.bind]
        exact hr
      | run he hcr hsettle =>
        rw [he]
        simp only [exec_eq_ok_of_execFueled hcr, bind, Except.bind, hsettle]
        exact hr

/-! ### Common word identities -/

private theorem u64_and_mask32 (x : UInt32) :
    x.toUInt64 &&& (0xffffffff : UInt64) = x.toUInt64 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and]
  have hm : (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 := rfl
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt (by rw [UInt32.toNat_toUInt64]; exact x.toBitVec.isLt)

private theorem u64_and_mask64 (x : UInt64) :
    x &&& (0xffffffffffffffff : UInt64) = x := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and]
  have hm : (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 := rfl
  rw [hm, Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt x.toBitVec.isLt

theorem Address.toU256_and_mask160 (a : Address) :
    (a.toU256 &&& Nat.toU256 (2 ^ 160 - 1)) = a.toU256 := by
  have hmask : Nat.toU256 (2 ^ 160 - 1) =
      ((0, (0xffffffff : UInt64)), ((0xffffffffffffffff : UInt64), (0xffffffffffffffff : UInt64))) :=
    rfl
  rw [hmask]
  rcases a with ⟨a1, ⟨a21, a22⟩⟩
  change (((0 : UInt64) &&& 0, a1.toUInt64 &&& (0xffffffff : UInt64)),
      (a21 &&& (0xffffffffffffffff : UInt64), a22 &&& (0xffffffffffffffff : UInt64))) =
    ((0, a1.toUInt64), (a21, a22))
  rw [u64_and_mask32 a1, u64_and_mask64 a21, u64_and_mask64 a22]
  rfl

/-- **What a `RETURN` finishes with**: the named slice of memory, and the state's own world and
substate. -/
theorem HaltOp.run_return_state {ctx : CallContext} {s : Frame.State} {oi os : U256}
    {rest : List U256} {out : Bytes} {s' : Frame.State} (hst : s.stack = oi :: os :: rest)
    (h : HaltOp.step ctx s .return_ = .ok (.finished out s')) :
    out = (s.memory.read oi.toNat os.toNat).1 ∧ s'.world = s.world ∧ s'.substate = s.substate := by
  dsimp only [HaltOp.step, Frame.Exit.catchHalt] at h
  split at h
  · cases h
  · rename_i heq
    cases h
    simp only [bind, Except.bind, pure, Except.pure, Frame.State.popToNat,
      Frame.State.liftMachineValue, Frame.State.withMachine, Machine.popToNat, Machine.pop] at heq
    have hm_stk : s.machine.stack = oi :: os :: rest := hst
    rw [hm_stk] at heq
    dsimp only at heq
    cases hcg : Frame.State.chargeGas _ {
        s with machine := { s.machine with stack := rest } } with
    | error _ => rw [hcg] at heq; cases heq
    | ok s₃ =>
      rw [hcg] at heq
      obtain ⟨m, hm_cg, hm_eq⟩ := liftMachine_ok hcg
      dsimp only [Machine.chargeGas] at hm_cg
      split at hm_cg
      · cases hm_cg
      · cases hm_cg
        rw [hm_eq] at heq
        dsimp only [Frame.State.readMemory, Machine.readMemory, Frame.State.withMachine] at heq
        cases heq
        exact ⟨rfl, rfl, rfl⟩

end Blanc.Lift
