import Blanc.Lift.AbsSound
import Blanc.Lift.EvalBase
import Blanc.Lift.GasWalk
import Blanc.Lift.StepFacts

/-!
# `Quiet` for the instructions of the instruction table

Each table family has one theorem, `Quiet.word`, `Quiet.shuffle` and `Quiet.memory`; `SLOAD` has its
own. The named facts below them are what a proof cites: the operands as `a.stack = x :: y :: S`, the
state after as a `Core`, and a price without memory growth.

* The premise `S.length < 1024` is the room for the word pushed above `S`. Only running forward
  uses it.
* Word operations go by shape: `Quiet.unary`, `Quiet.binary` and `Quiet.ternary` take the table row
  (`rfl`), `Quiet.context` a word read off the frame.
* No fact for `LOG`, `SSTORE`, `TSTORE` or `GAS`: the first three change what the evaluation keeps
  fixed, and `GAS` pushes a word that depends on the run.
-/

namespace Blanc.Lift

open Jaune

variable {W : World} {ctx : CallContext} {a : Core} {S : List U256}

/-! ## Memory size and price -/

private theorem ceil32_eq (n : Nat) : ceil32 n = 32 * ceilDiv n 32 := by
  simp only [ceilDiv]
  unfold ceil32
  split <;> split <;> omega

private theorem ceil32_ceilDiv (n : Nat) : ceilDiv (ceil32 n) 32 = ceilDiv n 32 := by
  rw [ceil32_eq]
  simp only [ceilDiv, Nat.mul_mod_right, ↓reduceIte, Nat.add_zero]
  omega

private theorem memCost_congr {m n : Nat} (words : ceilDiv m 32 = ceilDiv n 32) :
    calculateMemoryGasCost m = calculateMemoryGasCost n := by
  simp only [calculateMemoryGasCost, words]

/-- Memory after a write has cost at least what the write was charged for. -/
theorem memCost_write (m : Memory) (i : Nat) (bs : Bytes) :
    calculateMemoryGasCost (memorySizeAfterAccess m.size i bs.length) ≤
      calculateMemoryGasCost (m.write i bs).size := by
  refine Nat.le_of_eq (memCost_congr ?_)
  cases bs with
  | nil => rfl
  | cons b bs =>
    have pos : (b :: bs).length ≠ 0 := by simp only [List.length_cons]; omega
    have inside : i + (b :: bs).length ≤ m.size →
        ceilDiv (memorySizeAfterAccess m.size i (b :: bs).length) 32 = ceilDiv m.size 32 := by
      intro fits
      simp only [memorySizeAfterAccess, ite_eq_right pos, ceilDiv, Nat.max_def]
      repeat' split
      all_goals omega
    simp only [Memory.write]
    split
    · rename_i fits
      split <;> exact inside fits
    · rw [ceil32_ceilDiv]
      simp only [memorySizeAfterAccess, ite_eq_right pos, ceilDiv, Nat.max_def]
      repeat' split
      all_goals omega

/-- A write never shrinks memory. -/
theorem memSize_write (m : Memory) (i : Nat) (bs : Bytes) : m.size ≤ (m.write i bs).size := by
  cases bs with
  | nil => exact Nat.le_refl _
  | cons b bs =>
    simp only [Memory.write]
    split
    · split <;> exact Nat.le_refl _
    · change m.size ≤ ceil32 (i + (b :: bs).length)
      rw [ceil32_eq]
      simp only [ceilDiv]
      split <;> omega

private theorem effect_size {n : Fin 4} (effect : MemoryEffect n) {calldata : Bytes}
    {code : ByteArray} {data : Bytes} {args : Words n} {m m' : Memory} {pushed : Option U256}
    (h : effect.apply calldata code data args m = some (m', pushed)) :
    m.size ≤ m'.size ∧ calculateMemoryGasCost (memorySizeAfterAccesses m.size (effect.ranges args)) ≤
      calculateMemoryGasCost m'.size := by
  have written : ∀ (m : Memory) (i k : Nat) (bs : Bytes), bs.length = k →
      calculateMemoryGasCost (memorySizeAfterAccess m.size i k) ≤
        calculateMemoryGasCost (m.write i bs).size := by
    rintro m i _ bs rfl
    exact memCost_write m i bs
  cases effect with
  | copy source =>
    obtain ⟨d, o, k⟩ := args
    cases source with
    | calldata =>
      cases h
      exact ⟨memSize_write .., written _ _ _ _ (sliceD_length ..)⟩
    | code =>
      cases h
      exact ⟨memSize_write .., written _ _ _ _ (ByteArray.length_sliceD ..)⟩
    | returnData =>
      simp only [MemoryEffect.apply] at h
      split at h
      · cases h
      · cases h
        exact ⟨memSize_write .., written _ _ _ _ (sliceD_length ..)⟩
  | move =>
    obtain ⟨d, o, k⟩ := args
    cases h
    exact ⟨Nat.le_trans (memorySizeAfterAccess_ge _ _ _) (memSize_write (m.extend o.toNat k.toNat) _ _),
      written (m.extend o.toNat k.toNat) _ _ _ (memory_slice_length ..)⟩
  | storeWord =>
    obtain ⟨i, x⟩ := args
    cases h
    exact ⟨memSize_write .., written _ _ _ _ (U256.length_toBytes x)⟩
  | storeByte =>
    obtain ⟨i, x⟩ := args
    cases h
    exact ⟨memSize_write .., written _ _ 1 [x.2.2.toUInt8] rfl⟩
  | load =>
    cases h
    exact ⟨memorySizeAfterAccess_ge m.size args.toNat 32, Nat.le_refl _⟩
  | digest =>
    obtain ⟨i, k⟩ := args
    cases h
    exact ⟨memorySizeAfterAccess_ge _ _ _, Nat.le_refl _⟩

/-! ## Families -/

private theorem step_of_family {n : NextOp} {fam : Family} (is : NextOp.family? n = some fam)
    (pc : Nat) (s : Frame.State) :
    NextOp.step ⟨pc, ctx, s⟩ n = Step.ofHalt (pc + n.size) (fam.step ⟨pc, ctx, s⟩) := by
  cases n <;> cases is <;> rfl

/-- `Quiet` from a machine step: with enough gas it does not halt, and when it does not halt it
goes to `b` with the price paid. -/
private theorem Quiet.ofMachine {n : NextOp} {c : Nat} {b : Core}
    {core : Nat → Machine → Except (ExceptionalHalt × Machine) Machine}
    (is : ∀ pc s, NextOp.step ⟨pc, ctx, s⟩ n =
      Step.ofHalt (pc + n.size) (Frame.State.liftMachine (core pc) s))
    (grows : a.memory.size ≤ b.memory.size)
    (runs : ∀ pc m, m.stack = a.stack → m.memory = a.memory → m.returnData = a.returnData →
      c + b.memGas ≤ m.gasLeft + a.memGas → ∀ e, core pc m ≠ .error e)
    (effect : ∀ pc m out, m.stack = a.stack → m.memory = a.memory → m.returnData = a.returnData →
      core pc m = .ok out → out.stack = b.stack ∧ out.memory = b.memory ∧
        out.returnData = b.returnData ∧ out.stateGas = m.stateGas ∧
        m.gasLeft + a.memGas ≤ out.gasLeft + (c + calculateMemoryGasCost b.memory.size) ∧
        out.gasLeft ≤ m.gasLeft)
    (price : ∀ pc pc' m out out', core pc m = .ok out → core pc' m = .ok out' →
      m.stack = a.stack → m.memory = a.memory → m.returnData = a.returnData →
      out.gasLeft = out'.gasLeft) :
    Quiet W ctx a n c b := by
  refine ⟨grows, ?_, ?_⟩
  · intro s at_ enough
    have go : ∀ pc, ∃ out, core pc s.machine = .ok out := by
      intro pc
      cases h : core pc s.machine with
      | ok out => exact ⟨out, rfl⟩
      | error e =>
        exact (runs pc s.machine at_.stack at_.memory at_.returnData enough e h).elim
    obtain ⟨out, ok⟩ := go 0
    obtain ⟨stack, memory, data, meter, paid, less⟩ :=
      effect 0 _ _ at_.stack at_.memory at_.returnData ok
    refine ⟨s.withMachine out, ?_, ⟨stack, memory, data, at_.world⟩, ?_, less⟩
    · intro pc
      obtain ⟨out', ok'⟩ := go pc
      obtain ⟨stack', memory', data', meter', _⟩ :=
        effect pc _ _ at_.stack at_.memory at_.returnData ok'
      have gas := price pc 0 _ _ _ ok' ok at_.stack at_.memory at_.returnData
      have same : out' = out := by
        rcases out with ⟨_, _, _, _, _⟩
        rcases out' with ⟨_, _, _, _, _⟩
        cases gas
        cases stack.trans stack'.symm
        cases memory.trans memory'.symm
        cases data.trans data'.symm
        cases meter.trans meter'.symm
        rfl
      rw [is, Frame.State.liftMachine, ok', same]
      rfl
    · change s.machine.gasLeft + a.memGas ≤ out.gasLeft + calculateMemoryGasCost b.memory.size + c
      omega
  · intro s t at_ run
    cases NodeRun.of_nextOpRun run with
    | next pc h =>
      rw [is] at h
      obtain ⟨out, ok, rfl⟩ := liftMachine_ok (ofHalt_next h).1
      obtain ⟨stack, memory, data, _⟩ := effect pc _ _ at_.stack at_.memory at_.returnData ok
      exact ⟨stack, memory, data, at_.world⟩
    | callDone pc h => rw [is] at h; exact absurd h ofHalt_ne_spawn
    | callRan pc h => rw [is] at h; exact absurd h ofHalt_ne_spawn

private theorem args_unique {n : Fin 4} {args args' : Words n} {S S' : List U256}
    (same : Words.toList n args ++ S = Words.toList n args' ++ S') : args = args' ∧ S = S' := by
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases options with rfl | rfl | rfl | rfl
  · exact ⟨rfl, same⟩
  · exact List.cons.inj same
  · have first := List.cons.inj same
    have second := List.cons.inj first.2
    exact ⟨Prod.ext first.1 second.1, second.2⟩
  · have first := List.cons.inj same
    have second := List.cons.inj first.2
    have third := List.cons.inj second.2
    exact ⟨Prod.ext first.1 (Prod.ext second.1 third.1), third.2⟩

private theorem length_args {n : Fin 4} (args : Words n) : (Words.toList n args).length = n.val := by
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases options with rfl | rfl | rfl | rfl <;> rfl

/-- **The Word family.** `word` is what the row pushes, the same at every program counter and with
any gas left. -/
theorem Quiet.word {n : NextOp} {row : WordRow} (is : NextOp.family? n = some (.word row))
    (available : row.available ctx.block.rules.opcodes = true) {args : Words row.arity}
    (stack : a.stack = Words.toList row.arity args ++ S) {word : Option U256}
    (pushed : ∀ pc gas, row.result.map
      (fun f => f args ⟨⟨pc, ctx⟩, a.memory.size, a.returnData, gas⟩) = word)
    (room : S.length < 1024) :
    Quiet W ctx a n (row.cost args) { a with stack := MemoryEffect.stackAfter word S } := by
  refine Quiet.ofMachine (core := fun pc => row.step ctx.block.rules.opcodes ⟨pc, ctx⟩)
    (fun pc s => step_of_family is pc s) (Nat.le_refl _) ?_ ?_ ?_
  · rintro pc m hs hm hd enough ⟨e, out⟩ h
    have enough' : row.cost args ≤ m.gasLeft := Nat.le_of_add_le_add_right enough
    rcases WordRow.step_error h with ⟨no, _⟩ | ⟨_, short, _⟩ | ⟨args', rest, _, hs', less, _⟩ |
        ⟨args', rest, f, _, hs', _, _, full, _⟩
    · rw [available] at no; cases no
    · rw [hs, stack, List.length_append, length_args] at short; omega
    · obtain ⟨rfl, rfl⟩ := args_unique (stack.symm.trans (hs.symm.trans hs')); omega
    · obtain ⟨rfl, rfl⟩ := args_unique (stack.symm.trans (hs.symm.trans hs')); omega
  · intro pc m out hs hm hd h
    obtain ⟨_, args', rest, hs', gas, hout, hmem, meter, data⟩ := WordRow.step_ok h
    obtain ⟨rfl, rfl⟩ := args_unique (stack.symm.trans (hs.symm.trans hs'))
    refine ⟨?_, hmem.trans hm, data.trans hd, meter, ?_, by omega⟩
    · rw [hout, ← pushed pc out.gasLeft, hm, hd]
      cases row.result <;> rfl
    · change m.gasLeft + calculateMemoryGasCost a.memory.size ≤
        out.gasLeft + (row.cost args + calculateMemoryGasCost a.memory.size)
      omega
  · intro pc pc' m out out' h h' hs _ _
    obtain ⟨_, args1, rest1, hs1, gas1, _⟩ := WordRow.step_ok h
    obtain ⟨_, args2, rest2, hs2, gas2, _⟩ := WordRow.step_ok h'
    obtain ⟨rfl, rfl⟩ := args_unique (hs1.symm.trans hs2)
    omega

/-- **The Shuffle family.** -/
theorem Quiet.shuffle {n : NextOp} {row : ShuffleRow} {sh : Shuffle} {T : List U256}
    (is : NextOp.family? n = some (.shuffle row))
    (available : row.available ctx.block.rules.opcodes = true) (which : row.shuffle = some sh)
    (stack : sh.apply a.stack = some T) (room : sh.grows = true → a.stack.length < 1024) :
    Quiet W ctx a n row.cost { a with stack := T } := by
  refine Quiet.ofMachine (core := fun _ => row.step ctx.block.rules.opcodes)
    (fun pc s => step_of_family is pc s) (Nat.le_refl _) ?_ ?_ ?_
  · rintro pc m hs hm hd enough ⟨e, out⟩ h
    have enough' : row.cost ≤ m.gasLeft := Nat.le_of_add_le_add_right enough
    rcases ShuffleRow.step_error h with ⟨no, _⟩ | ⟨_, less, _⟩ | ⟨_, _, no, _⟩ |
        ⟨sh', _, _, hsh, no, _⟩ | ⟨sh', T', _, _, hsh, _, grows, full, _⟩
    · rw [available] at no; cases no
    · omega
    · rw [which] at no; cases no
    · obtain rfl := Option.some.inj (which.symm.trans hsh)
      rw [hs, stack] at no; cases no
    · obtain rfl := Option.some.inj (which.symm.trans hsh)
      have := room grows
      rw [hs] at full; omega
  · intro pc m out hs hm hd h
    obtain ⟨_, enough, sh', T', hsh, happ, _, rfl⟩ := ShuffleRow.step_ok h
    obtain rfl := Option.some.inj (which.symm.trans hsh)
    rw [hs, stack] at happ
    cases happ
    refine ⟨rfl, hm, hd, rfl, ?_, Nat.sub_le ..⟩
    change m.gasLeft + calculateMemoryGasCost a.memory.size ≤
      m.gasLeft - row.cost + (row.cost + calculateMemoryGasCost a.memory.size)
    omega
  · intro pc pc' m out out' h h' _ _ _
    cases h.symm.trans h'
    rfl

/-- **The Memory family.** The effect gives the memory `m` and what is pushed; the price is the
row's base price, and the extension is in the difference of `Core.memGas`. -/
theorem Quiet.memory {n : NextOp} {row : MemoryRow} (is : NextOp.family? n = some (.memory row))
    (available : row.available ctx.block.rules.opcodes = true) {args : Words row.arity}
    (stack : a.stack = Words.toList row.arity args ++ S) {m : Memory} {word : Option U256}
    (effect : row.effect.apply ctx.calldata ctx.code a.returnData args a.memory = some (m, word))
    (room : word ≠ none → S.length < 1024) :
    Quiet W ctx a n (row.base args) ⟨MemoryEffect.stackAfter word S, m, a.returnData⟩ := by
  obtain ⟨grows, charged⟩ := effect_size _ effect
  have more := calculateMemoryGasCost_mono
    (memorySizeAfterAccesses_ge a.memory.size (row.effect.ranges args))
  refine Quiet.ofMachine (core := fun _ => row.step ctx.block.rules.opcodes ctx)
    (fun pc s => step_of_family is pc s) grows ?_ ?_ ?_
  · rintro pc m₀ hs hm hd enough ⟨e, out⟩ h
    change row.base args + calculateMemoryGasCost m.size ≤
      m₀.gasLeft + calculateMemoryGasCost a.memory.size at enough
    have pays : row.base args + m₀.memoryExpansionCost (row.effect.ranges args) ≤ m₀.gasLeft := by
      simp only [Machine.memoryExpansionCost, hm]
      omega
    rcases MemoryRow.step_error h with ⟨no, _⟩ | ⟨_, short, _⟩ | ⟨args', rest, _, hs', less, _⟩ |
        ⟨args', rest, _, hs', _, no, _⟩ | ⟨args', rest, _, _, _, hs', _, happ, full, _⟩
    · rw [available] at no; cases no
    · rw [hs, stack, List.length_append, length_args] at short; omega
    · obtain ⟨rfl, rfl⟩ := args_unique (stack.symm.trans (hs.symm.trans hs')); omega
    · obtain ⟨rfl, rfl⟩ := args_unique (stack.symm.trans (hs.symm.trans hs'))
      rw [hm, hd, effect] at no; cases no
    · obtain ⟨rfl, rfl⟩ := args_unique (stack.symm.trans (hs.symm.trans hs'))
      rw [hm, hd, effect] at happ
      cases happ
      have := room (by simp only [ne_eq, reduceCtorEq, not_false_eq_true])
      omega
  · intro pc m₀ out hs hm hd h
    obtain ⟨_, args', rest, _, hs', gas, happ, hout, meter, data⟩ := MemoryRow.step_ok h
    obtain ⟨rfl, rfl⟩ := args_unique (stack.symm.trans (hs.symm.trans hs'))
    rw [hm, hd, effect] at happ
    simp only [Option.some.injEq, Prod.mk.injEq] at happ
    obtain ⟨hmem, rfl⟩ := happ
    refine ⟨hout, hmem.symm, data.trans hd, meter, ?_, by omega⟩
    change m₀.gasLeft + calculateMemoryGasCost a.memory.size ≤
      out.gasLeft + (row.base args + calculateMemoryGasCost m.size)
    simp only [Machine.memoryExpansionCost, hm] at gas
    omega
  · intro pc pc' m₀ out out' h h' _ _ _
    cases h.symm.trans h'
    rfl

/-! ## Words -/

/-- `PUSH1` to `PUSH32`. -/
theorem Quiet.push {bs : Bytes} {le : bs.length ≤ 32} (nonempty : bs ≠ [])
    (room : a.stack.length < 1024) :
    Quiet W ctx a (.push bs le) 3 { a with stack := bs.toU256 :: a.stack } := by
  have no : bs.isEmpty = false := by
    cases bs with
    | nil => exact (nonempty rfl).elim
    | cons => rfl
  have h := Quiet.word (W := W) (ctx := ctx) (a := a) (S := a.stack) (n := .push bs le)
    (row := NextOp.pushRow bs) (args := ()) (word := some bs.toU256) rfl
    (by simp only [NextOp.pushRow, no, Bool.not_false, Bool.true_or]) rfl (fun _ _ => rfl) room
  have cost : (NextOp.pushRow bs).cost () = 3 := by
    simp only [NextOp.pushRow, no, Bool.false_eq_true, ↓reduceIte, Gas.veryLow]
  rw [cost] at h
  exact h

/-- `PUSH0`. -/
theorem Quiet.push0 {le : ([] : Bytes).length ≤ 32}
    (on : ctx.block.rules.opcodes.push0 = true) (room : a.stack.length < 1024) :
    Quiet W ctx a (.push [] le) 2 { a with stack := 0 :: a.stack } :=
  Quiet.word (n := .push [] le) (row := NextOp.pushRow []) (args := ()) (word := some 0) rfl on rfl
    (fun _ _ => rfl) room

/-- `POP`. -/
theorem Quiet.pop {x : U256} (stack : a.stack = x :: S) (room : S.length < 1024) :
    Quiet W ctx a (.plain .pop) 2 { a with stack := S } :=
  Quiet.word (n := .plain .pop) (args := (x : U256)) (word := none) rfl rfl stack
    (fun _ _ => rfl) room

/-- A word read off the frame: `ADDRESS`, `CALLER`, `CALLVALUE`, `CALLDATASIZE`, `RETURNDATASIZE`,
`MSIZE` and the block's and transaction's words, for a table row `row`. -/
theorem Quiet.context {op : PlainOp} {c : Nat} {read : Word.View → U256} {x : U256}
    (row : PlainOp.family op = .word (.context c read))
    (reads : ∀ pc gas, read ⟨⟨pc, ctx⟩, a.memory.size, a.returnData, gas⟩ = x)
    (room : a.stack.length < 1024) :
    Quiet W ctx a (.plain op) c { a with stack := x :: a.stack } :=
  Quiet.word (n := .plain op) (row := .context c read) (args := ()) (word := some x)
    (congrArg some row) rfl rfl (fun pc gas => congrArg some (reads pc gas)) room

/-- `ADDRESS`. -/
theorem Quiet.address (room : a.stack.length < 1024) :
    Quiet W ctx a (.plain .address) 2 { a with stack := ctx.recipient.toU256 :: a.stack } :=
  Quiet.context rfl (fun _ _ => rfl) room

/-- `CALLVALUE`. -/
theorem Quiet.callvalue (room : a.stack.length < 1024) :
    Quiet W ctx a (.plain .callvalue) 2 { a with stack := ctx.value :: a.stack } :=
  Quiet.context rfl (fun _ _ => rfl) room

/-- `CALLDATASIZE`. -/
theorem Quiet.calldatasize (room : a.stack.length < 1024) :
    Quiet W ctx a (.plain .calldatasize) 2
      { a with stack := ctx.calldata.length.toU256 :: a.stack } :=
  Quiet.context rfl (fun _ _ => rfl) room

/-- `RETURNDATASIZE`. -/
theorem Quiet.returndatasize (room : a.stack.length < 1024) :
    Quiet W ctx a (.plain .returndatasize) 2
      { a with stack := a.returnData.length.toU256 :: a.stack } :=
  Quiet.context rfl (fun _ _ => rfl) room

/-- `MSIZE`. -/
theorem Quiet.msize (room : a.stack.length < 1024) :
    Quiet W ctx a (.plain .msize) 2 { a with stack := a.memory.size.toU256 :: a.stack } :=
  Quiet.context rfl (fun _ _ => rfl) room

/-- One operand: `ISZERO`, `NOT`, and `CLZ` where the fork has it. -/
theorem Quiet.unary {op : PlainOp} {f : U256 → U256} {c : Nat} {av : OpcodeRules → Bool} {x : U256}
    (row : PlainOp.family op = .word { WordRow.unary f c with available := av })
    (on : av ctx.block.rules.opcodes = true) (stack : a.stack = x :: S) (room : S.length < 1024) :
    Quiet W ctx a (.plain op) c { a with stack := f x :: S } :=
  Quiet.word (n := .plain op) (row := { WordRow.unary f c with available := av })
    (args := (x : U256)) (word := some (f x)) (congrArg some row) on stack (fun _ _ => rfl) room

/-- Two operands, `x` on top: `ADD` to `SMOD`, the comparisons, `AND`, `OR`, `XOR`, `SIGNEXTEND`,
`BYTE` and the shifts (`Quiet.exp` is apart). -/
theorem Quiet.binary {op : PlainOp} {f : U256 → U256 → U256} {c : Nat} {av : OpcodeRules → Bool}
    {x y : U256} (row : PlainOp.family op = .word { WordRow.binary f c with available := av })
    (on : av ctx.block.rules.opcodes = true) (stack : a.stack = x :: y :: S)
    (room : S.length < 1024) :
    Quiet W ctx a (.plain op) c { a with stack := f x y :: S } :=
  Quiet.word (n := .plain op) (row := { WordRow.binary f c with available := av })
    (args := ((x, y) : U256 × U256)) (word := some (f x y)) (congrArg some row) on stack
    (fun _ _ => rfl) room

/-- Three operands: `ADDMOD` and `MULMOD`. -/
theorem Quiet.ternary {op : PlainOp} {f : U256 → U256 → U256 → U256} {c : Nat} {x y z : U256}
    (row : PlainOp.family op = .word (WordRow.ternary f c)) (stack : a.stack = x :: y :: z :: S)
    (room : S.length < 1024) :
    Quiet W ctx a (.plain op) c { a with stack := f x y z :: S } :=
  Quiet.word (n := .plain op) (row := WordRow.ternary f c) (args := ((x, y, z) : U256 × U256 × U256))
    (word := some (f x y z)) (congrArg some row) rfl stack (fun _ _ => rfl) room

/-- `CLZ`, from Osaka on. -/
theorem Quiet.clz {x : U256} (on : ctx.block.rules.opcodes.clz = true) (stack : a.stack = x :: S)
    (room : S.length < 1024) :
    Quiet W ctx a (.plain .clz) 5 { a with stack := (U256.leadingZeros x).toU256 :: S } :=
  Quiet.unary (op := .clz) (f := fun x => (U256.leadingZeros x).toU256) (av := OpcodeRules.clz) rfl
    on stack room

/-- `EXP`, priced by the bytes of the exponent. -/
theorem Quiet.exp {x y : U256} (stack : a.stack = x :: y :: S) (room : S.length < 1024) :
    Quiet W ctx a (.plain .exp) (Gas.exp + Gas.expByte * y.significantByteCount)
      { a with stack := U256.exp x y :: S } :=
  Quiet.word (n := .plain .exp) (args := ((x, y) : U256 × U256)) (word := some (U256.exp x y))
    rfl rfl stack (fun _ _ => rfl) room

/-- `CALLDATALOAD`. -/
theorem Quiet.calldataload {i : U256} (stack : a.stack = i :: S) (room : S.length < 1024) :
    Quiet W ctx a (.plain .calldataload) 3
      { a with stack := Bytes.toU256 (ctx.calldata.sliceD i.toNat 32 0) :: S } :=
  Quiet.word (n := .plain .calldataload) (args := (i : U256))
    (word := some (Bytes.toU256 (ctx.calldata.sliceD i.toNat 32 0))) rfl rfl stack
    (fun _ _ => rfl) room

/-! ## Shuffles -/

/-- `DUP1` to `DUP16`: `i` counts from 0 at the top. -/
theorem Quiet.dup {i : Fin 16} {x : U256} (at_ : a.stack[i.val]? = some x)
    (room : a.stack.length < 1024) :
    Quiet W ctx a (.plain (.dup i)) 3 { a with stack := x :: a.stack } :=
  Quiet.shuffle (n := .plain (.dup i)) (sh := .dup i.val) rfl rfl rfl
    (by simp only [Shuffle.apply, at_, Option.map_some]) (fun _ => room)

/-- `SWAP1` to `SWAP16`: the top and the word `i + 1` below it. -/
theorem Quiet.swap {i : Fin 16} {T : List U256} (swapped : Jaune.List.swap a.stack i.val = some T) :
    Quiet W ctx a (.plain (.swap i)) 3 { a with stack := T } :=
  Quiet.shuffle (n := .plain (.swap i)) (sh := .swap i.val) rfl rfl rfl swapped
    (fun grows => (Bool.false_ne_true grows).elim)

/-! ## Memory -/

/-- `KECCAK256`: the digest of the range, and memory extended over it. The evaluation rule
`keccak` also records the bytes. -/
theorem Quiet.keccak256 {off size : U256} (stack : a.stack = off :: size :: S)
    (room : S.length < 1024) :
    Quiet W ctx a (.plain .keccak256) (30 + 6 * ceilDiv size.toNat 32)
      { a with
        stack := (a.memory.read off.toNat size.toNat).1.keccak :: S
        memory := a.memory.extend off.toNat size.toNat } :=
  Quiet.memory (n := .plain .keccak256) (args := ((off, size) : U256 × U256)) rfl rfl stack
    (MemoryEffect.apply_digest _ _ _ off size a.memory) (fun _ => room)

/-- `MLOAD`. -/
theorem Quiet.mload {i : U256} (stack : a.stack = i :: S) (room : S.length < 1024) :
    Quiet W ctx a (.plain .mload) 3
      { a with
        stack := Bytes.toU256 (a.memory.read i.toNat 32).1 :: S
        memory := a.memory.extend i.toNat 32 } :=
  Quiet.memory (n := .plain .mload) (args := (i : U256)) rfl rfl stack rfl (fun _ => room)

/-- `MSTORE`. -/
theorem Quiet.mstore {i x : U256} (stack : a.stack = i :: x :: S) :
    Quiet W ctx a (.plain .mstore) 3
      { a with stack := S, memory := a.memory.write i.toNat x.toBytes } :=
  Quiet.memory (n := .plain .mstore) (args := ((i, x) : U256 × U256)) rfl rfl stack rfl
    (fun no => (no rfl).elim)

/-- `MSTORE8`: the low byte. -/
theorem Quiet.mstore8 {i x : U256} (stack : a.stack = i :: x :: S) :
    Quiet W ctx a (.plain .mstore8) 3
      { a with stack := S, memory := a.memory.write i.toNat [x.2.2.toUInt8] } :=
  Quiet.memory (n := .plain .mstore8) (args := ((i, x) : U256 × U256)) rfl rfl stack rfl
    (fun no => (no rfl).elim)

/-- `CALLDATACOPY`: destination, source, size; zeros past the end. -/
theorem Quiet.calldatacopy {d i n : U256} (stack : a.stack = d :: i :: n :: S) :
    Quiet W ctx a (.plain .calldatacopy) (3 + 3 * ceilDiv n.toNat 32)
      { a with
        stack := S
        memory := a.memory.write d.toNat (ctx.calldata.sliceD i.toNat n.toNat 0) } :=
  Quiet.memory (n := .plain .calldatacopy) (args := ((d, i, n) : U256 × U256 × U256)) rfl rfl stack
    rfl (fun no => (no rfl).elim)

/-- `CODECOPY`: destination, source, size; `STOP` past the end. -/
theorem Quiet.codecopy {d i n : U256} (stack : a.stack = d :: i :: n :: S) :
    Quiet W ctx a (.plain .codecopy) (3 + 3 * ceilDiv n.toNat 32)
      { a with
        stack := S
        memory := a.memory.write d.toNat
          (ctx.code.sliceD i.toNat n.toNat (HaltOp.toUInt8 .stop)) } :=
  Quiet.memory (n := .plain .codecopy) (args := ((d, i, n) : U256 × U256 × U256)) rfl rfl stack
    rfl (fun no => (no rfl).elim)

/-- `RETURNDATACOPY` inside the return data. (Past its end the instruction halts:
`SFunc.Eval` has no rule for that, so a proof must show the bound.) -/
theorem Quiet.returndatacopy {d i n : U256} (stack : a.stack = d :: i :: n :: S)
    (inside : i.toNat + n.toNat ≤ a.returnData.length) :
    Quiet W ctx a (.plain .returndatacopy) (3 + 3 * ceilDiv n.toNat 32)
      { a with
        stack := S
        memory := a.memory.write d.toNat (a.returnData.sliceD i.toNat n.toNat 0) } :=
  Quiet.memory (n := .plain .returndatacopy) (args := ((d, i, n) : U256 × U256 × U256)) rfl rfl
    stack (ite_eq_right (Nat.not_lt.mpr inside)) (fun no => (no rfl).elim)

/-- `MCOPY`: destination, source, size. -/
theorem Quiet.mcopy {d i n : U256} (on : ctx.block.rules.opcodes.mcopy = true)
    (stack : a.stack = d :: i :: n :: S) :
    Quiet W ctx a (.plain .mcopy) (3 + 3 * ceilDiv n.toNat 32)
      { a with
        stack := S
        memory := (a.memory.extend i.toNat n.toNat).write d.toNat
          (a.memory.read i.toNat n.toNat).1 } :=
  Quiet.memory (n := .plain .mcopy) (args := ((d, i, n) : U256 × U256 × U256)) rfl on stack rfl
    (fun no => (no rfl).elim)

/-! ## The storage read -/

private theorem sload_at : NextOp.At ⟨#[0x54]⟩ 0 (.plain .sload) :=
  getOp_of_nextAt (by decide +kernel)

/-- `SLOAD`, for the price of a cold slot. A world that keeps `W` has the storage of `W` at every
account with code, and the frame's own account must have some. -/
theorem Quiet.sload {k : U256} (access : ctx.block.rules.access = .eip2929)
    (coded : (W.state.get ctx.recipient).code.size ≠ 0) (stack : a.stack = k :: S)
    (room : S.length < 1024) :
    Quiet W ctx a (.plain .sload) 2100
      { a with stack := (W.state.get ctx.recipient).storage.get k :: S } := by
  have effect : ∀ {s t : Frame.State}, a.At W s → NextOp.Run ctx s (.plain .sload) t →
      Core.At W { a with stack := (W.state.get ctx.recipient).storage.get k :: S } t := by
    intro s t at_ run
    obtain ⟨pushed, memory, world⟩ := step_sload (at_.stack.trans stack) run
    refine ⟨pushed.trans ?_, memory.trans at_.memory, ?_, world ▸ at_.world⟩
    · rw [at_.world.storage coded]
    · obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
      simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
        Frame.State.liftRead] at h
      split at h
      · cases h
      · rename_i m touch ok
        cases h
        obtain ⟨-, _, _, _, -, _, data, -⟩ := ReadRow.step_ok ok
        rw [(Frame.State.applyReadTouch_keeps ctx.block.rules touch (s.withMachine m)).1]
        exact data.trans at_.returnData
  refine ⟨Nat.le_refl _, ?_, fun s t at_ run => effect at_ run⟩
  intro s at_ enough
  have enough : 2100 ≤ s.machine.gasLeft := Nat.le_of_add_le_add_right enough
  let ctx' := { ctx with code := ⟨#[0x54]⟩ }
  obtain ⟨t, cost, price, stepped, -, -, left, -⟩ :=
    Forward.step_sload (r := ⟨0, ctx', s⟩) sload_at access (at_.stack.trans stack) enough room
  rw [step_of_next (r := ⟨0, ctx', s⟩) (n := .plain .sload) sload_at] at stepped
  have ran := (ofHalt_next (Except.ok.inj stepped)).1
  have here : ∀ pc, NextOp.step ⟨pc, ctx, s⟩ (.plain .sload) = .next (pc + 1) t := fun pc =>
    congrArg (Step.ofHalt (pc + 1)) ran
  have cheap : cost ≤ 2100 := by
    rcases price with rfl | rfl <;> decide
  have left : t.machine.gasLeft = s.machine.gasLeft - cost := left
  refine ⟨t, here, effect at_ (NodeRun.next 0 (here 0)).toNextOpRun, ?_, by omega⟩
  change s.machine.gasLeft + a.memGas ≤ t.machine.gasLeft + a.memGas + 2100
  omega

end Blanc.Lift
