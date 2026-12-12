import Blanc.Lift.GasWalk

/-!
# More steps for the forward gas walk: `CODECOPY`, `SELFBALANCE`, `RETURNDATASIZE`, `EXTCODESIZE`

Contract-neutral additions to `Blanc/Lift/GasWalk.lean`'s `Sh` kit, for any certified code.

* `Sh.codecopy`: the code's bytes written into the memory, priced at the base, per-word and
  extension charges (`Forward.step_codecopy`).
* `Sh.selfbalance`: the recipient's balance in the walk's world, five gas, under any fork that has
  the opcode (every fork the walks cover: `selfBalance_of_walkRules`).
* `Sh.returndatasize`: the length of the return data, two gas.
* `Sh.extcodesize`: an account's code size in the walk's world, priced cold as `Sh.sload` prices
  storage: the walk counts `2600` and hands the continuation a start figure `G'` between `G` and
  `G + 2500` that absorbs a warm access (`Forward.step_extcodesize`).
-/

namespace Blanc.Lift

open Jaune

/-- Copy code bytes into memory, with the base, per-word and extension charges. -/
theorem Forward.step_codecopy {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .codecopy))
    {d o n : U256} {rest : List U256} (hs : r.state.machine.stack = d :: o :: n :: rest) {c : Nat}
    (hc : Gas.veryLow + Gas.copy * ceilDiv n.toNat 32 + (calculateMemoryGasCost
      (memorySizeAfterAccesses r.state.machine.memory.size [(d.toNat, n.toNat)]) -
        calculateMemoryGasCost r.state.machine.memory.size) = c)
    (hg : c ≤ r.state.machine.gasLeft) :
    step r = .ok (.next (r.pc + 1) { r.state with machine := { r.state.machine with
      stack := rest, gasLeft := r.state.machine.gasLeft - c,
      memory := r.state.machine.memory.write d.toNat
        (r.context.code.sliceD o.toNat n.toNat (HaltOp.toUInt8 .stop)) } }) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    MemoryRow.step, Frame.State.liftMachine, NextOp.size, Machine.popWords, Machine.pop,
    hs, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, MemoryEffect.ranges,
    MemoryEffect.apply, Machine.memoryExpansionCost, hc, Machine.chargeGas, safeSub, hg, ↓reduceIte,
    Step.ofHalt]

/-- `SELFBALANCE`: the recipient's balance, five gas. -/
theorem Forward.step_selfbalance {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .selfbalance))
    (hon : r.context.block.rules.opcodes.selfBalance = true)
    (hg : Gas.low ≤ r.state.machine.gasLeft) (hr : r.state.machine.stack.length < 1024) :
    ∃ s', step r = .ok (.next (r.pc + 1) s') ∧
      s'.machine.stack = (Jaune.State.get r.state.world.state r.context.recipient).balance ::
        r.state.machine.stack ∧
      s'.machine.memory = r.state.machine.memory ∧
      s'.machine.gasLeft = r.state.machine.gasLeft - Gas.low ∧ s'.world = r.state.world := by
  rw [step_of_next hdec]
  refine ⟨?s, ?h1, ?h2⟩
  case h1 =>
    simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
      ReadRow.step, ReadTarget.pop, ReadPrice.quote, ReadResult.finish, ReadTarget.readKey,
      Frame.State.liftRead, Frame.State.readView, NextOp.size, hon, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Machine.chargeGas, safeSub, hg, Machine.push, hr,
      Step.ofHalt]
    rfl
  case h2 => exact ⟨rfl, rfl, rfl, rfl⟩

/-- `EXTCODESIZE` under EIP-2929 access: the account's code size, for the warm or the cold price
plus the fork's code-read surcharge; the step changes neither the memory nor the world. -/
theorem Forward.step_extcodesize {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .extcodesize))
    (hacc : r.context.block.rules.access = .eip2929)
    {x : U256} {rest : List U256} (hs : r.state.machine.stack = x :: rest)
    (hg : r.context.block.rules.gas.coldAccountAccess + r.context.block.rules.gas.codeReadSurcharge
      ≤ r.state.machine.gasLeft) (hr : rest.length < 1024)
    (hwc : Gas.warmStorageReadCost ≤ r.context.block.rules.gas.coldAccountAccess) :
    ∃ s' acc, (acc = Gas.warmStorageReadCost + r.context.block.rules.gas.codeReadSurcharge ∨
        acc = r.context.block.rules.gas.coldAccountAccess +
          r.context.block.rules.gas.codeReadSurcharge) ∧
      step r = .ok (.next (r.pc + 1) s') ∧
      s'.machine.stack =
        (Jaune.State.get r.state.world.state x.toAddress).code.size.toU256 :: rest ∧
      s'.machine.memory = r.state.machine.memory ∧
      s'.machine.gasLeft = r.state.machine.gasLeft - acc ∧ s'.world = r.state.world ∧
      s'.machine.returnData = r.state.machine.returnData := by
  have hwarm : Gas.warmStorageReadCost + r.context.block.rules.gas.codeReadSurcharge ≤
      r.state.machine.gasLeft := by omega
  rw [step_of_next hdec]
  by_cases hk : x.toAddress ∈ r.state.accessedAddresses
  · refine ⟨?s, _, .inl rfl, ?h1, ?h2⟩
    case h1 =>
      simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
        ReadRow.step, ReadTarget.pop, ReadPrice.quote, ReadResult.finish, ReadTarget.readKey,
        Frame.State.liftRead, Frame.State.readView, NextOp.size, hacc, hk, Machine.popToAddress,
        Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub, hwarm, ↓reduceIte,
        Machine.push, hr, Step.ofHalt, Bool.not_true, Bool.false_eq_true]
      rfl
    case h2 => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · refine ⟨?t, _, .inr rfl, ?h1, ?h2⟩
    case h1 =>
      simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
        ReadRow.step, ReadTarget.pop, ReadPrice.quote, ReadResult.finish, ReadTarget.readKey,
        Frame.State.liftRead, Frame.State.readView, NextOp.size, hacc, hk, Machine.popToAddress,
        Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub, hg, ↓reduceIte,
        Machine.push, hr, Step.ofHalt, Bool.not_true, Bool.false_eq_true]
      rfl
    case h2 => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Every fork with `MCOPY` has `SELFBALANCE`. -/
theorem selfBalance_of_mcopy : ∀ f : Fork, (Fork.ruleSet f).opcodes.mcopy = true →
    (Fork.ruleSet f).opcodes.selfBalance = true := by
  intro f
  cases f <;> decide

/-- Every fork the walks cover has `SELFBALANCE`. -/
theorem selfBalance_of_walkRules {f : Fork} (hf : WalkRules f) :
    (Fork.ruleSet f).opcodes.selfBalance = true :=
  selfBalance_of_mcopy f hf.mcopy

variable {code : ByteArray} {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- `CODECOPY` into the memory, at its exact charge `k`. -/
theorem Sh.codecopy {pc : Nat} {s : Frame.State} {d o n : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (d :: o :: n :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .codecopy) = true) {k : Nat}
    (hk : Gas.veryLow + Gas.copy * ceilDiv n.toNat 32 + (calculateMemoryGasCost
      (memorySizeAfterAccesses m.size [(d.toNat, n.toNat)]) - calculateMemoryGasCost m.size) = k)
    (hg : c + k ≤ G) (c' : Nat) (hc' : c + k = c')
    (kont : ∀ s', Sh W s' S (m.write d.toNat (code.sliceD o.toNat n.toNat (HaltOp.toUInt8 .stop)))
      G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_codecopy (r := ⟨pc, ctx, s⟩) (c := k) (dec_plain hc hdec) h.stack
      (by rw [h.memory]; exact hk) (by dsimp only; rw [h.gas]; omega))
    (kont _ ⟨rfl, by dsimp only; rw [h.memory, hc], by dsimp only; rw [h.gas]; omega, by omega,
      h.world⟩)

/-- `SELFBALANCE`: the recipient's balance in the walk's world, five gas. -/
theorem Sh.selfbalance {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (hdec : nextAt code pc (.plain .selfbalance) = true)
    (hf : WalkRules ctx.block.fork) (hg : c + 5 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 5 = c')
    (k : ∀ s', Sh W s' ((Jaune.State.get W.state ctx.recipient).balance :: S) m G c' →
      Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  obtain ⟨s', hstep, hstk, hmem, hgas, hw⟩ :=
    Forward.step_selfbalance (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) (selfBalance_of_walkRules hf)
      (by dsimp only; rw [h.gas]; unfold Gas.low; omega) (by dsimp only; rw [h.stack]; exact hr)
  dsimp only at hstk hmem hgas hw
  refine Reach.next hstep (k s' ⟨?_, ?_, ?_, by omega, ?_⟩)
  · rw [hstk, h.world, h.stack]
  · rw [hmem, h.memory]
  · rw [hgas, h.gas]
    unfold Gas.low
    omega
  · rw [hw, h.world]

/-- `RETURNDATASIZE`: the length of the return data, two gas. -/
theorem Sh.returndatasize {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .returndatasize) = true)
    (hg : c + 2 ≤ G) (hr : S.length < 1024) (c' : Nat) (hc' : c + 2 = c')
    (k : ∀ s', Sh W s' (s.machine.returnData.length.toU256 :: S) m G c' →
      s'.machine.returnData = s.machine.returnData → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_context (r := ⟨pc, ctx, s⟩) (op := .returndatasize) rfl
      (dec_plain hc hdec) (by dsimp only; rw [h.gas]; unfold Gas.base; omega)
      (by dsimp only; rw [h.stack]; exact hr))
    (k _ ⟨by dsimp only [wordPost]; rw [h.stack], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.base; omega, by omega, h.world⟩ rfl)

/-- **`EXTCODESIZE`, priced cold.** Under a covered fork the account's code size in the walk's
world is pushed. The walk counts `2600` and hands the continuation a start figure `G'` between `G`
and `G + 2500` that absorbs a warm access, as `Sh.sload` does; the return data is kept. -/
theorem Sh.extcodesize {pc : Nat} {s : Frame.State} {x : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (x :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .extcodesize) = true)
    (hf : WalkRules ctx.block.fork) (hg : c + 2600 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 2600 = c')
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2500 →
      Sh W s' ((Jaune.State.get W.state x.toAddress).code.size.toU256 :: S) m G' c' →
        s'.machine.returnData = s.machine.returnData → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have hgas : ctx.block.rules.gas = pragueGasSchedule := (forks_gas _ hf).1
  have hcold : ctx.block.rules.gas.coldAccountAccess = 2600 := by rw [hgas]; rfl
  have hsur : ctx.block.rules.gas.codeReadSurcharge = 0 := by rw [hgas]; rfl
  obtain ⟨s', acc, hacc, hstep, hstk, hmem, hgas', hw, hrd⟩ :=
    Forward.step_extcodesize (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) (forks_access _ hf).2
      h.stack (by dsimp only; rw [h.gas, hcold, hsur]; omega) hr
      (by dsimp only; rw [hcold]; unfold Gas.warmStorageReadCost; omega)
  dsimp only at hstk hmem hgas' hw hrd
  rw [hcold, hsur] at hacc
  have hacc' : 100 ≤ acc ∧ acc ≤ 2600 := by
    unfold Gas.warmStorageReadCost at hacc
    omega
  refine Reach.next hstep (k s' (G + (2600 - acc)) (by omega) (by omega) ⟨?_, ?_, ?_, by omega, ?_⟩ hrd)
  · rw [hstk, h.world]
  · rw [hmem, h.memory]
  · rw [hgas', h.gas]
    omega
  · rw [hw, h.world]

end Blanc.Lift
