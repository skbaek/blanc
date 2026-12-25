import Blanc.Lift.GasWalk
import Blanc.Lift.MemoryCopy
import Blanc.Lift.StepFacts

/-!
# `MCOPY` of any length

Contract-neutral: the step in each form a proof meets it, with the exact charge `mcopyCost` and the
memory `Memory.copyWithin` (`Blanc/Lift/MemoryCopy.lean` reads windows of it).

* `mcopy_opStep`: the instruction's own step, at any program counter. A native program's
  `Func.RunExact.nextStep` and a lifted program's `NodeRun.next` ask for this form.
* `Forward.step_mcopy` and `Sh.mcopy`: the forward step and the gas walk's step.
  `Sh.mcopyEmpty` (`Blanc/Lift/GasWalk.lean`) is the case of no bytes.
* `step_mcopy`: the converse, from a successful run of the instruction to its effect and price.
-/

namespace Blanc.Lift

open Jaune

/-- What `MCOPY` charges with `size` bytes of memory: the base price, three gas per word copied,
and the extension to whichever of the two ranges ends later. -/
def mcopyCost (size d s n : Nat) : Nat :=
  Gas.veryLow + Gas.copy * ceilDiv n 32 +
    (calculateMemoryGasCost (memorySizeAfterAccess size (max d s) n) - calculateMemoryGasCost size)

/-- Between two ranges already paid for, `MCOPY` charges the base price and three gas per word. -/
theorem mcopyCost_of_inside {size d s n : Nat} (aligned : 32 ∣ size) (hd : d + n ≤ size)
    (hs : s + n ≤ size) : mcopyCost size d s n = Gas.veryLow + Gas.copy * ceilDiv n 32 := by
  have same : memorySizeAfterAccess size (max d s) n = size := by
    obtain ⟨k, rfl⟩ := aligned
    simp only [memorySizeAfterAccess, ceilDiv, Nat.max_def]
    repeat' split
    all_goals omega
  rw [mcopyCost, same, Nat.sub_self, Nat.add_zero]

/-- The state after `MCOPY`: `rest` is the stack below its three operands. -/
def mcopyPost (s : Frame.State) (d src n : U256) (rest : List U256) : Frame.State :=
  { s with machine := { s.machine with
    stack := rest
    gasLeft := s.machine.gasLeft - mcopyCost s.machine.memory.size d.toNat src.toNat n.toNat
    memory := s.machine.memory.copyWithin d.toNat src.toNat n.toNat } }

private theorem mcopy_charge (m : Machine) (d src n : Nat) :
    Gas.veryLow + Gas.copy * ceilDiv n 32 + m.memoryExpansionCost [(src, n), (d, n)] =
      mcopyCost m.memory.size d src n := by
  unfold Machine.memoryExpansionCost mcopyCost
  rw [memorySizeAfterAccesses_move]

/-- `MCOPY` as one instruction, at any program counter. -/
theorem mcopy_opStep {ctx : CallContext} {s : Frame.State}
    (enabled : ctx.block.rules.opcodes.mcopy = true)
    {d src n : U256} {rest : List U256} (stack : s.machine.stack = d :: src :: n :: rest)
    (enough : mcopyCost s.machine.memory.size d.toNat src.toNat n.toNat ≤ s.machine.gasLeft)
    (pc : Nat) :
    NextOp.step ⟨pc, ctx, s⟩ (.plain .mcopy) = .next (pc + 1) (mcopyPost s d src n rest) := by
  have charge : Gas.veryLow + Gas.copy * ceilDiv n.toNat 32 +
      Machine.memoryExpansionCost { s.machine with stack := rest }
        [(src.toNat, n.toNat), (d.toNat, n.toNat)] =
      mcopyCost s.machine.memory.size d.toNat src.toNat n.toNat := mcopy_charge _ _ _ _
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    MemoryRow.step, Frame.State.liftMachine, NextOp.size, Machine.popWords, Machine.pop,
    stack, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, MemoryEffect.ranges,
    MemoryEffect.apply, charge, Machine.chargeGas, safeSub, enough, enabled, ↓reduceIte,
    Step.ofHalt]
  rfl

/-- **`MCOPY`, forward**: any length, any overlap, at its exact charge. -/
theorem Forward.step_mcopy {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .mcopy))
    (enabled : r.context.block.rules.opcodes.mcopy = true)
    {d src n : U256} {rest : List U256} (stack : r.state.machine.stack = d :: src :: n :: rest)
    (enough : mcopyCost r.state.machine.memory.size d.toNat src.toNat n.toNat ≤
      r.state.machine.gasLeft) :
    step r = .ok (.next (r.pc + 1) (mcopyPost r.state d src n rest)) := by
  rw [step_of_next hdec]
  exact congrArg Except.ok (mcopy_opStep enabled stack enough r.pc)

/-- **`MCOPY` in a gas walk**, at its exact charge `charge`. -/
theorem Sh.mcopy {ctx : CallContext} {s : Frame.State} {W : World}
    {d src n : U256} {S : List U256} {m : Memory} {G c c' charge pc : Nat}
    {P : Frame.Running → Prop} (h : Sh W s (d :: src :: n :: S) m G c)
    (decode : NextOp.At ctx.code pc (.plain .mcopy))
    (enabled : ctx.block.rules.opcodes.mcopy = true)
    (price : mcopyCost m.size d.toNat src.toNat n.toNat = charge)
    (gas : c + charge ≤ G) (spent : c + charge = c')
    (k : ∀ t, Sh W t S (m.copyWithin d.toNat src.toNat n.toNat) G c' →
      Reach ⟨pc + 1, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have cost : mcopyCost s.machine.memory.size d.toNat src.toNat n.toNat = charge := by
    rw [h.memory, price]
  refine Reach.next (Forward.step_mcopy (r := ⟨pc, ctx, s⟩) decode enabled h.stack
    (by change _ ≤ s.machine.gasLeft; rw [cost, h.gas]; omega)) (k _ ⟨rfl, ?_, ?_, by omega, h.world⟩)
  · change s.machine.memory.copyWithin _ _ _ = _
    rw [h.memory]
  · change s.machine.gasLeft - mcopyCost s.machine.memory.size _ _ _ = _
    rw [cost, h.gas, Nat.sub_sub, spent]

/-- **A successful `MCOPY`**: its three operands are gone, the source bytes stand at the
destination, the world is kept, and exactly `mcopyCost` was paid. -/
theorem step_mcopy {ctx : CallContext} {s s' : Frame.State} {d src n : U256}
    {rest : List U256} (hs : s.stack = d :: src :: n :: rest)
    (run : NextOp.Run ctx s (.plain .mcopy) s') :
    s'.stack = rest ∧
      s'.memory = s.memory.copyWithin d.toNat src.toNat n.toNat ∧
      s'.world = s.world ∧
      s'.gasLeft + mcopyCost s.memory.size d.toNat src.toNat n.toNat = s.gasLeft := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, args, rest', pushed, hs', hgas, happ, hout, _⟩ := MemoryRow.step_ok hm
  rcases args with ⟨a, b, c⟩
  change s.stack = a :: b :: c :: rest' at hs'
  rw [hs] at hs'
  obtain ⟨rfl, hbc⟩ := List.cons.inj hs'
  obtain ⟨rfl, hcr⟩ := List.cons.inj hbc
  obtain ⟨rfl, rfl⟩ := List.cons.inj hcr
  simp only [MemoryEffect.apply, Option.some.injEq, Prod.mk.injEq] at happ
  obtain ⟨hmem, hp⟩ := happ
  subst hp
  dsimp only [MemoryEffect.ranges] at hgas
  rw [mcopy_charge] at hgas
  exact ⟨by rw [withMachine_stack, hout]; rfl,
    by simp only [Frame.State.memory, Frame.State.withMachine_machine, ← hmem]; rfl, rfl, hgas⟩

/-! ### Uses -/

/-- The copy of no bytes is `Sh.mcopyEmpty`: three gas and the same memory. -/
example {ctx : CallContext} {s : Frame.State} {W : World} {d src : U256} {S : List U256}
    {m : Memory} {G c pc : Nat} {P : Frame.Running → Prop} (h : Sh W s (d :: src :: 0 :: S) m G c)
    (decode : NextOp.At ctx.code pc (.plain .mcopy))
    (enabled : ctx.block.rules.opcodes.mcopy = true) (gas : c + 3 ≤ G)
    (k : ∀ t, Sh W t S m G (c + 3) → Reach ⟨pc + 1, ctx, t⟩ P) : Reach ⟨pc, ctx, s⟩ P :=
  h.mcopy decode enabled (charge := 3)
    (by
      change 3 + 0 + (calculateMemoryGasCost m.size - calculateMemoryGasCost m.size) = 3
      rw [Nat.sub_self])
    gas rfl k

/-- In a lifted program: two words moved up by one word over themselves. After the copy the second
of them is where the free words began, and the first is still below. -/
example {fs : List SFunc} {ctx : CallContext} {s : Frame.State} {rest : List U256}
    {o : Outcome} (hs : s.stack = 0x20 :: 0 :: 0x40 :: rest)
    (run : SFunc.Run fs ctx s (.next (.plain .mcopy) (.last .stop)) o) :
    ∃ t, SFunc.Run fs ctx t (.last .stop) o ∧ t.stack = rest ∧
      t.memory.wordAt 0x40 = s.memory.wordAt 0x20 ∧ t.memory.wordAt 0 = s.memory.wordAt 0 := by
  cases run with
  | next one tail =>
    obtain ⟨stack, memory, -, -⟩ := step_mcopy hs one
    refine ⟨_, tail, stack, ?_, ?_⟩
    · rw [memory]
      exact Memory.wordAt_copyWithin_inside _ 0x20 0 0x40 (by decide) (by decide)
    · rw [memory]
      exact Memory.wordAt_copyWithin_disjoint _ 0x20 0 0x40 (.inr (by decide))

/-- Moving a word inside memory that is already paid for costs six gas. -/
example {size p : Nat} (aligned : 32 ∣ size) (h : p + 64 ≤ size) :
    mcopyCost size (p + 32) p 32 = 6 := by
  rw [mcopyCost_of_inside aligned (by omega) (by omega)]
  decide

/-- Copying one word to `0x20` in one word of memory: three gas, three for the word, and three for
the word of memory the destination adds. -/
example : mcopyCost 0x20 0x20 0 0x20 = 9 := by decide

end Blanc.Lift
