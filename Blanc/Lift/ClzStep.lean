import Blanc.LeadingZeros
import Blanc.Lift.GasWalk
import Blanc.Lift.StepFacts

/-!
# `CLZ`

Contract-neutral: the count of leading zeros (EIP-7939), five gas, on the forks that have it.
`Blanc/LeadingZeros.lean` says what the count is.

* `clz_available_iff`: the forks with the instruction are Osaka, its two blob-parameter forks and
  Amsterdam.
* `clz_opStep`: the instruction's own step, at any program counter, for a native program's
  `Func.RunExact.nextStep` and a lifted program's `NodeRun.next`.
* `Forward.step_clz` and `Sh.clz`: the forward step and the gas walk's step.
* `step_clz`: the converse, from a successful run of the instruction to its effect and price.
-/

namespace Blanc.Lift

open Jaune

/-- The forks that have `CLZ`. -/
theorem clz_available_iff (f : Fork) : (Fork.ruleSet f).opcodes.clz = true ↔
    f = .osaka ∨ f = .bpo1 ∨ f = .bpo2 ∨ f = .amsterdam := by
  cases f <;> decide

/-- `CLZ` as one instruction, at any program counter. -/
theorem clz_opStep {ctx : CallContext} {s : Frame.State}
    (enabled : ctx.block.rules.opcodes.clz = true)
    {x : U256} {rest : List U256} (stack : s.machine.stack = x :: rest)
    (enough : Gas.low ≤ s.machine.gasLeft) (room : rest.length < 1024) (pc : Nat) :
    NextOp.step ⟨pc, ctx, s⟩ (.plain .clz) =
      .next (pc + 1) (wordPost s ((U256.leadingZeros x).toU256 :: rest) Gas.low) := by
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, WordRow.step,
    WordRow.unary, Frame.State.liftMachine, NextOp.size, enabled, Machine.popWords,
    Machine.pop, stack, bind, Except.bind, Frame.State.withMachine,
    Machine.chargeGas, safeSub, Step.ofHalt, enough, Machine.push, room, ↓reduceIte]
  rfl

/-- **`CLZ`, forward**: the count of leading zeros, five gas. -/
theorem Forward.step_clz {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .clz))
    (enabled : r.context.block.rules.opcodes.clz = true)
    {x : U256} {rest : List U256} (stack : r.state.machine.stack = x :: rest)
    (enough : Gas.low ≤ r.state.machine.gasLeft) (room : rest.length < 1024) :
    step r = .ok (.next (r.pc + 1)
      (wordPost r.state ((U256.leadingZeros x).toU256 :: rest) Gas.low)) := by
  rw [step_of_next hdec]
  exact congrArg Except.ok (clz_opStep enabled stack enough room r.pc)

/-- **`CLZ` in a gas walk**, handed on as its value `v`. -/
theorem Sh.clz {ctx : CallContext} {s : Frame.State} {W : World} {x : U256} {S : List U256}
    {m : Memory} {G c c' pc : Nat} {P : Frame.Running → Prop} (h : Sh W s (x :: S) m G c)
    (decode : NextOp.At ctx.code pc (.plain .clz))
    (enabled : ctx.block.rules.opcodes.clz = true)
    (gas : c + 5 ≤ G) (room : S.length < 1024)
    (v : U256) (value : (U256.leadingZeros x).toU256 = v) (spent : c + 5 = c')
    (k : ∀ t, Sh W t (v :: S) m G c' → Reach ⟨pc + 1, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  refine Reach.next (Forward.step_clz (r := ⟨pc, ctx, s⟩) decode enabled h.stack
    (by change 5 ≤ s.machine.gasLeft; rw [h.gas]; omega) room)
    (k _ ⟨?_, h.memory, ?_, by omega, h.world⟩)
  · change (U256.leadingZeros x).toU256 :: S = v :: S
    rw [value]
  · change s.machine.gasLeft - 5 = G - c'
    rw [h.gas, Nat.sub_sub, spent]

/-- **A successful `CLZ`**: the operand is replaced by its count of leading zeros, memory and world
are kept, and five gas was paid. -/
theorem step_clz {ctx : CallContext} {s s' : Frame.State} {x : U256} {rest : List U256}
    (hs : s.stack = x :: rest) (run : NextOp.Run ctx s (.plain .clz) s') :
    s'.stack = (U256.leadingZeros x).toU256 :: rest ∧ s'.memory = s.memory ∧
      s'.world = s.world ∧ s'.gasLeft + Gas.low = s.gasLeft := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, a, rest', hs', hgas, hout, hmem, _, _⟩ := WordRow.step_ok hm
  change s.stack = a :: rest' at hs'
  rw [hs] at hs'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hs'
  exact ⟨by rw [withMachine_stack, hout]; rfl, hmem, rfl, hgas⟩

/-! ### Uses -/

/-- `255 - CLZ` of a power of two in a gas walk on Osaka: the walk carries the exponent. -/
example {ctx : CallContext} {s : Frame.State} {W : World} {x : U256} {S : List U256}
    {m : Memory} {G pc e : Nat} {P : Frame.Running → Prop} (h : Sh W s (x :: S) m G 0)
    (decode : NextOp.At ctx.code pc (.plain .clz)) (fork : ctx.block.fork = .osaka)
    (gas : 5 ≤ G) (room : S.length < 1024) (power : x.toNat = 2 ^ e)
    (k : ∀ t, Sh W t ((255 - e).toU256 :: S) m G 5 → Reach ⟨pc + 1, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  h.clz decode ((clz_available_iff _).mpr (.inl fork)) (by omega) room _
    (by rw [U256.leadingZeros_of_eq_two_pow power]) rfl k

/-- The certificate checker takes `CLZ`, and `MCOPY` with it: the producer's output
(`scripts/lift/lift.py`) for a program that copies `0x20` bytes from `0` to `0x40`, then returns the
count of leading zeros of its first word of call data. -/
example : Cert.check
    ⟨#[0x60, 0x20, 0x5f, 0x60, 0x40, 0x5e, 0x5f, 0x35, 0x1e, 0x5f, 0x52, 0x60, 0x20, 0x5f, 0xf3]⟩
    [(⟨0x0, [], 0⟩, .next (.push [0x20] (by decide)) (.next (.push [] (by decide))
      (.next (.push [0x40] (by decide)) (.next (.plain .mcopy) (.next (.push [] (by decide))
        (.next (.plain .calldataload) (.next (.plain .clz) (.next (.push [] (by decide))
          (.next (.plain .mstore) (.next (.push [0x20] (by decide)) (.next (.push [] (by decide))
            (.last .return_))))))))))))] = true := by
  decide +kernel

/-- In a lifted program: the count of a nonzero word is below `256`. -/
example {fs : List SFunc} {ctx : CallContext} {s : Frame.State} {x : U256} {rest : List U256}
    {o : Outcome} (hs : s.stack = x :: rest) (nonzero : x ≠ 0)
    (run : SFunc.Run fs ctx s (.next (.plain .clz) (.last .stop)) o) :
    ∃ t v, SFunc.Run fs ctx t (.last .stop) o ∧ t.stack = v :: rest ∧ v.toNat < 256 := by
  cases run with
  | next one tail =>
    refine ⟨_, _, tail, (step_clz hs one).1, ?_⟩
    rw [U256.toNat_toU256_leadingZeros]
    exact U256.leadingZeros_lt nonzero

end Blanc.Lift
