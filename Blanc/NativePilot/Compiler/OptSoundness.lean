import Blanc.NativePilot.Compiler.Soundness

/-!
# Native Blanc compiler with short jumps, conditional routine jumps and fallthrough

Extends `Syntax.lean` and `Soundness.lean` with three lowering features. `ProgOpt.compile_run_eq`
carries a `ProgOpt.RunExact` derivation to Jaune's `Frame.run` on the compiled bytes.

1. **Jump targets of one or two bytes.** A `.call`, `.jumpIf` or `.branch` to an offset below 256
   pushes one byte, any other two. `solveTable` shrinks the layout for a fixed number of passes, and
   `ProgOpt.compile` refuses a table that is not a fixed point.
2. **Direct conditional jumps to a routine.** `FuncOpt.jumpIf idx onZero` emits the push and
   `JUMPI`, then `onZero`, with no trampoline for the taken arm.
3. **Fallthrough between adjacent routines.** `.fallthrough` emits nothing. A routine that no jump
   targets has `entryDest = false` and no `JUMPDEST`.
-/

namespace Blanc.NativePilot.Compiler

open Jaune Blanc.Lift

/-! ### 1. Optimized CFG AST (`FuncOpt`, `RoutineOpt`, `ProgOpt`) -/

/-- Structured tail-call CFG with direct `jumpIf` and zero-cost `fallthrough`. -/
inductive FuncOpt where
  | last (o : HaltOp)
  | next (i : NextOp) (k : FuncOpt)
  | branch (onZero onNonZero : FuncOpt)
  | jumpIf (idx : Nat) (onZero : FuncOpt)
  | call (idx : Nat)
  | fallthrough
  deriving DecidableEq

/-- Prepend a straight-line instruction list onto a `FuncOpt`. -/
def prependOpt : Line → FuncOpt → FuncOpt
  | [], f => f
  | i :: is, f => .next i (prependOpt is f)

abbrev FuncOpt.stop : FuncOpt := .last .stop
abbrev FuncOpt.return_ : FuncOpt := .last .return_
abbrev FuncOpt.revertRaw : FuncOpt := .last .revert

/-- Branch helper: `branchIfOpt onNonZero onZero` jumps to `onNonZero` when top-of-stack ≠ 0
    and falls through to `onZero` when top-of-stack = 0. -/
abbrev branchIfOpt (onNonZero onZero : FuncOpt) : FuncOpt :=
  .branch onZero onNonZero

/-- A routine in a `ProgOpt`, with optional `JUMPDEST` entry header. -/
structure RoutineOpt where
  body : FuncOpt
  entryDest : Bool := true
  deriving DecidableEq

/-- An optimized compiled program is a non-empty list of routines (routine 0 is entry at PC 0). -/
structure ProgOpt where
  routines : List RoutineOpt
  deriving DecidableEq

/-! ### 2. Variable-width jump emission & fixed-point layout certificate -/

/-- Variable-width `PUSH1` / `PUSH2` encoding for jump targets `< 65536`. -/
def pushAddrBytes (loc : Nat) : Bytes :=
  if loc < 256 then
    ([0x60, loc.toUInt8] : Bytes)
  else
    ([0x61, (loc >>> 8).toUInt8, loc.toUInt8] : Bytes)

/-- Emit `FuncOpt` bytes given a routine table `(startPc, hasEntryDest)` and current `pc`.
    `canFall` is `true` only in tail positions that directly precede routine `curIdx + 1`. -/
def FuncOpt.emit (table : List (Nat × Bool)) (canFall : Bool) (pc : Nat) : FuncOpt → Option Bytes
  | .last o => pure [o.toUInt8]
  | .fallthrough => do
      guard (canFall = true)
      pure []
  | .next i k => do
      guard (NextOp.immAccepted i)
      let bs ← k.emit table canFall (pc + i.size)
      pure (NextOp.toBytes i ++ bs)
  | .call idx => do
      let (loc, hasDest) ← table[idx]?
      guard (hasDest = true)
      guard (loc < 2 ^ 16)
      pure (pushAddrBytes loc ++ [JumpOp.toUInt8 .jump])
  | .jumpIf idx onZero => do
      let (loc, hasDest) ← table[idx]?
      guard (hasDest = true)
      guard (loc < 2 ^ 16)
      let pfx := pushAddrBytes loc ++ [JumpOp.toUInt8 .jumpi]
      let zbs ← onZero.emit table canFall (pc + pfx.length)
      pure (pfx ++ zbs)
  | .branch p q => do
      let pbs1 ← p.emit table false (pc + 3)
      let loc1 := pc + 3 + pbs1.length
      if loc1 < 256 then
        let qbs ← q.emit table canFall (loc1 + 1)
        pure (([0x60, loc1.toUInt8, JumpOp.toUInt8 .jumpi] : Bytes) ++ pbs1 ++ [JumpOp.toUInt8 .jumpdest] ++ qbs)
      else
        let pbs2 ← p.emit table false (pc + 4)
        let loc2 := pc + 4 + pbs2.length
        guard (loc2 < 2 ^ 16)
        let qbs ← q.emit table canFall (loc2 + 1)
        pure (([0x61, (loc2 >>> 8).toUInt8, loc2.toUInt8, JumpOp.toUInt8 .jumpi] : Bytes) ++ pbs2 ++ [JumpOp.toUInt8 .jumpdest] ++ qbs)

/-- Emit a list of routines sequentially, returning `(allBytes, actualTable)`. -/
def emitRoutines (table : List (Nat × Bool)) : Nat → List RoutineOpt → Option (Bytes × List (Nat × Bool))
  | _, [] => pure ([], [])
  | pc, r :: rs => do
      let canFall := !rs.isEmpty
      let bodyPc := if r.entryDest then pc + 1 else pc
      let bodyBs ← r.body.emit table canFall bodyPc
      let hereBs := if r.entryDest then JumpOp.toUInt8 .jumpdest :: bodyBs else bodyBs
      let (restBs, restTab) ← emitRoutines table (pc + hereBs.length) rs
      pure (hereBs ++ restBs, (pc, r.entryDest) :: restTab)

/-- Conservative initial table (all offsets = 256 so every jump starts at `PUSH2` width). -/
def initTable (rs : List RoutineOpt) : List (Nat × Bool) :=
  rs.map fun r => (256, r.entryDest)

/-- One layout refinement pass: compute actual `(pc, entryDest)` table from a guess. -/
def refineTable (rs : List RoutineOpt) (guess : List (Nat × Bool)) : List (Nat × Bool) :=
  match emitRoutines guess 0 rs with
  | some (_, nextTab) => nextTab
  | none => guess

/-- Find the fixed-point table via bounded shrinking iterations (converges monotonically). -/
def solveTable (rs : List RoutineOpt) : List (Nat × Bool) :=
  let t0 := initTable rs
  let t1 := refineTable rs t0
  let t2 := refineTable rs t1
  let t3 := refineTable rs t2
  refineTable rs t3

/-- Verified optimized compiler: computes `table := solveTable p.routines`, emits bytes with
    `emitRoutines`, and **certifies** exact fixed-point self-consistency (`actualTab = table`). -/
def ProgOpt.compile (p : ProgOpt) : Option Bytes := do
  guard (!p.routines.isEmpty)
  let table := solveTable p.routines
  let (bs, actualTab) ← emitRoutines table 0 p.routines
  guard (actualTab = table)
  pure bs

/-! ### 3. `PUSH1` / `PUSH2` decoding, `noPushBefore`, and `U256` round-trip helpers -/

private theorem noPushBefore_push1 {cd : ByteArray} {k : Nat} {b0 : UInt8} {zs : Bytes}
    (h : List.Slice cd.toList k (([0x60, b0] : Bytes) ++ zs))
    (hnp : noPushBefore cd k 32 = true) :
    noPushBefore cd (k + 2) 32 = true ∧ List.Slice cd.toList (k + 2) zs :=
  noPushBefore_peel (b := 0x60) (ys := [b0]) (zs := zs)
    h hnp rfl (Or.inl ⟨by decide, by decide, by decide⟩)

private theorem toNat_toU256_push1 {loc : Nat} (h : loc < 256) :
    (Bytes.toU256 [loc.toUInt8]).toNat = loc := by
  have h0 : (loc >>> 8).toUInt8 = 0 := by
    have : loc >>> 8 = 0 := Nat.shiftRight_eq_zero loc 8 (by omega)
    rw [this]; rfl
  have h1 : Bytes.toU256 [loc.toUInt8] = loc.toU256 := by
    rw [← Bytes.toU256_zero_cons, ← h0]
    exact toU256_push2_loc (by omega)
  rw [h1]
  exact U256.toNat_toU256_of_lt (by omega)

private theorem toU256_push2_loc' {loc : Nat} (h : loc < 2 ^ 16) :
    (Bytes.toU256 [(loc >>> 8).toUInt8, loc.toUInt8]).toNat = loc := by
  rw [toU256_push2_loc h]
  exact U256.toNat_toU256_of_lt (by omega)

/-- Unified `step` + `noPushBefore` lemma for `pushAddrBytes loc` (`PUSH1` if `< 256`, `PUSH2` else). -/
private theorem step_pushAddr {ctx : CallContext} {pc loc : Nat} {s : Frame.State} {post : Bytes}
    (hloc : loc < 2 ^ 16)
    (hs : List.Slice ctx.code.toList pc (pushAddrBytes loc ++ post))
    (hnp : noPushBefore ctx.code pc 32 = true)
    (hgas : Gas.veryLow ≤ s.machine.gasLeft)
    (hroom : s.machine.stack.length < 1024) :
    ∃ locWord : U256,
      locWord.toNat = loc ∧
      step ⟨pc, ctx, s⟩ = .ok (.next (pc + (pushAddrBytes loc).length) (wordPost s (locWord :: s.machine.stack) Gas.veryLow)) ∧
      noPushBefore ctx.code (pc + (pushAddrBytes loc).length) 32 = true ∧
      List.Slice ctx.code.toList (pc + (pushAddrBytes loc).length) post := by
  by_cases hlt256 : loc < 256
  · have hpb : pushAddrBytes loc = ([0x60, loc.toUInt8] : Bytes) := by simp only [pushAddrBytes,
        hlt256, ↓reduceIte, Nat.toUInt8_eq]
    rw [hpb] at hs ⊢
    let locBytes : Bytes := [loc.toUInt8]
    have hs0 : List.Slice ctx.code.toList pc (pushToB8L locBytes ++ post) := by
      simpa only [pushToB8L, pushToB8, Nat.toUInt8_eq, List.length_cons, List.length_nil, zero_add,
          UInt8.ofNat_one, UInt8.reduceAdd, List.cons_append, List.nil_append, locBytes] using hs
    have hdec : NextOp.At ctx.code pc (.push locBytes (by simp only [Nat.toUInt8_eq,
        List.length_cons, List.length_nil, zero_add, Nat.one_le_ofNat, locBytes])) :=
      getOp_of_slice_push (by simp only [Nat.toUInt8_eq, List.length_cons, List.length_nil,
          zero_add, Nat.one_le_ofNat, locBytes]) (List.slice_prefix hs0)
    have hstep := Forward.step_push (r := ⟨pc, ctx, s⟩) hdec (by simp only [Nat.toUInt8_eq, ne_eq,
        List.cons_ne_self, not_false_eq_true, locBytes]) hgas hroom
    obtain ⟨hnp1, hs1⟩ := noPushBefore_push1 hs hnp
    refine ⟨Bytes.toU256 locBytes, toNat_toU256_push1 hlt256, ?_, hnp1, hs1⟩
    simpa only [Nat.toUInt8_eq, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
        locBytes] using hstep
  · have hpb : pushAddrBytes loc = ([0x61, (loc >>> 8).toUInt8, loc.toUInt8] : Bytes) := by
      simp only [pushAddrBytes, hlt256, ↓reduceIte, Nat.toUInt8_eq]
    rw [hpb] at hs ⊢
    let locBytes : Bytes := [(loc >>> 8).toUInt8, loc.toUInt8]
    have hs0 : List.Slice ctx.code.toList pc (pushToB8L locBytes ++ post) := by
      simpa only [pushToB8L, pushToB8, Nat.toUInt8_eq, List.length_cons, List.length_nil, zero_add,
          Nat.reduceAdd, UInt8.reduceOfNat, UInt8.reduceAdd, List.cons_append, List.nil_append,
          locBytes] using hs
    have hdec : NextOp.At ctx.code pc (.push locBytes (by simp only [Nat.toUInt8_eq,
        List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.reduceLeDiff, locBytes])) :=
      getOp_of_slice_push (by simp only [Nat.toUInt8_eq, List.length_cons, List.length_nil,
          zero_add, Nat.reduceAdd, Nat.reduceLeDiff, locBytes]) (List.slice_prefix hs0)
    have hstep := Forward.step_push (r := ⟨pc, ctx, s⟩) hdec (by simp only [Nat.toUInt8_eq, ne_eq,
        reduceCtorEq, not_false_eq_true, locBytes]) hgas hroom
    obtain ⟨hnp1, hs1⟩ := noPushBefore_push2 hs hnp
    refine ⟨Bytes.toU256 locBytes, toU256_push2_loc' hloc, ?_, hnp1, hs1⟩
    simpa only [Nat.toUInt8_eq, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
        locBytes] using hstep

private theorem noPushBefore_pushAddr {cd : ByteArray} {pc loc : Nat} {post : Bytes}
    (hs : List.Slice cd.toList pc (pushAddrBytes loc ++ post))
    (hnp : noPushBefore cd pc 32 = true) :
    noPushBefore cd (pc + (pushAddrBytes loc).length) 32 = true ∧
      List.Slice cd.toList (pc + (pushAddrBytes loc).length) post := by
  by_cases hlt256 : loc < 256
  · have hpb : pushAddrBytes loc = ([0x60, loc.toUInt8] : Bytes) := by simp only [pushAddrBytes,
        hlt256, ↓reduceIte, Nat.toUInt8_eq]
    rw [hpb] at hs ⊢
    exact noPushBefore_push1 hs hnp
  · have hpb : pushAddrBytes loc = ([0x61, (loc >>> 8).toUInt8, loc.toUInt8] : Bytes) := by
      simp only [pushAddrBytes, hlt256, ↓reduceIte, Nat.toUInt8_eq]
    rw [hpb] at hs ⊢
    exact noPushBefore_push2 hs hnp

private theorem noPushBefore_emitFunc {cd : ByteArray} {table : List (Nat × Bool)} {canFall : Bool}
    {f : FuncOpt} {pc : Nat} {bs post : Bytes}
    (hcomp : f.emit table canFall pc = some bs)
    (hs : List.Slice cd.toList pc (bs ++ post))
    (hnp : noPushBefore cd pc 32 = true) :
    noPushBefore cd (pc + bs.length) 32 = true ∧ List.Slice cd.toList (pc + bs.length) post := by
  induction f generalizing canFall pc bs post with
  | last o =>
    simp only [FuncOpt.emit, Option.pure_def, Option.some.injEq] at hcomp
    subst hcomp
    obtain ⟨hnp', hs'⟩ := noPushBefore_peel (b := o.toUInt8) (ys := [])
      hs hnp rfl (Or.inr ⟨HaltOp.toUInt8_not_push o, rfl⟩)
    simpa only [List.length_cons, List.length_nil, zero_add] using And.intro hnp' hs'
  | fallthrough =>
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨_, _, rfl⟩
    simpa only [List.length_nil, add_zero, List.nil_append] using And.intro hnp hs
  | next op k ih =>
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨_, hguard, kbs, hk, rfl⟩
    have hacc : NextOp.immAccepted op = true := guard_eq_some_prop hguard
    have hs1 : List.Slice cd.toList pc (NextOp.toBytes op ++ (kbs ++ post)) := by
      simpa only [List.append_assoc] using hs
    obtain ⟨hnp1, hs2⟩ := noPushBefore_nextOp hacc hs1 hnp
    obtain ⟨hnp2, hs3⟩ := ih hk hs2 hnp1
    have hsz : (NextOp.toBytes op).length = op.size := NextOp.length_toBytes op
    rw [List.length_append, hsz, ← Nat.add_assoc]
    exact ⟨hnp2, hs3⟩
  | call idx =>
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨⟨loc, _⟩, _, _, _, _, _, rfl⟩
    have hs1 : List.Slice cd.toList pc (pushAddrBytes loc ++ ([JumpOp.toUInt8 .jump] ++ post)) := by
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using hs
    obtain ⟨hnp1, hs2⟩ := noPushBefore_pushAddr hs1 hnp
    obtain ⟨hnp2, hs3⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jump) (ys := [])
      hs2 hnp1 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jump, rfl⟩)
    simpa only [List.length_append, List.length_cons, List.length_nil, zero_add,
        Nat.add_assoc] using And.intro hnp2 hs3
  | jumpIf idx onZero ih =>
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨⟨loc, _⟩, _, _, _, _, _, zbs, hz, rfl⟩
    have hs1 : List.Slice cd.toList pc (pushAddrBytes loc ++ ([JumpOp.toUInt8 .jumpi] ++ (zbs ++ post))) := by
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using hs
    obtain ⟨hnp1, hs2⟩ := noPushBefore_pushAddr hs1 hnp
    obtain ⟨hnp2, hs3⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpi) (ys := [])
      hs2 hnp1 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpi, rfl⟩)
    simp only [List.length_nil] at hnp2 hs3
    have hpc : pc + (pushAddrBytes loc).length + (0 + 1) = pc + (pushAddrBytes loc ++ [JumpOp.toUInt8 .jumpi]).length := by
      simp only [zero_add, Nat.add_assoc, List.length_append, List.length_cons, List.length_nil]
    rw [hpc] at hnp2 hs3
    obtain ⟨hnp3, hs4⟩ := ih hz hs3 hnp2
    rw [List.length_append, ← Nat.add_assoc]
    exact ⟨hnp3, hs4⟩
  | branch p q ihp ihq =>
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff] at hcomp
    rcases hcomp with ⟨pbs1, hp1, hrest⟩
    split at hrest
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrest
      rcases hrest with ⟨qbs, hq, rfl⟩
      have hs0 : List.Slice cd.toList pc
          (([0x60, (pc + 3 + pbs1.length).toUInt8] : Bytes) ++ ([JumpOp.toUInt8 .jumpi] ++ (pbs1 ++ ([JumpOp.toUInt8 .jumpdest] ++ (qbs ++ post))))) := by
        simpa only [Nat.toUInt8_eq, UInt8.ofNat_add, UInt8.reduceOfNat, List.cons_append,
            List.nil_append, List.append_assoc] using hs
      obtain ⟨hnp1, hs1⟩ := noPushBefore_push1 hs0 hnp
      obtain ⟨hnp2, hs2⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpi) (ys := [])
        hs1 hnp1 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpi, rfl⟩)
      simp only [List.length_nil] at hnp2 hs2
      rw [show pc + 2 + (0 + 1) = pc + 3 by omega] at hnp2 hs2
      obtain ⟨hnp3, hs3⟩ := ihp hp1 hs2 hnp2
      obtain ⟨hnp4, hs4⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpdest) (ys := [])
        hs3 hnp3 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpdest, rfl⟩)
      simp only [List.length_nil] at hnp4 hs4
      rw [show pc + 3 + pbs1.length + (0 + 1) = pc + 3 + pbs1.length + 1 by omega] at hnp4 hs4
      obtain ⟨hnp5, hs5⟩ := ihq hq hs4 hnp4
      have hlen : (([0x60, (pc + 3 + pbs1.length).toUInt8, JumpOp.toUInt8 .jumpi] : Bytes) ++ pbs1 ++ [JumpOp.toUInt8 .jumpdest] ++ qbs).length =
          3 + pbs1.length + 1 + qbs.length := by simp only [Nat.toUInt8_eq, UInt8.ofNat_add,
              UInt8.reduceOfNat, List.cons_append, List.nil_append, List.append_assoc,
              List.length_cons, List.length_append]; omega
      rw [hlen]
      simpa only [Nat.add_assoc] using And.intro hnp5 hs5
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrest
      rcases hrest with ⟨pbs2, hp2, _, _, qbs, hq, rfl⟩
      have hs0 : List.Slice cd.toList pc
          (([0x61, ((pc + 4 + pbs2.length) >>> 8).toUInt8, (pc + 4 + pbs2.length).toUInt8] : Bytes) ++
           ([JumpOp.toUInt8 .jumpi] ++ (pbs2 ++ ([JumpOp.toUInt8 .jumpdest] ++ (qbs ++ post))))) := by
        simpa only [Nat.toUInt8_eq, UInt8.ofNat_add, UInt8.reduceOfNat, List.cons_append,
            List.nil_append, List.append_assoc] using hs
      obtain ⟨hnp1, hs1⟩ := noPushBefore_push2 hs0 hnp
      obtain ⟨hnp2, hs2⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpi) (ys := [])
        hs1 hnp1 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpi, rfl⟩)
      simp only [List.length_nil] at hnp2 hs2
      rw [show pc + 3 + (0 + 1) = pc + 4 by omega] at hnp2 hs2
      obtain ⟨hnp3, hs3⟩ := ihp hp2 hs2 hnp2
      obtain ⟨hnp4, hs4⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpdest) (ys := [])
        hs3 hnp3 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpdest, rfl⟩)
      simp only [List.length_nil] at hnp4 hs4
      rw [show pc + 4 + pbs2.length + (0 + 1) = pc + 4 + pbs2.length + 1 by omega] at hnp4 hs4
      obtain ⟨hnp5, hs5⟩ := ihq hq hs4 hnp4
      have hlen : (([0x61, ((pc + 4 + pbs2.length) >>> 8).toUInt8, (pc + 4 + pbs2.length).toUInt8,
          JumpOp.toUInt8 .jumpi] : Bytes) ++ pbs2 ++ [JumpOp.toUInt8 .jumpdest] ++ qbs).length =
          4 + pbs2.length + 1 + qbs.length := by simp only [Nat.toUInt8_eq, UInt8.ofNat_add,
              UInt8.reduceOfNat, List.cons_append, List.nil_append, List.append_assoc,
              List.length_cons, List.length_append]; omega
      rw [hlen]
      simpa only [Nat.add_assoc] using And.intro hnp5 hs5

/-- Look up routine `idx` in `emitRoutines`, yielding its exact byte slice, continuation slice
    `restBs` (the remaining routines immediately following it), and `noPushBefore`. -/
private theorem emitRoutines_lookup {cd : ByteArray} {table : List (Nat × Bool)}
    {pc0 : Nat} {rs : List RoutineOpt} {bs post : Bytes} {actualTab : List (Nat × Bool)}
    (hemit : emitRoutines table pc0 rs = some (bs, actualTab))
    (hslice : List.Slice cd.toList pc0 (bs ++ post))
    (hnp : noPushBefore cd pc0 32 = true)
    {idx : Nat} {r : RoutineOpt} (hr : rs[idx]? = some r) :
    ∃ (loc : Nat) (bodyBs restBs : Bytes),
      actualTab[idx]? = some (loc, r.entryDest) ∧
      r.body.emit table (idx + 1 < rs.length) (if r.entryDest then loc + 1 else loc) = some bodyBs ∧
      (let hereBs := if r.entryDest then JumpOp.toUInt8 .jumpdest :: bodyBs else bodyBs
       List.Slice cd.toList loc (hereBs ++ (restBs ++ post)) ∧
       noPushBefore cd loc 32 = true ∧
       (∀ rNext, rs[idx + 1]? = some rNext →
         ∃ restTab, emitRoutines table (loc + hereBs.length) (rs.drop (idx + 1)) = some (restBs, restTab) ∧
           actualTab.drop (idx + 1) = restTab)) := by
  induction rs generalizing pc0 bs post actualTab idx with
  | nil => simp only [List.length_nil, not_lt_zero, not_false_eq_true, getElem?_neg,
      reduceCtorEq] at hr
  | cons hd tl ih =>
    simp only [emitRoutines, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at hemit
    rcases hemit with ⟨bodyBs, hbody, ⟨restBs, restTab⟩, hrest, rfl, rfl⟩
    let hereBs := if hd.entryDest then JumpOp.toUInt8 .jumpdest :: bodyBs else bodyBs
    have hslice_hd : List.Slice cd.toList pc0 (hereBs ++ (restBs ++ post)) := by
      simpa only [List.append_assoc, hereBs] using hslice
    have hnp_next : noPushBefore cd (pc0 + hereBs.length) 32 = true ∧
        List.Slice cd.toList (pc0 + hereBs.length) (restBs ++ post) := by
      cases hdest : hd.entryDest
      · simp only [hereBs, hdest, Bool.false_eq_true, ↓reduceIte] at hslice_hd ⊢
        simp only [hdest, Bool.false_eq_true, ↓reduceIte] at hbody
        exact noPushBefore_emitFunc hbody hslice_hd hnp
      · simp only [hereBs, hdest, ↓reduceIte] at hslice_hd ⊢
        simp only [hdest, ↓reduceIte] at hbody
        have hs' : List.Slice cd.toList pc0 (JumpOp.toUInt8 .jumpdest :: (bodyBs ++ (restBs ++ post))) := by
          simpa only [List.cons_append] using hslice_hd
        obtain ⟨hnp1, hs1⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpdest) (ys := [])
          hs' hnp rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpdest, rfl⟩)
        simp only [List.length_nil] at hnp1 hs1
        obtain ⟨hnp2, hs2⟩ := noPushBefore_emitFunc hbody hs1 hnp1
        rw [List.length_cons, show pc0 + (bodyBs.length + 1) = pc0 + 1 + bodyBs.length by omega]
        exact ⟨hnp2, hs2⟩
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
      subst hr
      refine ⟨pc0, bodyBs, restBs, rfl, ?_, hslice_hd, hnp, ?_⟩
      · have hne : (!tl.isEmpty) = decide (0 + 1 < (hd :: tl).length) := by
          cases tl <;> simp only [List.isEmpty_nil, Bool.not_true, zero_add, List.length_cons,
              List.length_nil, lt_self_iff_false, decide_false, List.isEmpty_cons, Bool.not_false,
              lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true, decide_true]
        simpa only [zero_add, List.length_cons, lt_add_iff_pos_left, hne] using hbody
      · intro _ _
        exact ⟨restTab, by simpa only [zero_add, List.drop_succ_cons, List.drop_zero,
            hereBs] using hrest, rfl⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hr
      obtain ⟨loc, bbs, rbs, htab, hbe, hs_loc, hnp_loc, hnext⟩ :=
        ih hrest hnp_next.2 hnp_next.1 hr
      refine ⟨loc, bbs, rbs, htab, ?_, hs_loc, hnp_loc, ?_⟩
      · have hlt : decide (j + 1 < tl.length) = decide (j + 1 + 1 < (hd :: tl).length) := by
          simp only [List.length_cons, Nat.add_lt_add_iff_right]
        rw [hlt] at hbe
        exact hbe
      · intro rNext hrNext
        exact hnext rNext (by simpa only [List.getElem?_cons_succ] using hrNext)

/-! ### 4. Operational Semantics `FuncOpt.RunExact` & `ProgOpt.RunExact` -/

/-- Exact operational semantics of `FuncOpt` inside routine `curIdx` of `rs`.
    Supports direct `jumpIf`, zero-cost `fallthrough` to `curIdx + 1`, variable-width `call`/`branch`,
    and full Jaune same-frame and child-call transitions. -/
inductive FuncOpt.RunExact (rs : List RoutineOpt) (ctx : CallContext) :
    Nat → Frame.State → FuncOpt → Frame.Run.End → Prop where
  | last {i s o out} :
      HaltOp.step ctx s o = out →
      FuncOpt.RunExact rs ctx i s (.last o) (.exit out)
  | nextExit {i s op f exitVal} :
      (∀ pc, NextOp.step ⟨pc, ctx, s⟩ op = .exit exitVal) →
      FuncOpt.RunExact rs ctx i s (.next op f) (.exit (.ok exitVal))
  | nextStep {i s s' op f e} :
      (∀ pc, NextOp.step ⟨pc, ctx, s⟩ op = .next (pc + op.size) s') →
      FuncOpt.RunExact rs ctx i s' f e →
      FuncOpt.RunExact rs ctx i s (.next op f) e
  | nextSpawnDone {i s op f child pending result s' e} :
      (∀ pc, NextOp.step ⟨pc, ctx, s⟩ op = .spawn child pending (pc + op.size)) →
      enter child = .done result →
      resumeCaller ctx.block.rules child pending result = .ok s' →
      FuncOpt.RunExact rs ctx i s' f e →
      FuncOpt.RunExact rs ctx i s (.next op f) e
  | nextSpawnDoneEnd {i s op f child pending result out} :
      (∀ pc, NextOp.step ⟨pc, ctx, s⟩ op = .spawn child pending (pc + op.size)) →
      enter child = .done result →
      resumeCaller ctx.block.rules child pending result = .error out →
      FuncOpt.RunExact rs ctx i s (.next op f) (.exit out)
  | nextSpawnRan {i s op f child pending cr raw s' e} :
      (∀ pc, NextOp.step ⟨pc, ctx, s⟩ op = .spawn child pending (pc + op.size)) →
      enter child = .run cr →
      Nonempty (Frame.Run cr (.exit raw)) →
      resumeCaller ctx.block.rules child pending (raw >>= settle child) = .ok s' →
      FuncOpt.RunExact rs ctx i s' f e →
      FuncOpt.RunExact rs ctx i s (.next op f) e
  | nextSpawnRanEnd {i s op f child pending cr raw out} :
      (∀ pc, NextOp.step ⟨pc, ctx, s⟩ op = .spawn child pending (pc + op.size)) →
      enter child = .run cr →
      Nonempty (Frame.Run cr (.exit raw)) →
      resumeCaller ctx.block.rules child pending (raw >>= settle child) = .error out →
      FuncOpt.RunExact rs ctx i s (.next op f) (.exit out)
  | branchZero {i s rest f g e} :
      s.machine.stack = 0 :: rest →
      13 ≤ s.machine.gasLeft →
      rest.length + 1 < 1024 →
      FuncOpt.RunExact rs ctx i (wordPost s rest 13) f e →
      FuncOpt.RunExact rs ctx i s (.branch f g) e
  | branchSucc {i s w rest f g e} :
      w ≠ 0 →
      s.machine.stack = w :: rest →
      14 ≤ s.machine.gasLeft →
      rest.length + 1 < 1024 →
      FuncOpt.RunExact rs ctx i (wordPost s rest 14) g e →
      FuncOpt.RunExact rs ctx i s (.branch f g) e
  | jumpIfZero {i s rest k onZero e} :
      s.machine.stack = 0 :: rest →
      13 ≤ s.machine.gasLeft →
      rest.length + 1 < 1024 →
      FuncOpt.RunExact rs ctx i (wordPost s rest 13) onZero e →
      FuncOpt.RunExact rs ctx i s (.jumpIf k onZero) e
  | jumpIfSucc {i s w rest k r onZero e} :
      w ≠ 0 →
      s.machine.stack = w :: rest →
      rs[k]? = some r →
      r.entryDest = true →
      14 ≤ s.machine.gasLeft →
      rest.length + 1 < 1024 →
      FuncOpt.RunExact rs ctx k (wordPost s rest 14) r.body e →
      FuncOpt.RunExact rs ctx i s (.jumpIf k onZero) e
  | call {i s k r e} :
      rs[k]? = some r →
      r.entryDest = true →
      12 ≤ s.machine.gasLeft →
      s.machine.stack.length < 1024 →
      FuncOpt.RunExact rs ctx k (wordPost s s.machine.stack 12) r.body e →
      FuncOpt.RunExact rs ctx i s (.call k) e
  | fallthroughNoDest {i s rNext e} :
      rs[i + 1]? = some rNext →
      rNext.entryDest = false →
      FuncOpt.RunExact rs ctx (i + 1) s rNext.body e →
      FuncOpt.RunExact rs ctx i s .fallthrough e
  | fallthroughWithDest {i s rNext e} :
      rs[i + 1]? = some rNext →
      rNext.entryDest = true →
      1 ≤ s.machine.gasLeft →
      FuncOpt.RunExact rs ctx (i + 1) (wordPost s s.machine.stack 1) rNext.body e →
      FuncOpt.RunExact rs ctx i s .fallthrough e

/-- Whole-program exact run for `ProgOpt` starting at PC 0 (routine 0). -/
def ProgOpt.RunExact (p : ProgOpt) (ctx : CallContext) (s : Frame.State) (e : Frame.Run.End) : Prop :=
  ∃ r0, p.routines[0]? = some r0 ∧
    (if r0.entryDest then
      1 ≤ s.machine.gasLeft ∧ FuncOpt.RunExact p.routines ctx 0 (wordPost s s.machine.stack 1) r0.body e
    else
      FuncOpt.RunExact p.routines ctx 0 s r0.body e)

/-! ### 5. Soundness Proof (`FuncOpt.compile_sound` & `ProgOpt.compile_run_eq`) -/

private theorem emitRoutines_cons_next {cd : ByteArray} {table : List (Nat × Bool)}
    {pc : Nat} {rs : List RoutineOpt} {idx : Nat} {rNext : RoutineOpt} {post : Bytes}
    {restTab : List (Nat × Bool)}
    (hrNext : rs[idx + 1]? = some rNext)
    (hemit : emitRoutines table pc (rs.drop (idx + 1)) = some (post, restTab))
    (hs : List.Slice cd.toList pc post) :
    ∃ (bodyBs remBs : Bytes),
      rNext.body.emit table (idx + 2 < rs.length) (if rNext.entryDest then pc + 1 else pc) = some bodyBs ∧
      (let hereBs := if rNext.entryDest then JumpOp.toUInt8 .jumpdest :: bodyBs else bodyBs
       List.Slice cd.toList pc (hereBs ++ remBs) ∧
       (∀ rNext2, rs[idx + 2]? = some rNext2 →
         ∃ restTab2, emitRoutines table (pc + hereBs.length) (rs.drop (idx + 2)) = some (remBs, restTab2) ∧
           restTab.drop 1 = restTab2)) := by
  have hlt : idx + 1 < rs.length := (List.getElem?_eq_some_iff.mp hrNext).1
  have hdrop : rs.drop (idx + 1) = rNext :: rs.drop (idx + 2) := by
    rw [List.drop_eq_getElem_cons hlt]
    have hget : rs[idx + 1] = rNext := (List.getElem?_eq_some_iff.mp hrNext).2
    rw [hget]
  rw [hdrop] at hemit
  simp only [emitRoutines, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq, Prod.mk.injEq] at hemit
  rcases hemit with ⟨bodyBs, hbody, ⟨remBs, remTab⟩, hrem, rfl, rfl⟩
  have hcan : (!(rs.drop (idx + 2)).isEmpty) = decide (idx + 2 < rs.length) := by
    cases h : rs.drop (idx + 2) with
    | nil =>
      have hle : rs.length ≤ idx + 2 := List.drop_eq_nil_iff.mp h
      simp only [List.isEmpty_nil, Bool.not_true, show ¬(idx + 2 < rs.length) by omega,
          decide_false]
    | cons _ _ =>
      have hlt2 : idx + 2 < rs.length := by
        by_contra hge
        have : rs.drop (idx + 2) = [] := List.drop_eq_nil_iff.mpr (by omega)
        rw [this] at h; cases h
      simp only [List.isEmpty_cons, Bool.not_false, hlt2, decide_true]
  refine ⟨bodyBs, remBs, by simpa only [hcan] using hbody, hs, ?_⟩
  intro _ _
  exact ⟨remTab, hrem, rfl⟩

theorem FuncOpt.compile_sound {p : ProgOpt} {bs : Bytes} {ctx : CallContext}
    {i : Nat} {s : Frame.State} {f : FuncOpt} {e : Frame.Run.End}
    (hprog : ProgOpt.compile p = some bs)
    (hcode : ctx.code = ByteArray.mk bs.toArray)
    (hrun : FuncOpt.RunExact p.routines ctx i s f e) :
    ∀ {canFall : Bool} {pc : Nat} {cp post : Bytes},
      f.emit (solveTable p.routines) canFall pc = some cp →
      List.Slice ctx.code.toList pc (cp ++ post) →
      noPushBefore ctx.code pc 32 = true →
      (canFall = true → ∀ rNext, p.routines[i + 1]? = some rNext →
        ∃ restTab, emitRoutines (solveTable p.routines) (pc + cp.length) (p.routines.drop (i + 1)) = some (post, restTab) ∧
          (solveTable p.routines).drop (i + 1) = restTab) →
      Nonempty (Frame.Run ⟨pc, ctx, s⟩ e) := by
  have hcode_list : ctx.code.toList = bs := by
    rw [hcode, byteArray_toList_eq_data_toList]
  have htable_slice : List.Slice ctx.code.toList 0 (bs ++ []) := by
    rw [hcode_list, List.append_nil]; exact List.slice_refl _
  have hemit_prog : emitRoutines (solveTable p.routines) 0 p.routines = some (bs, solveTable p.routines) := by
    simp only [ProgOpt.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hprog
    rcases hprog with ⟨_, _, ⟨bs', actualTab⟩, he, _, heq, rfl⟩
    have hab : actualTab = solveTable p.routines := guard_eq_some_prop heq
    rw [hab] at he; exact he
  induction hrun with
  | @last i0 s0 o0 out0 hstep =>
    intro canFall pc cp post hcomp hslice _ _
    simp only [FuncOpt.emit, Option.pure_def, Option.some.injEq] at hcomp
    subst hcomp
    have hdec := getOp_of_slice_halt (List.slice_prefix hslice)
    have hs : step ⟨pc, ctx, s0⟩ = (HaltOp.step ctx s0 o0).map Step.exit := step_of_halt hdec
    rw [hstep] at hs
    exact ⟨Frame.Run.halt hs⟩
  | @nextExit i0 s0 op f0 exitVal hstep =>
    intro canFall pc cp post hcomp hslice _ _
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨_, _, fbs, _, rfl⟩
    have hs1 : List.Slice ctx.code.toList pc (NextOp.toBytes op ++ (fbs ++ post)) := by
      simpa only [List.append_assoc] using hslice
    have hdec := getOp_of_slice_next (List.slice_prefix hs1)
    have hs : step ⟨pc, ctx, s0⟩ = .ok (.exit exitVal) := by rw [step_of_next hdec, hstep pc]
    exact ⟨Frame.Run.halt hs⟩
  | @nextStep i0 s0 s' op f0 e0 hstep _ ih =>
    intro canFall pc cp post hcomp hslice hnp hcont
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨_, hguard, fbs, hfbs, rfl⟩
    have hacc : NextOp.immAccepted op = true := guard_eq_some_prop hguard
    have hs1 : List.Slice ctx.code.toList pc (NextOp.toBytes op ++ (fbs ++ post)) := by
      simpa only [List.append_assoc] using hslice
    have hdec := getOp_of_slice_next (List.slice_prefix hs1)
    have hs : step ⟨pc, ctx, s0⟩ = .ok (.next (pc + op.size) s') := by rw [step_of_next hdec, hstep pc]
    obtain ⟨hnp', hs'⟩ := noPushBefore_nextOp hacc hs1 hnp
    have hcont' : canFall = true → ∀ rNext, p.routines[i0 + 1]? = some rNext →
        ∃ restTab, emitRoutines (solveTable p.routines) (pc + op.size + fbs.length)
          (p.routines.drop (i0 + 1)) = some (post, restTab) ∧
          (solveTable p.routines).drop (i0 + 1) = restTab := by
      intro hcf rNext hrNext
      have hlen : pc + (NextOp.toBytes op ++ fbs).length = pc + op.size + fbs.length := by
        rw [List.length_append, NextOp.length_toBytes, Nat.add_assoc]
      have hn := hcont hcf rNext hrNext
      rw [hlen] at hn
      exact hn
    obtain ⟨restRun⟩ := ih hfbs hs' hnp' hcont'
    exact ⟨Frame.Run.next hs restRun⟩
  | @nextSpawnDone i0 s0 op f0 child pending result s' e0 hstep he hr _ ih =>
    intro canFall pc cp post hcomp hslice hnp hcont
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨_, hguard, fbs, hfbs, rfl⟩
    have hacc : NextOp.immAccepted op = true := guard_eq_some_prop hguard
    have hs1 : List.Slice ctx.code.toList pc (NextOp.toBytes op ++ (fbs ++ post)) := by
      simpa only [List.append_assoc] using hslice
    have hdec := getOp_of_slice_next (List.slice_prefix hs1)
    have hs : step ⟨pc, ctx, s0⟩ = .ok (.spawn child pending (pc + op.size)) := by rw [step_of_next hdec, hstep pc]
    obtain ⟨hnp', hs'⟩ := noPushBefore_nextOp hacc hs1 hnp
    have hcont' : canFall = true → ∀ rNext, p.routines[i0 + 1]? = some rNext →
        ∃ restTab, emitRoutines (solveTable p.routines) (pc + op.size + fbs.length)
          (p.routines.drop (i0 + 1)) = some (post, restTab) ∧
          (solveTable p.routines).drop (i0 + 1) = restTab := by
      intro hcf rNext hrNext
      have hlen : pc + (NextOp.toBytes op ++ fbs).length = pc + op.size + fbs.length := by
        rw [List.length_append, NextOp.length_toBytes, Nat.add_assoc]
      have hn := hcont hcf rNext hrNext
      rw [hlen] at hn
      exact hn
    obtain ⟨restRun⟩ := ih hfbs hs' hnp' hcont'
    exact ⟨Frame.Run.callDone hs he hr restRun⟩
  | @nextSpawnDoneEnd i0 s0 op f0 child pending result out0 hstep he hr =>
    intro canFall pc cp post hcomp hslice _ _
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨_, _, fbs, _, rfl⟩
    have hs1 : List.Slice ctx.code.toList pc (NextOp.toBytes op ++ (fbs ++ post)) := by
      simpa only [List.append_assoc] using hslice
    have hdec := getOp_of_slice_next (List.slice_prefix hs1)
    have hs : step ⟨pc, ctx, s0⟩ = .ok (.spawn child pending (pc + op.size)) := by rw [step_of_next hdec, hstep pc]
    exact ⟨Frame.Run.callDoneEnd hs he hr⟩
  | @nextSpawnRan i0 s0 op f0 child pending cr raw s' e0 hstep he hchild hr _ ih =>
    intro canFall pc cp post hcomp hslice hnp hcont
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨_, hguard, fbs, hfbs, rfl⟩
    have hacc : NextOp.immAccepted op = true := guard_eq_some_prop hguard
    have hs1 : List.Slice ctx.code.toList pc (NextOp.toBytes op ++ (fbs ++ post)) := by
      simpa only [List.append_assoc] using hslice
    have hdec := getOp_of_slice_next (List.slice_prefix hs1)
    have hs : step ⟨pc, ctx, s0⟩ = .ok (.spawn child pending (pc + op.size)) := by rw [step_of_next hdec, hstep pc]
    obtain ⟨hnp', hs'⟩ := noPushBefore_nextOp hacc hs1 hnp
    have hcont' : canFall = true → ∀ rNext, p.routines[i0 + 1]? = some rNext →
        ∃ restTab, emitRoutines (solveTable p.routines) (pc + op.size + fbs.length)
          (p.routines.drop (i0 + 1)) = some (post, restTab) ∧
          (solveTable p.routines).drop (i0 + 1) = restTab := by
      intro hcf rNext hrNext
      have hlen : pc + (NextOp.toBytes op ++ fbs).length = pc + op.size + fbs.length := by
        rw [List.length_append, NextOp.length_toBytes, Nat.add_assoc]
      have hn := hcont hcf rNext hrNext
      rw [hlen] at hn
      exact hn
    obtain ⟨childRun⟩ := hchild
    obtain ⟨restRun⟩ := ih hfbs hs' hnp' hcont'
    exact ⟨Frame.Run.callRan hs he childRun hr restRun⟩
  | @nextSpawnRanEnd i0 s0 op f0 child pending cr raw out0 hstep he hchild hr =>
    intro canFall pc cp post hcomp hslice _ _
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨_, _, fbs, _, rfl⟩
    have hs1 : List.Slice ctx.code.toList pc (NextOp.toBytes op ++ (fbs ++ post)) := by
      simpa only [List.append_assoc] using hslice
    have hdec := getOp_of_slice_next (List.slice_prefix hs1)
    have hs : step ⟨pc, ctx, s0⟩ = .ok (.spawn child pending (pc + op.size)) := by rw [step_of_next hdec, hstep pc]
    obtain ⟨childRun⟩ := hchild
    exact ⟨Frame.Run.callRanEnd hs he childRun hr⟩
  | @branchZero i0 s0 rest f0 g0 e0 hstk hgas hroom _ ih =>
    intro canFall pc cp post hcomp hslice hnp _
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff] at hcomp
    rcases hcomp with ⟨pbs1, hp1, hrest⟩
    split at hrest
    · rename_i hlt256
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrest
      rcases hrest with ⟨qbs, _, rfl⟩
      let loc := pc + 3 + pbs1.length
      have hs0 : List.Slice ctx.code.toList pc
          (pushAddrBytes loc ++ ([JumpOp.toUInt8 .jumpi] ++ (pbs1 ++ ([JumpOp.toUInt8 .jumpdest] ++ (qbs ++ post))))) := by
        simpa only [pushAddrBytes, hlt256, ↓reduceIte, Nat.toUInt8_eq, UInt8.ofNat_add,
            UInt8.reduceOfNat, List.cons_append, List.nil_append, List.append_assoc,
            loc] using hslice
      obtain ⟨locW, _, hstep1, hnp1, hs1⟩ := step_pushAddr (s := s0) (by omega) hs0 hnp
        (by unfold Gas.veryLow; omega) (by rw [hstk, List.length_cons]; exact hroom)
      have hplen : (pushAddrBytes loc).length = 2 := by
        simp only [pushAddrBytes, hlt256, ↓reduceIte, Nat.toUInt8_eq, UInt8.ofNat_add,
          UInt8.reduceOfNat, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, loc]
      rw [hplen] at hstep1 hnp1 hs1
      have hdec2 := getOp_of_slice_jump (List.slice_prefix hs1)
      have hstep2 := Forward.step_jumpi_fall
        (r := ⟨pc + 2, ctx, wordPost s0 (locW :: s0.machine.stack) Gas.veryLow⟩)
        hdec2 (by dsimp only [wordPost]; rw [hstk])
        (by dsimp only [wordPost]; unfold Gas.veryLow Gas.high; omega)
      obtain ⟨hnp2, hs2⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpi) (ys := [])
        hs1 hnp1 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpi, rfl⟩)
      simp only [List.length_nil] at hnp2 hs2
      rw [show pc + 2 + (0 + 1) = pc + 3 by omega] at hnp2 hs2
      obtain ⟨restRun⟩ := ih hp1 hs2 hnp2 (by intro h; cases h)
      have hpost : wordPost (wordPost s0 (locW :: s0.machine.stack) Gas.veryLow) rest Gas.high =
          wordPost s0 rest 13 := by rw [wordPost_wordPost]; rfl
      rw [hpost] at hstep2
      exact ⟨Frame.Run.next hstep1 (Frame.Run.next hstep2 restRun)⟩
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrest
      rcases hrest with ⟨pbs2, hp2, _, hgloc, qbs, _, rfl⟩
      have hloc : pc + 4 + pbs2.length < 2 ^ 16 := guard_eq_some_prop hgloc
      let loc := pc + 4 + pbs2.length
      let locBytes : Bytes := [(loc >>> 8).toUInt8, loc.toUInt8]
      have hs0 : List.Slice ctx.code.toList pc
          (pushToB8L locBytes ++ ([JumpOp.toUInt8 .jumpi] ++ (pbs2 ++ ([JumpOp.toUInt8 .jumpdest] ++ (qbs ++ post))))) := by
        simpa only [pushToB8L, pushToB8, Nat.toUInt8_eq, UInt8.ofNat_add, UInt8.reduceOfNat,
            List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, UInt8.reduceAdd,
            List.cons_append, List.nil_append, List.append_assoc, loc, locBytes] using hslice
      have hdec1 : NextOp.At ctx.code pc (.push locBytes (by simp only [Nat.toUInt8_eq,
          List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.reduceLeDiff,
          locBytes])) :=
        getOp_of_slice_push (by simp only [Nat.toUInt8_eq, List.length_cons, List.length_nil,
            zero_add, Nat.reduceAdd, Nat.reduceLeDiff, locBytes]) (List.slice_prefix hs0)
      have hstep1 := Forward.step_push (r := ⟨pc, ctx, s0⟩) hdec1 (by simp only [Nat.toUInt8_eq,
          ne_eq, reduceCtorEq, not_false_eq_true, locBytes])
        (by dsimp only; unfold Gas.veryLow; omega) (by dsimp only; rw [hstk, List.length_cons]; exact hroom)
      have hs0' : List.Slice ctx.code.toList pc
          (([0x61, (loc >>> 8).toUInt8, loc.toUInt8] : Bytes) ++
           ([JumpOp.toUInt8 .jumpi] ++ (pbs2 ++ ([JumpOp.toUInt8 .jumpdest] ++ (qbs ++ post))))) := by
        simpa only [Nat.toUInt8_eq, UInt8.ofNat_add, UInt8.reduceOfNat, List.cons_append,
            List.nil_append, List.append_assoc, loc] using hslice
      obtain ⟨hnp1, hs1⟩ := noPushBefore_push2 hs0' hnp
      have hdec2 := getOp_of_slice_jump (List.slice_prefix hs1)
      have hstep2 := Forward.step_jumpi_fall
        (r := ⟨pc + locBytes.length + 1, ctx, wordPost s0 (Bytes.toU256 locBytes :: s0.machine.stack) Gas.veryLow⟩)
        (by simpa only [Nat.toUInt8_eq, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
            locBytes] using hdec2) (by dsimp only [wordPost]; rw [hstk])
        (by dsimp only [wordPost]; unfold Gas.veryLow Gas.high; omega)
      obtain ⟨hnp2, hs2⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpi) (ys := [])
        hs1 hnp1 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpi, rfl⟩)
      simp only [List.length_nil] at hnp2 hs2
      rw [show pc + 3 + (0 + 1) = pc + 4 by omega] at hnp2 hs2
      obtain ⟨restRun⟩ := ih hp2 hs2 hnp2 (by intro h; cases h)
      have hpost : wordPost (wordPost s0 (Bytes.toU256 locBytes :: s0.machine.stack) Gas.veryLow) rest Gas.high =
          wordPost s0 rest 13 := by rw [wordPost_wordPost]; rfl
      have hpc2 : pc + locBytes.length + 1 + 1 = pc + 4 := by
        simp only [Nat.toUInt8_eq, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
          locBytes]
      rw [hpost, hpc2] at hstep2
      exact ⟨Frame.Run.next hstep1 (Frame.Run.next hstep2 restRun)⟩
  | @branchSucc i0 s0 w rest f0 g0 e0 hw hstk hgas hroom _ ih =>
    intro canFall pc cp post hcomp hslice hnp hcont
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff] at hcomp
    rcases hcomp with ⟨pbs1, hp1, hrest⟩
    split at hrest
    · rename_i hlt256
      simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrest
      rcases hrest with ⟨qbs, hq, rfl⟩
      let loc := pc + 3 + pbs1.length
      have hs0 : List.Slice ctx.code.toList pc
          (pushAddrBytes loc ++ ([JumpOp.toUInt8 .jumpi] ++ (pbs1 ++ ([JumpOp.toUInt8 .jumpdest] ++ (qbs ++ post))))) := by
        simpa only [pushAddrBytes, hlt256, ↓reduceIte, Nat.toUInt8_eq, UInt8.ofNat_add,
            UInt8.reduceOfNat, List.cons_append, List.nil_append, List.append_assoc,
            loc] using hslice
      obtain ⟨locW, hlocW, hstep1, hnp1, hs1⟩ := step_pushAddr (s := s0) (by omega) hs0 hnp
        (by unfold Gas.veryLow; omega) (by rw [hstk, List.length_cons]; exact hroom)
      have hplen : (pushAddrBytes loc).length = 2 := by
        simp only [pushAddrBytes, hlt256, ↓reduceIte, Nat.toUInt8_eq, UInt8.ofNat_add,
          UInt8.reduceOfNat, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, loc]
      rw [hplen] at hstep1 hnp1 hs1
      have hdec2 := getOp_of_slice_jump (List.slice_prefix hs1)
      obtain ⟨hnp2, hs2⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpi) (ys := [])
        hs1 hnp1 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpi, rfl⟩)
      simp only [List.length_nil] at hnp2 hs2
      rw [show pc + 2 + (0 + 1) = pc + 3 by omega] at hnp2 hs2
      obtain ⟨hnp3, hs3⟩ := noPushBefore_emitFunc hp1 hs2 hnp2
      have hjd_slice : List.Slice ctx.code.toList loc [JumpOp.toUInt8 .jumpdest] := List.slice_prefix hs3
      have hdec3 := getOp_of_slice_jump hjd_slice
      have hjb := jumpable_of_slice_jumpdest hjd_slice hnp3
      have hstep2 := Forward.step_jumpi_taken
        (r := ⟨pc + 2, ctx, wordPost s0 (locW :: s0.machine.stack) Gas.veryLow⟩)
        hdec2 (by dsimp only [wordPost]; rw [hstk]) hw
        (by simpa only [hlocW] using hjb)
        (by dsimp only [wordPost]; unfold Gas.veryLow Gas.high; omega)
      rw [hlocW] at hstep2
      have hstep3 := Forward.step_jumpdest
        (r := ⟨loc, ctx, wordPost (wordPost s0 (locW :: s0.machine.stack) Gas.veryLow) rest Gas.high⟩)
        hdec3 (by dsimp only [wordPost]; unfold Gas.veryLow Gas.high Gas.jumpdest; omega)
      obtain ⟨hnp4, hs4⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpdest) (ys := [])
        hs3 hnp3 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpdest, rfl⟩)
      simp only [List.length_nil] at hnp4 hs4
      have hcont' : canFall = true → ∀ rNext, p.routines[i0 + 1]? = some rNext →
          ∃ restTab, emitRoutines (solveTable p.routines) (loc + 1 + qbs.length)
            (p.routines.drop (i0 + 1)) = some (post, restTab) ∧
            (solveTable p.routines).drop (i0 + 1) = restTab := by
        intro hcf rNext hrNext
        have hlen : pc + (([0x60, loc.toUInt8, JumpOp.toUInt8 .jumpi] : Bytes) ++ pbs1 ++ [JumpOp.toUInt8 .jumpdest] ++ qbs).length =
            loc + 1 + qbs.length := by simp only [Nat.toUInt8_eq, UInt8.ofNat_add,
                UInt8.reduceOfNat, List.cons_append, List.nil_append, List.append_assoc,
                List.length_cons, List.length_append, loc]; omega
        have hn := hcont hcf rNext hrNext
        rw [hlen] at hn
        exact hn
      obtain ⟨restRun⟩ := ih hq hs4 hnp4 hcont'
      have hpost : wordPost (wordPost (wordPost s0 (locW :: s0.machine.stack) Gas.veryLow) rest Gas.high)
          (wordPost (wordPost s0 (locW :: s0.machine.stack) Gas.veryLow) rest Gas.high).machine.stack Gas.jumpdest =
          wordPost s0 rest 14 := by simp only [wordPost, Gas.veryLow, Gas.high, Nat.sub_sub,
              Nat.reduceAdd, Gas.jumpdest]
      rw [hpost] at hstep3
      exact ⟨Frame.Run.next hstep1 (Frame.Run.next hstep2 (Frame.Run.next hstep3 restRun))⟩
    · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hrest
      rcases hrest with ⟨pbs2, hp2, _, hgloc, qbs, hq, rfl⟩
      have hloc : pc + 4 + pbs2.length < 2 ^ 16 := guard_eq_some_prop hgloc
      let loc := pc + 4 + pbs2.length
      let locBytes : Bytes := [(loc >>> 8).toUInt8, loc.toUInt8]
      have hs0 : List.Slice ctx.code.toList pc
          (pushToB8L locBytes ++ ([JumpOp.toUInt8 .jumpi] ++ (pbs2 ++ ([JumpOp.toUInt8 .jumpdest] ++ (qbs ++ post))))) := by
        simpa only [pushToB8L, pushToB8, Nat.toUInt8_eq, UInt8.ofNat_add, UInt8.reduceOfNat,
            List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, UInt8.reduceAdd,
            List.cons_append, List.nil_append, List.append_assoc, loc, locBytes] using hslice
      have hdec1 : NextOp.At ctx.code pc (.push locBytes (by simp only [Nat.toUInt8_eq,
          List.length_cons, List.length_nil, zero_add, Nat.reduceAdd, Nat.reduceLeDiff,
          locBytes])) :=
        getOp_of_slice_push (by simp only [Nat.toUInt8_eq, List.length_cons, List.length_nil,
            zero_add, Nat.reduceAdd, Nat.reduceLeDiff, locBytes]) (List.slice_prefix hs0)
      have hstep1 := Forward.step_push (r := ⟨pc, ctx, s0⟩) hdec1 (by simp only [Nat.toUInt8_eq,
          ne_eq, reduceCtorEq, not_false_eq_true, locBytes])
        (by dsimp only; unfold Gas.veryLow; omega) (by dsimp only; rw [hstk, List.length_cons]; exact hroom)
      have hs0' : List.Slice ctx.code.toList pc
          (([0x61, (loc >>> 8).toUInt8, loc.toUInt8] : Bytes) ++
           ([JumpOp.toUInt8 .jumpi] ++ (pbs2 ++ ([JumpOp.toUInt8 .jumpdest] ++ (qbs ++ post))))) := by
        simpa only [Nat.toUInt8_eq, UInt8.ofNat_add, UInt8.reduceOfNat, List.cons_append,
            List.nil_append, List.append_assoc, loc] using hslice
      obtain ⟨hnp1, hs1⟩ := noPushBefore_push2 hs0' hnp
      have hdec2 := getOp_of_slice_jump (List.slice_prefix hs1)
      obtain ⟨hnp2, hs2⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpi) (ys := [])
        hs1 hnp1 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpi, rfl⟩)
      simp only [List.length_nil] at hnp2 hs2
      rw [show pc + 3 + (0 + 1) = pc + 4 by omega] at hnp2 hs2
      obtain ⟨hnp3, hs3⟩ := noPushBefore_emitFunc hp2 hs2 hnp2
      have hjd_slice : List.Slice ctx.code.toList loc [JumpOp.toUInt8 .jumpdest] := List.slice_prefix hs3
      have hdec3 := getOp_of_slice_jump hjd_slice
      have hjb := jumpable_of_slice_jumpdest hjd_slice hnp3
      have hloc_u256 : (Bytes.toU256 locBytes).toNat = loc := toU256_push2_loc' hloc
      have hstep2 := Forward.step_jumpi_taken
        (r := ⟨pc + locBytes.length + 1, ctx, wordPost s0 (Bytes.toU256 locBytes :: s0.machine.stack) Gas.veryLow⟩)
        (by simpa only [Nat.toUInt8_eq, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
            locBytes] using hdec2) (by dsimp only [wordPost]; rw [hstk]) hw
        (by simpa only [hloc_u256] using hjb)
        (by dsimp only [wordPost]; unfold Gas.veryLow Gas.high; omega)
      rw [hloc_u256] at hstep2
      have hstep3 := Forward.step_jumpdest
        (r := ⟨loc, ctx, wordPost (wordPost s0 (Bytes.toU256 locBytes :: s0.machine.stack) Gas.veryLow) rest Gas.high⟩)
        hdec3 (by dsimp only [wordPost]; unfold Gas.veryLow Gas.high Gas.jumpdest; omega)
      obtain ⟨hnp4, hs4⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpdest) (ys := [])
        hs3 hnp3 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpdest, rfl⟩)
      simp only [List.length_nil] at hnp4 hs4
      have hcont' : canFall = true → ∀ rNext, p.routines[i0 + 1]? = some rNext →
          ∃ restTab, emitRoutines (solveTable p.routines) (loc + 1 + qbs.length)
            (p.routines.drop (i0 + 1)) = some (post, restTab) ∧
            (solveTable p.routines).drop (i0 + 1) = restTab := by
        intro hcf rNext hrNext
        have hlen : pc + (([0x61, (loc >>> 8).toUInt8, loc.toUInt8, JumpOp.toUInt8 .jumpi] : Bytes) ++ pbs2 ++ [JumpOp.toUInt8 .jumpdest] ++ qbs).length =
            loc + 1 + qbs.length := by simp only [Nat.toUInt8_eq, UInt8.ofNat_add,
                UInt8.reduceOfNat, List.cons_append, List.nil_append, List.append_assoc,
                List.length_cons, List.length_append, loc]; omega
        have hn := hcont hcf rNext hrNext
        rw [hlen] at hn
        exact hn
      obtain ⟨restRun⟩ := ih hq hs4 hnp4 hcont'
      have hpost : wordPost (wordPost (wordPost s0 (Bytes.toU256 locBytes :: s0.machine.stack) Gas.veryLow) rest Gas.high)
          (wordPost (wordPost s0 (Bytes.toU256 locBytes :: s0.machine.stack) Gas.veryLow) rest Gas.high).machine.stack Gas.jumpdest =
          wordPost s0 rest 14 := by simp only [wordPost, Gas.veryLow, Gas.high, Nat.sub_sub,
              Nat.reduceAdd, Gas.jumpdest]
      rw [hpost] at hstep3
      exact ⟨Frame.Run.next hstep1 (Frame.Run.next hstep2 (Frame.Run.next hstep3 restRun))⟩
  | @jumpIfZero i0 s0 rest k onZero e0 hstk hgas hroom _ ih =>
    intro canFall pc cp post hcomp hslice hnp hcont
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨⟨loc, _⟩, _, _, _, _, hgloc, zbs, hz, rfl⟩
    have hloc : loc < 2 ^ 16 := guard_eq_some_prop hgloc
    have hs0 : List.Slice ctx.code.toList pc (pushAddrBytes loc ++ ([JumpOp.toUInt8 .jumpi] ++ (zbs ++ post))) := by
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using hslice
    obtain ⟨locW, _, hstep1, hnp1, hs1⟩ := step_pushAddr (s := s0) hloc hs0 hnp
      (by unfold Gas.veryLow; omega) (by rw [hstk, List.length_cons]; exact hroom)
    have hdec2 := getOp_of_slice_jump (List.slice_prefix hs1)
    have hstep2 := Forward.step_jumpi_fall
      (r := ⟨pc + (pushAddrBytes loc).length, ctx, wordPost s0 (locW :: s0.machine.stack) Gas.veryLow⟩)
      hdec2 (by dsimp only [wordPost]; rw [hstk])
      (by dsimp only [wordPost]; unfold Gas.veryLow Gas.high; omega)
    obtain ⟨hnp2, hs2⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpi) (ys := [])
      hs1 hnp1 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpi, rfl⟩)
    simp only [List.length_nil] at hnp2 hs2
    have hpc : pc + (pushAddrBytes loc).length + (0 + 1) = pc + (pushAddrBytes loc ++ [JumpOp.toUInt8 .jumpi]).length := by
      simp only [zero_add, Nat.add_assoc, List.length_append, List.length_cons, List.length_nil]
    rw [hpc] at hnp2 hs2
    have hcont' : canFall = true → ∀ rNext, p.routines[i0 + 1]? = some rNext →
        ∃ restTab, emitRoutines (solveTable p.routines) (pc + (pushAddrBytes loc ++ [JumpOp.toUInt8 .jumpi]).length + zbs.length)
          (p.routines.drop (i0 + 1)) = some (post, restTab) ∧
          (solveTable p.routines).drop (i0 + 1) = restTab := by
      intro hcf rNext hrNext
      have hlen : pc + (pushAddrBytes loc ++ [JumpOp.toUInt8 .jumpi] ++ zbs).length =
          pc + (pushAddrBytes loc ++ [JumpOp.toUInt8 .jumpi]).length + zbs.length := by
        simp only [List.append_assoc, List.cons_append, List.nil_append, List.length_append,
            List.length_cons, List.length_nil, zero_add]; omega
      have hn := hcont hcf rNext hrNext
      rw [hlen] at hn
      exact hn
    obtain ⟨restRun⟩ := ih hz hs2 hnp2 hcont'
    have hpost : wordPost (wordPost s0 (locW :: s0.machine.stack) Gas.veryLow) rest Gas.high =
        wordPost s0 rest 13 := by rw [wordPost_wordPost]; rfl
    have hpc2 : pc + (pushAddrBytes loc).length + 1 = pc + (pushAddrBytes loc ++ [JumpOp.toUInt8 .jumpi]).length := by
      simp only [Nat.add_assoc, List.length_append, List.length_cons, List.length_nil, zero_add]
    rw [hpost, hpc2] at hstep2
    exact ⟨Frame.Run.next hstep1 (Frame.Run.next hstep2 restRun)⟩
  | @jumpIfSucc i0 s0 w rest k r onZero e0 hw hstk hr hdest hgas hroom _ ih =>
    intro canFall pc cp post hcomp hslice hnp _
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨⟨loc, _⟩, htget, _, _, _, hgloc, zbs, _, rfl⟩
    have hloc : loc < 2 ^ 16 := guard_eq_some_prop hgloc
    obtain ⟨loc', bbs', rbs', htab', hbe', hs_loc', hnp_loc', hnext'⟩ :=
      emitRoutines_lookup hemit_prog htable_slice (noPushBefore_zero _ 32) hr
    rw [htab'] at htget
    simp only [Option.some.injEq, Prod.mk.injEq] at htget
    rcases htget with ⟨hloc_eq, _⟩
    rw [hloc_eq] at hbe' hs_loc' hnp_loc' hnext'
    have hs0 : List.Slice ctx.code.toList pc (pushAddrBytes loc ++ ([JumpOp.toUInt8 .jumpi] ++ (zbs ++ post))) := by
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using hslice
    obtain ⟨locW, hlocW, hstep1, hnp1, hs1⟩ := step_pushAddr (s := s0) hloc hs0 hnp
      (by unfold Gas.veryLow; omega) (by rw [hstk, List.length_cons]; exact hroom)
    have hdec2 := getOp_of_slice_jump (List.slice_prefix hs1)
    simp only [hdest, ↓reduceIte] at hbe' hs_loc' hnext'
    have hjd_slice : List.Slice ctx.code.toList loc [JumpOp.toUInt8 .jumpdest] := by
      have hs' : List.Slice ctx.code.toList loc ([JumpOp.toUInt8 .jumpdest] ++ (bbs' ++ (rbs' ++ []))) := by
        simpa only [List.append_nil, List.cons_append, List.nil_append] using hs_loc'
      exact List.slice_prefix hs'
    have hdec3 := getOp_of_slice_jump hjd_slice
    have hjb := jumpable_of_slice_jumpdest hjd_slice hnp_loc'
    have hstep2 := Forward.step_jumpi_taken
      (r := ⟨pc + (pushAddrBytes loc).length, ctx, wordPost s0 (locW :: s0.machine.stack) Gas.veryLow⟩)
      hdec2 (by dsimp only [wordPost]; rw [hstk]) hw
      (by simpa only [hlocW] using hjb)
      (by dsimp only [wordPost]; unfold Gas.veryLow Gas.high; omega)
    rw [hlocW] at hstep2
    have hstep3 := Forward.step_jumpdest
      (r := ⟨loc, ctx, wordPost (wordPost s0 (locW :: s0.machine.stack) Gas.veryLow) rest Gas.high⟩)
      hdec3 (by dsimp only [wordPost]; unfold Gas.veryLow Gas.high Gas.jumpdest; omega)
    have hs_loc'' : List.Slice ctx.code.toList loc (JumpOp.toUInt8 .jumpdest :: (bbs' ++ rbs')) := by
      simpa only [List.append_nil, List.cons_append] using hs_loc'
    obtain ⟨hnp4, hs4⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpdest) (ys := [])
      hs_loc'' hnp_loc' rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpdest, rfl⟩)
    simp only [List.length_nil] at hnp4 hs4
    have hcont' : decide (k + 1 < p.routines.length) = true → ∀ rNext, p.routines[k + 1]? = some rNext →
        ∃ restTab, emitRoutines (solveTable p.routines) (loc + 1 + bbs'.length)
          (p.routines.drop (k + 1)) = some (rbs', restTab) ∧
          (solveTable p.routines).drop (k + 1) = restTab := by
      intro _ rNext hrNext
      have hlen : loc + (JumpOp.toUInt8 .jumpdest :: bbs').length = loc + 1 + bbs'.length := by
        simp only [List.length_cons]
        omega
      have hn := hnext' rNext hrNext
      rw [hlen] at hn
      exact hn
    obtain ⟨restRun⟩ := ih hbe' hs4 hnp4 hcont'
    have hpost : wordPost (wordPost (wordPost s0 (locW :: s0.machine.stack) Gas.veryLow) rest Gas.high)
        (wordPost (wordPost s0 (locW :: s0.machine.stack) Gas.veryLow) rest Gas.high).machine.stack Gas.jumpdest =
        wordPost s0 rest 14 := by simp only [wordPost, Gas.veryLow, Gas.high, Nat.sub_sub,
            Nat.reduceAdd, Gas.jumpdest]
    rw [hpost] at hstep3
    exact ⟨Frame.Run.next hstep1 (Frame.Run.next hstep2 (Frame.Run.next hstep3 restRun))⟩
  | @call i0 s0 k r e0 hr hdest hgas hroom _ ih =>
    intro canFall pc cp post hcomp hslice hnp _
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨⟨loc, _⟩, htget, _, _, _, hgloc, rfl⟩
    have hloc : loc < 2 ^ 16 := guard_eq_some_prop hgloc
    obtain ⟨loc', bbs', rbs', htab', hbe', hs_loc', hnp_loc', hnext'⟩ :=
      emitRoutines_lookup hemit_prog htable_slice (noPushBefore_zero _ 32) hr
    rw [htab'] at htget
    simp only [Option.some.injEq, Prod.mk.injEq] at htget
    rcases htget with ⟨hloc_eq, _⟩
    rw [hloc_eq] at hbe' hs_loc' hnp_loc' hnext'
    have hs0 : List.Slice ctx.code.toList pc (pushAddrBytes loc ++ ([JumpOp.toUInt8 .jump] ++ post)) := by
      simpa only [List.cons_append, List.nil_append, List.append_assoc] using hslice
    obtain ⟨locW, hlocW, hstep1, hnp1, hs1⟩ := step_pushAddr (s := s0) hloc hs0 hnp
      (by unfold Gas.veryLow; omega) hroom
    have hdec2 := getOp_of_slice_jump (List.slice_prefix hs1)
    simp only [hdest, ↓reduceIte] at hbe' hs_loc' hnext'
    have hjd_slice : List.Slice ctx.code.toList loc [JumpOp.toUInt8 .jumpdest] := by
      have hs' : List.Slice ctx.code.toList loc ([JumpOp.toUInt8 .jumpdest] ++ (bbs' ++ (rbs' ++ []))) := by
        simpa only [List.append_nil, List.cons_append, List.nil_append] using hs_loc'
      exact List.slice_prefix hs'
    have hdec3 := getOp_of_slice_jump hjd_slice
    have hjb := jumpable_of_slice_jumpdest hjd_slice hnp_loc'
    have hstep2 := Forward.step_jump
      (r := ⟨pc + (pushAddrBytes loc).length, ctx, wordPost s0 (locW :: s0.machine.stack) Gas.veryLow⟩)
      hdec2 (by dsimp only [wordPost])
      (by simpa only [hlocW] using hjb)
      (by dsimp only [wordPost]; unfold Gas.veryLow Gas.mid; omega)
    rw [hlocW] at hstep2
    have hstep3 := Forward.step_jumpdest
      (r := ⟨loc, ctx, wordPost (wordPost s0 (locW :: s0.machine.stack) Gas.veryLow) s0.machine.stack Gas.mid⟩)
      hdec3 (by dsimp only [wordPost]; unfold Gas.veryLow Gas.mid Gas.jumpdest; omega)
    have hs_loc'' : List.Slice ctx.code.toList loc (JumpOp.toUInt8 .jumpdest :: (bbs' ++ rbs')) := by
      simpa only [List.append_nil, List.cons_append] using hs_loc'
    obtain ⟨hnp4, hs4⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpdest) (ys := [])
      hs_loc'' hnp_loc' rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpdest, rfl⟩)
    simp only [List.length_nil] at hnp4 hs4
    have hcont' : decide (k + 1 < p.routines.length) = true → ∀ rNext, p.routines[k + 1]? = some rNext →
        ∃ restTab, emitRoutines (solveTable p.routines) (loc + 1 + bbs'.length)
          (p.routines.drop (k + 1)) = some (rbs', restTab) ∧
          (solveTable p.routines).drop (k + 1) = restTab := by
      intro _ rNext hrNext
      have hlen : loc + (JumpOp.toUInt8 .jumpdest :: bbs').length = loc + 1 + bbs'.length := by
        simp only [List.length_cons]
        omega
      have hn := hnext' rNext hrNext
      rw [hlen] at hn
      exact hn
    obtain ⟨restRun⟩ := ih hbe' hs4 hnp4 hcont'
    have hpost : wordPost (wordPost (wordPost s0 (locW :: s0.machine.stack) Gas.veryLow) s0.machine.stack Gas.mid)
        (wordPost (wordPost s0 (locW :: s0.machine.stack) Gas.veryLow) s0.machine.stack Gas.mid).machine.stack Gas.jumpdest =
        wordPost s0 s0.machine.stack 12 := by simp only [wordPost, Gas.veryLow, Gas.mid,
            Nat.sub_sub, Nat.reduceAdd, Gas.jumpdest]
    rw [hpost] at hstep3
    exact ⟨Frame.Run.next hstep1 (Frame.Run.next hstep2 (Frame.Run.next hstep3 restRun))⟩
  | @fallthroughNoDest i0 s0 rNext e0 hrNext hnoDest _ ih =>
    intro canFall pc cp post hcomp hslice hnp hcont
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨_, hcf, rfl⟩
    have hcf' : canFall = true := guard_eq_some_prop hcf
    obtain ⟨restTab, hemitNext, htabDrop⟩ := hcont hcf' rNext hrNext
    simp only [List.length_nil, Nat.add_zero] at hemitNext
    simp only [List.nil_append] at hslice
    obtain ⟨bodyBs, remBs, hbe, hsNext, hnext2⟩ :=
      emitRoutines_cons_next hrNext hemitNext hslice
    simp only [hnoDest, Bool.false_eq_true, ↓reduceIte] at hbe hsNext hnext2
    have hcont2 : decide (i0 + 2 < p.routines.length) = true → ∀ rNext2, p.routines[i0 + 1 + 1]? = some rNext2 →
        ∃ restTab2, emitRoutines (solveTable p.routines) (pc + bodyBs.length)
          (p.routines.drop (i0 + 1 + 1)) = some (remBs, restTab2) ∧
          (solveTable p.routines).drop (i0 + 1 + 1) = restTab2 := by
      intro _ rNext2 hrNext2
      obtain ⟨rt2, he2, hd2⟩ := hnext2 rNext2 hrNext2
      refine ⟨rt2, he2, ?_⟩
      rw [← hd2, ← htabDrop, List.drop_drop, show i0 + 1 + 1 = i0 + 2 by omega]
    exact ih hbe hsNext hnp hcont2
  | @fallthroughWithDest i0 s0 rNext e0 hrNext hdest hgas _ ih =>
    intro canFall pc cp post hcomp hslice hnp hcont
    simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hcomp
    rcases hcomp with ⟨_, hcf, rfl⟩
    have hcf' : canFall = true := guard_eq_some_prop hcf
    obtain ⟨restTab, hemitNext, htabDrop⟩ := hcont hcf' rNext hrNext
    simp only [List.length_nil, Nat.add_zero] at hemitNext
    simp only [List.nil_append] at hslice
    obtain ⟨bodyBs, remBs, hbe, hsNext, hnext2⟩ :=
      emitRoutines_cons_next hrNext hemitNext hslice
    simp only [hdest, ↓reduceIte] at hbe hsNext hnext2
    have hjd_slice : List.Slice ctx.code.toList pc [JumpOp.toUInt8 .jumpdest] := by
      have hs' : List.Slice ctx.code.toList pc ([JumpOp.toUInt8 .jumpdest] ++ (bodyBs ++ remBs)) := by
        simpa only [List.cons_append, List.nil_append] using hsNext
      exact List.slice_prefix hs'
    have hdec := getOp_of_slice_jump hjd_slice
    have hstep := Forward.step_jumpdest (r := ⟨pc, ctx, s0⟩) hdec hgas
    obtain ⟨hnp1, hs1⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpdest) (ys := [])
      (by simpa only [List.cons_append, List.nil_append] using hsNext) hnp rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpdest, rfl⟩)
    simp only [List.length_nil] at hnp1 hs1
    have hcont2 : decide (i0 + 2 < p.routines.length) = true → ∀ rNext2, p.routines[i0 + 1 + 1]? = some rNext2 →
        ∃ restTab2, emitRoutines (solveTable p.routines) (pc + 1 + bodyBs.length)
          (p.routines.drop (i0 + 1 + 1)) = some (remBs, restTab2) ∧
          (solveTable p.routines).drop (i0 + 1 + 1) = restTab2 := by
      intro _ rNext2 hrNext2
      obtain ⟨rt2, he2, hd2⟩ := hnext2 rNext2 hrNext2
      have hlen : pc + (JumpOp.toUInt8 .jumpdest :: bodyBs).length = pc + 1 + bodyBs.length := by
        simp only [List.length_cons]
        omega
      rw [hlen] at he2
      refine ⟨rt2, he2, ?_⟩
      rw [← hd2, ← htabDrop, List.drop_drop, show i0 + 1 + 1 = i0 + 2 by omega]
    obtain ⟨restRun⟩ := ih hbe hs1 hnp1 hcont2
    exact ⟨Frame.Run.next hstep restRun⟩

/-- **Whole-program optimized compiler soundness**: if `ProgOpt.compile p = some bs` and
    `ProgOpt.RunExact p ctx s e`, then `⟨0, ctx, s⟩` has a Jaune `Frame.Run` to `e`. -/
theorem ProgOpt.compile_sound {p : ProgOpt} {bs : Bytes} {ctx : CallContext} {s : Frame.State}
    {e : Frame.Run.End}
    (hprog : ProgOpt.compile p = some bs)
    (hcode : ctx.code = ByteArray.mk bs.toArray)
    (hrun : ProgOpt.RunExact p ctx s e) :
    Nonempty (Frame.Run ⟨0, ctx, s⟩ e) := by
  have hcode_list : ctx.code.toList = bs := by
    rw [hcode, byteArray_toList_eq_data_toList]
  have htable_slice : List.Slice ctx.code.toList 0 (bs ++ []) := by
    rw [hcode_list, List.append_nil]; exact List.slice_refl _
  have hemit_prog : emitRoutines (solveTable p.routines) 0 p.routines = some (bs, solveTable p.routines) := by
    simp only [ProgOpt.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hprog
    rcases hprog with ⟨_, _, ⟨bs', actualTab⟩, he, _, heq, rfl⟩
    have hab : actualTab = solveTable p.routines := guard_eq_some_prop heq
    rw [hab] at he; exact he
  rcases hrun with ⟨r0, hr0, hbody⟩
  obtain ⟨loc, bbs, rbs, htab0, hbe0, hs0, hnp0, hnext0⟩ :=
    emitRoutines_lookup hemit_prog htable_slice (noPushBefore_zero _ 32) hr0
  have hloc0 : loc = 0 := by
    cases hps : p.routines with
    | nil => simp only [hps, List.length_nil, lt_self_iff_false, not_false_eq_true, getElem?_neg,
        reduceCtorEq] at hr0
    | cons hd tl =>
      rw [hps] at hemit_prog htab0
      simp only [emitRoutines, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at hemit_prog
      rcases hemit_prog with ⟨_, _, ⟨_, _⟩, _, _, htab_eq⟩
      rw [← htab_eq] at htab0
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at htab0
      exact htab0.1.symm
  subst hloc0
  cases hdest : r0.entryDest
  · simp only [hdest, Bool.false_eq_true, ↓reduceIte] at hbody hbe0 hs0 hnext0
    have hs0' : List.Slice ctx.code.toList 0 (bbs ++ rbs) := by
      simpa only [List.append_nil] using hs0
    have hcont0 : decide (0 + 1 < p.routines.length) = true → ∀ rNext, p.routines[0 + 1]? = some rNext →
        ∃ restTab, emitRoutines (solveTable p.routines) (0 + bbs.length)
          (p.routines.drop (0 + 1)) = some (rbs, restTab) ∧
          (solveTable p.routines).drop (0 + 1) = restTab := by
      intro _ rNext hrNext; exact hnext0 rNext hrNext
    exact FuncOpt.compile_sound hprog hcode hbody hbe0 hs0' hnp0 hcont0
  · simp only [hdest, ↓reduceIte] at hbody hbe0 hs0 hnext0
    rcases hbody with ⟨hgas, hrun0⟩
    have hs0' : List.Slice ctx.code.toList 0 (JumpOp.toUInt8 .jumpdest :: (bbs ++ rbs)) := by
      simpa only [List.append_nil, List.cons_append] using hs0
    have hdec0 := getOp_of_slice_jump (List.slice_prefix hs0')
    have hstep0 := Forward.step_jumpdest (r := ⟨0, ctx, s⟩) hdec0 hgas
    obtain ⟨hnp1, hs1⟩ := noPushBefore_peel (b := JumpOp.toUInt8 .jumpdest) (ys := [])
      hs0' hnp0 rfl (Or.inr ⟨JumpOp.toUInt8_not_push .jumpdest, rfl⟩)
    simp only [List.length_nil] at hnp1 hs1
    have hcont0 : decide (0 + 1 < p.routines.length) = true → ∀ rNext, p.routines[0 + 1]? = some rNext →
        ∃ restTab, emitRoutines (solveTable p.routines) (0 + 1 + bbs.length)
          (p.routines.drop (0 + 1)) = some (rbs, restTab) ∧
          (solveTable p.routines).drop (0 + 1) = restTab := by
      intro _ rNext hrNext
      have hlen : 0 + (JumpOp.toUInt8 .jumpdest :: bbs).length = 0 + 1 + bbs.length := by
        simp only [List.length_cons, zero_add]
        omega
      have hn := hnext0 rNext hrNext
      rw [hlen] at hn
      exact hn
    obtain ⟨restRun⟩ := FuncOpt.compile_sound hprog hcode hrun0 hbe0 hs1 hnp1 hcont0
    exact ⟨Frame.Run.next hstep0 restRun⟩

/-- **Adequacy bridge**: any `ProgOpt.RunExact p ctx s (.exit out)` determines the total Jaune
    interpreter's exact exit `Frame.run ⟨0, ctx, s⟩ = out`. -/
theorem ProgOpt.compile_run_eq {p : ProgOpt} {bs : Bytes} {ctx : CallContext} {s : Frame.State}
    {out : Except Fault Frame.Exit}
    (hprog : ProgOpt.compile p = some bs)
    (hcode : ctx.code = ByteArray.mk bs.toArray)
    (hrun : ProgOpt.RunExact p ctx s (.exit out)) :
    Frame.run ⟨0, ctx, s⟩ = out :=
  (Frame.run_iff ⟨0, ctx, s⟩ out).mp (ProgOpt.compile_sound hprog hcode hrun)

end Blanc.NativePilot.Compiler
