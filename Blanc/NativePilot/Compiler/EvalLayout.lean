import Blanc.NativePilot.Compiler.OptSoundness

/-!
# Where compiled native code lies

`Placed p code i f pc`: the code `f`, inside routine `i` of `p`, is emitted in `code` at `pc`. For
each construct of `FuncOpt`, one theorem says which instructions stand there and where the code that
runs next is placed. `placed_entry` places routine 0. Reading a run of the bytes back into the
program needs nothing else about the compiler.
-/

namespace Blanc.NativePilot.Compiler

open Jaune Blanc.Lift

/-- The code `f`, inside routine `i` of `p`, is emitted at `pc`. After code that falls through come
the routines after `i`. -/
def Placed (p : ProgOpt) (code : ByteArray) (i : Nat) (f : FuncOpt) (pc : Nat) : Prop :=
  ∃ (canFall : Bool) (cp post : Bytes),
    f.emit (solveTable p.routines) canFall pc = some cp ∧
    List.Slice code.toList pc (cp ++ post) ∧
    noPushBefore code pc 32 = true ∧
    (canFall = true → ∀ rNext, p.routines[i + 1]? = some rNext →
      ∃ restTab, emitRoutines (solveTable p.routines) (pc + cp.length)
        (p.routines.drop (i + 1)) = some (post, restTab))

/-- A jump target `loc` is pushed at `pc`, and the instruction after the push is at `after`. -/
def PushedAt (code : ByteArray) (pc loc after : Nat) : Prop :=
  ∃ (bs : Bytes) (short : bs.length ≤ 32),
    NextOp.At code pc (.push bs short) ∧ bs ≠ [] ∧ bs.toU256.toNat = loc ∧ after = pc + (bs.length + 1)

/-- The instruction at `pc` is the jump operation `j`. -/
abbrev JumpAt (code : ByteArray) (pc : Nat) (j : JumpOp) : Prop := code.getOp pc = some (.jump j)

/-- A jump may go to `loc`, where a `JUMPDEST` stands. -/
abbrev TargetAt (code : ByteArray) (loc : Nat) : Prop :=
  JumpAt code loc .jumpdest ∧ jumpable code loc = true

variable {p : ProgOpt} {bs : Bytes} {code : ByteArray} {i pc : Nat}

private theorem slice_all (hcode : code = ByteArray.mk bs.toArray) :
    List.Slice code.toList 0 (bs ++ []) := by
  rw [hcode, byteArray_toList_eq_data_toList, List.append_nil]
  exact List.slice_refl _

private theorem emitted (hprog : p.compile = some bs) :
    emitRoutines (solveTable p.routines) 0 p.routines = some (bs, solveTable p.routines) := by
  simp only [ProgOpt.compile, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hprog
  obtain ⟨_, _, ⟨out, tab⟩, he, _, heq, rfl⟩ := hprog
  obtain rfl : tab = solveTable p.routines := guard_eq_some_prop heq
  exact he

/-- The bytes `push` push `loc`, wherever they lie. -/
private def Pushes (code : ByteArray) (push : Bytes) (loc : Nat) : Prop :=
  ∀ {pc : Nat} {post : Bytes}, List.Slice code.toList pc (push ++ post) →
    noPushBefore code pc 32 = true →
    PushedAt code pc loc (pc + push.length) ∧ noPushBefore code (pc + push.length) 32 = true ∧
      List.Slice code.toList (pc + push.length) post

private theorem pushes1 {loc : Nat} (small : loc < 256) : Pushes code [0x60, loc.toUInt8] loc :=
  fun slice free =>
    ⟨⟨[loc.toUInt8], Nat.le_of_ble_eq_true rfl,
      getOp_of_slice_push (bs := [loc.toUInt8]) (Nat.le_of_ble_eq_true rfl)
        (List.slice_prefix slice), List.cons_ne_nil _ _, toNat_toU256_push1 small, rfl⟩, noPushBefore_push1 slice free⟩

private theorem pushes2 {loc : Nat} (small : loc < 2 ^ 16) :
    Pushes code [0x61, (loc >>> 8).toUInt8, loc.toUInt8] loc :=
  fun slice free =>
    ⟨⟨[(loc >>> 8).toUInt8, loc.toUInt8], Nat.le_of_ble_eq_true rfl,
      getOp_of_slice_push (bs := [(loc >>> 8).toUInt8, loc.toUInt8]) (Nat.le_of_ble_eq_true rfl)
        (List.slice_prefix slice), List.cons_ne_nil _ _, toU256_push2_loc' small, rfl⟩, noPushBefore_push2 slice free⟩

private theorem pushesAddr {loc : Nat} (small : loc < 2 ^ 16) :
    Pushes code (pushAddrBytes loc) loc := by
  unfold pushAddrBytes
  split
  · exact pushes1 ‹_›
  · exact pushes2 small

private theorem peel {j : JumpOp} {post : Bytes} (slice : List.Slice code.toList pc (j.toUInt8 :: post))
    (free : noPushBefore code pc 32 = true) :
    JumpAt code pc j ∧ noPushBefore code (pc + 1) 32 = true ∧
      List.Slice code.toList (pc + 1) post := by
  obtain ⟨free', slice'⟩ := noPushBefore_peel (b := j.toUInt8) (ys := []) slice free rfl
    (Or.inr ⟨JumpOp.toUInt8_not_push j, rfl⟩)
  exact ⟨getOp_of_slice_jump (List.slice_prefix (ys := [j.toUInt8]) slice), free', slice'⟩

private theorem peel_target {loc : Nat} {post : Bytes}
    (slice : List.Slice code.toList loc (JumpOp.jumpdest.toUInt8 :: post))
    (free : noPushBefore code loc 32 = true) :
    TargetAt code loc ∧ noPushBefore code (loc + 1) 32 = true ∧
      List.Slice code.toList (loc + 1) post :=
  ⟨⟨(peel slice free).1, jumpable_of_slice_jumpdest (List.slice_prefix (ys := [_]) slice) free⟩,
    (peel slice free).2⟩

/-- An instruction, and the code after it. -/
theorem Placed.next {n : NextOp} {f : FuncOpt} (placed : Placed p code i (.next n f) pc) :
    NextOp.At code pc n ∧ Placed p code i f (pc + n.size) := by
  obtain ⟨canFall, cp, post, emit, slice, free, after⟩ := placed
  simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at emit
  obtain ⟨_, accepted, rest, emit, rfl⟩ := emit
  rw [List.append_assoc] at slice
  obtain ⟨free', slice'⟩ := noPushBefore_nextOp (guard_eq_some_prop accepted) slice free
  refine ⟨getOp_of_slice_next (List.slice_prefix slice), canFall, rest, post, emit, slice', free', ?_⟩
  rw [List.length_append, NextOp.length_toBytes, ← Nat.add_assoc] at after
  exact after

/-- A halting instruction. -/
theorem Placed.last {o : HaltOp} (placed : Placed p code i (.last o) pc) : HaltOp.At code pc o := by
  obtain ⟨canFall, cp, post, emit, slice, -, -⟩ := placed
  simp only [FuncOpt.emit, Option.pure_def, Option.some.injEq] at emit
  subst emit
  exact getOp_of_slice_halt (List.slice_prefix slice)

/-- A routine that a jump may target. -/
private theorem placed_routine (hprog : p.compile = some bs)
    (hcode : code = ByteArray.mk bs.toArray) {j loc : Nat} {dest : Bool} {r : RoutineOpt}
    (lookup : p.routines[j]? = some r) (header : r.entryDest = true)
    (entry : (solveTable p.routines)[j]? = some (loc, dest)) :
    TargetAt code loc ∧ Placed p code j r.body (loc + 1) := by
  obtain ⟨loc', body, rest, entry', emit, slice, free, after⟩ :=
    emitRoutines_lookup (emitted hprog) (slice_all hcode) (noPushBefore_zero _ 32) lookup
  cases entry'.symm.trans entry
  simp only [header, ↓reduceIte, List.append_nil] at emit slice after
  obtain ⟨here, free', slice'⟩ := peel_target slice free
  refine ⟨here, _, body, rest, emit, slice', free', fun _ next lookup' => ?_⟩
  obtain ⟨tab, emit', -⟩ := after next lookup'
  rw [List.length_cons, Nat.add_comm body.length, ← Nat.add_assoc] at emit'
  exact ⟨tab, emit'⟩

/-- An unconditional jump to a routine: the push, the jump, the target and its body. -/
theorem Placed.call (hprog : p.compile = some bs) (hcode : code = ByteArray.mk bs.toArray)
    {j : Nat} {r : RoutineOpt} (lookup : p.routines[j]? = some r) (header : r.entryDest = true)
    (placed : Placed p code i (.call j) pc) :
    ∃ loc after, PushedAt code pc loc after ∧ JumpAt code after .jump ∧
      TargetAt code loc ∧ Placed p code j r.body (loc + 1) := by
  obtain ⟨canFall, cp, post, emit, slice, free, -⟩ := placed
  simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at emit
  obtain ⟨⟨loc, dest⟩, entry, _, _, _, small, rfl⟩ := emit
  rw [List.append_assoc] at slice
  obtain ⟨push, free', slice'⟩ := pushesAddr (guard_eq_some_prop small) slice free
  obtain ⟨target, body⟩ := placed_routine hprog hcode lookup header entry
  exact ⟨loc, _, push, (peel slice' free').1, target, body⟩

/-- A conditional jump to a routine: the push, the jump, the code after it, and the target. -/
theorem Placed.jumpIf {j : Nat} {f : FuncOpt} (placed : Placed p code i (.jumpIf j f) pc) :
    ∃ loc after, PushedAt code pc loc after ∧ JumpAt code after .jumpi ∧
      Placed p code i f (after + 1) ∧
      ∀ {bs : Bytes} {r : RoutineOpt}, p.compile = some bs → code = ByteArray.mk bs.toArray →
        p.routines[j]? = some r → r.entryDest = true →
        TargetAt code loc ∧ Placed p code j r.body (loc + 1) := by
  obtain ⟨canFall, cp, post, emit, slice, free, after⟩ := placed
  simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at emit
  obtain ⟨⟨loc, dest⟩, entry, _, _, _, small, rest, emit, rfl⟩ := emit
  rw [List.length_append, List.length_singleton, ← Nat.add_assoc] at emit
  rw [List.append_assoc, List.append_assoc] at slice
  obtain ⟨push, free', slice'⟩ := pushesAddr (guard_eq_some_prop small) slice free
  obtain ⟨here, free'', slice''⟩ := peel slice' free'
  refine ⟨loc, _, push, here,
    ⟨canFall, rest, post, emit, slice'', free'', ?_⟩, ?_⟩
  · rw [List.length_append, List.length_append, List.length_singleton, ← Nat.add_assoc,
      ← Nat.add_assoc] at after
    exact after
  · intro _ _ hprog hcode lookup header
    exact placed_routine hprog hcode lookup header entry

/-- A local branch: the push, the jump, the code after it, and the target. -/
theorem Placed.branch {f g : FuncOpt} (placed : Placed p code i (.branch f g) pc) :
    ∃ loc after, PushedAt code pc loc after ∧ JumpAt code after .jumpi ∧
      Placed p code i f (after + 1) ∧ TargetAt code loc ∧ Placed p code i g (loc + 1) := by
  obtain ⟨canFall, cp, post, emit, slice, free, after⟩ := placed
  -- Both widths of the push have this form.
  suffices ∃ (loc : Nat) (push fbs gbs : Bytes), Pushes code push loc ∧
      cp = push ++ (JumpOp.jumpi.toUInt8 :: (fbs ++ (JumpOp.jumpdest.toUInt8 :: gbs))) ∧
      loc = pc + push.length + 1 + fbs.length ∧
      f.emit (solveTable p.routines) false (pc + push.length + 1) = some fbs ∧
      g.emit (solveTable p.routines) canFall (loc + 1) = some gbs by
    obtain ⟨loc, push, fbs, gbs, pushes, rfl, place, emitf, emitg⟩ := this
    simp only [List.append_assoc, List.cons_append] at slice
    obtain ⟨pushed, free', slice'⟩ := pushes slice free
    obtain ⟨here, free'', slice''⟩ := peel slice' free'
    obtain ⟨free3, slice3⟩ := noPushBefore_emitFunc emitf slice'' free''
    rw [← place] at free3 slice3
    obtain ⟨target, free4, slice4⟩ := peel_target slice3 free3
    refine ⟨loc, _, pushed, here,
      ⟨false, fbs, _, emitf, slice'', free'', fun no => (Bool.false_ne_true no).elim⟩, target,
      canFall, gbs, post, emitg, slice4, free4, ?_⟩
    have ends : pc + (push ++ (JumpOp.jumpi.toUInt8 ::
        (fbs ++ (JumpOp.jumpdest.toUInt8 :: gbs)))).length = loc + 1 + gbs.length := by
      simp only [List.length_append, List.length_cons]
      omega
    rw [ends] at after
    exact after
  simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff] at emit
  obtain ⟨fbs, emitf, emit⟩ := emit
  split at emit
  · rename_i short
    simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at emit
    obtain ⟨gbs, emitg, rfl⟩ := emit
    exact ⟨_, _, fbs, gbs, pushes1 short, by
      simp only [List.cons_append, List.nil_append, List.append_assoc], rfl, emitf, emitg⟩
  · simp only [Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at emit
    obtain ⟨fbs', emitf', _, small, gbs, emitg, rfl⟩ := emit
    exact ⟨_, _, fbs', gbs, pushes2 (guard_eq_some_prop small), by
      simp only [List.cons_append, List.nil_append, List.append_assoc], rfl, emitf', emitg⟩

/-- Code that falls into the next routine: its body is placed here, after a `JUMPDEST` if it has
one. -/
theorem Placed.fallthrough {r : RoutineOpt} (lookup : p.routines[i + 1]? = some r)
    (placed : Placed p code i .fallthrough pc) :
    if r.entryDest then JumpAt code pc .jumpdest ∧ Placed p code (i + 1) r.body (pc + 1)
    else Placed p code (i + 1) r.body pc := by
  obtain ⟨canFall, cp, post, emit, slice, free, after⟩ := placed
  simp only [FuncOpt.emit, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at emit
  obtain ⟨_, falls, rfl⟩ := emit
  obtain ⟨tab, emit⟩ := after (guard_eq_some_prop falls) r lookup
  rw [List.length_nil, Nat.add_zero] at emit
  obtain ⟨body, rest, emit', slice', after'⟩ := emitRoutines_cons_next lookup emit slice
  split
  · rename_i header
    simp only [header, ↓reduceIte] at emit' slice' after'
    obtain ⟨here, free', slice''⟩ := peel slice' free
    refine ⟨here, _, body, rest, emit', slice'', free', fun _ next lookup' => ?_⟩
    obtain ⟨tab', emit'', -⟩ := after' next lookup'
    rw [List.length_cons, Nat.add_comm body.length, ← Nat.add_assoc] at emit''
    exact ⟨tab', emit''⟩
  · rename_i header
    simp only [header, Bool.false_eq_true, ↓reduceIte] at emit' slice' after'
    refine ⟨_, body, rest, emit', slice', free, fun _ next lookup' => ?_⟩
    obtain ⟨tab', emit'', -⟩ := after' next lookup'
    exact ⟨tab', emit''⟩

/-- Routine 0 is at the start of the code. -/
theorem placed_entry (hprog : p.compile = some bs) (hcode : code = ByteArray.mk bs.toArray)
    {r : RoutineOpt} (lookup : p.routines[0]? = some r) :
    if r.entryDest then JumpAt code 0 .jumpdest ∧ Placed p code 0 r.body 1
    else Placed p code 0 r.body 0 := by
  obtain ⟨loc, body, rest, entry, emit, slice, free, after⟩ :=
    emitRoutines_lookup (emitted hprog) (slice_all hcode) (noPushBefore_zero _ 32) lookup
  have start : loc = 0 := by
    have emits := emitted hprog
    cases routines : p.routines with
    | nil => rw [routines] at lookup; cases lookup
    | cons r' rs =>
      rw [routines] at emits entry
      simp only [emitRoutines, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq, Prod.mk.injEq] at emits
      obtain ⟨_, _, ⟨_, _⟩, _, _, tab⟩ := emits
      rw [← tab] at entry
      exact (Prod.mk.inj (Option.some.inj entry)).1.symm
  subst start
  split
  · rename_i header
    simp only [header, ↓reduceIte, List.append_nil] at emit slice after
    obtain ⟨here, free', slice'⟩ := peel slice free
    refine ⟨here, _, body, rest, emit, slice', free', fun _ next lookup' => ?_⟩
    obtain ⟨tab, emit', -⟩ := after next lookup'
    rw [List.length_cons, Nat.add_comm body.length, ← Nat.add_assoc] at emit'
    exact ⟨tab, emit'⟩
  · rename_i header
    simp only [header, Bool.false_eq_true, ↓reduceIte, List.append_nil] at emit slice after
    refine ⟨_, body, rest, emit, slice, free, fun _ next lookup' => ?_⟩
    obtain ⟨tab, emit', -⟩ := after next lookup'
    exact ⟨tab, emit'⟩

end Blanc.NativePilot.Compiler
