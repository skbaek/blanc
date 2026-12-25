import Blanc.Lift.EvalForth
import Blanc.NativePilot.Compiler.Eval
import Blanc.NativePilot.Compiler.EvalLayout

/-!
# Running a native program forward

`ProgOpt.eval_forth`: with the gas that the evaluation asks for, Jaune's `Frame.run` on the compiled
bytes ends as the evaluation says. A call needs to answer only where the run comes through (`Place`
in `Blanc/Lift/EvalPlace.lean`).
-/

namespace Blanc.NativePilot.Compiler

open Jaune Blanc.Lift

variable {R : CallRule} {rs : List RoutineOpt} {W : World} {ctx : CallContext} {i : Nat}
  {a : Core} {f : FuncOpt} {e : End} {c : Nat} {H : List Act}

/-- The end stops the frame with an output. -/
def Stopping : End → Prop
  | .finished .. | .reverted .. => True
  | _ => False

private theorem Core.memGas_le {a b : Core} (le : a.memory.size ≤ b.memory.size) :
    a.memGas ≤ b.memGas := calculateMemoryGasCost_mono le

private theorem callDone_grows (a : Core) (flag : U256) (out : Bytes) :
    a.memory.size ≤ (a.callDone flag out).memory.size := by
  unfold Core.callDone
  split
  · exact Nat.le_trans (m := (a.memory.extends _).size) (memorySizeAfterAccesses_ge ..)
      (memSize_write ..)
  · exact Nat.le_refl _

/-- Memory only grows, so it has cost no more at the start than at the end. -/
theorem FuncOpt.Eval.memGas_le (ev : FuncOpt.Eval R rs W ctx i a f e c H) (stops : Stopping e) :
    a.memGas ≤ e.memGas := by
  induction ev with
  | next quiet _ ih | keccak _ quiet _ ih =>
    exact Nat.le_trans (Core.memGas_le quiet.grows) (ih stops)
  | call _ _ _ _ ih => exact Nat.le_trans (Core.memGas_le (callDone_grows ..)) (ih stops)
  | branchZero _ _ _ ih | branchSucc _ _ _ _ ih | jumpIfZero _ _ _ ih
  | jumpIfSucc _ _ _ _ _ _ ih | call_ _ _ _ _ ih | fallthrough _ _ ih | weaken _ _ _ ih =>
    exact ih stops
  | stop le => exact calculateMemoryGasCost_mono le
  | return_ _ le | revert _ le =>
    exact calculateMemoryGasCost_mono (Nat.le_trans (memorySizeAfterAccess_ge ..) le)
  | refused | revertStuck | forget => exact stops.elim

/-! ## Steps -/

/-- The bytes from `r` run to the end `e`, for the gas `c` and the memory. `paid` is what the memory
has cost before. -/
private def Runs (W : World) (r : Frame.Running) (paid c : Nat) (e : End) : Prop :=
  ∃ x, Nonempty (Frame.Run r (.exit (.ok x))) ∧ e.Exits W x ∧
    r.state.machine.gasLeft + paid ≤ x.state.machine.gasLeft + e.memGas + c

private theorem Runs.after {r r' : Frame.Running} {paid paid' c k : Nat}
    (rest : Runs W r' paid' k e) (first : Nonempty (Frame.Run.Prefix r r'))
    (gas : r.state.machine.gasLeft + paid ≤ r'.state.machine.gasLeft + paid' + c) :
    Runs W r paid (c + k) e := by
  obtain ⟨p⟩ := first
  obtain ⟨x, ⟨q⟩, exits, gas'⟩ := rest
  exact ⟨x, ⟨Frame.Run.append p q⟩, exits, by omega⟩

/-- After steps that leave the stack `S` and burn `g`. -/
private theorem at_wordPost {s : Frame.State} {S : List U256} {g : Nat} (core : a.At W s) :
    Core.At W { a with stack := S } (wordPost s S g) :=
  ⟨rfl, core.memory, core.returnData, core.world⟩

private theorem at_burned {s : Frame.State} {g : Nat} (core : a.At W s) :
    a.At W (wordPost s s.machine.stack g) :=
  ⟨core.stack, core.memory, core.returnData, core.world⟩

private theorem wordPost_twice (s : Frame.State) (S T : List U256) (g g' : Nat) :
    wordPost (wordPost s S g) T g' = wordPost s T (g + g') := by
  simp only [wordPost, Nat.sub_sub]

section Jumps

variable {pc loc after : Nat} {s : Frame.State}

private theorem run_push (at_ : PushedAt ctx.code pc loc after) (gas : 3 ≤ s.machine.gasLeft)
    (room : s.machine.stack.length < 1024) : ∃ d : U256, d.toNat = loc ∧
      step ⟨pc, ctx, s⟩ = .ok (.next after (wordPost s (d :: s.machine.stack) 3)) := by
  obtain ⟨bs, short, at_, some_, value, rfl⟩ := at_
  exact ⟨_, value, Forward.step_push (r := ⟨pc, ctx, s⟩) at_ some_ gas room⟩

private theorem run_dest {S : List U256} {g : Nat} (at_ : JumpAt ctx.code loc .jumpdest)
    (gas : g + 1 ≤ s.machine.gasLeft) :
    step ⟨loc, ctx, wordPost s S g⟩ = .ok (.next (loc + 1) (wordPost s S (g + 1))) := by
  rw [← wordPost_twice s S S]
  exact Forward.step_jumpdest (r := ⟨loc, ctx, wordPost s S g⟩) at_
    (by change 1 ≤ s.machine.gasLeft - g; omega)

private theorem run_jump (push : PushedAt ctx.code pc loc after)
    (jump : JumpAt ctx.code after .jump) (target : TargetAt ctx.code loc)
    (gas : 12 ≤ s.machine.gasLeft) (room : s.machine.stack.length < 1024) :
    Nonempty (Frame.Run.Prefix ⟨pc, ctx, s⟩
      ⟨loc + 1, ctx, wordPost s s.machine.stack 12⟩) := by
  obtain ⟨d, value, first⟩ := run_push push (by omega) room
  have second := Forward.step_jump
    (r := ⟨after, ctx, wordPost s (d :: s.machine.stack) 3⟩) jump rfl (value ▸ target.2)
    (by change 8 ≤ s.machine.gasLeft - 3; omega)
  rw [value, wordPost_twice] at second
  exact ⟨.next first (.next second (.next (run_dest (g := 11) target.1 (by omega)) (.stop _)))⟩

private theorem run_fall {S : List U256} (push : PushedAt ctx.code pc loc after)
    (jump : JumpAt ctx.code after .jumpi) (stack : s.machine.stack = 0 :: S)
    (gas : 13 ≤ s.machine.gasLeft) (room : S.length + 1 < 1024) :
    Nonempty (Frame.Run.Prefix ⟨pc, ctx, s⟩ ⟨after + 1, ctx, wordPost s S 13⟩) := by
  obtain ⟨d, _, first⟩ := run_push (s := s) push (by omega) (by rw [stack]; exact room)
  have second := Forward.step_jumpi_fall
    (r := ⟨after, ctx, wordPost s (d :: s.machine.stack) 3⟩) jump (congrArg _ stack)
    (by change 10 ≤ s.machine.gasLeft - 3; omega)
  rw [wordPost_twice] at second
  exact ⟨.next first (.next second (.stop _))⟩

private theorem run_take {S : List U256} {w : U256} (push : PushedAt ctx.code pc loc after)
    (jump : JumpAt ctx.code after .jumpi) (target : TargetAt ctx.code loc) (nonzero : w ≠ 0)
    (stack : s.machine.stack = w :: S) (gas : 14 ≤ s.machine.gasLeft) (room : S.length + 1 < 1024) :
    Nonempty (Frame.Run.Prefix ⟨pc, ctx, s⟩ ⟨loc + 1, ctx, wordPost s S 14⟩) := by
  obtain ⟨d, value, first⟩ := run_push (s := s) push (by omega) (by rw [stack]; exact room)
  have second := Forward.step_jumpi_taken
    (r := ⟨after, ctx, wordPost s (d :: s.machine.stack) 3⟩) jump (congrArg _ stack) nonzero
    (value ▸ target.2) (by change 10 ≤ s.machine.gasLeft - 3; omega)
  rw [value, wordPost_twice] at second
  exact ⟨.next first (.next second (.next (run_dest (g := 13) target.1 (by omega)) (.stop _)))⟩

end Jumps

/-! ## The recursion -/

private theorem forth_core {p : ProgOpt} {bs : Bytes} (hprog : p.compile = some bs)
    (hcode : ctx.code = ByteArray.mk bs.toArray) {V : Frame.Running → Prop} (place : Place V)
    (live : R.LiveAt V W ctx) {B : Nat}
    (fits : ∀ {a out c H}, R.answers a out c H → B ≤ 2 ^ 256) (ev : FuncOpt.Eval R p.routines W ctx i a f e c H)
    (stops : Stopping e) {pc : Nat} {s : Frame.State} (placed : Placed p ctx.code i f pc)
    (on : V ⟨pc, ctx, s⟩) (core : a.At W s) (word : s.machine.gasLeft < B)
    (gas : c + e.memGas ≤ s.machine.gasLeft + a.memGas) : Runs W ⟨pc, ctx, s⟩ a.memGas c e := by
  -- Every jump burns gas and changes nothing but the stack.
  have burnt : ∀ {a a' : Core} {S : List U256} {g k pc pc' : Nat} {s : Frame.State},
      a'.memGas = a.memGas → a.memGas ≤ e.memGas → V ⟨pc, ctx, s⟩ →
      s.machine.gasLeft < B → g + k + e.memGas ≤ s.machine.gasLeft + a.memGas →
      (V ⟨pc', ctx, wordPost s S g⟩ → (wordPost s S g).machine.gasLeft < B →
        k + e.memGas ≤ (wordPost s S g).machine.gasLeft + a'.memGas →
        Runs W ⟨pc', ctx, wordPost s S g⟩ a'.memGas k e) →
      (g ≤ s.machine.gasLeft → Nonempty (Frame.Run.Prefix ⟨pc, ctx, s⟩
        ⟨pc', ctx, wordPost s S g⟩)) → Runs W ⟨pc, ctx, s⟩ a.memGas (g + k) e := by
    intro a a' S g k pc pc' s same grows on word gas rest first
    have left : (wordPost s S g).machine.gasLeft = s.machine.gasLeft - g := rfl
    have first := first (by omega)
    refine (rest (place.goes first on) (by omega) (by omega)).after first ?_
    change s.machine.gasLeft + _ ≤ s.machine.gasLeft - g + _ + _
    omega
  induction ev generalizing pc s with
  | next quiet rest ih | keccak _ quiet rest ih =>
    have grows := rest.memGas_le stops
    obtain ⟨at_, placed⟩ := placed.next
    obtain ⟨t, step, core', left, no_more⟩ := quiet.forth s core (by omega)
    have first : Nonempty (Frame.Run.Prefix ⟨pc, ctx, s⟩ ⟨_, ctx, t⟩) :=
      ⟨.next ((step_of_next (r := ⟨pc, ctx, s⟩) at_).trans (congrArg _ (step pc))) (.stop _)⟩
    exact (ih stops placed (place.goes first on) core' (by omega) (by omega) burnt).after first left
  | call answer _ rest _ ih =>
    have grows := rest.memGas_le stops
    obtain ⟨at_, placed⟩ := placed.next
    obtain ⟨at', placed⟩ := placed.next
    obtain ⟨step, t, run, core', left, no_more⟩ := live answer on at_ at' core
      (Nat.lt_of_lt_of_le word (fits answer)) (by omega)
    obtain ⟨first⟩ := run_prefix at' rfl (NodeRun.of_nextOpRun run)
    have first : Nonempty (Frame.Run.Prefix ⟨pc, ctx, s⟩ ⟨_, ctx, t⟩) :=
      ⟨.next ((step_of_next (r := ⟨pc, ctx, s⟩) at_).trans (congrArg _ step)) first⟩
    exact (ih stops placed (place.goes first on) core' (by omega) (by omega) burnt).after first left
  | branchZero stack room rest ih =>
    obtain ⟨loc, after, push, jump, placed, -, -⟩ := placed.branch
    exact burnt rfl (rest.memGas_le stops) on word gas
      (fun on word gas => ih stops placed on (at_wordPost core) word gas burnt)
      fun enough => run_fall push jump (core.stack.trans stack) enough room
  | branchSucc nonzero stack room rest ih =>
    obtain ⟨loc, after, push, jump, -, target, placed⟩ := placed.branch
    exact burnt rfl (rest.memGas_le stops) on word gas
      (fun on word gas => ih stops placed on (at_wordPost core) word gas burnt)
      fun enough => run_take push jump target nonzero (core.stack.trans stack) enough room
  | jumpIfZero stack room rest ih =>
    obtain ⟨loc, after, push, jump, placed, -⟩ := placed.jumpIf
    exact burnt rfl (rest.memGas_le stops) on word gas
      (fun on word gas => ih stops placed on (at_wordPost core) word gas burnt)
      fun enough => run_fall push jump (core.stack.trans stack) enough room
  | jumpIfSucc nonzero stack room lookup header rest ih =>
    obtain ⟨loc, after, push, jump, -, taken⟩ := placed.jumpIf
    obtain ⟨target, placed⟩ := taken hprog hcode lookup header
    exact burnt rfl (rest.memGas_le stops) on word gas
      (fun on word gas => ih stops placed on (at_wordPost core) word gas burnt)
      fun enough => run_take push jump target nonzero (core.stack.trans stack) enough room
  | call_ lookup header room rest ih =>
    obtain ⟨loc, after, push, jump, target, placed⟩ := placed.call hprog hcode lookup header
    exact burnt rfl (rest.memGas_le stops) on word gas
      (fun on word gas => ih stops placed on (at_burned core) word gas burnt)
      fun enough => run_jump push jump target enough (core.stack ▸ room)
  | fallthrough lookup rest ih =>
    have placed := placed.fallthrough lookup
    split at placed
    · exact burnt rfl (rest.memGas_le stops) on word gas
        (fun on word gas => ih stops placed.2 on (at_burned core) word gas burnt)
        fun enough => ⟨.next (Forward.step_jumpdest (r := ⟨pc, ctx, s⟩) placed.1 enough) (.stop _)⟩
    · exact (ih stops placed on core word (by omega) burnt).after ⟨.stop _⟩ (Nat.le_add_right _ _)
  | stop le =>
    refine ⟨.finished [] s, ⟨.halt (step_of_halt (r := ⟨pc, ctx, s⟩) placed.last)⟩,
      ⟨rfl, core.world⟩, ?_⟩
    exact Nat.add_le_add_left (calculateMemoryGasCost_mono le) _
  | @return_ i a off n S size stack le =>
    have more := calculateMemoryGasCost_mono le
    change 0 + calculateMemoryGasCost size ≤ s.machine.gasLeft + calculateMemoryGasCost _ at gas
    rw [← core.memory] at more gas
    obtain ⟨t, returns, -, world, paid⟩ :=
      return_forth (ctx := ctx) (core.stack.trans stack) (by omega)
    have stepped := step_of_halt (r := ⟨pc, ctx, s⟩) placed.last
    rw [returns] at stepped
    refine ⟨_, ⟨.halt stepped⟩, ⟨by rw [core.memory], world ▸ core.world⟩, ?_⟩
    change s.machine.gasLeft + calculateMemoryGasCost a.memory.size ≤
      t.machine.gasLeft + calculateMemoryGasCost size + 0
    rw [← core.memory]
    omega
  | @revert i a off n S size stack le =>
    have more := calculateMemoryGasCost_mono le
    change 0 + calculateMemoryGasCost size ≤ s.machine.gasLeft + calculateMemoryGasCost _ at gas
    rw [← core.memory] at more gas
    obtain ⟨t, -, reverts, -, paid⟩ :=
      return_forth (ctx := ctx) (core.stack.trans stack) (by omega)
    have stepped := step_of_halt (r := ⟨pc, ctx, s⟩) placed.last
    rw [reverts] at stepped
    refine ⟨_, ⟨.halt stepped⟩, congrArg (fun m : Memory => (m.read _ _).1) core.memory, ?_⟩
    change s.machine.gasLeft + calculateMemoryGasCost a.memory.size ≤
      t.machine.gasLeft + calculateMemoryGasCost size + 0
    rw [← core.memory]
    omega
  | refused | revertStuck | forget => exact stops.elim
  | weaken _ more _ ih =>
    obtain ⟨x, run, exits, left⟩ := ih stops placed on core word (by omega) burnt
    exact ⟨x, run, exits, by omega⟩

private theorem eval_forth_core {p : ProgOpt} {bs : Bytes} (hprog : p.compile = some bs)
    (hcode : ctx.code = ByteArray.mk bs.toArray) {V : Frame.Running → Prop} (place : Place V)
    (live : R.LiveAt V W ctx) {B : Nat} (fits : ∀ {a out c H}, R.answers a out c H → B ≤ 2 ^ 256)
    {r : RoutineOpt} (entry : p.routines[0]? = some r)
    (ev : FuncOpt.Eval R p.routines W ctx 0 a r.body e c H) (stops : Stopping e) {s : Frame.State}
    (on : V ⟨0, ctx, s⟩) (core : a.At W s) (word : s.machine.gasLeft < B)
    (gas : 1 + c + e.memGas ≤ s.machine.gasLeft + a.memGas) :
    ∃ x, Frame.run ⟨0, ctx, s⟩ = .ok x ∧ e.Exits W x ∧
      s.machine.gasLeft + a.memGas ≤ x.state.machine.gasLeft + e.memGas + (1 + c) := by
  suffices Runs W ⟨0, ctx, s⟩ a.memGas (1 + c) e by
    obtain ⟨x, ran, exits, left⟩ := this
    exact ⟨x, (Frame.run_iff _ _).mp ran, exits, left⟩
  have grows := ev.memGas_le stops
  have placed := placed_entry hprog hcode entry
  split at placed
  · have first : Nonempty (Frame.Run.Prefix ⟨0, ctx, s⟩ ⟨1, ctx, wordPost s s.machine.stack 1⟩) :=
      ⟨.next (Forward.step_jumpdest (r := ⟨0, ctx, s⟩) placed.1 (by
        change 1 ≤ s.machine.gasLeft; omega)) (.stop _)⟩
    have left : (wordPost s s.machine.stack 1).machine.gasLeft = s.machine.gasLeft - 1 := rfl
    refine (forth_core hprog hcode place live fits ev stops placed.2 (place.goes first on)
      (at_burned core) (by omega) (by omega)).after first ?_
    change s.machine.gasLeft + _ ≤ s.machine.gasLeft - 1 + _ + _
    omega
  · exact (forth_core hprog hcode place live fits ev stops placed on core word (by omega)).after
      ⟨.stop _⟩ (Nat.le_add_right _ _)

/-- **An evaluated program runs on its bytes.** With the gas that the evaluation asks for, and one
more for the `JUMPDEST` at the entry, Jaune's `Frame.run` on the compiled bytes ends as the
evaluation says. The calls need to answer only where `V` holds, as in `Cert.eval_forth`. -/
theorem ProgOpt.eval_forth {p : ProgOpt} {bs : Bytes} (hprog : p.compile = some bs)
    (hcode : ctx.code = ByteArray.mk bs.toArray) {V : Frame.Running → Prop} (place : Place V)
    (live : R.LiveAt V W ctx) {r : RoutineOpt} (entry : p.routines[0]? = some r)
    (ev : FuncOpt.Eval R p.routines W ctx 0 a r.body e c H) (stops : Stopping e) {s : Frame.State}
    (on : V ⟨0, ctx, s⟩) (core : a.At W s) (word : s.machine.gasLeft < 2 ^ 256)
    (gas : 1 + c + e.memGas ≤ s.machine.gasLeft + a.memGas) :
    ∃ x, Frame.run ⟨0, ctx, s⟩ = .ok x ∧ e.Exits W x ∧
      s.machine.gasLeft + a.memGas ≤ x.state.machine.gasLeft + e.memGas + (1 + c) :=
  eval_forth_core hprog hcode place live (fun _ => Nat.le_refl _) entry ev stops on core word gas

/-- `ProgOpt.eval_forth` for a program that makes no calls. It takes any gas. -/
theorem ProgOpt.eval_forth_alone {p : ProgOpt} {bs : Bytes} (hprog : p.compile = some bs)
    (hcode : ctx.code = ByteArray.mk bs.toArray) {r : RoutineOpt}
    (entry : p.routines[0]? = some r) (ev : FuncOpt.Eval .none p.routines W ctx 0 a r.body e c H)
    (stops : Stopping e) {s : Frame.State} (core : a.At W s)
    (gas : 1 + c + e.memGas ≤ s.machine.gasLeft + a.memGas) :
    ∃ x, Frame.run ⟨0, ctx, s⟩ = .ok x ∧ e.Exits W x ∧
      s.machine.gasLeft + a.memGas ≤ x.state.machine.gasLeft + e.memGas + (1 + c) :=
  eval_forth_core (R := .none) hprog hcode .anywhere False.elim False.elim entry ev stops trivial core
    (Nat.lt_succ_self _) gas

end Blanc.NativePilot.Compiler
