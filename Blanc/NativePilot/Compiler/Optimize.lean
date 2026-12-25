import Blanc.NativePilot.Compiler.StepTactic
import Jaune.WordBits

/-!
# Peephole rewrites for the native compiler

Six rewrites of short instruction runs in a `FuncOpt`, each with a lemma on `FuncOpt.RunExact`:
`optDupPush_sound`, `optSwapCancel_sound`, `optDupPopCancel_sound`, `optAddZero_sound`,
`optOrZero_sound` and `optMask160_sound`. All but the first save gas, so they relate runs that end
in the same state apart from the gas. `optimizeFunc` applies them through a `FuncOpt` and
`optimizeProg` to each routine. No theorem here covers `optimizeProg` as a whole.
-/

namespace Blanc.NativePilot.Compiler

open Jaune Blanc.Lift

/-! ### 1. Verified peephole rewrite rules -/

/-- Exact 160-bit mask identity: `(x <<< 96) >>> 96 = ((1 <<< 160) - 1) &&& x`. -/
theorem shl96_shr96_eq_mask160 (x : U256) :
    (x <<< (96 : U256).toNat) >>> (96 : U256).toNat =
      U256.and (((1 : U256) <<< (160 : U256).toNat) - 1) x := by
  apply U256.toNat_inj _ _
  have hmask : (((1 : U256) <<< (160 : U256).toNat) - 1).toNat = 2 ^ 160 - 1 := by decide
  have h96 : (96 : U256).toNat = 96 := by decide
  rw [U256.toNat_shiftRight, U256.toNat_shiftLeft, U256.toNat_and, hmask, h96,
      Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow]
  by_cases hi : i < 160
  · simp only [show 96 + i < 256 by omega, decide_true, ge_iff_le, le_add_iff_nonneg_right, zero_le,
        add_tsub_cancel_left, Bool.true_and, hi]
  · simp only [show ¬(96 + i < 256) by omega, decide_false, ge_iff_le, le_add_iff_nonneg_right,
        zero_le, decide_true, add_tsub_cancel_left, Bool.true_and, Bool.false_and, hi]

/-- **Rule 1 (`PUSH v, PUSH v → PUSH v, DUP1`)**: exact state- & gas-preserving equivalence
    for any nonzero push bytes `v` (saves `|v|` bytes at identical 6 gas!). -/
theorem optDupPush_sound {rs : List RoutineOpt} {ctx : CallContext} {i : Nat}
    {s : Frame.State} {v : U256} {k : FuncOpt} {e : Frame.Run.End}
    (hne : v.toBytes.dropWhile (· == 0) ≠ [])
    (hg : 6 ≤ s.machine.gasLeft)
    (hr : s.machine.stack.length + 1 < 1024)
    (hrun : FuncOpt.RunExact rs ctx i (wordPost s (v :: v :: s.machine.stack) 6) k e) :
    FuncOpt.RunExact rs ctx i s (.next (Op.pushU256 v) (.next (Op.dup 0) k)) e ∧
    FuncOpt.RunExact rs ctx i s (.next (Op.pushU256 v) (.next (Op.pushU256 v) k)) e := by
  constructor
  · refine opt_push_nz hne (by unfold Gas.veryLow; omega) (by omega) ?_
    refine opt_dup (n := 0) (v := v) (by simp only [wordPost, Fin.isValue, Fin.coe_ofNat_eq_mod,
        Nat.zero_mod, List.length_cons, lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true,
        getElem?_pos, List.getElem_cons_zero]) (by
      simp only [Gas.veryLow, wordPost]
      omega)
      (by simp only [wordPost, List.length_cons]; omega) ?_
    refine opt_state_eq ?_ hrun
    simp only [wordPost, Gas.veryLow, Nat.sub_sub, Nat.reduceAdd]
  · refine opt_push_nz hne (by unfold Gas.veryLow; omega) (by omega) ?_
    refine opt_push_nz hne (by simp only [Gas.veryLow, wordPost]; omega) (by
      simp only [wordPost, List.length_cons]
      omega) ?_
    refine opt_state_eq ?_ hrun
    simp only [wordPost, Gas.veryLow, Nat.sub_sub, Nat.reduceAdd]

/-- **Rule 2 (`SWAP1, SWAP1 → []`)**: eliminating double `SWAP1` preserves exact stack/memory/world
    and saves 6 gas (2 bytes). -/
theorem optSwapCancel_sound {rs : List RoutineOpt} {ctx : CallContext} {i : Nat}
    {s : Frame.State} {a b : U256} {rest : List U256} {k : FuncOpt} {e : Frame.Run.End}
    (hstk : s.machine.stack = a :: b :: rest)
    (hg : 6 ≤ s.machine.gasLeft)
    (hopt : FuncOpt.RunExact rs ctx i (wordPost s (a :: b :: rest) 6) k e) :
    FuncOpt.RunExact rs ctx i s (.next (Op.swap 0) (.next (Op.swap 0) k)) e := by
  refine opt_swap (n := 0) (S' := b :: a :: rest) (by simp only [Jaune.List.swap, hstk, Fin.isValue,
      Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.length_cons, lt_add_iff_pos_left, add_pos_iff,
      zero_lt_one, or_true, getElem?_pos, List.getElem_cons_zero, List.set_cons_zero,
      Option.bind_eq_bind, Option.bind_some])
    (by unfold Gas.veryLow; omega) ?_
  refine opt_swap (n := 0) (S' := a :: b :: rest) (by simp only [Jaune.List.swap, wordPost,
      Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, List.length_cons, lt_add_iff_pos_left,
      add_pos_iff, zero_lt_one, or_true, getElem?_pos, List.getElem_cons_zero, List.set_cons_zero,
      Option.bind_eq_bind, Option.bind_some])
    (by simp only [Gas.veryLow, wordPost]; omega) ?_
  refine opt_state_eq ?_ hopt
  simp only [wordPost, Gas.veryLow, Nat.sub_sub, Nat.reduceAdd]

/-- **Rule 3 (`DUP1, POP → []`)**: eliminating `DUP1, POP` preserves exact stack/memory/world
    and saves 5 gas (2 bytes). -/
theorem optDupPopCancel_sound {rs : List RoutineOpt} {ctx : CallContext} {i : Nat}
    {s : Frame.State} {a : U256} {rest : List U256} {k : FuncOpt} {e : Frame.Run.End}
    (hstk : s.machine.stack = a :: rest)
    (hg : 5 ≤ s.machine.gasLeft)
    (hr : rest.length + 1 < 1024)
    (hopt : FuncOpt.RunExact rs ctx i (wordPost s (a :: rest) 5) k e) :
    FuncOpt.RunExact rs ctx i s (.next (Op.dup 0) (.next Op.pop k)) e := by
  refine opt_dup (n := 0) (v := a) (by simp only [hstk, Fin.isValue, Fin.coe_ofNat_eq_mod,
      Nat.zero_mod, List.length_cons, lt_add_iff_pos_left, add_pos_iff, zero_lt_one, or_true,
      getElem?_pos, List.getElem_cons_zero]) (by unfold Gas.veryLow; omega)
    (by rw [hstk]; simp only [List.length_cons]; omega) ?_
  refine opt_pop (x := a) (rest := a :: rest) (by simp only [wordPost, hstk])
    (by simp only [Gas.base, wordPost, Gas.veryLow]; omega) ?_
  refine opt_state_eq ?_ hopt
  simp only [wordPost, Gas.veryLow, Gas.base, Nat.sub_sub, Nat.reduceAdd]

/-- **Rule 4 (`PUSH0, ADD → []`)**: adding 0 is a no-op; eliminating it saves 5 gas (2 bytes). -/
theorem optAddZero_sound {rs : List RoutineOpt} {ctx : CallContext} {i : Nat}
    {s : Frame.State} {a : U256} {rest : List U256} {k : FuncOpt} {e : Frame.Run.End}
    (hpush0 : ctx.block.rules.opcodes.push0 = true)
    (hstk : s.machine.stack = a :: rest)
    (hg : 5 ≤ s.machine.gasLeft)
    (hr : rest.length + 1 < 1024)
    (hopt : FuncOpt.RunExact rs ctx i (wordPost s (a :: rest) 5) k e) :
    FuncOpt.RunExact rs ctx i s (.next (Op.pushU256 0) (.next Op.add k)) e := by
  have hzero : (0 : U256) + a = a := by
    apply U256.toNat_inj _ _
    rw [U256.toNat_add, U256.toNat_zero, Nat.zero_add]
    exact Nat.mod_eq_of_lt (U256.toNat_lt a)
  refine opt_pushU256_zero hpush0 (by unfold Gas.base; omega) (by
      rw [hstk]
      simp only [List.length_cons]
      omega) ?_
  refine opt_binary (op := .add) (fn := (· + ·)) (c := Gas.veryLow) rfl
    (x := 0) (y := a) (rest := rest) (by simp only [wordPost, hstk])
    (by simp only [Gas.veryLow, wordPost, Gas.base]; omega) (by omega) ?_
  refine opt_state_eq ?_ hopt
  simp only [wordPost, hzero, Gas.base, Gas.veryLow, Nat.sub_sub, Nat.reduceAdd]

/-- **Rule 5 (`PUSH0, OR → []`)**: bitwise OR with 0 is a no-op; eliminating it saves 5 gas (2 bytes). -/
theorem optOrZero_sound {rs : List RoutineOpt} {ctx : CallContext} {i : Nat}
    {s : Frame.State} {a : U256} {rest : List U256} {k : FuncOpt} {e : Frame.Run.End}
    (hpush0 : ctx.block.rules.opcodes.push0 = true)
    (hstk : s.machine.stack = a :: rest)
    (hg : 5 ≤ s.machine.gasLeft)
    (hr : rest.length + 1 < 1024)
    (hopt : FuncOpt.RunExact rs ctx i (wordPost s (a :: rest) 5) k e) :
    FuncOpt.RunExact rs ctx i s (.next (Op.pushU256 0) (.next Op.or k)) e := by
  have hzero : U256.or 0 a = a := by
    apply U256.toNat_inj _ _
    rw [U256.toNat_or, U256.toNat_zero, Nat.zero_or]
  refine opt_pushU256_zero hpush0 (by unfold Gas.base; omega) (by
      rw [hstk]
      simp only [List.length_cons]
      omega) ?_
  refine opt_binary (op := .or) (fn := U256.or) (c := Gas.veryLow) rfl
    (x := 0) (y := a) (rest := rest) (by simp only [wordPost, hstk])
    (by simp only [Gas.veryLow, wordPost, Gas.base]; omega) (by omega) ?_
  refine opt_state_eq ?_ hopt
  simp only [wordPost, hzero, Gas.base, Gas.veryLow, Nat.sub_sub, Nat.reduceAdd]

/-- **Rule 6 (`mask160` shift-mask optimization)**: `[PUSH1 96, SHL, PUSH1 96, SHR]` computes the
    exact same 160-bit masked word as `((1 <<< 160) - 1) &&& x` in only **6 bytes & 12 gas**
    (saving 2–3 bytes and 6 gas per address mask!). -/
def mask160Fast : Line :=
  [Op.pushU256 96, Op.shl, Op.pushU256 96, Op.shr]

theorem optMask160_sound {rs : List RoutineOpt} {ctx : CallContext} {i : Nat}
    {s : Frame.State} {x : U256} {rest : List U256} {k : FuncOpt} {e : Frame.Run.End}
    (hsh : ctx.block.rules.opcodes.shifts = true)
    (hstk : s.machine.stack = x :: rest)
    (hg : 12 ≤ s.machine.gasLeft)
    (hr : rest.length + 1 < 1024)
    (hk : FuncOpt.RunExact rs ctx i (wordPost s (U256.and (((1 : U256) <<< (160 : U256).toNat) - 1) x :: rest) 12) k e) :
    FuncOpt.RunExact rs ctx i s (prependOpt mask160Fast k) e := by
  refine opt_push_nz (by decide) (by unfold Gas.veryLow; omega) (by
      rw [hstk]
      simp only [List.length_cons]
      omega) ?_
  refine opt_shl hsh (x := 96) (y := x) (rest := rest) (by simp only [wordPost, hstk])
    (by simp only [Gas.veryLow, wordPost]; omega) (by omega) ?_
  refine opt_push_nz (by decide) (by simp only [Gas.veryLow, wordPost]; omega) (by
      simp only [wordPost, List.length_cons]
      omega) ?_
  refine opt_shr hsh (x := 96) (y := x <<< (96 : U256).toNat) (rest := rest) (by simp only
      [wordPost])
    (by simp only [Gas.veryLow, wordPost]; omega) (by omega) ?_
  refine opt_state_eq ?_ hk
  simp only [wordPost, shl96_shr96_eq_mask160, Gas.veryLow, Nat.sub_sub, Nat.reduceAdd]

/-! ### 2. Structural peephole pass over `FuncOpt` & `ProgOpt` -/

/-- Local peephole optimizer over `FuncOpt`, applying the verified rewrites above. -/
def optimizeFunc : FuncOpt → FuncOpt
  | .next (.push [0x01] _) (.next (.plain (.dup 0)) (.next (.push [0xa0] _)
      (.next (.plain .shl) (.next (.plain .sub) (.next (.plain .and) k))))) =>
      prependOpt mask160Fast (optimizeFunc k)
  | .next (.push [0x01] _) (.next (.push [0x01] _) (.next (.push [0xa0] _)
      (.next (.plain .shl) (.next (.plain .sub) (.next (.plain .and) k))))) =>
      prependOpt mask160Fast (optimizeFunc k)
  | .next (.push bs hle) (.next (.push bs' hle') k) =>
      if !bs.isEmpty && bs == bs' then
        .next (.push bs hle) (.next (Op.dup 0) (optimizeFunc k))
      else
        .next (.push bs hle) (optimizeFunc (.next (.push bs' hle') k))
  | .next (.plain (.swap 0)) (.next (.plain (.swap 0)) k) =>
      optimizeFunc k
  | .next (.plain (.dup 0)) (.next (.plain .pop) k) =>
      optimizeFunc k
  | .next (.push [] _) (.next (.plain .add) k) =>
      optimizeFunc k
  | .next (.push [] _) (.next (.plain .or) k) =>
      optimizeFunc k
  | .next op k => .next op (optimizeFunc k)
  | .branch p q => .branch (optimizeFunc p) (optimizeFunc q)
  | .jumpIf idx z => .jumpIf idx (optimizeFunc z)
  | f => f

/-- Apply `optimizeFunc` to every routine in a `ProgOpt`. -/
def optimizeProg (p : ProgOpt) : ProgOpt :=
  { routines := p.routines.map fun r => { r with body := optimizeFunc r.body } }

end Blanc.NativePilot.Compiler
