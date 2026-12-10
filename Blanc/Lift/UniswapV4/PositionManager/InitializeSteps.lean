import Blanc.Lift.NextTrace
import Blanc.Lift.SpinePred
import Blanc.Lift.StepFacts

/-! # The pool initializer's packet, segment by segment

`initializePool` builds the `initialize` packet at the free-memory pointer `a`: the selector
word at `a`, then the five key words and the price at `a + 0x04`, …, `a + 0xa4`, with an
argument validator called between the words. These are the straight-line segments between the
validators' returns. Each effect lemma follows its segment's concrete stack and keeps the four
bytes at `a` (every later store writes at `a + k` with `4 ≤ k ≤ 0xa4`, which misses them even
when the address addition wraps).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.InitializePool

open Jaune Blanc.Lift

/-- The selector word of `initialize((address,address,uint24,int24,address),uint160)`. -/
def initializeSelectorBytes : Bytes := [0x62, 0x76, 0xcb, 0xbe] ++ List.replicate 28 0

/-- The masked pool-manager literal the call names. -/
def managerBytes : Bytes :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x04, 0x44, 0x4c,
   0x5d, 0xc7, 0x5c, 0xb3, 0x58, 0x38, 0x0d, 0x2e, 0x3d, 0xe0, 0x8a, 0x90]

/-! ### The segments (pc and operation; each ends at the next listed node) -/

/-- From the `SWAP2` after the pointer load to the first validator call at `0x28de`. -/
def pathA : List (Nat × NextOp) :=
  [(0x28af, .plain (.swap 1)), (0x28b0, .push initializeSelectorBytes (by decide)),
   (0x28d1, .plain (.dup 3)), (0x28d2, .plain .mstore), (0x28d3, .plain (.dup 1)),
   (0x28d4, .push [0x04] (by decide)), (0x28d6, .plain .calldataload),
   (0x28d7, .push [0x28, 0xdf] (by decide)), (0x28da, .plain (.dup 1)),
   (0x28db, .push [0x02, 0x95] (by decide))]

/-- From the first return to the validator call at `0x28f1`. -/
def pathB : List (Nat × NextOp) :=
  [(0x28e0, .plain .and), (0x28e1, .push [0x04] (by decide)), (0x28e3, .plain (.dup 4)),
   (0x28e4, .plain .add), (0x28e5, .plain .mstore), (0x28e6, .plain (.dup 1)),
   (0x28e7, .push [0x24] (by decide)), (0x28e9, .plain .calldataload),
   (0x28ea, .push [0x28, 0xf2] (by decide)), (0x28ed, .plain (.dup 1)),
   (0x28ee, .push [0x02, 0x95] (by decide))]

/-- From the second return to the fee validator call at `0x2907`. -/
def pathC : List (Nat × NextOp) :=
  [(0x28f3, .plain .and), (0x28f4, .push [0x24] (by decide)), (0x28f6, .plain (.dup 4)),
   (0x28f7, .plain .add), (0x28f8, .plain .mstore), (0x28f9, .push [0xff, 0xff, 0xff] (by decide)),
   (0x28fd, .push [0x44] (by decide)), (0x28ff, .plain .calldataload),
   (0x2900, .push [0x29, 0x08] (by decide)), (0x2903, .plain (.dup 1)),
   (0x2904, .push [0x28, 0x96] (by decide))]

/-- From the fee validator's return to the spacing validator call at `0x2919`. -/
def pathD : List (Nat × NextOp) :=
  [(0x2909, .plain .and), (0x290a, .push [0x44] (by decide)), (0x290c, .plain (.dup 4)),
   (0x290d, .plain .add), (0x290e, .plain .mstore), (0x290f, .push [0x64] (by decide)),
   (0x2911, .plain .calldataload), (0x2912, .push [0x29, 0x1a] (by decide)),
   (0x2915, .plain (.dup 1)), (0x2916, .push [0x28, 0x76] (by decide))]

/-- From the spacing validator's return to the hooks validator call at `0x2930`. -/
def pathE : List (Nat × NextOp) :=
  [(0x291b, .push [0x02] (by decide)), (0x291d, .plain .signextend),
   (0x291e, .push [0x64] (by decide)), (0x2920, .plain (.dup 4)), (0x2921, .plain .add),
   (0x2922, .plain .mstore), (0x2923, .push [0x29, 0x41] (by decide)),
   (0x2926, .push [0x84] (by decide)), (0x2928, .plain .calldataload),
   (0x2929, .push [0x29, 0x31] (by decide)), (0x292c, .plain (.dup 1)),
   (0x292d, .push [0x02, 0x95] (by decide))]

/-- From the hooks validator's return to the jump at `0x2940`. -/
def pathF : List (Nat × NextOp) :=
  [(0x2932, .push [0x01] (by decide)), (0x2934, .push [0x01] (by decide)),
   (0x2936, .push [0xa0] (by decide)), (0x2938, .plain .shl), (0x2939, .plain .sub),
   (0x293a, .plain .and), (0x293b, .push [0x84] (by decide)), (0x293d, .plain (.dup 5)),
   (0x293e, .plain .add), (0x293f, .plain .mstore)]

/-- From the instruction after `0x2941` to the call at `0x297a`. -/
def pathG : List (Nat × NextOp) :=
  [(0x2942, .plain .and), (0x2943, .push [0xa4] (by decide)), (0x2945, .plain (.dup 2)),
   (0x2946, .plain .add), (0x2947, .plain .mstore), (0x2948, .push [0x20] (by decide)),
   (0x294a, .plain (.dup 1)), (0x294b, .push [0xc4] (by decide)), (0x294d, .plain (.dup 1)),
   (0x294e, .push [] (by decide)), (0x294f, .push [0x01] (by decide)),
   (0x2951, .push [0x01] (by decide)), (0x2953, .push [0xa0] (by decide)),
   (0x2955, .plain .shl), (0x2956, .plain .sub), (0x2957, .push managerBytes (by decide)),
   (0x2978, .plain .and), (0x2979, .plain .gas)]

/-! ### The selector bytes survive the argument stores -/

/-- A 32-byte store at `a + b`, with `4 ≤ b ≤ 0xa4`, misses `[a, a + 4)`, even if the address
addition wraps. -/
theorem selector_kept_store {m M0 s : Memory} {a b x : U256}
    (stored : s = m.write (a + b).toNat x.toBytes) (bound : 4 ≤ b.toNat ∧ b.toNat ≤ 0xa4)
    (keep : m.AgreeOn a.toNat (a.toNat + 4) M0) : s.AgreeOn a.toNat (a.toNat + 4) M0 := by
  have disjoint : (a + b).toNat + x.toBytes.length ≤ a.toNat ∨ a.toNat + 4 ≤ (a + b).toNat := by
    have representable := U256.toNat_lt a
    rw [U256.length_toBytes, U256.toNat_add, Nat.lowBits]
    by_cases fits : a.toNat + b.toNat < 2 ^ 256
    · right
      rw [Nat.mod_eq_of_lt fits]
      omega
    · left
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := U256.toNat_lt b; omega)]
      omega
  rw [stored]
  exact (Memory.agreeOn_write_of_disjoint m _ _ _ _ disjoint).trans keep

theorem selector_kept_eq {m M0 s : Memory} {lo hi : Nat} (same : s = m)
    (keep : m.AgreeOn lo hi M0) : s.AgreeOn lo hi M0 := by
  rw [same]
  exact keep

/-- Eliminate one step of a segment: the concrete stack effect, and the kept selector bytes. -/
macro "step_init" : tactic => do
  let trace := Lean.mkIdent `trace
  let stack := Lean.mkIdent `stack
  let memory := Lean.mkIdent `memory
  `(tactic|
    (obtain ⟨_, _, _, run, tail⟩ := $trace
     first
     | have effect := step_push run
       rw [($stack)] at effect
       replace $stack := effect.1
       replace $memory := selector_kept_eq effect.2.1 $memory
     | have effect := step_dup (by rw [($stack)]; rfl) run
       rw [($stack)] at effect
       replace $stack := effect.1
       replace $memory := selector_kept_eq effect.2.1 $memory
     | have effect := step_binary rfl $stack run
       replace $stack := effect.1
       replace $memory := selector_kept_eq effect.2.1 $memory
     | have effect := step_binary_shift rfl $stack run
       replace $stack := effect.1
       replace $memory := selector_kept_eq effect.2.1 $memory
     | have effect := step_calldataload $stack run
       replace $stack := effect.1
       replace $memory := selector_kept_eq effect.2.1 $memory
     | have effect := step_mstore $stack run
       replace $stack := effect.1
       replace $memory := selector_kept_store effect.2.1 (by decide) $memory
     | have effect := step_gas run
       rw [($stack)] at effect
       replace $stack := effect.1
       replace $memory := selector_kept_eq effect.2.1 $memory
     clear run
     replace $trace := tail))

/-! ### The segments' effects -/

/-- Segment A stores the selector at the loaded pointer `a` and calls the address validator. -/
theorem pathA_effect {first last : Frame.Run.Node}
    (trace : NextTrace (pathA.map Prod.snd) first last) :
    ∃ (a t z r L x1 x2 x3 : U256) (R : List U256),
      last.start.state.stack = t :: z :: r :: L :: x1 :: x2 :: x3 :: a :: R ∧
      last.start.state.memory.AgreeOn a.toNat (a.toNat + 4)
        (first.start.state.memory.write a.toNat (Bytes.toU256 initializeSelectorBytes).toBytes) := by
  simp only [pathA, List.map_cons, List.map_nil] at trace
  obtain ⟨_, _, _, run, trace⟩ := trace
  obtain ⟨x0, xs, y, before, index⟩ := swap_run_words run
  rcases xs with _ | ⟨x1, _ | ⟨x2, R⟩⟩
  · cases index
  · cases index
  obtain rfl : x2 = y := Option.some.inj index
  have swapped := step_swap before index run
  have stack : _ = x2 :: x1 :: x0 :: R := swapped.1
  have same := swapped.2.1
  obtain ⟨_, _, _, run, trace⟩ := trace
  have pushed := step_push run
  rw [stack] at pushed
  obtain ⟨_, _, _, run, trace⟩ := trace
  have copied := step_dup (by rw [pushed.1]; rfl) run
  rw [pushed.1] at copied
  obtain ⟨_, _, _, run, trace⟩ := trace
  have stored := step_mstore copied.1 run
  have stack := stored.1
  have memory := selector_kept_eq (lo := x0.toNat) (hi := x0.toNat + 4)
    (M0 := first.start.state.memory.write x0.toNat (Bytes.toU256 initializeSelectorBytes).toBytes)
    stored.2.1 (by rw [copied.2.1, pushed.2.1, same]; exact fun _ _ _ => rfl)
  repeat step_init
  change _ = last at trace
  subst last
  exact ⟨_, _, _, _, _, _, _, _, _, stack, memory⟩

/-- Segment B stores the first key word at `a + 0x04` and calls the address validator. -/
theorem pathB_effect {first last : Frame.Run.Node} {a L x1 x2 x3 : U256} {R : List U256}
    {M0 : Memory} (trace : NextTrace (pathB.map Prod.snd) first last)
    (stack : first.start.state.stack = L :: x1 :: x2 :: x3 :: a :: R)
    (memory : first.start.state.memory.AgreeOn a.toNat (a.toNat + 4) M0) :
    ∃ t z r L' y1 y2 y3 : U256,
      last.start.state.stack = t :: z :: r :: L' :: y1 :: y2 :: y3 :: a :: R ∧
      last.start.state.memory.AgreeOn a.toNat (a.toNat + 4) M0 := by
  simp only [pathB, List.map_cons, List.map_nil] at trace
  repeat step_init
  change _ = last at trace
  subst last
  exact ⟨_, _, _, _, _, _, _, stack, memory⟩

/-- Segment C stores the second key word at `a + 0x24` and calls the fee validator. -/
theorem pathC_effect {first last : Frame.Run.Node} {a L x1 x2 x3 : U256} {R : List U256}
    {M0 : Memory} (trace : NextTrace (pathC.map Prod.snd) first last)
    (stack : first.start.state.stack = L :: x1 :: x2 :: x3 :: a :: R)
    (memory : first.start.state.memory.AgreeOn a.toNat (a.toNat + 4) M0) :
    ∃ t z r L' y1 y2 y3 : U256,
      last.start.state.stack = t :: z :: r :: L' :: y1 :: y2 :: y3 :: a :: R ∧
      last.start.state.memory.AgreeOn a.toNat (a.toNat + 4) M0 := by
  simp only [pathC, List.map_cons, List.map_nil] at trace
  repeat step_init
  change _ = last at trace
  subst last
  exact ⟨_, _, _, _, _, _, _, stack, memory⟩

/-- Segment D stores the fee at `a + 0x44` and calls the tick-spacing validator. -/
theorem pathD_effect {first last : Frame.Run.Node} {a L x1 x2 x3 : U256} {R : List U256}
    {M0 : Memory} (trace : NextTrace (pathD.map Prod.snd) first last)
    (stack : first.start.state.stack = L :: x1 :: x2 :: x3 :: a :: R)
    (memory : first.start.state.memory.AgreeOn a.toNat (a.toNat + 4) M0) :
    ∃ t z r L' y2 y3 : U256,
      last.start.state.stack = t :: z :: r :: L' :: y2 :: y3 :: a :: R ∧
      last.start.state.memory.AgreeOn a.toNat (a.toNat + 4) M0 := by
  simp only [pathD, List.map_cons, List.map_nil] at trace
  repeat step_init
  change _ = last at trace
  subst last
  exact ⟨_, _, _, _, _, _, stack, memory⟩

/-- Segment E stores the tick spacing at `a + 0x64` and calls the address validator. -/
theorem pathE_effect {first last : Frame.Run.Node} {a L x2 x3 : U256} {R : List U256}
    {M0 : Memory} (trace : NextTrace (pathE.map Prod.snd) first last)
    (stack : first.start.state.stack = L :: x2 :: x3 :: a :: R)
    (memory : first.start.state.memory.AgreeOn a.toNat (a.toNat + 4) M0) :
    ∃ t z r L' y1 y2 y3 : U256,
      last.start.state.stack = t :: z :: r :: L' :: y1 :: y2 :: y3 :: a :: R ∧
      last.start.state.memory.AgreeOn a.toNat (a.toNat + 4) M0 := by
  simp only [pathE, List.map_cons, List.map_nil] at trace
  repeat step_init
  change _ = last at trace
  subst last
  exact ⟨_, _, _, _, _, _, _, stack, memory⟩

/-- Segment F stores the hooks address at `a + 0x84` and reaches the jump. -/
theorem pathF_effect {first last : Frame.Run.Node} {a L x1 x2 x3 : U256} {R : List U256}
    {M0 : Memory} (trace : NextTrace (pathF.map Prod.snd) first last)
    (stack : first.start.state.stack = L :: x1 :: x2 :: x3 :: a :: R)
    (memory : first.start.state.memory.AgreeOn a.toNat (a.toNat + 4) M0) :
    ∃ t y2 y3 : U256, last.start.state.stack = t :: y2 :: y3 :: a :: R ∧
      last.start.state.memory.AgreeOn a.toNat (a.toNat + 4) M0 := by
  simp only [pathF, List.map_cons, List.map_nil] at trace
  repeat step_init
  change _ = last at trace
  subst last
  exact ⟨_, _, _, stack, memory⟩

/-- Segment G stores the price at `a + 0xa4` and lays out the call's operands: input at `a`,
`0xc4` bytes long. -/
theorem pathG_effect {first last : Frame.Run.Node} {a x2 x3 : U256} {R : List U256}
    {M0 : Memory} (trace : NextTrace (pathG.map Prod.snd) first last)
    (stack : first.start.state.stack = x2 :: x3 :: a :: R)
    (memory : first.start.state.memory.AgreeOn a.toNat (a.toNat + 4) M0) :
    ∃ (g t v o w : U256) (rest : List U256),
      last.start.state.stack = g :: t :: v :: a :: Bytes.toU256 [0xc4] :: o :: w :: rest ∧
      last.start.state.memory.AgreeOn a.toNat (a.toNat + 4) M0 := by
  simp only [pathG, List.map_cons, List.map_nil] at trace
  repeat step_init
  change _ = last at trace
  subst last
  exact ⟨_, _, _, _, _, _, stack, memory⟩

end Blanc.Lift.UniswapV4.PositionManager.InitializePool
