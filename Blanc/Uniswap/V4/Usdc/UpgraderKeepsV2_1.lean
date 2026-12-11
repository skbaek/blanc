import Blanc.Uniswap.V4.Usdc.UpgraderConduct
import Blanc.Lift.Usdc.UpgraderV2_1.CheckTrie

/-! # The USDC V2.1 upgrader keeps its slots 2 and 3 and delegates nowhere

`upgraderV2_1_keeps`: `ProxyWindows.UpgraderKeeps` for the V2.1 upgrader's runtime
(`Blanc.Lift.Usdc.UpgraderV2_1.code`), by the argument of `UpgraderConduct.upgraderV2_2_keeps`: a census
of the instruction starts up to the `0xfe` that ends the runtime (no `DELEGATECALL` or
`CALLCODE`, one `SSTORE`, in `Ownable._setOwner`), `spine_bound` keeping every spine node at or
below that `0xfe`, and a backward read of the fifteen straight-line instructions before the
`SSTORE` to the `PUSH1 0` its key comes from. The instruction sequence is the V2.2 upgrader's,
at other positions (Circle's `AbstractV2Upgrader`, solc 0.6.12).
-/

namespace Blanc.V4.Usdc.UpgraderConduct

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline Blanc.V4.Usdc.ProxyWalk
  Blanc.V4.Usdc.ProxyWindows

namespace V2_1

open Blanc.Lift.Usdc.UpgraderV2_1 (code codeTrie)

/-- The V2.1 upgrader's decoder through its byte trie. -/
def decT : Nat → Option Op := getOpT 14 codeTrie.bytes

theorem decT_apply (pc : Nat) : decT pc = code.getOp pc := getOpT_eq codeTrie pc

theorem op_next {pc : Nat} {n : NextOp} (h : nextAtD decT pc n = true) :
    code.getOp pc = some (.next n) := by
  rw [← decT_apply]
  unfold nextAtD at h
  split at h
  · rename_i n' hop
    simp only [decide_eq_true_eq] at h
    subst h
    exact hop
  · cases h

theorem code_noStack :
    startsAll (fun b _ => b != 0xE6 && b != 0xE7 && b != 0xE8) (starts code.data.toList 0)
      code.data.toList = true := by
  decide +kernel

theorem code_scan : opStarts code = starts code.data.toList 0 := by
  decide +kernel

/-- **The V2.1 upgrader's code is start-closed.** -/
theorem code_startClosed : StartClosed code := ⟨code_noStack, code_scan⟩

/-- The SSTORE's position. -/
def sstorePc : Nat := 0x22fe

/-- The undefined byte `0xfe` (`INVALID`) that ends the runtime; the revert strings and metadata follow it. -/
def codeEnd : Nat := 0x23b1

theorem code_end : code.getOp codeEnd = none := by
  rw [← decT_apply]; decide +kernel

theorem code_bound :
    startsAllAt (boundAt codeEnd) 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

/-- At an instruction start up to `codeEnd`: no `DELEGATECALL`, no `CALLCODE`, and an `SSTORE`
only at `sstorePc`. -/
def keepAt (p : Nat) (_ : UInt8) : Bool :=
  decide (codeEnd < p) ||
  match decT p with
  | some (.next (.message .delegatecall)) => false
  | some (.next (.message .callcode)) => false
  | some (.next (.plain .sstore)) => p == sstorePc
  | _ => true

theorem code_keepAt : startsAllAt keepAt 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

/-- **The census**: at a node of a V2.1-upgrader frame's spine, no `DELEGATECALL`, no `CALLCODE`,
and an `SSTORE` only at `sstorePc`. -/
theorem census {F x : Frame.Run.Node} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) :
    x.start.context.code = code ∧
      (opOf x = some (.next (.plain .sstore)) → x.start.pc = sstorePc) ∧
      opOf x ≠ some (.next (.message .delegatecall)) ∧ opOf x ≠ some (.next (.message .callcode)) := by
  obtain ⟨hxc, hxs⟩ := frame_spine_startAt code_startClosed hcode hpc x hx
  have hle : x.start.pc ≤ codeEnd :=
    spine_bound code_startClosed code_end code_bound _ F rfl hcode (hpc ▸ startAt_zero _)
      (by rw [hpc]; decide) x hx
  have hk : x.start.pc < code.size → keepAt x.start.pc code[x.start.pc]! = true := fun hlt => by
    have := startsAllAt_at code_keepAt hxs hlt
    simpa only [getElem!_pos code x.start.pc hlt] using this
  refine ⟨hxc, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · rw [opOf, hxc] at h
    have hlt : x.start.pc < code.size := by
      by_contra hge
      rw [getOp_of_size_le (by omega)] at h
      cases h
    have hk' := hk hlt
    simp only [keepAt, decT_apply, h, beq_iff_eq, show ¬ codeEnd < x.start.pc by omega,
      decide_false, Bool.false_or] at hk'
    first | exact hk' | cases hk'

/-! ### The `SSTORE`'s key, read backwards -/

/-- The straight-line predecessors on the way to the `SSTORE` (`Ownable._setOwner`'s body, after
its `JUMPDEST` at `0x22b9`). -/
def keyTable : List (Nat × Nat) :=
  [(0x22fe, 0x22fd), (0x22fd, 0x22fc), (0x22fc, 0x22fb), (0x22fb, 0x22fa), (0x22fa, 0x22f9),
   (0x22f9, 0x22f8), (0x22f8, 0x22f7), (0x22f7, 0x22f6), (0x22f6, 0x22f5), (0x22f5, 0x22e0),
   (0x22e0, 0x22df), (0x22df, 0x22be), (0x22be, 0x22bd), (0x22bd, 0x22bc), (0x22bc, 0x22ba)]

theorem code_keyTable :
    startsAllAt (tablePredecessorAt keyTable) 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

/-- One node back along `keyTable`. -/
theorem back {F x : Frame.Run.Node} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) {q p0 : Nat} (hq : x.start.pc = q) (hq0 : q ≠ 0)
    (hl : keyTable.lookup q = some p0) (hj : jumpable code q = false) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = p0 ∧
      y.start.context.code = code :=
  spine_predecessor_of_table code_startClosed code_keyTable hcode hpc hx hq hq0 hl hj

/-- The step a node took, at a position whose operation the decoder names. -/
theorem run_of {y x : Frame.Run.Node} (hyx : y.parentNext = some x)
    (hc : y.start.context.code = code) {p : Nat} (hp : y.start.pc = p) {n : NextOp}
    (hop : nextAtD decT p n = true) : NextOp.Run y.start.context y.start.state n x.start.state := by
  have hop' : y.start.context.code.getOp y.start.pc = some (.next n) := by
    rw [hc, hp]; exact op_next hop
  exact (parentNext_nextOp hop' hyx).1.toNextOpRun

theorem zero_word : Bytes.toU256 [0x00] = (0 : Nat).toU256 := by decide +kernel

/-- **The `SSTORE`'s key is `0`**: at the node at `sstorePc` of a V2.1-upgrader frame's spine, the
key on top of the stack is the `PUSH1 0` at `0x22ba`, carried by `DUP1` and three `SWAP`
rounds. -/
theorem sstore_key {F x : Frame.Run.Node} (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = sstorePc) :
    ∃ rest, x.start.state.stack = (0 : Nat).toU256 :: rest := by
  obtain ⟨y14, s14, e14, p14, c14⟩ := back hcode hpc hx hxp (by decide) rfl (by decide +kernel)
  obtain ⟨y13, s13, e13, p13, c13⟩ := back hcode hpc s14 p14 (by decide) rfl (by decide +kernel)
  obtain ⟨y12, s12, e12, p12, c12⟩ := back hcode hpc s13 p13 (by decide) rfl (by decide +kernel)
  obtain ⟨y11, s11, e11, p11, c11⟩ := back hcode hpc s12 p12 (by decide) rfl (by decide +kernel)
  obtain ⟨y10, s10, e10, p10, c10⟩ := back hcode hpc s11 p11 (by decide) rfl (by decide +kernel)
  obtain ⟨y9, s9, e9, p9, c9⟩ := back hcode hpc s10 p10 (by decide) rfl (by decide +kernel)
  obtain ⟨y8, s8, e8, p8, c8⟩ := back hcode hpc s9 p9 (by decide) rfl (by decide +kernel)
  obtain ⟨y7, s7, e7, p7, c7⟩ := back hcode hpc s8 p8 (by decide) rfl (by decide +kernel)
  obtain ⟨y6, s6, e6, p6, c6⟩ := back hcode hpc s7 p7 (by decide) rfl (by decide +kernel)
  obtain ⟨y5, s5, e5, p5, c5⟩ := back hcode hpc s6 p6 (by decide) rfl (by decide +kernel)
  obtain ⟨y4, s4, e4, p4, c4⟩ := back hcode hpc s5 p5 (by decide) rfl (by decide +kernel)
  obtain ⟨y3, s3, e3, p3, c3⟩ := back hcode hpc s4 p4 (by decide) rfl (by decide +kernel)
  obtain ⟨y2, s2, e2, p2, c2⟩ := back hcode hpc s3 p3 (by decide) rfl (by decide +kernel)
  obtain ⟨y1, s1, e1, p1, c1⟩ := back hcode hpc s2 p2 (by decide) rfl (by decide +kernel)
  obtain ⟨y0, -, e0, p0, c0⟩ := back hcode hpc s1 p1 (by decide) rfl (by decide +kernel)
  -- forwards: `PUSH1 0; DUP1; SLOAD; PUSH32; AND; PUSH20; SWAP3; SWAP1; SWAP3; AND; SWAP2;
  -- SWAP1; SWAP2; OR; SWAP1`
  generalize hR : y0.start.state.stack = R
  have h1 : y1.start.state.stack = Bytes.toU256 [0x00] :: R := by
    rw [(step_push (run_of e0 c0 p0 (n := .push [0x00] (by decide)) (by decide +kernel))).1, hR]
  have h2 : y2.start.state.stack = Bytes.toU256 [0x00] :: Bytes.toU256 [0x00] :: R := by
    rw [(step_dup (by rw [h1]; rfl) (run_of e1 c1 p1 (n := .plain (.dup 0)) (by decide +kernel))).1, h1]
  obtain ⟨h3, -⟩ := step_sload h2 (run_of e2 c2 p2 (n := .plain .sload) (by decide +kernel))
  generalize (Jaune.State.get y2.start.state.world.state y2.start.context.recipient).storage.get
    (Bytes.toU256 [0x00]) = v at h3
  have r3 := run_of e3 c3 p3 (by decide +kernel) (n := .push [0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide))
  have h4 := (step_push r3).1
  rw [h3] at h4
  obtain ⟨h5, -⟩ := step_binary rfl h4 (run_of e4 c4 p4 (n := .plain .and) (by decide +kernel))
  have r5 := run_of e5 c5 p5 (by decide +kernel) (n := .push [0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide))
  have h6 := (step_push r5).1
  rw [h5] at h6
  have r6 := run_of e6 c6 p6 (n := .plain (.swap 2)) (by decide +kernel)
  rcases R with _ | ⟨a', R⟩
  · obtain ⟨t6, xs6, a, hw6, ha⟩ := swap_run_words r6
    rw [h6] at hw6
    simp only [List.cons.injEq] at hw6
    rw [← hw6.2] at ha
    exact absurd ha (by simp)
  obtain ⟨h7, -⟩ := step_swap (y := a') h6 rfl r6
  stk_norm
  obtain ⟨h8, -⟩ := step_swap h7 rfl (run_of e7 c7 p7 (n := .plain (.swap 0)) (by decide +kernel))
  stk_norm
  obtain ⟨h9, -⟩ := step_swap h8 rfl (run_of e8 c8 p8 (n := .plain (.swap 2)) (by decide +kernel))
  stk_norm
  obtain ⟨h10, -⟩ := step_binary rfl h9 (run_of e9 c9 p9 (n := .plain .and) (by decide +kernel))
  obtain ⟨h11, -⟩ := step_swap h10 rfl (run_of e10 c10 p10 (n := .plain (.swap 1)) (by decide +kernel))
  stk_norm
  obtain ⟨h12, -⟩ := step_swap h11 rfl (run_of e11 c11 p11 (n := .plain (.swap 0)) (by decide +kernel))
  stk_norm
  obtain ⟨h13, -⟩ := step_swap h12 rfl (run_of e12 c12 p12 (n := .plain (.swap 1)) (by decide +kernel))
  stk_norm
  obtain ⟨h14, -⟩ := step_binary rfl h13 (run_of e13 c13 p13 (n := .plain .or) (by decide +kernel))
  obtain ⟨h15, -⟩ := step_swap h14 rfl (run_of e14 c14 p14 (n := .plain (.swap 0)) (by decide +kernel))
  stk_norm
  exact ⟨_, by rw [h15, zero_word]⟩

/-- **`UpgraderKeeps` for the V2.1 upgrader.** -/
theorem upgraderV2_1_keeps : UpgraderKeeps code := by
  intro F hent hcode x hx
  obtain ⟨-, hs, hd, hcc⟩ := census hcode hent.pc hx
  refine ⟨fun h => ?_, hd, hcc⟩
  obtain ⟨rest, hst⟩ := sstore_key hcode hent.pc hx (hs h.1)
  rw [SStoreKey, hst, List.headD_cons]
  decide +kernel

end V2_1

end Blanc.V4.Usdc.UpgraderConduct
