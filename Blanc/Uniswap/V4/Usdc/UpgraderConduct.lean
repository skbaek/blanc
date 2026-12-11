import Blanc.Uniswap.V4.Usdc.ProxyWalk
import Blanc.Uniswap.V4.Usdc.ProxyWindows
import Blanc.Lift.Usdc.UpgraderV2_2.CheckTrie
import Blanc.Lift.SpinePredTable
import Blanc.Lift.CheckFast

/-! # An upgrader's conduct toward USDC, and what it keeps of its own storage

The window argument (`Blanc.V4.Usdc.ProxyWindows`) needs, of each window's upgrader, that no call
it makes into USDC writes either proxy slot except to the window's next implementation and back to
`usdcAdmin`. The proxy stores only on the admin's path, under `upgradeTo`, `upgradeToAndCall` or
`changeAdmin`, the call's address argument (`ProxyWalk.Guard`). So the conduct is stated per call
on the upgrader frame's own spine, relative to the upgrader's storage **at the call**: the
upgrader's `upgradeTo` argument is its slot 2 (`_implementation`), its `changeAdmin` argument its
slot 3 (`_newProxyAdmin`), and every other call into USDC carries none of the three writing
selectors. The values of slots 2 and 3 are a reader premise of the window, kept through the window
by `UpgraderKeeps`: the upgrader's code stores only to slot 0 (`Ownable._owner`) and runs no
foreign code in its account.

The three historical upgraders (V2, V2.1, V2.2) share this shape (Circle's `AbstractV2Upgrader`:
slot 1 `_proxy`, slot 2 `_implementation`, slot 3 `_newProxyAdmin`).

* `upgraderV2_2_keeps`: `ProxyWindows.UpgraderKeeps` for the V2.2 upgrader's runtime
  (`Blanc.Lift.Usdc.UpgraderV2_2.code`), in every run of a frame entered at pc `0` (finished,
  reverted, halted or faulted): a census of the instruction starts (no `DELEGATECALL` or
  `CALLCODE`, one `SSTORE`, at `0x2cc2`), and a backward read of the fifteen straight-line
  instructions before that `SSTORE` to the `PUSH1 0` its key comes from. The census holds only up
  to the `0xfe` that ends the runtime (the revert strings after it hold `0x55` bytes at instruction
  starts); `spine_bound` keeps every spine node at or below it.
* `spine_bound` (contract-neutral): a frame of start-closed code whose bytes past an undecodable
  position `D` hold no `JUMPDEST` at an instruction start, and whose instructions before `D` end at
  or before it, never runs past `D`.

`ProxyWindows.UpgraderConduct` (and the self-destruct ordering) is not proved here yet.
-/

namespace Blanc.V4.Usdc.UpgraderConduct

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline Blanc.V4.Usdc.ProxyWalk
  Blanc.V4.Usdc.ProxyWindows

/-! ## A spine stays below a halting boundary (contract-neutral) -/

/-- At an instruction start, for the boundary `D`: past `D`, no `JUMPDEST`; before `D`, the next
instruction start is at most `D`, and the byte is no two-byte stack-access operation. -/
def boundAt (D : Nat) (p : Nat) (b : UInt8) : Bool :=
  (decide (p ≤ D) || b != 0x5b) &&
    (decide (D ≤ p) || (decide (p + 1 + pushWidth b ≤ D) && b != 0xE6 && b != 0xE7 && b != 0xE8))

theorem jumpable_spec {C : ByteArray} {d : Nat} (h : jumpable C d = true) :
    ∃ hd : d < C.size, C[d] = 0x5b := by
  unfold jumpable at h
  split at h
  · rename_i hd
    split at h
    · rename_i hb; exact ⟨hd, hb⟩
    · cases h
  · cases h

/-- **One step stays at or below the boundary.** -/
theorem parentNext_bound {C : ByteArray} (hC : StartClosed C) {D : Nat}
    (hD : C.getOp D = none)
    (hb : startsAllAt (boundAt D) 0 (starts C.data.toList 0) C.data.toList = true)
    {nd nx : Frame.Run.Node} (h : nd.parentNext = some nx) (hcode : nd.start.context.code = C)
    (hs : StartAt C nd.start.pc) (hle : nd.start.pc ≤ D) : nx.start.pc ≤ D := by
  -- a node before `D` that goes on straight lands at most at `D`
  have straight : ∀ {o : Op}, C.getOp nd.start.pc = some o → (∀ l', o ≠ .halt l') →
      (∀ n, o = .next n → nd.start.pc + n.size ≤ D) ∧ nd.start.pc + 1 ≤ D := by
    intro o hop hno
    have hne : nd.start.pc ≠ D := fun e => by
      rw [e, hD] at hop; cases hop
    have hlt : nd.start.pc < C.size := by
      by_contra hge
      rw [getOp_of_size_le (by omega)] at hop
      cases hop; exact hno _ rfl
    have hk := startsAllAt_at hb hs hlt
    simp only [boundAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne,
      ne_eq] at hk
    obtain ⟨-, hk | ⟨⟨⟨hw, h6⟩, h7⟩, h8⟩⟩ := hk
    · omega
    refine ⟨fun n hn => ?_, by omega⟩
    subst hn
    rcases (getOp_spec C _ hlt).2.2.1 n hop with e | e | e | e
    · exact absurd e h6
    · exact absurd e h7
    · exact absurd e h8
    · omega
  rcases parentNext_step h with h' | ⟨c, q, h'⟩
  · rcases step_next_pc h' with ⟨n, hop, hpc⟩ | ⟨j, hop, hpc | hpc⟩
    · rw [hcode] at hop; rw [hpc]; exact (straight hop (fun _ e => by cases e)).1 n rfl
    · rw [hcode] at hop; rw [hpc]; exact (straight hop (fun _ e => by cases e)).2
    · rw [hcode] at hpc
      obtain ⟨hd, hjd⟩ := jumpable_spec hpc
      have hk := startsAllAt_at hb (startAt_of_jumpable hC hpc) hd
      simp only [boundAt, hjd, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_self_eq_false,
        Bool.false_eq_true, or_false] at hk
      exact hk.1
  · obtain ⟨x, hop, hpc⟩ := step_spawn_pc h'
    rw [hpc]
    rw [hcode] at hop
    exact (straight hop (fun _ e => by cases e)).2

/-- **Every node of a spine stays at or below the boundary**, from a node at an instruction start
at or below it. -/
theorem spine_bound {C : ByteArray} (hC : StartClosed C) {D : Nat}
    (hD : C.getOp D = none)
    (hb : startsAllAt (boundAt D) 0 (starts C.data.toList 0) C.data.toList = true) :
    ∀ (k : Nat) (nd : Frame.Run.Node), (Frame.Run.spine nd.run).length = k →
      nd.start.context.code = C → StartAt C nd.start.pc → nd.start.pc ≤ D →
      ∀ w ∈ Frame.Run.spine nd.run, w.start.pc ≤ D := by
  intro k
  induction k with
  | zero =>
    intro nd hk
    rcases hn : nd.parentNext with _ | nx
    · rw [spine_of_parentNext_none hn] at hk; cases hk
    · rw [spine_of_parentNext_some hn] at hk; cases hk
  | succ k ih =>
    intro nd hk hcode hs hle w hw
    rcases hn : nd.parentNext with _ | nx
    · rw [spine_of_parentNext_none hn, List.mem_singleton] at hw
      subst hw; exact hle
    · rw [spine_of_parentNext_some hn, List.mem_cons] at hw
      rw [spine_of_parentNext_some hn, List.length_cons] at hk
      rcases hw with rfl | hw
      · exact hle
      · exact ih nx (by omega) (by rw [(parentNext_context hn).1]; exact hcode)
          (parentNext_startAt hC hn hcode hs) (parentNext_bound hC hD hb hn hcode hs hle) w hw

/-! ## The V2.2 upgrader: the code facts -/

section V2_2

open Blanc.Lift.Usdc.UpgraderV2_2 (code codeTrie)

/-- The V2.2 upgrader's decoder through its byte trie. -/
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

/-- **The V2.2 upgrader's code is start-closed.** -/
theorem code_startClosed : StartClosed code := ⟨code_noStack, code_scan⟩

/-- The SSTORE's position. -/
def sstorePc : Nat := 0x2cc2

/-- The undefined byte `0xfe` (`INVALID`) that ends the runtime; the revert strings and metadata follow it. -/
def codeEnd : Nat := 0x2d27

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

/-- **The census**: at a node of a V2.2-upgrader frame's spine, no `DELEGATECALL`, no `CALLCODE`,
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
its `JUMPDEST` at `0x2c7d`). -/
def keyTable : List (Nat × Nat) :=
  [(0x2cc2, 0x2cc1), (0x2cc1, 0x2cc0), (0x2cc0, 0x2cbf), (0x2cbf, 0x2cbe), (0x2cbe, 0x2cbd),
   (0x2cbd, 0x2cbc), (0x2cbc, 0x2cbb), (0x2cbb, 0x2cba), (0x2cba, 0x2cb9), (0x2cb9, 0x2ca4),
   (0x2ca4, 0x2ca3), (0x2ca3, 0x2c82), (0x2c82, 0x2c81), (0x2c81, 0x2c80), (0x2c80, 0x2c7e)]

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

/-- **The `SSTORE`'s key is `0`**: at the node at `sstorePc` of a V2.2-upgrader frame's spine, the
key on top of the stack is the `PUSH1 0` at `0x2c7e`, carried by `DUP1` and three `SWAP`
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

/-- **`UpgraderKeeps` for the V2.2 upgrader.** -/
theorem upgraderV2_2_keeps : UpgraderKeeps code := by
  intro F hent hcode x hx
  obtain ⟨-, hs, hd, hcc⟩ := census hcode hent.pc hx
  refine ⟨fun h => ?_, hd, hcc⟩
  obtain ⟨rest, hst⟩ := sstore_key hcode hent.pc hx (hs h.1)
  rw [SStoreKey, hst, List.headD_cons]
  decide +kernel

end V2_2

end Blanc.V4.Usdc.UpgraderConduct
