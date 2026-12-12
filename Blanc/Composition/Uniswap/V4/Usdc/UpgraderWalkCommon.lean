import Blanc.Composition.Uniswap.V4.Usdc.ProxyWalk
import Blanc.Composition.Uniswap.V4.Usdc.ProxyWindows
import Blanc.Lift.SpinePredTable
import Blanc.Lift.DecoderOps

/-! # The upgraders' common walk: `UpgraderKeeps` from a census and a key read back

The three historical USDC upgraders (V2, V2.1, V2.2; Circle's `AbstractV2Upgrader`, solc 0.6.12)
run one instruction sequence at different positions. This module holds the argument once, for any
code and its trie decoder; each upgrader supplies its kernel-checked code facts.

* `spine_bound` (contract-neutral): a frame of start-closed code whose bytes past an undecodable
  position `D` hold no `JUMPDEST` at an instruction start, and whose instructions before `D` end at
  or before it, never runs past `D`.
* `Walk.census`: at a node of the spine of a frame entered at pc `0`, no `DELEGATECALL`, no
  `CALLCODE`, and an `SSTORE` only at the one position the census `Walk.keepAt` names, up to the
  `0xfe` that ends the runtime.
* `Walk.sstore_key`: along the fifteen straight-line instructions `Walk.KeyPath` names (`PUSH1 0;
  DUP1; SLOAD; PUSH32; AND; PUSH20; SWAP3; SWAP1; SWAP3; AND; SWAP2; SWAP1; SWAP2; OR; SWAP1`,
  `Ownable._setOwner`'s body), the `SSTORE`'s key is `0`.
* `Walk.keeps`: `ProxyWindows.UpgraderKeeps` from the two.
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

/-! ## The census and the key, for any upgrader code -/

namespace Walk

/-- At an instruction start up to `codeEnd`: no `DELEGATECALL`, no `CALLCODE`, and an `SSTORE`
only at `sstorePc`, read through the decoder `dec`. -/
def keepAt (dec : Nat → Option Op) (codeEnd sstorePc : Nat) (p : Nat) (_ : UInt8) : Bool :=
  decide (codeEnd < p) ||
  match dec p with
  | some (.next (.message .delegatecall)) => false
  | some (.next (.message .callcode)) => false
  | some (.next (.plain .sstore)) => p == sstorePc
  | _ => true

/-- **The census**: at a node of the spine of a frame of `C` entered at pc `0`, no `DELEGATECALL`,
no `CALLCODE`, and an `SSTORE` only at `sstorePc`. -/
theorem census {C : ByteArray} {dec : Nat → Option Op} (hdec : ∀ pc, dec pc = C.getOp pc)
    (hC : StartClosed C) {codeEnd sstorePc : Nat} (hend : C.getOp codeEnd = none)
    (hbound : startsAllAt (boundAt codeEnd) 0 (starts C.data.toList 0) C.data.toList = true)
    (hkeep : startsAllAt (keepAt dec codeEnd sstorePc) 0 (starts C.data.toList 0)
      C.data.toList = true)
    {F x : Frame.Run.Node} (hcode : F.start.context.code = C) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) :
    x.start.context.code = C ∧
      (opOf x = some (.next (.plain .sstore)) → x.start.pc = sstorePc) ∧
      opOf x ≠ some (.next (.message .delegatecall)) ∧ opOf x ≠ some (.next (.message .callcode)) := by
  obtain ⟨hxc, hxs⟩ := frame_spine_startAt hC hcode hpc x hx
  have hle : x.start.pc ≤ codeEnd :=
    spine_bound hC hend hbound _ F rfl hcode (hpc ▸ startAt_zero _) (hpc ▸ Nat.zero_le _) x hx
  have hk : x.start.pc < C.size → keepAt dec codeEnd sstorePc x.start.pc C[x.start.pc]! = true :=
    fun hlt => by
      have := startsAllAt_at hkeep hxs hlt
      simpa only [getElem!_pos C x.start.pc hlt] using this
  refine ⟨hxc, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
  · rw [opOf, hxc] at h
    have hlt : x.start.pc < C.size := by
      by_contra hge
      rw [getOp_of_size_le (by omega)] at h
      cases h
    have hk' := hk hlt
    simp only [keepAt, hdec, h, beq_iff_eq, show ¬ codeEnd < x.start.pc by omega,
      decide_false, Bool.false_or] at hk'
    first | exact hk' | cases hk'

/-- The step a node of `C` took, at a position whose operation the decoder names. -/
theorem run_of {C : ByteArray} {dec : Nat → Option Op} (hdec : ∀ pc, dec pc = C.getOp pc)
    {y x : Frame.Run.Node} (hyx : y.parentNext = some x)
    (hc : y.start.context.code = C) {p : Nat} (hp : y.start.pc = p) {n : NextOp}
    (hop : nextAtD dec p n = true) : NextOp.Run y.start.context y.start.state n x.start.state := by
  have hop' : y.start.context.code.getOp y.start.pc = some (.next n) := by
    rw [hc, hp]; exact getOp_of_nextAtD hdec hop
  exact (parentNext_nextOp hop' hyx).1.toNextOpRun

/-- One link of the read back: `q` is no entry, no jump target, and its table predecessor is `p`. -/
abbrev Link (C : ByteArray) (tbl : List (Nat × Nat)) (q p : Nat) : Prop :=
  q ≠ 0 ∧ tbl.lookup q = some p ∧ jumpable C q = false

/-- The links of the key's read back, from the `SSTORE` at `p15` to the `PUSH1 0` at `p0`: each
position after the first is a `Link` to the one before. -/
def KeyLinks (C : ByteArray) (tbl : List (Nat × Nat))
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Nat) : Prop :=
  Link C tbl p15 p14 ∧ Link C tbl p14 p13 ∧ Link C tbl p13 p12 ∧ Link C tbl p12 p11 ∧
  Link C tbl p11 p10 ∧ Link C tbl p10 p9 ∧ Link C tbl p9 p8 ∧ Link C tbl p8 p7 ∧
  Link C tbl p7 p6 ∧ Link C tbl p6 p5 ∧ Link C tbl p5 p4 ∧ Link C tbl p4 p3 ∧
  Link C tbl p3 p2 ∧ Link C tbl p2 p1 ∧ Link C tbl p1 p0

instance decKeyLinks (C : ByteArray) (tbl : List (Nat × Nat))
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Nat) :
    Decidable (KeyLinks C tbl p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The fifteen instructions before the `SSTORE`, at `p0` to `p14`: `PUSH1 0; DUP1; SLOAD; PUSH32
(12 bytes 0xff, 20 bytes 0); AND; PUSH20 (20 bytes 0xff); SWAP3; SWAP1; SWAP3; AND; SWAP2; SWAP1;
SWAP2; OR; SWAP1`. -/
def KeyOps (dec : Nat → Option Op)
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Nat) : Prop :=
  nextAtD dec p0 (.push [0x00] (by decide)) = true ∧
  nextAtD dec p1 (.plain (.dup 0)) = true ∧
  nextAtD dec p2 (.plain .sload) = true ∧
  nextAtD dec p3 (.push [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00] (by decide)) = true ∧
  nextAtD dec p4 (.plain .and) = true ∧
  nextAtD dec p5 (.push [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)) = true ∧
  nextAtD dec p6 (.plain (.swap 2)) = true ∧
  nextAtD dec p7 (.plain (.swap 0)) = true ∧
  nextAtD dec p8 (.plain (.swap 2)) = true ∧
  nextAtD dec p9 (.plain .and) = true ∧
  nextAtD dec p10 (.plain (.swap 1)) = true ∧
  nextAtD dec p11 (.plain (.swap 0)) = true ∧
  nextAtD dec p12 (.plain (.swap 1)) = true ∧
  nextAtD dec p13 (.plain .or) = true ∧
  nextAtD dec p14 (.plain (.swap 0)) = true

instance decKeyOps (dec : Nat → Option Op) (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Nat) :
    Decidable (KeyOps dec p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- The key's straight-line read, from the `PUSH1 0` at `p0` to the `SSTORE` at `p15`. -/
abbrev KeyPath (dec : Nat → Option Op) (C : ByteArray) (tbl : List (Nat × Nat))
    (p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Nat) : Prop :=
  KeyLinks C tbl p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 ∧
    KeyOps dec p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14

/-- One node back along a `Link`. -/
theorem back {C : ByteArray} (hC : StartClosed C) {tbl : List (Nat × Nat)}
    (htbl : startsAllAt (tablePredecessorAt tbl) 0 (starts C.data.toList 0) C.data.toList = true)
    {F x : Frame.Run.Node} (hcode : F.start.context.code = C) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) {q p : Nat} (hq : x.start.pc = q) (hl : Link C tbl q p) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = p ∧
      y.start.context.code = C :=
  spine_predecessor_of_table hC htbl hcode hpc hx hq hl.1 hl.2.1 hl.2.2

theorem zero_word : Bytes.toU256 [0x00] = (0 : Nat).toU256 := by decide +kernel

/-- **The `SSTORE`'s key is `0`**: at the node at `p15` of the spine of a frame of `C` entered at
pc `0`, the key on top of the stack is the `PUSH1 0` at `p0`, carried by `DUP1` and three `SWAP`
rounds. -/
theorem sstore_key {C : ByteArray} {dec : Nat → Option Op} (hdec : ∀ pc, dec pc = C.getOp pc)
    (hC : StartClosed C) {tbl : List (Nat × Nat)}
    (htbl : startsAllAt (tablePredecessorAt tbl) 0 (starts C.data.toList 0) C.data.toList = true)
    {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 : Nat}
    (hk : KeyPath dec C tbl p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15)
    {F x : Frame.Run.Node} (hcode : F.start.context.code = C) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = p15) :
    ∃ rest, x.start.state.stack = (0 : Nat).toU256 :: rest := by
  obtain ⟨⟨l15, l14, l13, l12, l11, l10, l9, l8, l7, l6, l5, l4, l3, l2, l1⟩,
    o0, o1, o2, o3, o4, o5, o6, o7, o8, o9, o10, o11, o12, o13, o14⟩ := hk
  obtain ⟨y14, s14, e14, p14, c14⟩ := back hC htbl hcode hpc hx hxp l15
  obtain ⟨y13, s13, e13, p13, c13⟩ := back hC htbl hcode hpc s14 p14 l14
  obtain ⟨y12, s12, e12, p12, c12⟩ := back hC htbl hcode hpc s13 p13 l13
  obtain ⟨y11, s11, e11, p11, c11⟩ := back hC htbl hcode hpc s12 p12 l12
  obtain ⟨y10, s10, e10, p10, c10⟩ := back hC htbl hcode hpc s11 p11 l11
  obtain ⟨y9, s9, e9, p9, c9⟩ := back hC htbl hcode hpc s10 p10 l10
  obtain ⟨y8, s8, e8, p8, c8⟩ := back hC htbl hcode hpc s9 p9 l9
  obtain ⟨y7, s7, e7, p7, c7⟩ := back hC htbl hcode hpc s8 p8 l8
  obtain ⟨y6, s6, e6, p6, c6⟩ := back hC htbl hcode hpc s7 p7 l7
  obtain ⟨y5, s5, e5, p5, c5⟩ := back hC htbl hcode hpc s6 p6 l6
  obtain ⟨y4, s4, e4, p4, c4⟩ := back hC htbl hcode hpc s5 p5 l5
  obtain ⟨y3, s3, e3, p3, c3⟩ := back hC htbl hcode hpc s4 p4 l4
  obtain ⟨y2, s2, e2, p2, c2⟩ := back hC htbl hcode hpc s3 p3 l3
  obtain ⟨y1, s1, e1, p1, c1⟩ := back hC htbl hcode hpc s2 p2 l2
  obtain ⟨y0, -, e0, p0, c0⟩ := back hC htbl hcode hpc s1 p1 l1
  generalize hR : y0.start.state.stack = R
  have h1 : y1.start.state.stack = Bytes.toU256 [0x00] :: R := by
    rw [(step_push (run_of hdec e0 c0 p0 o0)).1, hR]
  have h2 : y2.start.state.stack = Bytes.toU256 [0x00] :: Bytes.toU256 [0x00] :: R := by
    rw [(step_dup (by rw [h1]; rfl) (run_of hdec e1 c1 p1 o1)).1, h1]
  obtain ⟨h3, -⟩ := step_sload h2 (run_of hdec e2 c2 p2 o2)
  generalize (Jaune.State.get y2.start.state.world.state y2.start.context.recipient).storage.get
    (Bytes.toU256 [0x00]) = v at h3
  have h4 := (step_push (run_of hdec e3 c3 p3 o3)).1
  rw [h3] at h4
  obtain ⟨h5, -⟩ := step_binary rfl h4 (run_of hdec e4 c4 p4 o4)
  have h6 := (step_push (run_of hdec e5 c5 p5 o5)).1
  rw [h5] at h6
  have r6 := run_of hdec e6 c6 p6 o6
  rcases R with _ | ⟨a', R⟩
  · obtain ⟨t6, xs6, a, hw6, ha⟩ := swap_run_words r6
    rw [h6] at hw6
    simp only [List.cons.injEq] at hw6
    rw [← hw6.2] at ha
    cases ha
  obtain ⟨h7, -⟩ := step_swap (y := a') h6 rfl r6
  stk_norm
  obtain ⟨h8, -⟩ := step_swap h7 rfl (run_of hdec e7 c7 p7 o7)
  stk_norm
  obtain ⟨h9, -⟩ := step_swap h8 rfl (run_of hdec e8 c8 p8 o8)
  stk_norm
  obtain ⟨h10, -⟩ := step_binary rfl h9 (run_of hdec e9 c9 p9 o9)
  obtain ⟨h11, -⟩ := step_swap h10 rfl (run_of hdec e10 c10 p10 o10)
  stk_norm
  obtain ⟨h12, -⟩ := step_swap h11 rfl (run_of hdec e11 c11 p11 o11)
  stk_norm
  obtain ⟨h13, -⟩ := step_swap h12 rfl (run_of hdec e12 c12 p12 o12)
  stk_norm
  obtain ⟨h14, -⟩ := step_binary rfl h13 (run_of hdec e13 c13 p13 o13)
  obtain ⟨h15, -⟩ := step_swap h14 rfl (run_of hdec e14 c14 p14 o14)
  stk_norm
  exact ⟨_, by rw [h15, zero_word]⟩

/-- **`UpgraderKeeps` for an upgrader's code**, from its census and its key's read back. -/
theorem keeps {C : ByteArray} {dec : Nat → Option Op} (hdec : ∀ pc, dec pc = C.getOp pc)
    (hC : StartClosed C) {codeEnd sstorePc : Nat} (hend : C.getOp codeEnd = none)
    (hbound : startsAllAt (boundAt codeEnd) 0 (starts C.data.toList 0) C.data.toList = true)
    (hkeep : startsAllAt (keepAt dec codeEnd sstorePc) 0 (starts C.data.toList 0)
      C.data.toList = true)
    {tbl : List (Nat × Nat)}
    (htbl : startsAllAt (tablePredecessorAt tbl) 0 (starts C.data.toList 0) C.data.toList = true)
    {p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 : Nat}
    (hk : KeyPath dec C tbl p0 p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 sstorePc) :
    UpgraderKeeps C := by
  intro F hent hcode x hx
  obtain ⟨-, hs, hd, hcc⟩ := census hdec hC hend hbound hkeep hcode hent.pc hx
  refine ⟨fun h => ?_, hd, hcc⟩
  obtain ⟨rest, hst⟩ := sstore_key hdec hC htbl hk hcode hent.pc hx (hs h.1)
  rw [SStoreKey, hst, List.headD_cons]
  decide +kernel

end Walk

end Blanc.V4.Usdc.UpgraderConduct
