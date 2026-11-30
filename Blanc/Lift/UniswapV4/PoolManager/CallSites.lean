import Blanc.Lift.SpinePred
import Blanc.Lift.UniswapV4.PoolManager.WalkCore
import Blanc.Lift.UniswapV4.PoolManager.UnknownSelectorQuiet
import Blanc.Uniswap.V4.RuleBookCalls

/-!
# The manager's five message sites, and the classification of the static and ether sites

Goal `blanc-uniswap-line-v1`, unit F6 (`RuleBook.CallFacts.classifies`), at frame level, for
**every** run of a manager frame (finished, reverted, halted or faulted):

* `managerFrame_spawn_site` (the **site census**): a node of a manager frame's spine that spawns a
  child is at one of five instruction starts: `0x234b`, `0x3222`, `0x3341`, `0x3f37` (`CALL`) or
  `0x3ae9` (`STATICCALL`). By a linear kernel check over the instruction starts (`code_msgSites`)
  and `frame_spine_startAt`; no abstract frame is needed.
* `managerFrame_static_site`: the `STATICCALL` child is static.
* `managerFrame_static_frame`: in a static manager frame every child is static.
* `managerFrame_payEther_site`: the child of the `CALL` at `0x3222` (`CurrencyLibrary.transfer`'s
  native branch) has empty calldata, so it is `Sent.payEther` to its target with its value. The
  seven nodes before it are read backwards (`spine_back`: the straight-line predecessor of a
  position no jump can reach is the unique instruction start before it, `code_predOk`), and their
  steps give the `CALL`'s stack: `PUSH0` and three `DUP1`s put the input offset and size to zero.
* `managerFrame_classified_off`: every child is classified or static, except a non-static
  frame's `CALL` at `0x3341` (ERC-20 `transfer`), `0x234b` (`unlockCallback`) or `0x3f37` (hook).

All on a fork without state gas (`call_spawn_message`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-! ### The census -/

/-- At an instruction start: a message-operation byte only at the five sites. -/
def msgSiteAt (p : Nat) (b : UInt8) : Bool :=
  !msgByte b || p == 0x234b || p == 0x3222 || p == 0x3341 || p == 0x3ae9 || p == 0x3f37

theorem code_msgSites :
    startsAllAt msgSiteAt 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

/-- The five message sites. -/
def MsgSite (p : Nat) : Prop :=
  p = 0x234b ∨ p = 0x3222 ∨ p = 0x3341 ∨ p = 0x3ae9 ∨ p = 0x3f37

/-- **The site census**: a spawning node of a manager frame is at one of the five sites. -/
theorem managerFrame_spawn_site {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hsp : nodeSpawn x = some sp) : MsgSite x.start.pc := by
  obtain ⟨hxc, hxs⟩ := frame_spine_startAt managerCode_startClosed hcode hpc x hx
  obtain ⟨m, hop⟩ := nodeSpawn_getOp hsp
  rw [hxc, ← code_eq_managerCode] at hop
  have hlt : x.start.pc < code.size := by
    by_contra hge
    rw [getOp_of_size_le (by omega)] at hop
    cases hop
  have hbyte := (getOp_spec code x.start.pc hlt).1 m hop
  have hxs' : StartAt code x.start.pc := by rw [code_eq_managerCode]; exact hxs
  have h := startsAllAt_at code_msgSites hxs' hlt
  have hmb : msgByte code[x.start.pc] = true := by simp only [msgByte, hbyte, Option.isSome_some]
  simp only [msgSiteAt, hmb, Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at h
  unfold MsgSite
  rcases h with (((h | h) | h) | h) | h <;> simp only [h, true_or, or_true]

/-! ### Operations at known positions -/

theorem getOp_managerCode {p : Nat} {n : NextOp} (h : nextAtD decT p n = true) :
    Blanc.V4.managerCode.getOp p = some (.next n) := by
  rw [← code_eq_managerCode]; exact op_next h

/-- The step a node of a manager frame took at a known non-jump operation. -/
theorem run_of_parentNext {y x : Frame.Run.Node} (hyx : y.parentNext = some x)
    (hc : y.start.context.code = Blanc.V4.managerCode) {n : NextOp}
    (hop : nextAtD decT y.start.pc n = true) :
    NextOp.Run y.start.context y.start.state n x.start.state := by
  have hop' : y.start.context.code.getOp y.start.pc = some (.next n) := by
    rw [hc]; exact getOp_managerCode hop
  exact (parentNext_nextOp hop' hyx).1.toNextOpRun

/-- The step a node took at the named bytecode position. -/
theorem run_of_parentNext_at {x y : Frame.Run.Node} {p : Nat}
    (next : x.parentNext = some y) (ctx : x.start.context.code = Blanc.V4.managerCode) (pc : x.start.pc = p)
    (op : NextOp) (checked : nextAtD decT p op = true) :
    NextOp.Run x.start.context x.start.state op y.start.state :=
  run_of_parentNext next ctx (by rw [pc]; exact checked)

/-! ### Reading backwards -/

/-- Straight-line predecessors used here: each position, and the instruction start before it. -/
def predTable : List (Nat × Nat) :=
  [(0x3222, 0x3221), (0x3221, 0x3220), (0x3220, 0x321f), (0x321f, 0x321e), (0x321e, 0x321d),
   (0x321d, 0x321c), (0x321c, 0x321b)]

/-- At an instruction start: if its successor position is in the table `tbl`, the start is the
tabled one. -/
def predOkT (tbl : List (Nat × Nat)) (p : Nat) (b : UInt8) : Bool :=
  ((tbl.lookup (p + 1 + pushWidth b)).map (· == p)).getD true

/-- `predOkT` for `predTable`. -/
abbrev predOk : Nat → UInt8 → Bool := predOkT predTable

theorem code_predOk :
    startsAllAt predOk 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

/-- **One node back**, for a table checked over the code: a spine node at a tabled position no
jump can reach follows the node at the tabled instruction start before it. -/
theorem spine_backT {tbl : List (Nat × Nat)}
    (htbl : startsAllAt (predOkT tbl) 0 (starts code.data.toList 0) code.data.toList = true)
    {F x : Frame.Run.Node} (hcode : F.start.context.code = Blanc.V4.managerCode)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) {q p0 : Nat} (hq : x.start.pc = q)
    (hq0 : q ≠ 0) (hb : tbl.lookup q = some p0 ∧ jumpable code q = false) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = p0 ∧
      y.start.context.code = Blanc.V4.managerCode := by
  obtain ⟨ht, hj⟩ := hb
  have hne : x ≠ F := fun h => hq0 (by rw [← hq, h, hpc])
  obtain ⟨y, hy, hyx⟩ := spine_pred_node hx hne
  obtain ⟨hyc, hys⟩ := frame_spine_startAt managerCode_startClosed hcode hpc y hy
  have hall : startsAllAt (predOkT tbl) 0 (starts Blanc.V4.managerCode.data.toList 0)
      Blanc.V4.managerCode.data.toList = true := by
    rw [← code_eq_managerCode]
    exact htbl
  obtain ⟨b, hpcx, hok⟩ := parentNext_startsAllAt managerCode_startClosed hall hyx hyc hys
    (by rw [hq, ← code_eq_managerCode]; exact hj)
  unfold predOkT at hok
  rw [← hpcx, hq, ht, Option.map_some, Option.getD_some, beq_iff_eq] at hok
  exact ⟨y, hy, hyx, hok.symm, hyc⟩

/-- **One node back**: a spine node at a tabled position no jump can reach follows the node at the
tabled instruction start before it. -/
theorem spine_back {F x : Frame.Run.Node} (hcode : F.start.context.code = Blanc.V4.managerCode)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) {q p0 : Nat} (hq : x.start.pc = q)
    (hq0 : q ≠ 0) (hb : predTable.lookup q = some p0 ∧ jumpable code q = false) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = p0 ∧
      y.start.context.code = Blanc.V4.managerCode :=
  spine_backT code_predOk hcode hpc hx hq hq0 hb

/-- The tabled positions: their predecessors, and no jump reaches them. -/
theorem back_3222 : predTable.lookup 0x3222 = some 0x3221 ∧ jumpable code 0x3222 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem back_3221 : predTable.lookup 0x3221 = some 0x3220 ∧ jumpable code 0x3221 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem back_3220 : predTable.lookup 0x3220 = some 0x321f ∧ jumpable code 0x3220 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem back_321f : predTable.lookup 0x321f = some 0x321e ∧ jumpable code 0x321f = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem back_321e : predTable.lookup 0x321e = some 0x321d ∧ jumpable code 0x321e = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem back_321d : predTable.lookup 0x321d = some 0x321c ∧ jumpable code 0x321d = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem back_321c : predTable.lookup 0x321c = some 0x321b ∧ jumpable code 0x321c = false :=
  ⟨by decide +kernel, by decide +kernel⟩

/-! ### The sites -/

theorem op_3ae9 : Blanc.V4.managerCode.getOp 0x3ae9 = some (.next (.message .staticcall)) :=
  getOp_managerCode (by decide +kernel)

theorem op_3222 : Blanc.V4.managerCode.getOp 0x3222 = some (.next (.message .call)) :=
  getOp_managerCode (by decide +kernel)

theorem op_3341 : Blanc.V4.managerCode.getOp 0x3341 = some (.next (.message .call)) :=
  getOp_managerCode (by decide +kernel)

theorem op_234b : Blanc.V4.managerCode.getOp 0x234b = some (.next (.message .call)) :=
  getOp_managerCode (by decide +kernel)

theorem op_3f37 : Blanc.V4.managerCode.getOp 0x3f37 = some (.next (.message .call)) :=
  getOp_managerCode (by decide +kernel)

/-- The observed opcode at a `CALL` site of the manager. -/
theorem sentOpcode_call {v : Frame.Run.Visit} (hc : v.node.start.context.code = Blanc.V4.managerCode)
    (hp : v.node.start.pc = 0x3222 ∨ v.node.start.pc = 0x3341 ∨ v.node.start.pc = 0x234b ∨
      v.node.start.pc = 0x3f37) : Blanc.V4.sentOpcode v = 0xf1 := by
  unfold Blanc.V4.sentOpcode
  rw [hc, ← code_eq_managerCode]
  rcases hp with h | h | h | h <;> rw [h] <;> decide +kernel

/-- A spawning node of a manager frame at a `CALL` site, its message from its stack and memory. -/
theorem call_site_message {x : Frame.Run.Node} {sp : Spawn}
    (hop : x.start.context.code.getOp x.start.pc = some (.next (.message .call)))
    (hn : x.start.context.block.rules.stateGas = none) (hsp : nodeSpawn x = some sp) :
    ∃ gas target value ii size oi os rest,
      x.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest ∧
      sp.child.message.kind = .call ∧ sp.child.message.target = some target.toAddress ∧
      sp.child.message.context.recipient = target.toAddress ∧
      sp.child.message.context.caller = x.start.context.recipient ∧
      sp.child.message.context.value = value ∧
      sp.child.message.context.isStatic = x.start.context.isStatic ∧
      sp.child.message.context.calldata = (x.start.state.memory.read ii.toNat size.toNat).1 := by
  obtain ⟨pending, hm⟩ := message_spawn_of_nodeSpawn hop hsp
  obtain ⟨g, t, v, i, z, o, os, rest, hs⟩ := call_spawn_stack hn hm
  exact ⟨g, t, v, i, z, o, os, rest, hs, call_spawn_message hs hn hm⟩

/-- **The `STATICCALL` child is static.** -/
theorem managerFrame_static_site {x : Frame.Run.Node} {sp : Spawn}
    (hc : x.start.context.code = Blanc.V4.managerCode) (hp : x.start.pc = 0x3ae9)
    (hn : x.start.context.block.rules.stateGas = none) (hsp : nodeSpawn x = some sp) :
    sp.child.message.context.isStatic = true := by
  have hop : x.start.context.code.getOp x.start.pc = some (.next (.message .staticcall)) := by
    rw [hc, hp]; exact op_3ae9
  obtain ⟨pending, hm⟩ := message_spawn_of_nodeSpawn hop hsp
  obtain ⟨g, t, i, z, o, os, rest, hs⟩ := staticcall_spawn_stack hn hm
  exact staticcall_spawn_static hs hn hm

/-- **The ether site** (`0x3222`): the input of the `CALL` is empty. -/
theorem managerFrame_payEther_input {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hp : x.start.pc = 0x3222)
    (hn : x.start.context.block.rules.stateGas = none) (hsp : nodeSpawn x = some sp) :
    sp.child.message.context.calldata = [] ∧ sp.child.message.kind = .call ∧
      sp.child.message.target = some sp.child.message.context.recipient ∧
      sp.child.message.context.caller = x.start.context.recipient := by
  obtain ⟨y1, hy1, h1, p1, c1⟩ := spine_back hcode hpc hx hp (by decide) back_3222
  obtain ⟨y2, hy2, h2, p2, c2⟩ := spine_back hcode hpc hy1 p1 (by decide) back_3221
  obtain ⟨y3, hy3, h3, p3, c3⟩ := spine_back hcode hpc hy2 p2 (by decide) back_3220
  obtain ⟨y4, hy4, h4, p4, c4⟩ := spine_back hcode hpc hy3 p3 (by decide) back_321f
  obtain ⟨y5, hy5, h5, p5, c5⟩ := spine_back hcode hpc hy4 p4 (by decide) back_321e
  obtain ⟨y6, hy6, h6, p6, c6⟩ := spine_back hcode hpc hy5 p5 (by decide) back_321d
  obtain ⟨y7, -, h7, p7, c7⟩ := spine_back hcode hpc hy6 p6 (by decide) back_321c
  -- forwards: `PUSH0`, `DUP1` ×3, `SWAP4`, `DUP6`, `GAS`
  have r7 := run_of_parentNext h7 c7 (n := .push [] (by decide)) (by rw [p7]; decide +kernel)
  have s6 := (step_push r7).1
  have r6 := run_of_parentNext h6 c6 (n := .plain (.dup 0)) (by rw [p6]; decide +kernel)
  have s5 := (step_dup (by rw [s6]; rfl) r6).1
  rw [s6] at s5
  have r5 := run_of_parentNext h5 c5 (n := .plain (.dup 0)) (by rw [p5]; decide +kernel)
  have s4 := (step_dup (by rw [s5]; rfl) r5).1
  rw [s5] at s4
  have r4 := run_of_parentNext h4 c4 (n := .plain (.dup 0)) (by rw [p4]; decide +kernel)
  have s3 := (step_dup (by rw [s4]; rfl) r4).1
  rw [s4] at s3
  have r3 := run_of_parentNext h3 c3 (n := .plain (.swap 3)) (by rw [p3]; decide +kernel)
  obtain ⟨a, as, w, has, haw⟩ := swap_run_words r3
  rw [s3] at has
  obtain ⟨rfl, rfl⟩ := List.cons.inj has
  have s2 := (step_swap s3 haw r3).1
  have r2 := run_of_parentNext h2 c2 (n := .plain (.dup 5)) (by rw [p2]; decide +kernel)
  obtain ⟨d, hd⟩ := dup_run_word r2
  have s1 := (step_dup hd r2).1
  rw [s2] at s1
  have r1 := run_of_parentNext h1 c1 (n := .plain .gas) (by rw [p1]; decide +kernel)
  have s0 := (step_gas r1).1
  rw [s1] at s0
  have hop : x.start.context.code.getOp x.start.pc = some (.next (.message .call)) := by
    rw [(parentNext_context h1).1, c1, hp]; exact op_3222
  obtain ⟨g, t, v, i, z, o, os, rest, hs, hk, htg, hrc, hcal, -, -, hcd⟩ :=
    call_site_message hop hn hsp
  rw [s0] at hs
  rw [show ((3 : Fin 16) : Nat) = 3 from rfl] at hs
  simp only [List.set, List.cons.injEq] at hs
  have hz := hs.2.2.2.2.1
  refine ⟨?_, hk, by rw [htg, hrc], hcal⟩
  rw [hcd, ← hz]
  exact List.eq_nil_of_length_eq_zero (by rw [Memory.read_length]; rfl)

/-! ### The classification -/

/-- **Every child of a manager frame is classified or static**, in every run, except a
non-static frame's `CALL` at `0x3341` (ERC-20 `transfer`), `0x234b` (`unlockCallback`) or
`0x3f37` (a hook callback): the `STATICCALL` child is static, the ether site's child is
`Sent.payEther` to its target with its value, and in a static frame every child is static. -/
theorem managerFrame_classified_off {F : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hn : F.start.context.block.rules.stateGas = none)
    (hrec : F.start.context.recipient = Blanc.V4.manager) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ (v : Frame.Run.Visit) (sp : Spawn), v.node = x →
      spawnOf v = some sp →
      (∃ role : Blanc.V4.Sent, role.Matches v sp) ∨ sp.child.message.context.isStatic = true ∨
        (F.start.context.isStatic = false ∧
          (x.start.pc = 0x3341 ∨ x.start.pc = 0x234b ∨ x.start.pc = 0x3f37)) := by
  intro x hx v sp hv hsp
  subst hv
  have hns : nodeSpawn v.node = some sp := hsp
  have hctx : v.node.start.context = F.start.context := spine_context_of_mem hx
  have hxc : v.node.start.context.code = Blanc.V4.managerCode := by rw [hctx]; exact hcode
  have hxn : v.node.start.context.block.rules.stateGas = none := by rw [hctx]; exact hn
  have hcallOp : ∀ p, v.node.start.pc = p → Blanc.V4.managerCode.getOp p = some (.next (.message .call)) →
      v.node.start.context.code.getOp v.node.start.pc = some (.next (.message .call)) := by
    intro p hp hop; rw [hxc, hp]; exact hop
  rcases managerFrame_spawn_site hcode hpc hx hns with hp | hp | hp | hp | hp
  · -- `unlockCallback`
    cases hs : F.start.context.isStatic
    · exact .inr (.inr ⟨rfl, .inr (.inl hp)⟩)
    · obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, hst, -⟩ :=
        call_site_message (hcallOp _ hp op_234b) hxn hns
      exact .inr (.inl (by rw [hst, hctx, hs]))
  · -- ether
    obtain ⟨hcd, hk, htg, hcal⟩ := managerFrame_payEther_input hcode hpc hx hp hxn hns
    refine .inl ⟨.payEther sp.child.message.context.recipient sp.child.message.context.value,
      by rw [hctx]; exact hrec, by rw [hcal, hctx]; exact hrec, hk,
      sentOpcode_call hxc (.inl hp), ⟨htg, rfl⟩, rfl, hcd⟩
  · -- ERC-20 `transfer`
    cases hs : F.start.context.isStatic
    · exact .inr (.inr ⟨rfl, .inl hp⟩)
    · obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, hst, -⟩ :=
        call_site_message (hcallOp _ hp op_3341) hxn hns
      exact .inr (.inl (by rw [hst, hctx, hs]))
  · -- `STATICCALL`
    exact .inr (.inl (managerFrame_static_site hxc hp hxn hns))
  · -- hook
    cases hs : F.start.context.isStatic
    · exact .inr (.inr ⟨rfl, .inr (.inr hp)⟩)
    · obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, hst, -⟩ :=
        call_site_message (hcallOp _ hp op_3f37) hxn hns
      exact .inr (.inl (by rw [hst, hctx, hs]))

end Blanc.Lift.UniswapV4.PoolManager
