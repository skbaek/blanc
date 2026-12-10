import Blanc.Lift.DecoderOps
import Blanc.Lift.SpinePrefix
import Blanc.Lift.SpinePred
import Blanc.Lift.StepFacts
import Blanc.Lift.UniswapV4.PositionManager.Check

/-!
# The position manager's twenty-nine message sites, and the `modifyLiquidities` frame's one

Goal `blanc-uniswap-line-v1`, the (b2) spike for the withdrawal run's exhaustiveness.

* `code_msgSites` (the **inventory**): at an instruction start of the deployed position manager's
  code, a message-operation byte (`CALL`, `CALLCODE`, `DELEGATECALL`, `STATICCALL`, `CREATE`,
  `CREATE2`) occurs only at the twenty-nine positions of `sites`, by a linear kernel check over
  the instruction starts. `posmFrame_spawn_site`: so a spawning node of a frame of this code
  entered at pc `0` is at one of them, in every run.
* `modifyLiquidities_calls_at_unlock` (the **dispatch-arm argument**): a frame of this code
  entered at pc `0` with an empty stack whose selector word is `modifyLiquidities`'
  (`0xdd46508f`) runs a message operation only at `0x21ba` (the `unlock` call), in every run:
  finished, reverted, halted or faulted. The prologue and the selector's read are walked node by
  node (`walk_next`, `walk_jump`); from the node after the selector's `SHR`, with the selector a
  known constant, `prefix_scan` follows the decided dispatch into the arm and its thirteen
  entries (`armK`), whose scans are checked by kernel evaluation. The short-calldata side is
  scanned too (`shortK`: no message operation). No visited path is used.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.CallSites

open Jaune Blanc.Lift Blanc.Chain

/-! ### The inventory -/

/-- The twenty-nine message sites of the deployed code (no `CREATE`, `CREATE2` or `CALLCODE`;
one `DELEGATECALL`, at `0x1be1`). -/
def sites : List Nat :=
  [0x4cf, 0x133c, 0x1be1, 0x1e7c, 0x1fcd, 0x21ba, 0x297a, 0x2c77, 0x2dc6, 0x2f3d, 0x2ffc,
   0x326a, 0x3361, 0x3c22, 0x3ca2, 0x3dba, 0x3f51, 0x4059, 0x40a6, 0x410b, 0x433d, 0x4c35,
   0x4d26, 0x4d54, 0x4dad, 0x4e96, 0x4f9d, 0x52ae, 0x5791]

/-- At an instruction start: a message-operation byte only at a listed site. -/
def msgSiteAt (p : Nat) (b : UInt8) : Bool := !msgByte b || sites.contains p

theorem code_msgSites :
    startsAllAt msgSiteAt 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

theorem code_noStack :
    startsAll (fun b _ => b != 0xE6 && b != 0xE7 && b != 0xE8) (starts code.data.toList 0)
      code.data.toList = true := by decide +kernel

theorem code_scan : opStarts code = starts code.data.toList 0 := by decide +kernel

/-- The position manager's code is start-closed. -/
theorem code_startClosed : StartClosed code := ⟨code_noStack, code_scan⟩

/-- Every spine node decoding a message operation is at a listed site, including a node
where the operation faults before it can spawn a child. -/
theorem posmFrame_message_site {F x : Frame.Run.Node} {m : MessageOp}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run)
    (hop : x.start.context.code.getOp x.start.pc = some (.next (.message m))) :
    x.start.pc ∈ sites := by
  obtain ⟨hxc, hxs⟩ := frame_spine_startAt code_startClosed hcode hpc x hx
  rw [hxc] at hop
  have hlt : x.start.pc < code.size := by
    by_contra hge
    rw [getOp_of_size_le (by omega)] at hop
    cases hop
  have hbyte := (getOp_spec code x.start.pc hlt).1 m hop
  have h := startsAllAt_at code_msgSites hxs hlt
  have hmb : msgByte code[x.start.pc] = true := by simp only [msgByte, hbyte, Option.isSome_some]
  simp only [msgSiteAt, hmb, Bool.not_true, Bool.false_or, List.contains_iff_mem] at h
  exact h

/-- **The site census**: a spawning node of a frame of the position manager's code entered at
pc `0` is at one of the twenty-nine sites, in every run. -/
theorem posmFrame_spawn_site {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hsp : nodeSpawn x = some sp) : x.start.pc ∈ sites := by
  obtain ⟨_, hop⟩ := nodeSpawn_getOp hsp
  exact posmFrame_message_site hcode hpc hx hop

/-! ### The decoder through the trie -/

def decT : Nat → Option Op := getOpT 15 codeTrie.bytes

theorem decT_apply (pc : Nat) : decT pc = code.getOp pc := getOpT_eq codeTrie pc

theorem op_next {pc : Nat} {n : NextOp} (h : nextAtD decT pc n = true) :
    code.getOp pc = some (.next n) :=
  getOp_of_nextAtD decT_apply h

theorem op_jump {pc : Nat} {j : JumpOp} (h : jumpAtD decT pc j = true) :
    code.getOp pc = some (.jump j) :=
  getOp_of_jumpAtD decT_apply h

/-! ### The `modifyLiquidities` arm -/

/-- A message operation at `p` only if `p` is `0x21ba`. -/
def unlockOnlyAt (dec : Nat → Option Op) (p : Nat) : Bool :=
  match dec p with
  | some (.next (.message _)) => p == 0x21ba
  | _ => true

abbrev UnlockOnlyT (p : Nat) : Prop := unlockOnlyAt decT p = true

/-- `modifyLiquidities(bytes,uint256)`'s selector. -/
def modifyLiquiditiesSel : U256 := Bytes.toU256 [0xdd, 0x46, 0x50, 0x8f]

/-- The dispatch after the selector's `SHR` (`t_0022_c0` past its first five nodes). -/
def tail28 : SFunc :=
  match t_0022_c0 with
  | .dest (.next _ (.next _ (.next _ (.next _ f)))) => f
  | f => f

/-- The frame there: the selector, a known constant. -/
def frame28 : List AVal := [.const modifyLiquiditiesSel]

/-- The entries the decided dispatch enters, closed: the arm (`367`) and what it reaches. -/
def armK : List Nat := [6, 25, 108, 116, 118, 135, 157, 166, 191, 192, 199, 241, 367]

theorem check28 : checkNode code cert.entries 0 0x28 frame28 tail28 = true :=
  checkNode_of_fast codeTrie (by decide +kernel)

theorem scan28 :
    scanInB (fun p _ => unlockOnlyAt decT p) armK (treeScan cert.entries 0x28 frame28 tail28) = true := by
  decide +kernel

theorem armK_closed : scanClosedB cert (fun p _ => unlockOnlyAt decT p) armK = true := by
  decide +kernel

/-- The short-calldata side (`0x0e`: the revert, or the empty-calldata `receive`). -/
def shortK : List Nat := [1, 27, 112]

theorem check0e : checkNode code cert.entries 0 0x0e [] t_000e_c1 = true :=
  checkNode_of_fast codeTrie (by decide +kernel)

theorem scan0e :
    scanInB (fun p _ => unlockOnlyAt decT p) shortK (treeScan cert.entries 0x0e [] t_000e_c1) = true := by
  decide +kernel

theorem shortK_closed : scanClosedB cert (fun p _ => unlockOnlyAt decT p) shortK = true := by
  decide +kernel

/-- Instruction starts before the selector dispatch and along the read of its word. -/
def selectorPrologue : List Nat := [0, 2, 4, 5, 7, 8, 9, 10, 13, 34, 35, 36, 37, 39]

/-- Prove a property of every instruction on a selector's spine from the fixed prologue,
the short-calldata arm and the dispatcher reached with that selector on the stack. -/
theorem selector_spine {Q : Nat → Prop} {selector : U256}
    (early : ∀ p ∈ selectorPrologue, Q p)
    (shortArm : ∀ nd : Frame.Run.Node, nd.start.context.code = code → nd.start.pc = 0x0e →
      ∀ x ∈ Frame.Run.spine nd.run, Q x.start.pc)
    (longArm : ∀ nd : Frame.Run.Node, nd.start.context.code = code → nd.start.pc = 0x28 →
      ∀ {base}, nd.start.state.stack = selector :: base →
        ∀ x ∈ Frame.Run.spine nd.run, Q x.start.pc)
    {F : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hst : F.start.state.stack = [])
    (hsel : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      selector) : ∀ x ∈ Frame.Run.spine F.run, Q x.start.pc := by
  generalize hctx : F.start.context = ctx at hcode hsel
  apply walk_next (Q := Q) (n := (.push [0x80] (by decide))) hctx hpc
    (by rw [hcode]; exact op_next (by decide +kernel)) (early _ (by decide))
  intro n1 hc1 hp1 r1
  have hs1 := (step_push r1).1
  rw [hst] at hs1
  apply walk_next (Q := Q) (n := (.push [0x40] (by decide))) hc1 hp1
    (by rw [hcode]; exact op_next (by decide +kernel)) (early _ (by decide))
  intro n2 hc2 hp2 r2
  have hs2 := (step_push r2).1
  rw [hs1] at hs2
  apply walk_next (Q := Q) (n := (.plain .mstore)) hc2 hp2
    (by rw [hcode]; exact op_next (by decide +kernel)) (early _ (by decide))
  intro n3 hc3 hp3 r3
  have hs3 := (step_mstore hs2 r3).1
  apply walk_next (Q := Q) (n := (.push [0x04] (by decide))) hc3 hp3
    (by rw [hcode]; exact op_next (by decide +kernel)) (early _ (by decide))
  intro n4 hc4 hp4 r4
  have hs4 := (step_push r4).1
  rw [hs3] at hs4
  apply walk_next (Q := Q) (n := (.plain .calldatasize)) hc4 hp4
    (by rw [hcode]; exact op_next (by decide +kernel)) (early _ (by decide))
  intro n5 hc5 hp5 r5
  have hs5 := (step_calldatasize r5).1
  rw [hs4] at hs5
  apply walk_next (Q := Q) (n := (.plain .lt)) hc5 hp5
    (by rw [hcode]; exact op_next (by decide +kernel)) (early _ (by decide))
  intro n6 hc6 hp6 r6
  have hs6 := (step_binary (op := .lt) rfl hs5 r6).1
  apply walk_next (Q := Q) (n := (.plain .iszero)) hc6 hp6
    (by rw [hcode]; exact op_next (by decide +kernel)) (early _ (by decide))
  intro n7 hc7 hp7 r7
  have hs7 := (step_unary (op := .iszero) rfl hs6 r7).1
  apply walk_next (Q := Q) (n := (.push [0x00, 0x22] (by decide))) hc7 hp7
    (by rw [hcode]; exact op_next (by decide +kernel)) (early _ (by decide))
  intro n8 hc8 hp8 r8
  have hs8 := (step_push r8).1
  rw [hs7] at hs8
  apply walk_jump (Q := Q) (j := .jumpi) hc8 hp8
    (by rw [hcode]; exact op_jump (by decide +kernel)) (early _ (by decide))
  intro n9 r' hc9 hj hpc' hst'
  obtain ⟨hpcj, -, pb⟩ := jumpi_run hs8 hj
  have hs9 : n9.start.state.stack = [] := by
    rw [← hst']
    have := pb.machine.stack
    change n8.start.state.stack = _ ++ r'.state.stack at this
    rw [hs8] at this
    simpa only [List.cons_append, List.nil_append, List.cons.injEq, true_and] using this.symm
  have hcode9 : n9.start.context.code = code := by rw [hc9, hcode]
  by_cases hz : U256.eqCheck (U256.ltCheck ctx.calldata.length.toU256 (Bytes.toU256 [0x04])) 0 = 0
  · -- short calldata: `0x0e`
    have hp9 : n9.start.pc = 0x0e := by rw [← hpc', hpcj, hp8]; simp only [hz, ↓reduceIte]; rfl
    exact shortArm _ hcode9 hp9
  · have hp9 : n9.start.pc = 0x22 := by rw [← hpc', hpcj]; simp only [hz, ↓reduceIte]; rfl
    apply walk_jump (Q := Q) (j := .jumpdest) hc9 hp9
      (by rw [hcode]; exact op_jump (by decide +kernel)) (early _ (by decide))
    intro n10 r'' hc10 hj10 hpc10 hst10
    obtain ⟨hpcd, -, hb⟩ := jumpdest_run hj10
    have hs10 : n10.start.state.stack = [] := by
      rw [← hst10, ← hs9]; exact hb.machine.stack.symm
    have hp10 : n10.start.pc = 0x23 := by rw [← hpc10, hpcd, hp9]
    apply walk_next (Q := Q) (n := (.push [] (by decide))) hc10 hp10
      (by rw [hcode]; exact op_next (by decide +kernel)) (early _ (by decide))
    intro n11 hc11 hp11 r11
    have hs11 := (step_push r11).1
    rw [hs10] at hs11
    apply walk_next (Q := Q) (n := (.plain .calldataload)) hc11 hp11
      (by rw [hcode]; exact op_next (by decide +kernel)) (early _ (by decide))
    intro n12 hc12 hp12 r12
    have hs12 := (step_calldataload hs11 r12).1
    apply walk_next (Q := Q) (n := (.push [0xe0] (by decide))) hc12 hp12
      (by rw [hcode]; exact op_next (by decide +kernel)) (early _ (by decide))
    intro n13 hc13 hp13 r13
    have hs13 := (step_push r13).1
    rw [hs12] at hs13
    apply walk_next (Q := Q) (n := (.plain .shr)) hc13 hp13
      (by rw [hcode]; exact op_next (by decide +kernel)) (early _ (by decide))
    intro n14 hc14 hp14 r14
    have hs14 := (step_binary_shift (op := .shr) rfl hs13 r14).1
    have hp14' : n14.start.pc = 0x28 := by rw [hp14]; rfl
    have hcode14 : n14.start.context.code = code := by rw [hc14, hcode]
    have hsel' : Bytes.toU256 (ctx.calldata.sliceD (Bytes.toU256 []).toNat 32 0) >>>
        (Bytes.toU256 [0xe0]).toNat = selector := hsel
    rw [hsel'] at hs14
    exact longArm _ hcode14 hp14' hs14

/-- A checked scan propagates the selected arm's instruction property through every call
and return within the frame. -/
theorem dispatch_scan {q : Nat → Bool} {K : List Nat} {selector : U256}
    (checked : checkNode code cert.entries 0 0x28 [.const selector] tail28 = true)
    (scanned : scanInB (fun p _ => q p) K
      (treeScan cert.entries 0x28 [.const selector] tail28) = true)
    (closed : scanClosedB cert (fun p _ => q p) K = true)
    {nd : Frame.Run.Node} (hcode : nd.start.context.code = code)
    (hpc : nd.start.pc = 0x28) {base : List U256}
    (hst : nd.start.state.stack = selector :: base) :
    ∀ x ∈ Frame.Run.spine nd.run, q x.start.pc = true := by
  have hscan := (scanIn_of_scanInB scanned : ScanIn (fun p _ => q p = true) K _)
  rw [← hpc] at checked hscan
  rcases prefix_scan (Cert.checked_of_check cert_check) (scanClosed_of_scanClosedB closed) _
      nd (Nat.lt_succ_self _) hcode 0 [.const selector] tail28 0 [selector] base checked
      (by rw [hst]; rfl) (.cons rfl .nil) hscan with h | ⟨hret, -⟩
  · exact fun x hx => NodeIn.pc (Q := fun p => q p = true) (h x hx)
  · exact absurd hret (by simp only [List.mem_singleton, reduceCtorEq, not_false_eq_true])

/-- Scan the short-calldata branch, including the empty-calldata receive path. -/
theorem short_scan {q : Nat → Bool}
    (scanned : scanInB (fun p _ => q p) shortK (treeScan cert.entries 0x0e [] t_000e_c1) = true)
    (closed : scanClosedB cert (fun p _ => q p) shortK = true)
    {nd : Frame.Run.Node} (hcode : nd.start.context.code = code) (hpc : nd.start.pc = 0x0e) :
    ∀ x ∈ Frame.Run.spine nd.run, q x.start.pc = true := by
  have hchk := check0e
  have hscan := (scanIn_of_scanInB scanned : ScanIn (fun p _ => q p = true) shortK _)
  rw [← hpc] at hchk hscan
  rcases prefix_scan (Cert.checked_of_check cert_check) (scanClosed_of_scanClosedB closed) _
      nd (Nat.lt_succ_self _) hcode 0 [] t_000e_c1 0 [] nd.start.state.stack hchk rfl .nil
      hscan with h | ⟨hret, -⟩
  · exact fun x hx => NodeIn.pc (Q := fun p => q p = true) (h x hx)
  · exact absurd hret List.not_mem_nil

/-- **From the node after the selector's read**: with `modifyLiquidities`' selector on top of the
stack, every node of the spine runs a message operation only at `0x21ba`, in every run. -/
theorem arm_unlockOnly {nd : Frame.Run.Node} (hcode : nd.start.context.code = code)
    (hpc : nd.start.pc = 0x28) {base : List U256}
    (hst : nd.start.state.stack = modifyLiquiditiesSel :: base) :
    ∀ x ∈ Frame.Run.spine nd.run, UnlockOnlyT x.start.pc := by
  exact dispatch_scan check28 scan28 armK_closed hcode hpc hst

/-- The short-calldata side runs no message operation. -/
theorem short_unlockOnly {nd : Frame.Run.Node} (hcode : nd.start.context.code = code)
    (hpc : nd.start.pc = 0x0e) :
    ∀ x ∈ Frame.Run.spine nd.run, UnlockOnlyT x.start.pc := by
  exact short_scan scan0e shortK_closed hcode hpc

/-- **The dispatch-arm argument for the request frame.** A frame of the position manager's code
entered at pc `0` with an empty stack, whose selector word is `modifyLiquidities`', runs a message
operation only at `0x21ba`, in every run. -/
theorem modifyLiquidities_unlockOnly {F : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hst : F.start.state.stack = [])
    (hsel : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      modifyLiquiditiesSel) :
    ∀ x ∈ Frame.Run.spine F.run, unlockOnlyAt code.getOp x.start.pc = true := by
  suffices h : ∀ x ∈ Frame.Run.spine F.run, UnlockOnlyT x.start.pc by
    intro x hx
    have hq := h x hx
    unfold UnlockOnlyT unlockOnlyAt at hq
    unfold unlockOnlyAt
    rwa [decT_apply] at hq
  apply selector_spine (selector := modifyLiquiditiesSel) _ (fun _ => short_unlockOnly)
    (fun _ hc hp _ hs => arm_unlockOnly hc hp hs) hcode hpc hst hsel
  exact List.all_eq_true.mp (show selectorPrologue.all (unlockOnlyAt decT) = true by decide +kernel)

/-- **Every call of the request frame is at `0x21ba`**: a spawning node of a frame entered with
`modifyLiquidities`' selector (empty stack, pc `0`) is at the `unlock` site, in every run. -/
theorem modifyLiquidities_spawn_at_unlock {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0) (hst : F.start.state.stack = [])
    (hsel : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      modifyLiquiditiesSel)
    (hx : x ∈ Frame.Run.spine F.run) (hsp : nodeSpawn x = some sp) : x.start.pc = 0x21ba := by
  have h := modifyLiquidities_unlockOnly hcode hpc hst hsel x hx
  obtain ⟨m, hop⟩ := nodeSpawn_getOp hsp
  have hxc : x.start.context.code = code := (frame_spine_startAt code_startClosed hcode hpc x hx).1
  rw [hxc] at hop
  simp only [unlockOnlyAt, hop, beq_iff_eq] at h
  exact h

end Blanc.Lift.UniswapV4.PositionManager.CallSites
