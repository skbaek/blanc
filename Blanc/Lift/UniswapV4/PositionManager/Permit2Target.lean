import Blanc.Lift.CallOrigin
import Blanc.Lift.UniswapV4.PositionManager.Permit2Chains
import Blanc.Lift.UniswapV4.PositionManager.Permit2Anchor
import Blanc.Lift.UniswapV4.PositionManager.Permit2Tables
import Blanc.Lift.UniswapV4.PositionManager.Permit2Incoming

/-! # The target of the shared Permit2 call

In every frame of the deployed position manager entered at pc `0`, the `CALL` at `0x4cf` names
the embedded Permit2 address. The proof walks back from the call to one of the two masking
points (`0xdea` for `permit`, `0x3c5` for `permitBatch`, through every iteration of the batch
loop), and then scans forward from there with the masked literal as a known constant. The batch
scan runs in a certificate whose loop head and encoder continuation record the constant; every
entry outside the scan's closure is replaced by an unreachable stub.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.Permit2

open Jaune Blanc.Lift Blanc.Chain

/-- At the call, the address operand is the Permit2 literal. -/
def targetChecked (pc : Nat) (stack : List AVal) : Bool :=
  pc != 0x4cf || stack[1]? == some (.const permit2Address.toU256)

private def dropNexts : Nat → SFunc → SFunc
  | n + 1, .next _ rest => dropNexts n rest
  | _, rest => rest

private def bodyOf : SFunc → SFunc
  | .dest f => f
  | f => f

/-! ### The forward scans -/

def singleTree : SFunc := dropNexts 10 (bodyOf t_0dbb_c83)
def singleFrame : List AVal := .const permit2Address.toU256 :: List.replicate 5 .unk
def singleK : List Nat := [165, 155, 166, 113, 114, 115, 118, 139, 3, 199, 200, 201, 6, 241, 116]

private theorem single_checked :
    checkNode code cert.entries 0 0xdea singleFrame singleTree = true :=
  checkNode_of_fast codeTrie (by decide +kernel)

private theorem single_scanned :
    scanInB targetChecked singleK (treeScan cert.entries 0xdea singleFrame singleTree) = true := by
  decide +kernel

private theorem single_closed : scanClosedB cert targetChecked singleK = true := by decide +kernel

def batchTree : SFunc := dropNexts 9 (bodyOf t_0397_c111)
def batchFrame : List AVal := .const permit2Address.toU256 :: List.replicate 7 .unk
def batchK : List Nat :=
  [195, 196, 197, 198, 155, 166, 113, 114, 115, 118, 139, 3, 251, 199, 200, 201, 6, 241, 116]

/-- The loop head and the encoder continuation hold the Permit2 word. -/
def refineEntry (k : Nat) (e : Entry) : Entry :=
  if k = 198 then { e with frame := e.frame.set 8 (.const permit2Address.toU256) }
  else if k = 196 then { e with frame := e.frame.set 9 (.const permit2Address.toU256) }
  else e

/-- The batch scan's certificate: refined entries in its closure, stubs at an undecodable byte elsewhere. -/
def certR : Cert :=
  cert.zipIdx.map fun ((e, g), k) =>
    if batchK.contains k then (refineEntry k e, g) else (⟨12, [], 0⟩, .undefined)

private theorem certR_entries :
    certR.all (fun (e, f) => checkNodeD CallSites.decT certR.entries e.rets e.pc e.frame f) = true := by
  decide +kernel

private theorem certR_checked : Cert.Checked code certR := by
  intro k e f he hf
  have member := cert_pair_mem certR k e f he hf
  exact checkNode_of_fast codeTrie (List.all_eq_true.mp certR_entries _ member)

private theorem batch_checked :
    checkNode code certR.entries 0 0x3c5 batchFrame batchTree = true :=
  checkNode_of_fast codeTrie (by decide +kernel)

private theorem batch_scanned :
    scanInB targetChecked batchK (treeScan certR.entries 0x3c5 batchFrame batchTree) = true := by
  decide +kernel

private theorem batch_closed : scanClosedB certR targetChecked batchK = true := by decide +kernel

/-! ### Frames and the forward step -/

private theorem frameMatches_unk {ρ : U256} : ∀ l : List U256,
    FrameMatches ρ (List.replicate l.length .unk) l
  | [] => .nil
  | _ :: l => .cons trivial (frameMatches_unk l)

private theorem top_frame {ρ v : U256} {rest : List U256} {n : Nat} (deep : n ≤ rest.length) :
    v :: rest = (v :: rest.take n) ++ rest.drop n ∧
      FrameMatches ρ (.const v :: List.replicate n .unk) (v :: rest.take n) := by
  refine ⟨by rw [List.cons_append, List.take_append_drop], .cons rfl ?_⟩
  have length : (rest.take n).length = n := by rw [List.length_take]; omega
  have := frameMatches_unk (ρ := ρ) (rest.take n)
  rwa [length] at this

private theorem operand_of_nodeIn {x : Frame.Run.Node}
    (inside : NodeIn (fun p a => targetChecked p a = true) x) (site : x.start.pc = 0x4cf) :
    x.start.state.stack[1]? = some permit2Address.toU256 := by
  obtain ⟨abstract, ret, concrete, base, checked, operands, relation⟩ := inside
  have abstractWord : abstract[1]? = some (.const permit2Address.toU256) := by
    simpa only [targetChecked, site, bne_self_eq_false, Bool.false_or, beq_iff_eq] using checked
  obtain ⟨index, value⟩ := List.getElem?_eq_some_iff.mp abstractWord
  have concreteIndex : 1 < concrete.length := by rw [← relation.length]; exact index
  have agreement := List.Forall₂.get relation index concreteIndex
  change AVal.Matches ret abstract[1] concrete[1] at agreement
  rw [value] at agreement
  change concrete[1] = permit2Address.toU256 at agreement
  rw [operands, List.getElem?_append_left concreteIndex, List.getElem?_eq_getElem concreteIndex,
    agreement]

/-- The depth of the stack at a masking point, from the certified frames there. -/
private theorem depth_at {F w : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hw : w ∈ Frame.Run.spine F.run) :
    (w.start.pc = 0x3c5 → 8 ≤ w.start.state.stack.length) ∧
      (w.start.pc = 0xdea → 6 ≤ w.start.state.stack.length) := by
  obtain ⟨a, _, S, base, checked, stack, matched, _⟩ :=
    frame_spine_scan_ret (R := fun _ => True) cert_check depth_closed
      (fun _ _ _ _ _ _ _ => trivial) (by decide) hcode hpc w hw
  have length : a.length ≤ w.start.state.stack.length := by
    rw [stack, List.length_append, matched.length]
    omega
  simp only [depthOk, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    at checked
  refine ⟨fun at3c5 => ?_, fun atDea => ?_⟩
  · have := checked.1.resolve_left (not_not.mpr at3c5)
    omega
  · have := checked.2.resolve_left (not_not.mpr atDea)
    omega

private theorem single_forward {F w x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hw : w ∈ Frame.Run.spine F.run) (wpc : w.start.pc = 0xdea)
    (hx : x ∈ Frame.Run.spine w.run) :
    NodeIn (fun p a => targetChecked p a = true) x := by
  obtain ⟨rest, top⟩ := single_anchor hcode hpc hw wpc
  have deep := (depth_at hcode hpc hw).2 wpc
  rw [top, List.length_cons] at deep
  obtain ⟨split, matched⟩ := top_frame (ρ := 0) (v := permit2Address.toU256) (n := 5)
    (rest := rest) (by omega)
  have wcode : w.start.context.code = code := by rw [spine_context_of_mem hw, hcode]
  have checked := single_checked
  have scanned := scanIn_of_scanInB single_scanned
  rw [← wpc] at checked scanned
  rcases prefix_scan (Cert.checked_of_check cert_check) (scanClosed_of_scanClosedB single_closed) _ w
      (Nat.lt_succ_self _) wcode 0 singleFrame singleTree 0 _ _ checked (top.trans split) matched
      scanned with all | ⟨returns, _⟩
  · exact all x hx
  · exact absurd returns (by decide)

private theorem batch_forward {F w x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hw : w ∈ Frame.Run.spine F.run) (wpc : w.start.pc = 0x3c5)
    (hx : x ∈ Frame.Run.spine w.run) :
    NodeIn (fun p a => targetChecked p a = true) x := by
  obtain ⟨rest, top⟩ := batch_anchor hcode hpc hw wpc
  have deep := (depth_at hcode hpc hw).1 wpc
  rw [top, List.length_cons] at deep
  obtain ⟨split, matched⟩ := top_frame (ρ := 0) (v := permit2Address.toU256) (n := 7)
    (rest := rest) (by omega)
  have wcode : w.start.context.code = code := by rw [spine_context_of_mem hw, hcode]
  have checked := batch_checked
  have scanned := scanIn_of_scanInB batch_scanned
  rw [← wpc] at checked scanned
  rcases prefix_scan certR_checked (scanClosed_of_scanClosedB batch_closed) _ w
      (Nat.lt_succ_self _) wcode 0 batchFrame batchTree 0 _ _ checked (top.trans split) matched
      scanned with all | ⟨returns, _⟩
  · exact all x hx
  · exact absurd returns (by decide)

/-! ### Walking back -/

private theorem after_parentNext {y x : Frame.Run.Node} (next : y.parentNext = some x) :
    x ∈ Frame.Run.spine y.run := by
  rw [spine_of_parentNext_some next]
  exact List.mem_cons_of_mem _ (spine_self_mem x)

/-- A local return follows its internal call on the spine. -/
private theorem origin_back {p : Nat} {sites : List (Nat × Nat)}
    (closed : CallOriginClosed cert p sites allEntries) {F x : Frame.Run.Node}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = p) :
    ∃ call ∈ Frame.Run.spine F.run, (∃ k, (call.start.pc, k) ∈ sites) ∧
      x ∈ Frame.Run.spine call.run := by
  obtain ⟨call, hcall, k, sub, _, site, next, _, run, _⟩ :=
    spine_callNext_origin cert_check closed (by decide) hcode hpc hx hxp
  refine ⟨call, hcall, ⟨k, site⟩, ?_⟩
  rw [spine_of_parentNext_some next]
  exact List.mem_cons_of_mem _ (runSpine_end_mem run x rfl)

/-! The three straight lines between the single forwarder's masking point and its call. -/

private theorem chain_e71 : chainOk tableSingle 0xe51 0xe71 64 = true := by decide +kernel

private theorem chain_e50 : chainOk tableSingle 0xe3d 0xe50 64 = true := by decide +kernel

private theorem chain_e3c : chainOk tableSingle 0xdea 0xe3c 64 = true := by decide +kernel

/-- The single forwarder's call is preceded by its masking point. -/
private theorem single_back {F c : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hc : c ∈ Frame.Run.spine F.run) (cpc : c.start.pc = 0xe71) :
    ∃ w ∈ Frame.Run.spine F.run, w.start.pc = 0xdea ∧ c ∈ Frame.Run.spine w.run := by
  obtain ⟨r1, h1, p1, c1⟩ :=
    chain_back tableSingle_checked 64 0xe71 chain_e71 hcode hpc hc cpc
  obtain ⟨call1, hcall1, ⟨_, site1⟩, c2⟩ := origin_back originE51_closed hcode hpc h1 p1
  simp only [sitesE51, List.mem_singleton, Prod.mk.injEq] at site1
  obtain ⟨r2, h2, p2, c3⟩ :=
    chain_back tableSingle_checked 64 0xe50 chain_e50 hcode hpc hcall1
      site1.1
  obtain ⟨call2, hcall2, ⟨_, site2⟩, c4⟩ := origin_back originE3d_closed hcode hpc h2 p2
  simp only [sitesE3d, List.mem_singleton, Prod.mk.injEq] at site2
  obtain ⟨w, hw, wpc, c5⟩ :=
    chain_back tableSingle_checked 64 0xe3c chain_e3c hcode hpc hcall2
      site2.1
  exact ⟨w, hw, wpc, spine_mem_spine_trans c5 (spine_mem_spine_trans c4
    (spine_mem_spine_trans c3 (spine_mem_spine_trans c2 c1)))⟩

/-- Every visit of the batch loop head is preceded by the batch masking point. -/
private theorem loop_back {F : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) : ∀ (N : Nat) (z : Frame.Run.Node), z ∈ Frame.Run.spine F.run →
      z.start.pc = 0x47c →
      (Frame.Run.spine F.run).length - (Frame.Run.spine z.run).length < N →
      ∃ w ∈ Frame.Run.spine F.run, w.start.pc = 0x3c5 ∧ z ∈ Frame.Run.spine w.run
  | 0, _, _, _, bound => absurd bound (Nat.not_lt_zero _)
  | N + 1, z, hz, zpc, bound => by
    obtain ⟨prev, hprev, next, site⟩ := spine_incomingSite cert_check CallSites.decT_apply
      loopHead_closed (by decide) hcode hpc hz zpc (by decide)
    have zIn := after_parentNext next
    simp only [List.contains_cons, List.contains_nil, Bool.or_false, Bool.or_eq_true,
      beq_iff_eq] at site
    rcases site with entry | back
    · obtain ⟨w, hw, wpc, prevIn⟩ :=
        chain_back tableLoop_checked 128 0x47b (target := 0x3c5) (by decide +kernel) hcode hpc
          hprev entry
      exact ⟨w, hw, wpc, spine_mem_spine_trans prevIn zIn⟩
    · obtain ⟨r1, h1, p1, c1⟩ :=
        chain_back tableBody_checked 64 0x541 (target := 0x531) (by decide +kernel) hcode hpc hprev
          back
      obtain ⟨call, hcall, ⟨_, site1⟩, c2⟩ := origin_back origin531_closed hcode hpc h1 p1
      simp only [sites531, List.mem_singleton, Prod.mk.injEq] at site1
      obtain ⟨r2, h2, p2, c3⟩ :=
        chain_back tableBody_checked 64 0x530 (target := 0x51a) (by decide +kernel) hcode hpc hcall
          site1.1
      obtain ⟨test, htest, next2, site2⟩ := spine_incomingSite cert_check CallSites.decT_apply
        loopBody_closed (by decide) hcode hpc h2 p2 (by decide)
      simp only [List.contains_cons, List.contains_nil, Bool.or_false, beq_iff_eq] at site2
      obtain ⟨z', hz', z'pc, c4⟩ :=
        chain_back tableLoop_checked 128 0x483 (target := 0x47c) (by decide +kernel) hcode hpc htest
          site2
      have prevAfter : prev ∈ Frame.Run.spine z'.run :=
        spine_mem_spine_trans c4 (spine_mem_spine_trans (after_parentNext next2)
          (spine_mem_spine_trans c3 (spine_mem_spine_trans c2 c1)))
      have strict : (Frame.Run.spine z.run).length < (Frame.Run.spine z'.run).length := by
        have step := spine_length_le_of_mem prevAfter
        rw [spine_of_parentNext_some next, List.length_cons] at step
        omega
      have within := spine_length_le_of_mem hz'
      obtain ⟨w, hw, wpc, z'In⟩ := loop_back hcode hpc N z' hz' z'pc (by omega)
      exact ⟨w, hw, wpc, spine_mem_spine_trans z'In prevAfter |> fun h =>
        spine_mem_spine_trans h zIn⟩

/-- The batch encoder's continuation is entered only by the jump at `0x4b2`. -/
private theorem encoder_jump_in {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (hxp : x.start.pc = 0x4b3) :
    ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some x ∧ y.start.pc = 0x4b2 := by
  let Q (mode : Bool) (pc : Nat) (words : List AVal) := mode = false ∧ encoderJumpOk pc words = true
  let K (mode : Bool) := if mode then [] else allEntries
  have closure (mode : Bool) : ScanClosed cert (Q mode) (K mode) := by
    cases mode
    · intro k hk e f entryAt programAt
      have scan := encoderJump_closed k hk e f entryAt programAt
      exact ⟨fun pa member => ⟨rfl, scan.1 pa member⟩, scan.2⟩
    · intro k hk
      cases hk
  have calls : CallsIn code cert Q K (fun r => decide (r.toNat = 0x4b3)) := by
    refine callsIn_retModeAt (dec := CallSites.decT) (tpcs := []) CallSites.decT_apply ?_ ?_ ?_
    · intro mode pc a checked
      have metadata := checked.2
      simp only [encoderJumpOk, Bool.and_eq_true] at metadata
      exact metadata.2
    · intro k e entryAt
      exact mem_allEntries entryAt
    · intro k e _ h
      cases h
  obtain ⟨y, hy, next, source, _⟩ := spine_jumpIn_mode
    (sites := [0x4b2]) (retSites := []) (R := fun _ => True) cert_check CallSites.decT_apply
    closure (fun _ _ _ _ _ _ _ _ => trivial) calls
    (fun mode pc a checked => by
      rw [checked.1]
      have metadata := checked.2
      simp only [encoderJumpOk, Bool.and_eq_true] at metadata
      exact metadata.1)
    (by decide) hcode hpc hx hxp (by decide)
  refine ⟨y, hy, next, ?_⟩
  simpa only [List.append_nil, List.contains_cons, List.contains_nil, Bool.or_false,
    beq_iff_eq] using source

/-- The batch encoder's call is preceded by the batch masking point. -/
private theorem batch_back {F c : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hc : c ∈ Frame.Run.spine F.run) (cpc : c.start.pc = 0x4ca) :
    ∃ w ∈ Frame.Run.spine F.run, w.start.pc = 0x3c5 ∧ c ∈ Frame.Run.spine w.run := by
  obtain ⟨r1, h1, p1, c1⟩ :=
    chain_back tableEncoder_checked 64 0x4ca (target := 0x4b3) (by decide +kernel) hcode hpc hc cpc
  obtain ⟨jumper, hjumper, next, site⟩ := encoder_jump_in hcode hpc h1 p1
  obtain ⟨r2, h2, p2, c2⟩ :=
    chain_back tableEncoder_checked 64 0x4b2 (target := 0x4a3) (by decide +kernel) hcode hpc hjumper
      site
  obtain ⟨call, hcall, ⟨_, site2⟩, c3⟩ := origin_back origin4a3_closed hcode hpc h2 p2
  simp only [sites4a3, List.mem_singleton, Prod.mk.injEq] at site2
  obtain ⟨z, hz, zpc, c4⟩ :=
    chain_back tableLoop_checked 128 0x4a2 (target := 0x47c) (by decide +kernel) hcode hpc hcall
      site2.1
  obtain ⟨w, hw, wpc, c5⟩ := loop_back hcode hpc _ z hz zpc (Nat.lt_succ_self _)
  exact ⟨w, hw, wpc, spine_mem_spine_trans c5 (spine_mem_spine_trans c4 (spine_mem_spine_trans c3
    (spine_mem_spine_trans c2 (spine_mem_spine_trans (after_parentNext next) c1))))⟩

/-- **The Permit2 operand**: in every frame of the deployed position manager entered at pc `0`,
the `CALL` at `0x4cf` takes the embedded Permit2 address as its target operand. -/
theorem permit2_operand {F x : Frame.Run.Node} (hcode : F.start.context.code = code)
    (hpc : F.start.pc = 0) (hx : x ∈ Frame.Run.spine F.run) (site : x.start.pc = 0x4cf) :
    x.start.state.stack[1]? = some permit2Address.toU256 := by
  obtain ⟨r, hr, rpc, xr⟩ :=
    chain_back tableSingle_checked 8 0x4cf (target := 0x4cb) (by decide +kernel) hcode hpc hx site
  obtain ⟨call, hcall, ⟨_, callSite⟩, rIn⟩ := origin_back origin4cb_closed hcode hpc hr rpc
  have xIn := spine_mem_spine_trans rIn xr
  simp only [sites4cb, List.mem_cons, List.not_mem_nil, or_false,
    Prod.mk.injEq] at callSite
  rcases callSite with ⟨single, _⟩ | ⟨batch, _⟩
  · obtain ⟨w, hw, wpc, callIn⟩ := single_back hcode hpc hcall single
    exact operand_of_nodeIn (single_forward hcode hpc hw wpc (spine_mem_spine_trans callIn xIn)) site
  · obtain ⟨w, hw, wpc, callIn⟩ := batch_back hcode hpc hcall batch
    exact operand_of_nodeIn (batch_forward hcode hpc hw wpc (spine_mem_spine_trans callIn xIn)) site

/-- The child spawned at `0x4cf` runs as the embedded Permit2 account. -/
theorem permit2_spawn_recipient {F x : Frame.Run.Node} {s : Spawn}
    (hcode : F.start.context.code = code) (hpc : F.start.pc = 0)
    (noStateGas : F.start.context.block.rules.stateGas = none)
    (hx : x ∈ Frame.Run.spine F.run) (site : x.start.pc = 0x4cf) (spawn : nodeSpawn x = some s) :
    s.child.message.context.recipient = permit2Address := by
  have opcode : x.start.context.code.getOp x.start.pc = some (.next (.message .call)) := by
    rw [spine_context_of_mem hx, hcode, site]
    exact CallSites.op_next (by decide +kernel)
  obtain ⟨_, called⟩ := message_spawn_of_nodeSpawn opcode spawn
  have noStateGasHere : x.start.context.block.rules.stateGas = none := by
    rwa [spine_context_of_mem hx]
  obtain ⟨gas, target, value, ii, il, oi, ol, rest, args⟩ := call_spawn_stack noStateGasHere called
  have operand := permit2_operand hcode hpc hx site
  rw [args] at operand
  have eq : target = permit2Address.toU256 := Option.some.inj operand
  have recipient := (call_spawn_message args noStateGasHere called).2.2.1
  rw [eq] at recipient
  exact recipient

end Blanc.Lift.UniswapV4.PositionManager.Permit2
