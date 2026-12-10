import Blanc.Lift.UniswapV4.PoolManager.UnlockSelector
import Blanc.Lift.UniswapV4.PoolManager.CallClassified

/-!
# The manager sends `unlockCallback` only from `unlock`, and only to its caller

Goal `blanc-uniswap-line-v1`, D14 unit C3a (`ManagerCallbackStatement`), at frame level, in every
run of a manager frame (finished, reverted, exceptionally halted or faulted).

`managerFrame_callback_spawn`: a child of a manager frame whose calldata carries
`unlockCallback(bytes)`'s selector is spawned at `0x234b`, so the frame was entered with
`unlock`'s selector (`callback_site_selector`) and the child goes to the frame's caller
(`managerFrame_unlock_input`). The other four message sites send other selectors: the ether site
sends no calldata, the ERC-20 site `transfer`'s, the hook site a hook callback's
(`managerFrame_hookPackets`), and the `STATICCALL` at `0x3ae9` `balanceOf`'s
(`static_site_selector`, read back here over its straight-line stretch from `0x3ab3`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- Straight-line predecessors from the `STATICCALL` at `0x3ae9` back to `0x3ab3`. -/
def staticTable : List (Nat × Nat) :=
  [(0x3ae9, 0x3ae8), (0x3ae8, 0x3ae7), (0x3ae7, 0x3ae6), (0x3ae6, 0x3ae5), (0x3ae5, 0x3ae3),
   (0x3ae3, 0x3ae2), (0x3ae2, 0x3ae1), (0x3ae1, 0x3ae0), (0x3ae0, 0x3abf), (0x3abf, 0x3abe),
   (0x3abe, 0x3abd), (0x3abd, 0x3abc), (0x3abc, 0x3abb), (0x3abb, 0x3aba), (0x3aba, 0x3ab8),
   (0x3ab8, 0x3ab7), (0x3ab7, 0x3ab5), (0x3ab5, 0x3ab3)]

theorem code_predStatic :
    startsAllAt (predOkT staticTable) 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

private theorem staticTable_ok :
    staticTable.all (fun e => staticTable.lookup e.1 == some e.2 && !jumpable code e.1) = true := by
  decide +kernel

private theorem staticTable_step {q p : Nat} (h : (q, p) ∈ staticTable) :
    q ≠ 0 ∧ staticTable.lookup q = some p ∧ jumpable code q = false := by
  have e := List.all_eq_true.mp staticTable_ok (q, p) h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at e
  have hz := List.all_eq_true.mp
    (show staticTable.all (fun e => e.1 != 0) = true from by decide +kernel) (q, p) h
  exact ⟨bne_iff_ne.mp hz, e⟩

/-- `balanceOf(address)`'s selector word, as the code pushes it at `0x3abf`. -/
abbrev balanceSelW : U256 := Bytes.toU256 [0x70, 0xa0, 0x82, 0x31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem balanceSel_ne_callback :
    (Bytes.toU256 (balanceSelW.toBytes.take 4)).toNat ≠ selector "unlockCallback(bytes)" := by
  decide +kernel

/-- A word written at `f`, then one write apart from `f .. f + 4`: a read from `f` of at least four
bytes starts with the word's first four bytes. -/
theorem read_head_of_write2 (M : Memory) (f : Nat) (w : U256) {i : Nat} (b : Bytes)
    (h : i + b.length ≤ f ∨ f + 4 ≤ i) {L : Nat} (hL : 4 ≤ L) :
    (((M.write f w.toBytes).write i b).read f L).1.take 4 = w.toBytes.take 4 := by
  have hag : ((M.write f w.toBytes).write i b).AgreeOn f (f + 4) (M.write f w.toBytes) :=
    Memory.agreeOn_write_of_disjoint _ i f (f + 4) b h
  obtain ⟨L', rfl⟩ : ∃ L', L = 4 + L' := ⟨L - 4, by omega⟩
  rw [Memory.read_append, List.take_append_of_le_length (by rw [Memory.read_length]),
    List.take_of_length_le (by rw [Memory.read_length]), Memory.read_eq_of_agreeOn hag]
  have hm1 : ((M.write f w.toBytes).read f 32).1 = w.toBytes := by
    rw [← U256.length_toBytes w]; exact Memory.read_write_exact M f w.toBytes
  rw [show (32 : Nat) = 4 + 28 from rfl, Memory.read_append] at hm1
  have htake := congrArg (List.take 4) hm1
  rw [List.take_append_of_le_length (by rw [Memory.read_length]),
    List.take_of_length_le (by rw [Memory.read_length])] at htake
  exact htake

/-- **The `STATICCALL` site's input** (`0x3ae9`): in every run of a manager frame, its child's
calldata carries `balanceOf(address)`'s selector, not `unlockCallback(bytes)`'s. -/
theorem static_site_selector {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hp : x.start.pc = 0x3ae9)
    (hn : x.start.context.block.rules.stateGas = none) (hsp : nodeSpawn x = some sp) :
    calldataSelector sp.child.message.context.calldata ≠ selector "unlockCallback(bytes)" := by
  obtain ⟨y1, s1, e1, p1, c1⟩ := spine_backT code_predStatic hcode hpc hx hp (staticTable_step (q := 0x3ae9) (p := 0x3ae8) (by decide +kernel)).1
    (staticTable_step (q := 0x3ae9) (p := 0x3ae8) (by decide +kernel)).2
  obtain ⟨y2, s2, e2, p2, c2⟩ := spine_backT code_predStatic hcode hpc s1 p1 (staticTable_step (q := 0x3ae8) (p := 0x3ae7) (by decide +kernel)).1
    (staticTable_step (q := 0x3ae8) (p := 0x3ae7) (by decide +kernel)).2
  obtain ⟨y3, s3, e3, p3, c3⟩ := spine_backT code_predStatic hcode hpc s2 p2 (staticTable_step (q := 0x3ae7) (p := 0x3ae6) (by decide +kernel)).1
    (staticTable_step (q := 0x3ae7) (p := 0x3ae6) (by decide +kernel)).2
  obtain ⟨y4, s4, e4, p4, c4⟩ := spine_backT code_predStatic hcode hpc s3 p3 (staticTable_step (q := 0x3ae6) (p := 0x3ae5) (by decide +kernel)).1
    (staticTable_step (q := 0x3ae6) (p := 0x3ae5) (by decide +kernel)).2
  obtain ⟨y5, s5, e5, p5, c5⟩ := spine_backT code_predStatic hcode hpc s4 p4 (staticTable_step (q := 0x3ae5) (p := 0x3ae3) (by decide +kernel)).1
    (staticTable_step (q := 0x3ae5) (p := 0x3ae3) (by decide +kernel)).2
  obtain ⟨y6, s6, e6, p6, c6⟩ := spine_backT code_predStatic hcode hpc s5 p5 (staticTable_step (q := 0x3ae3) (p := 0x3ae2) (by decide +kernel)).1
    (staticTable_step (q := 0x3ae3) (p := 0x3ae2) (by decide +kernel)).2
  obtain ⟨y7, s7, e7, p7, c7⟩ := spine_backT code_predStatic hcode hpc s6 p6 (staticTable_step (q := 0x3ae2) (p := 0x3ae1) (by decide +kernel)).1
    (staticTable_step (q := 0x3ae2) (p := 0x3ae1) (by decide +kernel)).2
  obtain ⟨y8, s8, e8, p8, c8⟩ := spine_backT code_predStatic hcode hpc s7 p7 (staticTable_step (q := 0x3ae1) (p := 0x3ae0) (by decide +kernel)).1
    (staticTable_step (q := 0x3ae1) (p := 0x3ae0) (by decide +kernel)).2
  obtain ⟨y9, s9, e9, p9, c9⟩ := spine_backT code_predStatic hcode hpc s8 p8 (staticTable_step (q := 0x3ae0) (p := 0x3abf) (by decide +kernel)).1
    (staticTable_step (q := 0x3ae0) (p := 0x3abf) (by decide +kernel)).2
  obtain ⟨y10, s10, e10, p10, c10⟩ := spine_backT code_predStatic hcode hpc s9 p9 (staticTable_step (q := 0x3abf) (p := 0x3abe) (by decide +kernel)).1
    (staticTable_step (q := 0x3abf) (p := 0x3abe) (by decide +kernel)).2
  obtain ⟨y11, s11, e11, p11, c11⟩ := spine_backT code_predStatic hcode hpc s10 p10 (staticTable_step (q := 0x3abe) (p := 0x3abd) (by decide +kernel)).1
    (staticTable_step (q := 0x3abe) (p := 0x3abd) (by decide +kernel)).2
  obtain ⟨y12, s12, e12, p12, c12⟩ := spine_backT code_predStatic hcode hpc s11 p11 (staticTable_step (q := 0x3abd) (p := 0x3abc) (by decide +kernel)).1
    (staticTable_step (q := 0x3abd) (p := 0x3abc) (by decide +kernel)).2
  obtain ⟨y13, s13, e13, p13, c13⟩ := spine_backT code_predStatic hcode hpc s12 p12 (staticTable_step (q := 0x3abc) (p := 0x3abb) (by decide +kernel)).1
    (staticTable_step (q := 0x3abc) (p := 0x3abb) (by decide +kernel)).2
  obtain ⟨y14, s14, e14, p14, c14⟩ := spine_backT code_predStatic hcode hpc s13 p13 (staticTable_step (q := 0x3abb) (p := 0x3aba) (by decide +kernel)).1
    (staticTable_step (q := 0x3abb) (p := 0x3aba) (by decide +kernel)).2
  obtain ⟨y15, s15, e15, p15, c15⟩ := spine_backT code_predStatic hcode hpc s14 p14 (staticTable_step (q := 0x3aba) (p := 0x3ab8) (by decide +kernel)).1
    (staticTable_step (q := 0x3aba) (p := 0x3ab8) (by decide +kernel)).2
  obtain ⟨y16, s16, e16, p16, c16⟩ := spine_backT code_predStatic hcode hpc s15 p15 (staticTable_step (q := 0x3ab8) (p := 0x3ab7) (by decide +kernel)).1
    (staticTable_step (q := 0x3ab8) (p := 0x3ab7) (by decide +kernel)).2
  obtain ⟨y17, s17, e17, p17, c17⟩ := spine_backT code_predStatic hcode hpc s16 p16 (staticTable_step (q := 0x3ab7) (p := 0x3ab5) (by decide +kernel)).1
    (staticTable_step (q := 0x3ab7) (p := 0x3ab5) (by decide +kernel)).2
  obtain ⟨y18, -, e18, p18, c18⟩ := spine_backT code_predStatic hcode hpc s17 p17 (staticTable_step (q := 0x3ab5) (p := 0x3ab3) (by decide +kernel)).1
    (staticTable_step (q := 0x3ab5) (p := 0x3ab3) (by decide +kernel)).2
  -- forwards from `0x3ab3`
  have r18 := run_of_parentNext e18 c18 (n := .push [0x20] (by decide)) (by rw [p18]; decide +kernel)
  have t17 := step_push r18
  have r17 := run_of_parentNext e17 c17 (n := .push [0x24] (by decide)) (by rw [p17]; decide +kernel)
  have t16 := step_push r17
  rw [t17.1] at t16
  have r16 := run_of_parentNext e16 c16 (n := .plain (.swap 1)) (by rw [p16]; decide +kernel)
  obtain ⟨a, r0, hs0⟩ : ∃ a r0, y18.start.state.stack = a :: r0 := by
    obtain ⟨_, _, _, hs, hy⟩ := swap_run_words r16
    rw [t16.1] at hs
    obtain ⟨-, rfl⟩ := List.cons.inj hs
    rcases h : y18.start.state.stack with _ | ⟨a, r0⟩
    · rw [h] at hy; simp only [Fin.isValue, Fin.val_one, List.getElem?_cons_succ, List.getElem?_nil,
        reduceCtorEq] at hy
    · exact ⟨a, r0, rfl⟩
  rw [hs0] at t16
  have t15 := step_swap (i := 1) t16.1 (by rfl) r16
  have r15 := run_of_parentNext e15 c15 (n := .push [0x40] (by decide)) (by rw [p15]; decide +kernel)
  have t14 := step_push r15
  rw [t15.1] at t14
  have r14 := run_of_parentNext e14 c14 (n := .plain .mload) (by rw [p14]; decide +kernel)
  have t13 := step_mload t14.1 r14
  generalize y14.start.state.memory.wordAt (Bytes.toU256 [0x40]).toNat = m at t13
  have r13 := run_of_parentNext e13 c13 (n := .plain (.swap 2)) (by rw [p13]; decide +kernel)
  have t12 := step_swap (i := 2) t13.1 (by rfl) r13
  have r12 := run_of_parentNext e12 c12 (n := .plain (.dup 3)) (by rw [p12]; decide +kernel)
  have t11 := step_dup (by rw [t12.1]; rfl) r12
  rw [t12.1] at t11
  have r11 := run_of_parentNext e11 c11 (n := .plain (.dup 0)) (by rw [p11]; decide +kernel)
  have t10 := step_dup (by rw [t11.1]; rfl) r11
  rw [t11.1] at t10
  have r10 := run_of_parentNext e10 c10 (n := .plain (.swap 2)) (by rw [p10]; decide +kernel)
  have t9 := step_swap (i := 2) t10.1 (by rfl) r10
  have r9 := run_of_parentNext e9 c9 (n := .push [0x70, 0xa0, 0x82, 0x31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide)) (by rw [p9]; decide +kernel)
  have t8 := step_push r9
  rw [t9.1] at t8
  have r8 := run_of_parentNext e8 c8 (n := .plain (.dup 2)) (by rw [p8]; decide +kernel)
  have t7 := step_dup (by rw [t8.1]; rfl) r8
  rw [t8.1] at t7
  have r7 := run_of_parentNext e7 c7 (n := .plain .mstore) (by rw [p7]; decide +kernel)
  have t6 := step_mstore t7.1 r7
  have r6 := run_of_parentNext e6 c6 (n := .plain .address) (by rw [p6]; decide +kernel)
  have t5 := step_address r6
  rw [t6.1] at t5
  have r5 := run_of_parentNext e5 c5 (n := .push [0x04] (by decide)) (by rw [p5]; decide +kernel)
  have t4 := step_push r5
  rw [t5.1] at t4
  have r4 := run_of_parentNext e4 c4 (n := .plain (.dup 3)) (by rw [p4]; decide +kernel)
  have t3 := step_dup (by rw [t4.1]; rfl) r4
  rw [t4.1] at t3
  have r3 := run_of_parentNext e3 c3 (n := .plain .add) (by rw [p3]; decide +kernel)
  have t2 := step_binary (op := .add) rfl t3.1 r3
  have r2 := run_of_parentNext e2 c2 (n := .plain .mstore) (by rw [p2]; decide +kernel)
  have t1 := step_mstore t2.1 r2
  have r1 := run_of_parentNext e1 c1 (n := .plain .gas) (by rw [p1]; decide +kernel)
  have t0 := step_gas r1
  rw [t1.1] at t0
  -- the call
  have hop : x.start.context.code.getOp x.start.pc = some (.next (.message .staticcall)) := by
    rw [(Blanc.Lift.parentNext_context e1).1, c1, hp]; exact op_3ae9
  obtain ⟨pending, hm⟩ := message_spawn_of_nodeSpawn hop hsp
  obtain ⟨-, -, -, -, hcd, -⟩ := message_step_spawn_eq_of_staticcall t0.1 hn hm
  have hmem : x.start.state.memory =
      (y7.start.state.memory.write m.toNat balanceSelW.toBytes).write
        (m + Bytes.toU256 [0x04]).toNat y6.start.context.recipient.toU256.toBytes := by
    rw [t0.2.1, t1.2.1, t2.2.1, t3.2.1, t4.2.1, t5.2.1, t6.2.1]
  rw [hcd, hmem]
  have hlen : 4 ≤ ((((y7.start.state.memory.write m.toNat balanceSelW.toBytes).write
      (m + Bytes.toU256 [0x04]).toNat y6.start.context.recipient.toU256.toBytes).read m.toNat
      (Bytes.toU256 [0x24]).toNat).1).length := by
    rw [Memory.read_length]; decide
  rw [calldataSelector_of_take hlen, read_head_of_write2 _ _ _ _ ?_ (by decide)]
  · exact balanceSel_ne_callback
  · have hlt := U256.toNat_lt m
    rw [U256.toNat_add, U256.length_toBytes]
    change (m.toNat + 4) % 2 ^ 256 + 32 ≤ m.toNat ∨ m.toNat + 4 ≤ (m.toNat + 4) % 2 ^ 256
    by_cases hw : m.toNat + 4 < 2 ^ 256
    · right; rw [Nat.mod_eq_of_lt hw]
    · left
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega

/-- `transfer(address,uint256)`'s calldata does not carry `unlockCallback(bytes)`'s selector. -/
theorem transfer_selector_ne_callback (rest : Bytes) :
    calldataSelector ((wordOf selTransfer).drop 28 ++ rest) ≠ selector "unlockCallback(bytes)" := by
  have hlen : ((wordOf selTransfer).drop 28).length = 4 := by decide +kernel
  rw [calldataSelector_of_take (by rw [List.length_append, hlen]; omega),
    List.take_left' hlen]
  decide +kernel

/-- No hook callback has `unlockCallback(bytes)`'s selector. -/
theorem hookCallback_selector_ne (cb : Blanc.V4.HookCallback) :
    cb.selector ≠ selector "unlockCallback(bytes)" := by
  cases cb <;> decide +kernel

/-- **A manager frame sends `unlockCallback` only from `unlock`, and only to its caller**: in every
run of a frame of the manager's code entered at pc `0` with an empty stack, a child whose calldata
carries `unlockCallback(bytes)`'s selector is spawned in a frame whose selector word is
`unlock(bytes)`'s, and goes to that frame's caller. -/
theorem managerFrame_callback_spawn {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hst : F.start.state.stack = []) (hn : F.start.context.block.rules.stateGas = none)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hx : x ∈ Frame.Run.spine F.run) (hsp : nodeSpawn x = some sp)
    (hsel : calldataSelector sp.child.message.context.calldata = selector "unlockCallback(bytes)") :
    managerSelectorWord F.start.context = unlockSelectorW ∧
      sp.child.message.context.recipient = F.start.context.caller := by
  have hcode' : F.start.context.code = code := by rw [hcode, code_eq_managerCode]
  have hctx : x.start.context = F.start.context := spine_context_of_mem hx
  have hxn : x.start.context.block.rules.stateGas = none := by rw [hctx]; exact hn
  rcases managerFrame_spawn_site hcode hpc hx hsp with hp | hp | hp | hp | hp
  · exact ⟨callback_site_selector hcode' hpc hst hx hp,
      (managerFrame_unlock_input hcode hpc hpot hx hp hxn hsp).2.2.1⟩
  · exfalso
    rw [(managerFrame_payEther_input hcode hpc hx hp hxn hsp).1] at hsel
    exact absurd hsel (by decide +kernel)
  · exfalso
    obtain ⟨recipient, amount, -, -, -, -, -, -, hcd⟩ := managerFrame_transfer_input hcode hpc hpot
      (fun z hz hzp => transferBranch_pred hcode' hpc hz hzp) hx hp hxn hsp
    rw [hcd] at hsel
    exact transfer_selector_ne_callback _ hsel
  · exact absurd hsel (static_site_selector hcode hpc hx hp hxn hsp)
  · exfalso
    obtain ⟨entry, he, hepc, fields⟩ := managerFrame_hook_input_from_entry hcode hpc hx hp hxn hsp
    obtain ⟨callback, target, data, ret, rest, hs, hcb, -⟩ :=
      managerFrame_hookPackets hcode' hpc hpot entry he hepc
    obtain ⟨-, -, -, -, -, hcd⟩ := fields target data ret rest hs
    rw [hcd] at hsel
    exact hookCallback_selector_ne callback (hcb.symm.trans hsel)

end Blanc.Lift.UniswapV4.PoolManager
