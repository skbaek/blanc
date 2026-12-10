import Blanc.Lift.UniswapV4.PoolManager.CallbackSite

/-!
# No call the manager makes carries `multicall(bytes[])`'s selector

Goal `blanc-uniswap-line-v1`, walk theorem W-ii (finding F-A of the U4 stop), at frame level, in
every run of a manager frame (finished, reverted, exceptionally halted or faulted).

`managerFrame_spawn_ne_multicall`: a child of a manager frame entered at pc `0` with an empty
stack does not carry `multicall(bytes[])`'s selector (`0xac9650d8`). By the site census
(`managerFrame_spawn_site`) the child comes from one of five sites, and each fixes its selector
in the manager's own code, whatever the caller supplied:

* `0x234b` sends `unlockCallback(bytes)`'s (`managerFrame_unlock_input`); the caller's `data` is
  only the argument;
* `0x3222` (ether) sends no calldata;
* `0x3341` (ERC-20) sends `transfer(address,uint256)`'s;
* `0x3ae9` (`STATICCALL`) sends `balanceOf(address)`'s (`static_site_head`, read back over its
  straight-line stretch from `0x3ab3`, as `static_site_selector` does);
* `0x3f37` (hooks) sends a hook callback's selector (`managerFrame_hookPackets`); the caller's
  hook data is only the argument.

So no premise on hooks is needed: the selector of every hook call is one of the ten callbacks'.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- `multicall(bytes[])`'s selector, as a number. -/
theorem selector_multicall : selector "multicall(bytes[])" = 0xac9650d8 := by decide +kernel

private theorem staticTable_back {q p : Nat} (h : (q, p) ∈ staticTable) :
    q ≠ 0 ∧ staticTable.lookup q = some p ∧ jumpable code q = false := by
  have ok := List.all_eq_true.mp (show staticTable.all (fun e =>
    e.1 != 0 && staticTable.lookup e.1 == some e.2 && !jumpable code e.1) = true by
      decide +kernel) (q, p) h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq, Bool.not_eq_true'] at ok
  exact ⟨ok.1.1, ok.1.2, ok.2⟩

/-- **The `STATICCALL` site's input** (`0x3ae9`): in every run of a manager frame, its child's
calldata starts with `balanceOf(address)`'s selector. -/
theorem static_site_head {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hp : x.start.pc = 0x3ae9)
    (hn : x.start.context.block.rules.stateGas = none) (hsp : nodeSpawn x = some sp) :
    calldataSelector sp.child.message.context.calldata =
      (Bytes.toU256 (balanceSelW.toBytes.take 4)).toNat := by
  have back {y : Frame.Run.Node} {q p : Nat} (hy : y ∈ Frame.Run.spine F.run) (hq : y.start.pc = q)
      (he : (q, p) ∈ staticTable) :=
    spine_backT code_predStatic hcode hpc hy hq (staticTable_back he).1 (staticTable_back he).2
  obtain ⟨y1, s1, e1, p1, c1⟩ := back hx hp (q := 0x3ae9) (p := 0x3ae8) (by decide +kernel)
  obtain ⟨y2, s2, e2, p2, c2⟩ := back s1 p1 (q := 0x3ae8) (p := 0x3ae7) (by decide +kernel)
  obtain ⟨y3, s3, e3, p3, c3⟩ := back s2 p2 (q := 0x3ae7) (p := 0x3ae6) (by decide +kernel)
  obtain ⟨y4, s4, e4, p4, c4⟩ := back s3 p3 (q := 0x3ae6) (p := 0x3ae5) (by decide +kernel)
  obtain ⟨y5, s5, e5, p5, c5⟩ := back s4 p4 (q := 0x3ae5) (p := 0x3ae3) (by decide +kernel)
  obtain ⟨y6, s6, e6, p6, c6⟩ := back s5 p5 (q := 0x3ae3) (p := 0x3ae2) (by decide +kernel)
  obtain ⟨y7, s7, e7, p7, c7⟩ := back s6 p6 (q := 0x3ae2) (p := 0x3ae1) (by decide +kernel)
  obtain ⟨y8, s8, e8, p8, c8⟩ := back s7 p7 (q := 0x3ae1) (p := 0x3ae0) (by decide +kernel)
  obtain ⟨y9, s9, e9, p9, c9⟩ := back s8 p8 (q := 0x3ae0) (p := 0x3abf) (by decide +kernel)
  obtain ⟨y10, s10, e10, p10, c10⟩ := back s9 p9 (q := 0x3abf) (p := 0x3abe) (by decide +kernel)
  obtain ⟨y11, s11, e11, p11, c11⟩ := back s10 p10 (q := 0x3abe) (p := 0x3abd) (by decide +kernel)
  obtain ⟨y12, s12, e12, p12, c12⟩ := back s11 p11 (q := 0x3abd) (p := 0x3abc) (by decide +kernel)
  obtain ⟨y13, s13, e13, p13, c13⟩ := back s12 p12 (q := 0x3abc) (p := 0x3abb) (by decide +kernel)
  obtain ⟨y14, s14, e14, p14, c14⟩ := back s13 p13 (q := 0x3abb) (p := 0x3aba) (by decide +kernel)
  obtain ⟨y15, s15, e15, p15, c15⟩ := back s14 p14 (q := 0x3aba) (p := 0x3ab8) (by decide +kernel)
  obtain ⟨y16, s16, e16, p16, c16⟩ := back s15 p15 (q := 0x3ab8) (p := 0x3ab7) (by decide +kernel)
  obtain ⟨y17, s17, e17, p17, c17⟩ := back s16 p16 (q := 0x3ab7) (p := 0x3ab5) (by decide +kernel)
  obtain ⟨y18, -, e18, p18, c18⟩ := back s17 p17 (q := 0x3ab5) (p := 0x3ab3) (by decide +kernel)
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
  rw [hcd, t0.2.1, t1.2.1, t2.2.1, t3.2.1, t4.2.1, t5.2.1, t6.2.1,
    calldataSelector_of_take (by rw [Memory.read_length]; decide),
    read_head_of_write2 _ _ _ _ ?_ (by decide)]
  have hlt := U256.toNat_lt m
  rw [U256.toNat_add, U256.length_toBytes]
  change (m.toNat + 4) % 2 ^ 256 + 32 ≤ m.toNat ∨ m.toNat + 4 ≤ (m.toNat + 4) % 2 ^ 256
  by_cases hw : m.toNat + 4 < 2 ^ 256
  · right; rw [Nat.mod_eq_of_lt hw]
  · left
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- No hook callback has `multicall(bytes[])`'s selector. -/
theorem hookCallback_selector_ne_multicall (cb : Blanc.V4.HookCallback) :
    cb.selector ≠ selector "multicall(bytes[])" := by
  rw [selector_multicall]
  cases cb <;> decide +kernel

/-- **No call a manager frame makes carries `multicall(bytes[])`'s selector**: in every run of a
frame of the manager's code entered at pc `0` with an empty stack, whose visits' memory potentials
are below `2 ^ 63`, no child's calldata carries `multicall(bytes[])`'s selector (`0xac9650d8`). -/
theorem managerFrame_spawn_ne_multicall {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hn : F.start.context.block.rules.stateGas = none)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hx : x ∈ Frame.Run.spine F.run) (hsp : nodeSpawn x = some sp) :
    calldataSelector sp.child.message.context.calldata ≠ selector "multicall(bytes[])" := by
  have hcode' : F.start.context.code = code := by rw [hcode, code_eq_managerCode]
  have hxn : x.start.context.block.rules.stateGas = none := by
    rw [spine_context_of_mem hx]; exact hn
  rw [selector_multicall]
  rcases managerFrame_spawn_site hcode hpc hx hsp with hp | hp | hp | hp | hp
  · rw [(managerFrame_unlock_input hcode hpc hpot hx hp hxn hsp).2.2.2.2.2.2]
    decide +kernel
  · rw [(managerFrame_payEther_input hcode hpc hx hp hxn hsp).1]
    decide +kernel
  · obtain ⟨recipient, amount, -, -, -, -, -, -, hcd⟩ := managerFrame_transfer_input hcode hpc hpot
      (fun z hz hzp => transferBranch_pred hcode' hpc hz hzp) hx hp hxn hsp
    have hlen : ((wordOf selTransfer).drop 28).length = 4 := by decide +kernel
    rw [hcd, List.append_assoc, calldataSelector_of_take (by rw [List.length_append, hlen]; omega),
      List.take_left' hlen]
    decide +kernel
  · rw [static_site_head hcode hpc hx hp hxn hsp]
    decide +kernel
  · obtain ⟨entry, he, hepc, fields⟩ := managerFrame_hook_input_from_entry hcode hpc hx hp hxn hsp
    obtain ⟨callback, target, data, ret, rest, hs, hcb, -⟩ :=
      managerFrame_hookPackets hcode' hpc hpot entry he hepc
    obtain ⟨-, -, -, -, -, hcd⟩ := fields target data ret rest hs
    rw [hcd, hcb, ← selector_multicall]
    exact hookCallback_selector_ne_multicall callback

end Blanc.Lift.UniswapV4.PoolManager
