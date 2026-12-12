import Blanc.Composition.Uniswap.V4.Proof.IntegrityManagerForwardData

/-!
# H-fwd: the manager forwards the unlock data, and calls the position manager only back

Goal `blanc-uniswap-line-v1`, unit C2 U6 (Option A, H-fwd).
-/

namespace Blanc.Lift.UniswapV4.PoolManager.UnlockForward

open Jaune Blanc.Lift Blanc.Chain

theorem st_3ae9 : staticTable.lookup 0x3ae9 = some 0x3ae8 ∧ jumpable code 0x3ae9 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ae8 : staticTable.lookup 0x3ae8 = some 0x3ae7 ∧ jumpable code 0x3ae8 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ae7 : staticTable.lookup 0x3ae7 = some 0x3ae6 ∧ jumpable code 0x3ae7 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ae6 : staticTable.lookup 0x3ae6 = some 0x3ae5 ∧ jumpable code 0x3ae6 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ae5 : staticTable.lookup 0x3ae5 = some 0x3ae3 ∧ jumpable code 0x3ae5 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ae3 : staticTable.lookup 0x3ae3 = some 0x3ae2 ∧ jumpable code 0x3ae3 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ae2 : staticTable.lookup 0x3ae2 = some 0x3ae1 ∧ jumpable code 0x3ae2 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ae1 : staticTable.lookup 0x3ae1 = some 0x3ae0 ∧ jumpable code 0x3ae1 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ae0 : staticTable.lookup 0x3ae0 = some 0x3abf ∧ jumpable code 0x3ae0 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3abf : staticTable.lookup 0x3abf = some 0x3abe ∧ jumpable code 0x3abf = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3abe : staticTable.lookup 0x3abe = some 0x3abd ∧ jumpable code 0x3abe = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3abd : staticTable.lookup 0x3abd = some 0x3abc ∧ jumpable code 0x3abd = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3abc : staticTable.lookup 0x3abc = some 0x3abb ∧ jumpable code 0x3abc = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3abb : staticTable.lookup 0x3abb = some 0x3aba ∧ jumpable code 0x3abb = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3aba : staticTable.lookup 0x3aba = some 0x3ab8 ∧ jumpable code 0x3aba = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ab8 : staticTable.lookup 0x3ab8 = some 0x3ab7 ∧ jumpable code 0x3ab8 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ab7 : staticTable.lookup 0x3ab7 = some 0x3ab5 ∧ jumpable code 0x3ab7 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem st_3ab5 : staticTable.lookup 0x3ab5 = some 0x3ab3 ∧ jumpable code 0x3ab5 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **The `STATICCALL` site's input, exactly** (`0x3ae9`): in every run of a manager frame, its
child's calldata carries `balanceOf(address)`'s selector. (`static_site_selector`'s walk, read to
the selector itself.) -/
theorem static_site_balanceOf {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hp : x.start.pc = 0x3ae9)
    (hn : x.start.context.block.rules.stateGas = none) (hsp : nodeSpawn x = some sp) :
    calldataSelector sp.child.message.context.calldata =
      (Bytes.toU256 (balanceSelW.toBytes.take 4)).toNat := by
  obtain ⟨y1, s1, e1, p1, c1⟩ := spine_backT code_predStatic hcode hpc hx hp (by decide)
    st_3ae9
  obtain ⟨y2, s2, e2, p2, c2⟩ := spine_backT code_predStatic hcode hpc s1 p1 (by decide)
    st_3ae8
  obtain ⟨y3, s3, e3, p3, c3⟩ := spine_backT code_predStatic hcode hpc s2 p2 (by decide)
    st_3ae7
  obtain ⟨y4, s4, e4, p4, c4⟩ := spine_backT code_predStatic hcode hpc s3 p3 (by decide)
    st_3ae6
  obtain ⟨y5, s5, e5, p5, c5⟩ := spine_backT code_predStatic hcode hpc s4 p4 (by decide)
    st_3ae5
  obtain ⟨y6, s6, e6, p6, c6⟩ := spine_backT code_predStatic hcode hpc s5 p5 (by decide)
    st_3ae3
  obtain ⟨y7, s7, e7, p7, c7⟩ := spine_backT code_predStatic hcode hpc s6 p6 (by decide)
    st_3ae2
  obtain ⟨y8, s8, e8, p8, c8⟩ := spine_backT code_predStatic hcode hpc s7 p7 (by decide)
    st_3ae1
  obtain ⟨y9, s9, e9, p9, c9⟩ := spine_backT code_predStatic hcode hpc s8 p8 (by decide)
    st_3ae0
  obtain ⟨y10, s10, e10, p10, c10⟩ := spine_backT code_predStatic hcode hpc s9 p9 (by decide)
    st_3abf
  obtain ⟨y11, s11, e11, p11, c11⟩ := spine_backT code_predStatic hcode hpc s10 p10 (by decide)
    st_3abe
  obtain ⟨y12, s12, e12, p12, c12⟩ := spine_backT code_predStatic hcode hpc s11 p11 (by decide)
    st_3abd
  obtain ⟨y13, s13, e13, p13, c13⟩ := spine_backT code_predStatic hcode hpc s12 p12 (by decide)
    st_3abc
  obtain ⟨y14, s14, e14, p14, c14⟩ := spine_backT code_predStatic hcode hpc s13 p13 (by decide)
    st_3abb
  obtain ⟨y15, s15, e15, p15, c15⟩ := spine_backT code_predStatic hcode hpc s14 p14 (by decide)
    st_3aba
  obtain ⟨y16, s16, e16, p16, c16⟩ := spine_backT code_predStatic hcode hpc s15 p15 (by decide)
    st_3ab8
  obtain ⟨y17, s17, e17, p17, c17⟩ := spine_backT code_predStatic hcode hpc s16 p16 (by decide)
    st_3ab7
  obtain ⟨y18, -, e18, p18, c18⟩ := spine_backT code_predStatic hcode hpc s17 p17 (by decide)
    st_3ab5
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
  · have hlt := U256.toNat_lt m
    rw [U256.toNat_add, U256.length_toBytes]
    change (m.toNat + 4) % 2 ^ 256 + 32 ≤ m.toNat ∨ m.toNat + 4 ≤ (m.toNat + 4) % 2 ^ 256
    by_cases hw : m.toNat + 4 < 2 ^ 256
    · right; rw [Nat.mod_eq_of_lt hw]
    · left
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega


/-- The position manager's row selectors (B2a to B2h). -/
abbrev posmRowSelectors : List Nat :=
  Blanc.V4.Proof.rowB2a ++ Blanc.V4.Proof.rowB2b ++ Blanc.V4.Proof.rowB2c ++
    Blanc.V4.Proof.rowB2d ++ Blanc.V4.Proof.rowB2ef ++ Blanc.V4.Proof.rowB2h

/-- The row selectors, as numbers. -/
theorem posmRowSelectors_eq : posmRowSelectors = [157198259, 2720838757, 96595488, 257372401, 988438768, 599290589, 1115958798, 3096268766,
    731013598, 2903189499, 3712372879, 1258174780, 2447209286, 2895532248] := by
  decide +kernel

theorem balanceOf_not_row : (Bytes.toU256 (balanceSelW.toBytes.take 4)).toNat ∉ posmRowSelectors := by
  rw [posmRowSelectors_eq]
  decide +kernel

theorem empty_not_row : calldataSelector [] ∉ posmRowSelectors := by
  rw [posmRowSelectors_eq]
  decide +kernel

theorem transfer_not_row (rest : Bytes) :
    calldataSelector ((wordOf selTransfer).drop 28 ++ rest) ∉ posmRowSelectors := by
  have hlen : ((wordOf selTransfer).drop 28).length = 4 := by decide +kernel
  rw [calldataSelector_of_take (by rw [List.length_append, hlen]; omega), List.take_left' hlen,
    posmRowSelectors_eq]
  decide +kernel

/-- The hook callbacks' selectors, as numbers. -/
theorem hookCallback_selector_mem (cb : Blanc.V4.HookCallback) :
    cb.selector ∈ ([3700962638, 1877468907, 630817509, 2667986684, 567340656, 1814806142, 1465787572,
    3027972017, 3064508666, 3786714985] : List Nat) := by
  cases cb <;> decide +kernel

theorem hookCallback_not_row (cb : Blanc.V4.HookCallback) : cb.selector ∉ posmRowSelectors := by
  have apart : ∀ n ∈ ([3700962638, 1877468907, 630817509, 2667986684, 567340656, 1814806142, 1465787572,
    3027972017, 3064508666, 3786714985] : List Nat), n ∉ ([157198259, 2720838757, 96595488, 257372401, 988438768, 599290589, 1115958798, 3096268766,
    731013598, 2903189499, 3712372879, 1258174780, 2447209286, 2895532248] : List Nat) := by
    decide
  rw [posmRowSelectors_eq]
  exact apart _ (hookCallback_selector_mem cb)

/-- **A manager frame's children carry `unlockCallback`'s selector or one no position-manager row
licenses**, in every run: the callback site sends `unlockCallback`; the ether site no call data,
the ERC-20 site `transfer`'s, the `STATICCALL` site `balanceOf`'s, and the hook site a hook
callback's, none of them in rows B2a to B2h. -/
theorem managerFrame_spawn_rows {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hn : F.start.context.block.rules.stateGas = none)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hx : x ∈ Frame.Run.spine F.run) (hsp : nodeSpawn x = some sp) :
    calldataSelector sp.child.message.context.calldata = selector "unlockCallback(bytes)" ∨
      calldataSelector sp.child.message.context.calldata ∉ posmRowSelectors := by
  have hcode' : F.start.context.code = code := by rw [hcode, code_eq_managerCode]
  have hctx : x.start.context = F.start.context := spine_context_of_mem hx
  have hxn : x.start.context.block.rules.stateGas = none := by rw [hctx]; exact hn
  rcases managerFrame_spawn_site hcode hpc hx hsp with hp | hp | hp | hp | hp
  · exact .inl (managerFrame_unlock_input hcode hpc hpot hx hp hxn hsp).2.2.2.2.2.2
  · rw [(managerFrame_payEther_input hcode hpc hx hp hxn hsp).1]
    exact .inr empty_not_row
  · obtain ⟨recipient, amount, -, -, -, -, -, -, hcd⟩ := managerFrame_transfer_input hcode hpc hpot
      (fun z hz hzp => transferBranch_pred hcode' hpc hz hzp) hx hp hxn hsp
    rw [hcd]
    exact .inr (transfer_not_row _)
  · rw [static_site_balanceOf hcode hpc hx hp hxn hsp]
    exact .inr balanceOf_not_row
  · obtain ⟨entry, he, hepc, fields⟩ := managerFrame_hook_input_from_entry hcode hpc hx hp hxn hsp
    obtain ⟨callback, target, data, ret, rest, hs, hcb, -⟩ :=
      managerFrame_hookPackets hcode' hpc hpot entry he hepc
    obtain ⟨-, -, -, -, -, hcd⟩ := fields target data ret rest hs
    rw [hcd, hcb]
    exact .inr (hookCallback_not_row callback)

/-- **The `unlockCallback` child carries the forwarded data**: a child of a manager frame whose
call data carries `unlockCallback(bytes)`'s selector is spawned at `0x234b`, and is sent
`forwardedCalldata` of the frame's call data. -/
theorem managerFrame_callback_forwarded {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hn : F.start.context.block.rules.stateGas = none)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hx : x ∈ Frame.Run.spine F.run) (hsp : nodeSpawn x = some sp)
    (hsel : calldataSelector sp.child.message.context.calldata = selector "unlockCallback(bytes)") :
    sp.child.message.context.calldata = forwardedCalldata F.start.context.calldata := by
  have hcode' : F.start.context.code = code := by rw [hcode, code_eq_managerCode]
  have hctx : x.start.context = F.start.context := spine_context_of_mem hx
  have hxn : x.start.context.block.rules.stateGas = none := by rw [hctx]; exact hn
  rcases managerFrame_spawn_site hcode hpc hx hsp with hp | hp | hp | hp | hp
  · exact managerFrame_unlock_forwarded hcode hpc hpot hx hp hxn hsp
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


end Blanc.Lift.UniswapV4.PoolManager.UnlockForward

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline
  Blanc.Lift.UniswapV4.PoolManager Blanc.Lift.UniswapV4.PoolManager.UnlockForward

/-! ## H-fwd, stated -/

/-- **H-fwd.** In `items`, a call the manager's code makes (i) forwards the data of the `unlock`
it serves: from a frame entered with `unlockRequest acts`, a call with `unlockCallback`'s selector
is sent `callbackRequest acts`; (ii) to the position manager carries `unlockCallback`'s selector
or one no row licenses. -/
def ManagerForwardsTo (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items → ∀ ctx : CallContext,
    made.caller = some ctx → ctx.recipient = manager → ctx.code = managerCode →
    (∀ acts, ctx.calldata = unlockRequest acts →
        calldataSelector made.message.context.calldata = selCallbackEntry →
        made.message.context.calldata = callbackRequest acts) ∧
    (made.message.context.recipient = Posm.addr →
        calldataSelector made.message.context.calldata = selCallbackEntry ∨
        calldataSelector made.message.context.calldata ∉
          rowB2a ++ rowB2b ++ rowB2c ++ rowB2d ++ rowB2ef ++ rowB2h)

/-- **H-fwd over the withdrawal's block**, in the form of `ManagerCallbackInSpanStatement`. -/
def ManagerForwardsInSpanStatement : Prop :=
  ∀ (gasFigure : Lp.GasFigure) (hist : History) (freshAt posmFreshAt readAt : Nat) (held : Holding)
    (ask : Ask) (landing : BlockInProgress hist) (tx : Jaune.Transaction)
    (admitted : Transaction.Admitted) (execution : TopLevel.Execution),
    UnderManagerForks hist → ReadAtBlockEnds hist freshAt posmFreshAt readAt held →
    SendsAs gasFigure landing tx admitted held ask → IsRunAs landing tx admitted execution →
    ManagerForwardsTo (didSoFar landing ++ [attempt execution])

/-- **H-fwd in block form**: from the manager fresh at the end of block `freshAt`, in every later
block. -/
def ManagerForwardsStatement : Prop :=
  ∀ (hist : History) (freshAt posmFreshAt readAt : Nat),
    UnderManagerForks hist → ContractsInPlaceBy hist freshAt posmFreshAt readAt →
    ∀ blk ∈ hist.runs.drop (freshAt + 1), ManagerForwardsTo (blockDid blk)

/-! ## The request's data, forwarded -/

/-- A window of exactly the middle list's length, at its start. -/
theorem sliceD_window (A W B : Bytes) {m n : Nat} (hm : A.length = m) (hn : W.length = n) :
    (A ++ (W ++ B)).sliceD m n 0 = W := by
  subst hm hn
  unfold List.sliceD
  rw [List.drop_left, List.takeD_eq_take 0 (by rw [List.length_append]; omega),
    List.take_left]

/-- **`unlock`'s forwarding of a plain request is the plain callback**: the data of
`unlockRequest acts`, as the manager decodes and re-encodes it, is `callbackRequest acts`. -/
theorem forwardedCalldata_unlockRequest (acts : List PosmAction)
    (short : (unlockRequest acts).length < 2 ^ 63) :
    forwardedCalldata (unlockRequest acts) = callbackRequest acts := by
  have hlen4 : ((wordOf selUnlockSent).drop 28).length = 4 := by decide +kernel
  generalize hE : encodeActions acts = E at short
  have hshort : E.length < 2 ^ 63 := by
    unfold unlockRequest Lp.abiBytes at short
    rw [hE] at short
    simp only [List.length_append] at short
    omega
  have hcd : unlockRequest acts = (wordOf selUnlockSent).drop 28 ++ (wordOf 32 ++
      (wordOf E.length ++ (E ++ List.replicate ((32 - E.length % 32) % 32) 0))) := by
    unfold unlockRequest Lp.abiBytes
    rw [hE]
    simp only [List.append_assoc]
  have hword : ∀ k : Nat, (wordOf k).length = 32 := fun k => U256.length_toBytes _
  -- the offset word, and the data's offset
  have hoffWord : (unlockRequest acts).sliceD (Bytes.toU256 [0x04]).toNat 32 0 = wordOf 32 := by
    rw [hcd]
    exact sliceD_window _ _ _ (by rw [hlen4]; rfl) (hword 32)
  have hoff : unlockDataOffset (unlockRequest acts) = Bytes.toU256 [0x04] + Nat.toU256 32 := by
    unfold unlockDataOffset
    rw [hoffWord, wordOf, U256.toU256_toBytes]
  have hoffNat : (unlockDataOffset (unlockRequest acts)).toNat = 36 := by
    rw [hoff]
    decide +kernel
  -- the length word
  have hlenWord : (unlockRequest acts).sliceD 36 32 0 = wordOf E.length := by
    rw [hcd, ← List.append_assoc]
    exact sliceD_window _ _ _ (by rw [List.length_append, hlen4, hword]) (hword _)
  have hlen : unlockDataLength (unlockRequest acts) = Nat.toU256 E.length := by
    unfold unlockDataLength
    rw [hoffNat, hlenWord, wordOf, U256.toU256_toBytes]
  have hlenNat : (unlockDataLength (unlockRequest acts)).toNat = E.length := by
    rw [hlen, U256.toNat_toU256_of_lt (by omega)]
  -- the data
  have hdataNat : (unlockDataOffset (unlockRequest acts) + Bytes.toU256 [0x20]).toNat = 68 := by
    rw [hoff]
    decide +kernel
  have hdata : (unlockRequest acts).sliceD 68 E.length 0 = E := by
    rw [hcd, ← List.append_assoc, ← List.append_assoc]
    exact sliceD_window _ _ _ (by simp only [List.length_append, hlen4, hword]) rfl
  unfold forwardedCalldata
  rw [hdataNat, hlenNat, hdata, hlen]
  unfold callbackRequest Lp.abiBytes
  rw [hE, show unlockSelW.toBytes.take 4 = (wordOf selCallbackEntry).drop 28 by decide +kernel,
    show (Bytes.toU256 [0x20]).toBytes = wordOf 32 by decide +kernel]
  simp only [wordOf, List.append_assoc]

/-! ## H-fwd in a frame -/

/-- **H-fwd for one call**: a call the manager's code makes, from a frame with the entry facts. -/
theorem forwards_of_site {G w : Frame.Run.Node} {sp : Spawn} {made : Call} (hG : FrameEntryFacts G)
    (hw : w ∈ Frame.Run.spine G.run) (hsp : nodeSpawn w = some sp)
    (hcaller : made.caller = some w.start.context) (hmsg : made.message = sp.child.message) :
    ∀ ctx : CallContext, made.caller = some ctx → ctx.recipient = manager → ctx.code = managerCode →
      (∀ acts, ctx.calldata = unlockRequest acts →
          calldataSelector made.message.context.calldata = selCallbackEntry →
          made.message.context.calldata = callbackRequest acts) ∧
      (made.message.context.recipient = Posm.addr →
          calldataSelector made.message.context.calldata = selCallbackEntry ∨
          calldataSelector made.message.context.calldata ∉
            rowB2a ++ rowB2b ++ rowB2c ++ rowB2d ++ rowB2ef ++ rowB2h) := by
  intro ctx hc hrec _
  rw [hcaller, Option.some.injEq] at hc
  subst hc
  have wctx : w.start.context = G.start.context := spine_context G.run w hw
  have grec : G.start.context.recipient = manager := by rw [← wctx]; exact hrec
  have hcode := hG.executes grec
  have hpot := entryFacts_spine_memPotential hG
  rw [hmsg]
  refine ⟨fun acts hreq hsel => ?_, fun _ => ?_⟩
  · rw [managerFrame_callback_forwarded hcode hG.entered.pc hG.noStateGas hpot hw hsp hsel,
      ← wctx, hreq]
    apply forwardedCalldata_unlockRequest
    rw [← hreq, wctx]
    exact hG.calldata
  · exact managerFrame_spawn_rows hcode hG.entered.pc hG.noStateGas hpot hw hsp

/-- **H-fwd over what a frame did.** -/
theorem frame_didForwards {F : Frame.Run.Node} (facts : FrameEntryFacts F) :
    ManagerForwardsTo (did F.run) := by
  intro made inside after hm
  obtain ⟨G, w, sp, hG, hw, hsp, hcaller, hmsg⟩ :=
    did_call_site (P := FrameEntryFacts)
      (fun run hP hw hs hen => hP.childAt hw run hs hen) F facts made inside after hm
  exact forwards_of_site hG hw hsp hcaller hmsg

/-- **H-fwd over what a frame tried**, kept or not. -/
theorem frame_triedForwards {F : Frame.Run.Node} (facts : FrameEntryFacts F) :
    ManagerForwardsTo (tried F.run) := by
  intro made inside after hm
  obtain ⟨G, w, sp, hG, hw, hsp, hcaller, hmsg⟩ :=
    tried_call_site (P := FrameEntryFacts)
      (fun run hP hw hs hen => hP.childAt hw run hs hen) F facts made inside after hm
  exact forwards_of_site hG hw hsp hcaller hmsg

/-! ## H-fwd over the withdrawal's block -/

private theorem rootForwards {root : TopLevel.Execution}
    (facts : FrameEntryFacts ⟨root.running, root.outcome, root.run⟩) :
    ManagerForwardsTo [executionDid root] := by
  intro made inside after hm
  simp only [executionDid, everywhere, List.append_nil] at hm
  rcases List.mem_cons.mp hm with h | hin
  · cases h
    intro ctx hc
    cases hc
  · by_cases hsucc : succeeded root.settled = true
    · rw [ite_eq_left hsucc] at hin
      exact frame_didForwards facts made inside after hin
    · rw [ite_eq_right hsucc, everywhere] at hin
      cases hin

/-- **H-fwd over the withdrawal's block, proved.** -/
theorem managerForwardsInSpan : ManagerForwardsInSpanStatement := by
  intro _ hist freshAt _ _ _ _ landing tx admitted execution forks read sends run
  have fresh : FreshAtBlockEnd hist freshAt := read.1.1.1
  obtain ⟨landingCode, rootsCode⟩ := landing_rootCode forks fresh landing
  have entered : ∀ root ∈ landing.pre.executions ++ landing.txs.executions,
      root.running.Entered := by
    intro root member
    obtain ⟨record, hrec, entry⟩ := List.mem_filterMap.mp
      (show root ∈ (⟨landing.pre.records ++ landing.txs.records, landing.txs.final⟩ :
        Body.RecordedResult).executions by rw [executions_joined]; exact member)
    rcases List.mem_append.mp hrec with inPre | inTxs
    · exact Body.runRecorded_preExecution_entered landing.gasLimit_lt landing.preRan record inPre
        root entry
    · exact Body.runRecorded_transactionOperations_entered landing.gasLimit_lt landing.earlier
        landing.txsRan record inTxs root entry
  have short : ∀ root ∈ landing.pre.executions ++ landing.txs.executions,
      root.running.context.calldata.length < 2 ^ 63 := by
    intro root member
    obtain ⟨record, hrec, entry⟩ := List.mem_filterMap.mp
      (show root ∈ (⟨landing.pre.records ++ landing.txs.records, landing.txs.final⟩ :
        Body.RecordedResult).executions by rw [executions_joined]; exact member)
    rcases List.mem_append.mp hrec with inPre | inTxs
    · exact Body.runRecorded_preExecution_calldata_length_lt_two_pow_63 landing.gasLimit_lt
        landing.preRan record inPre root entry
    · exact Body.runRecorded_transactionOperations_calldata_length_lt_two_pow_63
        landing.gasLimit_lt landing.earlier landing.txsRan record inTxs root entry
  have rootsOK := Lp.rootsOK_of_landing landing entered short
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have executionFacts : FrameEntryFacts ⟨execution.running, execution.outcome, execution.run⟩ := by
    obtain ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩ := run
    exact (execution_rootEntry sends.2.2.1 ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩).facts
      (transactionStart_rootCode noGas landingCode hp framed entry).1
  intro made inside after hm
  rcases mem_everywhere_append.mp hm with inSoFar | inAttempt
  · obtain ⟨root, member, inRoot⟩ := mem_everywhere_executions inSoFar
    exact rootForwards ((rootsOK root member).facts (rootsCode root member)) made inside after
      inRoot
  · rw [attempt, CallMade.attempt, everywhere, everywhere, List.append_nil] at inAttempt
    rcases List.mem_cons.mp inAttempt with h | inKept
    · cases h
      intro ctx hc
      cases hc
    · obtain ⟨inside', inTried⟩ := mem_everywhere_keeping Lp.Ours _ inKept
      exact frame_triedForwards executionFacts made inside' after inTried

/-- **H-fwd in block form, proved.** -/
theorem managerForwards : ManagerForwardsStatement := by
  intro hist freshAt _ _ forks inPlace blk hblk
  have fresh : FreshAtBlockEnd hist freshAt := inPlace.1.1
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hblk
  rw [List.length_drop] at hi
  rw [List.getElem_drop] at hget
  subst hget
  have hn : freshAt + 1 + i < hist.runs.length := by omega
  intro made inside after hm
  obtain ⟨root, hroot, hin⟩ := mem_everywhere_blockDid.mp hm
  simp only [executionDid, everywhere, List.append_nil] at hin
  rcases List.mem_cons.mp hin with h | hin
  · cases h
    intro ctx hc
    cases hc
  · by_cases hsucc : succeeded root.settled = true
    · rw [ite_eq_left hsucc] at hin
      have hcode := (managerCodeFromFresh forks fresh _ hn (by omega)).2 (by omega) root hroot
      have hfacts := FrameEntryFacts.ofRoot (List.getElem_mem hn) hroot hcode
      exact frame_didForwards hfacts made inside after hin
    · rw [ite_eq_right hsucc, everywhere] at hin
      cases hin



end Blanc.V4.Proof
