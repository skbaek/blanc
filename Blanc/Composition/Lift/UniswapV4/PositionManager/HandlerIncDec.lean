import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerModifyCall

/-! # The deployed `DECREASE_LIQUIDITY` and `INCREASE_LIQUIDITY` handlers

Row B2f of goal `blanc-uniswap-line-v1`, family (C). The decrease body at `0x4a0e` reads the lock's
transient word (`msgSender()`, the `TLOAD` at `0x4a38`), runs the `onlyIfApproved` check (`0x32b6`)
for that word and the token, reads the position (`0x2669`), checks and negates the liquidity
(`0x507e`, `0x3e06`), calls `_modifyLiquidity` (`0x56fc`), and checks the deltas against the minima
(`0x50b0`, `0x50ed`). The increase body at `0x4b63` is the same with its read at `0x4b8d`, no
negation, and the maxima check (`0x57de`) for the minima's.

`decreaseWalk` and `increaseWalk` walk each handler from its entry to its return, for any
obligations: no node stores (so the store obligation `S` is arbitrary); every spawn is static, or
the manager's `modifyLiquidity` called after the check's node for the token (only static calls
between) with the token `x0` as the salt, or a call whose data begins with
`notifyModifyLiquidity`'s first byte `0xd8`. The handler returns with a valid free-memory pointer.
Their inputs are a valid free-memory pointer at the entry (`fmp`) and the hook data's length bound
(`len`).

`tload_ret_site` and `tload_pc_ret` generalize `HandlerLockSites.burn_tload_site` and
`HandlerBurn.tload_pc_or` from the burn's read to any read named by the return address pushed
after it (candidates for hoisting).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerIncDec

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerBurnCall HandlerBurnNotify
  HandlerModifyCall
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (lockKey lockWord)
open HandlerLockSites (tloadSites retAt tload_site)

/-! ### The handlers' reads of the lock -/

/-- **A handler's read of the lock**: a `TLOAD` at an instruction start followed by `PUSH ret` is at
`site`, given the census scan for `ret` and `site`. -/
theorem tload_ret_site {ret : List UInt8} {site p : Nat} {hp : ret.length ≤ 32}
    (scan : tloadSites.all (retAt ret site) = true) (hs : StartAt code p)
    (h1 : code.getOp p = some (.next (.plain .tload)))
    (h2 : code.getOp (p + 1) = some (.next (.push ret hp))) : p = site := by
  have h := List.all_eq_true.mp scan p (tload_site hs h1)
  rw [retAt, CallSites.decT_apply, h2] at h
  simpa only [bne_self_eq_false, Bool.false_or, beq_iff_eq] using h

theorem decrease_ret_scan : tloadSites.all (retAt [0x4a, 0x42] 0x4a38) = true := by decide +kernel

theorem increase_ret_scan : tloadSites.all (retAt [0x4b, 0x97] 0x4b8d) = true := by decide +kernel

theorem deltas_ret_scan : tloadSites.all (retAt [0x4a, 0xac] 0x4aa2) = true := by decide +kernel

/-- A handler's read of the lock (`TLOAD`, then `PUSH ret`) is at `site`, unless the frame stopped
there. -/
theorem tload_pc_ret {c : Cert} {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {f : SFunc}
    {ret : List UInt8} {site : Nat} {hp : ret.length ≤ 32}
    (scan : tloadSites.all (retAt ret site) = true)
    (hs : SFunc.RunPrefix c nd (.next (.plain .tload) (.next (.push ret hp) f)) endN) :
    nd.parentNext = none ∨
      (nd.start.context.code = code → StartAt code nd.start.pc → nd.start.pc = site) := by
  cases hs with
  | cut _ hpn => exact .inl hpn
  | @next _ n1 _ _ _ hop _ hpn _ hs' =>
    refine .inr fun hcode hstart => ?_
    have hop' : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .tload)) := hop
    have pc1 : n1.start.pc = nd.start.pc + 1 := by
      rcases parentNext_step hpn with h | ⟨_, _, h⟩
      · rcases step_next_pc h with ⟨n, hn, hpc⟩ | ⟨j, hj, -⟩
        · cases hop'.symm.trans hn
          exact hpc
        · rw [hop'] at hj; cases hj
      · obtain ⟨x, hx, -⟩ := step_spawn_pc h
        rw [hop'] at hx; cases hx
    have op1 : n1.start.context.code.getOp n1.start.pc = some (.next (.push ret hp)) := by
      cases hs' with
      | cut hop1 _ => exact hop1
      | next hop1 _ _ _ _ => exact hop1
    rw [(parentNext_context hpn).1, hcode, pc1] at op1
    rw [hcode] at hop'
    exact tload_ret_site scan hstart hop' op1

/-! ### The decrease -/

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **The decrease handler, from `0x4a0e` to its return.** No node stores; every spawn is static,
or the manager's `modifyLiquidity` called after the check's node for the token `x0` (only static
calls between) with `0 - x1` (two's complement) as word 7, `x0` as the salt, and the hook data `x4`/`x5` (length word 10, bytes from `0x164`), or a call whose data begins with `0xd8`. It returns with a
valid free-memory pointer. Its inputs are the entry's valid free-memory pointer (`fmp`) and the
hook data's length bound (`len`). -/
theorem decreaseWalkLZ (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 x5 ret : U256}
    (hLiq : ∀ g x s, GuardAt F g x0 → (loadedOwner F.start.context g.start.state.world x0).toU256 ≠ 0 →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = (Bytes.toU256 [] - x1).toNat →
      calldataWord s.child.message.context.calldata 8 = x0.toNat →
      calldataWord s.child.message.context.calldata 10 = x5.toNat →
      (s.child.message.context.calldata.drop 0x164).take x5.toNat =
        F.start.context.calldata.sliceD x4.toNat x5.toNat 0 → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (fmp : FmpOk M) (len : x5.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4a0e_c265 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) :
    Ahead F S C nd ek := by
  refine SAhead.start fun g0 _ => ?_
  dsimp only [t_4a0e_c265] at hs
  step_spine_all
  simp only [List.set] at hst
  rcases tload_pc_ret decrease_ret_scan hs with last | pcR
  · cases hs with
    | cut hop hpn => exact SpineCut.cut (R := SAhead F g0 S C) hop rfl (by intro h; cases h) hpn
    | next _ _ hpn _ _ => rw [last] at hpn; cases hpn
  generalize hr : nx = r at hs hc hst hm hw pcR ⊢
  refine SAhead.rebase ?_
  have hwR := hw
  refine cpsPre_tload (R := SAhead F r S C) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  clear * - rules hLiq hNotify k hs hc hst hm hw fmp len pcR hwR
  refine SAhead.enterCall (show cert.prog[167]? = some t_32b6_c167 from rfl) hs hc hst hm hw ?_
  intro gN ek' _ gpc hs hc hst hm gw cont
  refine SAhead.rebaseFrom fun locR _ => ?_
  have lockRead : LockReadAt F gN :=
    ⟨r, locR.subset (spine_self_mem r), fun hcode hstart => by rw [pcR hcode hstart]; decide,
      hwR.trans gw.symm⟩
  clear pcR hwR locR
  have gc := hc
  refine guardWalkZ hs hc hst hm gw ?_
  intro mid v M1 same hc hst hm hw pass owner fm1
  have ownerNZ : (loadedOwner F.start.context gN.start.state.world x0).toU256 ≠ 0 := by
    rw [gw]; exact owner
  clear owner
  have f1 := fm1 fmp
  clear fm1 fmp
  have hs := cont mid same
  clear cont same
  show SAhead F gN S C mid ek
  dsimp only [t_4a42_c265] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F gN S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)
  intro nx nz hs hc hst hm hw
  have pc : gN.start.pc = 0x32b6 := by rw [gpc]; decide +kernel
  have v0 : v ≠ 0 := by intro h; rw [h] at nz; exact absurd nz (by decide)
  have key : Bytes.toU256 [10, 237, 214, 189, 225, 14, 58, 162, 173, 236, 9, 43, 2, 163, 227, 232, 5,
      121, 85, 22, 205, 164, 31, 39, 170, 20, 91, 143, 48, 10, 248, 122] = lockKey := by decide +kernel
  have pass' := pass v0
  rw [key] at pass'
  have guard : GuardAt F gN x0 := ⟨pc, gc, by rw [gw]; exact pass', lockRead⟩
  clear * - rules hLiq hNotify k hs hc hst hm hw guard ownerNZ f1 len
  show SAhead F gN S C nx ek
  dsimp only [t_4a48_c265] at hs
  step_spine_all
  have f1 := fmpOk_carry hm (by fmp_simp) f1
  refine SAhead.enterCall (show cert.prog[160]? = some t_2669_c160 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine positionS f1 hs hc hst hm hw ?_
  intro mid i0 i1 M2 same hc hst hm f2
  have hs := cont mid same
  clear * - rules hLiq hNotify k hs hc hst hm guard ownerNZ f2 len
  obtain ⟨W2, hw⟩ : ∃ W2, mid.start.state.world = W2 := ⟨_, rfl⟩
  show SAhead F gN S C mid ek
  dsimp only [t_4a65_c265] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[294]? = some t_507e_c294 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine toInt294 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show SAhead F gN S C mid ek
  dsimp only [t_42ac_c265] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[150]? = some t_3e06_c150 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine neg150 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show SAhead F gN S C mid ek
  dsimp only [t_4a6d_c265] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[295]? = some t_56fc_c295 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine modify295L rules
    (fun x s loc pre sp sel liq word hl hd => hLiq gN x s guard ownerNZ loc pre sp sel liq word hl hd)
    hNotify
    len f2 hs hc hst hm hw ?_
  intro mid v1 v2 M3 same hc hst hm f3
  have hs := cont mid same
  have hw : mid.start.state.world = mid.start.state.world := rfl
  clear * - k hs hc hst hm hw f3
  show EAhead F gN S C mid ek
  dsimp only [t_4a73_c265] at hs
  step_spine_all
  refine EAhead.enterCall (show cert.prog[145]? = some t_50b0_c145 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine delta145 hs hc hst hm hw ?_
  intro mid v same hc hst hm hw
  have hs := cont mid same
  show EAhead F gN S C mid ek
  dsimp only [t_435d_c265] at hs
  step_spine_all
  refine EAhead.enterCall (show cert.prog[146]? = some t_50ed_c146 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine minima146 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show EAhead F gN S C mid ek
  dsimp only [t_02b5_c265] at hs
  step_spine_all
  refine cpsPre_ret (R := EAhead F gN S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact EAhead.drop (k mid _ same hc hst hm f3)

/-- **The decrease handler** (`decreaseWalkLZ` without the owner's being nonzero at the check). -/
theorem decreaseWalkL (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 x5 ret : U256}
    (hLiq : ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = (Bytes.toU256 [] - x1).toNat →
      calldataWord s.child.message.context.calldata 8 = x0.toNat →
      calldataWord s.child.message.context.calldata 10 = x5.toNat →
      (s.child.message.context.calldata.drop 0x164).take x5.toNat =
        F.start.context.calldata.sliceD x4.toNat x5.toNat 0 → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (fmp : FmpOk M) (len : x5.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4a0e_c265 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) :
    Ahead F S C nd ek :=
  decreaseWalkLZ rules (fun g x s gd _ => hLiq g x s gd) hNotify fmp len hs hc hst hm hw k


/-- **The decrease handler** (`decreaseWalkL` without the liquidity word). -/
theorem decreaseWalk (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 x5 ret : U256}
    (hLiq : ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (fmp : FmpOk M) (len : x5.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4a0e_c265 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) :
    Ahead F S C nd ek :=
  decreaseWalkL rules (fun g x s gd loc pre sp sel _ word _ _ => hLiq g x s gd loc pre sp sel word) hNotify fmp len hs hc
    hst hm hw k

/-- **The increase handler, from `0x4b63` to its return.** No node stores; every spawn is static,
or the manager's `modifyLiquidity` called after the check's node for the token `x0` (only static
calls between) with `x1` as word 7, `x0` as the salt, and the hook data `x4`/`x5` (length word 10, bytes from `0x164`), or a call whose data begins with `0xd8`. It returns with a
valid free-memory pointer. Its inputs are the entry's valid free-memory pointer (`fmp`) and the
hook data's length bound (`len`). -/
theorem increaseWalkLZ (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 x5 ret : U256}
    (hLiq : ∀ g x s, GuardAt F g x0 → (loadedOwner F.start.context g.start.state.world x0).toU256 ≠ 0 →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = x1.toNat →
      calldataWord s.child.message.context.calldata 8 = x0.toNat →
      calldataWord s.child.message.context.calldata 10 = x5.toNat →
      (s.child.message.context.calldata.drop 0x164).take x5.toNat =
        F.start.context.calldata.sliceD x4.toNat x5.toNat 0 → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (fmp : FmpOk M) (len : x5.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4b63_c262 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) :
    Ahead F S C nd ek := by
  refine SAhead.start fun g0 _ => ?_
  dsimp only [t_4b63_c262] at hs
  step_spine_all
  simp only [List.set] at hst
  rcases tload_pc_ret increase_ret_scan hs with last | pcR
  · cases hs with
    | cut hop hpn => exact SpineCut.cut (R := SAhead F g0 S C) hop rfl (by intro h; cases h) hpn
    | next _ _ hpn _ _ => rw [last] at hpn; cases hpn
  generalize hr : nx = r at hs hc hst hm hw pcR ⊢
  refine SAhead.rebase ?_
  have hwR := hw
  refine cpsPre_tload (R := SAhead F r S C) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  clear * - rules hLiq hNotify k hs hc hst hm hw fmp len pcR hwR
  refine SAhead.enterCall (show cert.prog[167]? = some t_32b6_c167 from rfl) hs hc hst hm hw ?_
  intro gN ek' _ gpc hs hc hst hm gw cont
  refine SAhead.rebaseFrom fun locR _ => ?_
  have lockRead : LockReadAt F gN :=
    ⟨r, locR.subset (spine_self_mem r), fun hcode hstart => by rw [pcR hcode hstart]; decide,
      hwR.trans gw.symm⟩
  clear pcR hwR locR
  have gc := hc
  refine guardWalkZ hs hc hst hm gw ?_
  intro mid v M1 same hc hst hm hw pass owner fm1
  have ownerNZ : (loadedOwner F.start.context gN.start.state.world x0).toU256 ≠ 0 := by
    rw [gw]; exact owner
  clear owner
  have f1 := fm1 fmp
  clear fm1 fmp
  have hs := cont mid same
  clear cont same
  show SAhead F gN S C mid ek
  dsimp only [t_4b97_c262] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F gN S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)
  intro nx nz hs hc hst hm hw
  have pc : gN.start.pc = 0x32b6 := by rw [gpc]; decide +kernel
  have v0 : v ≠ 0 := by intro h; rw [h] at nz; exact absurd nz (by decide)
  have key : Bytes.toU256 [10, 237, 214, 189, 225, 14, 58, 162, 173, 236, 9, 43, 2, 163, 227, 232, 5,
      121, 85, 22, 205, 164, 31, 39, 170, 20, 91, 143, 48, 10, 248, 122] = lockKey := by decide +kernel
  have pass' := pass v0
  rw [key] at pass'
  have guard : GuardAt F gN x0 := ⟨pc, gc, by rw [gw]; exact pass', lockRead⟩
  clear * - rules hLiq hNotify k hs hc hst hm hw guard ownerNZ f1 len
  show SAhead F gN S C nx ek
  dsimp only [t_4b9d_c262] at hs
  step_spine_all
  have f1 := fmpOk_carry hm (by fmp_simp) f1
  refine SAhead.enterCall (show cert.prog[160]? = some t_2669_c160 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine positionS f1 hs hc hst hm hw ?_
  intro mid i0 i1 M2 same hc hst hm f2
  have hs := cont mid same
  clear * - rules hLiq hNotify k hs hc hst hm guard ownerNZ f2 len
  obtain ⟨W2, hw⟩ : ∃ W2, mid.start.state.world = W2 := ⟨_, rfl⟩
  show SAhead F gN S C mid ek
  dsimp only [t_4bb7_c262] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[294]? = some t_507e_c294 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine toInt294 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show SAhead F gN S C mid ek
  dsimp only [t_4a6d_c262] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[295]? = some t_56fc_c295 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine modify295L rules
    (fun x s loc pre sp sel liq word hl hd => hLiq gN x s guard ownerNZ loc pre sp sel liq word hl hd)
    hNotify
    len f2 hs hc hst hm hw ?_
  intro mid v1 v2 M3 same hc hst hm f3
  have hs := cont mid same
  have hw : mid.start.state.world = mid.start.state.world := rfl
  clear * - k hs hc hst hm hw f3
  show EAhead F gN S C mid ek
  dsimp only [t_4a73_c262] at hs
  step_spine_all
  refine EAhead.enterCall (show cert.prog[145]? = some t_50b0_c145 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine delta145 hs hc hst hm hw ?_
  intro mid v same hc hst hm hw
  have hs := cont mid same
  show EAhead F gN S C mid ek
  dsimp only [t_4b5e_c262] at hs
  step_spine_all
  refine EAhead.enterCall (show cert.prog[296]? = some t_57de_c296 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine validate296 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show EAhead F gN S C mid ek
  dsimp only [t_02b5_c262] at hs
  step_spine_all
  refine cpsPre_ret (R := EAhead F gN S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact EAhead.drop (k mid _ same hc hst hm f3)

/-- **The increase handler** (`increaseWalkLZ` without the owner's being nonzero at the check). -/
theorem increaseWalkL (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 x5 ret : U256}
    (hLiq : ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = x1.toNat →
      calldataWord s.child.message.context.calldata 8 = x0.toNat →
      calldataWord s.child.message.context.calldata 10 = x5.toNat →
      (s.child.message.context.calldata.drop 0x164).take x5.toNat =
        F.start.context.calldata.sliceD x4.toNat x5.toNat 0 → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (fmp : FmpOk M) (len : x5.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4b63_c262 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) :
    Ahead F S C nd ek :=
  increaseWalkLZ rules (fun g x s gd _ => hLiq g x s gd) hNotify fmp len hs hc hst hm hw k


/-- **The increase handler** (`increaseWalkL` without the liquidity word). -/
theorem increaseWalk (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 x5 ret : U256}
    (hLiq : ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (fmp : FmpOk M) (len : x5.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4b63_c262 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) :
    Ahead F S C nd ek :=
  increaseWalkL rules (fun g x s gd loc pre sp sel _ word _ _ => hLiq g x s gd loc pre sp sel word) hNotify fmp len hs hc
    hst hm hw k

end

end Blanc.Lift.UniswapV4.PositionManager.HandlerIncDec
