import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerIncDec
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerMemKeep
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerDeltasReads
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerPositionRead

/-! # The deployed `INCREASE_LIQUIDITY_FROM_DELTAS` handler

Row B2f of goal `blanc-uniswap-line-v1`, family (C). The handler at `0x4a79` (entry 264) checks
that the locker may use the token (`onlyIfApproved`, as `burn` and `increaseLiquidity` do), reads
the position's pool key, the pool's `slot0` and the two currencies' deltas from the manager by static
calls (`HandlerDeltasReads`), computes the liquidity with the deployed `TickMath` and
`LiquidityAmounts` (pure: `HandlerMemKeep`), and then modifies the position like
`increaseLiquidity` (`HandlerModifyCall.modify295`, with salt the token and the hook data's length
its last argument). It stores nothing.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecDeltas

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerBurnCall HandlerBurnNotify
  HandlerModifyCall HandlerIncDec HandlerMemKeep HandlerDeltasReads HandlerPositionRead
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (lockKey lockWord)

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

private theorem allocated_keyBelow {M M' : Memory} {p : U256}
    (kept : AllocatedMemoryKept M M') (below : KeyBelow M p) : KeyBelow M' p :=
  ⟨below.1, below.2.trans kept.grew⟩

private theorem allocated_keyAt {M M' : Memory} {p : U256}
    (kept : AllocatedMemoryKept M M') (below : KeyBelow M p) : keyAt M' p = keyAt M p := by
  obtain ⟨low, high⟩ := below
  unfold keyAt
  have word (j : Nat) (lo : 0x60 ≤ j) (hi : j + 32 ≤ (M.wordAt 0x40).toNat) :
      M'.wordAt j = M.wordAt j :=
    Memory.wordAt_eq_of_agreeOn (kept.bytes.mono lo hi)
  rw [word _ low (by omega), word _ (by omega) (by omega), word _ (by omega) (by omega),
    word _ (by omega) (by omega), word _ (by omega) (by omega)]

/-- Action `0x04` sends the position read in the world of its own approval check. -/
theorem deltasWalkAtGuard (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 ret : U256}
    (safe : SendsSafe C)
    (hLiq : ∀ g x s, GuardAt F g x0 →
      (loadedOwner F.start.context g.start.state.world x0).toU256 ≠ 0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat →
      calldataWord s.child.message.context.calldata 10 = x4.toNat →
      (s.child.message.context.calldata.drop 0x164).take x4.toNat =
        F.start.context.calldata.sliceD x3.toNat x4.toNat 0 →
      (∃ liq, PosmCallAtGuard F g x x0 liq (F.start.context.calldata.sliceD x3.toNat x4.toNat 0)
        s.child.message.context.calldata) → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (fmp : FmpOk M) (len : x4.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4a79_c264 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) :
    Ahead F S C nd ek := by
  refine SAhead.start fun g0 _ => ?_
  dsimp only [t_4a79_c264] at hs
  step_spine_all
  simp only [List.set] at hst
  rcases tload_pc_ret deltas_ret_scan hs with last | pcR
  · cases hs with
    | cut hop hpn => exact SpineCut.cut (R := SAhead F g0 S C) hop rfl (by intro h; cases h) hpn
    | next _ _ hpn _ _ => rw [last] at hpn; cases hpn
  generalize hr : nx = r at hs hc hst hm hw pcR ⊢
  refine SAhead.rebase ?_
  have hwR := hw
  refine cpsPre_tload (R := SAhead F r S C) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  clear * - rules safe hLiq hNotify k hs hc hst hm hw fmp len pcR hwR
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
  dsimp only [t_4aac_c264] at hs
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
  clear * - rules safe hLiq hNotify k hs hc hst hm hw guard ownerNZ f1 len gw
  show SAhead F gN S C nx ek
  dsimp only [t_4ab2_c264] at hs
  step_spine_all
  have f1 := fmpOk_carry hm (by fmp_simp) f1
  refine SAhead.enterCall (show cert.prog[160]? = some t_2669_c160 from rfl) hs hc hst hm hw ?_
  intro y ek' _ ypc hs hc hst hm hw cont
  refine SAhead.rebaseFrom fun locG preY => ?_
  have ykey : PosmKeyAt F y x0 := ⟨locG.subset preY.mem, ypc.trans (by decide +kernel), hc,
    by rw [hst]; rfl⟩
  have yw := hw
  have gy := yw.trans gw.symm
  refine positionV f1 hs hc hst hm hw ?_
  intro mid i0 i1 M2 same hc hst hm f2 _ hI kb1 kb2 seen pkm
  rw [← gw] at seen
  have hs := cont mid same
  have kb : KeyBelow M2 i1 := ⟨kb1, kb2⟩
  have key := keyAt_posKeyMem pkm
  clear * - rules safe hLiq hNotify k hs hc hst hm guard ownerNZ f2 len kb key hI locG preY seen ykey yw gy
  have hw : mid.start.state.world = mid.start.state.world := rfl
  show SAhead F y S C mid ek
  dsimp only [t_4ac8_c264] at hs
  step_spine_all
  simp only [List.set] at hst
  refine SAhead.enterCall (show cert.prog[297]? = some t_5264_c297 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine slot0Keeping rules safe f2 hs hc hst hm hw ?_
  intro mid v0 v1 v2 v3 M3 same hc hst hm f3 kept
  have hs := cont mid same
  have key := (allocated_keyAt kept kb).trans key
  have kb := allocated_keyBelow kept kb
  clear * - rules safe hLiq hNotify k hs hc hst hm guard ownerNZ f3 len kb key hI locG preY seen ykey yw gy
  obtain ⟨W3, hw⟩ : ∃ W3, mid.start.state.world = W3 := ⟨_, rfl⟩
  show SAhead F y S C mid ek
  dsimp only [t_4b0d_c264] at hs
  step_spine_all
  refine SAhead.staticOverMem (show cert.prog[298]? = some t_5303_c298 from rfl)
    (show cert.entries[298]? = some ⟨0x5303, [.unk, .ret], 1⟩ from rfl) (by decide +kernel)
    hs hc hst hm ?_
  intro mid out ol hc hst hm hs
  obtain ⟨t0, rfl⟩ := List.length_eq_one_iff.mp ol
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.drop_succ_cons, List.drop_zero,
    List.singleton_append] at hst
  have hw : mid.start.state.world = mid.start.state.world := rfl
  show SAhead F y S C mid ek
  dsimp only [t_4b1f_c264] at hs
  step_spine_all
  refine SAhead.staticOverMem (show cert.prog[298]? = some t_5303_c298 from rfl)
    (show cert.entries[298]? = some ⟨0x5303, [.unk, .ret], 1⟩ from rfl) (by decide +kernel)
    hs hc hst hm ?_
  intro mid out ol hc hst hm hs
  obtain ⟨t1, rfl⟩ := List.length_eq_one_iff.mp ol
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.drop_succ_cons, List.drop_zero,
    List.singleton_append] at hst
  have hw : mid.start.state.world = mid.start.state.world := rfl
  show SAhead F y S C mid ek
  dsimp only [t_4b2e_c264] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[299]? = some t_4ddd_c299 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine deltaKeeping rules safe f3 hs hc hst hm hw ?_
  intro mid d0 M4 same hc hst hm f4 kept
  have hs := cont mid same
  have key := (allocated_keyAt kept kb).trans key
  have kb := allocated_keyBelow kept kb
  clear * - rules safe hLiq hNotify k hs hc hst hm guard ownerNZ f4 len kb key hI locG preY seen ykey yw gy
  obtain ⟨W4, hw⟩ : ∃ W4, mid.start.state.world = W4 := ⟨_, rfl⟩
  show SAhead F y S C mid ek
  dsimp only [t_4b41_c264] at hs
  step_spine_all
  have f4 := fmpOk_carry hm (by fmp_simp) f4
  refine SAhead.enterCall (show cert.prog[299]? = some t_4ddd_c299 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine deltaKeeping rules safe f4 hs hc hst hm hw ?_
  intro mid d1 M5 same hc hst hm f5 kept
  have hs := cont mid same
  have key := (allocated_keyAt kept kb).trans key
  have kb := allocated_keyBelow kept kb
  clear * - rules safe hLiq hNotify k hs hc hst hm guard ownerNZ f5 len kb key hI locG preY seen ykey yw gy
  obtain ⟨W5, hw⟩ : ∃ W5, mid.start.state.world = W5 := ⟨_, rfl⟩
  show SAhead F y S C mid ek
  dsimp only [t_45d2_c264] at hs
  step_spine_all
  refine SAhead.staticOverMem (show cert.prog[300]? = some t_564f_c300 from rfl)
    (show cert.entries[300]? = some ⟨0x564f, [.unk, .unk, .unk, .unk, .unk, .ret], 1⟩ from rfl)
    (by decide +kernel) hs hc hst hm ?_
  intro mid out ol hc hst hm hs
  obtain ⟨l0, rfl⟩ := List.length_eq_one_iff.mp ol
  simp only [List.length_cons, List.length_nil, Nat.reduceAdd, List.drop_succ_cons,
    List.singleton_append] at hst
  have hw : mid.start.state.world = mid.start.state.world := rfl
  show SAhead F y S C mid ek
  dsimp only [t_4b58_c264] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[294]? = some t_507e_c294 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine toInt294 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show SAhead F y S C mid ek
  dsimp only [t_4a6d_c264] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[295]? = some t_56fc_c295 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine modify295P rules ?_ (fun _ => hNotify) len f5 hs hc hst hm hw ?_
  · intro x s _ pre sp sel _ salt hl hd _ _ data _ _
    obtain ⟨_, full, kq⟩ := data
    rw [kq kb, key, hI, ← yw] at full
    exact hLiq gN x s guard ownerNZ locG (preY.trans pre) sp sel salt hl hd
      ⟨_, y, ykey, preY, pre, gy, seen, full⟩
  intro mid v1 v2 M6 same hc hst hm f6 _
  have hs := cont mid same
  have hw : mid.start.state.world = mid.start.state.world := rfl
  clear * - k hs hc hst hm hw f6
  show EAhead F y S C mid ek
  dsimp only [t_4a73_c264] at hs
  step_spine_all
  refine EAhead.enterCall (show cert.prog[145]? = some t_50b0_c145 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine delta145 hs hc hst hm hw ?_
  intro mid v same hc hst hm hw
  have hs := cont mid same
  show EAhead F y S C mid ek
  dsimp only [t_4b5e_c264] at hs
  step_spine_all
  refine EAhead.enterCall (show cert.prog[296]? = some t_57de_c296 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine validate296 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show EAhead F y S C mid ek
  dsimp only [t_02b5_c264] at hs
  step_spine_all
  refine cpsPre_ret (R := EAhead F y S C) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact EAhead.drop (k mid _ same hc hst hm f6)

/-- **`increaseLiquidityFromDeltas`, from entry to return**: with a free-memory pointer in bounds
and a hook-data length below `2 ^ 64`, every store and spawn of the handler's run meets the
obligations: its manager reads are static, its `modifyLiquidity` call has salt the token the guard
checked and carries the hook data `x3`/`x4` (length word 10, bytes from `0x164`), and its subscriber call is a `notifyModifyLiquidity`; it returns with `FmpOk`. -/
theorem deltasWalkL (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 ret : U256}
    (safe : SendsSafe C)
    (hLiq : ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat →
      calldataWord s.child.message.context.calldata 10 = x4.toNat →
      (s.child.message.context.calldata.drop 0x164).take x4.toNat =
        F.start.context.calldata.sliceD x3.toNat x4.toNat 0 → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (fmp : FmpOk M) (len : x4.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4a79_c264 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) :
    Ahead F S C nd ek :=
  deltasWalkAtGuard rules safe
    (fun g x s gd _ loc pre sp sel salt hl hd _ => hLiq g x s gd loc pre sp sel salt hl hd)
    hNotify fmp len hs hc hst hm hw k

/-- **`increaseLiquidityFromDeltas`** (`deltasWalkL` without the hook data). -/
theorem deltasWalk (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 ret : U256}
    (safe : SendsSafe C)
    (hLiq : ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (fmp : FmpOk M) (len : x4.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4a79_c264 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) :
    Ahead F S C nd ek :=
  deltasWalkL rules safe (fun g x s gd loc pre sp sel word _ _ => hLiq g x s gd loc pre sp sel word) hNotify fmp len
    hs hc hst hm hw k

end Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecDeltas
