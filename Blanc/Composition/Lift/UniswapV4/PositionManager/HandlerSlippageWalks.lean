import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerIncDec
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerSlippage
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerPositionRead

/-! # The liquidity handlers, their slippage checks kept

The decrease, the increase and the mint end with the manager's reply checked against the amounts
they were handed: `decreaseWalkR` hands its continuation the manager's call and reply
(`ModReply`) and the minima check on the principal delta (`delta145R`, `minima146R`).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerSlippageWalks

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerBurnCall HandlerBurnNotify
  HandlerModifyCall HandlerSlippage HandlerIncDec HandlerPositionRead TailKit
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (lockKey lockWord)
open HandlerLockSites (tloadSites retAt tload_site)

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- A reply after a later check's node is a reply after an earlier one with only static calls
between. -/
theorem modReply_of_prefix {a b : Frame.Run.Node} (h : StaticPrefix a b)
    {neg tok hoff hlen v1 v2 : U256} (r : ModReply F b neg tok hoff hlen v1 v2) :
    ModReply F a neg tok hoff hlen v1 v2 := by
  obtain ⟨x, s, out, gl, meter, w, sub, trail, p, rest⟩ := r
  exact ⟨x, s, out, gl, meter, w, sub, trail, h.trans p, rest⟩

/-- **The decrease handler's tail at `0x4a73`, over any tail walk**: from the reply words `v1`, `v2`
it computes the principal delta (`delta145R`, both amounts in `int128`), checks it against the
minima `x2`, `x3` (`minima146R`) and returns. -/
theorem decreaseTail {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R]
    {v1 v2 r1 x2 x3 r2 r3 : U256} {rest : List U256} {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_4a73_c265 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = v1 :: v2 :: r1 :: x2 :: x3 :: r2 :: r3 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → PrincipalFits v1 v2 → MinOut (principal v1 v2) x2 x3 →
      R mid none) :
    R nd ek := by
  dsimp only [t_4a73_c265] at hs
  step_spine_all
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h)
    (show cert.prog[145]? = some t_50b0_c145 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine delta145R hs hc hst hm hw ?_
  intro mid same hc hst hm hw fit0 fit1
  have hs := cont mid same
  refine TailWalk.irr (e := ek) ?_
  dsimp only [t_435d_c265] at hs
  step_spine_all
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h)
    (show cert.prog[146]? = some t_50ed_c146 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine minima146R hs hc hst hm hw ?_
  intro mid same hc hst hm hw r0 m0 r1 m1
  have hs := cont mid same
  refine TailWalk.irr (e := ek) ?_
  dsimp only [t_02b5_c265] at hs
  step_spine_all
  refine cpsPre_ret (R := R) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact TailWalk.irr (k mid same hc hst hm ⟨fit0, fit1⟩ ⟨r0, m0, r1, m1⟩)

/-- The manager call uses the key and ticks read in this handler round, in the world of
its own approval check. -/
theorem decreaseWalkAtGuard (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 x5 ret : U256}
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (hLiq : ∀ g x s, GuardAt F g x0 →
      (loadedOwner F.start.context g.start.state.world x0).toU256 ≠ 0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = (Bytes.toU256 [] - x1).toNat →
      calldataWord s.child.message.context.calldata 8 = x0.toNat →
      calldataWord s.child.message.context.calldata 10 = x5.toNat →
      (s.child.message.context.calldata.drop 0x164).take x5.toNat =
        F.start.context.calldata.sliceD x4.toNat x5.toNat 0 →
      PosmCallAtGuard F g x x0 (Bytes.toU256 [] - x1)
        (F.start.context.calldata.sliceD x4.toNat x5.toNat 0)
        s.child.message.context.calldata →
      (Frame.rawFinished F.exit = true → ∀ v1 v2, ReplyOf s v1 v2 →
        PrincipalFits v1 v2 ∧ MinOut (principal v1 v2) x2 x3) →
      (∀ (G : Frame.Run.Node → Spawn → Prop) (R : Frame.Run.Node → Option Frame.Run.Node → Prop)
        [TailWalk R] [TailCall G R],
        (∀ y t, nodeSpawn y = some t → t.child.message.context.calldata.headD 0 = 0xd8 → G y t) →
        (∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
          mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' → R mid none) →
        ∀ nx, x.parentNext = some nx → R nx none) → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    (fmp : FmpOk M) (len : x5.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4a0e_c265 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      DecreaseChecked F x0 x1 x2 x3 x4 x5 → Ahead F S C mid none) :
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
  clear * - rules hLiq hNotify k hs hc hst hm hw guard ownerNZ f1 len gw
  show SAhead F gN S C nx ek
  dsimp only [t_4a48_c265] at hs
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
  clear * - rules hLiq hNotify k hs hc hst hm guard ownerNZ f2 len seen ykey yw gy hI kb1 kb2 pkm locG preY
  obtain ⟨W2, hw⟩ : ∃ W2, mid.start.state.world = W2 := ⟨_, rfl⟩
  show SAhead F y S C mid ek
  dsimp only [t_4a65_c265] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[294]? = some t_507e_c294 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine toInt294 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show SAhead F y S C mid ek
  dsimp only [t_42ac_c265] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[150]? = some t_3e06_c150 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine neg150 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show SAhead F y S C mid ek
  dsimp only [t_4a6d_c265] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[295]? = some t_56fc_c295 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine modify295P rules
    (fun x s loc pre sp sel liq word hl hd _ _ ⟨_, full, kq⟩ T TG =>
      hLiq gN x s guard ownerNZ locG (preY.trans pre) sp sel liq word hl hd
        ⟨y, ykey, preY, pre, gy, seen, by rw [full, kq ⟨kb1, kb2⟩, keyAt_posKeyMem pkm, hI, yw]; rfl⟩
      (fun fin => (T _ (fun mid w1 w2 M' same hc hst hm _ rep => Ends.irr (decreaseTail (cont mid same)
        hc hst hm rfl fun _ _ _ _ _ fits mins => Ends.of_true fun _ _ rep' => by
          obtain ⟨rfl, rfl⟩ := rep.unique rep'
          exact ⟨fits, mins⟩))).apply pre.mem loc fin)
      (fun G R _ _ hN H => TG G R hN fun mid _ _ M' same hc hst hm f _ => TailWalk.irr (decreaseTail (cont mid same)
        hc hst hm rfl fun mid' same' hc hst hm _ _ => H mid' M' same' hc hst hm f)))
    (fun _ => hNotify)
    len f2 hs hc hst hm hw ?_
  intro mid v1 v2 M3 same hc hst hm f3 reply
  have hs := cont mid same
  have hw : mid.start.state.world = mid.start.state.world := rfl
  clear * - k hs hc hst hm hw f3 reply guard preY
  show EAhead F y S C mid ek
  refine decreaseTail hs hc hst hm hw ?_
  intro mid same hc hst hm fits mins
  exact EAhead.drop (k mid _ same hc hst hm f3
    ⟨_, guard, _, _, modReply_of_prefix preY reply, fits, mins⟩)

/-- **The decrease handler with every byte of its call** (`decreaseWalkG`, by `modify295P`): `hLiq`
also gets the call's data as `posmCall` of the running account's storage at the node where the
position read at `0x2669` starts for the token (`PosmKeyAt`): the key words and ticks filed under
the token's record there, the liquidity change, the token as salt, and the hook data. -/
theorem decreaseWalkP (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 x5 ret : U256}
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (hLiq : ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = (Bytes.toU256 [] - x1).toNat →
      calldataWord s.child.message.context.calldata 8 = x0.toNat →
      calldataWord s.child.message.context.calldata 10 = x5.toNat →
      (s.child.message.context.calldata.drop 0x164).take x5.toNat =
        F.start.context.calldata.sliceD x4.toNat x5.toNat 0 →
      (∃ y, PosmKeyAt F y x0 ∧ StaticPrefix y x ∧ s.child.message.context.calldata =
        posmCall (word F.start.context y.start.state.world) x0 (Bytes.toU256 [] - x1)
          (F.start.context.calldata.sliceD x4.toNat x5.toNat 0)) →
      (Frame.rawFinished F.exit = true → ∀ v1 v2, ReplyOf s v1 v2 →
        PrincipalFits v1 v2 ∧ MinOut (principal v1 v2) x2 x3) →
      (∀ (G : Frame.Run.Node → Spawn → Prop) (R : Frame.Run.Node → Option Frame.Run.Node → Prop)
        [TailWalk R] [TailCall G R],
        (∀ y t, nodeSpawn y = some t → t.child.message.context.calldata.headD 0 = 0xd8 → G y t) →
        (∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
          mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' → R mid none) →
        ∀ nx, x.parentNext = some nx → R nx none) → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    (fmp : FmpOk M) (len : x5.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4a0e_c265 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      DecreaseChecked F x0 x1 x2 x3 x4 x5 → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  decreaseWalkAtGuard rules (fun g x s gd _ loc pre sp sel liq salt hl hd data fin tail =>
    hLiq g x s gd loc pre sp sel liq salt hl hd data.read fin tail)
    hNotify fmp len hs hc hst hm hw k

/-- **The decrease handler, its slippage check kept, with the tail walk at the manager's call**: as
`decreaseWalkE`, and `hLiq` may also walk the rest of the frame from the call's next node in any tail
walk `R` passing notifications' calls, from the handler's return. -/
theorem decreaseWalkG (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 x5 ret : U256}
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (hLiq : ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = (Bytes.toU256 [] - x1).toNat →
      calldataWord s.child.message.context.calldata 8 = x0.toNat →
      calldataWord s.child.message.context.calldata 10 = x5.toNat →
      (s.child.message.context.calldata.drop 0x164).take x5.toNat =
        F.start.context.calldata.sliceD x4.toNat x5.toNat 0 →
      (Frame.rawFinished F.exit = true → ∀ v1 v2, ReplyOf s v1 v2 →
        PrincipalFits v1 v2 ∧ MinOut (principal v1 v2) x2 x3) →
      (∀ (G : Frame.Run.Node → Spawn → Prop) (R : Frame.Run.Node → Option Frame.Run.Node → Prop)
        [TailWalk R] [TailCall G R],
        (∀ y t, nodeSpawn y = some t → t.child.message.context.calldata.headD 0 = 0xd8 → G y t) →
        (∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
          mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' → R mid none) →
        ∀ nx, x.parentNext = some nx → R nx none) → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    (fmp : FmpOk M) (len : x5.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4a0e_c265 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      DecreaseChecked F x0 x1 x2 x3 x4 x5 → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  decreaseWalkP rules (fun g x s gd loc pre sp sel liq word hl hd _ fin TG =>
    hLiq g x s gd loc pre sp sel liq word hl hd fin TG) hNotify fmp len hs hc hst hm hw k

/-- **The decrease handler, its slippage check kept**: as `decreaseWalkL`, and its return node also
sees `DecreaseChecked` for its arguments. At the manager's call `hLiq` is also handed that, if the
frame finished, the manager's reply words fit and pass the minima (`decreaseTail` walked in
`Ends`). -/
theorem decreaseWalkE (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 x5 ret : U256}
    (hLiq : ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = (Bytes.toU256 [] - x1).toNat →
      calldataWord s.child.message.context.calldata 8 = x0.toNat →
      calldataWord s.child.message.context.calldata 10 = x5.toNat →
      (s.child.message.context.calldata.drop 0x164).take x5.toNat =
        F.start.context.calldata.sliceD x4.toNat x5.toNat 0 →
      (Frame.rawFinished F.exit = true → ∀ v1 v2, ReplyOf s v1 v2 →
        PrincipalFits v1 v2 ∧ MinOut (principal v1 v2) x2 x3) → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (fmp : FmpOk M) (len : x5.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4a0e_c265 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      DecreaseChecked F x0 x1 x2 x3 x4 x5 → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  decreaseWalkG rules (fun g x s gd loc pre sp sel liq word hl hd fin _ =>
    hLiq g x s gd loc pre sp sel liq word hl hd fin) hNotify fmp len hs hc hst hm hw k

/-- **The decrease handler, its slippage check kept** (`decreaseWalkE` without the frame's end at
the manager's call). -/
theorem decreaseWalkR (rules : F.start.context.block.rules.stateGas = none)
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
      DecreaseChecked F x0 x1 x2 x3 x4 x5 → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  decreaseWalkE rules (fun g x s guard loc pre sp sel liq word hl hd _ =>
    hLiq g x s guard loc pre sp sel liq word hl hd) hNotify fmp len hs hc hst hm hw k

/-- **The increase handler's tail at `0x4a73`, over any tail walk**: from the reply words `v1`,
`v2` it computes the principal delta (`delta145R`), checks it against the maxima `x2`, `x3`
(`validate296R`) and returns. -/
theorem increaseTail {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [TailWalk R]
    {v1 v2 r1 x2 x3 r2 r3 : U256} {rest : List U256} {nd : Frame.Run.Node}
    {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd t_4a73_c262 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = v1 :: v2 :: r1 :: x2 :: x3 :: r2 :: r3 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid, ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M → PrincipalFits v1 v2 → MaxIn (principal v1 v2) x2 x3 →
      R mid none) :
    R nd ek := by
  dsimp only [t_4a73_c262] at hs
  step_spine_all
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h)
    (show cert.prog[145]? = some t_50b0_c145 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine delta145R hs hc hst hm hw ?_
  intro mid same hc hst hm hw fit0 fit1
  have hs := cont mid same
  refine TailWalk.irr (e := ek) ?_
  dsimp only [t_4b5e_c262] at hs
  step_spine_all
  refine cpsPre_enterCall (fun _ _ _ h => TailWalk.irr h)
    (show cert.prog[296]? = some t_57de_c296 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine validate296R hs hc hst hm hw ?_
  intro mid same hc hst hm hw p0 p1
  have hs := cont mid same
  refine TailWalk.irr (e := ek) ?_
  dsimp only [t_02b5_c262] at hs
  step_spine_all
  refine cpsPre_ret (R := R) hs hc hst hm hw ?_
  intro mid same hc hst hm _
  exact TailWalk.irr (k mid same hc hst hm ⟨fit0, fit1⟩ ⟨p0, p1⟩)

/-- The manager call uses the key and ticks read in this handler round, in the world of
its own approval check. -/
theorem increaseWalkAtGuard (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 x5 ret : U256}
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (hLiq : ∀ g x s, GuardAt F g x0 →
      (loadedOwner F.start.context g.start.state.world x0).toU256 ≠ 0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = x1.toNat →
      calldataWord s.child.message.context.calldata 8 = x0.toNat →
      calldataWord s.child.message.context.calldata 10 = x5.toNat →
      (s.child.message.context.calldata.drop 0x164).take x5.toNat =
        F.start.context.calldata.sliceD x4.toNat x5.toNat 0 →
      PosmCallAtGuard F g x x0 x1
        (F.start.context.calldata.sliceD x4.toNat x5.toNat 0)
        s.child.message.context.calldata →
      (Frame.rawFinished F.exit = true → ∀ v1 v2, ReplyOf s v1 v2 →
        PrincipalFits v1 v2 ∧ MaxIn (principal v1 v2) x2 x3) →
      (∀ (G : Frame.Run.Node → Spawn → Prop) (R : Frame.Run.Node → Option Frame.Run.Node → Prop)
        [TailWalk R] [TailCall G R],
        (∀ y t, nodeSpawn y = some t → t.child.message.context.calldata.headD 0 = 0xd8 → G y t) →
        (∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
          mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' → R mid none) →
        ∀ nx, x.parentNext = some nx → R nx none) → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    (fmp : FmpOk M) (len : x5.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4b63_c262 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      IncreaseChecked F x0 x1 x2 x3 x4 x5 → Ahead F S C mid none) :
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
  clear * - rules hLiq hNotify k hs hc hst hm hw guard ownerNZ f1 len gw
  show SAhead F gN S C nx ek
  dsimp only [t_4b9d_c262] at hs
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
  clear * - rules hLiq hNotify k hs hc hst hm guard ownerNZ f2 len seen ykey yw gy hI kb1 kb2 pkm locG preY
  obtain ⟨W2, hw⟩ : ∃ W2, mid.start.state.world = W2 := ⟨_, rfl⟩
  show SAhead F y S C mid ek
  dsimp only [t_4bb7_c262] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[294]? = some t_507e_c294 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine toInt294 hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show SAhead F y S C mid ek
  dsimp only [t_4a6d_c262] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[295]? = some t_56fc_c295 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine modify295P rules
    (fun x s loc pre sp sel liq word hl hd _ _ ⟨_, full, kq⟩ T TG =>
      hLiq gN x s guard ownerNZ locG (preY.trans pre) sp sel liq word hl hd
        ⟨y, ykey, preY, pre, gy, seen, by rw [full, kq ⟨kb1, kb2⟩, keyAt_posKeyMem pkm, hI, yw]; rfl⟩
      (fun fin => (T _ (fun mid w1 w2 M' same hc hst hm _ rep => Ends.irr (increaseTail (cont mid same)
        hc hst hm rfl fun _ _ _ _ _ fits maxs => Ends.of_true fun _ _ rep' => by
          obtain ⟨rfl, rfl⟩ := rep.unique rep'
          exact ⟨fits, maxs⟩))).apply pre.mem loc fin)
      (fun G R _ _ hN H => TG G R hN fun mid _ _ M' same hc hst hm f _ => TailWalk.irr (increaseTail (cont mid same)
        hc hst hm rfl fun mid' same' hc hst hm _ _ => H mid' M' same' hc hst hm f)))
    (fun _ => hNotify)
    len f2 hs hc hst hm hw ?_
  intro mid v1 v2 M3 same hc hst hm f3 reply
  have hs := cont mid same
  have hw : mid.start.state.world = mid.start.state.world := rfl
  clear * - k hs hc hst hm hw f3 reply guard preY
  show EAhead F y S C mid ek
  refine increaseTail hs hc hst hm hw ?_
  intro mid same hc hst hm fits maxs
  exact EAhead.drop (k mid _ same hc hst hm f3
    ⟨_, guard, _, _, modReply_of_prefix preY reply, fits, maxs⟩)

/-- **The increase handler with every byte of its call** (`increaseWalkG`, by `modify295P`): `hLiq`
also gets the call's data as `posmCall` of the running account's storage at the node where the
position read at `0x2669` starts for the token (`PosmKeyAt`): the key words and ticks filed under
the token's record there, the liquidity change, the token as salt, and the hook data. -/
theorem increaseWalkP (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 x5 ret : U256}
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (hLiq : ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = x1.toNat →
      calldataWord s.child.message.context.calldata 8 = x0.toNat →
      calldataWord s.child.message.context.calldata 10 = x5.toNat →
      (s.child.message.context.calldata.drop 0x164).take x5.toNat =
        F.start.context.calldata.sliceD x4.toNat x5.toNat 0 →
      (∃ y, PosmKeyAt F y x0 ∧ StaticPrefix y x ∧ s.child.message.context.calldata =
        posmCall (word F.start.context y.start.state.world) x0 x1
          (F.start.context.calldata.sliceD x4.toNat x5.toNat 0)) →
      (Frame.rawFinished F.exit = true → ∀ v1 v2, ReplyOf s v1 v2 →
        PrincipalFits v1 v2 ∧ MaxIn (principal v1 v2) x2 x3) →
      (∀ (G : Frame.Run.Node → Spawn → Prop) (R : Frame.Run.Node → Option Frame.Run.Node → Prop)
        [TailWalk R] [TailCall G R],
        (∀ y t, nodeSpawn y = some t → t.child.message.context.calldata.headD 0 = 0xd8 → G y t) →
        (∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
          mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' → R mid none) →
        ∀ nx, x.parentNext = some nx → R nx none) → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    (fmp : FmpOk M) (len : x5.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4b63_c262 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      IncreaseChecked F x0 x1 x2 x3 x4 x5 → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  increaseWalkAtGuard rules (fun g x s gd _ loc pre sp sel liq salt hl hd data fin tail =>
    hLiq g x s gd loc pre sp sel liq salt hl hd data.read fin tail)
    hNotify fmp len hs hc hst hm hw k

/-- **The increase handler, its slippage check kept, with the tail walk at the manager's call**: as
`increaseWalkE`, and `hLiq` may also walk the rest of the frame from the call's next node in any tail
walk `R` passing notifications' calls, from the handler's return. -/
theorem increaseWalkG (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 x5 ret : U256}
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (hLiq : ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = x1.toNat →
      calldataWord s.child.message.context.calldata 8 = x0.toNat →
      calldataWord s.child.message.context.calldata 10 = x5.toNat →
      (s.child.message.context.calldata.drop 0x164).take x5.toNat =
        F.start.context.calldata.sliceD x4.toNat x5.toNat 0 →
      (Frame.rawFinished F.exit = true → ∀ v1 v2, ReplyOf s v1 v2 →
        PrincipalFits v1 v2 ∧ MaxIn (principal v1 v2) x2 x3) →
      (∀ (G : Frame.Run.Node → Spawn → Prop) (R : Frame.Run.Node → Option Frame.Run.Node → Prop)
        [TailWalk R] [TailCall G R],
        (∀ y t, nodeSpawn y = some t → t.child.message.context.calldata.headD 0 = 0xd8 → G y t) →
        (∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
          mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' → R mid none) →
        ∀ nx, x.parentNext = some nx → R nx none) → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    (fmp : FmpOk M) (len : x5.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4b63_c262 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      IncreaseChecked F x0 x1 x2 x3 x4 x5 → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  increaseWalkP rules (fun g x s gd loc pre sp sel liq word hl hd _ fin TG =>
    hLiq g x s gd loc pre sp sel liq word hl hd fin TG) hNotify fmp len hs hc hst hm hw k

/-- **The increase handler, its slippage check kept**: as `increaseWalkL`, and its return node also
sees `IncreaseChecked` for its arguments. At the manager's call `hLiq` is also handed that, if the
frame finished, the manager's reply words fit and pass the maxima (`increaseTail` walked in
`Ends`). -/
theorem increaseWalkE (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 x5 ret : U256}
    (hLiq : ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 7 = x1.toNat →
      calldataWord s.child.message.context.calldata 8 = x0.toNat →
      calldataWord s.child.message.context.calldata 10 = x5.toNat →
      (s.child.message.context.calldata.drop 0x164).take x5.toNat =
        F.start.context.calldata.sliceD x4.toNat x5.toNat 0 →
      (Frame.rawFinished F.exit = true → ∀ v1 v2, ReplyOf s v1 v2 →
        PrincipalFits v1 v2 ∧ MaxIn (principal v1 v2) x2 x3) → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (fmp : FmpOk M) (len : x5.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_4b63_c262 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      IncreaseChecked F x0 x1 x2 x3 x4 x5 → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  increaseWalkG rules (fun g x s gd loc pre sp sel liq word hl hd fin _ =>
    hLiq g x s gd loc pre sp sel liq word hl hd fin) hNotify fmp len hs hc hst hm hw k

/-- **The increase handler, its slippage check kept** (`increaseWalkE` without the frame's end at
the manager's call). -/
theorem increaseWalkR (rules : F.start.context.block.rules.stateGas = none)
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
      IncreaseChecked F x0 x1 x2 x3 x4 x5 → Ahead F S C mid none) :
    Ahead F S C nd ek :=
  increaseWalkE rules (fun g x s guard loc pre sp sel liq word hl hd _ =>
    hLiq g x s guard loc pre sp sel liq word hl hd) hNotify fmp len hs hc hst hm hw k
end

end Blanc.Lift.UniswapV4.PositionManager.HandlerSlippageWalks
