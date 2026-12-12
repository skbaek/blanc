import Blanc.Composition.Uniswap.V4.Proof.WithdrawalModifyGas
import Blanc.Lift.CallViewTried

/-!
# The run of a withdrawal request, and the calls it opens (route units P0, P1)

The four `finishesCounted` theorems (`WithdrawalModifyGas.lean`) say that the position manager's
frame entered with a withdrawal request finishes, and nothing about what it did on the way. This
module reads the run they produce.

* **P0, any deadline.** The unsubscribed walk takes the request with any deadline not past the
  block's timestamp (`Lp.withdrawalUntil`, `timestamp ≤ deadline < 2^256`); the walk files carry
  the generalisation (`Lp.withdrawalUntil_negative_finishesCounted`,
  `Lp.withdrawalUntil_zero_finishesCounted`), and the old theorems are its instance at
  `2^256 − 1`.
* **P1, the calls the run opens (partial).** For *any* run of that frame, whatever it ends in,
  what its code tried (`CallView.tried`, Chain's call-tracer view) contains, nested, the three
  calls the walk reaches (`Lp.RemovalOpens`): the position manager's `unlock` of the manager
  (at pc `0x21ba`), inside it the manager's `unlockCallback` of the position manager (at pc
  `0x234b`), and inside that the position manager's `modifyLiquidity` of the manager for the
  token's position and the amount (at pc `0x5791`). Each comes with its caller, its message
  (sender, recipient, code, value, static flag, depth, block, call data) and the world it starts in
  (`Lp.withdrawalUntil_tried_opens`). The run is unique (`Frame.Run`'s `Subsingleton` instance), so
  for the requests the `finishesCounted` theorems finish, this is a statement about *the* run
  (`Lp.withdrawalUntil_negative_run`, `Lp.withdrawalUntil_zero_run`).
* **The removal's result and after-world.** The removal call of that run returned a success
  whose output is the two words `delta` and `fees` and whose world is the world the walk's lets
  compute: for a positive amount, `Lp.RemovalReturns` over `Lp.NegativeModifyCore`, for the same
  amounts its accounting conditions name (`Lp.withdrawalUntil_negative_runReturns`); for amount
  zero, `Lp.ZeroRemovalReturns` over the lets of `Lp.ZeroModifyContinuation`
  (`Lp.withdrawalUntil_zero_runReturns`). The general form, with any predicate on the removal, is
  `Lp.withdrawalUntil_tried_opensThen`.

What this does not yet say: that these are the only calls at their level (the instructions between
them make no other call), and the calls after the removal (the two `take`s and the payments inside
them). Both need the walks to keep the calls they pass, which `Reach` (a `Nonempty` prefix) and the
continuation-style finishing theorems drop. The reports of units 1 and 1b size that.

The statements name nothing from `Headline/`: they are about Jaune's frame runs and Chain's
`CallView.Item`/`CallView.Call`.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (lockKey managerWord lockedWorld unlockChild)
open Blanc.Lift.UniswapV4.PositionManager.GasCallback (modifyChild)

/-! ### The calls a withdrawal request opens -/

/-- **A call at an instruction.** What was tried (`items`) has, at an instruction at pc `pc` run
in `caller`, a call whose callee's code ran, made in `caller`, and `P` holds of the call and of
what its callee's code tried. -/
def Lp.CallAt (items : List CallView.Item) (caller : CallContext) (pc : Nat)
    (P : CallView.Call → List CallView.Item → Prop) : Prop :=
  ∃ pre before made inside after post,
    items = pre ++ .step before :: .call made inside after :: post ∧
    before.pc = pc ∧ before.context = caller ∧ made.caller = some caller ∧
    made.ranCode = true ∧ P made inside

/-- **The three calls a removal request opens, nested.** In a frame of the position manager in
`ctx` entered with the request for token `t`, amount `x`, recipient `r` and currencies `c0`, `c1`,
what was tried (`items`) has:

1. at pc `0x21ba`, the position manager's `unlock` of the manager: a plain call, from the
   position manager to the manager's code, no value, not static, one level deeper, in the same
   block, on `unlock`'s call data for the request's two actions, starting in the world with the
   request's sender written into the position manager's lock (`lockedWorld W ctx`); inside it,
2. at pc `0x234b`, the manager's `unlockCallback` of the position manager: from the manager to
   the position manager's code, no value, not static, two levels deeper than the request, on
   `unlockCallback`'s call data, starting with the manager's lock flag raised as well
   (`Lp.callbackWorld W ctx.caller`); inside it,
3. at pc `0x5791`, the removal: the position manager's `modifyLiquidity` of the manager, no value,
   not static, three levels deeper, on the call data for the token's position and the amount
   (`Lp.modifyCalldata W t x`), starting in the same world. -/
def Lp.RemovalOpens (W : World) (ctx : CallContext) (t : U256) (x min0 min1 : Nat) (c0 c1 r : Address)
    (items : List CallView.Item) : Prop :=
  Lp.CallAt items ctx 0x21ba fun unlock inside =>
    unlock.message.kind = .call ∧
    unlock.message.context.caller = Posm.addr ∧
    unlock.message.context.recipient = manager ∧
    unlock.message.context.code = managerCode ∧
    unlock.message.context.value = 0 ∧
    unlock.message.context.isStatic = false ∧
    unlock.message.context.depthLeft = ctx.depthLeft - 1 ∧
    unlock.message.context.block = ctx.block ∧
    unlock.message.context.calldata = Lp.unlockCalldata t x min0 min1 c0 c1 r ∧
    unlock.start = lockedWorld W ctx ∧
    Lp.CallAt inside unlock.message.context 0x234b fun callback inside' =>
      callback.message.kind = .call ∧
      callback.message.context.caller = manager ∧
      callback.message.context.recipient = Posm.addr ∧
      callback.message.context.code = Posm.code ∧
      callback.message.context.value = 0 ∧
      callback.message.context.isStatic = false ∧
      callback.message.context.depthLeft = ctx.depthLeft - 2 ∧
      callback.message.context.block = ctx.block ∧
      callback.message.context.calldata = Lp.callbackCalldataWith t x min0 min1 c0 c1 r ∧
      callback.start = Lp.callbackWorld W ctx.caller ∧
      Lp.CallAt inside' callback.message.context 0x5791 fun removal _ =>
        removal.message.kind = .call ∧
        removal.message.context.caller = Posm.addr ∧
        removal.message.context.recipient = manager ∧
        removal.message.context.code = managerCode ∧
        removal.message.context.value = 0 ∧
        removal.message.context.isStatic = false ∧
        removal.message.context.depthLeft = ctx.depthLeft - 3 ∧
        removal.message.context.block = ctx.block ∧
        removal.message.context.calldata = Lp.modifyCalldata W t x ∧
        removal.start = Lp.callbackWorld W ctx.caller

/-- `Lp.CallAt` is monotone in what it says of the call. -/
theorem Lp.CallAt.mono {items : List CallView.Item} {caller : CallContext} {pc : Nat}
    {P Q : CallView.Call → List CallView.Item → Prop} (h : Lp.CallAt items caller pc P)
    (f : ∀ made inside, P made inside → Q made inside) : Lp.CallAt items caller pc Q := by
  obtain ⟨pre, before, made, inside, after, post, he, hpc, hctx, hcaller, hran, hP⟩ := h
  exact ⟨pre, before, made, inside, after, post, he, hpc, hctx, hcaller, hran, f _ _ hP⟩

/-- **The three calls a removal request opens, and what the removal did** (`Lp.RemovalOpens` with
`Then` said of the removal call and of what its callee's code tried). -/
def Lp.RemovalOpensThen (W : World) (ctx : CallContext) (t : U256) (x min0 min1 : Nat) (c0 c1 r : Address)
    (Then : CallView.Call → List CallView.Item → Prop) (items : List CallView.Item) : Prop :=
  Lp.CallAt items ctx 0x21ba fun unlock inside =>
    unlock.message.kind = .call ∧
    unlock.message.context.caller = Posm.addr ∧
    unlock.message.context.recipient = manager ∧
    unlock.message.context.code = managerCode ∧
    unlock.message.context.value = 0 ∧
    unlock.message.context.isStatic = false ∧
    unlock.message.context.depthLeft = ctx.depthLeft - 1 ∧
    unlock.message.context.block = ctx.block ∧
    unlock.message.context.calldata = Lp.unlockCalldata t x min0 min1 c0 c1 r ∧
    unlock.start = lockedWorld W ctx ∧
    Lp.CallAt inside unlock.message.context 0x234b fun callback inside' =>
      callback.message.kind = .call ∧
      callback.message.context.caller = manager ∧
      callback.message.context.recipient = Posm.addr ∧
      callback.message.context.code = Posm.code ∧
      callback.message.context.value = 0 ∧
      callback.message.context.isStatic = false ∧
      callback.message.context.depthLeft = ctx.depthLeft - 2 ∧
      callback.message.context.block = ctx.block ∧
      callback.message.context.calldata = Lp.callbackCalldataWith t x min0 min1 c0 c1 r ∧
      callback.start = Lp.callbackWorld W ctx.caller ∧
      Lp.CallAt inside' callback.message.context 0x5791 fun removal inside'' =>
        removal.message.kind = .call ∧
        removal.message.context.caller = Posm.addr ∧
        removal.message.context.recipient = manager ∧
        removal.message.context.code = managerCode ∧
        removal.message.context.value = 0 ∧
        removal.message.context.isStatic = false ∧
        removal.message.context.depthLeft = ctx.depthLeft - 3 ∧
        removal.message.context.block = ctx.block ∧
        removal.message.context.calldata = Lp.modifyCalldata W t x ∧
        removal.start = Lp.callbackWorld W ctx.caller ∧
        Then removal inside''

/-- Forgetting what was said of the removal gives `Lp.RemovalOpens`. -/
theorem Lp.RemovalOpensThen.opens {W : World} {ctx : CallContext} {t : U256} {x min0 min1 : Nat}
    {c0 c1 r : Address} {Then : CallView.Call → List CallView.Item → Prop}
    {items : List CallView.Item} (h : Lp.RemovalOpensThen W ctx t x min0 min1 c0 c1 r Then items) :
    Lp.RemovalOpens W ctx t x min0 min1 c0 c1 r items :=
  h.mono fun _ _ ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, inner⟩ =>
    ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, inner.mono fun _ _ ⟨b0, b1, b2, b3, b4, b5, b6, b7,
      b8, b9, inner'⟩ =>
      ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, inner'.mono fun _ _ ⟨c0, c1, c2, c3, c4, c5, c6,
        c7, c8, c9, _⟩ => ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9⟩⟩⟩

/-- **Any run of a withdrawal request's frame tried the three calls, nested, and the removal is
what `removed` says** (P1, the calls up to the removal). Under the premises of
the frames' openers (`Lp.unlock_opens_callback`, `Lp.callback_opens_modify`; a fresh frame of
the position manager's code as the position manager, under a covered fork, not static, three
levels of depth left, the request with a deadline not past the block's timestamp, no request in progress, the manager locked, both contracts' code in
place, the sender on the holder's side, the amount at most the liquidity, `32744 ≤ G < 2^256`),
every whole run of the frame, whatever it ends in, tried the calls `Lp.RemovalOpens` lists; and
the removal call satisfies `Then`, given `removed`: that `Then` holds of the removal call record
built from any callback frame, removal site and entered modification child with the premises the
`accounting` continuation of `Lp.withdrawalUntil_negative_finishesCounted` receives, plus the
child's gas floor, caller, recipient, call data and checkpoint world, and that the callback is the
actual one the frame spawns (`Lp.ActualCallback`). -/
theorem Lp.withdrawalUntil_tried_opensThenActual {ctx : CallContext} {s : Frame.State} {G : Nat}
    {W : World} (Then : CallView.Call → List CallView.Item → Prop)
    (w : World) (t : U256) (x : Nat) (r : Address) (deadline : Nat) {min0 min1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalWith w t x deadline min0 min1 r)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 3 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode)
    (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (hpart : x ≤ Lp.liquidity W t)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hg : 32744 ≤ G) (hG : G < 2 ^ 256)
    (removed : ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat)
      (cr : Frame.Running) (raw : Except Fault Frame.Exit),
      let C := callback.message.context
      let before := Lp.callbackWorld W ctx.caller
      let child := modifyChild site.context before site.state (Lp.valsWith W ctx.caller t x min0 min1)
        site.state.machine.gasLeft access
      C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
      C.isStatic = false → C.depthLeft = ctx.depthLeft - 2 → C.block = ctx.block →
      C.calldata = Lp.callbackCalldataWith t x min0 min1 (Lp.currency w t 0) (Lp.currency w t 1) r →
      callback.checkpoint.world = before →
      except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas →
      callback.message.gas ≤ G →
      Sh before state [] Memory.empty callback.message.gas 0 →
      Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) → site.pc = 0x5791 →
      site.context = C →
      callback.message.gas - 21371 ≤ site.state.machine.gasLeft →
      site.state.machine.gasLeft ≤ G →
      access ≤ 100 →
      step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
      except64th (callback.message.gas - 21471) ≤ child.message.gas →
      child.message.context.caller = Posm.addr →
      child.message.context.recipient = manager →
      child.message.context.calldata = Lp.modifyCalldata W t x →
      child.checkpoint.world = before →
      enter child = .run cr → (c : Frame.Run cr (.exit raw)) →
      Lp.ActualCallback ⟨0, ctx, s⟩ callback state →
      Then ⟨some site.context, child.message, true, cr.state.world, raw >>= settle child⟩
        (CallView.tried c))
    {e : Except Fault Frame.Exit} (run : Frame.Run ⟨0, ctx, s⟩ (.exit e)) :
    Lp.RemovalOpensThen W ctx t x min0 min1 (Lp.currency w t 0) (Lp.currency w t 1) r Then
      (CallView.tried run) := by
  -- The position manager's frame, to its `unlock`.
  obtain ⟨q, ⟨p⟩, hpc, hctx, hsh, acc, hacc, hstep⟩ :=
    Lp.withdrawalUntil_unlock_child w t x r deadline hcode hfork hcd hlive hdl hstatic
      (by omega) hrec hlock hmgr hfresh (by omega) hG
  generalize hf : unlockChild ctx W q.state G (Nat.toU256 deadline) acc = f at hstep
  have hgas : f.message.gas = except64th (G - 1658 - acc) := by rw [← hf]; rfl
  have hw : f.checkpoint.world = lockedWorld W ctx := by rw [← hf]; exact hsh.world
  have hlw : lockedWorld W ctx = tstoreWorld W Posm.addr lockKey ctx.caller.toU256 := by
    unfold lockedWorld
    rw [hrec]
  have hcw : Lp.unlockedWorld f.checkpoint.world = Lp.callbackWorld W ctx.caller := by
    rw [hw, hlw]
    rfl
  have hfkind : f.message.kind = .call := by rw [← hf]; rfl
  have hfcaller : f.message.context.caller = Posm.addr := by rw [← hf]; exact hrec
  have hfrec : f.message.context.recipient = manager := by rw [← hf]; exact managerWord_toAddress
  have hfcode : f.message.context.code = managerCode := by
    rw [← hf]
    show (W.state.get managerWord.toAddress).code = managerCode
    rw [managerWord_toAddress]
    exact hmgr
  have hfvalue : f.message.context.value = 0 := by rw [← hf]; rfl
  have hfcd : f.message.context.calldata =
      Lp.unlockCalldata t x min0 min1 (Lp.currency w t 0) (Lp.currency w t 1) r := by
    rw [← hf]
    dsimp only [unlockChild, callMessage]
    rw [hcd]
    exact Lp.unlock_calldata_until w t x r deadline
  have hfstatic : f.message.context.isStatic = false := by
    rw [← hf]
    show (false || ctx.isStatic) = false
    rw [hstatic]
    rfl
  have hfdepth : f.message.context.depthLeft = ctx.depthLeft - 1 := by rw [← hf]; rfl
  have hfblock : f.message.context.block = ctx.block := by rw [← hf]; rfl
  have hffork : f.message.context.block.fork ∈ managerForks := by rw [hfblock]; exact hfork
  have hpre : ¬ f.message.context.block.rules.isPrecompile manager := by
    rw [hfblock]
    exact (forks_notPrecompile _ hfork).1
  obtain ⟨cr, hent, hpc0, hctx0, hsh0⟩ := enter_call_fresh (f := f) (a := manager)
    hfkind hfvalue (by rw [← hf]; exact congrArg some managerWord_toAddress) hpre
  -- Warmth (EIP-2929): the position manager where `unlock` starts, the manager too.
  have posmWarm : Posm.addr ∈ cr.state.accessedAddresses :=
    warm_at_child_entry (r := ⟨0, ctx, s⟩) p hstep hent hwarm
  have mgrWarm0 : manager ∈ cr.state.accessedAddresses :=
    Lp.manager_warm_at_unlock_entry (by rw [hf]; exact hent)
  obtain ⟨pre, raw, c, after, post, htried⟩ := CallView.tried_call_at run p hstep hent
  refine ⟨pre, q, _, _, after, post, htried, hpc, hctx, by rw [hctx], rfl, hfkind, hfcaller,
    hfrec, hfcode, hfvalue, hfstatic, hfdepth, hfblock, hfcd, hsh0.world.trans hw, ?_⟩
  -- The manager's frame, to its `unlockCallback`.
  obtain ⟨pc, cc, st⟩ := cr
  dsimp only at hpc0 hctx0 hsh0 ⊢
  subst hpc0 hctx0
  obtain ⟨q', ⟨p'⟩, hpc', hctx', _, child', pending', cr', hstep', hlo, hhi, hk, hcal, hrcp,
      hcode', hval, hst, hdl', hblk, hcdata, hworld, hent', hpc0', hctx0', hsh0'⟩ :=
    Lp.unlock_opens_callback (W := f.checkpoint.world) t x min0 min1 (Lp.currency w t 0)
      (Lp.currency w t 1) r hfcode hffork hfcd hfvalue hfstatic (by rw [hfdepth]; omega) hfrec
      hfcaller (by rw [hw]; exact Lp.locked_lockedWorld hrec hlocked) (by rw [hw]; exact hposm)
      hsh0 posmWarm (by rw [hgas]; unfold except64th; omega) (by rw [hgas]; unfold except64th; omega)
  have mgrWarm : manager ∈ cr'.state.accessedAddresses :=
    warm_at_child_entry (r := ⟨0, f.message.context, st⟩) p' hstep' hent' mgrWarm0
  obtain ⟨pre', raw', c', after', post', htried'⟩ := CallView.tried_call_at c p' hstep' hent'
  have h1 : except64th (G - 4258) ≤ f.message.gas := by
    rw [hgas]
    exact except64th_mono (by omega)
  have cbDepth : child'.message.context.depthLeft = ctx.depthLeft - 2 := by
    rw [hdl', hfdepth]
    omega
  have cbBlock : child'.message.context.block = ctx.block := hblk.trans hfblock
  refine ⟨pre', q', _, _, after', post', htried', hpc', hctx', by rw [hctx'], rfl, hk, hcal, hrcp,
    hcode', hval, hst, cbDepth, cbBlock, hcdata, hsh0'.world.trans hcw, ?_⟩
  -- The position manager's callback frame, to the removal.
  obtain ⟨pc', cc', st'⟩ := cr'
  dsimp only at hpc0' hctx0' hsh0' ⊢
  subst hpc0' hctx0'
  have hg' : 21471 ≤ child'.message.gas := by
    refine Nat.le_trans ?_ (Nat.le_trans (except64th_mono (Nat.sub_le_sub_right h1 1190)) hlo)
    have h2 : 28041 ≤ except64th (G - 4258) := by
      unfold except64th
      omega
    unfold except64th at h2 ⊢
    omega
  have hcbG : child'.message.gas < 2 ^ 256 :=
    Nat.lt_of_le_of_lt hhi (by rw [hgas]; unfold except64th; omega)
  rw [hcw] at hsh0'
  obtain ⟨q'', ⟨p''⟩, hpc'', hctx'', siteLo, siteHi, child'', pending'', cr'', hstep'',
      childFloor, _, hk'', hcal'', hrcp'', hcode'', hval'', hst'', hdl'', hblk'', hcd'', childWorld,
      hent'', hpc0'', hctx0'', hsh0'', _, access, accessBound, modeled, pendingEq⟩ :=
    Lp.callback_opens_modify (W := W) ctx.caller t x (Lp.currency w t 0) (Lp.currency w t 1)
      r hcode' (by rw [cbBlock]; exact hfork) hcdata hval (by rw [cbDepth]; omega) hrcp hcal hside
      hpart hmgr hsh0' mgrWarm hg' hcbG
  rw [← hctx''] at modeled
  subst modeled pendingEq
  obtain ⟨pre'', raw'', c'', after'', post'', htried''⟩ := CallView.tried_call_at c' p'' hstep'' hent''
  have cbFloor : except64th (except64th (G - 4258) - 1190) ≤ child'.message.gas :=
    (except64th_mono (Nat.sub_le_sub_right h1 1190)).trans hlo
  have cbLe : child'.message.gas ≤ G :=
    hhi.trans (by rw [hgas]; unfold except64th; omega)
  refine ⟨pre'', q'', _, _, after'', post'', htried'', hpc'', hctx'', by rw [hctx''], rfl, hk'',
    hcal'', hrcp'', hcode'', hval'', hst''.trans hst, ?_, hblk''.trans cbBlock, hcd'',
    hsh0''.world, ?_⟩
  · rw [hdl'', cbDepth]
    omega
  · exact removed child' st' q'' access cr'' raw'' hrcp hcode' hcal hval hst cbDepth cbBlock hcdata
      (hworld.trans hcw) cbFloor cbLe hsh0' ⟨p''⟩ hpc'' hctx'' siteLo (siteHi.trans cbLe)
      accessBound hstep'' childFloor hcal'' hrcp'' hcd'' childWorld hent'' c''
      ⟨q, f, _, _, _, q', _, _, ⟨p⟩, hstep, .inl ⟨hfrec, hfcode⟩, hent, ⟨p'⟩, hstep', hent'⟩

/-- `Lp.withdrawalUntil_tried_opensThenActual` with `removed` blind to the callback's being the
actual one. -/
theorem Lp.withdrawalUntil_tried_opensThen {ctx : CallContext} {s : Frame.State} {G : Nat}
    {W : World} (Then : CallView.Call → List CallView.Item → Prop)
    (w : World) (t : U256) (x : Nat) (r : Address) (deadline : Nat) {min0 min1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalWith w t x deadline min0 min1 r)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 3 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode)
    (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (hpart : x ≤ Lp.liquidity W t)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hg : 32744 ≤ G) (hG : G < 2 ^ 256)
    (removed : ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat)
      (cr : Frame.Running) (raw : Except Fault Frame.Exit),
      let C := callback.message.context
      let before := Lp.callbackWorld W ctx.caller
      let child := modifyChild site.context before site.state (Lp.valsWith W ctx.caller t x min0 min1)
        site.state.machine.gasLeft access
      C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
      C.isStatic = false → C.depthLeft = ctx.depthLeft - 2 → C.block = ctx.block →
      C.calldata = Lp.callbackCalldataWith t x min0 min1 (Lp.currency w t 0) (Lp.currency w t 1) r →
      callback.checkpoint.world = before →
      except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas →
      callback.message.gas ≤ G →
      Sh before state [] Memory.empty callback.message.gas 0 →
      Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) → site.pc = 0x5791 →
      site.context = C →
      callback.message.gas - 21371 ≤ site.state.machine.gasLeft →
      site.state.machine.gasLeft ≤ G →
      access ≤ 100 →
      step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
      except64th (callback.message.gas - 21471) ≤ child.message.gas →
      child.message.context.caller = Posm.addr →
      child.message.context.recipient = manager →
      child.message.context.calldata = Lp.modifyCalldata W t x →
      child.checkpoint.world = before →
      enter child = .run cr → (c : Frame.Run cr (.exit raw)) →
      Then ⟨some site.context, child.message, true, cr.state.world, raw >>= settle child⟩
        (CallView.tried c))
    {e : Except Fault Frame.Exit} (run : Frame.Run ⟨0, ctx, s⟩ (.exit e)) :
    Lp.RemovalOpensThen W ctx t x min0 min1 (Lp.currency w t 0) (Lp.currency w t 1) r Then
      (CallView.tried run) :=
  Lp.withdrawalUntil_tried_opensThenActual Then w t x r deadline hcode hfork hcd hlive hdl hstatic hdepth
    hrec hlock hlocked hmgr hposm hside hpart hfresh hwarm hg hG
    (fun callback state site access cr raw h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 _ =>
      removed callback state site access cr raw h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25) run

/-- **Any run of a withdrawal request's frame tried the three calls, nested** (P1, the calls up to
the removal): `Lp.withdrawalUntil_tried_opensThen` saying nothing of the removal. -/
theorem Lp.withdrawalUntil_tried_opens {ctx : CallContext} {s : Frame.State} {G : Nat} {W : World}
    (w : World) (t : U256) (x : Nat) (r : Address) (deadline : Nat) {min0 min1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalWith w t x deadline min0 min1 r)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 3 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode)
    (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (hpart : x ≤ Lp.liquidity W t)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hg : 32744 ≤ G) (hG : G < 2 ^ 256)
    {e : Except Fault Frame.Exit} (run : Frame.Run ⟨0, ctx, s⟩ (.exit e)) :
    Lp.RemovalOpens W ctx t x min0 min1 (Lp.currency w t 0) (Lp.currency w t 1) r (CallView.tried run) :=
  (Lp.withdrawalUntil_tried_opensThen (fun _ _ => True) w t x r deadline hcode hfork hcd hlive hdl
    hstatic hdepth hrec hlock hlocked hmgr hposm hside hpart hfresh hwarm hg hG
    (by intros; trivial) run).opens


/-- **The run of a removal of a positive amount, and the calls it opens** (P0 and P1 for
`Lp.withdrawalUntil_negative_finishesCounted`). Under that theorem's premises (the request with
any deadline not past the block's timestamp, an unsubscribed position, `0 < x ≤` its liquidity,
the `accounting` continuation), the frame's run finishes with no output, both contracts at rest;
it is the only way the frame can end; and what it tried has the `unlock`, `unlockCallback` and
removal calls of `Lp.RemovalOpens`, nested, with their messages and start worlds. -/
theorem Lp.withdrawalUntil_negative_run {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (x : Nat) (recipient : Address)
    (deadline : Nat) {g0 g1 d0 d1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalUntil W t x recipient deadline)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 d1 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (hx : 0 < x) (hpart : x ≤ Lp.liquidity W t)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (flag : U256.and 0xff (Lp.vals W ctx.caller t x).info = 0)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} (within : Lp.ModifyWithin W ctx.caller t x M)
    (hgas : Lp.withdrawGasFloorAt M (PositionManager.GasCallback.takePairBodyGas g0 g1) ≤ G)
    (accounting : ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat),
      let C := callback.message.context
      let before := Lp.callbackWorld W ctx.caller
      C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
      C.isStatic = false → C.depthLeft = ctx.depthLeft - 2 → C.block = ctx.block →
      C.calldata = Lp.callbackCalldata t x (Lp.currency W t 0) (Lp.currency W t 1) recipient →
      callback.checkpoint.world = before →
      except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas →
      callback.message.gas ≤ G →
      Sh before state [] Memory.empty callback.message.gas 0 →
      Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) → site.pc = 0x5791 →
      site.context = C →
      callback.message.gas - 21371 ≤ site.state.machine.gasLeft →
      site.state.machine.gasLeft ≤ G →
      access ≤ 100 →
      step site = .ok (.spawn (modifyChild site.context before site.state
        (Lp.vals W ctx.caller t x) site.state.machine.gasLeft access)
        ⟨.call 0x240 64, false⟩ 0x5792) →
      Lp.NegativeModifyContinuation W ctx.caller t x site access g0 g1 d0 d1) :
    ∃ out, ∃ run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out))),
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world ∧
      (∀ e, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit e)) → e = .ok (.finished [] out)) ∧
      Lp.RemovalOpens W ctx t x 0 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient
        (CallView.tried run) := by
  obtain ⟨out, ⟨run⟩, size, cleared, locked⟩ :=
    Lp.withdrawalUntil_negative_finishesCounted t x recipient deadline hcode hfork hcd hlive hdl hstatic hdepth hrec hlock hlocked hmgr
      hposm hside hx hpart quiet flag hfresh hwarm hG within hgas accounting
  have hg : 32744 ≤ G := by
    have floor := (within.floor_bounds hgas).1
    omega
  refine ⟨out, run, size, cleared, locked, fun e ⟨other⟩ => Frame.Run.exit_unique other run, ?_⟩
  exact Lp.withdrawalUntil_tried_opens W t x recipient deadline hcode hfork hcd hlive hdl hstatic
    (by omega) hrec hlock hlocked hmgr hposm hside hpart hfresh hwarm hg (by omega) run

/-- **What the removal returned, in the world the walk computes.** The removal call `removal` of a
request for token `t`, amount `x`, by sender `a` against `W`: for some removal site `site` and
access price `access`, the accounting conditions of the walk (`Lp.NegativeModifyCore`, the
amounts `a0`, `a1` of its three price ranges and its lets) hold, the call's message is that of the
modification child they name, and the call ended in a success whose output is the two words
`delta` (the caller's delta) and `fees` (the fees accrued), whose world is the world `w2` the lets
compute (the position written, its fee checkpoints moved, the emptied ticks cleared, the pool's
liquidity moved when the price is in range, and the two currency deltas posted), and whose posted
low credit `low` is `delta`'s low half. -/
def Lp.RemovalReturns (W : World) (a : Address) (t : U256) (x : Nat) (removal : CallView.Call) :
    Prop :=
  ∃ site access, Lp.NegativeModifyCore W a t x 0 0 site access fun child after low _ =>
    removal.message = child.message ∧
    ∃ delta fees : U256, low = U256.signextend 0xf delta ∧ ∃ gas meter sub trail,
      removal.result = .ok (.success (delta.toBytes ++ fees.toBytes) gas meter after sub trail)

/-- **The run of a removal of a positive amount, the calls it opens, and what the removal
returned** (P1 with the removal's result and after-world). As `Lp.withdrawalUntil_negative_run`,
and the removal call of `Lp.RemovalOpens` returned as `Lp.RemovalReturns` says: a success, in the
world the walk's lets compute from the accounting conditions `accounting` supplies. -/
theorem Lp.withdrawalUntil_negative_runReturns {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (x : Nat) (recipient : Address)
    (deadline : Nat) {g0 g1 d0 d1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalUntil W t x recipient deadline)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 d1 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (hx : 0 < x) (hpart : x ≤ Lp.liquidity W t)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (flag : U256.and 0xff (Lp.vals W ctx.caller t x).info = 0)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} (within : Lp.ModifyWithin W ctx.caller t x M)
    (hgas : Lp.withdrawGasFloorAt M (PositionManager.GasCallback.takePairBodyGas g0 g1) ≤ G)
    (accounting : ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat),
      let C := callback.message.context
      let before := Lp.callbackWorld W ctx.caller
      C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
      C.isStatic = false → C.depthLeft = ctx.depthLeft - 2 → C.block = ctx.block →
      C.calldata = Lp.callbackCalldata t x (Lp.currency W t 0) (Lp.currency W t 1) recipient →
      callback.checkpoint.world = before →
      except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas →
      callback.message.gas ≤ G →
      Sh before state [] Memory.empty callback.message.gas 0 →
      Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) → site.pc = 0x5791 →
      site.context = C →
      callback.message.gas - 21371 ≤ site.state.machine.gasLeft →
      site.state.machine.gasLeft ≤ G →
      access ≤ 100 →
      step site = .ok (.spawn (modifyChild site.context before site.state
        (Lp.vals W ctx.caller t x) site.state.machine.gasLeft access)
        ⟨.call 0x240 64, false⟩ 0x5792) →
      Lp.NegativeModifyContinuation W ctx.caller t x site access g0 g1 d0 d1) :
    ∃ out, ∃ run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out))),
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world ∧
      (∀ e, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit e)) → e = .ok (.finished [] out)) ∧
      Lp.RemovalOpensThen W ctx t x 0 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient
        (fun removal _ => Lp.RemovalReturns W ctx.caller t x removal) (CallView.tried run) := by
  obtain ⟨out, ⟨run⟩, size, cleared, locked⟩ :=
    Lp.withdrawalUntil_negative_finishesCounted t x recipient deadline hcode hfork hcd hlive hdl
      hstatic hdepth hrec hlock hlocked hmgr hposm hside hx hpart quiet flag hfresh hwarm hG within hgas accounting
  have hg : 32744 ≤ G := by
    have floor := (within.floor_bounds hgas).1
    omega
  refine ⟨out, run, size, cleared, locked, fun e ⟨other⟩ => Frame.Run.exit_unique other run, ?_⟩
  refine Lp.withdrawalUntil_tried_opensThen _ W t x recipient deadline hcode hfork hcd hlive hdl
    hstatic (by omega) hrec hlock hlocked hmgr hposm hside hpart hfresh hwarm hg (by omega) ?_ run
  intro callback state site access cr raw C before child rec code caller value static depth block
    packet saved callbackFloor callbackLe fresh walk atCall context siteLo siteHi accessBound spawned
    childFloor childCaller childRec childPacket childWorld entered c
  have core := accounting callback state site access rec code caller value static depth block
    packet saved callbackFloor callbackLe fresh walk atCall context siteLo siteHi accessBound spawned
  have request : PositionManager.GasCallback.Req site.context (Lp.vals W ctx.caller t x) := by
    rw [context]
    exact Lp.callback_req W ctx.caller t x _ _ recipient code (by rw [block]; exact hfork) packet
      value caller
  refine ⟨site, access, (Lp.negativeModify_returns hx hmgr quiet within hgas callbackFloor
    (by rw [context]; exact static) (by rw [context]; exact packet) request childFloor childCaller
    childRec childPacket childWorld spawned core entered c).mono ?_⟩
  intro after low finalCharge h
  exact ⟨rfl, h⟩

/-- **The run of a removal of amount zero, and the calls it opens** (P0 and P1 for
`Lp.withdrawalUntil_zero_finishesCounted`): as `Lp.withdrawalUntil_negative_run`, for the
request with amount `0` (which collects the position's fees). -/
theorem Lp.withdrawalUntil_zero_run {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (recipient : Address)
    (deadline : Nat) {g0 g1 d0 d1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalUntil W t 0 recipient deadline)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 d1 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (flag : U256.and 0xff (Lp.vals W ctx.caller t 0).info = 0)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} (within : Lp.ModifyWithin W ctx.caller t 0 M)
    (hgas : Lp.withdrawGasFloorAt M (PositionManager.GasCallback.takePairBodyGas g0 g1) ≤ G)
    (accounting : ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat),
      let C := callback.message.context
      let before := Lp.callbackWorld W ctx.caller
      C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
      C.isStatic = false → C.depthLeft = ctx.depthLeft - 2 → C.block = ctx.block →
      C.calldata = Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient →
      callback.checkpoint.world = before →
      except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas →
      callback.message.gas ≤ G →
      Sh before state [] Memory.empty callback.message.gas 0 →
      Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) → site.pc = 0x5791 →
      site.context = C →
      callback.message.gas - 21371 ≤ site.state.machine.gasLeft →
      site.state.machine.gasLeft ≤ G →
      access ≤ 100 →
      step site = .ok (.spawn (modifyChild site.context before site.state
        (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access)
        ⟨.call 0x240 64, false⟩ 0x5792) →
      Lp.ZeroModifyContinuation W ctx.caller t site access g0 g1 d0 d1) :
    ∃ out, ∃ run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out))),
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world ∧
      (∀ e, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit e)) → e = .ok (.finished [] out)) ∧
      Lp.RemovalOpens W ctx t 0 0 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient
        (CallView.tried run) := by
  obtain ⟨out, ⟨run⟩, size, cleared, locked⟩ :=
    Lp.withdrawalUntil_zero_finishesCounted t recipient deadline hcode hfork hcd hlive hdl hstatic hdepth hrec hlock hlocked hmgr
      hposm hside quiet flag hfresh hwarm hG within hgas accounting
  have hg : 32744 ≤ G := by
    have floor := (within.floor_bounds hgas).1
    omega
  refine ⟨out, run, size, cleared, locked, fun e ⟨other⟩ => Frame.Run.exit_unique other run, ?_⟩
  exact Lp.withdrawalUntil_tried_opens W t 0 recipient deadline hcode hfork hcd hlive hdl hstatic
    (by omega) hrec hlock hlocked hmgr hposm hside (Nat.zero_le _) hfresh hwarm hg (by omega) run


/-- **What the zero-amount removal returned.** The removal call `removal` of a request of amount
`0` for token `t` by sender `a` against `W`: for some removal site and access price, the call's
message is that of the modification child they name, and its result is what
`Lp.ZeroModifyReturns` says: a success with the two fee words as output, in the world with the
position's fee checkpoints moved and the two currency deltas posted. -/
def Lp.ZeroRemovalReturns (W : World) (a : Address) (t : U256) (removal : CallView.Call) : Prop :=
  ∃ site access,
    removal.message = (modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.vals W a t 0) site.state.machine.gasLeft access).message ∧
    Lp.ZeroModifyReturns W a t site access removal.result

/-- **The run of a removal of amount zero, the calls it opens, and what the removal returned**:
as `Lp.withdrawalUntil_zero_run`, and the removal call of `Lp.RemovalOpens` returned as
`Lp.ZeroRemovalReturns` says. -/
theorem Lp.withdrawalUntil_zero_runReturns {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (recipient : Address)
    (deadline : Nat) {g0 g1 d0 d1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalUntil W t 0 recipient deadline)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 d1 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (flag : U256.and 0xff (Lp.vals W ctx.caller t 0).info = 0)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} (within : Lp.ModifyWithin W ctx.caller t 0 M)
    (hgas : Lp.withdrawGasFloorAt M (PositionManager.GasCallback.takePairBodyGas g0 g1) ≤ G)
    (accounting : ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat),
      let C := callback.message.context
      let before := Lp.callbackWorld W ctx.caller
      C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
      C.isStatic = false → C.depthLeft = ctx.depthLeft - 2 → C.block = ctx.block →
      C.calldata = Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient →
      callback.checkpoint.world = before →
      except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas →
      callback.message.gas ≤ G →
      Sh before state [] Memory.empty callback.message.gas 0 →
      Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) → site.pc = 0x5791 →
      site.context = C →
      callback.message.gas - 21371 ≤ site.state.machine.gasLeft →
      site.state.machine.gasLeft ≤ G →
      access ≤ 100 →
      step site = .ok (.spawn (modifyChild site.context before site.state
        (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access)
        ⟨.call 0x240 64, false⟩ 0x5792) →
      Lp.ZeroModifyContinuation W ctx.caller t site access g0 g1 d0 d1) :
    ∃ out, ∃ run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out))),
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world ∧
      (∀ e, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit e)) → e = .ok (.finished [] out)) ∧
      Lp.RemovalOpensThen W ctx t 0 0 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient
        (fun removal _ => Lp.ZeroRemovalReturns W ctx.caller t removal) (CallView.tried run) := by
  obtain ⟨out, ⟨run⟩, size, cleared, locked⟩ :=
    Lp.withdrawalUntil_zero_finishesCounted t recipient deadline hcode hfork hcd hlive hdl hstatic
      hdepth hrec hlock hlocked hmgr hposm hside quiet flag hfresh hwarm hG within hgas accounting
  have hg : 32744 ≤ G := by
    have floor := (within.floor_bounds hgas).1
    omega
  refine ⟨out, run, size, cleared, locked, fun e ⟨other⟩ => Frame.Run.exit_unique other run, ?_⟩
  refine Lp.withdrawalUntil_tried_opensThen _ W t 0 recipient deadline hcode hfork hcd hlive hdl
    hstatic (by omega) hrec hlock hlocked hmgr hposm hside (Nat.zero_le _) hfresh hwarm hg (by omega) ?_
    run
  intro callback state site access cr raw C before child rec code caller value static depth block
    packet saved callbackFloor callbackLe fresh walk atCall context siteLo siteHi accessBound spawned
    childFloor childCaller childRec childPacket childWorld entered c
  have inputs := accounting callback state site access rec code caller value static depth block
    packet saved callbackFloor callbackLe fresh walk atCall context siteLo siteHi accessBound spawned
  have request : PositionManager.GasCallback.Req site.context (Lp.vals W ctx.caller t 0) := by
    rw [context]
    exact Lp.callback_req W ctx.caller t 0 _ _ recipient code (by rw [block]; exact hfork) packet
      value caller
  exact ⟨site, access, rfl, Lp.zeroModify_returns hmgr quiet within hgas callbackFloor
    (by rw [context]; exact static) (by rw [context]; exact packet) request childFloor childCaller
    childRec childPacket childWorld inputs entered c⟩

end Blanc.V4
