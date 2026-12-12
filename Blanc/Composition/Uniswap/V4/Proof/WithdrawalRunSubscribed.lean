import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRun
import Blanc.Composition.Lift.UniswapV4.PositionManager.GasMulticall
import Blanc.Composition.Lift.UniswapV4.PositionManager.GasUnsubscribeEnds
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed

/-!
# The run of a subscribed position's withdrawal (route unit P3)

A position with a subscriber cannot be withdrawn by `modifyLiquidities` alone: the position
manager's `unsubscribe(t)` must clear the subscriber first. The interface sends both in one
transaction, as `multicall([unsubscribe(t), modifyLiquidities(unlockData, deadline)])`. This module
reads the run of the position manager's frame entered with that bundle
(`Lp.subscribedWithdrawal`).

* The frame's run finishes, returning `bundleResults` (two empty replies), and it is the only way
  the frame can end.
* What it tried has, in order, two `DELEGATECALL`s at pc `0x1be1` (`Lp.SubscribedCalls`): the
  first runs `unsubscribe(t)` in the frame's context, from the world `W` the frame starts in, and
  succeeds in a world `W1` that `NotifyAfter` names (both subscriber words cleared, then the
  subscriber's `notifyUnsubscribe` with its world kept when it succeeded); the second runs the
  withdrawal request, at one level less of depth, from `W1`, succeeds in the frame's final world,
  and has inside it the `unlock`, `unlockCallback` and removal calls of `Lp.RemovalOpens`, nested,
  with what the removal returned (`Lp.RemovalReturns` for a positive amount,
  `Lp.ZeroRemovalReturns` for amount zero).

The subscriber's notification is code the position manager does not control, and on success its
world is kept; so what the removal needs of its start world (`Lp.RemovalReady`: the request's
bytes, no request in progress, the manager locked, both contracts' code, the sender's approval, the
liquidity, no removal hook, the subscription flag clear, the removal's accounting conditions) is
assumed of every world `NotifyAfter` allows, not derived from `W`.

The statements name nothing from `Headline/`: they are about Jaune's frame runs and Chain's
`CallView.Item`/`CallView.Call`.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)
open Blanc.Lift.UniswapV4.PositionManager.GasCallback (modifyChild)
open Blanc.Lift.UniswapV4.PositionManager.GasMulticall (bundleCalldata bundleChild bundleResults
  posmWord MReq bundle_req bundle_first bundle_second bundle_toFirst bundle_dcStep bundle_dcResume
  bundle_toSecond bundle_toReturn mc7 mc10 mc7_input mc10_input mc7_size mc10_size bytes_window_skip
  bytes_window_all bundleChild_kind bundleChild_transfersValue bundleChild_gas bundleChild_world
  bundleChild_caller bundleChild_recipient bundleChild_value bundleChild_code bundleChild_calldata
  bundleChild_static bundleChild_depth bundleChild_block)
open Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe (world1 world2 NotifyAfter
  SubscriberReturns lockSlot SelectorIs unsubscribe_runEnds UnsubscribeCalls)

/-! ### The request -/

/-- **`unsubscribe(t)`'s call data**: the selector `0xad0b27fb` and the token id. -/
def Lp.unsubscribeCalldata (t : U256) : Bytes := [0xad, 0x0b, 0x27, 0xfb] ++ t.toBytes

theorem Lp.unsubscribeCalldata_length (t : U256) : (Lp.unsubscribeCalldata t).length = 36 := by
  simp only [Lp.unsubscribeCalldata, List.length_append, U256.length_toBytes, List.length_cons,
    List.length_nil]

theorem Lp.unsubscribeCalldata_selector (t : U256) : SelectorIs (Lp.unsubscribeCalldata t) := by
  have sel : Blanc.Chain.calldataSelector (Lp.unsubscribeCalldata t) = 0xad0b27fb := by
    unfold Blanc.Chain.calldataSelector Lp.unsubscribeCalldata
    rw [List.append_assoc,
      List.take_append_of_le_length (by decide : 4 ≤ ([0xad, 0x0b, 0x27, 0xfb] : Bytes).length)]
    decide +kernel
  exact PoolManager.calldataWord_shr_of_selector sel (by decide)

theorem Lp.unsubscribeCalldata_word (t : U256) :
    Bytes.toU256 ((Lp.unsubscribeCalldata t).sliceD (U256.toNat 0x4) 32 0) = t := by
  rw [show U256.toNat 0x4 = ([0xad, 0x0b, 0x27, 0xfb] : Bytes).length + 0 by decide +kernel,
    Lp.unsubscribeCalldata, bytes_window_skip,
    show (32 : Nat) = t.toBytes.length from (U256.length_toBytes t).symm, bytes_window_all]
  exact U256.toU256_toBytes t

/-- **`notifyUnsubscribe(t)`'s call data**: the selector `0xaf45dd14` and the token id. -/
def Lp.notifyUnsubscribeCalldata (t : U256) : Bytes := [0xaf, 0x45, 0xdd, 0x14] ++ t.toBytes

/-- **The withdrawal of a subscribed position**: the position manager's
`multicall([unsubscribe(t), modifyLiquidities(unlockData, deadline)])`, the second element being
the withdrawal request `Lp.withdrawalUntil w t x r deadline`. -/
def Lp.subscribedWithdrawal (w : World) (t : U256) (x : Nat) (r : Address) (deadline : Nat) :
    Bytes :=
  bundleCalldata (Lp.unsubscribeCalldata t) (Lp.withdrawalUntil w t x r deadline)

/-! ### What the run tried -/

/-- **The two calls of a subscribed withdrawal, in order.** What was tried (`items`) by a frame of
the position manager in `ctx` that starts in `W` has, at pc `0x1be1`, a call made in `ctx` whose
code ran: `unsubscribe(t)`'s, a plain call from `ctx`'s sender to the position manager's code
as the position manager, with `ctx`'s value, not static, one level deeper, in the same block,
starting in `W` and succeeding with no output in a world `W1` that `NotifyAfter` names, and,
when the subscriber has code and is not a precompile, having inside it at pc `0x326a` the
`notifyUnsubscribe(t)` call of the subscriber (from the position manager, no value, not static,
two levels deeper, at most `150000` gas, starting in `world2 W ctx v`, both subscriber words
cleared); and
later, again at pc `0x1be1`, the call of `request` in the same context, starting in `W1`, of which
`Then` holds with `W1` and what its code tried. Around the two calls the frame makes no other call,
and inside the first, `unsubscribe(t)`'s frame calls only the lock query and the notification
(`UnsubscribeCalls`). -/
def Lp.SubscribedCalls (W : World) (ctx : CallContext) (v : PositionManager.GasUnsubscribe.Vals)
    (t : U256) (request : Bytes) (Then : World → CallView.Call → List CallView.Item → Prop)
    (items : List CallView.Item) : Prop :=
  ∃ W1, NotifyAfter (world2 W ctx v) ctx.recipient v.subWord.toAddress W1 ∧
  ∃ pre q1 unsub inside1 after1 mid q2 removal inside2 after2 post,
    items = pre ++ .step q1 :: .call unsub inside1 after1 ::
      (mid ++ .step q2 :: .call removal inside2 after2 :: post) ∧
    CallView.CallsAre (CallView.calls pre) [] ∧ CallView.CallsAre (CallView.calls mid) [] ∧
    CallView.CallsAre (CallView.calls post) [] ∧
    UnsubscribeCalls unsub.message.context v (CallView.calls inside1) ∧
    q1.pc = 0x1be1 ∧ q1.context = ctx ∧ unsub.caller = some ctx ∧ unsub.ranCode = true ∧
    unsub.message.kind = .call ∧
    unsub.message.context.caller = ctx.caller ∧
    unsub.message.context.recipient = Posm.addr ∧
    unsub.message.context.code = Posm.code ∧
    unsub.message.context.value = ctx.value ∧
    unsub.message.context.isStatic = false ∧
    unsub.message.context.depthLeft = ctx.depthLeft - 1 ∧
    unsub.message.context.block = ctx.block ∧
    unsub.message.context.calldata = Lp.unsubscribeCalldata t ∧
    unsub.start = W ∧
    (∃ gas meter sub trail, unsub.result = .ok (.success [] gas meter W1 sub trail)) ∧
    (((world2 W ctx v).state.get v.subWord.toAddress).code.size.toU256 ≠ 0 →
      ¬ ctx.block.rules.isPrecompile v.subWord.toAddress →
      Lp.CallAt inside1 unsub.message.context 0x326a fun notify _ =>
        notify.message.kind = .call ∧
        notify.message.context.caller = Posm.addr ∧
        notify.message.context.recipient = v.subWord.toAddress ∧
        notify.message.context.value = 0 ∧
        notify.message.context.isStatic = false ∧
        notify.message.context.depthLeft = ctx.depthLeft - 1 - 1 ∧
        notify.message.context.calldata = Lp.notifyUnsubscribeCalldata t ∧
        notify.message.gas ≤ 150000 ∧
        notify.start = world2 W ctx v) ∧
    q2.pc = 0x1be1 ∧ q2.context = ctx ∧ removal.caller = some ctx ∧ removal.ranCode = true ∧
    removal.message.kind = .call ∧
    removal.message.context.caller = ctx.caller ∧
    removal.message.context.recipient = Posm.addr ∧
    removal.message.context.code = Posm.code ∧
    removal.message.context.value = ctx.value ∧
    removal.message.context.isStatic = false ∧
    removal.message.context.depthLeft = ctx.depthLeft - 1 ∧
    removal.message.context.block = ctx.block ∧
    removal.message.context.calldata = request ∧
    removal.start = W1 ∧
    Then W1 removal inside2

/-! ### What the removal needs of its start world -/

/-- **The removal's accounting conditions**: the `accounting` premise of
`Lp.withdrawalUntil_negative_runReturns` and `Lp.withdrawalUntil_zero_runReturns`, for a removal
frame whose sender is `a`, with `depth` levels left, in `block`, given `G` gas, with `Cont` what
the walk is handed at the removal site. -/
def Lp.RemovalAccounting (W : World) (a : Address) (depth : Nat) (block : BlockContext) (t : U256)
    (x : Nat) (r : Address) (G : Nat) (Cont : Frame.Running → Nat → Prop) : Prop :=
  ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat),
    let C := callback.message.context
    let before := Lp.callbackWorld W a
    C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
    C.isStatic = false → C.depthLeft = depth - 2 → C.block = block →
    C.calldata = Lp.callbackCalldata t x (Lp.currency W t 0) (Lp.currency W t 1) r →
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
      (Lp.vals W a t x) site.state.machine.gasLeft access)
      ⟨.call 0x240 64, false⟩ 0x5792) →
    Cont site access

/-- **What the removal needs of the world `W1` it starts in**: the request's bytes read in `W1`
are `bytes`; no request in progress; the manager locked; both contracts' code in place; the
sender `a` on the holder's side; the amount at most the liquidity; no removal hook; the
position's subscription flag clear; and the accounting conditions for any gas. -/
structure Lp.RemovalReady (W1 : World) (a : Address) (depth : Nat) (block : BlockContext)
    (t : U256) (x : Nat) (r : Address) (deadline : Nat) (bytes : Bytes)
    (Cont : Frame.Running → Nat → Prop) : Prop where
  request : Lp.withdrawalUntil W1 t x r deadline = bytes
  noRequest : Lp.NoRequest W1
  locked : Locked W1
  mgr : W1.state.getCode manager = managerCode
  posm : W1.state.getCode Posm.addr = Posm.code
  side : Lp.ApprovedOrOwner W1 a t
  part : x ≤ Lp.liquidity W1 t
  quiet : Lp.NoRemovalHook (Lp.poolKey W1 t)
  flag : U256.and 0xff (Lp.vals W1 a t x).info = 0
  accounting : ∀ G, Lp.RemovalAccounting W1 a depth block t x r G Cont

/-! ### The gas -/

/-- **The gas floor of a subscribed position's withdrawal**, the bundle: the multicall forwards
to its second leg, the removal request, at least `except64th (G − 237600)` of the `G` it is given
(`Lp.subscribed_run`: the first leg, `unsubscribe(t)`, spends at most `230000`, the subscriber's
`150000` included, and the multicall's own steps the rest), so `G` must leave the unsubscribed
removal its floor `Lp.withdrawGasFloor false g0 g1 0` there. The removal runs with no subscriber,
so its floor is the unsubscribed one. -/
def Lp.withdrawGasFloorBundled (g0 g1 : Nat) : Nat :=
  237600 + PositionManager.GasCallback.inv64 (Lp.withdrawGasFloor false g0 g1 0)

/-- The bundled floor leaves the removal its floor in what the multicall forwards. -/
theorem Lp.withdrawGasFloor_of_bundled {g0 g1 G : Nat} (h : Lp.withdrawGasFloorBundled g0 g1 ≤ G) :
    Lp.withdrawGasFloor false g0 g1 0 ≤ except64th (G - 237600) := by
  refine (PositionManager.GasCallback.le_except64th_inv64 _).trans (except64th_mono ?_)
  unfold Lp.withdrawGasFloorBundled at h
  omega

/-! ### The run -/

/-- **The bundle's actual run up to its second call.** A prefix `P` of the run of the position
manager's frame in `ctx` from `⟨0, ctx, s⟩` to the second `DELEGATECALL` at pc `0x1be1` in state
`st2` is: a run `p1` that makes no call, to the first `DELEGATECALL` at pc `0x1be1`; that call,
`unsubscribe(t)` (a plain call from `ctx`'s sender to the position manager's code as the position
manager, not static, entered in `cr1`, whose run `run1` finished with no output in `out1`, and
whose calls are `UnsubscribeCalls`), the frame resuming in `rs1`, in `out1`'s world; and a run `p12`
that makes no call, to the second, in that world. The record word `positionInfo[v.t]` where the
frame starts is `v.info`; `unsubscribe(t)` stops in `world2` (both subscriber words cleared, from
where the frame starts) or in the world listed after the notification it made, which started in
`world2`. -/
def Lp.FirstLeg (ctx : CallContext) (s : Frame.State) (v : PositionManager.GasUnsubscribe.Vals)
    (st2 : Frame.State) (P : Frame.Run.Prefix ⟨0, ctx, s⟩ ⟨0x1be1, ctx, st2⟩) : Prop :=
  ∃ (st1 : Frame.State) (p1 : Frame.Run.Prefix ⟨0, ctx, s⟩ ⟨0x1be1, ctx, st1⟩) (f1 : Frame)
    (pend1 : Pending) (pc1 : Nat) (cr1 : Frame.Running) (out1 : Frame.State) (rs1 : Frame.State)
    (spawn1 : step ⟨0x1be1, ctx, st1⟩ = .ok (.spawn f1 pend1 pc1)) (ent1 : enter f1 = .run cr1)
    (run1 : Frame.Run cr1 (.exit (.ok (.finished [] out1))))
    (hr1 : resumeCaller ctx.block.rules f1 pend1 (.ok (.finished [] out1) >>= settle f1) = .ok rs1)
    (p12 : Frame.Run.Prefix ⟨pc1, ctx, rs1⟩ ⟨0x1be1, ctx, st2⟩),
    P = Frame.Run.append p1 (.callRan spawn1 ent1 run1 hr1 p12) ∧ CallFree p1 ∧ CallFree p12 ∧
    cr1.context = f1.message.context ∧ f1.message.kind = .call ∧
    f1.message.context.caller = ctx.caller ∧ f1.message.context.recipient = Posm.addr ∧
    f1.message.context.code = Posm.code ∧ f1.message.context.isStatic = false ∧
    rs1.world = out1.world ∧
    UnsubscribeCalls f1.message.context v (CallView.calls (CallView.tried run1)) ∧
    (Jaune.State.get s.world.state Posm.addr).storage.get (keccakTwoWords v.t 0x9) = v.info ∧
    st2.world = rs1.world ∧
    (out1.world = world2 s.world f1.message.context v ∨ ∃ made inside,
      .call made inside out1.world ∈ CallView.calls (CallView.tried run1) ∧
      PositionManager.GasUnsubscribe.NotifyMade f1.message.context v made inside ∧
      made.start = world2 s.world f1.message.context v)

/-- A finished frame of a plain call settles to a success with its output, gas and world. -/
theorem settle_finished_call {f : Frame} {output : Bytes} {out : Frame.State}
    (hk : f.message.kind = .call) :
    ∃ meter sub trail, settle f (.finished output out) =
      .ok (.success output out.machine.gasLeft meter out.world sub trail) := by
  rw [MessageExecution.settle_ok_call f output out hk]
  exact ⟨_, _, _, rfl⟩

/-- **The run of the bundle, given its second call.** The frame of the position manager entered
with `multicall([unsubscribe(t), request])` (a 676-byte `request`) finishes with `bundleResults`;
what it tried is `Lp.SubscribedCalls`, the second call ending in the frame's final world, with
`Then` of what `second` says of any frame of `request` started in a world `NotifyAfter` allows.
Premises: those of `unsubscribe_runEnds` for the frame's context, and `300000 ≤ G < 2^256`. -/
theorem Lp.subscribed_run {ctx : CallContext} {s : Frame.State} {G : Nat} {W : World}
    (v : PositionManager.GasUnsubscribe.Vals) (t : U256) (request : Bytes)
    (Then : World → CallContext → World → List CallView.Item → Prop)
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = bundleCalldata (Lp.unsubscribeCalldata t) request)
    (hlen : request.length = 676)
    (hstatic : ctx.isStatic = false) (hdepth : 2 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hposm : W.state.getCode Posm.addr = Posm.code)
    (ht : v.t = t) (hcw : ctx.caller.toU256 = v.cw)
    (Rd : PositionManager.GasUnsubscribe.Reads W ctx v) (F : PositionManager.GasUnsubscribe.Facts v)
    (A : PositionManager.GasUnsubscribe.IsHolder v ∨ PositionManager.GasUnsubscribe.IsApproved v ∨
      PositionManager.GasUnsubscribe.IsOperator v)
    (Re : PositionManager.GasUnsubscribe.Reads1 (world1 W ctx v) ctx v)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (lock : (W.transientStorage.getD managerWord.toAddress .empty).get lockSlot = v.unl)
    (returns : ∀ a, SubscriberReturns a)
    (posmAfter : ∀ W1, NotifyAfter (world2 W ctx v) ctx.recipient v.subWord.toAddress W1 →
      ∀ (st2 : Frame.State) (P : Frame.Run.Prefix ⟨0, ctx, s⟩ ⟨0x1be1, ctx, st2⟩),
      Lp.FirstLeg ctx s v st2 P → st2.world = W1 →
      W1.state.getCode Posm.addr = Posm.code)
    (second : ∀ W1, NotifyAfter (world2 W ctx v) ctx.recipient v.subWord.toAddress W1 →
      ∀ (st2 : Frame.State) (P : Frame.Run.Prefix ⟨0, ctx, s⟩ ⟨0x1be1, ctx, st2⟩),
      Lp.FirstLeg ctx s v st2 P → st2.world = W1 →
      ∀ (f2 : Frame) (pend2 : Pending) (pc2 : Nat),
      step ⟨0x1be1, ctx, st2⟩ = .ok (.spawn f2 pend2 pc2) →
      ∀ (c2 : CallContext) (s2 : Frame.State) (G2 : Nat), enter f2 = .run ⟨0, c2, s2⟩ →
      c2.caller = ctx.caller → c2.recipient = Posm.addr → c2.code = Posm.code →
      c2.calldata = request → c2.isStatic = false → c2.depthLeft = ctx.depthLeft - 1 →
      c2.block = ctx.block → except64th (G - 237600) ≤ G2 → G2 ≤ G →
      Sh W1 s2 [] Memory.empty G2 0 →
      ∃ out2, ∃ run2 : Frame.Run ⟨0, c2, s2⟩ (.exit (.ok (.finished [] out2))),
        Then W1 c2 out2.world (CallView.tried run2))
    (hfresh : Sh W s [] Memory.empty G 0) (big : 300000 ≤ G) (hG : G < 2 ^ 256) :
    ∃ out, ∃ run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished bundleResults out))),
      (∀ e, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit e)) → e = .ok (.finished bundleResults out)) ∧
      Lp.SubscribedCalls W ctx v t request (fun W1 removal inside =>
        (∃ gas meter sub trail, removal.result = .ok (.success [] gas meter out.world sub trail)) ∧
        Then W1 removal.message.context out.world inside) (CallView.tried run) := by
  have hc : ctx.code = PositionManager.code := hcode
  have fork : WalkRules ctx.block.fork := managerForks_walkRules hfork
  have self : ctx.recipient.toU256 = 0xbd216513d74c8cf14cf4747e6aaa6420ff64ee9e := by
    rw [hrec]
    decide +kernel
  have R : MReq ctx := bundle_req hc fork self (Lp.unsubscribeCalldata_length t) hlen hcd
  have posmAddr : posmWord.toAddress = Posm.addr := by decide +kernel
  have notPre : ¬ ctx.block.rules.isPrecompile Posm.addr := (forks_notPrecompile _ hfork).2
  have posmPlain : ∀ W' : World, W'.state.getCode Posm.addr = Posm.code →
      getDelegatedCodeAddress (W'.state.get posmWord.toAddress).code = none := by
    intro W' h'
    rw [posmAddr]
    change getDelegatedCodeAddress (W'.state.getCode Posm.addr) = none
    rw [h']
    exact not_designator_of_size (by decide +kernel)
  -- To the first call.
  obtain ⟨⟨pc1, k1, st1⟩, ⟨⟨p1, free1⟩⟩, at1, same1, h1⟩ := bundle_toFirst R hfresh (by omega)
  change pc1 = 0x1be1 at at1
  change k1 = ctx at same1
  subst pc1 k1
  obtain ⟨acc1, acc1le, spawn1⟩ := bundle_dcStep R h1 (by rw [mc7_size]; decide)
    (posmPlain W hposm) (by omega) (by omega) hG
  set f1 := bundleChild ctx W st1 [0x0, 0x2, 0x44, 0x80, 0xac9650d8] 0x24 (mc7 ctx.calldata)
    (except64th (G - 1700 - acc1)) acc1 with hf1
  obtain ⟨⟨cpc1, cctx1, cst1⟩, ent1, e1pc, e1ctx, sh1⟩ := enter_delegate_fresh (f := f1)
    (a := Posm.addr) rfl rfl (by show some posmWord.toAddress = some Posm.addr; rw [posmAddr])
    notPre
  change cpc1 = 0 at e1pc
  change cctx1 = f1.message.context at e1ctx
  subst cpc1 cctx1
  have world1 : f1.checkpoint.world = W := h1.world
  rw [world1] at sh1
  have cd1 : f1.message.context.calldata = Lp.unsubscribeCalldata t := by
    show Array.sliceD (mc7 ctx.calldata).data _ _ 0 = _
    rw [mc7_input, hcd, bundle_first (Lp.unsubscribeCalldata_length t)]
  have R1 : PositionManager.GasUnsubscribe.Req f1.message.context v :=
    { code := by
        show (W.state.get posmWord.toAddress).code = PositionManager.code
        rw [posmAddr]
        exact hposm
      fork := fork
      sizeWord := by rw [cd1, Lp.unsubscribeCalldata_length]; decide
      callerWord := hcw
      w4 := by rw [cd1, Lp.unsubscribeCalldata_word, ht] }
  have grant1 : 230000 ≤ except64th (G - 1700 - acc1) := by unfold except64th; omega
  have grant1le : except64th (G - 1700 - acc1) ≤ G - 1700 - acc1 := by unfold except64th; omega
  obtain ⟨out1, run1, calls1, spent1, after1, kept1⟩ := unsubscribe_runEnds (ctx := f1.message.context)
    (W := W) (v := v) R1 ⟨Rd.owner, Rd.approved, Rd.operator, Rd.sub, Rd.info⟩ F A ⟨Re.sub2⟩
    (by show (false || ctx.isStatic) = false; rw [hstatic]; rfl)
    (by rw [cd1, Lp.unsubscribeCalldata_length]) (by rw [cd1]; exact Lp.unsubscribeCalldata_selector t)
    installed (by show ctx.depthLeft - 1 ≠ 0; omega) lock returns sh1 grant1
    (by show except64th (G - 1700 - acc1) < 2 ^ 256; omega)
  have sp1 : except64th (G - 1700 - acc1) ≤ out1.machine.gasLeft + 230000 := spent1
  have notifies : ((world2 W ctx v).state.get v.subWord.toAddress).code.size.toU256 ≠ 0 →
      ¬ ctx.block.rules.isPrecompile v.subWord.toAddress →
      Lp.CallAt (CallView.tried run1) f1.message.context 0x326a fun notify _ =>
        notify.message.kind = .call ∧
        notify.message.context.caller = Posm.addr ∧
        notify.message.context.recipient = v.subWord.toAddress ∧
        notify.message.context.value = 0 ∧
        notify.message.context.isStatic = false ∧
        notify.message.context.depthLeft = ctx.depthLeft - 1 - 1 ∧
        notify.message.context.calldata = Lp.notifyUnsubscribeCalldata t ∧
        notify.message.gas ≤ 150000 ∧
        notify.start = world2 W ctx v := by
    intro present npre
    obtain ⟨q, ⟨p⟩, qpc, qctx, qworld, m1, access, grant, glo, qstep⟩ :=
      PositionManager.GasUnsubscribe.unsubscribe_notifies (ctx := f1.message.context) (W := W)
        (v := v) R1 ⟨Rd.owner, Rd.approved, Rd.operator, Rd.sub, Rd.info⟩ F A ⟨Re.sub2⟩
        (by show (false || ctx.isStatic) = false; rw [hstatic]; rfl)
        (by rw [cd1, Lp.unsubscribeCalldata_length])
        (by rw [cd1]; exact Lp.unsubscribeCalldata_selector t)
        installed (by show ctx.depthLeft - 1 ≠ 0; omega) lock present sh1 grant1
        (by show except64th (G - 1700 - acc1) < 2 ^ 256; omega)
    obtain ⟨cr, ent, _, _, shn⟩ := PositionManager.GasUnsubscribe.enter_notify_fresh
      (ctx := f1.message.context) (s := q.state) (v := v) (m1 := m1) (grant := grant)
      (access := access) npre
    obtain ⟨pre, raw, c, after, post, htried⟩ := CallView.tried_call_at run1 p qstep ent
    refine ⟨pre, q, _, _, after, post, htried, qpc, qctx, by rw [qctx], rfl, rfl, hrec, rfl, rfl,
      by show (false || (false || ctx.isStatic)) = false; rw [hstatic]; rfl, rfl, ?_, glo,
      shn.world.trans qworld⟩
    show Array.sliceD (PositionManager.GasUnsubscribe.tm8 m1 v).data _ _ 0 = _
    rw [PositionManager.GasUnsubscribe.notify_packet, ht]
    rfl
  obtain ⟨meter1, sub1, trail1, settled1⟩ := settle_finished_call (f := f1) (output := [])
    (out := out1) rfl
  have o1le : out1.machine.gasLeft ≤ except64th (G - 1700 - acc1) :=
    settled_gasLeft_le ent1 run1 settled1
  obtain ⟨rs1, restart1, hrs1, reply1⟩ := bundle_dcResume (S := [0x0, 0x2, 0x44, 0x80, 0xac9650d8])
    (inS := 0x24) (grant := except64th (G - 1700 - acc1)) (access := acc1) (output := [])
    (g := out1.machine.gasLeft) (meter := meter1) (Wr := out1.world) (sub := sub1)
    (trail := trail1) R h1 (by rw [mc7_size]; decide) (by decide)
  -- To the second call.
  obtain ⟨⟨pc2, k2, st2⟩, ⟨⟨p12, free12⟩⟩, at2, same2, h2⟩ := bundle_toSecond R hrs1 reply1 (by omega)
  change pc2 = 0x1be1 at at2
  change k2 = ctx at same2
  subst pc2 k2
  have hr1 : resumeCaller ctx.block.rules f1 ⟨.call (0 : U256).toNat (0 : U256).toNat, false⟩
      (.ok (.finished [] out1) >>= settle f1) = .ok rs1 := by
    change resumeCaller _ _ _ (settle f1 (.finished [] out1)) = _
    rw [settled1]
    exact restart1
  let P : Frame.Run.Prefix ⟨0, ctx, s⟩ ⟨0x1be1, ctx, st2⟩ :=
    Frame.Run.append p1 (.callRan spawn1 ent1 run1 hr1 p12)
  have leg : Lp.FirstLeg ctx s v st2 P :=
    ⟨st1, p1, f1, _, _, _, out1, rs1, spawn1, ent1, run1, hr1, p12, rfl, free1, free12, rfl, rfl,
      bundleChild_caller, by rw [bundleChild_recipient]; exact hrec,
      by show (W.state.get posmWord.toAddress).code = Posm.code; rw [posmAddr]; exact hposm,
      by show (false || ctx.isStatic) = false; rw [hstatic]; rfl, hrs1.world, calls1,
      by rw [hfresh.world, ← hrec]; exact Rd.info, h2.world.trans hrs1.world.symm,
      by rw [hfresh.world]; exact kept1⟩
  have st2World : st2.world = out1.world := h2.world
  obtain ⟨Gr1, hGr1⟩ : ∃ g, G - 1700 - (except64th (G - 1700 - acc1) + acc1) +
      out1.machine.gasLeft = g := ⟨_, rfl⟩
  rw [hGr1] at h2
  have notified : NotifyAfter (world2 W ctx v) ctx.recipient v.subWord.toAddress out1.world :=
    after1
  obtain ⟨acc2, acc2le, spawn2⟩ := bundle_dcStep R h2 (by rw [mc10_size]; decide)
    (posmPlain _ (posmAfter _ notified st2 P leg st2World)) (by omega) (by omega) (by omega)
  generalize hf2 : bundleChild ctx out1.world st2 [0x1, 0x2, 0x44, 0x80, 0xac9650d8] 0x2a4
    (mc10 ctx.calldata) (except64th (Gr1 - 688 - acc2)) acc2 = f2 at spawn2
  have f2block : f2.message.context.block = ctx.block := by rw [← hf2]; exact bundleChild_block
  obtain ⟨⟨cpc2, cctx2, cst2⟩, ent2, e2pc, e2ctx, sh2⟩ := enter_delegate_fresh (f := f2)
    (a := Posm.addr) (by rw [← hf2]; exact bundleChild_kind)
    (by rw [← hf2]; exact bundleChild_transfersValue)
    (by rw [← hf2]; show some posmWord.toAddress = some Posm.addr; rw [posmAddr])
    (by rw [f2block]; exact notPre)
  change cpc2 = 0 at e2pc
  change cctx2 = f2.message.context at e2ctx
  subst cpc2 cctx2
  have world2' : f2.checkpoint.world = out1.world := by
    rw [← hf2, bundleChild_world]; exact h2.world
  rw [world2'] at sh2
  have g2 : f2.message.gas = except64th (Gr1 - 688 - acc2) := by rw [← hf2, bundleChild_gas]
  rw [g2] at sh2
  have cd2 : f2.message.context.calldata = request := by
    rw [← hf2, bundleChild_calldata, mc10_input, hcd, bundle_second (Lp.unsubscribeCalldata_length t) hlen]
  have static2 : f2.message.context.isStatic = false := by
    rw [← hf2, bundleChild_static, hstatic]
  have lo2 : except64th (G - 237600) ≤ except64th (Gr1 - 688 - acc2) :=
    except64th_mono (by omega)
  have hi2 : except64th (Gr1 - 688 - acc2) ≤ Gr1 - 688 - acc2 := by unfold except64th; omega
  have gr1le : Gr1 - 688 - acc2 ≤ G := by
    rw [← hGr1]
    clear * - o1le grant1le
    omega
  obtain ⟨out2, run2, then2⟩ := second out1.world notified st2 P leg st2World f2 _ _ spawn2
    f2.message.context cst2 (except64th (Gr1 - 688 - acc2)) ent2 (by rw [← hf2, bundleChild_caller])
    (by rw [← hf2, bundleChild_recipient]; exact hrec)
    (by
      rw [← hf2, bundleChild_code, posmAddr]
      exact posmAfter _ notified st2 P leg st2World)
    cd2 static2 (by rw [← hf2, bundleChild_depth]) f2block lo2 (hi2.trans gr1le) sh2
  obtain ⟨meter2, sub2, trail2, settled2⟩ := settle_finished_call (f := f2) (output := [])
    (out := out2) (by rw [← hf2]; exact bundleChild_kind)
  have kind2 : f2.message.kind = .call := by rw [← hf2, bundleChild_kind]
  have caller2 : f2.message.context.caller = ctx.caller := by rw [← hf2, bundleChild_caller]
  have recip2 : f2.message.context.recipient = Posm.addr := by
    rw [← hf2, bundleChild_recipient]; exact hrec
  have value2 : f2.message.context.value = ctx.value := by rw [← hf2, bundleChild_value]
  have depth2 : f2.message.context.depthLeft = ctx.depthLeft - 1 := by
    rw [← hf2, bundleChild_depth]
  have code2 : f2.message.context.code = Posm.code := by
    rw [← hf2, bundleChild_code, posmAddr]; exact posmAfter _ notified st2 P leg st2World
  have o2le : out2.machine.gasLeft ≤ except64th (Gr1 - 688 - acc2) :=
    (settled_gasLeft_le ent2 run2 settled2).trans g2.le
  obtain ⟨rs2, restart2, hrs2, reply2⟩ := bundle_dcResume (S := [0x1, 0x2, 0x44, 0x80, 0xac9650d8])
    (inS := 0x2a4) (grant := except64th (Gr1 - 688 - acc2)) (access := acc2) (output := [])
    (g := out2.machine.gasLeft) (meter := meter2) (Wr := out2.world) (sub := sub2)
    (trail := trail2) R h2 (by rw [mc10_size]; decide) (by decide)
  rw [hf2] at restart2
  have tailGas : 911 ≤ Gr1 - 688 - (except64th (Gr1 - 688 - acc2) + acc2) +
      out2.machine.gasLeft := by
    unfold except64th
    omega
  obtain ⟨out, tail, tailCalls, finalWorld, _⟩ := bundle_toReturn R hrs2 reply2 tailGas
  -- The run.
  have hr2 : resumeCaller ctx.block.rules f2 ⟨.call (0 : U256).toNat (0 : U256).toNat, false⟩
      (.ok (.finished [] out2) >>= settle f2) = .ok rs2 := by
    change resumeCaller _ _ _ (settle f2 (.finished [] out2)) = _
    rw [settled2]
    exact restart2
  let r2 : Frame.Run ⟨0x1be1, ctx, st2⟩ (.exit (.ok (.finished bundleResults out))) :=
    .callRan spawn2 ent2 run2 hr2 tail
  let r1 : Frame.Run ⟨0x1be1, ctx, st1⟩ (.exit (.ok (.finished bundleResults out))) :=
    .callRan spawn1 ent1 run1 hr1 (Frame.Run.append p12 r2)
  let run := Frame.Run.append p1 r1
  have tried : CallView.tried run = CallView.tried p1 ++ .step ⟨0x1be1, ctx, st1⟩ ::
      .call ⟨some ctx, f1.message, true, cst1.world, .ok (.finished [] out1) >>= settle f1⟩
        (CallView.tried run1) rs1.world ::
      (CallView.tried p12 ++ .step ⟨0x1be1, ctx, st2⟩ ::
        .call ⟨some ctx, f2.message, true, cst2.world, .ok (.finished [] out2) >>= settle f2⟩
          (CallView.tried run2) rs2.world :: CallView.tried tail) := by
    simp only [run, r1, r2, CallView.tried_append]
    rw [CallView.tried, CallView.tried_append, CallView.tried]
  refine ⟨out, run, fun e ⟨other⟩ => Frame.Run.exit_unique other run, out1.world, notified,
    CallView.tried p1, ⟨0x1be1, ctx, st1⟩, _, _, _, CallView.tried p12, ⟨0x1be1, ctx, st2⟩, _, _, _,
    CallView.tried tail, tried, by rw [CallView.calls_tried_callFree p1 free1]; trivial,
    by rw [CallView.calls_tried_callFree p12 free12]; trivial, tailCalls, calls1,
    rfl, rfl, rfl, rfl, rfl, rfl, hrec, ?_, rfl,
    by show (false || ctx.isStatic) = false; rw [hstatic]; rfl, rfl, rfl, cd1, sh1.world,
    ⟨_, _, _, _, settled1⟩, notifies, rfl, rfl, rfl, rfl, kind2, caller2, recip2, code2,
    value2, static2, depth2, f2block,
    cd2, sh2.world, ⟨out2.machine.gasLeft, meter2, sub2, trail2, ?_⟩, ?_⟩
  · show (W.state.get posmWord.toAddress).code = Posm.code
    rw [posmAddr]
    exact hposm
  · rw [finalWorld]
    exact settled2
  · rw [finalWorld]
    exact then2

/-- **The run of a subscribed position's withdrawal of a positive amount** (P3, `x > 0`). The
frame of the position manager in `ctx`, entered with `Lp.subscribedWithdrawal W t x recipient
deadline` in `W`, finishes with `bundleResults`, the only way it can end; and what it tried is
`Lp.SubscribedCalls`: `unsubscribe(t)` succeeding in a world `W1` that `NotifyAfter` names, then
the withdrawal request from `W1`, succeeding in the frame's final world, with the `unlock`,
`unlockCallback` and removal calls of `Lp.RemovalOpens` inside it and the removal returning as
`Lp.RemovalReturns` says in `W1`. Premises: the frame (the position manager's code as the position
manager, under a covered fork, not static, `5 + max d0 d1` levels left, the deadline not past the
block's timestamp); `unsubscribe_runEnds`'s, for the token's values `v` (`v.t = t`, the sender's
word `v.cw`); `Lp.RemovalReady` of every world `NotifyAfter` allows; and the gas
(`G + 351900 < 2^256`, the removal's floor within `except64th (G − 237600)`). -/
theorem Lp.subscribedWithdrawal_negative_run {ctx : CallContext} {s : Frame.State} {G : Nat}
    {W : World} (v : PositionManager.GasUnsubscribe.Vals) (t : U256) (x : Nat)
    (recipient : Address) (deadline : Nat) {g0 g1 d0 d1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.subscribedWithdrawal W t x recipient deadline)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false) (hdepth : 5 + max d0 d1 ≤ ctx.depthLeft)
    (hrec : ctx.recipient = Posm.addr) (hposm : W.state.getCode Posm.addr = Posm.code)
    (ht : v.t = t) (hcw : ctx.caller.toU256 = v.cw)
    (Rd : PositionManager.GasUnsubscribe.Reads W ctx v) (F : PositionManager.GasUnsubscribe.Facts v)
    (A : PositionManager.GasUnsubscribe.IsHolder v ∨ PositionManager.GasUnsubscribe.IsApproved v ∨
      PositionManager.GasUnsubscribe.IsOperator v)
    (Re : PositionManager.GasUnsubscribe.Reads1 (world1 W ctx v) ctx v)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (lock : (W.transientStorage.getD managerWord.toAddress .empty).get lockSlot = v.unl)
    (returns : ∀ a, SubscriberReturns a) (hx : 0 < x)
    (ready : ∀ W1, NotifyAfter (world2 W ctx v) ctx.recipient v.subWord.toAddress W1 →
      ∀ (st2 : Frame.State) (P : Frame.Run.Prefix ⟨0, ctx, s⟩ ⟨0x1be1, ctx, st2⟩),
      Lp.FirstLeg ctx s v st2 P → st2.world = W1 →
      Lp.RemovalReady W1 ctx.caller (ctx.depthLeft - 1) ctx.block t x recipient deadline
        (Lp.withdrawalUntil W t x recipient deadline)
        (fun site access => Lp.NegativeModifyContinuation W1 ctx.caller t x site access g0 g1 d0 d1))
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    (hgas : Lp.withdrawGasFloor false g0 g1 0 ≤ except64th (G - 237600)) :
    ∃ out, ∃ run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished bundleResults out))),
      (∀ e, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit e)) → e = .ok (.finished bundleResults out)) ∧
      Lp.SubscribedCalls W ctx v t (Lp.withdrawalUntil W t x recipient deadline)
        (fun W1 removal inside =>
          (∃ gas meter sub trail, removal.result = .ok (.success [] gas meter out.world sub trail)) ∧
          Lp.RemovalOpensThen W1 removal.message.context t x 0 0 (Lp.currency W1 t 0)
            (Lp.currency W1 t 1) recipient (fun rm _ => Lp.RemovalReturns W1 ctx.caller t x rm)
            inside)
        (CallView.tried run) := by
  have big : 300000 ≤ G := by
    have floor := hgas
    simp only [Lp.withdrawGasFloor, PositionManager.GasCallback.inv64, Bool.false_eq_true,
      ↓reduceIte] at floor
    unfold except64th at floor
    omega
  refine Lp.subscribed_run v t _ (fun W1 c2 _ inside =>
      Lp.RemovalOpensThen W1 c2 t x 0 0 (Lp.currency W1 t 0) (Lp.currency W1 t 1) recipient
        (fun rm _ => Lp.RemovalReturns W1 ctx.caller t x rm) inside)
    hcode hfork hcd (Lp.withdrawalUntil_length W t x recipient deadline) hstatic (by omega) hrec
    hposm ht hcw Rd F A Re installed lock returns (fun W1 h st2 P leg w => (ready W1 h st2 P leg w).posm) ?_ hfresh
    big (by omega)
  intro W1 notified st2 P leg w _ _ _ spawn2 c2 s2 G2 enter2 caller rec code cd static depth block lo hi fresh
  have warm2 : Posm.addr ∈ s2.accessedAddresses :=
    warm_at_child_entry (r := ⟨0, ctx, s⟩) P spawn2 enter2 hwarm
  have rd := ready W1 notified st2 P leg w
  have floor2 : Lp.withdrawGasFloor false g0 g1 0 ≤ G2 := hgas.trans lo
  obtain ⟨out2, run2, _, _, _, _, opens⟩ :=
    Lp.withdrawalUntil_negative_runReturns (ctx := c2) (s := s2) (G := G2) (W := W1)
      (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1) t x
      recipient deadline code (by rw [block]; exact hfork) (cd.trans rd.request.symm)
      (by rw [block]; exact hlive) hdl static (by rw [depth]; omega) rec rd.noRequest rd.locked
      rd.mgr rd.posm (by rw [caller]; exact rd.side) hx rd.part rd.quiet
      (by rw [caller]; exact rd.flag) fresh warm2 (by omega) (Lp.modifyWithin_max _ _ _ _)
      ((Lp.withdrawGasFloorAt_le_false g0 g1).trans floor2)
      (by rw [caller, depth, block]; exact rd.accounting G2)
  rw [caller] at opens
  exact ⟨out2, run2, opens⟩

/-- **The run of a subscribed position's withdrawal of amount zero** (P3, `x = 0`, which collects
the position's fees): as `Lp.subscribedWithdrawal_negative_run`, the removal returning as
`Lp.ZeroRemovalReturns` says in the world the unsubscription left. -/
theorem Lp.subscribedWithdrawal_zero_run {ctx : CallContext} {s : Frame.State} {G : Nat}
    {W : World} (v : PositionManager.GasUnsubscribe.Vals) (t : U256)
    (recipient : Address) (deadline : Nat) {g0 g1 d0 d1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.subscribedWithdrawal W t 0 recipient deadline)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false) (hdepth : 5 + max d0 d1 ≤ ctx.depthLeft)
    (hrec : ctx.recipient = Posm.addr) (hposm : W.state.getCode Posm.addr = Posm.code)
    (ht : v.t = t) (hcw : ctx.caller.toU256 = v.cw)
    (Rd : PositionManager.GasUnsubscribe.Reads W ctx v) (F : PositionManager.GasUnsubscribe.Facts v)
    (A : PositionManager.GasUnsubscribe.IsHolder v ∨ PositionManager.GasUnsubscribe.IsApproved v ∨
      PositionManager.GasUnsubscribe.IsOperator v)
    (Re : PositionManager.GasUnsubscribe.Reads1 (world1 W ctx v) ctx v)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (lock : (W.transientStorage.getD managerWord.toAddress .empty).get lockSlot = v.unl)
    (returns : ∀ a, SubscriberReturns a)
    (ready : ∀ W1, NotifyAfter (world2 W ctx v) ctx.recipient v.subWord.toAddress W1 →
      ∀ (st2 : Frame.State) (P : Frame.Run.Prefix ⟨0, ctx, s⟩ ⟨0x1be1, ctx, st2⟩),
      Lp.FirstLeg ctx s v st2 P → st2.world = W1 →
      Lp.RemovalReady W1 ctx.caller (ctx.depthLeft - 1) ctx.block t 0 recipient deadline
        (Lp.withdrawalUntil W t 0 recipient deadline)
        (fun site access => Lp.ZeroModifyContinuation W1 ctx.caller t site access g0 g1 d0 d1))
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    (hgas : Lp.withdrawGasFloor false g0 g1 0 ≤ except64th (G - 237600)) :
    ∃ out, ∃ run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished bundleResults out))),
      (∀ e, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit e)) → e = .ok (.finished bundleResults out)) ∧
      Lp.SubscribedCalls W ctx v t (Lp.withdrawalUntil W t 0 recipient deadline)
        (fun W1 removal inside =>
          (∃ gas meter sub trail, removal.result = .ok (.success [] gas meter out.world sub trail)) ∧
          Lp.RemovalOpensThen W1 removal.message.context t 0 0 0 (Lp.currency W1 t 0)
            (Lp.currency W1 t 1) recipient (fun rm _ => Lp.ZeroRemovalReturns W1 ctx.caller t rm)
            inside)
        (CallView.tried run) := by
  have big : 300000 ≤ G := by
    have floor := hgas
    simp only [Lp.withdrawGasFloor, PositionManager.GasCallback.inv64, Bool.false_eq_true,
      ↓reduceIte] at floor
    unfold except64th at floor
    omega
  refine Lp.subscribed_run v t _ (fun W1 c2 _ inside =>
      Lp.RemovalOpensThen W1 c2 t 0 0 0 (Lp.currency W1 t 0) (Lp.currency W1 t 1) recipient
        (fun rm _ => Lp.ZeroRemovalReturns W1 ctx.caller t rm) inside)
    hcode hfork hcd (Lp.withdrawalUntil_length W t 0 recipient deadline) hstatic (by omega) hrec
    hposm ht hcw Rd F A Re installed lock returns (fun W1 h st2 P leg w => (ready W1 h st2 P leg w).posm) ?_ hfresh
    big (by omega)
  intro W1 notified st2 P leg w _ _ _ spawn2 c2 s2 G2 enter2 caller rec code cd static depth block lo hi fresh
  have warm2 : Posm.addr ∈ s2.accessedAddresses :=
    warm_at_child_entry (r := ⟨0, ctx, s⟩) P spawn2 enter2 hwarm
  have rd := ready W1 notified st2 P leg w
  have floor2 : Lp.withdrawGasFloor false g0 g1 0 ≤ G2 := hgas.trans lo
  obtain ⟨out2, run2, _, _, _, _, opens⟩ :=
    Lp.withdrawalUntil_zero_runReturns (ctx := c2) (s := s2) (G := G2) (W := W1)
      (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1) t
      recipient deadline code (by rw [block]; exact hfork) (cd.trans rd.request.symm)
      (by rw [block]; exact hlive) hdl static (by rw [depth]; omega) rec rd.noRequest rd.locked
      rd.mgr rd.posm (by rw [caller]; exact rd.side) rd.quiet
      (by rw [caller]; exact rd.flag) fresh warm2 (by omega) (Lp.modifyWithin_max _ _ _ _)
      ((Lp.withdrawGasFloorAt_le_false g0 g1).trans floor2)
      (by rw [caller, depth, block]; exact rd.accounting G2)
  rw [caller] at opens
  exact ⟨out2, run2, opens⟩

end Blanc.V4
