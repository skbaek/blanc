import Blanc.Uniswap.V4.Proof.SwapEndpoint
import Blanc.Lift.UniswapV4.PoolManager.SwapAfterHook

/-!
# A swap frame's walk from its entry, located at a call or finish

From a finished public `swap` frame's entry, the deployed code reaches the pool's initialized-pool
check (`manager_swap_input`), calls `beforeSwap` or skips it (`outerSwap_toHookStep`,
`beforeSwap_skipped_call`, `beforeSwap_enabled_call`), runs `Pool.swap` on the world the hook left
(`swapAfterBeforeHook_return`), credits the protocol's share (`swapProtocol_record`), emits the swap
event and enters `Hooks.afterSwap` (`swapEvent_toAfter`). Its tail then either makes no call
(`swapTail_noCallback`) or calls `afterSwap` and posts after it returns: the latter is the
statement `SwapCallbackTail`, which the walk takes as a hypothesis.

`swap_walk_fromEntry` states the walk located at any call or finish `m` of the frame. The update's
facts are read at the swap event (`SwapUpdateAt`), over the preimages hashed up to `m`; the tail is
described from the event on (`SwapWalkTail`), with the event's world as the postings' start.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-! ## The callback tail, as a statement -/

/-- **A swap's tail when the `afterSwap` callback runs.** From the internal call to
`Hooks.afterSwap` on a finished frame, when the hook is not the caller and its address has the
`afterSwap` flag: the frame calls the hook (a quiet prefix to the call site, the call's world the
caller's, value zero, the `afterSwap` selector, the key's currencies as calldata words 1 and 2 and
the swap's delta as word 9), resumes on the world the hook settled, and then runs without a further
call to its `RETURN`, having posted the hook's delta and the caller's, whose halves add up to the
swap's. The callback worker's `swapTail_callback` concludes this. -/
def SwapCallbackTail : Prop :=
  ∀ (call : Frame.Run.Node) (ctx : CallContext) (M : Memory) (W : World)
    (d hookW keyPtr params delta off len before hookPtr r0 : U256) (rest : List U256) (out : Bytes)
    (sf : Frame.State),
    SFunc.RunSpine cert call (.callNext 156 t_078f_c7) none → call.start.context = ctx →
    call.start.state.stack = d :: hookW :: keyPtr :: params :: delta :: off :: len :: before ::
      Bytes.toU256 [0x07,0x8f] :: keyPtr :: Bytes.toU256 [0x07,0xa2] :: hookPtr :: Bytes.toU256 [32] :: r0 :: rest →
    call.start.state.memory.ByteEq M → call.start.state.world = W →
    call.exit = .ok (.finished out sf) → 64 ≤ keyPtr.toNat → keyPtr.toNat + 64 < 2 ^ 64 →
    hookW.and mask160W ≠ ctx.caller.toU256 → hookW.and 64 ≠ 0 →
    ∃ site sp resumed first last hookDelta callerDelta,
      QuietPrefix call site ∧ site.start.state.world = W ∧ nodeSpawn site = some sp ∧
      sp.child.message.context.value = 0 ∧
      calldataSelector sp.child.message.context.calldata = selAfterSwap ∧
      Blanc.Chain.calldataWord sp.child.message.context.calldata 1 = (mask160W.and (M.wordAt keyPtr.toNat)).toNat ∧
      Blanc.Chain.calldataWord sp.child.message.context.calldata 2 =
        (mask160W.and (M.wordAt (keyPtr.toNat + 32))).toNat ∧
      Blanc.Chain.calldataWord sp.child.message.context.calldata 9 = delta.toNat ∧
      site.parentNext = some resumed ∧
      (∃ reply g meter sub trail, sp.result = .ok (.success reply g meter resumed.start.state.world sub trail)) ∧
      QuietPrefix resumed first ∧ QuietPrefix first last ∧
      SFunc.RunSpine cert last (.last .return_) none ∧
      (∀ i : Fin 2, balanceDeltaPart hookDelta.toNat i + balanceDeltaPart callerDelta.toNat i =
        balanceDeltaPart delta.toNat i) ∧
      SwapPosted ctx first last resumed.start.state.world (M.wordAt hookPtr.toNat).toAddress
        (M.wordAt keyPtr.toNat) (M.wordAt (keyPtr.toNat + 32)) hookDelta callerDelta

/-! ## What the walk delivers -/

/-- **The update's facts at the swap event**, over the preimage list `T`: the model's swap on the
update world `W`, its listed reads, the event world's pool view agreeing with the result, the words
outside the swap's records kept, the pool's two fee fields kept, the currency paid in (`cur`, the
side the direction selects) accruing at most the protocol's share, and the manager's transient
storage of `W`. These are `swap_update_segment_effect`'s premises at the world the tail starts
from. -/
structure SwapUpdateAt (T : List Bytes) (key : PoolKey) (W Wev : World) (q : Blanc.CL.SwapParams)
    (res : Blanc.CL.SwapResult) (cur : Address) : Prop where
  swapped : Blanc.CL.swap (poolView W key) q = .ok res
  lo : -2 ^ 255 ≤ q.amountSpecified
  hi : q.amountSpecified < 2 ^ 255
  reads : SwapCoreListed T key (poolView W key) q
  agrees : ViewAgreesOn T key (poolView Wev key) res.view
  kept : SwapKept T key cur W Wev
  protocol : Blanc.V4.protocolFee Wev key = Blanc.V4.protocolFee W key
  lp : Blanc.V4.lpFee Wev key = Blanc.V4.lpFee W key
  input : cur = if q.zeroForOne then key.currency0 else key.currency1
  accrued : feesPre cur ∈ T → protocolFeesAccrued Wev cur ≤ protocolFeesAccrued W cur + res.amountToProtocol
  transient : Wev.transientStorage = W.transientStorage

/-- **A swap's tail from its event**, posting the halves of `delta`. Either no callback runs: a quiet
prefix leads from the event to the `RETURN` node `last`, posting from the event's world. Or the
`afterSwap` callback runs: a quiet prefix leads to its call site `site`, whose world is the
event's; the call carries value zero, the `afterSwap` selector, the key's currencies and `delta`;
the frame resumes on the world the hook settled and runs quietly to `last`, posting from there.
Either way the hook's and the caller's deltas add up to `delta` half by half and are posted in the
key's currencies. -/
def SwapWalkTail (ctx : CallContext) (key : PoolKey) (event : Frame.Run.Node) (delta : U256) : Prop :=
  (∃ first last hookDelta callerDelta hook c0 c1,
      QuietPrefix event first ∧ QuietPrefix first last ∧ SFunc.RunSpine cert last (.last .return_) none ∧
      (∀ i : Fin 2, balanceDeltaPart hookDelta.toNat i + balanceDeltaPart callerDelta.toNat i =
        balanceDeltaPart delta.toNat i) ∧
      SwapPosted ctx first last event.start.state.world hook c0 c1 hookDelta callerDelta ∧
      c0.toAddress = key.currency0 ∧ c1.toAddress = key.currency1) ∨
    (∃ site sp resumed first last hookDelta callerDelta hook c0 c1,
      QuietPrefix event site ∧ site.start.state.world = event.start.state.world ∧ nodeSpawn site = some sp ∧
      sp.child.message.context.value = 0 ∧
      calldataSelector sp.child.message.context.calldata = selAfterSwap ∧
      wordAddr (Blanc.Chain.calldataWord sp.child.message.context.calldata 1) = key.currency0 ∧
      wordAddr (Blanc.Chain.calldataWord sp.child.message.context.calldata 2) = key.currency1 ∧
      Blanc.Chain.calldataWord sp.child.message.context.calldata 9 = delta.toNat ∧
      site.parentNext = some resumed ∧
      (∃ reply g meter sub trail, sp.result = .ok (.success reply g meter resumed.start.state.world sub trail)) ∧
      QuietPrefix resumed first ∧ QuietPrefix first last ∧ SFunc.RunSpine cert last (.last .return_) none ∧
      (∀ i : Fin 2, balanceDeltaPart hookDelta.toNat i + balanceDeltaPart callerDelta.toNat i =
        balanceDeltaPart delta.toNat i) ∧
      SwapPosted ctx first last resumed.start.state.world hook c0 c1 hookDelta callerDelta ∧
      c0.toAddress = key.currency0 ∧ c1.toAddress = key.currency1)

/-- **The update and the tail, from a resumption `r`** on the update world `W`, located at `m`:
the swap event lies on `r`'s spine with `m` after it, the update's facts hold at the event over `T`,
and the tail posts the halves of the swap's packed delta. -/
def SwapUpdateTail (T : List Bytes) (F r : Frame.Run.Node) (W : World) (m : Frame.Run.Node) : Prop :=
  ∃ event q res cur, event ∈ Frame.Run.spine r.run ∧ m ∈ Frame.Run.spine event.run ∧
    SwapUpdateAt T (frameKey F) W event.start.state.world q res cur ∧
    SwapWalkTail F.start.context (frameKey F) event (swapDeltaWord res.delta)

/-- **The `beforeSwap` call of a frame**: reached from the entry with no call or finish before it,
on the entry's world, with value zero and the `beforeSwap` selector; the frame resumes at
`resumed` on the world the hook settled. -/
def BeforeSwapSite (F site : Frame.Run.Node) (sp : Spawn) (resumed : Frame.Run.Node) : Prop :=
  QuietPrefix F site ∧ site.start.state.world = F.start.state.world ∧ nodeSpawn site = some sp ∧
    sp.child.message.context.value = 0 ∧
    calldataSelector sp.child.message.context.calldata = selBeforeSwap ∧ site.parentNext = some resumed ∧
    ∃ reply g meter sub trail, sp.result = .ok (.success reply g meter resumed.start.state.world sub trail)

/-! ## From the return of `beforeSwap` to the end -/

private theorem key_currency_word {cd : Bytes} {M : Memory} (key : SwapInputKey cd M) :
    (M.wordAt 0xa0).toAddress = (calldataKey cd 0).currency0 ∧
      (M.wordAt 0xc0).toAddress = (calldataKey cd 0).currency1 := by
  have c0 := calldataWord_eq cd 0
  have c1 := calldataWord_eq cd 1
  refine ⟨?_, ?_⟩
  · rw [key.currency0]
    change _ = wordAddr (Blanc.Chain.calldataWord cd 0)
    rw [← c0, wordAddr_eq_toAddress]
  · rw [key.currency1]
    change _ = wordAddr (Blanc.Chain.calldataWord cd 1)
    rw [← c1, wordAddr_eq_toAddress]

/-- **From the manager's return from `beforeSwap` to the frame's end**, located at `m`: on the
world `W` the return resumes on, `Pool.swap`, the protocol credit and the swap event give the
update's facts at the event (over the preimages hashed up to `m`), and the tail from there posts the
halves of the swap's delta, through the `afterSwap` callback when it runs (`callback`). -/
theorem swap_fromReturn {F r fin m : Frame.Run.Node} {S : List Bytes} {M : Memory} {W : World}
    {fee w1 amount off len pid : U256}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (sel : calldataSelector F.start.context.calldata = selSwap) (callback : SwapCallbackTail)
    (inside : r ∈ Frame.Run.spine F.run) (atFin : Frame.Run.spine fin.run <:+ Frame.Run.spine r.run)
    (later : m ∈ Frame.Run.spine fin.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (hs : SFunc.RunSpine cert fin t_064e_c236 none) (hc : fin.start.context = F.start.context)
    (hst : fin.start.state.stack = fee :: w1 :: amount :: off :: len :: liftBase (frameKey F) ::
      Nat.toU256 0x180 :: Nat.toU256 0xa0 :: pid :: Nat.toU256 0x120 :: Nat.toU256 0x140 :: [Nat.toU256 0xf3cd914c])
    (hm : fin.start.state.memory.ByteEq M) (hw : fin.start.state.world = W)
    (words : SwapInputKey F.start.context.calldata M) (lo : 0x1a0 ≤ (M.wordAt 64).toNat)
    (spacing : Blanc.CL.wrapI 24 (U256.signextend 2 (M.wordAt 0x100)).toNat = (frameKey F).tickSpacing)
    (sane : ViewSane (poolView W (frameKey F))) (apart : PreApart (S ++ segPreN F m ++ constantPres)) :
    SwapUpdateTail (S ++ segPreN F m) F r W m := by
  have recipient : F.start.context.recipient = manager := eq_of_beq frame.runsAs
  have ahead : m ∈ Frame.Run.spine F.run := mem_spine_trans inside (atFin.subset later)
  have base : poolPre (frameKey F) ∈ S ++ segPreN F m :=
    List.mem_append_right _ (managerFrame_swapPool_hashed frame finished sel ahead bound)
  obtain ⟨mid, a, res, input, run, midCtx, stack, _, _, heap, midHere, afterMid, swapEq, view, _, core, listed,
    feeWord, protocol, currency, record, share, inputCur, fit, low⟩ :=
    swapAfterBeforeHook_return (n := r) frame finished sel inside hs hc hst hm hw recipient (by omega) spacing
      sane apart atFin later bound
  have midF : mid ∈ Frame.Run.spine F.run := mem_spine_trans inside midHere
  have curEq : currency = (if M.wordAt 0x140 ≠ 0 then M.wordAt 0xa0 else M.wordAt (0xa0 + 32)).and mask160W :=
    inputCur (by decide) (by rw [show (Nat.toU256 160).toNat = 160 from rfl]; omega) (by decide)
      (by rw [show (Nat.toU256 320).toNat = 320 from rfl]; omega)
  subst record
  obtain ⟨out, sf, exitF⟩ := rawFinished_form finished
  refine swapProtocol_record (F := mid) (m := m) (G := SwapUpdateTail (S ++ segPreN F m) F r W m) run midCtx stack
    (Memory.ByteEq.refl _) rfl ?_ List.suffix_rfl afterMid bound
  intro event x y N runE cx st mem kept credit hash pos laterE _
  have eventMid : event ∈ Frame.Run.spine mid.run := pos.subset (spine_self_mem event)
  have hashed : protocol ≠ 0 → feesPre currency.toAddress ∈ S ++ segPreN F m := fun nz =>
    List.mem_append_right _ (segPreN_subset midF afterMid (hash nz))
  have currencyAddr : currency.toAddress = (if M.wordAt 320 ≠ 0 then M.wordAt 160 else M.wordAt (160 + 32)).toAddress := by
    rw [curEq]
    exact (congrArg U256.toAddress (mask160_and_toAddress_toU256 _)).trans (toAddress_toU256 _)
  have fees := swapUpdate_fees apart base core credit recipient hashed (fun _ => rfl)
  have upd : SwapUpdateAt (S ++ segPreN F m) (frameKey F) W event.start.state.world _ res currency.toAddress :=
    { swapped := swapEq
      lo := U256.le_toInt amount
      hi := U256.toInt_lt amount
      reads := listed
      agrees := viewAgrees_of_mask_eq base (swapCredit_view credit recipient apart base hashed) view
      kept := swapUpdate_kept base core credit recipient hashed (fun _ => rfl)
      protocol := fees.1
      lp := fees.2
      input := by
        rw [currencyAddr]
        change _ = if decide (M.wordAt 320 ≠ 0) = true then _ else _
        by_cases h : M.wordAt 320 = 0
        · simp only [h, ne_eq, not_true_eq_false, ite_false, decide_false, Bool.false_eq_true]
          exact (key_currency_word words).2
        · simp only [h, ne_eq, not_false_eq_true, ite_true, decide_true]
          exact (key_currency_word words).1
      accrued := fun seen => share ▸ swapUpdate_accrued apart base core credit recipient seen (fun _ => rfl)
      transient := credit.frame.transient.trans core.transient }
  have big : (M.wordAt 64 + Nat.toU256 160).toNat = (M.wordAt 64).toNat + 160 :=
    U256.toNat_add_toU256_of_lt (by omega)
  obtain ⟨freeMid, _⟩ := heap.callerWords (by omega)
  have freeN : N.wordAt 64 = mid.start.state.memory.wordAt 64 :=
    Memory.wordAt_eq_of_agreeOn fun j lo _ => kept j lo
  have freeRange : (M.wordAt 64).toNat + 256 ≤ (mid.start.state.memory.wordAt 64).toNat ∧
      (mid.start.state.memory.wordAt 64).toNat < 2 ^ 65 := by
    have n96 : (Nat.toU256 96).toNat = 96 := rfl
    have n256 : (Bytes.toU256 [1,0]).toNat = 256 := by decide
    rcases freeMid with e | e <;> rw [e] <;> simp only [Blanc.Lift.WordBits.toNat_add_lt, big, n96, n256] <;> omega
  let goal := SwapWalkTail F.start.context (frameKey F) event (swapDeltaWord res.delta)
  let : SpineStep (fun _ _ => goal) := ⟨fun _ _ _ _ h => h⟩
  have tail : goal := by
    refine swapEvent_toAfter (R := WithQuietPrefix event (fun _ _ => goal)) runE cx st mem rfl freeN
      (by omega) ?_ (.refl event)
    intro call N2 runC cx2 st2 mem2 world2 agree2 pre
    have callF : call ∈ Frame.Run.spine F.run :=
      mem_spine_trans midF (mem_spine_trans eventMid (pre.suffix.subset (spine_self_mem call)))
    obtain ⟨_, exitEq, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F call).mpr callF
    have exitC : call.exit = .ok (.finished out sf) := exitEq ▸ exitF
    have word (i : Nat) (wlo : 96 ≤ i) (whi : i + 32 ≤ 0x1a0) : N2.wordAt i = M.wordAt i := by
      refine (Memory.wordAt_eq_of_agreeOn (agree2.mono (Nat.zero_le _) (by omega))).trans ?_
      refine (Memory.wordAt_eq_of_agreeOn fun j lo' _ => kept j (by omega)).trans ?_
      exact low i wlo (by omega)
    have c0eq : (N2.wordAt (Nat.toU256 160).toNat).toAddress = (frameKey F).currency0 := by
      rw [show (Nat.toU256 160).toNat = 160 from rfl, word 160 (by decide) (by decide)]
      exact (key_currency_word words).1
    have c1eq : (N2.wordAt ((Nat.toU256 160).toNat + 32)).toAddress = (frameKey F).currency1 := by
      rw [show (Nat.toU256 160).toNat + 32 = 192 from rfl, word 192 (by decide) (by decide)]
      exact (key_currency_word words).2
    by_cases skip : ((N2.wordAt (Nat.toU256 288).toNat).and mask160W).and mask160W = F.start.context.caller.toU256 ∨
        ((N2.wordAt (Nat.toU256 288).toNat).and mask160W).and 64 = 0
    · obtain ⟨first, last, hD, cD, q1, q2, halt, sum, posted⟩ :=
        swapTail_noCallback runC cx2 st2 mem2 world2 exitC (by decide : 64 ≤ (Nat.toU256 160).toNat)
          (by decide : (Nat.toU256 160).toNat + 64 < 2 ^ 64) skip
      exact Or.inl ⟨first, last, hD, cD, _, _, _, pre.trans q1, q2, halt, sum, posted, c0eq, c1eq⟩
    · obtain ⟨site, sp, resumed, first, last, hD, cD, q0, siteW, spawn, val, selA, w1, w2, w9, next, result,
        q1, q2, halt, sum, posted⟩ := callback call _ N2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ runC cx2 st2 mem2 world2 exitC
          (by decide : 64 ≤ (Nat.toU256 160).toNat) (by decide : (Nat.toU256 160).toNat + 64 < 2 ^ 64)
          (not_or.mp skip).1 (not_or.mp skip).2
      have masked (z : U256) : wordAddr (mask160W.and z).toNat = z.toAddress := by
        rw [wordAddr_eq_toAddress, show mask160W.and z = z.and mask160W from Blanc.Lift.WordBits.U256.and_comm _ _]
        exact (congrArg U256.toAddress (mask160_and_toAddress_toU256 _)).trans (toAddress_toU256 _)
      exact Or.inr ⟨site, sp, resumed, first, last, hD, cD, _, _, _, pre.trans q0, siteW, spawn, val, selA,
        by rw [w1, masked]; exact c0eq, by rw [w2, masked]; exact c1eq, w9, next, result, q1, q2, halt, sum,
        posted, c0eq, c1eq⟩
  exact ⟨event, _, res, currency.toAddress, mem_spine_trans midHere eventMid, laterE, upd, tail⟩

/-! ## From the entry -/

/-- **A finished public swap's walk from its entry, located at a call or finish `m`.** Either
`beforeSwap` is skipped (the hook is the caller, or its address lacks the flag) and, when the
entry's stored pool view is sane, the update and the tail run from the entry on the entry's world;
or `beforeSwap` is called at `site` (`BeforeSwapSite`), `m` is that call or lies after the
resumption, and then, when the pool view the hook left is sane, the update and the tail run from
the resumption on the world the hook settled. The update's facts are over the preimages hashed up to
`m`, whose separation is the one premise on hashes; `callback` is the `afterSwap` tail. -/
theorem swap_walk_fromEntry {F m : Frame.Run.Node} {S : List Bytes}
    (frame : ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : calldataSelector F.start.context.calldata = selSwap) (callback : SwapCallbackTail)
    (ahead : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (apart : PreApart (S ++ segPreN F m ++ constantPres)) :
    ((frameKey F).hooks.toU256.and mask160W = F.start.context.caller.toU256 ∨
        (frameKey F).hooks.toU256.and 128 = 0) ∧
      (ViewSane (poolView F.start.state.world (frameKey F)) →
        SwapUpdateTail (S ++ segPreN F m) F F F.start.state.world m) ∨
    (frameKey F).hooks.toU256.and mask160W ≠ F.start.context.caller.toU256 ∧
      (frameKey F).hooks.toU256.and 128 ≠ 0 ∧
      ∃ site sp resumed, BeforeSwapSite F site sp resumed ∧ m ∈ Frame.Run.spine site.run ∧
        (m ≠ site → m ∈ Frame.Run.spine resumed.run ∧
          (ViewSane (poolView resumed.start.state.world (frameKey F)) →
            SwapUpdateTail (S ++ segPreN F m) F resumed resumed.start.state.world m)) := by
  obtain ⟨nd, len, off, run, cx, st, words, small, world0, _, pre⟩ := manager_swap_input frame finish sized sel ahead bound
  obtain ⟨hook, feeIn, spacing⟩ := words.modelFields
  by_cases skipB : (frameKey F).hooks.toU256.and mask160W = F.start.context.caller.toU256 ∨
      (frameKey F).hooks.toU256.and 128 = 0
  · refine Or.inl ⟨skipB, fun sane => ?_⟩
    have offHook : let h := mask160W.and (nd.start.state.memory.wordAt 0x120)
        h.and mask160W = F.start.context.caller.toU256 ∨ h.and 128 = 0 := by
      change mask160W.and _ = _ at hook
      dsimp only
      rw [hook]
      exact skipB
    refine outerSwap_toHookStep (R := BeforeBoundary F m _) run cx st (Memory.ByteEq.refl _) world0 ?_
      pre.suffix (pre.boundary ahead bound) bound
    intro call run cx st mem world pos later boundary
    refine beforeSwap_skipped_call (F := F) (m := m) run cx st mem world offHook ?_ pos later boundary
    intro fin cont finCtx finStack finMem finWorld atFin afterFin _
    exact swap_fromReturn frame finish sel callback (spine_self_mem F) atFin afterFin bound cont finCtx finStack
      finMem finWorld words.toSwapInputKey (by rw [words.free]; decide) spacing sane apart
  · obtain ⟨other, enabled⟩ := not_or.mp skipB
    refine Or.inr ⟨other, enabled, ?_⟩
    refine outerSwap_toHookStep (R := WithQuietPrefix F (BeforeBoundary F m _)) run cx st (Memory.ByteEq.refl _)
      world0 ?_ pre pre.suffix (pre.boundary ahead bound) bound
    intro hsite call ctx stack mem world walked atSite later bnd
    change hsite.start.state.stack = _ :: mask160W.and (nd.start.state.memory.wordAt 0x120) :: _ at stack
    have hook' : mask160W.and (nd.start.state.memory.wordAt 0x120) = (frameKey F).hooks.toU256 := hook
    rw [hook'] at stack
    have member : hsite ∈ Frame.Run.spine F.run :=
      atSite.subset (List.mem_of_getElem? (Blanc.Chain.spine_zero hsite.run))
    obtain ⟨_, exitEq, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F hsite).mpr member
    obtain ⟨fin, cont, finCtx, observation⟩ := beforeSwap_enabled_call (origin := F) (F := F) (m := m) call ctx
      stack mem world (exitEq ▸ finish) other enabled frame.noStateGas words.free small feeIn words.amount walked
      atSite later bnd
    obtain ⟨site, sp, out, fee, delta, adj, preS, spawn, _, _, _, value, selB, ⟨resumed, next, rworld, post⟩,
      result, _, _, _, finSt, kept, freeFin, siteWorld⟩ := observation
    have siteF : site ∈ Frame.Run.spine F.run := preS.suffix.subset (spine_self_mem site)
    have resumedF : resumed ∈ Frame.Run.spine F.run := mem_spine_trans siteF (by
      rw [spine_of_parentNext_some next]
      exact List.mem_cons_of_mem _ (spine_self_mem resumed))
    refine ⟨site, sp, resumed, ⟨preS, siteWorld, spawn, value, selB, next, ?_⟩,
      preS.boundary ahead bound, fun ne => ?_⟩
    · obtain ⟨g, meter, sub, trail, eq⟩ := result
      exact ⟨out, g, meter, sub, trail, rworld ▸ eq⟩
    have mR : m ∈ Frame.Run.spine resumed.run := by
      have atS := preS.boundary ahead bound
      rw [spine_of_parentNext_some next, List.mem_cons] at atS
      exact atS.resolve_left ne
    refine ⟨mR, fun sane => ?_⟩
    have word (i : Nat) (lo : 0x80 ≤ i) (hi : i + 32 ≤ 0x1a0) :
        fin.start.state.memory.wordAt i = nd.start.state.memory.wordAt i :=
      Memory.wordAt_eq_of_agreeOn (kept.mono lo hi)
    exact swap_fromReturn frame finish sel callback resumedF post.suffix (post.boundary mR bound) bound cont finCtx
      finSt (Memory.ByteEq.refl _) rworld.symm (words.toSwapInputKey.of_agreeOn (kept.mono (by decide) (by decide)))
      (by omega) (by rw [word 0x100 (by decide) (by decide)]; exact spacing) sane apart

end Blanc.V4.Proof
