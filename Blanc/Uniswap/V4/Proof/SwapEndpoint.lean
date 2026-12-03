import Blanc.Lift.UniswapV4.PoolManager.SwapAfterPacket
import Blanc.Lift.UniswapV4.PoolManager.SwapInputPool
import Blanc.Lift.UniswapV4.PoolManager.SwapTailStorage
import Blanc.Lift.UniswapV4.PoolManager.SwapHookUpdate
import Blanc.Uniswap.V4.Proof.SegmentCollectProtocolFees
import Blanc.Uniswap.V4.Proof.SwapFrame

/-! # Agreement of the actual swap update endpoint with the internal pool result -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- The hashes a segment from a later node sees are among those seen from the frame's entry. -/
theorem segPreN_subset {F n m : Frame.Run.Node} (hn : n ∈ Frame.Run.spine F.run)
    (hm : m ∈ Frame.Run.spine n.run) : segPreN n m ⊆ segPreN F m := by
  obtain ⟨pre, eq⟩ := Keys.spine_split_of_mem hn
  obtain ⟨tail, eqM⟩ := Keys.spine_split_of_mem hm
  have le : (Frame.Run.spine m.run).length ≤ (Frame.Run.spine n.run).length := by
    rw [eqM, List.length_append]; omega
  unfold segPreN segNodes
  rw [eq, List.length_append, show pre.length + (Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1 =
    pre.length + ((Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1) by omega,
    List.take_length_add_append, List.filterMap_append]
  exact List.subset_append_right _ _

/-- A later segment end only adds hashed preimages to those seen up to an earlier node. -/
theorem segPreN_subset_end {F b m : Frame.Run.Node} (hm : m ∈ Frame.Run.spine b.run) :
    segPreN F b ⊆ segPreN F m := by
  obtain ⟨tail, eq⟩ := Keys.spine_split_of_mem hm
  have le : (Frame.Run.spine m.run).length ≤ (Frame.Run.spine b.run).length := by
    rw [eq, List.length_append]; omega
  unfold segPreN segNodes
  exact List.filterMap_subset _ (List.take_subset_take_left _ (by omega))

/-- Any call or finish of a frame lies at or after the frame's first one, and every node
before that first one is neither. -/
theorem firstBoundary_split {F m : Frame.Run.Node} (ahead : m ∈ Frame.Run.spine F.run)
    (bound : (IsCallNode m || IsFinishNode m) = true) :
    ∃ b before after, Frame.Run.spine F.run = before ++ b :: after ∧
      (IsCallNode b || IsFinishNode b) = true ∧
      (∀ x ∈ before, (IsCallNode x || IsFinishNode x) = false) ∧ m ∈ Frame.Run.spine b.run := by
  obtain ⟨b, found⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr ⟨m, ahead, bound⟩ :
      ((Frame.Run.spine F.run).find? fun x => IsCallNode x || IsFinishNode x).isSome = true)
  obtain ⟨isB, before, after, split, quiet⟩ := List.find?_eq_some_iff_append.mp found
  have quiet' (x : Frame.Run.Node) (hx : x ∈ before) : (IsCallNode x || IsFinishNode x) = false :=
    (Bool.not_eq_true' _).mp (quiet x hx)
  refine ⟨b, before, after, split, isB, quiet', ?_⟩
  have atB : (Frame.Run.spine F.run)[before.length]? = some b := by
    rw [split, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  rw [spine_drop F.run _ b atB, split, List.drop_left]
  rw [split] at ahead
  rcases List.mem_append.mp ahead with early | late
  · exact Bool.noConfusion ((quiet' m early).symm.trans bound)
  · exact late

/-- A node located before the frame's first call or finish is reached by a quiet prefix. -/
theorem quietPrefix_of_firstBoundary {F e b : Frame.Run.Node} {before after : List Frame.Run.Node}
    (split : Frame.Run.spine F.run = before ++ b :: after)
    (quiet : ∀ x ∈ before, (IsCallNode x || IsFinishNode x) = false)
    (loc : Frame.Run.spine e.run <:+ Frame.Run.spine F.run) (ahead : b ∈ Frame.Run.spine e.run) :
    QuietPrefix F e := by
  obtain ⟨p, eq⟩ := loc
  obtain ⟨l, r, here⟩ := List.append_of_mem ahead
  have i1 : (Frame.Run.spine F.run)[before.length]? = some b := by
    rw [split, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have whole : (p ++ l) ++ b :: r = before ++ b :: after := by
    rw [List.append_assoc, ← here, eq, split]
  have i2 : (Frame.Run.spine F.run)[(p ++ l).length]? = some b := by
    rw [split, ← whole, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have same := (List.append_inj whole (spine_index_unique F.run i2 i1)).1
  refine ⟨p, eq, fun x hx => quiet x ?_⟩
  rw [← same]
  exact List.mem_append_left _ hx

/-- The protocol credit keeps a listed pool's masked view. -/
theorem swapCredit_view {S seg : List Bytes} {ctx : CallContext} {currency amount : U256}
    {w w' : World} {key : V4.PoolKey} (credit : SwapProtocolCredit ctx currency amount w w')
    (recipient : ctx.recipient = manager) (apart : PreApart (S ++ seg ++ constantPres))
    (base : poolPre key ∈ S ++ seg) (hashed : amount ≠ 0 → feesPre currency.toAddress ∈ S ++ seg) :
    viewOn (S ++ seg) w' key = viewOn (S ++ seg) w key := by
  by_cases zero : amount = 0
  · rw [credit.unchanged zero]
  · refine collectFees_viewOn_eq apart (hashed zero) ?_ base
    intro k lt ne
    have kept := credit.frame.storage k.toU256 (by
      intro hit
      have eq := congrArg U256.toNat (List.mem_singleton.mp hit)
      rw [U256.toNat_toU256_of_lt lt, feesSlot_eq] at eq
      exact ne eq)
    rw [recipient] at kept
    exact congrArg U256.toNat kept

/-- Agreement with a view carries across worlds with the same masked view of the pool. -/
theorem viewAgrees_of_mask_eq {S : List Bytes} {w w' : World} {key : V4.PoolKey}
    {v : Blanc.CL.PoolView} (base : poolPre key ∈ S) (eq : viewOn S w' key = viewOn S w key)
    (prior : ViewAgreesOn S key (poolView w key) v) : ViewAgreesOn S key (poolView w' key) v := by
  have records (t : Int) (seen : tickPre key t ∈ S) : tickInfo w' key t = tickInfo w key t := by
    have te := congrArg (fun v : Blanc.CL.PoolView => v.ticks t) eq
    change (viewOn S w' key).ticks t = (viewOn S w key).ticks t at te
    rwa [viewOn_ticks seen, viewOn_ticks seen] at te
  simp only [viewOn, base, ↓reduceIte, Blanc.CL.PoolView.mk.injEq] at eq
  obtain ⟨price, tick, _, _, liq, g0, g1, _, _, _⟩ := eq
  simp only [ViewAgreesOn, poolView] at prior ⊢
  obtain ⟨p, t, l, f0, f1, ts⟩ := prior
  exact ⟨price.trans p, tick.trans t, liq.trans l, g0.trans f0, g1.trans f1,
    fun i bound seen => (records i seen).trans (ts i bound seen)⟩

/-- The actual caller return either skips or posts its protocol share, then reaches the
specified segment boundary with the model's pool view on every required word and tick. -/
theorem swapReturn_viewAtEnd {F n mid m : Frame.Run.Node} {S : List Bytes} {a : SwapCallerResult}
    {ctx : CallContext} {key : V4.PoolKey} {v : Blanc.CL.PoolView}
    (hs : SFunc.RunSpine cert mid t_06db_c236 none) (hc : mid.start.context = ctx)
    (stack : mid.start.state.stack = a.stack) (recipient : ctx.recipient = manager)
    (nInFrame : n ∈ Frame.Run.spine F.run) (start : mid ∈ Frame.Run.spine n.run)
    (seg : SegEndN n m) (ahead : m ∈ Frame.Run.spine mid.run)
    (apart : PreApart (S ++ segPreN F m ++ constantPres)) (base : poolPre key ∈ S ++ segPreN F m)
    (view : ViewAgreesOn (S ++ segPreN F m) key (poolView mid.start.state.world key) v) :
    ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) v := by
  obtain ⟨pre, eq⟩ := Keys.spine_split_of_mem start
  refine swapProtocol_record (F := n) (m := m) hs hc stack (Memory.ByteEq.refl _) rfl ?_
    ⟨pre, eq.symm⟩ ahead seg.2.1
  intro event _ _ _ run _ _ _ _ credit hash pos later _
  have atEvent := pos.subset (spine_self_mem event)
  have equal := swapCredit_view credit recipient apart base (fun nz =>
    List.mem_append_right _ (segPreN_subset nInFrame seg.1 (hash nz)))
  change ViewAgreesOn _ _ (poolView m.start.state.world key) _
  rw [swapTail_poolView seg atEvent later run]
  exact viewAgrees_of_mask_eq base equal view

/-- **The update's stored words at the segment's end.** From the internal swap's write frame at
the caller's return, through the protocol credit and the storage-quiet tail: every manager word
outside the swap's records is kept from the swap's world to the segment's end, the pool keeps its
two fee fields, the accrued fees of the currency paid in rise by at most the returned share, and
the manager's transient storage at the swap event is the swap's. -/
theorem swapReturn_storedAtEnd {F n mid m : Frame.Run.Node} {S : List Bytes} {a : SwapCallerResult}
    {ctx : CallContext} {key : V4.PoolKey} {q : Blanc.CL.SwapParams} {W : World}
    (hs : SFunc.RunSpine cert mid t_06db_c236 none) (hc : mid.start.context = ctx)
    (stack : mid.start.state.stack = a.stack) (recipient : ctx.recipient = manager)
    (nInFrame : n ∈ Frame.Run.spine F.run) (start : mid ∈ Frame.Run.spine n.run)
    (seg : SegEndN n m) (ahead : m ∈ Frame.Run.spine mid.run)
    (apart : PreApart (S ++ segPreN F m ++ constantPres)) (base : poolPre key ∈ S ++ segPreN F m)
    (frame : SwapCoreFrame (S ++ segPreN F m) key q W mid.start.state.world) :
    SwapKept (S ++ segPreN F m) key a.currency.toAddress W (nodeWorldN m) ∧
      (protocolFee (nodeWorldN m) key = protocolFee W key ∧ lpFee (nodeWorldN m) key = lpFee W key) ∧
      (feesPre a.currency.toAddress ∈ S ++ segPreN F m →
        protocolFeesAccrued (nodeWorldN m) a.currency.toAddress ≤
          protocolFeesAccrued W a.currency.toAddress + a.protocol.toNat) ∧
      ∃ event, event ∈ Frame.Run.spine n.run ∧ m ∈ Frame.Run.spine event.run ∧
        SFunc.RunSpine cert event t_06e6_c7 none ∧
        event.start.state.world.transientStorage = W.transientStorage := by
  obtain ⟨pre, eq⟩ := Keys.spine_split_of_mem start
  refine swapProtocol_record (F := n) (m := m) hs hc stack (Memory.ByteEq.refl _) rfl ?_
    ⟨pre, eq.symm⟩ ahead seg.2.1
  intro event _ _ _ run _ _ _ _ credit hash pos later _
  have atEvent := pos.subset (spine_self_mem event)
  have hashed : a.protocol ≠ 0 → feesPre a.currency.toAddress ∈ S ++ segPreN F m := fun nz =>
    List.mem_append_right _ (segPreN_subset nInFrame seg.1 (hash nz))
  have tail (k : Nat) : sload manager (nodeWorldN m) k = sload manager event.start.state.world k :=
    congrArg U256.toNat (swapTail_sload seg atEvent later run manager (Nat.toU256 k))
  exact ⟨swapUpdate_kept base frame credit recipient hashed tail,
    swapUpdate_fees apart base frame credit recipient hashed tail,
    fun listed => swapUpdate_accrued apart base frame credit recipient listed tail,
    event, atEvent, later, run, credit.frame.transient.trans frame.transient⟩

/-- The input currency the caller keeps on its stack is the key word the direction selects, when
the key and the direction word lie between the scratch space and the parameter record. -/
private theorem outerInputCurrency_caller {M : Memory} {ptr amount spacing dir limit fee keyPtr original : U256}
    (fit : ptr.toNat + 160 < 2^64) (keyLo : 96 ≤ keyPtr.toNat) (keyHi : keyPtr.toNat + 64 ≤ ptr.toNat)
    (origLo : 96 ≤ original.toNat) (origHi : original.toNat + 32 ≤ ptr.toNat) (free : U256) :
    outerInputCurrency (outerSwapMemory (M.write 64 free.toBytes) ptr amount spacing dir limit fee) keyPtr original =
      (if M.wordAt original.toNat ≠ 0 then M.wordAt keyPtr.toNat else M.wordAt (keyPtr.toNat + 32)).and mask160W := by
  obtain ⟨_, _, lower⟩ := outerSwapMemory_reads (M := M.write 64 free.toBytes) (amount := amount)
    (spacing := spacing) (dir := dir) (limit := limit) (fee := fee) fit
  have read (j : Nat) (lo : 96 ≤ j) (hi : j + 32 ≤ ptr.toNat) :
      (outerSwapMemory (M.write 64 free.toBytes) ptr amount spacing dir limit fee).wordAt j = M.wordAt j :=
    (lower j hi).trans (wordAt_write_ne M free (Or.inl lo))
  unfold outerInputCurrency
  rw [read _ origLo origHi, addrB (n := 32) (by decide) (by omega), read _ keyLo (by omega), read _ (by omega) (by omega)]

/-- From the manager's return from beforeSwap to its resumption after Pool.swap: the
caller's stack, the allocation record, and the model result on the returned world, with the
swap's write frame and its listed reads (what `swap_relOn` asks of the internal swap). The
caller's record holds the result's delta and protocol share, and the input currency is the key
word the direction selects. -/
theorem swapAfterBeforeHook_return {F n nd m : Frame.Run.Node} {S : List Bytes} {ctx : CallContext}
    {M : Memory} {W : World} {fee w1 amount off len limitPtr keyPtr pid hookPtr original : U256} {rest : List U256}
    (hF : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (sel : calldataSelector F.start.context.calldata = selSwap)
    (inside : n ∈ Frame.Run.spine F.run)
    (hs : SFunc.RunSpine cert nd t_064e_c236 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = fee :: w1 :: amount :: off :: len :: liftBase (frameKey F) ::
      limitPtr :: keyPtr :: pid :: hookPtr :: original :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (recipient : ctx.recipient = manager) (lo : 96 ≤ (M.wordAt 64).toNat)
    (sp : Blanc.CL.wrapI 24 (U256.signextend 2 (M.wordAt (keyPtr + Bytes.toU256 [96]).toNat)).toNat =
      (frameKey F).tickSpacing)
    (sane : ViewSane (poolView W (frameKey F))) (apart : PreApart (S ++ segPreN F m ++ constantPres)) :
    let key := frameKey F
    let applied : Blanc.CL.SwapParams := ⟨amount.toInt, decide (M.wordAt original.toNat ≠ 0),
      (M.wordAt limitPtr.toNat).toNat % 2^160, fee.toNat % 2^24⟩
    BeforeBoundary n m (∃ (mid : Frame.Run.Node) (a : SwapCallerResult) (res : Blanc.CL.SwapResult) (input : Memory),
      SFunc.RunSpine cert mid t_06db_c236 none ∧ mid.start.context = ctx ∧ mid.start.state.stack = a.stack ∧
      a.dataLen = len ∧ a.beforeDelta = w1 ∧
      SwapCoreMemory input mid.start.state.memory W key (M.wordAt 64) (M.wordAt 64 + Nat.toU256 160) ∧
      mid ∈ Frame.Run.spine n.run ∧ m ∈ Frame.Run.spine mid.run ∧
      Blanc.CL.swap (poolView W key) applied = .ok res ∧
      ViewAgreesOn (S ++ segPreN F m) key (poolView mid.start.state.world key) res.view ∧
      (∀ t, res.view.ticks t ≠ (poolView W key).ticks t → tickPre key t ∈ S ++ segPreN F m) ∧
      SwapCoreFrame (S ++ segPreN F m) key applied W mid.start.state.world ∧
      SwapCoreListed (S ++ segPreN F m) key (poolView W key) applied ∧
      ∃ feeWord protocol currency, a = ⟨M.wordAt 64 + Nat.toU256 160, feeWord, protocol, swapDeltaWord res.delta, pid,
          original, currency, off, len, w1, keyPtr, hookPtr, rest⟩ ∧
        protocol.toNat = res.amountToProtocol ∧
        (96 ≤ keyPtr.toNat → keyPtr.toNat + 64 ≤ (M.wordAt 64).toNat → 96 ≤ original.toNat →
          original.toNat + 32 ≤ (M.wordAt 64).toNat →
          currency = (if M.wordAt original.toNat ≠ 0 then M.wordAt keyPtr.toNat
            else M.wordAt (keyPtr.toNat + 32)).and mask160W) ∧
        (M.wordAt 64).toNat + 160 < 2 ^ 64 ∧
        ∀ i, 96 ≤ i → i + 32 ≤ (M.wordAt 64).toNat → mid.start.state.memory.wordAt i = M.wordAt i) nd none := by
  intro key applied loc ahead boundary
  refine outerSwap_afterHookBoundary (F := n) (m := m) hs hc hst hm hw ?_ loc ahead boundary
  dsimp only
  intro atParams run cx st mem world fit pos later bound
  let ptr := M.wordAt 64
  have free := Memory.wordAt_write_self M 64 (ptr + Nat.toU256 160)
  obtain ⟨mid, input, cont, midCtx, afterMid, midHere, inputEq, paramsEq, result⟩ :=
    manager_outerSwap_prepared_located hF finished sel inside run cx st mem world recipient lo fit free sp sane apart pos later bound
  obtain ⟨res, feeWord, protocol, swapEq, stack, _, share, view, changed, frame, heap, listed⟩ := result
  have low (i : Nat) (lo' : 96 ≤ i) (hi' : i + 32 ≤ (M.wordAt 64).toNat) :
      mid.start.state.memory.wordAt i = M.wordAt i := by
    have big : (M.wordAt 64 + Nat.toU256 160).toNat = (M.wordAt 64).toNat + 160 :=
      U256.toNat_add_toU256_of_lt (by omega)
    refine ((heap.callerWords (by omega)).2 i lo' (by omega)).trans ?_
    refine (Memory.wordAt_eq_of_byteEq inputEq i).trans ?_
    exact ((outerSwapMemory_reads fit).2.2 i hi').trans (wordAt_write_ne M _ (Or.inl lo'))
  have qEq : swapEntryParams input ptr = applied :=
    paramsEq.trans (beforeSwapWords amount (M.wordAt original.toNat) (M.wordAt limitPtr.toNat) fee)
  rw [qEq] at swapEq frame listed
  exact ⟨mid, ⟨ptr + Nat.toU256 160, feeWord, protocol, swapDeltaWord res.delta, pid, original, _, off, len, w1,
    keyPtr, hookPtr, rest⟩, res, input, cont, midCtx, stack, rfl, rfl, heap, midHere, afterMid, swapEq, view, changed,
    frame, listed, feeWord, protocol, _, rfl, share,
    fun keyLo keyHi origLo origHi => outerInputCurrency_caller fit keyLo keyHi origLo origHi _, fit, low⟩

/-- **The update at its segment's end, from the manager's return from beforeSwap**: the model's
swap on the update world, its listed reads, the stored view at the end agreeing with the result,
and what `swapUpdate_book` asks of the stored words there (`SwapKept`, the fee fields, the accrued
fees), with the currency paid in read off the caller's key words by the direction word. The
manager's transient storage at the swap event is the update world's. -/
theorem swapAfterBeforeHook_updateEnd {F n nd m : Frame.Run.Node} {S : List Bytes} {ctx : CallContext}
    {M : Memory} {W : World} {fee w1 amount off len limitPtr keyPtr pid hookPtr original : U256} {rest : List U256}
    (hF : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (sel : calldataSelector F.start.context.calldata = selSwap)
    (inside : n ∈ Frame.Run.spine F.run) (seg : SegEndN n m)
    (hs : SFunc.RunSpine cert nd t_064e_c236 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = fee :: w1 :: amount :: off :: len :: liftBase (frameKey F) ::
      limitPtr :: keyPtr :: pid :: hookPtr :: original :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (recipient : ctx.recipient = manager) (lo : 96 ≤ (M.wordAt 64).toNat)
    (sp : Blanc.CL.wrapI 24 (U256.signextend 2 (M.wordAt (keyPtr + Bytes.toU256 [96]).toNat)).toNat =
      (frameKey F).tickSpacing)
    (keyLo : 96 ≤ keyPtr.toNat) (keyHi : keyPtr.toNat + 64 ≤ (M.wordAt 64).toNat)
    (origLo : 96 ≤ original.toNat) (origHi : original.toNat + 32 ≤ (M.wordAt 64).toNat)
    (sane : ViewSane (poolView W (frameKey F))) (apart : PreApart (S ++ segPreN F m ++ constantPres)) :
    let key := frameKey F
    let T := S ++ segPreN F m
    let applied : Blanc.CL.SwapParams := ⟨amount.toInt, decide (M.wordAt original.toNat ≠ 0),
      (M.wordAt limitPtr.toNat).toNat % 2^160, fee.toNat % 2^24⟩
    let cur : Address := (if M.wordAt original.toNat ≠ 0 then M.wordAt keyPtr.toNat
      else M.wordAt (keyPtr.toNat + 32)).toAddress
    BeforeBoundary n m (∃ res, Blanc.CL.swap (poolView W key) applied = .ok res ∧
      -2 ^ 255 ≤ applied.amountSpecified ∧ applied.amountSpecified < 2 ^ 255 ∧
      SwapCoreListed T key (poolView W key) applied ∧
      ViewAgreesOn T key (poolView (nodeWorldN m) key) res.view ∧
      (∀ t, res.view.ticks t ≠ (poolView W key).ticks t → tickPre key t ∈ T) ∧
      SwapKept T key cur W (nodeWorldN m) ∧
      Blanc.V4.protocolFee (nodeWorldN m) key = Blanc.V4.protocolFee W key ∧
      Blanc.V4.lpFee (nodeWorldN m) key = Blanc.V4.lpFee W key ∧
      (feesPre cur ∈ T → protocolFeesAccrued (nodeWorldN m) cur ≤ protocolFeesAccrued W cur + res.amountToProtocol) ∧
      ∃ event, event ∈ Frame.Run.spine n.run ∧ m ∈ Frame.Run.spine event.run ∧
        SFunc.RunSpine cert event t_06e6_c7 none ∧
        event.start.state.world.transientStorage = W.transientStorage) nd none := by
  intro key T applied cur loc ahead boundary
  obtain ⟨mid, a, res, _, cont, midCtx, stack, _, _, _, midHere, afterMid, swapEq, view, changed, frame, listed,
    feeWord, protocol, currency, record, share, input, _⟩ :=
    swapAfterBeforeHook_return hF finished sel inside hs hc hst hm hw recipient lo sp sane apart loc ahead boundary
  have base := managerFrame_swapPool_hashed hF finished sel (mem_spine_trans inside seg.1) seg.2.1
  have pool : poolPre key ∈ T := List.mem_append_right _ base
  obtain ⟨kept, ⟨protocolFee, lpFee⟩, accrued, event⟩ :=
    swapReturn_storedAtEnd cont midCtx stack recipient inside midHere seg afterMid apart pool frame
  have paid : a.currency.toAddress = cur := by
    rw [record, input keyLo keyHi origLo origHi]
    exact (congrArg U256.toAddress (mask160_and_toAddress_toU256 _)).trans (toAddress_toU256 _)
  have owed : a.protocol.toNat = res.amountToProtocol := by rw [record]; exact share
  rw [paid] at kept accrued
  rw [owed] at accrued
  exact ⟨res, swapEq, U256.le_toInt amount, U256.toInt_lt amount, listed,
    swapReturn_viewAtEnd cont midCtx stack recipient inside midHere seg afterMid apart pool view, changed,
    kept, protocolFee, lpFee, accrued, event⟩

/-- From the manager's return from beforeSwap, the decoded parameters drive the internal
swap and its persistent pool view agrees with the model at the actual end of the update. -/
theorem swapAfterBeforeHook_refinesEnd {F n nd m : Frame.Run.Node} {S : List Bytes} {ctx : CallContext}
    {M : Memory} {W : World} {fee w1 amount off len limitPtr keyPtr pid hookPtr original : U256} {rest : List U256}
    (hF : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (sel : calldataSelector F.start.context.calldata = selSwap)
    (inside : n ∈ Frame.Run.spine F.run) (seg : SegEndN n m)
    (hs : SFunc.RunSpine cert nd t_064e_c236 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = fee :: w1 :: amount :: off :: len :: liftBase (frameKey F) ::
      limitPtr :: keyPtr :: pid :: hookPtr :: original :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (recipient : ctx.recipient = manager) (lo : 96 ≤ (M.wordAt 64).toNat)
    (sp : Blanc.CL.wrapI 24 (U256.signextend 2 (M.wordAt (keyPtr + Bytes.toU256 [96]).toNat)).toNat =
      (frameKey F).tickSpacing)
    (sane : ViewSane (poolView W (frameKey F))) (apart : PreApart (S ++ segPreN F m ++ constantPres)) :
    let key := frameKey F
    let applied : Blanc.CL.SwapParams := ⟨amount.toInt, decide (M.wordAt original.toNat ≠ 0),
      (M.wordAt limitPtr.toNat).toNat % 2^160, fee.toNat % 2^24⟩
    BeforeBoundary n m (∃ res, Blanc.CL.swap (poolView W key) applied = .ok res ∧
      ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) res.view ∧
      ∀ t, res.view.ticks t ≠ (poolView W key).ticks t → tickPre key t ∈ S ++ segPreN F m) nd none := by
  intro key applied loc ahead boundary
  obtain ⟨mid, a, res, _, cont, midCtx, stack, _, _, _, midHere, afterMid, swapEq, view, changed, _, _⟩ :=
    swapAfterBeforeHook_return hF finished sel inside hs hc hst hm hw recipient lo sp sane apart loc ahead boundary
  have base := managerFrame_swapPool_hashed hF finished sel (mem_spine_trans inside seg.1) seg.2.1
  exact ⟨res, swapEq, swapReturn_viewAtEnd cont midCtx stack recipient inside midHere seg afterMid apart
    (List.mem_append_right _ base) view, changed⟩

/-- Both paths that skip beforeSwap carry the original calldata swap to the segment endpoint. -/
theorem swapSkippedHook_refinesEnd {F n nd m : Frame.Run.Node}
    {S : List Bytes} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {len limitPtr keyPtr pid off original : U256} {rest : List U256}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : Blanc.Chain.calldataSelector F.start.context.calldata = V4.selSwap)
    (inside : n ∈ Frame.Run.spine F.run) (seg : SegEndN n m)
    (hs : SFunc.RunSpine cert nd t_0623_c236 none) (hc : nd.start.context = ctx)
    (stack : nd.start.state.stack = len :: liftBase (V4.Proof.frameKey F) :: limitPtr :: keyPtr :: pid :: off ::
      original :: rest) (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (disabled : let hook := mask160W.and (M.wordAt (keyPtr + Bytes.toU256 [128]).toNat)
      hook.and mask160W = ctx.caller.toU256 ∨ hook.and 128 = 0)
    (direction : (M.wordAt original.toNat).toNat = Blanc.Chain.calldataWord F.start.context.calldata 5)
    (amount : (M.wordAt (original + Bytes.toU256 [32]).toNat).toNat =
      Blanc.Chain.calldataWord F.start.context.calldata 6)
    (limit : (M.wordAt limitPtr.toNat).toNat = Blanc.Chain.calldataWord F.start.context.calldata 7)
    (ha : ctx.recipient = V4.manager) (lo : 96 ≤ (M.wordAt 64).toNat)
    (sp : Blanc.CL.wrapI 24 (U256.signextend 2 (M.wordAt (keyPtr + Bytes.toU256 [96]).toNat)).toNat =
      (V4.Proof.frameKey F).tickSpacing)
    (sane : V4.Proof.ViewSane (V4.poolView W (V4.Proof.frameKey F)))
    (apart : V4.Proof.PreApart (S ++ V4.Proof.segPreN F m ++ V4.constantPres)) :
    let key := frameKey F
    BeforeBoundary n m (∃ q res, V4.swapParams F.start.context.calldata key none = some q ∧
      Blanc.CL.swap (poolView W key) q = .ok res ∧
      ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) res.view ∧
      ∀ t, res.view.ticks t ≠ (poolView W key).ticks t → tickPre key t ∈ S ++ segPreN F m) nd none := by
  intro key loc ahead bound
  refine outerSwap_toHookStep (R := BeforeBoundary n m _) hs hc stack hm hw ?_ loc ahead bound
  intro call run cx st mem world pos later boundary
  refine beforeSwap_skipped_call (F := n) (m := m) run cx st mem world disabled ?_ pos later boundary
  intro fin cont finCtx finStack finMem finWorld atFin afterFin isBoundary
  obtain ⟨res, swapped, view, changed⟩ := swapAfterBeforeHook_refinesEnd hF hfin hsel inside seg
    cont finCtx finStack finMem finWorld ha lo sp sane apart atFin afterFin isBoundary
  exact ⟨_, res, swapParams_noHook direction amount limit, swapped, view, changed⟩

/-- With beforeSwap enabled, the observed child determines both the update world and
its effective parameters. The modeled swap matches storage at this segment's end. -/
theorem swapEnabledHook_refinesEnd {F nd n m u : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {M : Memory} {W : World}
    {len off pid : U256} {rest : List U256}
    (hF : V4.Proof.ManagerFrame F) (hfin : Frame.rawFinished F.exit = true)
    (hsel : Blanc.Chain.calldataSelector F.start.context.calldata = V4.selSwap)
    (hs : SFunc.RunSpine cert nd t_0623_c236 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = len :: liftBase (V4.Proof.frameKey F) :: Nat.toU256 0x180 ::
      Nat.toU256 0xa0 :: pid :: off :: Nat.toU256 0x140 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hook : mask160W.and (M.wordAt 0x120) = (V4.Proof.frameKey F).hooks.toU256)
    (other : (V4.Proof.frameKey F).hooks.toU256.and mask160W ≠ F.start.context.caller.toU256)
    (enabled : (V4.Proof.frameKey F).hooks.toU256.and 128 ≠ 0)
    (free : M.wordAt 64 = Nat.toU256 0x1a0) (length : len.toNat < 2^64)
    (feeIn : (M.wordAt 0xe0).toNat % 2^24 = (V4.Proof.frameKey F).fee.val)
    (direction : (M.wordAt 0x140).toNat = Blanc.Chain.calldataWord F.start.context.calldata 5)
    (amount : (M.wordAt 0x160).toNat = Blanc.Chain.calldataWord F.start.context.calldata 6)
    (limit : (M.wordAt 0x180).toNat = Blanc.Chain.calldataWord F.start.context.calldata 7)
    (spacing : Blanc.CL.wrapI 24 (U256.signextend 2 (M.wordAt 0x100)).toNat = (V4.Proof.frameKey F).tickSpacing)
    (start : V4.Proof.IsUpdateStart F V4.selBeforeSwap prev n) (endSeg : V4.Proof.SegEndN n m)
    (update : V4.Proof.updateNode F V4.selBeforeSwap = some u)
    (sane : V4.Proof.ViewSane (V4.poolView (V4.Proof.nodeWorldN u) (V4.Proof.frameKey F)))
    (apart : V4.Proof.PreApart (S ++ V4.Proof.segPreN F m ++ V4.constantPres)) :
    let key := frameKey F
    QuietPrefix F nd → ∃ q res,
      V4.swapParams F.start.context.calldata key ((beforeSpawn F V4.selBeforeSwap).map (·.result)) = some q ∧
      Blanc.CL.swap (poolView (nodeWorldN u) key) q = .ok res ∧
      ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) res.view ∧
      ∀ t, res.view.ticks t ≠ (poolView (nodeWorldN u) key).ticks t → tickPre key t ∈ S ++ segPreN F m := by
  intro key pre
  obtain ⟨fin, fee, delta, adj, cont, cx, st, settled, freeFin, spFine, qeq, _, finLoc, afterFin⟩ :=
    manager_beforeSwap_update hF hfin hs hc hst hm hw hook other enabled free length feeIn direction amount limit spacing start endSeg update pre
  obtain ⟨res, model, view, changed⟩ := swapAfterBeforeHook_refinesEnd hF hfin hsel
    (isUpdateStart_mem start) endSeg cont cx st (Memory.ByteEq.refl _) settled (eq_of_beq hF.runsAs)
    (by omega) spFine sane apart finLoc afterFin endSeg.2.1
  exact ⟨_, res, qeq, model, view, changed⟩

/-- On either skip path, a finished swap frame whose entry view is sane (when the pool is
initialized) selects no beforeSwap callback: its quiet prefix runs from the public entry
through the skipped hook, Pool.swap and the protocol credit to the swap event. The
separation premise may be stated at any call or finish of the frame. -/
theorem swapSkipped_beforeCall_none {F m : Frame.Run.Node} {S : List Bytes}
    (frame : ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : calldataSelector F.start.context.calldata = selSwap)
    (ahead : m ∈ Frame.Run.spine F.run) (bound : (IsCallNode m || IsFinishNode m) = true)
    (apart : PreApart (S ++ segPreN F m ++ constantPres))
    (sane : (poolView (nodeWorldN F) (frameKey F)).sqrtPrice ≠ 0 → ViewSane (poolView (nodeWorldN F) (frameKey F)))
    (skip : (frameKey F).hooks.toU256.and mask160W = F.start.context.caller.toU256 ∨ (frameKey F).hooks.toU256.and 128 = 0) :
    beforeCall F selBeforeSwap = none := by
  obtain ⟨b, before, after, split, isB, quiet, later⟩ := firstBoundary_split ahead bound
  have bIn : b ∈ Frame.Run.spine F.run := by
    rw [split]
    exact List.mem_append_right _ List.mem_cons_self
  have apartB : PreApart (S ++ segPreN F b ++ constantPres) := preApart_sub apart (by
    intro x hx
    rcases List.mem_append.mp hx with left | const
    · rcases List.mem_append.mp left with old | seen
      · exact List.mem_append_left _ (List.mem_append_left _ old)
      · exact List.mem_append_left _ (List.mem_append_right _ (segPreN_subset_end later seen))
    · exact List.mem_append_right _ const)
  obtain ⟨nd, len, off, run, cx, st, words, small, world, price, pre⟩ :=
    manager_swap_input frame finish sized sel bIn isB
  obtain ⟨hook, _, spacing⟩ := words.modelFields
  have offHook : let h := mask160W.and (nd.start.state.memory.wordAt 0x120)
      h.and mask160W = F.start.context.caller.toU256 ∨ h.and 128 = 0 := by
    change mask160W.and _ = _ at hook
    dsimp only
    rw [hook]
    exact skip
  refine outerSwap_toHookStep (R := BeforeBoundary F b _) run cx st (Memory.ByteEq.refl _) world ?_
    pre.suffix (pre.boundary bIn isB) isB
  intro call run cx st mem world pos ahead boundary
  refine beforeSwap_skipped_call (F := F) (m := b) run cx st mem world offHook ?_ pos ahead boundary
  intro fin cont finCtx finStack finMem finWorld atFin afterFin isBoundary
  obtain ⟨mid, a, res, input, run, midCtx, stack, dataLen, beforeDelta, heap, midHere, afterMid, _⟩ :=
    swapAfterBeforeHook_return frame finish sel (spine_self_mem F) cont finCtx finStack finMem finWorld
      (eq_of_beq frame.runsAs) (by rw [words.free]; decide) spacing (sane price) apartB atFin afterFin isBoundary
  rw [words.free] at heap
  obtain ⟨freeWord, _⟩ := heap.callerWords (by decide)
  have freeLo : 0x1c0 ≤ (mid.start.state.memory.wordAt 64).toNat := by
    rcases freeWord with eq | eq <;> rw [eq] <;> decide
  have freeHi : (mid.start.state.memory.wordAt 64).toNat < 2^64 := by
    rcases freeWord with eq | eq <;> rw [eq] <;> decide
  obtain ⟨front, eq⟩ := Keys.spine_split_of_mem midHere
  refine swapProtocol_record (F := F) (m := b) run midCtx stack (Memory.ByteEq.refl _) rfl ?_
    ⟨front, eq.symm⟩ afterMid isB
  intro event _ _ N run cx st mem kept _ _ loc ahead _
  exact swapEvent_beforeCall_none run cx st mem rfl
    (Memory.wordAt_eq_of_agreeOn fun j lo _ => kept j lo) freeLo freeHi (dataLen ▸ small) beforeDelta
    (quietPrefix_of_firstBoundary split quiet loc ahead) finish frame.noStateGas

/-- The public entry discharges the ABI, world and initialization premises on skipped
beforeSwap paths. A first-call selector observation identifies this frame's update place. -/
theorem swapRefines_skipped {F n m u : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    (frame : ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : calldataSelector F.start.context.calldata = selSwap)
    (start : IsUpdateStart F selBeforeSwap prev n) (seg : SegEndN n m) (update : updateNode F selBeforeSwap = some u)
    (apart : PreApart (S ++ segPreN F m ++ constantPres))
    (sane : ViewSane (poolView (nodeWorldN u) (frameKey F)))
    (skip : (frameKey F).hooks.toU256.and mask160W = F.start.context.caller.toU256 ∨ (frameKey F).hooks.toU256.and 128 = 0)
    (absent : beforeCall F selBeforeSwap = none) :
    let key := frameKey F
    ∃ q, V4.swapParams F.start.context.calldata key ((beforeSpawn F selBeforeSwap).map (·.result)) = some q ∧
      ∃ res, Blanc.CL.swap (poolView (nodeWorldN u) key) q = .ok res ∧
        ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) res.view ∧
        ∀ t, res.view.ticks t ≠ (poolView (nodeWorldN u) key).ticks t → tickPre key t ∈ S ++ segPreN F m := by
  intro key
  simp only [IsUpdateStart, absent] at start
  obtain ⟨_, same⟩ := start
  subst n
  simp only [updateNode, absent] at update
  have initial := managerFrame_entry_world frame update
  simp only [nodeWorldN, initial] at sane
  obtain ⟨nd, len, off, run, cx, st, words, _, world, _, pre⟩ :=
    manager_swap_input frame finish sized sel seg.1 seg.2.1
  obtain ⟨hook, _, spacing⟩ := words.modelFields
  have offHook : let h := mask160W.and (nd.start.state.memory.wordAt 0x120)
      h.and mask160W = F.start.context.caller.toU256 ∨ h.and 128 = 0 := by
    change mask160W.and _ = _ at hook
    dsimp only
    rw [hook]
    exact skip
  obtain ⟨q, res, params, model, view, changed⟩ := swapSkippedHook_refinesEnd frame finish sel (spine_self_mem F)
    seg run cx st (Memory.ByteEq.refl _) world offHook words.direction words.amount words.limit (eq_of_beq frame.runsAs)
    (by rw [words.free]; decide) spacing sane apart pre.suffix (pre.boundary seg.1 seg.2.1) seg.2.1
  simp only [beforeSpawn, absent, Option.bind_none, nodeWorldN, initial]
  exact ⟨q, params, res, model, view, changed⟩

/-- The full public frame supplies the enabled beforeSwap packet and identifies which
update segment contains the model's result. -/
theorem swapRefines_enabled {F n m u : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    (frame : ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : calldataSelector F.start.context.calldata = selSwap)
    (start : IsUpdateStart F selBeforeSwap prev n) (seg : SegEndN n m) (update : updateNode F selBeforeSwap = some u)
    (apart : PreApart (S ++ segPreN F m ++ constantPres))
    (sane : ViewSane (poolView (nodeWorldN u) (frameKey F)))
    (other : (frameKey F).hooks.toU256.and mask160W ≠ F.start.context.caller.toU256)
    (enabled : (frameKey F).hooks.toU256.and 128 ≠ 0) :
    let key := frameKey F
    ∃ q, V4.swapParams F.start.context.calldata key ((beforeSpawn F selBeforeSwap).map (·.result)) = some q ∧
      ∃ res, Blanc.CL.swap (poolView (nodeWorldN u) key) q = .ok res ∧
        ViewAgreesOn (S ++ segPreN F m) key (poolView (nodeWorldN m) key) res.view ∧
        ∀ t, res.view.ticks t ≠ (poolView (nodeWorldN u) key).ticks t → tickPre key t ∈ S ++ segPreN F m := by
  intro key
  obtain ⟨nd, len, off, run, cx, st, words, small, world, _, pre⟩ :=
    manager_swap_input frame finish sized sel (mem_spine_trans (isUpdateStart_mem start) seg.1) seg.2.1
  obtain ⟨hook, fee, spacing⟩ := words.modelFields
  obtain ⟨q, res, input, model, view, changed⟩ := swapEnabledHook_refinesEnd frame finish sel run cx st
    (Memory.ByteEq.refl _) world hook other enabled words.free small fee words.direction words.amount words.limit
    spacing start seg update sane apart pre
  exact ⟨q, input, res, model, view, changed⟩

/-- Both restated paths cover every swap frame once the skip paths' callback is excluded. -/
private theorem swapRefines_paths {F n m u : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    (frame : ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (sel : calldataSelector F.start.context.calldata = selSwap)
    (start : IsUpdateStart F selBeforeSwap prev n) (seg : SegEndN n m) (update : updateNode F selBeforeSwap = some u)
    (apart : PreApart (S ++ segPreN F m ++ constantPres))
    (sane : ViewSane (poolView (nodeWorldN u) (frameKey F)))
    (absent : (frameKey F).hooks.toU256.and mask160W = F.start.context.caller.toU256 ∨
      (frameKey F).hooks.toU256.and 128 = 0 → beforeCall F selBeforeSwap = none) :
    ∃ q, V4.swapParams F.start.context.calldata (frameKey F) ((beforeSpawn F selBeforeSwap).map (·.result)) = some q ∧
      ∃ res, Blanc.CL.swap (poolView (nodeWorldN u) (frameKey F)) q = .ok res ∧
        ViewAgreesOn (S ++ segPreN F m) (frameKey F) (poolView (nodeWorldN m) (frameKey F)) res.view ∧
        ∀ t, res.view.ticks t ≠ (poolView (nodeWorldN u) (frameKey F)).ticks t →
          tickPre (frameKey F) t ∈ S ++ segPreN F m := by
  by_cases self : (frameKey F).hooks.toU256.and mask160W = F.start.context.caller.toU256
  · exact swapRefines_skipped frame finish sized sel start seg update apart sane (.inl self) (absent (.inl self))
  by_cases clear : (frameKey F).hooks.toU256.and 128 = 0
  · exact swapRefines_skipped frame finish sized sel start seg update apart sane (.inr clear) (absent (.inr clear))
  · exact swapRefines_enabled frame finish sized sel start seg update apart sane self clear

/-- **The swap hypothesis.** On a skip path the entry antecedent excludes a beforeSwap callback,
so the update node is the node after the entry; otherwise the callback's packet names it. -/
theorem swapRefines : SwapRefines := by
  intro F S prev n m u frame finish _ sized sel start seg update apart _ sane entry
  exact swapRefines_paths frame finish sized sel start seg update apart sane fun skip =>
    swapSkipped_beforeCall_none frame finish sized sel (mem_spine_trans (isUpdateStart_mem start) seg.1) seg.2.1
      apart entry skip

end Blanc.V4.Proof
