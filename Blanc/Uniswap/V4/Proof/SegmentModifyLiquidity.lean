import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityAfterFinish
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityFinish
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHook
import Blanc.Uniswap.V4.Proof.LiquidityPostings
import Blanc.Uniswap.V4.Proof.SwapDeltaParts
import Blanc.Uniswap.V4.Proof.SegmentQuietAccounting
import Blanc.Uniswap.V4.Proof.SegmentCallPrefix
import Blanc.Uniswap.V4.Proof.SegmentStretch
import Blanc.Chain.DoneCallFacts

/-!
# Segment accounting for `modifyLiquidity`

Assembles `SessionRulesAt F` for the manager's `modifyLiquidity` frames (`0x5a6bcfda`) from the
walks of `PM/ModifyLiquidity*` and two statements the walks do not carry.

A frame that skips the before hook (its hook is the caller, or lacks the before flag for the
change) has at most two segments:
1. from the entry to the after-hook call, or to the return when no after hook runs: the body's
   store writes up to the delta join (`LiquidityJoinAt`), then either the call, which suspends
   the caller's delta (`LiquidityAfterPacket.pending`), or the postings of the caller's delta
   (`LiquidityJoinAt.afterSkip_finish`);
2. after the after-hook call, the postings of the hook's delta and the caller's, whose halves add
   up to the suspended delta's (`LiquidityJoinAt.afterHook_call`, `posting_segment_effect`).

The body's store writes are the refinement statement `ModifyLiquidityRefines`: the ghost the
segment carries to the join, with the book lowered by the side of the caller's delta, the
manager's transient words unchanged, persistent writes at typed store addresses and nonzero
prices kept. The after-hook walk's hook-data length is the decoder's, below `2^64`
(`InsideEntryAt.length`).

A frame whose before hook runs has its entry segment from `manager_modifyLiquidity_before_segment`.
Its segments after the hook call resume into the position body with a record allocated above the
hook packet; `ModifyLiquidityResumeRules` names what those segments owe, and
`modifyLiquidityResumeRules_of` (`SegmentModifyLiquidityResume`) proves it from
`ModifyLiquidityRefinesB`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

open Blanc.V4.Proof in
/-- On either enabled before-liquidity hook, the entry segment leaves the book unchanged,
extends it for the newly observed preimages, and incurs no pending delta or transfer allowance. -/
theorem manager_modifyLiquidity_before_segment {F m : Frame.Run.Node} {S : List Bytes} {G : Ghost}
    (frame : ManagerFrame F) (finish : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) (edge : SegEndN F m)
    (other : (frameKey F).hooks ≠ F.start.context.caller)
    (enabled : (calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) ≠ 0)
    (fresh : FreshZero S (segPreN F m) (nodeWorldN F))
    (parse : ParseZero S (S ++ segPreN F m) (nodeWorldN F)) (related : RelOn S (nodeWorldN F) G) :
    ∃ G', RelOn (S ++ segPreN F m) (nodeWorldN m) G' ∧ SessionEffect F S none F m G G' := by
  obtain ⟨_, _, _, skipped | ⟨_, _, child⟩⟩ :=
    manager_modifyLiquidity_firstChild frame finish sized entry edge.1 edge.2.1
  · exact (skipped.1.elim other enabled).elim
  obtain ⟨site, sp, _, path, call, atWorld, spawn, _, _, _, value, selector⟩ := child
  have ends : site = m := by
    by_contra ne
    have casesAt := edge.2.2.2 site (path.suffix.subset (spine_self_mem site))
      (path.boundary edge.1 edge.2.1) ne
    rcases casesAt with quiet | ⟨rfl, _⟩
    · rw [call, Bool.true_or] at quiet
      cases quiet
    · rw [managerFrame_entry_not_call frame] at call
      cases call
  subst site
  refine quiet_segment_effect (show WordsEq (nodeWorldN F) (nodeWorldN m) by
    unfold nodeWorldN
    rw [atWorld]
    exact WordsEq.refl _) (fun _ => le_refl (0 : Int)) ?_ ?_ fresh parse related
  · intro c
    rw [spawn]
    exact beforeLiquidity_pending_zero selector c _
  · intro c
    rw [spawn]
    exact beforeLiquidity_openedAllow_zero selector value c _

end Blanc.Lift.UniswapV4.PoolManager

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-! ## The side of a packed delta -/

/-- The side of the packed delta `d` that the currency `c` is in the key `key`, and `0` for a
currency the key does not trade. -/
def deltaSide (key : PoolKey) (d : U256) (c : Address) : ℚ :=
  match key.side c with
  | some i => (balanceDeltaPart d.toNat i : ℚ)
  | none => 0

/-- A liquidity change's tail posts, in each currency of a key with two different currencies, the
side of the delta its hook's and its caller's halves add up to. -/
theorem postedSum_liquidityPostings_side {key : PoolKey} (distinct : key.currency0 ≠ key.currency1)
    (hook caller : Address) {hookDelta callerDelta d : U256}
    (sum : ∀ i : Fin 2, balanceDeltaPart hookDelta.toNat i + balanceDeltaPart callerDelta.toNat i =
      balanceDeltaPart d.toNat i) (c : Address) :
    postedSum (liquidityPostings hook caller key.currency0 key.currency1 hookDelta callerDelta) c =
      deltaSide key d c := by
  rw [postedSum_liquidityPostings]
  have h0 := deltaHigh_toInt hookDelta
  have h1 := deltaLow_toInt hookDelta
  have c0 := deltaHigh_toInt callerDelta
  have c1 := deltaLow_toInt callerDelta
  have s0 : ((balanceDeltaPart hookDelta.toNat 0 : Int) : ℚ) + (balanceDeltaPart callerDelta.toNat 0 : ℚ) =
      (balanceDeltaPart d.toNat 0 : ℚ) := by exact_mod_cast sum 0
  have s1 : ((balanceDeltaPart hookDelta.toNat 1 : Int) : ℚ) + (balanceDeltaPart callerDelta.toNat 1 : ℚ) =
      (balanceDeltaPart d.toNat 1 : ℚ) := by exact_mod_cast sum 1
  unfold deltaSide PoolKey.side
  by_cases zero : c = key.currency0
  · subst zero
    simp only [ite_eq_right (Ne.symm distinct), add_zero]
    change ((deltaHigh hookDelta).toInt : ℚ) + ((deltaHigh callerDelta).toInt : ℚ) = (balanceDeltaPart d.toNat 0 : ℚ)
    rw [h0, c0]
    exact s0
  · rw [ite_eq_right (Ne.symm zero), ite_eq_right zero, zero_add]
    by_cases one : c = key.currency1
    · subst one
      rw [ite_eq_left rfl, ite_eq_left rfl]
      change ((deltaLow hookDelta).toInt : ℚ) + ((deltaLow callerDelta).toInt : ℚ) = (balanceDeltaPart d.toNat 1 : ℚ)
      rw [h1, c1]
      exact s1
    · rw [ite_eq_right (Ne.symm one), ite_eq_right one]

/-- A zero word has zero halves. -/
theorem balanceDeltaPart_zero (i : Fin 2) : balanceDeltaPart (0 : U256).toNat i = 0 := by
  rw [U256.toNat_zero]
  unfold balanceDeltaPart bits
  split <;> rfl

/-! ## Facts about the walks -/

/-- Masking a word to its low 160 bits keeps its address. -/
theorem and_mask160W_toAddress (x : U256) : (x.and mask160W).toAddress = x.toAddress := by
  rw [← wordAddr_eq_toAddress, ← wordAddr_eq_toAddress, toNat_and_mask160]
  unfold wordAddr bits
  rw [Nat.pow_zero, Nat.div_one, Nat.div_one, Nat.mod_mod]

/-- A node that runs a halting instruction is not a call. -/
theorem runSpine_last_isCallNode {nd : Frame.Run.Node} {l : HaltOp}
    (hs : SFunc.RunSpine cert nd (.last l) none) : IsCallNode nd = false := by
  cases hs with
  | last hat _ _ =>
    cases call : IsCallNode nd
    · rfl
    · obtain ⟨x, hx⟩ := isCallNode_getOp call
      rw [show nd.start.context.code.getOp nd.start.pc = some (.halt l) from hat] at hx
      cases hx

/-- A node that runs a halting instruction has no successor. -/
theorem runSpine_last_parentNext {nd nx : Frame.Run.Node} {l : HaltOp}
    (hs : SFunc.RunSpine cert nd (.last l) none) (next : nd.parentNext = some nx) : False := by
  have one := spine_of_runSpine_last hs
  rw [spine_of_parentNext_some next] at one
  have empty := (List.cons.inj one).2
  have mem := spine_self_mem nx
  rw [empty] at mem
  exact List.not_mem_nil mem

/-- A node that is not a call spawns nothing. -/
theorem nodeSpawn_eq_none_of_not_call {w : Frame.Run.Node} (h : IsCallNode w = false) : nodeSpawn w = none := by
  unfold nodeSpawn spawnOf bare
  unfold IsCallNode at h
  cases hh : w.head <;> simp only [hh, Frame.Run.Head.spawned?, Option.isSome_some, Bool.true_eq_false] at h ⊢

/-- The key's two currency words of the position record's memory at the join are the frame key's
currencies. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.LiquidityJoinAt.currencies {F ne nf nj : Frame.Run.Node} {p : ModifyLiquidityParams}
    {off len liq c0 c1 x y z pd : U256} {Wf Wc : World}
    (J : LiquidityJoinAt F ne nf nj (frameKey F) p off len liq c0 c1 x y z pd Wf Wc) :
    (nf.start.state.memory.wordAt 0xa0).toAddress = (frameKey F).currency0 ∧
      (nf.start.state.memory.wordAt 0xc0).toAddress = (frameKey F).currency1 := by
  obtain ⟨keyMem, decoded, kept⟩ := J.record.entry.positionMemory
  have word (k : Nat) (lo : 0x80 + 32 ≤ k) (hi : k + 32 ≤ 0x140) :
      nf.start.state.memory.wordAt k = keyMem.wordAt k := by
    rw [Memory.wordAt_eq_of_agreeOn_off J.record.memory (by omega) (by omega),
      Memory.wordAt_eq_of_agreeOn_off kept (by omega) (by omega)]
    unfold positionInputMemory
    dsimp only
    iterate 6 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (Nat.le_trans hi (by decide)))]
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega))]
    unfold liquidityPoolMemory
    dsimp only
    iterate 3 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega))]
    unfold liquidityInputMemory
    dsimp only
    iterate 4 rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr (by omega))]
    exact Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega))
  refine ⟨?_, ?_⟩
  · rw [word 0xa0 (by decide) (by decide), decoded.currency0, ← wordAddr_eq_toAddress,
      show (UniswapV4.PoolManager.calldataWord F.start.context.calldata 4).toNat = Blanc.Chain.calldataWord F.start.context.calldata 0
        from calldataWord_eq _ 0]
    rfl
  · rw [word 0xc0 (by decide) (by decide), decoded.currency1, ← wordAddr_eq_toAddress,
      show (UniswapV4.PoolManager.calldataWord F.start.context.calldata 36).toNat = Blanc.Chain.calldataWord F.start.context.calldata 1
        from calldataWord_eq _ 1]
    rfl

/-- **The amount an after-liquidity hook call leaves pending** is the side of the joined delta,
when the packet names the frame key's currencies. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.LiquidityAfterPacket.pending_side {sp : Spawn} {ctx : CallContext} {M : Memory} {d : U256}
    {key : PoolKey} (h : LiquidityAfterPacket sp.child.message.context.calldata ctx.caller M d)
    (runs : RunsAs manager ctx = true) (cur0 : (M.wordAt 0xa0).toAddress = key.currency0)
    (cur1 : (M.wordAt 0xc0).toAddress = key.currency1) (c : Address) :
    (pendingOf c ctx (some sp) : ℚ) = deltaSide key d c := by
  have side : (calldataKey sp.child.message.context.calldata 1).side c = key.side c := by
    have k0 : (calldataKey sp.child.message.context.calldata 1).currency0 = key.currency0 := by
      change wordAddr (Blanc.Chain.calldataWord sp.child.message.context.calldata 1) = _
      rw [h.currency0, wordAddr_eq_toAddress, and_mask160W_toAddress, cur0]
    have k1 : (calldataKey sp.child.message.context.calldata 1).currency1 = key.currency1 := by
      change wordAddr (Blanc.Chain.calldataWord sp.child.message.context.calldata 2) = _
      rw [h.currency1, wordAddr_eq_toAddress, and_mask160W_toAddress, cur1]
    unfold PoolKey.side
    rw [k0, k1]
  rw [h.pending c ctx, ite_eq_right (by rw [runs]; decide), side]
  unfold deltaSide
  cases key.side c <;> rfl

/-- An after-liquidity hook call with no value opens no allowance. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.LiquidityAfterPacket.openedAllow_zero {sp : Spawn} {ctx : CallContext} {caller : Address} {M : Memory}
    {d : U256} (h : LiquidityAfterPacket sp.child.message.context.calldata caller M d)
    (value : sp.child.message.context.value = 0) (c : Address) : openedAllow c ctx (some sp) = 0 := by
  have noTransfer : Blanc.Chain.calldataSelector sp.child.message.context.calldata ≠ Blanc.Chain.selTransfer := by
    rw [h.selector]
    unfold liquidityAfterSelector
    split <;> decide +kernel
  unfold openedAllow
  dsimp only
  by_cases ether : c = 0
  · rw [ite_eq_left ether, value, U256.toNat_zero, ite_self]
  · rw [ite_eq_right ether]
    unfold Blanc.Chain.transferAmount?
    dsimp only
    cases kind : sp.child.message.kind with
    | create => rfl
    | call =>
      dsimp only
      rw [ite_eq_right (fun h => noTransfer h.2.2.2.2)]
      rfl

/-- An after-liquidity hook call's selector is not the balance query's. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.LiquidityAfterPacket.not_balanceOf {cd : Bytes} {caller : Address} {M : Memory} {d : U256}
    (h : LiquidityAfterPacket cd caller M d) : Blanc.Chain.calldataSelector cd ≠ selBalanceOf := by
  rw [h.selector]
  unfold liquidityAfterSelector
  split <;> decide +kernel

/-! ## What the walks do not carry -/

/-- The packed delta the caller's side is charged at the delta join: the principal's plus the
fees'. -/
abbrev liquidityJoinDelta (pd c0 c1 : U256) : U256 := joinDeltaWord pd (feesDeltaWord c0 c1)

/-- **The store refinement of `modifyLiquidity`'s body, to the delta join.** For a finished
manager frame of a public liquidity change that skips the before hook, and its walk to the delta
join `nj` (`LiquidityJoinAt`, from `manager_modifyLiquidity_join`):

* the body leaves the manager's transient words as they were at the entry (it only `SSTORE`s);
* for the frame's first segment `F … m` (`m` ahead of the join), every list `S` and ghost `G`
  related at the entry under the segment's premises, some ghost is related at the join over the
  extended list, the book at the join plus the side of the caller's delta (what the frame posts
  or suspends after the join) is at most the book at the entry, persistent words that are no typed
  store address are unchanged, and a nonzero price of a listed pool stays nonzero.

`posting_tail_effect` consumes exactly this at the join world. The model step is
`Blanc.CL.Model.modifyLiquidity` (`LiquidityJoinAt.refinesOn`, `modifyLiquidity_relOn`). -/
def ModifyLiquidityRefines : Prop :=
  ∀ (F ne nf nj : Frame.Run.Node) (p : ModifyLiquidityParams) (off len liq c0 c1 x y z pd : U256)
    (Wf Wc : World),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda →
    LiquidityJoinAt F ne nf nj (frameKey F) p off len liq c0 c1 x y z pd Wf Wc →
    (∀ k, tload manager (nodeWorldN nj) k = tload manager (nodeWorldN F) k) ∧
    ∀ (S : List Bytes) (m : Frame.Run.Node) (G : Ghost),
      SegEndN F m → m ∈ Frame.Run.spine nj.run →
      PriorFrameHashes F F S → PriorKeepsPrice F F S →
      PreApart (S ++ segPreN F m ++ constantPres) →
      FreshZero S (segPreN F m) (nodeWorldN F) →
      ParseZero S (S ++ segPreN F m) (nodeWorldN F) →
      RelOn S (nodeWorldN F) G →
      ∃ G1, RelOn (S ++ segPreN F m) (nodeWorldN nj) G1 ∧
        (∀ c, book (S ++ segPreN F m) (nodeWorldN nj) G1 c + deltaSide (frameKey F) (liquidityJoinDelta pd c0 c1) c ≤
          book S (nodeWorldN F) G c) ∧
        (∀ k < 2 ^ 256, ¬ StoreOrigin (S ++ segPreN F m) k →
          sload manager (nodeWorldN nj) k = sload manager (nodeWorldN F) k) ∧
        (∀ key, poolPre key ∈ S ++ segPreN F m → sqrtPrice (nodeWorldN F) key ≠ 0 →
          sqrtPrice (nodeWorldN nj) key ≠ 0)

/-- **The segments after an enabled before hook.** For a frame whose hook is not the caller and
has the before flag for the change, every segment that resumes from a call obeys the segment
rule. The position record is then allocated above the hook packet; the walks at that record base
and `modifyLiquidityResumeRules_of` (`SegmentModifyLiquidityResume`) discharge it from the body's
refinement `ModifyLiquidityRefinesB`. -/
def ModifyLiquidityResumeRules (F : Frame.Run.Node) : Prop :=
  ∀ (S : List Bytes) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node) (G : Ghost),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    (frameKey F).hooks ≠ F.start.context.caller →
    (UniswapV4.PoolManager.calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) ≠ 0 →
    SegStartDone F prev n → prev ≠ none → SegEndN n m →
    PriorFrameHashes F n S → PriorCallsKeepUnlocked F prev n → PriorKeepsPrice F n S →
    PriorStartsRelated F n →
    ((nodeWorldN n).state.get manager).code.size ≠ 0 →
    PreApart (S ++ segPreN n m ++ constantPres) →
    FreshZero S (segPreN n m) (nodeWorldN n) →
    ParseZero S (S ++ segPreN n m) (nodeWorldN n) →
    RelOn S (nodeWorldN n) G →
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G'

/-! ## The segments of a frame that skips the before hook -/

/-- The joined delta's side, read from a listed initialised frame pool: its two currencies
differ. -/
private theorem frameKey_distinct {F n : Frame.Run.Node} {T : List Bytes} {G : Ghost}
    (rel : RelOn T (nodeWorldN n) G) (keep : PriorKeepsPrice F n T)
    (entry : sqrtPrice F.start.state.world (frameKey F) ≠ 0) (listed : frameKey F ∈ poolKeysOf T) :
    (frameKey F).currency0 ≠ (frameKey F).currency1 := fun same => by
  obtain ⟨-, -, ord⟩ := RelOn.frameKey_initialized rel keep entry listed
  rw [same] at ord
  exact lt_irrefl _ ord

/-- **The first segment of a frame that skips the before hook**: from the entry to the after-hook
call, or to the return when no after hook runs. -/
theorem modifyLiquidity_skip_entry_segment {F m : Frame.Run.Node} {S : List Bytes} {G : Ghost}
    (refine : ModifyLiquidityRefines)
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (static : AllStaticProtectedKept F)
    (sized : FrameSized F) (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (skip : (frameKey F).hooks = F.start.context.caller ∨ (UniswapV4.PoolManager.calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0)
    (finish : SegEndN F m) (prior : PriorFrameHashes F F S) (keepPrice : PriorKeepsPrice F F S)
    (apart : PreApart (S ++ segPreN F m ++ constantPres))
    (fresh : FreshZero S (segPreN F m) (nodeWorldN F))
    (parse : ParseZero S (S ++ segPreN F m) (nodeWorldN F)) (rel : RelOn S (nodeWorldN F) G) :
    ∃ G', RelOn (S ++ segPreN F m) (nodeWorldN m) G' ∧ SessionEffect F S none F m G G' := by
  obtain ⟨_, idSeen, baseSeen, price, -⟩ := manager_modifyLiquidity_before frame finished sized sel finish.1 finish.2.1
  obtain ⟨ne, nf, nj, off, len, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩ :=
    manager_modifyLiquidity_join frame finished sized sel finish.1 finish.2.1 skip
  have ahead : m ∈ Frame.Run.spine nj.run := J.path.boundary finish.1 finish.2.1
  obtain ⟨transient, segment⟩ := refine F ne nf nj _ off len liq c0 c1 x y z pd Wf Wc frame finished static sized sel J
  obtain ⟨G1, rel1, book1, persistent1, price1⟩ := segment S m G finish ahead prior keepPrice apart fresh parse rel
  have listed : frameKey F ∈ poolKeysOf (S ++ segPreN F m) :=
    mem_poolKeysOf_iff.mpr ⟨List.mem_append_right _ idSeen, List.mem_append_right _ baseSeen⟩
  have distinct := frameKey_distinct (F := F) rel1 (fun base nz => price1 _ base nz) price listed
  obtain ⟨cur0, cur1⟩ := J.currencies
  have unlockedF : Unlocked (nodeWorldN F) := (manager_modifyLiquidity_parameters frame finished sized sel).1
  have recipient : F.start.context.recipient = manager := eq_of_beq frame.runsAs
  have njInF : nj ∈ Frame.Run.spine F.run := J.path.suffix.subset (spine_self_mem nj)
  let d := liquidityJoinDelta pd c0 c1
  let Mf := nf.start.state.memory
  by_cases called : F.start.context.caller.toU256 ≠ (Mf.wordAt 0x120).and mask160W ∧
      ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) ≠ 0
  · obtain ⟨site, sp, out, hookDelta, callerDelta, resumed, last, toSite, atWorld, spawn, _, _, value, _, packet,
        nextSite, _, tail, ret, _, _, _, _, _, _, which⟩ :=
      J.afterHook_call finished ahead finish.2.1 frame.noStateGas called
    have siteCall := (callNode_resumed_kind spawn nextSite).1
    have atSite : m = site := by
      rcases which with here | atLast
      · exact here
      · exfalso
        subst atLast
        have siteInF : site ∈ Frame.Run.spine F.run := mem_spine_trans njInF (toSite.suffix.subset (spine_self_mem site))
        have lastInSite : m ∈ Frame.Run.spine site.run := by
          rw [spine_of_parentNext_some nextSite]
          exact List.mem_cons_of_mem _ (tail.suffix.subset (spine_self_mem m))
        have differ : site ≠ m := fun same => runSpine_last_parentNext ret (same ▸ nextSite)
        rcases finish.2.2.2 site siteInF lastInSite differ with quiet | ⟨entry, _⟩
        · rw [siteCall, Bool.true_or] at quiet
          cases quiet
        · rw [entry, managerFrame_entry_not_call frame] at siteCall
          cases siteCall
    subst atSite
    have world : nodeWorldN m = nodeWorldN nj := atWorld
    have synced : syncedCurrency (nodeWorldN m) = syncedCurrency (nodeWorldN F) := by
      unfold syncedCurrency
      rw [world, transient]
    refine ⟨G1, posting_tail_effect (L := []) rel1 book1 transient (show Postings _ [] _ from world) (fun _ h => nomatch h) (by decide) unlockedF
      (fun c => ?_) (fun k lt free => world ▸ persistent1 k lt free)
      (fun key base nz => world ▸ price1 key (List.mem_append_left _ base) nz) apart fresh⟩
    have pending := packet.pending_side (ctx := F.start.context) frame.runsAs cur0 cur1 c
    rw [← spawn] at pending
    rw [pending, spawn, packet.openedAllow_zero value c]
    have credit := creditStatic_nonneg_of_synced (F := F) (prev := none) synced c
    unfold postedSum
    simp only [List.map_nil, List.sum_nil, Nat.cast_zero, add_zero, zero_add]
    change deltaSide (frameKey F) d c ≤ deltaSide (frameKey F) d c + (0 : ℚ) + _
    linarith
  · have skipAfter : F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W ∨
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) = 0 := by
      by_cases same : F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W
      · exact Or.inl same
      · exact Or.inr (by by_contra flag; exact called ⟨same, flag⟩)
    obtain ⟨first, toFirst, _, ret, posted, _, _⟩ := J.afterSkip_finish finished ahead finish.2.1 skipAfter
    have firstInF : first ∈ Frame.Run.spine F.run := mem_spine_trans njInF (toFirst.suffix.subset (spine_self_mem first))
    obtain ⟨chain, chainListed⟩ := LiquidityPosted.postings posted recipient firstInF finish.2.1 apart
    rw [cur0, cur1] at chain chainListed
    have noSpawn := nodeSpawn_eq_none_of_not_call (runSpine_last_isCallNode ret)
    have synced : syncedCurrency (nodeWorldN m) = syncedCurrency (nodeWorldN F) := by
      unfold syncedCurrency syncedCurrencySlot
      rw [show nodeWorldN m = m.start.state.world from rfl,
        chain.const apart chainListed "Currency" (Or.inr (Or.inl rfl))]
      rw [show nj.start.state.world = nodeWorldN nj from rfl, transient]
    refine ⟨G1, posting_tail_effect rel1 book1 transient chain chainListed le_rfl unlockedF (fun c => ?_)
      (fun k lt free => (chain.sload k).trans (persistent1 k lt free))
      (fun key base nz => by
        unfold sqrtPrice slot0
        rw [show nodeWorldN m = m.start.state.world from rfl, chain.sload]
        exact price1 key (List.mem_append_left _ base) nz) apart fresh⟩
    rw [postedSum_liquidityPostings_side distinct _ _ (d := d) (fun i => by rw [balanceDeltaPart_zero, zero_add]) c,
      noSpawn]
    have credit := creditStatic_nonneg_of_synced (F := F) (prev := none) synced c
    change deltaSide (frameKey F) d c + (0 : ℚ) + (0 : ℚ) ≤ deltaSide (frameKey F) d c + (0 : ℚ) + _
    linarith

/-- **A later segment of a frame that skips the before hook**: it resumes from the after-hook call
and posts the hook's delta and the caller's up to the return. A frame with no after-hook call has
no such segment. -/
theorem modifyLiquidity_skip_after_segment {F n m c : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {G : Ghost}
    (refine : ModifyLiquidityRefines)
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (static : AllStaticProtectedKept F)
    (sized : FrameSized F) (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda)
    (skip : (frameKey F).hooks = F.start.context.caller ∨ (UniswapV4.PoolManager.calldataWord F.start.context.calldata 132).and
      (liquidityBeforeFlag (liquidityInputParams F.start.context.calldata).liquidityDelta) = 0)
    (hprev : prev = some c) (cInF : c ∈ Frame.Run.spine F.run)
    (kind : (IsRanCall c = true ∧ c.parentNext = some n) ∨ (IsDoneCall c = true ∧ c = n))
    (finish : SegEndN n m) (prior : PriorFrameHashes F n S) (keep : PriorCallsKeepUnlocked F prev n)
    (keepPrice : PriorKeepsPrice F n S) (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n)) (rel : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G' := by
  have cCall : IsCallNode c = true := by
    rcases kind with ⟨ran, _⟩ | ⟨done, _⟩
    · exact (isRanCall_isCallNode ran).1
    · exact isDoneCall_isCall done
  have cBound : (IsCallNode c || IsFinishNode c) = true := by rw [cCall, Bool.true_or]
  obtain ⟨ne, nf, nj, off, len, liq, c0, c1, x, y, z, pd, Wf, Wc, J⟩ :=
    manager_modifyLiquidity_join frame finished sized sel cInF cBound skip
  have cAhead : c ∈ Frame.Run.spine nj.run := J.path.boundary cInF cBound
  -- the resumed call is not the frame's return
  have notLast {l : HaltOp} (ret : SFunc.RunSpine cert c (.last l) none) : False := by
    rcases kind with ⟨_, next⟩ | ⟨done, rfl⟩
    · exact runSpine_last_parentNext ret next
    · have one := finish.1
      rw [spine_of_runSpine_last ret, List.mem_singleton] at one
      have notDone := finish.2.2.1 one
      rw [one] at notDone
      rw [notDone] at done
      cases done
  let Mf := nf.start.state.memory
  by_cases called : F.start.context.caller.toU256 ≠ (Mf.wordAt 0x120).and mask160W ∧
      ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) ≠ 0
  swap
  · have skipAfter : F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W ∨
        ((Mf.wordAt 0x120).and mask160W).and (liquidityAfterFlag (Mf.wordAt 0x180)) = 0 := by
      by_cases same : F.start.context.caller.toU256 = (Mf.wordAt 0x120).and mask160W
      · exact Or.inl same
      · exact Or.inr (by by_contra flag; exact called ⟨same, flag⟩)
    obtain ⟨_, _, _, ret, _⟩ := J.afterSkip_finish finished cAhead cBound skipAfter
    exact (notLast ret).elim
  obtain ⟨site, sp, out, hookDelta, callerDelta, resumed, last, toSite, atWorld, spawn, _, _, _, _, packet,
      nextSite, _, tail, ret, posted, _, _, sum, _, _, which⟩ :=
    J.afterHook_call finished cAhead cBound frame.noStateGas called
  have isSite : c = site := which.resolve_right (fun atLast => notLast (atLast ▸ ret))
  subst isSite
  obtain ⟨transient, -⟩ := refine F ne nf nj _ off len liq c0 c1 x y z pd Wf Wc frame finished static sized sel J
  have unlockedF : Unlocked (nodeWorldN F) := (manager_modifyLiquidity_parameters frame finished sized sel).1
  have unlockedC : Unlocked (nodeWorldN c) := by
    unfold Unlocked at unlockedF ⊢
    rw [show nodeWorldN c = nodeWorldN nj from atWorld, transient]
    exact unlockedF
  -- the segment starts at the resumption, or at the call when it finished at entry
  have words : WordsEq (nodeWorldN n) resumed.start.state.world := by
    rcases kind with ⟨_, next⟩ | ⟨done, rfl⟩
    · cases Option.some.inj (next.symm.trans nextSite)
      exact WordsEq.refl _
    · exact WordsEq.of_kept (parentNext_done_keeps done nextSite (Or.inr code))
  have resumedIn : resumed ∈ Frame.Run.spine n.run := by
    rcases kind with ⟨_, next⟩ | ⟨_, rfl⟩
    · cases Option.some.inj (next.symm.trans nextSite)
      exact spine_self_mem _
    · rw [spine_of_parentNext_some nextSite]
      exact List.mem_cons_of_mem _ (spine_self_mem _)
  have atLast : m = last := by
    have inResumed : m ∈ Frame.Run.spine resumed.run := by
      rcases kind with ⟨_, next⟩ | ⟨done, rfl⟩
      · cases Option.some.inj (next.symm.trans nextSite)
        exact finish.1
      · have mem := finish.1
        rw [spine_of_parentNext_some nextSite, List.mem_cons] at mem
        refine mem.resolve_left (fun same => ?_)
        have notDone := finish.2.2.1 same
        rw [same] at notDone
        rw [notDone] at done
        cases done
    have one := tail.boundary inResumed finish.2.1
    rwa [spine_of_runSpine_last ret, List.mem_singleton] at one
  subst atLast
  have unlockedN : Unlocked (nodeWorldN n) := by
    rcases kind with ⟨_, next⟩ | ⟨_, rfl⟩
    · obtain ⟨P, split, member⟩ := spine_prefix_of_call cInF next
      exact (keep c (Or.inl ⟨P, split, member⟩) cCall).2 n next unlockedC
    · exact unlockedC
  -- the frame's pool is listed and initialised, so its two currencies differ
  obtain ⟨_, idSeen, baseSeen, price, -⟩ := manager_modifyLiquidity_before frame finished sized sel cInF cBound
  have before : ∀ x ∈ segPreN F c, x ∈ S := by
    rcases kind with ⟨_, next⟩ | ⟨_, rfl⟩
    · exact PriorFrameHashes.segPreN_of_call cInF next prior
    · exact PriorFrameHashes.segPreN_of_doneCall cInF cCall prior
  have distinct := frameKey_distinct rel keepPrice price
    (mem_poolKeysOf_iff.mpr ⟨before _ idSeen, before _ baseSeen⟩)
  obtain ⟨cur0, cur1⟩ := J.currencies
  have recipient : F.start.context.recipient = manager := eq_of_beq frame.runsAs
  obtain ⟨chain, chainListed⟩ := LiquidityPosted.postings posted recipient resumedIn finish.2.1 apart
  rw [cur0, cur1] at chain chainListed
  have noSpawn := nodeSpawn_eq_none_of_not_call (runSpine_last_isCallNode ret)
  have synced : syncedCurrency (nodeWorldN m) = syncedCurrency (nodeWorldN n) := by
    unfold syncedCurrency syncedCurrencySlot
    rw [show nodeWorldN m = m.start.state.world from rfl,
      chain.const apart chainListed "Currency" (Or.inr (Or.inl rfl)), words.2]
  refine posting_segment_effect words chain chainListed le_rfl unlockedN (fun a => ?_) apart fresh parse rel
  have pending := packet.pending_side (ctx := F.start.context) frame.runsAs cur0 cur1 a
  rw [postedSum_liquidityPostings_side distinct _ _ sum a, noSpawn, hprev]
  change _ ≤ (pendingOf a F.start.context (nodeSpawn c) : ℚ) + _
  rw [spawn, pending]
  have credit := creditStatic_nonneg_of_synced (F := F) (prev := some c) synced a
  change deltaSide (frameKey F) _ a + (0 : ℚ) + (0 : ℚ) ≤ deltaSide (frameKey F) _ a + _
  linarith

/-! ## Every segment -/

/-- **Every finished `PoolManager.modifyLiquidity` frame satisfies `SessionRulesAt F`**, given the
body's store refinement (`ModifyLiquidityRefines`) and the segments after an enabled before hook
(`ModifyLiquidityResumeRules`). A frame that skips the before hook has its entry segment
(`modifyLiquidity_skip_entry_segment`) and the segment after its after-hook call
(`modifyLiquidity_skip_after_segment`); a frame whose before hook runs has its entry segment from
`manager_modifyLiquidity_before_segment`. -/
theorem segmentRulesAt_modifyLiquidity_of {F : Frame.Run.Node} (refine : ModifyLiquidityRefines)
    (resume : ModifyLiquidityResumeRules F)
    (sel : managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda) : SessionRulesAt F := by
  intro S prev n m G frame finished static sized start finish prior keep keepPrice starts _ code apart fresh parse rel
  have member : m ∈ Frame.Run.spine F.run := mem_spine_trans start.mem finish.1
  obtain ⟨_, _, _, skipped | ⟨other, enabled, _⟩⟩ :=
    manager_modifyLiquidity_firstChild frame finished sized sel member finish.2.1
  · rcases start with ⟨rfl, rfl⟩ | ⟨c, hprev, cInF, ran, next⟩ | ⟨hprev, nInF, done⟩
    · exact modifyLiquidity_skip_entry_segment refine frame finished static sized sel skipped.1 finish prior
        keepPrice apart fresh parse rel
    · exact modifyLiquidity_skip_after_segment refine frame finished static sized sel skipped.1 hprev cInF
        (Or.inl ⟨ran, next⟩) finish prior keep keepPrice code apart fresh parse rel
    · exact modifyLiquidity_skip_after_segment refine frame finished static sized sel skipped.1 hprev nInF
        (Or.inr ⟨done, rfl⟩) finish prior keep keepPrice code apart fresh parse rel
  · by_cases entry : prev = none
    · have atEntry : n = F := by
        rcases start with ⟨_, rfl⟩ | ⟨c, hprev, _⟩ | ⟨hprev, _⟩
        · rfl
        · rw [entry] at hprev; cases hprev
        · rw [entry] at hprev; cases hprev
      subst entry atEntry
      exact manager_modifyLiquidity_before_segment frame finished sized sel finish other enabled fresh parse rel
    · exact resume S prev n m G frame finished static sized other enabled start entry finish prior keep keepPrice
        starts code apart fresh parse rel

end Blanc.V4.Proof
