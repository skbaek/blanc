import Blanc.Lift.UniswapV4.PoolManager.SettlePosting
import Blanc.Uniswap.V4.Proof.SegmentSyncToken
import Blanc.Chain.StaticCallFacts
import Blanc.Uniswap.V4.Proof.SegmentDonate

/-! The credit allowed to the final segment of a deployed settlement. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- Native settlement accounts for the attached ether in the entry segment. -/
theorem settle_native_credit (F last : Frame.Run.Node) (c : Address) :
    creditStatic F none F (nodeWorldN F) (nodeWorldN last) c =
      if (0 : Address) = c then (F.start.context.value.toNat : ℚ) else 0 := by
  by_cases h : c = 0
  · subst c
    simp only [creditStatic, and_self, ↓reduceIte, ne_eq, not_true_eq_false, false_and, add_zero]
  · simp only [creditStatic, h, Ne.symm h, false_and, ↓reduceIte, startSpawnN, Option.bind_none, ite_self, zero_add]

/-- The actual static balance reply preserves every transient word. This applies to
both an immediate reply and a child that ran code. -/
theorem settle_query_transient {site resumed mid : Frame.Run.Node} {ctx : CallContext} {tok bal : U256} {sp : Spawn}
    (query : SyncQuery site resumed mid ctx tok bal sp) :
    resumed.start.state.world.transientStorage = site.start.state.world.transientStorage := by
  obtain ⟨out, gas, meter, sub, trail, result⟩ := query.result
  have keep := spawnOf_static_keeps (v := bare site) query.spawn query.static result
  rw [← query.entered]
  exact keep.1

/-- On a token settlement's resumed segment, the frozen rule credits exactly the
decoded balance in excess of the reserve, in the currency of the query. -/
theorem settle_token_credit {F site resumed mid n last : Frame.Run.Node} {tok bal : U256} {sp : Spawn}
    (frame : ManagerFrame F) (query : SyncQuery site resumed mid F.start.context tok bal sp)
    (before : site.start.state.world = F.start.state.world)
    (prevWords : WordsEq (nodeWorldN n) (nodeWorldN resumed))
    (saved : tok = (F.start.state.world.transientStorage.getD manager .empty).get syncedCurrencySlotU256)
    (nonzero : tok &&& mask160 ≠ 0) (cleared : syncedCurrency (nodeWorldN last) = 0)
    (enough : syncedReserve F.start.state.world ≤ bal.toNat) (c : Address) :
    creditStatic F (some site) n (nodeWorldN n) (nodeWorldN last) c =
      if tok.toAddress = c then ((bal.toNat - syncedReserve F.start.state.world : Nat) : ℚ) else 0 := by
  have trans := (settle_query_transient query).trans (congrArg World.transientStorage before)
  have cur : syncedCurrency (nodeWorldN n) = tok.toAddress := by
    rw [← syncedCurrency_words prevWords, v4_syncedCurrency_eq_tload, saved]
    change ((resumed.start.state.world.transientStorage.getD _ _).get _).toAddress = _
    rw [trans]
  have reserve : syncedReserve (nodeWorldN n) = syncedReserve F.start.state.world := by
    rw [← syncedReserve_words prevWords, v4_syncedReserve_eq_tload, v4_syncedReserve_eq_tload]
    change ((resumed.start.state.world.transientStorage.getD _ _).get _).toNat = _
    rw [trans]
  have tokNe : tok.toAddress ≠ 0 := fun h => nonzero (by rw [mask160_and_toAddress_toU256, h]; rfl)
  have spawn : startSpawnN (some site) = some sp := query.spawn
  by_cases same : tok.toAddress = c
  · subst c
    have queried : IsStaticBalanceQuery F.start.context tok.toAddress sp :=
      ⟨⟨frame.runsAs, query.kind, query.token, query.selector, by rw [query.account, eq_of_beq frame.runsAs]⟩, query.static⟩
    simp only [creditStatic, Option.some_ne_none, false_and, ↓reduceIte, zero_add,
      tokNe, ne_eq, not_false_eq_true, cur, cleared, Ne.symm tokNe, and_self, spawn, query.decoded,
      queried, reserve, Nat.cast_sub enough]
  · simp only [creditStatic, Option.some_ne_none, and_false, false_and, ↓reduceIte, zero_add, cur, same]

/-- Every settlement segment ending at an external call satisfies the frozen segment
rule. Such a segment starts at entry and ends at the token's static balance query. -/
theorem settlement_call_segment {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node}
    {S : List Bytes} {G : Ghost} (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (sized : FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x11da60b4 ∨
      managerSelectorWord F.start.context = Nat.toU256 0x3dd45adb)
    (start : SegStartDone F prev n) (finish : SegEndN n m) (callEnd : IsCallNode m = true)
    (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n)) (rel : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  obtain ⟨_, post, fin, paid, run, abi, _, _, funding⟩ := manager_settle_funding frame finished sized entry
  obtain ⟨last, tail, halt⟩ := settle_posting_terminal run abi
  have different : m ≠ last := fun eq => by
    rw [eq, (terminal_node_facts halt).2.1] at callEnd
    cases callEnd
  rcases funding with ⟨_, _, path, _⟩ | ⟨_, _, site, resumed, mid, bal, sp, path, world, query, clear, _⟩
  · exact (different (quiet_terminal_segment halt (path.trans tail) start finish).2.2.1).elim
  · rcases single_call_segments frame path (callNode_resumed_kind query.spawn query.next).1 query.next
        ((query.tail.trans clear).trans tail) halt start finish code with ⟨rfl, hn, hm⟩ | ⟨_, he, _⟩
    · subst n
      subst m
      exact balance_query_entry_effect frame world query fresh parse rel
    · exact (different he).elim

/-- Data for the terminal accounting segment of either settlement selector. The only
manager writes before its positive posting can clear the saved currency. -/
structure SettlementPosting (F n m : Frame.Run.Node) (prev : Option Frame.Run.Node) (T : List Bytes)
    (target cur : Address) (paid : U256) (before : World) : Prop where
  bound : paid.toNat < 2 ^ 127
  unlocked : Unlocked (nodeWorldN n)
  funding : SyncWords (nodeWorldN n) before
  posted : DonateTStoreStep manager (deltaSlotU256 target.toU256 cur.toU256) paid before (nodeWorldN m)
  observed : paid ≠ 0 → deltaPre target cur ∈ T
  cleared : syncedCurrency (nodeWorldN m) = 0
  credit : ∀ c, creditStatic F prev n (nodeWorldN n) (nodeWorldN m) c =
    if cur = c then (paid.toNat : ℚ) else 0
  incoming : ∀ c, pendingOf c F.start.context (startSpawnN prev) = 0
  terminal : nodeSpawn m = none
  returned : ∃ sf, F.exit = .ok (.finished paid.toBytes sf) ∧ sf.world = nodeWorldN m

private theorem resumed_mem_start {F site n resumed : Frame.Run.Node}
    (start : SegStartDone F (some site) n) (next : site.parentNext = some resumed) :
    resumed ∈ Frame.Run.spine n.run := by
  rcases start with ⟨no, _⟩ | ⟨c, eq, _, _, after⟩ | ⟨eq, _, _⟩
  · cases no
  · cases Option.some.inj eq
    cases Option.some.inj (after.symm.trans next)
    exact List.mem_of_getElem? (spine_zero n.run)
  · cases Option.some.inj eq
    rw [spine_of_parentNext_some next]
    exact List.mem_cons_of_mem _ (List.mem_of_getElem? (spine_zero resumed.run))

/-- On every terminal settlement segment, the returned amount, the currency credit
and the checked delta posting agree, including calls with zero payment. -/
theorem settlement_terminal_posting {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node} {S : List Bytes}
    (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x11da60b4 ∨
      managerSelectorWord F.start.context = Nat.toU256 0x3dd45adb)
    (start : SegStartDone F prev n) (finish : SegEndN n m) (endFlag : IsCallNode m = false)
    (code : ((nodeWorldN n).state.get manager).code.size ≠ 0) (apart : PreApart (S ++ segPreN n m ++ constantPres)) :
    let target := if managerSelectorWord F.start.context = Nat.toU256 0x11da60b4 then F.start.context.caller
      else (Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0)).toAddress
    ∃ paid before, SettlementPosting F n m prev (S ++ segPreN n m) target (syncedCurrency (nodeWorldN F)) paid before := by
  intro target
  have mgr : F.start.context.recipient = manager := eq_of_beq frame.runsAs
  let tok := (F.start.state.world.transientStorage.getD F.start.context.recipient .empty).get syncedCurrencySlotU256
  have currency : syncedCurrency (nodeWorldN F) = tok.toAddress := by
    rw [v4_syncedCurrency_eq_tload]
    simp only [tok, mgr, nodeWorldN]
  rw [currency]
  obtain ⟨unlocked, post, fin, paid, posting, abi, context, stack, funding⟩ := manager_settle_funding frame finished sized entry
  have inFrame : post ∈ Frame.Run.spine F.run := by
    rcases funding with ⟨_, _, path, _⟩ | ⟨_, _, site, resumed, mid, _, _, path, _, q, tail, _⟩
    · exact path.suffix.subset (spine_self_mem post)
    · apply path.suffix.subset
      rw [spine_of_parentNext_some q.next]
      exact List.mem_cons_of_mem _ ((q.tail.trans tail).suffix.subset (spine_self_mem post))
  obtain ⟨_, exitEq, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F post).mpr inFrame
  obtain ⟨out, sf, raw⟩ : ∃ out sf, F.exit = .ok (.finished out sf) := by
    obtain ⟨e, eq⟩ := rawFinished_ok finished
    rw [eq] at finished
    cases e with
    | finished out sf => exact ⟨out, sf, eq⟩
    | reverted | halted => cases finished
  obtain ⟨small, bytes, last, tail, run, lastWorld, written, accounting⟩ :=
    settle_posted_return (target := target) posting abi context stack (exitEq.trans raw)
  have canonical : deltaSlotU256 target.toU256 tok = deltaSlotU256 target.toU256 tok.toAddress.toU256 := by
    unfold deltaSlotU256
    simp only [mask160_and_toAddress_toU256, toAddress_toU256]
  have applyPosting (hm : m = last) (hp : post ∈ Frame.Run.spine n.run) :
      (paid ≠ 0 → deltaPre target tok.toAddress ∈ S ++ segPreN n m) ∧
      DonateTStoreStep manager (deltaSlotU256 target.toU256 tok.toAddress.toU256) paid post.start.state.world (nodeWorldN m) := by
    subst m
    have member (nz : paid ≠ 0) : deltaPre target tok.toAddress ∈ S ++ segPreN n last :=
      List.mem_append_right _ (written n hp finish.2.1 nz)
    refine ⟨member, ?_⟩
    rw [← canonical, ← mgr]
    apply accounting
    intro nz
    rw [canonical, deltaSlotU256_eq, Blanc.V4.Proof.countSlotU256_eq]
    exact sync_key_ne (hashSlot_lt _ _) (by unfold countSlot stringSlot; exact Nat.mod_lt _ (by decide))
      (clear_delta_ne_const apart (member nz) (mem_constantPres_of_name "NonzeroDeltaCount" (by decide)))
  have result : ∃ sf, F.exit = .ok (.finished paid.toBytes sf) ∧ sf.world = nodeWorldN last :=
    ⟨sf, bytes ▸ raw, lastWorld⟩
  rcases funding with ⟨zero, paidNative, path, same⟩ | ⟨nz, _, site, resumed, mid, bal, sp, path, world, query, clear, store, enough, paidToken⟩
  · obtain ⟨rfl, hn, hm, noSpawn⟩ := quiet_terminal_segment run (path.trans tail) start finish
    obtain ⟨member, step⟩ := applyPosting hm (hn ▸ path.suffix.subset (spine_self_mem post))
    subst n
    subst m
    have native : tok.toAddress = 0 := by
      rw [← mask160_and_toAddress, zero]
      rfl
    have keeps := donateTStoreStep_const_eq apart member step
    have cleared : syncedCurrency (nodeWorldN last) = 0 := by
      have eq := congrArg wordAddr (keeps "Currency" (Or.inr (Or.inl rfl)))
      change syncedCurrency (nodeWorldN last) = syncedCurrency post.start.state.world at eq
      exact eq.trans (same ▸ currency.trans native)
    refine ⟨paid, _, small, unlocked, ⟨fun _ => same ▸ rfl, fun _ _ _ _ => same ▸ rfl⟩,
      step, member, cleared, ?_, fun _ => rfl, noSpawn, result⟩
    intro c
    rw [native, paidNative]
    exact settle_native_credit _ _ _
  · rcases single_call_segments frame path (callNode_resumed_kind query.spawn query.next).1 query.next
        ((query.tail.trans clear).trans tail) run start finish code with ⟨_, _, hm⟩ | ⟨rfl, hm, kept⟩
    · rw [hm, (callNode_resumed_kind query.spawn query.next).1] at endFlag
      cases endFlag
    · have inStart := mem_spine_trans (resumed_mem_start start query.next)
          ((query.tail.trans clear).suffix.subset (spine_self_mem post))
      obtain ⟨member, step⟩ := applyPosting hm inStart
      subst m
      rw [mgr] at store enough paidToken
      have words : WordsEq (nodeWorldN n) (nodeWorldN mid) := by
        change WordsEq _ mid.start.state.world
        rw [query.world]
        exact kept
      have before : SyncWords (nodeWorldN n) post.start.state.world := by
        refine ⟨fun k => (congrArg (fun s : State => ((s.get manager).storage.get k.toU256).toNat) store.state).trans (words.1 k), ?_⟩
        intro k hk off _
        have ne := sync_key_ne hk (hashSlot_lt _ _) off
        change k.toU256 ≠ syncedCurrencySlot.toU256 at ne
        rw [← syncedCurrencySlotU256_eq] at ne
        exact (congrArg U256.toNat (store.other _ ne)).trans (words.2 k)
      have cleared : syncedCurrency (nodeWorldN last) = 0 := by
        have eq := congrArg wordAddr (donateTStoreStep_const_eq apart member step "Currency" (Or.inr (Or.inl rfl)))
        change syncedCurrency (nodeWorldN last) = syncedCurrency post.start.state.world at eq
        rw [eq, v4_syncedCurrency_eq_tload, store.read]
        rfl
      have trans := (settle_query_transient query).trans (congrArg World.transientStorage world)
      have openStart : Unlocked (nodeWorldN n) := by
        intro locked
        apply unlocked
        change tload manager (nodeWorldN F) unlockedSlot = 0
        rw [← kept.2 unlockedSlot] at locked
        change ((resumed.start.state.world.transientStorage.getD manager .empty).get _).toNat = 0 at locked
        rwa [trans] at locked
      have enough' : syncedReserve F.start.state.world ≤ bal.toNat := by
        rwa [v4_syncedReserve_eq_tload]
      have paidNat : paid.toNat = bal.toNat - syncedReserve F.start.state.world := by
        rw [paidToken, toNat_sub_of_le enough, v4_syncedReserve_eq_tload]
      refine ⟨paid, _, small, openStart, before, step, member, cleared, ?_, ?_, (terminal_node_facts run).2.2, result⟩
      · intro c
        rw [paidNat]
        apply settle_token_credit frame query world kept _ nz cleared enough'
        simp only [tok, mgr]
      · intro c
        change pendingOf c F.start.context (nodeSpawn site) = 0
        rw [query.spawn]
        exact syncQuery_pending query frame.runsAs c

/-- A settlement's terminal posting pays exactly for its increase in the book. -/
theorem SettlementPosting.segment {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node} {S : List Bytes} {G : Ghost}
    {target cur : Address} {paid : U256} {before : World}
    (effect : SettlementPosting F n m prev (S ++ segPreN n m) target cur paid before)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n)) (rel : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  let T := S ++ segPreN n m
  obtain ⟨extended, entryBook⟩ := extend_segment_book_of_words fresh parse rel (WordsEq.refl _)
  obtain ⟨count, lock, kept, nonzero, outside⟩ := effect.funding.accounting apart
  have afterPersistent (k : Nat) : sload manager (nodeWorldN m) k = sload manager before k := by
    unfold sload
    rw [effect.posted.state]
  have persistent (k : Nat) := (afterPersistent k).trans (effect.funding.persistent k)
  have afterUnlocked : Unlocked (nodeWorldN m) := by
    intro h
    apply effect.unlocked
    rw [← lock, show unlockedSlot = stringSlot "Unlocked" from rfl,
      ← donateTStoreStep_const_eq apart effect.observed effect.posted "Unlocked" (Or.inl rfl)]
    exact h
  refine ⟨_, relOn_sload persistent extended, ⟨?_, ?_, fun h => (effect.unlocked h).elim,
    fun _ h => (afterUnlocked h).elim, fun _ _ => afterUnlocked, ?_, ?_, fun k _ _ => persistent k⟩⟩
  · intro c
    have signed : paid.toInt = paid.toNat := toInt_of_toNat_lt (by have := effect.bound; omega)
    have sum := accountDelta_signed_sum apart effect.observed effect.posted c
    rw [signed, Int.cast_natCast] at sum
    have bookChange : book T (nodeWorldN m) (extendGhost S G) c =
        book T before (extendGhost S G) c + (if cur = c then (paid.toNat : ℚ) else 0) := by
      unfold book claimBalance protocolFeesAccrued
      simp only [afterPersistent, sum, add_assoc, T]
    rw [effect.incoming c, effect.credit c]
    simp only [effect.terminal, pendingOf, openedAllow, Int.cast_zero, Nat.cast_zero, add_zero]
    change book T _ _ c ≤ _
    rw [bookChange, book_kept_deltas effect.funding.persistent kept, entryBook c]
  · intro c nonzeroCurrency atEnd
    exact (nonzeroCurrency (atEnd.symm.trans effect.cleared)).elim
  · have old := nonzeroDeltas_extend (S' := T) (fun _ hx => List.mem_append_left _ hx)
        (fun x hx notOld => fresh x ((List.mem_append.mp hx).resolve_left notOld) notOld)
    rw [← count, ← old, ← nonzero]
    exact donateTStoreStep_count apart effect.observed effect.posted
  · intro k hk unattributed
    exact ⟨persistent k, (donateTStoreStep_frame effect.observed effect.posted hk unattributed).trans (outside k hk unattributed)⟩

/-- Both public settlement selectors satisfy every segment accounting rule. -/
theorem segmentRulesAt_settlement {F : Frame.Run.Node}
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x11da60b4 ∨
      managerSelectorWord F.start.context = Nat.toU256 0x3dd45adb) : SegmentRulesAt F := by
  intro S prev n m G frame finished _ sized start finish _ _ code apart fresh parse rel
  cases flag : IsCallNode m with
  | true => exact settlement_call_segment frame finished sized entry start finish flag code fresh parse rel
  | false =>
    obtain ⟨_, _, effect⟩ := settlement_terminal_posting frame finished sized entry start finish flag code apart
    exact effect.segment apart fresh parse rel

end Blanc.V4.Proof
