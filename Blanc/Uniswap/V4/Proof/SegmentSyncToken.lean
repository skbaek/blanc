import Blanc.Lift.UniswapV4.PoolManager.SyncBalanceQuery
import Blanc.Uniswap.V4.Proof.SegmentSyncDeployed
import Blanc.Uniswap.V4.Proof.SegmentQuietAccounting
import Blanc.Chain.DoneCallFacts
import Blanc.Lift.UniswapV4.PoolManager.WalkCore

/-! Accounting for the deployed ERC-20 sync balance query and its two reserve writes. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

theorem syncQuery_pending {site resumed mid : Frame.Run.Node} {ctx : CallContext} {tok bal : U256} {sp : Spawn}
    (query : SyncQuery site resumed mid ctx tok bal sp) (runs : RunsAs manager ctx = true) (c : Address) :
    pendingOf c ctx (some sp) = 0 := by
  have afterSwap : selBalanceOf ≠ selAfterSwap := by decide +kernel
  have afterLiq : ¬ (selBalanceOf = selAfterAdd ∨ selBalanceOf = selAfterRemove) := by decide +kernel
  simp only [pendingOf, pendingAmount, runs, Bool.true_eq_false, ↓reduceIte, query.selector,
    ite_eq_right afterSwap, ite_eq_right afterLiq]

theorem syncQuery_allowance {site resumed mid : Frame.Run.Node} {ctx : CallContext} {tok bal : U256} {sp : Spawn}
    (query : SyncQuery site resumed mid ctx tok bal sp) (c : Address) :
    openedAllow c ctx (some sp) = 0 := by
  by_cases zero : c = 0
  · simp only [openedAllow, zero, ↓reduceIte, query.value, ite_self, U256.toNat_zero]
  · simp only [openedAllow, zero, ↓reduceIte, transferAmount?, query.kind, query.static, Bool.true_eq_false,
      and_false, false_and, Option.getD_none]

/-- Classify a frame's segments when a single call separates two instruction ranges
without any further external call or frame exit. -/
theorem single_call_segments {F site resumed stop n m : Frame.Run.Node} {prev : Option Frame.Run.Node} {op : HaltOp}
    (frame : ManagerFrame F) (first : QuietPrefix F site) (call : IsCallNode site = true)
    (next : site.parentNext = some resumed) (post : QuietPrefix resumed stop)
    (run : SFunc.RunSpine cert stop (.last op) none) (start : SegStartDone F prev n)
    (finish : SegEndN n m) (code : ((nodeWorldN n).state.get manager).code.size ≠ 0) :
    (prev = none ∧ n = F ∧ m = site) ∨
    (prev = some site ∧ m = stop ∧ WordsEq (nodeWorldN n) (nodeWorldN resumed)) := by
  obtain ⟨last, noCall, _⟩ := terminal_node_facts run
  have atSite : site ∈ Frame.Run.spine F.run := first.suffix.subset (List.mem_of_getElem? (spine_zero site.run))
  have only (x : Frame.Run.Node) (hx : x ∈ Frame.Run.spine F.run) (hcall : IsCallNode x = true) : x = site := by
    have bound : (IsCallNode x || IsFinishNode x) = true := by rw [hcall, Bool.true_or]
    have loc := first.boundary hx bound
    rw [spine_of_parentNext_some next, List.mem_cons] at loc
    rcases loc with eq | beyond
    · exact eq
    · have final := post.boundary beyond bound
      rw [spine_of_parentNext_none last, List.mem_singleton] at final
      rw [final, noCall] at hcall
      cases hcall
  have endAt (hm : m ∈ Frame.Run.spine resumed.run) : m = stop := by
    have h := post.boundary hm finish.2.1
    rwa [spine_of_parentNext_none last, List.mem_singleton] at h
  rcases start with ⟨rfl, rfl⟩ | ⟨c, rfl, mem, ran, nr⟩ | ⟨rfl, mem, done⟩
  · left
    refine ⟨rfl, rfl, ?_⟩
    have loc := first.boundary finish.1 finish.2.1
    by_contra ne
    rcases finish.2.2.2 site atSite loc (Ne.symm ne) with quiet | ⟨eq, _⟩
    · rw [call, Bool.true_or] at quiet
      cases quiet
    · rw [eq, managerFrame_entry_not_call frame] at call
      cases call
  · have eq := only c mem (isRanCall_isCallNode ran).1
    subst c
    obtain rfl := Option.some.inj (nr.symm.trans next)
    exact Or.inr ⟨rfl, endAt finish.1, .refl _⟩
  · have eq := only n mem (by
      unfold IsDoneCall at done
      unfold IsCallNode
      cases h : n.head <;> rw [h] at done <;> first | rfl | cases done)
    subst n
    have loc := finish.1
    rw [spine_of_parentNext_some next, List.mem_cons] at loc
    have forward := loc.resolve_left (fun eq => by
      subst m
      have h := finish.2.2.1 rfl
      rw [done] at h
      cases h)
    have keep := parentNext_done_keeps done next (protected_of_code code)
    exact Or.inr ⟨rfl, endAt forward, WordsEq.of_kept keep⟩

/-- Reaching a balance query before any manager word changes preserves the accounting
relation and opens zero allowance. -/
theorem balance_query_entry_effect {F site resumed mid : Frame.Run.Node} {tok bal : U256} {sp : Spawn}
    {S : List Bytes} {G : Ghost} (frame : ManagerFrame F)
    (world : site.start.state.world = F.start.state.world)
    (query : SyncQuery site resumed mid F.start.context tok bal sp)
    (fresh : FreshZero S (segPreN F site) (nodeWorldN F))
    (parse : ParseZero S (S ++ segPreN F site) (nodeWorldN F)) (rel : RelOn S (nodeWorldN F) G) :
    ∃ G', RelOn (S ++ segPreN F site) (nodeWorldN site) G' ∧ SegmentEffectStatic F S none F site G G' := by
  have eq : WordsEq (nodeWorldN F) (nodeWorldN site) := by
    change WordsEq F.start.state.world site.start.state.world
    rw [world]
    exact .refl _
  exact quiet_segment_effect eq (fun _ => le_refl 0)
    (fun c => by rw [query.spawn]; exact syncQuery_pending query frame.runsAs c)
    (fun c => by rw [query.spawn]; exact syncQuery_allowance query c) fresh parse rel

/-- Every segment of a successfully dispatched sync, including the static balance query
and the continuation after either an immediate or a running token call. -/
theorem segmentRulesAt_sync {F : Frame.Run.Node}
    (sel : managerSelectorWord F.start.context = Nat.toU256 0xa5841194) : SegmentRulesAt F := by
  let tok := Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0)
  intro S prev n m G frame finished static sized start finish pri keep code apart fresh parse rel
  rcases manager_sync_path frame finished sized sel with ⟨stop, run, pre, store⟩ |
      ⟨nz, clean, call, pre, run, cx, stack, mem, world⟩
  · exact sync_native_segment run pre store S prev n m G frame finished static sized start finish pri keep code apart fresh parse rel
  · obtain ⟨site, resumed, mid, stop, bal, sp, w, first, siteWorld, query, tail, halt, currency, reserve⟩ :=
      sync_query_path frame finished nz clean pre run cx stack mem world
    have callFlag := (callNode_resumed_kind query.spawn query.next).1
    rcases single_call_segments frame first callFlag query.next (query.tail.trans tail) halt start finish code with
      ⟨rfl, hn, hm⟩ | ⟨rfl, hm, kept⟩
    · subst n
      subst m
      exact balance_query_entry_effect frame siteWorld query fresh parse rel
    · subst m
      have preserved : WordsEq (nodeWorldN n) (nodeWorldN mid) := by
        change WordsEq _ mid.start.state.world
        rw [query.world]
        exact kept
      have words : SyncWords (nodeWorldN n) (nodeWorldN stop) := by
        refine ⟨fun k => ?_, fun k hk offCurrency offReserve => ?_⟩
        · have eq := congrArg (fun s : State => ((s.get manager).storage.get k.toU256).toNat)
            (reserve.state.trans currency.state)
          exact eq.trans (preserved.1 k)
        · have off₁ := sync_key_ne hk (hashSlot_lt _ _) offCurrency
          have off₂ := sync_key_ne hk (hashSlot_lt _ _) offReserve
          change k.toU256 ≠ syncedCurrencySlot.toU256 at off₁
          change k.toU256 ≠ syncedReserveSlot.toU256 at off₂
          rw [← syncedCurrencySlotU256_eq] at off₁
          rw [← syncedReserveSlotU256_eq] at off₂
          exact (congrArg U256.toNat ((reserve.other _ off₂).trans (currency.other _ off₁))).trans (preserved.2 k)
      have cur : syncedCurrency (nodeWorldN stop) = tok.toAddress := by
        rw [v4_syncedCurrency_eq_tload]
        exact congrArg U256.toAddress ((reserve.other _ transient_slots_pairwise_ne.1).trans currency.read)
      have saved : syncedReserve (nodeWorldN stop) = bal.toNat := by
        rw [v4_syncedReserve_eq_tload]
        exact congrArg U256.toNat reserve.read
      have startSp : startSpawnN (some site) = some sp := query.spawn
      refine words.segment apart fresh parse rel (sync_stop_facts halt).2.2
        (fun c => by rw [startSp]; exact syncQuery_pending query frame.runsAs c) ?_ ?_
      · intro c
        unfold creditStatic
        simp only [Option.some_ne_none, and_false, false_and, ↓reduceIte, zero_add]
        split
        · rename_i h
          have no : ¬ IsStaticBalanceQuery F.start.context c sp := fun q =>
            h.2.2 (cur.trans (query.token.symm.trans q.1.2.2.1))
          simp only [startSp, query.decoded, ite_eq_right no, le_refl]
        · exact le_refl _
      · intro c _ eq
        refine ⟨sp, bal.toNat, startSp, ⟨⟨frame.runsAs, query.kind, query.token.trans (cur.symm.trans eq),
          query.selector, ?_⟩, query.static⟩, query.decoded, saved⟩
        rw [query.account, eq_of_beq frame.runsAs]

end Blanc.V4.Proof
