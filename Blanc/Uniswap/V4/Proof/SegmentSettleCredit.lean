import Blanc.Lift.UniswapV4.PoolManager.SettlePosting
import Blanc.Uniswap.V4.Proof.SegmentSyncToken
import Blanc.Chain.StaticCallFacts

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

end Blanc.V4.Proof
