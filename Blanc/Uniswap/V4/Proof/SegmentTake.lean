import Blanc.Lift.UniswapV4.PoolManager.TakeEntry
import Blanc.Uniswap.V4.Proof.SegmentCollectProtocolFees

/-! Segment accounting after a public withdrawal's external transfer. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- Every withdrawal segment that starts at the transfer's return satisfies the
accounting rule. This includes children that finish immediately at their entry. -/
theorem take_resumed_segment {F n m : Frame.Run.Node} {prev : Option Frame.Run.Node} {S : List Bytes} {G : Ghost}
    (frame : ManagerFrame F) (fin : Frame.rawFinished F.exit = true) (sized : FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x0b0d9c09)
    (start : SegStartDone F prev n) (previous : prev ≠ none)
    (finish : SegEndN n m) (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n)) (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  obtain ⟨out, sf, raw⟩ : ∃ out sf, F.exit = .ok (.finished out sf) := by
    obtain ⟨e, eq⟩ := rawFinished_ok fin
    rw [eq] at fin
    cases e with
    | finished out sf => exact ⟨out, sf, eq⟩
    | reverted | halted => cases fin
  obtain ⟨site, resumed, prefixPath, next, tail⟩ := manager_take_call_path frame raw sized entry
  obtain ⟨_, physical, member, call, _, sp, spawn, _, _, _, native, token⟩ :=
    manager_take_message frame raw sized entry
  have same := transfer_only_call prefixPath next tail member call
  subst physical
  have pend (c : Address) : pendingOf c F.start.context (nodeSpawn site) = 0 := by
    rw [spawn]
    apply currency_transfer_pending
    by_cases zero : (Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0)).toAddress = 0
    · exact Or.inl (native zero).2.2
    · exact Or.inr (token zero).2.2.1
  have post (nx : Frame.Run.Node) (hn : site.parentNext = some nx) : PostCallQuiet nx :=
    (Option.some.inj (next.symm.trans hn)) ▸ tail
  rcases start with ⟨noPrev, _⟩ | ⟨c, rfl, inFrame, ran, after⟩ | ⟨rfl, inFrame, done⟩
  · exact (previous noPrev).elim
  · have same := transfer_only_call prefixPath next tail inFrame (isRanCall_isCallNode ran).1
    subst c
    exact quiet_resumed_segment post (Or.inr after) finish code fresh parse related (fun c => (pend c).ge)
  · have same := transfer_only_call prefixPath next tail inFrame (isDoneCall_isCall done)
    subst n
    exact quiet_resumed_segment post (Or.inl ⟨rfl, done⟩) finish code fresh parse related (fun c => (pend c).ge)

end Blanc.V4.Proof
