import Blanc.Uniswap.V4.Proof.WithdrawalRunSubscribed
import Blanc.Lift.UniswapV4.PositionManager.NotifyQuiet
import Blanc.Uniswap.V4.Headline.WithdrawalCall
import Blanc.Lift.CallKeepSite

/-!
# What a subscribed withdrawal kept is what its removal leg kept

The subscribed request is `multicall([unsubscribe(t), removal])` (`Lp.SubscribedCalls`). The
withdrawal's conclusion reads, from what the transaction's call kept, the position manager's calls
of the manager's `modifyLiquidity` and `take` (`liquidityCallsIn`, `takesIn`, so `paymentsIn`).
Here they are shown to be those of the removal leg alone (`Lp.selectedIn_subscribed`):

* the multicall frame makes no call but its two legs;
* `unsubscribe(t)`'s frame calls only the manager's `exttload` (which calls no one) and the
  subscriber's `notifyUnsubscribe` (`UnsubscribeCalls`), neither selecting `modifyLiquidity` or
  `take`; the subscriber's code is outside code and is not looked at, unless the subscriber is one
  of the two contracts, whose code makes no call on `notifyUnsubscribe`'s selector
  (`notifyMade_quiet`).
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasUnsubscribe (LockQuery NotifyMade UnsubscribeCalls notifyMade_quiet
  notify_packet notify_selector)

open Classical in
/-- **The position manager's calls of the manager selecting `sel`**, among the two contracts' own
calls in `items`, in order. `liquidityCallsIn` and `takesIn` are its two instances. -/
noncomputable def Lp.selectedIn (sel : Nat) (items : List Item) : List CallMade :=
  (callsAmong (ownCalls items)).filter fun c => decide (ByPosmToManager sel c.call)

theorem liquidityCallsIn_eq_selectedIn (run : Item) :
    liquidityCallsIn run = Lp.selectedIn selModifyLiquidity [run] := by
  rw [liquidityCallsIn, contractCalls_eq, Lp.selectedIn]

theorem takesIn_eq_selectedIn (run : Item) : takesIn run = Lp.selectedIn selTake [run] := by
  rw [takesIn, contractCalls_eq, Lp.selectedIn]

theorem ownCalls_append' (left right : List Item) :
    ownCalls (left ++ right) = ownCalls left ++ ownCalls right := by
  induction left with
  | nil => rw [List.nil_append, ownCalls, List.nil_append]
  | cons item rest ih =>
    cases item <;> simp only [List.cons_append, ownCalls, ih, List.append_assoc]

theorem keeping_append (follow : CallContext → Prop) (left right : List Item) :
    keeping follow (left ++ right) = keeping follow left ++ keeping follow right := by
  induction left with
  | nil => rw [List.nil_append, keeping, List.nil_append]
  | cons item rest ih =>
    cases item <;> simp only [List.cons_append, keeping, ih]

theorem Lp.selectedIn_append (sel : Nat) (left right : List Item) :
    Lp.selectedIn sel (left ++ right) = Lp.selectedIn sel left ++ Lp.selectedIn sel right := by
  unfold Lp.selectedIn
  rw [ownCalls_append', callsAmong, callsAmong, callsAmong, List.filterMap_append, List.filter_append]

/-- A list that makes no call keeps no own call. -/
theorem ownCalls_keeping_of_noCalls (follow : CallContext → Prop) {L : List Item}
    (h : CallsAre (calls L) []) : ownCalls (keeping follow L) = [] := by
  induction L with
  | nil => rw [keeping, ownCalls]
  | cons item rest ih =>
    cases item with
    | step b =>
      rw [keeping, ownCalls]
      exact ih h
    | call made inside after => exact h.elim

theorem Lp.selectedIn_cons (sel : Nat) (i : Item) (L : List Item) :
    Lp.selectedIn sel (i :: L) = Lp.selectedIn sel [i] ++ Lp.selectedIn sel L := by
  rw [← Lp.selectedIn_append, List.singleton_append]

theorem Lp.selectedIn_step (sel : Nat) (b : Frame.Running) (L : List Item) :
    Lp.selectedIn sel (.step b :: L) = Lp.selectedIn sel L := by
  unfold Lp.selectedIn
  rw [ownCalls]

theorem Lp.selectedIn_nil (sel : Nat) : Lp.selectedIn sel [] = [] := by
  unfold Lp.selectedIn
  rw [ownCalls]
  rfl

open Classical in
/-- A call that does not select `sel` contributes, if it ran one of the two contracts, what its
own calls select, and otherwise nothing. -/
theorem Lp.selectedIn_call_skip (sel : Nat) {made : Call} {K : List Item} {after : World}
    (skip : ¬ ByPosmToManager sel made) :
    Lp.selectedIn sel [.call made K after] =
      if Lp.Ours made.message.context then Lp.selectedIn sel K else [] := by
  unfold Lp.selectedIn
  rw [ownCalls, ownCalls, List.append_nil]
  split
  · simp only [callsAmong, List.filterMap_cons, List.filter_cons, skip, decide_false,
      Bool.false_eq_true, ↓reduceIte]
  · simp only [callsAmong, List.filterMap_cons, List.filterMap_nil, List.filter_cons, skip,
      decide_false, Bool.false_eq_true, ↓reduceIte, List.filter_nil]

/-- **No selected call in what was kept**: when no call among `L` selects `sel` from the position
manager, and each one into the two contracts made no call itself, nothing kept of `L` selects
`sel`. -/
theorem Lp.selectedIn_keeping_nil (sel : Nat) {L : List Item}
    (h : ∀ made inside after, Item.call made inside after ∈ L →
      ¬ ByPosmToManager sel made ∧ (Lp.Ours made.message.context → CallsAre (calls inside) [])) :
    Lp.selectedIn sel (keeping (fun _ => False) L) = [] := by
  induction L with
  | nil => rw [keeping, Lp.selectedIn_nil]
  | cons item rest ih =>
    have tail := ih fun made inside after mem => h made inside after (List.mem_cons_of_mem _ mem)
    cases item with
    | step b =>
      rw [keeping, Lp.selectedIn_step]
      exact tail
    | call made inside after =>
      obtain ⟨skip, quiet⟩ := h made inside after List.mem_cons_self
      rw [keeping, Lp.selectedIn_cons, tail, List.append_nil, Lp.selectedIn_call_skip _ skip]
      split
      · rename_i ours
        rw [if_neg (fun f => f)]
        split
        · unfold Lp.selectedIn
          rw [ownCalls_keeping_of_noCalls _ (quiet ours)]
          rfl
        · exact Lp.selectedIn_nil sel
      · rfl

/-- A call item is among a list's calls when it is in the list. -/
theorem mem_calls_of_mem {L : List Item} {made : Call} {inside : List Item} {after : World}
    (h : Item.call made inside after ∈ L) : Item.call made inside after ∈ calls L := by
  induction L with
  | nil => exact (List.not_mem_nil h).elim
  | cons item rest ih =>
    rcases List.mem_cons.mp h with same | later
    · subst same
      exact List.mem_cons_self
    · cases item with
      | step => exact ih later
      | call => exact List.mem_cons_of_mem _ (ih later)

/-- **Nothing `unsubscribe(t)`'s frame kept selects `modifyLiquidity` or `take`**: its own calls
are the lock query and the notification (`UnsubscribeCalls`), whose selectors are neither, and if
the notification runs either contract's code it makes no call (`notifyMade_quiet`). -/
theorem Lp.selectedIn_unsubscribe (sel : Nat) (lockSel : sel ≠ 0xf135baaa)
    (notifySel : sel ≠ 0xaf45dd14) {ctx : CallContext} {v : PositionManager.GasUnsubscribe.Vals}
    {inside : List Item} (calls1 : UnsubscribeCalls ctx v (calls inside))
    (plain : ∀ a, (a = manager ∨ a = Posm.addr) → ¬ ctx.block.rules.isPrecompile a) :
    Lp.selectedIn sel (keeping (fun _ => False) inside) = [] := by
  refine Lp.selectedIn_keeping_nil sel fun made inner after mem => ?_
  have seen := mem_calls_of_mem mem
  have row : ∃ row ∈ [LockQuery ctx, NotifyMade ctx v], row made inner := by
    rcases calls1 with both | lock
    · exact Blanc.Chain.CallView.CallsAre.row_of_mem both seen
    · obtain ⟨row, inRow, holds⟩ := Blanc.Chain.CallView.CallsAre.row_of_mem lock seen
      exact ⟨row, List.mem_cons.mpr (.inl (List.mem_singleton.mp inRow)), holds⟩
  obtain ⟨row, inRow, holds⟩ := row
  rcases List.mem_cons.mp inRow with rfl | inRow
  · obtain ⟨_, _, _, packet, quiet⟩ := holds
    refine ⟨fun role => lockSel ?_, fun _ => quiet⟩
    have sel' := role.2.2
    rw [packet, Blanc.Chain.calldataSelector_append_four (by rfl : ([0xf1, 0x35, 0xba, 0xaa] : Bytes).length = 4)]
      at sel'
    rw [← sel']
    decide +kernel
  · rw [List.mem_singleton] at inRow
    subst inRow
    obtain ⟨s, m1, grant, access, _, msg, _⟩ := holds
    have packet : made.message.context.calldata = [0xaf, 0x45, 0xdd, 0x14] ++ v.t.toBytes := by
      rw [msg]
      exact notify_packet m1 v
    have recipient : made.message.context.recipient = v.subWord.toAddress := by
      rw [msg]
      rfl
    refine ⟨fun role => notifySel ?_, fun ours => ?_⟩
    · have sel' := role.2.2
      rw [packet, notify_selector] at sel'
      exact sel'.symm
    · have code : made.message.context.code = PositionManager.code ∨
          made.message.context.code = PoolManager.code := by
        rcases ours with ⟨_, c⟩ | ⟨_, c⟩
        · exact .inr (c.trans PoolManager.code_eq_managerCode.symm)
        · exact .inl c
      have npre : ¬ ctx.block.rules.isPrecompile v.subWord.toAddress := by
        rw [← recipient]
        rcases ours with ⟨m, _⟩ | ⟨p, _⟩
        · exact plain _ (.inl m)
        · exact plain _ (.inr p)
      exact notifyMade_quiet ⟨s, m1, grant, access, by assumption, msg, by assumption⟩ npre code

/-- **What the subscribed bundle kept selects what its removal leg kept selects**, for a selector
other than the lock query's and the notification's: in what the multicall frame tried, the frame
makes only its two calls, the first (`unsubscribe(t)`, running the position manager) selecting
nothing (`Lp.selectedIn_unsubscribe`), the second the removal, which succeeded. -/
theorem Lp.selectedIn_subscribed (sel : Nat) (lockSel : sel ≠ 0xf135baaa)
    (notifySel : sel ≠ 0xaf45dd14) {outer : Call} {after : World} {v : PositionManager.GasUnsubscribe.Vals}
    {pre mid post inside1 inside2 : List Item} {q1 q2 : Frame.Running} {unsub removal : Call}
    {after1 after2 : World}
    (outerOurs : Lp.Ours outer.message.context) (outerSkip : ¬ ByPosmToManager sel outer)
    (unsubPosm : Lp.RunsPosm unsub.message.context) (removalPosm : Lp.RunsPosm removal.message.context)
    (preFree : CallsAre (calls pre) []) (midFree : CallsAre (calls mid) [])
    (postFree : CallsAre (calls post) [])
    (calls1 : UnsubscribeCalls unsub.message.context v (calls inside1))
    (plain : ∀ a, (a = manager ∨ a = Posm.addr) → ¬ unsub.message.context.block.rules.isPrecompile a)
    (removalOk : succeeded removal.result = true) :
    Lp.selectedIn sel [.call outer (keeping (fun _ => False)
        (pre ++ .step q1 :: .call unsub inside1 after1 ::
          (mid ++ .step q2 :: .call removal inside2 after2 :: post))) after] =
      Lp.selectedIn sel [(⟨removal, inside2, after2⟩ : CallMade).kept] := by
  have notManager : ∀ {c : Call}, Lp.RunsPosm c.message.context → ¬ ByPosmToManager sel c :=
    fun posm role => (by decide +kernel : Posm.addr ≠ manager) (posm.1.symm.trans role.2.1)
  have none : ∀ {L : List Item}, CallsAre (calls L) [] →
      Lp.selectedIn sel (keeping (fun _ => False) L) = [] := fun free =>
    Lp.selectedIn_keeping_nil sel fun _ _ _ mem => (by
      have seen := mem_calls_of_mem mem
      generalize calls _ = L' at free seen
      cases L' with
      | nil => exact (List.not_mem_nil seen).elim
      | cons i _ => cases i <;> exact free.elim)
  have unsubPart : Lp.selectedIn sel
      [.call unsub (if succeeded unsub.result then keeping (fun _ => False) inside1 else []) after1] = [] := by
    rw [Lp.selectedIn_call_skip _ (notManager unsubPosm), if_pos (.inr unsubPosm)]
    split
    · exact Lp.selectedIn_unsubscribe sel lockSel notifySel calls1 plain
    · exact Lp.selectedIn_nil sel
  rw [Lp.selectedIn_call_skip _ outerSkip, if_pos outerOurs, keeping_append, Lp.selectedIn_append,
    none preFree, List.nil_append, keeping, Lp.selectedIn_step, keeping, if_neg (fun f => f),
    Lp.selectedIn_cons, unsubPart, List.nil_append, keeping_append, Lp.selectedIn_append,
    none midFree, List.nil_append, keeping, Lp.selectedIn_step, keeping, if_neg (fun f => f),
    if_pos removalOk, Lp.selectedIn_cons, none postFree, List.append_nil]
  rfl

end Blanc.V4.Headline
