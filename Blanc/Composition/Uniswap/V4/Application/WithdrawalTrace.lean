import Blanc.Composition.Uniswap.V4.Application.SystemCalls
import Blanc.Composition.Uniswap.V4.Headline.WithdrawalPays

/-!
# Conduct of a withdrawal in the block immediately after the reading

For transaction 115, traces from both providers give the call targets in the
earlier transactions and inside the withdrawal. The system-call theorem covers
the block's other operations before the transaction.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-- No call in the observation, at any depth, ran the position manager. -/
def NoPositionManagerCalls (items : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere items →
    ¬ Lp.RunsPosm made.message.context

private theorem conductFromTrace {hist : History} {readAt : Nat}
    (landing : BlockInProgress hist) (execution : TopLevel.Execution) (held : Holding)
    (last : readAt + 1 = hist.runs.length) (quiet : SystemCodesQuiet hist)
    (earlier : NoPositionManagerCalls (txsDid landing))
    (outside : ∀ c ∈ contractCalls [attempt execution], ¬ Lp.Ours c.call.message.context →
      NoPositionManagerCalls c.inside)
    (senders : ∀ made inside after, Item.call made inside after ∈ everywhere [attempt execution] →
      Lp.RunsPosm made.message.context → sentBy made = held.owner ∨ sentBy made = manager)
    (owner : held.owner ≠ 0) :
    (∀ read, OwnersSideQuietThroughoutAt hist readAt landing execution read held.t) ∧
      KeptAsReadThroughout hist readAt landing execution held ∧
      CallersApartThroughout hist readAt landing execution held ∧
      NoCallFromZeroThroughout hist readAt landing execution := by
  have before : NoPositionManagerCalls (didSoFar landing) :=
    everywhere_didSoFar landing (preDid_not_runsPosm landing quiet) earlier
  have noLater : hist.runs.drop (readAt + 1) = [] := by rw [last, List.drop_length]
  have span {P : List Item → Prop} (ofNoCalls : ∀ L, NoPositionManagerCalls L → P L) :
      OverWithdrawalSpan hist readAt landing execution P := by
    refine ⟨?_, ofNoCalls _ before, fun c hc h => ofNoCalls _ (outside c hc h)⟩
    intro blk member
    rw [noLater] at member
    contradiction
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro read
    exact span fun _ absent made inside after member posm => (absent made inside after member posm).elim
  · intro inHist
    constructor
    · exact span fun _ absent made inside after member posm => (absent made inside after member posm).elim
    · exact span fun _ absent made inside after member permit => absent made inside after member permit.1
  · intro inHist
    exact span fun _ absent made inside after member posm => (absent made inside after member posm).elim
  · refine ⟨⟨?_, fun made inside after member posm => (before made inside after member posm).elim⟩, ?_⟩
    · intro blk member
      rw [noLater] at member
      contradiction
    · intro made inside after member posm
      rcases senders made inside after member posm with h | h
      · exact h.symm ▸ owner
      · rw [h]
        decide

/-- When the owner reads the preceding block end, call observations suffice
for all three conduct premises. For calls that run the position manager in
the withdrawal itself, the observation gives their senders. -/
theorem withdrawalConduct_of_call_trace {hist : History} {readAt : Nat}
    (landing : BlockInProgress hist) (execution : TopLevel.Execution) (held : Holding)
    (last : readAt + 1 = hist.runs.length) (quiet : SystemCodesQuiet hist)
    (earlier : NoPositionManagerCalls (txsDid landing))
    (outside : ∀ c ∈ contractCalls [attempt execution], ¬ Lp.Ours c.call.message.context →
      NoPositionManagerCalls c.inside)
    (senders : ∀ made inside after, Item.call made inside after ∈ everywhere [attempt execution] →
      Lp.RunsPosm made.message.context → sentBy made = held.owner ∨ sentBy made = manager)
    (owner : held.owner ≠ 0) :
    KeptAsReadThroughout hist readAt landing execution held ∧
      CallersApartThroughout hist readAt landing execution held ∧
      NoCallFromZeroThroughout hist readAt landing execution :=
  (conductFromTrace landing execution held last quiet earlier outside senders owner).2

/-- The same observations give the owner's conduct for the payment theorem.
Storage separation is a separate premise, which call targets cannot establish. -/
theorem withdrawalPaysConduct_of_call_trace {hist : History} {posmFreshAt readAt : Nat}
    (landing : BlockInProgress hist) (execution : TopLevel.Execution) (held : Holding)
    (last : readAt + 1 = hist.runs.length) (quiet : SystemCodesQuiet hist)
    (earlier : NoPositionManagerCalls (txsDid landing))
    (outside : ∀ c ∈ contractCalls [attempt execution], ¬ Lp.Ours c.call.message.context →
      NoPositionManagerCalls c.inside)
    (senders : ∀ made inside after, Item.call made inside after ∈ everywhere [attempt execution] →
      Lp.RunsPosm made.message.context → sentBy made = held.owner ∨ sentBy made = manager)
    (owner : held.owner ≠ 0) (read : State)
    (apart : SlotsApartAsRead hist readAt landing held (attempt execution))
    (zeroCodeless : held.subscribed = true → ZeroCodelessInHistory hist posmFreshAt readAt) :
    OwnersSideQuietThroughoutAt hist readAt landing execution read held.t ∧
      SpanVirtuallyCertain hist posmFreshAt readAt landing execution held := by
  obtain ⟨span, _, callers, zero⟩ :=
    conductFromTrace landing execution held last quiet earlier outside senders owner
  exact ⟨span read, ⟨zero, apart⟩, callers, zeroCodeless⟩

end Blanc.V4.Headline
