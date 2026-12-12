import Blanc.Composition.Uniswap.V4.Proof.IntegrityBlockCarry
import Blanc.Composition.Uniswap.V4.Proof.IntegrityCodeHeld
import Blanc.Composition.Uniswap.V4.Proof.IntegrityCodeStays
import Blanc.Composition.Uniswap.V4.Proof.IntegrityDelegates
import Blanc.Composition.Uniswap.V4.Proof.IntegrityFrameRules
import Blanc.Composition.Uniswap.V4.Proof.IntegrityKeyFiled
import Blanc.Composition.Uniswap.V4.Proof.IntegrityManagerSide
import Blanc.Composition.Uniswap.V4.Proof.IntegrityManagerSpan
import Blanc.Composition.Uniswap.V4.Proof.IntegrityMulticallDelegates
import Blanc.Composition.Uniswap.V4.Proof.IntegrityRequestSpares
import Blanc.Composition.Uniswap.V4.Proof.IntegritySelfCalls
import Blanc.Composition.Uniswap.V4.Proof.IntegritySpanCarry
import Blanc.Composition.Uniswap.V4.Proof.IntegrityUnlockEntry
import Blanc.Composition.Uniswap.V4.Proof.IntegrityUnlockForwards

/-!
# Uniswap v4: a position stays as it is, and closed (`v4_position_kept`)

The two integrity statements of `Headline/Integrity.lean`, proved from the walks' deliverables and
the carry side's proved pieces:

* `v4_position_kept : v4_position_kept_headline`, by `v4_position_kept_of_pieces`: induction on
  the blocks after the reading, with the block carry (`blockCarryStatement`) from each block's end
  to the next;
* `v4_position_kept_throughout_proved : v4_position_kept_throughout`, by `closedAndSame_of_pieces`:
  the companion's carry over the withdrawal's span (`spanLanding`, `spanGood`).

The filed key both carries need is read off the reading, by the user's decision of 2026-12-11:
the reading includes a nonzero tick spacing for the position's pool key (`ExistsAtBlockEnd`; in
the companion it is proved, since 2026-12-12, from the liquidity read in `ReadAtBlockEnds`:
`spacing_ne_zero_of_read`), and that tick spacing is the field `KeyFiled` reads
(`keyFiled_of_poolKey`, `keyFiled_of_read`). No induction over the blocks before the reading
is owed, and the zero-address premise is asked from the reading on.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## The headline -/

/-- **The joining theorem: the pieces give `v4_position_kept_headline`.** From the walks'
deliverables (`PosmDelegatesToSelf`, `PosmFrameRules`) and the carry side's pieces (C1a
`PosmCodeHeldStatement`, C1 `CodeStaysStatement`, C3a `ManagerCallbackStatement`, C2
`BlockCarryStatement`), with the filed key read off the reading (`keyFiled_of_poolKey`), the
statement follows by induction on the blocks after the reading: the reading keeps the position,
the block carry takes it from each block's end to the next, the first conclusion is the invariant
at a block's end, and the second is the invariant there or the block carry's second part where a
call starts. -/
theorem v4_position_kept_of_pieces (delegates : PosmDelegatesToSelf) (rules : PosmFrameRules)
    (held : PosmCodeHeldStatement) (code : CodeStaysStatement) (callback : ManagerCallbackStatement)
    (carry : BlockCarryStatement) : v4_position_kept_headline := by
  intro hist freshAt posmFreshAt readAt t readIn readState forks placed observed kept slots callers
  let read := stateWorld readState
  have existing : ExistsAtBlockEnd hist readAt t read := ⟨⟨readIn, rfl⟩, observed⟩
  obtain ⟨keptBy, noPermit, noZero⟩ := kept
  have runs := code delegates hist freshAt posmFreshAt readAt forks placed
    (held hist freshAt posmFreshAt readAt forks placed)
  have callsBack := callback hist freshAt posmFreshAt readAt forks placed
  have filed : KeyFiled read t := keyFiled_of_poolKey rfl existing.2.2
  have step : ∀ (n : Nat) (inHist : n + 1 < hist.runs.length), readAt ≤ n →
      KeptAt hist read t (stateWorld (hist.runs[n]'(Nat.lt_of_succ_lt inHist)).post.state) →
      KeptAt hist read t (stateWorld hist.runs[n + 1].post.state) ∧
        NobodyNewIn hist read t [] (blockDid hist.runs[n + 1]) := by
    intro n inHist after before
    have member : hist.runs[n + 1] ∈ hist.runs.drop (readAt + 1) :=
      getElem_mem_drop inHist (Nat.succ_le_succ after)
    exact carry rules hist [] freshAt posmFreshAt readAt t read n inHist forks placed existing runs
      callsBack filed slots after (keptBy _ member) (noPermit _ member) (noZero _ member)
      (callers _ member) before
  have all : ∀ later : Nat, readAt ≤ later → ∀ inHist : later < hist.runs.length,
      KeptAt hist read t (stateWorld hist.runs[later].post.state) := by
    intro later le
    induction later, le using Nat.le_induction with
    | base =>
      intro inHist
      exact keptAt_read hist read t
    | succ n le ih =>
      intro inHist
      exact (step n inHist le (ih (Nat.lt_of_succ_lt inHist))).1
  refine ⟨fun later le laterInHist => (all later le laterInHist).1,
    fun later le laterInHist => (all later le laterInHist).2.2, ?_⟩
  intro later isLater laterInHist
  obtain ⟨n, rfl⟩ : ∃ n, later = n + 1 := ⟨later - 1, by omega⟩
  exact (step n laterInHist (by omega) (all n (by omega) (Nat.lt_of_succ_lt laterInHist))).2

/-! ## The companion -/

/-- **The code and callback facts over the span**, from the carry side's proved pieces (C1a, C1
and C3a, each over the blocks after the fresh contracts and over the withdrawal's block). -/
theorem spanCodeFacts {gasFigure : Lp.GasFigure} {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    (forks : UnderManagerForks hist) (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (sends : SendsAs gasFigure landing tx admitted held ask) (isRun : IsRunAs landing tx admitted execution) :
    (∀ blk ∈ hist.runs.drop (posmFreshAt + 1), PosmCodeRunsIn (blockDid blk)) ∧
      PosmCodeRunsIn (didSoFar landing ++ [attempt execution]) ∧
      (∀ blk ∈ hist.runs.drop (freshAt + 1), ManagerCallsBackToUnlocker (blockDid blk)) ∧
      ManagerCallsBackToUnlocker (didSoFar landing ++ [attempt execution]) := by
  have placed := readEnds.1
  have heldBlocks := posmCodeHeldStatement hist freshAt posmFreshAt readAt forks placed
  refine ⟨codeStaysStatement posmDelegatesToSelf hist freshAt posmFreshAt readAt forks placed heldBlocks,
    codeStaysInSpanStatement posmDelegatesToSelf gasFigure hist freshAt posmFreshAt readAt held ask landing
      tx admitted execution forks readEnds sends isRun heldBlocks
      (posmCodeHeldInSpanStatement gasFigure hist freshAt posmFreshAt readAt held ask landing tx admitted
        execution forks readEnds sends isRun),
    managerCallbackStatement hist freshAt posmFreshAt readAt forks placed,
    managerCallbackInSpanStatement gasFigure hist freshAt posmFreshAt readAt held ask landing tx admitted
      execution forks readEnds sends isRun⟩

/-- **The companion's conclusion from the proved pieces**: `ClosedAndSameThroughout` from the
companion's premises (with the admission `Sends` and `IsRun` share), the filed key read off the
reading (`keyFiled_of_read`), and no call from the zero address after the reading, with the carry
(`spanLanding`, `spanGood`) and the code facts proved. -/
theorem closedAndSame_of_pieces {gasFigure : Lp.GasFigure} {hist : History}
    {freshAt posmFreshAt readAt : Nat} {held : Holding} {ask : Ask} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {read : World} (forks : UnderManagerForks hist)
    (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held) (atRead : AtBlockEnd hist readAt read)
    (sends : SendsAs gasFigure landing tx admitted held ask) (isRun : IsRunAs landing tx admitted execution)
    (kept : KeptThroughout hist readAt landing execution read held.t)
    (noZero : NoCallFromZeroThroughout hist readAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) :
    ClosedAndSameThroughout hist readAt landing execution read held.t := by
  obtain ⟨runs, runsSpan, callsBack, callsBackSpan⟩ := spanCodeFacts forks readEnds sends isRun
  obtain ⟨inHist, readEq⟩ := atRead
  have filed : KeyFiled read held.t := by
    rw [readEq]
    exact keyFiled_of_read forks readEnds inHist (apart.1 inHist).1
  have landed := spanLanding posmFrameRules forks readEnds ⟨inHist, readEq⟩ isRun runs runsSpan callsBack
    callsBackSpan filed kept noZero apart
  have good := spanGood posmUnlockEntry posmUnlockForwards posmMulticallDelegates posmCallsSelfOutsideRows
    posmFrameRules posmRequestSpares forks readEnds ⟨inHist, readEq⟩ sends isRun runs runsSpan callsBack
    callsBackSpan filed kept noZero apart
  rw [← contractCalls_eq] at good
  exact ⟨landed.atLanding.1.1, landed.atLanding.1.2.2,
    ⟨landed.blocks.nobody, landed.nobody, fun c member out => (good c member out).1⟩,
    ⟨landed.blocks.same, landed.same, fun c member out => (good c member out).2.1⟩⟩

end Blanc.V4.Proof

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Proof

/-- **Uniswap v4: a position stays as it is, and closed.** `v4_position_kept_headline`, from the
proved pieces. -/
theorem v4_position_kept : v4_position_kept_headline :=
  v4_position_kept_of_pieces posmDelegatesToSelf posmFrameRules posmCodeHeldStatement codeStaysStatement
    managerCallbackStatement blockCarryStatement

/-- **Uniswap v4: a position stays as it is, and closed, up to its owner's withdrawal and inside
it.** `v4_position_kept_throughout`: `Sends` and `IsRun` speak of one admission
(`Sends.isRunAs`), and `closedAndSame_of_pieces` gives the conclusion. -/
theorem v4_position_kept_throughout_proved : v4_position_kept_throughout := by
  intro gasFigure hist freshAt posmFreshAt readAt held ask landing tx execution inHist read
    forks readEnds sends' isRun' kept noZero apart
  obtain ⟨_, sends, isRun⟩ := Sends.isRunAs sends' isRun'
  have atRead : AtBlockEnd hist readAt (stateWorld read) := ⟨inHist, rfl⟩
  exact closedAndSame_of_pieces (execution := execution) (read := stateWorld read)
    forks readEnds atRead sends isRun kept noZero apart

end Blanc.V4.Headline
