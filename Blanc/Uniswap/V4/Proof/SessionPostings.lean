import Blanc.Uniswap.V4.Proof.DeltaPosting
import Blanc.Uniswap.V4.Proof.SegmentParseInput

/-! # The individual postings of a manager segment

The witnesses preserve the checked steps as well as their sum. Persistent
writes, lock changes and reserve updates may surround the postings but
preserve the listed account deltas. A direct clear is tracked separately.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- One posting: `target`'s delta in `cur` moves by the signed word `amount`. -/
structure Posting where
  target : Address
  cur : Address
  amount : U256

/-- **A chain of postings** from `w` to `w'`, each a checked `_accountDelta` step. -/
def Postings : World → List Posting → World → Prop
  | w, [], w' => w' = w
  | w, p :: rest, w' =>
    ∃ mid, DonateTStoreStep manager (deltaSlotU256 p.target.toU256 p.cur.toU256) p.amount w mid ∧
      Postings mid rest w'

/-- Every nonzero posting's delta preimage is listed. -/
def PostingsListed (T : List Bytes) (L : List Posting) : Prop :=
  ∀ p ∈ L, p.amount ≠ 0 → deltaPre p.target p.cur ∈ T

/-- The world effect of a successful `clear`, including the count's zero-amount case. -/
structure ClearWorldEffect (target currency : Address) (w w' : World) : Prop where
  unlocked : Unlocked w
  persistent : ∀ k, sload manager w' k = sload manager w k
  oldDelta : tload manager w (hashSlot (deltaPre target currency) 0) < 2 ^ 127
  newDelta : tload manager w' (hashSlot (deltaPre target currency) 0) = 0
  count : ((deltaCount w' : Int) - (deltaCount w : Int)) % 2 ^ 256 =
    (-(if tload manager w (hashSlot (deltaPre target currency) 0) = 0 then 0 else 1) : Int) % 2 ^ 256
  other : ∀ k < 2 ^ 256, k ≠ hashSlot (deltaPre target currency) 0 → k ≠ countSlot →
    tload manager w' k = tload manager w k

/-- The stored count is exact, and the mathematical count fits the word. -/
def SessionCount (S : List Bytes) (w : World) : Prop :=
  deltaCount w = nonzeroDeltas S w ∧ nonzeroDeltas S w < 2 ^ 256

/-- The listed deltas are the same across the indicated part of a segment. -/
def DeltasKept (T : List Bytes) (w w' : World) : Prop :=
  ∀ x ∈ deltaPresOf T, tload manager w' (hashSlot x 0) = tload manager w (hashSlot x 0)

/-- Each segment preserves the listed cells, performs at most four checked
postings, or clears one named nonnegative credit. The empty chain covers
the first case. -/
inductive AccountedDeltas (T : List Bytes) (w w' : World) : Prop
  | posted {before after : World} {L : List Posting}
      (start : DeltasKept T w before) (steps : Postings before L after)
      (listed : PostingsListed T L) (bound : L.length ≤ 4) (finish : DeltasKept T after w')
  | cleared {target currency : Address} (listed : deltaPre target currency ∈ T)
      (effect : ClearWorldEffect target currency w w')

theorem AccountedDeltas.kept {T : List Bytes} {w w' : World} (same : DeltasKept T w w') :
    AccountedDeltas T w w' :=
  .posted (before := w) (after := w) (L := []) (fun _ _ => rfl) rfl
    (fun _ h => nomatch h) (by decide) same

theorem AccountedDeltas.single {T : List Bytes} {w mid last w' : World} {target cur : Address} {a : U256}
    (before : DeltasKept T w mid) (listed : a ≠ 0 → deltaPre target cur ∈ T)
    (step : DonateTStoreStep manager (deltaSlotU256 target.toU256 cur.toU256) a mid last)
    (finish : DeltasKept T last w') :
    AccountedDeltas T w w' := by
  refine .posted (after := last) (L := [⟨target, cur, a⟩]) before ⟨last, step, rfl⟩ ?_
    (show 1 ≤ 4 by decide) finish
  intro p hp
  obtain rfl := List.mem_singleton.mp hp
  exact listed

/-- Accounting for each listed account, in addition to the aggregate solvency rule. -/
structure SessionEffect (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node)
    (n m : Frame.Run.Node) (G G' : Ghost) : Prop extends SegmentEffectStatic F S prev n m G G' where
  deltas : AccountedDeltas (S ++ segPreN n m) (nodeWorldN n) (nodeWorldN m)

/-- The same premises as the solvency rule, retaining the posting witnesses. -/
def SessionRulesAt (F : Frame.Run.Node) : Prop :=
  ∀ (S : List Bytes) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node) (G : Ghost),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    SegStartDone F prev n → SegEndN n m →
    PriorFrameHashes F n S → PriorCallsKeepUnlocked F prev n → PriorKeepsPrice F n S →
    PriorStartsRelated F n → RecipientOK F.start →
    ((nodeWorldN n).state.get manager).code.size ≠ 0 →
    PreApart (S ++ segPreN n m ++ constantPres) →
    FreshZero S (segPreN n m) (nodeWorldN n) →
    ParseZero S (S ++ segPreN n m) (nodeWorldN n) →
    RelOn S (nodeWorldN n) G →
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G'

theorem SessionRulesAt.solvency {F : Frame.Run.Node} (rules : SessionRulesAt F) : SegmentRulesAt F := by
  intro S prev n m G frame ok static sized start stop prior keep price starts recipients code apart fresh parse related
  obtain ⟨G', rel, effect⟩ := rules S prev n m G frame ok static sized start stop prior keep price starts
    recipients code apart fresh parse related
  exact ⟨G', rel, effect.toSegmentEffectStatic⟩

end Blanc.V4.Proof
