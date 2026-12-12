import Blanc.Uniswap.V4.Proof.F3ProtocolSegment

/-! # Backing at a manager's call and return boundaries -/

namespace Blanc.V4.Proof

open Jaune Blanc.Lift Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PoolManager

/-- The balance and the saved token reserve protect the same amount. -/
def FitsSession (c : Address) (w : World) (balance : Nat) (due : ℚ) : Prop :=
  due ≤ balance ∧ (c ≠ 0 → syncedCurrency w = c → due ≤ (syncedReserve w : ℚ))

/-- The unwrapped protocol claim, pending hooks and remaining transfer allowance
are all carried by the same boundary witness. -/
structure SessionFunds (S : List Bytes) (c : Address) (w : World)
    (pending : Int) (margin balance total : Nat) : Prop where
  lock : LockFactsOn S w
  listed : feesPre c ∈ S
  counter : ProtocolCounter w c total
  books : ∃ G, RelOn S w G ∧ FitsSession c w balance
    (bookWithProtocol S w G c total + (pending : ℚ) + (margin : ℚ))

/-- The external facts used between two boundaries. A token fall spends
the innermost allowance. For ether the value at entry is already funded.
Neither branch makes any assumption about the manager's book. -/
def SegmentFunds (F : Frame.Run.Node) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node)
    (c : Address) (before after balA balB : Nat) : Prop :=
  if c = 0 then
    ∃ flight slack : Nat, before = flight + slack ∧ balA ≤ balB + flight ∧
      after = openedAllow 0 F.start.context (nodeSpawn m) ∧
      creditStatic F prev n (nodeWorldN n) (nodeWorldN m) 0 ≤ (slack : ℚ)
  else
    (∃ inner left outer : Nat, before = inner + outer ∧ left ≤ inner ∧
      after = left + outer + openedAllow c F.start.context (nodeSpawn m) ∧
      balA + left ≤ balB + inner) ∧
    ∀ s x, startSpawnN prev = some s → IsStaticBalanceQuery F.start.context c s →
      decodedWord? s.result = some x → x = balA

variable {F n m : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {c : Address} {w : World} {total margin balance : Nat} {pending : Int}

/-- Exact posted deltas and all listed obligations, including the part
of the protocol claim that cannot be read back from its low word. -/
theorem SessionFunds.obligations (funds : SessionFunds S c w pending margin balance total)
    {holders : Finset Address} {positions : Finset Pos}
    (listed : ∀ x ∈ listedPre c holders positions, x ∈ S) :
    SessionCount S w ∧ FitsSession c w balance
      (((Blanc.V4.obligations w c holders positions : ℚ) - (protocolFeesAccrued w c : ℚ) + total) +
        ((deltaAccountsOf S c).map fun a => (delta w a c : ℚ)).sum + pending + margin) := by
  obtain ⟨G, rel, bound, reserve⟩ := funds.books
  have le := obligations_add_deltas_le_book_on listed rel
  unfold bookWithProtocol at bound reserve
  rw [ite_eq_left funds.listed] at bound reserve
  refine ⟨⟨funds.lock.count, by rw [← funds.lock.count]; exact tload_lt _ _ _⟩, ?_, ?_⟩
  · linarith only [le, bound]
  · exact fun ne sync => by linarith only [le, reserve ne sync]

/-- At a locked reading with a word-sized balance, the projection is exact. -/
theorem SessionFunds.locked (funds : SessionFunds S c w 0 margin balance total)
    (locked : Locked w) (fits : balance < 2 ^ 256) :
    protocolFeesAccrued w c = total := by
  obtain ⟨G, rel, bound, _⟩ := funds.books
  have listed : ∀ x ∈ listedPre c ∅ ∅, x ∈ S := by
    intro x hx
    rw [listedPre, Finset.biUnion_empty, Finset.biUnion_empty, Finset.union_empty] at hx
    rcases Finset.mem_insert.mp hx with rfl | absent
    · exact funds.listed
    · exact (Finset.notMem_empty _ absent).elim
  have le := obligations_le_book_on listed rel (funds.lock.lockedZero locked)
  simp only [Blanc.V4.obligations, Finset.sum_empty, zero_add, add_zero] at le
  unfold bookWithProtocol at bound
  rw [ite_eq_left funds.listed, Int.cast_zero] at bound
  have small : (total : ℚ) ≤ balance := by linarith only [le, bound, Nat.cast_nonneg (α := ℚ) margin]
  have h : total ≤ balance := by exact_mod_cast small
  exact funds.counter.trans (Nat.mod_eq_of_lt (h.trans_lt fits))

private theorem FullSegmentBook.funded {G H J : Ghost} {next before after balA balB : Nat}
    (full : FullSegmentBook F S prev n m G H c total next)
    (eff : SessionEffect F S prev n m G J)
    (flow : SegmentFunds F prev n m c before after balA balB)
    (prior : FitsSession c (nodeWorldN n) balA (bookWithProtocol S (nodeWorldN n) G c total +
      ((pending + pendingOf c F.start.context (startSpawnN prev) : Int) : ℚ) + before)) :
    FitsSession c (nodeWorldN m) balB (bookWithProtocol (S ++ segPreN n m) (nodeWorldN m) H c next +
      ((pending + pendingOf c F.start.context (nodeSpawn m) : Int) : ℚ) + after) := by
  unfold FullSegmentBook at full
  unfold SegmentFunds at flow
  by_cases zero : c = 0
  · subst c
    rw [ite_eq_left rfl] at flow
    obtain ⟨flight, slack, rfl, bal, pays, credit⟩ := flow
    have init := prior.1
    rw [Nat.cast_add, ← add_assoc] at init
    refine ⟨?_, fun h => (h rfl).elim⟩
    have done := segment_backed_ether (F := F) (prev := prev) (n := n) (m := m)
      (uB := pending + pendingOf 0 F.start.context (nodeSpawn m))
      (flB := after) (slB := 0) full (by omega) (by omega) credit bal init
    rwa [Nat.cast_zero, add_zero] at done
  · rw [ite_eq_right zero] at flow
    obtain ⟨⟨inner, left, outer, initial, remaining, allowance, bal⟩, reply⟩ := flow
    have done := segment_backed_token zero full (eff.synced c)
      (uB := pending + pendingOf c F.start.context (nodeSpawn m))
      (tA := before) (tB := after) (balB := balB) (f := inner - left)
      (by omega) (by omega) (by omega) reply prior.1 (prior.2 zero)
    exact ⟨done.1, fun _ => done.2⟩

/-- The manager's deployed rule for any segment in a fixed history.
The successor retains the exact postings and the same list of tracked cells. -/
theorem SessionFunds.segment {before after balA balB : Nat}
    (funds : SessionFunds S c (nodeWorldN n)
      (pending + pendingOf c F.start.context (startSpawnN prev)) before balA total)
    (facts : FrameEntryFacts F) (frame : ManagerFrame F) (finished : Frame.rawFinished F.exit = true)
    (start : SegStartDone F prev n) (stop : SegEndN n m)
    (prior : PriorFrameHashes F n S) (keep : PriorCallsKeepUnlocked F prev n)
    (price : PriorKeepsPrice F n S) (starts : PriorStartsRelated F n)
    (apart : PreApart (S ++ constantPres)) (tracked : ∀ x ∈ segPreN n m, x ∈ S)
    (flow : SegmentFunds F prev n m c before after balA balB) :
    AccountedDeltas (S ++ segPreN n m) (nodeWorldN n) (nodeWorldN m) ∧
    KeepsPoolPrices S (nodeWorldN n) (nodeWorldN m) ∧
    ∃ next, ProtocolMove F S prev n m c total next ∧
      SessionFunds S c (nodeWorldN m) (pending + pendingOf c F.start.context (nodeSpawn m))
        after balB next := by
  obtain ⟨G, rel, bound⟩ := funds.books
  obtain ⟨sep, fresh, parse⟩ := trackedSegmentInputs (nodeWorldN n) apart tracked
  have static := allStaticProtectedKept F
  have code := facts.spineHasCode_core start.mem
  obtain ⟨_, _, eff⟩ := sessionRulesDone F S prev n m G frame finished static facts.frameSized_core
    start stop prior keep price starts facts.recipient code sep fresh parse rel
  obtain ⟨H, relH, all⟩ := session_protocol frame finished static facts.frameSized_core start stop
    prior keep price starts facts.recipient code sep fresh parse rel
  obtain ⟨next, move, counter, full⟩ := all c total funds.listed funds.counter
  have lock := funds.lock.of_segment (preApart_sub apart fun _ hx => List.mem_append_left _ hx)
    tracked eff.toSegmentEffectStatic
  have same := mem_fixed_append_segPreN tracked
  refine ⟨eff.deltas, eff.priceKept, next, move, lock, funds.listed, counter,
    H, relOn_congr (fun x => (same x).symm) relH, ?_⟩
  have result := full.funded eff flow bound
  unfold bookWithProtocol at result ⊢
  rw [book_congr same, ite_eq_left ((same _).mp funds.listed)] at result
  rwa [ite_eq_left funds.listed]

end Blanc.V4.Proof
