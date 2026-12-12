import Blanc.Uniswap.V4.Proof.F3Protocol
import Blanc.Uniswap.V4.Proof.SolvencyCallCore
import Blanc.Uniswap.V4.Proof.SolvencySegmentCore

/-! # Protocol fees across successive manager segments

The low word is part of storage. The excess over that word is retained
when control passes to a hook, when a transfer resumes and when the
protocol collects its fees. Only the swap update can increase the excess.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- Outside the swap update, retain the excess and read the new low word. -/
def carryProtocol (w w' : World) (c : Address) (total : Nat) : Nat :=
  total - protocolFeesAccrued w c + protocolFeesAccrued w' c

theorem ProtocolCounter.carry {w : World} {c : Address} {total : Nat}
    (prior : ProtocolCounter w c total) (w' : World) :
    ProtocolCounter w' c (carryProtocol w w' c total) := by
  have div := Nat.mod_add_div total (2 ^ 256)
  unfold ProtocolCounter at prior ⊢
  have excess : total - protocolFeesAccrued w c = 2 ^ 256 * (total / 2 ^ 256) := by omega
  unfold carryProtocol
  rw [excess, Nat.add_comm, Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt (show protocolFeesAccrued w' c < 2 ^ 256 from sload_lt _ _ _)).symm

/-- Only an update of the deployed swap may add a whole word. The hook
segments keep the total. In particular a collection decreases the total
by exactly the fall of the stored word. -/
inductive ProtocolMove (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node)
    (n m : Frame.Run.Node) (c : Address) (total : Nat) : Nat → Prop where
  | other (sel : managerSelectorWord F.start.context ≠ Nat.toU256 0xf3cd914c) :
      ProtocolMove F S prev n m c total (carryProtocol (nodeWorldN n) (nodeWorldN m) c total)
  | hook (sel : managerSelectorWord F.start.context = Nat.toU256 0xf3cd914c)
      (same : ∀ a, protocolFeesAccrued (nodeWorldN m) a = protocolFeesAccrued (nodeWorldN n) a) :
      ProtocolMove F S prev n m c total total
  | swap {W Wev : World} {q : Blanc.CL.SwapParams} {res : Blanc.CL.SwapResult}
      {cur : Address} {L : List Posting}
      (sel : managerSelectorWord F.start.context = Nat.toU256 0xf3cd914c)
      (words : WordsEq (nodeWorldN n) W)
      (upd : SwapUpdateAt (S ++ segPreN n m) (frameKey F) W Wev q res cur)
      (posted : Postings Wev L (nodeWorldN m)) :
      ProtocolMove F S prev n m c total (total + if c = cur then res.amountToProtocol else 0)

/-- The same pending, transfer and settlement terms as the stored book.
The protocol's contribution is its entire mathematical claim at both ends. -/
def FullSegmentBook (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node)
    (n m : Frame.Run.Node) (G G' : Ghost) (c : Address) (total next : Nat) : Prop :=
  bookWithProtocol (S ++ segPreN n m) (nodeWorldN m) G' c next +
      (pendingOf c F.start.context (nodeSpawn m) : ℚ) +
      (openedAllow c F.start.context (nodeSpawn m) : ℚ) ≤
    bookWithProtocol S (nodeWorldN n) G c total +
      (pendingOf c F.start.context (startSpawnN prev) : ℚ) +
      creditStatic F prev n (nodeWorldN n) (nodeWorldN m) c

variable {F n m : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {G G' : Ghost} {c : Address} {total : Nat}

private theorem fullSegmentBook_of_carry (effect : SessionEffect F S prev n m G G')
    (seen : feesPre c ∈ S) (old : ProtocolCounter (nodeWorldN n) c total) :
    FullSegmentBook F S prev n m G G' c total (carryProtocol (nodeWorldN n) (nodeWorldN m) c total) := by
  have le : protocolFeesAccrued (nodeWorldN n) c ≤ total := Eq.trans_le old (Nat.mod_le _ _)
  unfold FullSegmentBook bookWithProtocol carryProtocol
  rw [ite_eq_left (List.mem_append_left _ seen), ite_eq_left seen, Nat.cast_add, Nat.cast_sub le]
  linarith only [effect.book c]

/-- One common choice of pool books for all currencies. Each segment takes
any prior unwrapped amount projecting to the word and hands its successor
to the next boundary. No bound on the number of earlier wraps is used. -/
theorem session_protocol (frame : ManagerFrame F) (ok : Frame.rawFinished F.exit = true)
    (static : AllStaticProtectedKept F) (sized : FrameSized F)
    (start : SegStartDone F prev n) (stop : SegEndN n m)
    (prior : PriorFrameHashes F n S) (keep : PriorCallsKeepUnlocked F prev n)
    (price : PriorKeepsPrice F n S) (starts : PriorStartsRelated F n)
    (recipients : RecipientOK F.start) (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G) :
    ∃ H, RelOn (S ++ segPreN n m) (nodeWorldN m) H ∧
      ∀ c total, feesPre c ∈ S → ProtocolCounter (nodeWorldN n) c total →
        ∃ next, ProtocolMove F S prev n m c total next ∧ ProtocolCounter (nodeWorldN m) c next ∧
          FullSegmentBook F S prev n m G H c total next := by
  by_cases sel : managerSelectorWord F.start.context = Nat.toU256 0xf3cd914c
  · obtain ⟨⟨H, rel, eff⟩, step⟩ := swapRulesAt_deployed sel S prev n m G frame ok static sized
      start stop prior keep price starts recipients code apart fresh parse related
    cases step with
    | unchanged same =>
      refine ⟨H, rel, fun a t seen old => ⟨t, .hook sel same, (same a).trans old, ?_⟩⟩
      have eq : carryProtocol (nodeWorldN n) (nodeWorldN m) a t = t := by
        unfold carryProtocol
        rw [same, Nat.sub_add_cancel (Eq.trans_le old (Nat.mod_le _ _))]
      have result := fullSegmentBook_of_carry eff seen old
      rw [eq] at result
      exact result
    | @updated W Wev q res cur L words upd pool distinct init posted listed amounts =>
      obtain ⟨rel0, book0⟩ := extend_segment_book_of_words fresh parse related words
      obtain ⟨H', rel', bound⟩ := upd.accounted apart pool distinct init rel0 posted listed
      refine ⟨H', rel', ?_⟩
      intro a t seen old
      have seen' : feesPre a ∈ S ++ segPreN n m := List.mem_append_left _ seen
      have same : protocolFeesAccrued W a = protocolFeesAccrued (nodeWorldN n) a := words.1 _
      have previous : ProtocolCounter W a t := same.trans old
      obtain ⟨counter, h⟩ := bound a t
        ((pendingOf a F.start.context (startSpawnN prev) : ℚ) +
          creditStatic F prev n (nodeWorldN n) (nodeWorldN m) a)
        ((pendingOf a F.start.context (nodeSpawn m) : ℚ) +
          (openedAllow a F.start.context (nodeSpawn m) : ℚ))
        seen' previous (by linarith only [amounts a])
      refine ⟨_, .swap sel words upd posted, counter, ?_⟩
      unfold FullSegmentBook
      unfold bookWithProtocol at h ⊢
      rw [book0 a, ite_eq_left seen', ite_eq_left seen', same] at h
      rw [ite_eq_left seen', ite_eq_left seen]
      linarith only [h]
  · obtain ⟨H, rel, eff⟩ := sessionRulesDone F S prev n m G frame ok static sized start stop prior keep
      price starts recipients code apart fresh parse related
    exact ⟨H, rel, fun a t seen old =>
      ⟨_, .other sel, old.carry _, fullSegmentBook_of_carry eff seen old⟩⟩

end Blanc.V4.Proof
