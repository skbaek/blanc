import Blanc.Uniswap.V4.Proof.DeltaPosting
import Blanc.Uniswap.V4.Proof.SegmentParseInput

/-!
# A chain of delta postings, and a segment that only posts

`DeltaPosting` reads one `_accountDelta` step in the interface's terms. An operation's tail posts
several: `_accountPoolBalanceDelta` posts to one target in a pool's two currencies, and `swap` and
`modifyLiquidity` run it for the hook and for the caller. This module composes the steps
(`Postings`) and states what a chain does to the manager's words: the persistent words, the three
other transient constants and every unattributed transient word are kept, the count moves with
the number of nonzero deltas, and for each currency the touched deltas move by the signed sum of
the amounts posted in it (`postedSum`).

`posting_segment_effect` is the segment rule for a segment that only posts, from an unlocked
start: the after-hook segment of a swap or a liquidity change, where the amounts posted are what
the resumed after-hook left unposted.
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

/-- The signed sum of the amounts a chain posts in currency `c`. -/
def postedSum (L : List Posting) (c : Address) : ℚ :=
  (L.map fun p => if p.cur = c then (p.amount.toInt : ℚ) else 0).sum

theorem Postings.append {w mid w' : World} {L L' : List Posting} (first : Postings w L mid)
    (second : Postings mid L' w') : Postings w (L ++ L') w' := by
  induction L generalizing w with
  | nil => cases first; exact second
  | cons p rest ih =>
    obtain ⟨u, step, tail⟩ := first
    exact ⟨u, step, ih tail⟩

theorem postedSum_append (L L' : List Posting) (c : Address) :
    postedSum (L ++ L') c = postedSum L c + postedSum L' c := by
  unfold postedSum
  rw [List.map_append, List.sum_append]

/-- A chain of postings keeps the persistent state. -/
theorem Postings.state {w w' : World} {L : List Posting} (posted : Postings w L w') : w'.state = w.state := by
  induction L generalizing w with
  | nil => cases posted; rfl
  | cons p rest ih =>
    obtain ⟨mid, step, tail⟩ := posted
    exact (ih tail).trans step.state

/-- A chain of postings keeps every persistent word of the manager. -/
theorem Postings.sload {w w' : World} {L : List Posting} (posted : Postings w L w') (k : Nat) :
    sload manager w' k = sload manager w k := by
  unfold Blanc.Chain.sload
  rw [posted.state]

/-- A chain of listed postings keeps the lock, the synced currency and the saved reserve. -/
theorem Postings.const {T : List Bytes} (apart : PreApart (T ++ constantPres)) {w w' : World}
    {L : List Posting} (posted : Postings w L w') (listed : PostingsListed T L) (s : String)
    (name : s = "Unlocked" ∨ s = "Currency" ∨ s = "ReservesOf") :
    tload manager w' (stringSlot s) = tload manager w (stringSlot s) := by
  induction L generalizing w with
  | nil => cases posted; rfl
  | cons p rest ih =>
    obtain ⟨mid, step, tail⟩ := posted
    exact (ih tail fun q hq => listed q (List.mem_cons_of_mem _ hq)).trans
      (deltaPosting_const_eq apart (listed p List.mem_cons_self) step s name)

/-- A chain of listed postings keeps every unattributed transient word. -/
theorem Postings.frame {T : List Bytes} {w w' : World} {L : List Posting} (posted : Postings w L w')
    (listed : PostingsListed T L) {k : Nat} (lt : k < 2 ^ 256) (free : ¬ Attributed (T ++ constantPres) k) :
    tload manager w' k = tload manager w k := by
  induction L generalizing w with
  | nil => cases posted; rfl
  | cons p rest ih =>
    obtain ⟨mid, step, tail⟩ := posted
    exact (ih tail fun q hq => listed q (List.mem_cons_of_mem _ hq)).trans
      (deltaPosting_frame (listed p List.mem_cons_self) step lt free)

/-- Across a chain of listed postings the count moves with the number of nonzero touched deltas. -/
theorem Postings.count {T : List Bytes} (apart : PreApart (T ++ constantPres)) {w w' : World}
    {L : List Posting} (posted : Postings w L w') (listed : PostingsListed T L) :
    ((deltaCount w' : Int) - (deltaCount w : Int)) % 2 ^ 256 =
      ((nonzeroDeltas T w' : Int) - (nonzeroDeltas T w : Int)) % 2 ^ 256 := by
  induction L generalizing w with
  | nil => cases posted; rw [Int.sub_self, Int.sub_self]
  | cons p rest ih =>
    obtain ⟨mid, step, tail⟩ := posted
    have first := deltaPosting_count apart (listed p List.mem_cons_self) step
    have later := ih tail fun q hq => listed q (List.mem_cons_of_mem _ hq)
    calc ((deltaCount w' : Int) - (deltaCount w : Int)) % 2 ^ 256
      _ = (((deltaCount w' : Int) - (deltaCount mid : Int)) +
            ((deltaCount mid : Int) - (deltaCount w : Int))) % 2 ^ 256 := by ring_nf
      _ = ((((deltaCount w' : Int) - (deltaCount mid : Int)) % 2 ^ 256) +
            (((deltaCount mid : Int) - (deltaCount w : Int)) % 2 ^ 256)) % 2 ^ 256 := Int.add_emod _ _ _
      _ = ((((nonzeroDeltas T w' : Int) - (nonzeroDeltas T mid : Int)) % 2 ^ 256) +
            (((nonzeroDeltas T mid : Int) - (nonzeroDeltas T w : Int)) % 2 ^ 256)) % 2 ^ 256 := by
        rw [later, first]
      _ = (((nonzeroDeltas T w' : Int) - (nonzeroDeltas T mid : Int)) +
            ((nonzeroDeltas T mid : Int) - (nonzeroDeltas T w : Int))) % 2 ^ 256 := (Int.add_emod _ _ _).symm
      _ = ((nonzeroDeltas T w' : Int) - (nonzeroDeltas T w : Int)) % 2 ^ 256 := by ring_nf

/-- Across a chain of listed postings the touched deltas of `c` move by the amounts posted in it. -/
theorem Postings.deltaSum {T : List Bytes} (apart : PreApart (T ++ constantPres)) {w w' : World}
    {L : List Posting} (posted : Postings w L w') (listed : PostingsListed T L) (c : Address) :
    ((deltaAccountsOf T c).map fun x => (delta w' x c : ℚ)).sum =
      ((deltaAccountsOf T c).map fun x => (delta w x c : ℚ)).sum + postedSum L c := by
  induction L generalizing w with
  | nil =>
    cases posted
    exact (add_zero _).symm
  | cons p rest ih =>
    obtain ⟨mid, step, tail⟩ := posted
    have first := accountDelta_signed_sum apart (listed p List.mem_cons_self) step c
    have later := ih tail fun q hq => listed q (List.mem_cons_of_mem _ hq)
    rw [later, first]
    unfold postedSum
    rw [List.map_cons, List.sum_cons]
    ring

/-- **The book across a chain of listed postings**: the same ghost stays related, and the book of
`c` moves by the amounts posted in `c`. -/
theorem Postings.book {T : List Bytes} (apart : PreApart (T ++ constantPres)) {w w' : World} {G : Ghost}
    {L : List Posting} (posted : Postings w L w') (listed : PostingsListed T L) (related : RelOn T w G) :
    RelOn T w' G ∧ ∀ c, book T w' G c = book T w G c + postedSum L c := by
  refine ⟨relOn_sload posted.sload related, fun c => ?_⟩
  unfold Blanc.V4.Proof.book
  rw [posted.deltaSum apart listed c]
  unfold claimBalance protocolFeesAccrued
  simp only [posted.sload]
  ring

/-- A slot with a typed store origin is attributed. -/
theorem StoreOrigin.attributed {T : List Bytes} {k : Nat} (origin : StoreOrigin T k) :
    Attributed (T ++ constantPres) k := by
  rcases origin with plain | ⟨x, member, offset, width, slot, -⟩
  · exact Or.inl plain
  · exact Or.inr ⟨x, List.mem_append_left _ member, offset, mem_slotOffsets width, slot⟩

/-- **A segment's tail of postings.** A world `W1` of the segment, with the manager's transient
words of the start, a ghost related to it over the extended list and its book (plus `extra`, what
the segment has computed and not posted there) at most the start's book; then a chain of listed
postings to the segment's end. From an unlocked start this is the segment's effect, when for every
currency the amounts posted, what the call at the end suspends and what it opens are covered by
`extra`, what the resumed after-hook left unposted and the credit, and the segment's persistent
writes have typed origins. -/
theorem posting_tail_effect {F n m : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {G G1 : Ghost} {W1 : World} {L : List Posting} {extra : Address → ℚ}
    (related1 : RelOn (S ++ segPreN n m) W1 G1)
    (book1 : ∀ c, book (S ++ segPreN n m) W1 G1 c + extra c ≤ book S (nodeWorldN n) G c)
    (transient1 : ∀ k, tload manager W1 k = tload manager (nodeWorldN n) k)
    (posted : Postings W1 L (nodeWorldN m)) (listed : PostingsListed (S ++ segPreN n m) L)
    (unlocked : Unlocked (nodeWorldN n))
    (amounts : ∀ c, postedSum L c + (pendingOf c F.start.context (nodeSpawn m) : ℚ) +
        (openedAllow c F.start.context (nodeSpawn m) : ℚ) ≤
      extra c + (pendingOf c F.start.context (startSpawnN prev) : ℚ) +
        creditStatic F prev n (nodeWorldN n) (nodeWorldN m) c)
    (persistent : ∀ k < 2 ^ 256, ¬ StoreOrigin (S ++ segPreN n m) k →
      sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k)
    (priceKept : ∀ key', poolPre key' ∈ S → sqrtPrice (nodeWorldN n) key' ≠ 0 →
      sqrtPrice (nodeWorldN m) key' ≠ 0)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n)) :
    RelOn (S ++ segPreN n m) (nodeWorldN m) G1 ∧ SegmentEffectStatic F S prev n m G G1 := by
  obtain ⟨relM, bookM⟩ := posted.book apart listed related1
  have const (s : String) (name : s = "Unlocked" ∨ s = "Currency" ∨ s = "ReservesOf") :
      tload manager (nodeWorldN m) (stringSlot s) = tload manager (nodeWorldN n) (stringSlot s) :=
    (posted.const apart listed s name).trans (transient1 _)
  have unlockedEnd : Unlocked (nodeWorldN m) := by
    unfold Unlocked unlockedSlot at unlocked ⊢
    rw [const "Unlocked" (Or.inl rfl)]
    exact unlocked
  refine ⟨relM, ⟨fun c => ?_, fun _ _ synced => Or.inl ⟨?_, ?_⟩,
    fun locked => False.elim (unlocked locked), fun _ locked => False.elim (unlockedEnd locked),
    fun _ _ => unlockedEnd, ?_, fun k lt free => ⟨persistent k lt fun origin => free origin.attributed, ?_⟩,
    persistent, priceKept⟩⟩
  · rw [bookM c]
    linarith [amounts c, book1 c]
  · rw [← synced]
    unfold syncedCurrency syncedCurrencySlot
    rw [const "Currency" (Or.inr (Or.inl rfl))]
  · unfold syncedReserve syncedReserveSlot
    exact const "ReservesOf" (Or.inr (Or.inr rfl))
  · have freshAll : FreshIn S (S ++ segPreN n m) (nodeWorldN n) := fun x hx old =>
      fresh x ((List.mem_append.mp hx).resolve_left old) old
    have start : nonzeroDeltas (S ++ segPreN n m) W1 = nonzeroDeltas S (nodeWorldN n) := by
      rw [← nonzeroDeltas_extend (fun x hx => List.mem_append_left _ hx) freshAll]
      unfold nonzeroDeltas
      exact congrArg List.length (List.filter_congr fun x _ => by rw [transient1])
    have counted : deltaCount W1 = deltaCount (nodeWorldN n) := transient1 _
    rw [← start, ← counted]
    exact posted.count apart listed
  · exact (posted.frame listed lt free).trans (transient1 k)

/-- **A segment that only posts.** From an unlocked start whose words are those of `W0`, a chain of
listed postings to the segment's end gives the extended ghost related there and the segment's
effect, when for every currency the amounts posted, what the call at the end suspends and what
it opens are covered by what the resumed after-hook left unposted and the credit. -/
theorem posting_segment_effect {F n m : Frame.Run.Node} {S : List Bytes} {prev : Option Frame.Run.Node}
    {G : Ghost} {W0 : World} {L : List Posting}
    (words : WordsEq (nodeWorldN n) W0) (posted : Postings W0 L (nodeWorldN m))
    (listed : PostingsListed (S ++ segPreN n m) L) (unlocked : Unlocked (nodeWorldN n))
    (amounts : ∀ c, postedSum L c + (pendingOf c F.start.context (nodeSpawn m) : ℚ) +
        (openedAllow c F.start.context (nodeSpawn m) : ℚ) ≤
      (pendingOf c F.start.context (startSpawnN prev) : ℚ) +
        creditStatic F prev n (nodeWorldN n) (nodeWorldN m) c)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G' := by
  obtain ⟨rel0, book0⟩ := extend_segment_book_of_words fresh parse related words
  exact ⟨extendGhost S G, posting_tail_effect (extra := fun _ => 0) rel0 (fun c => by rw [book0 c, add_zero])
    words.2 posted listed unlocked (fun c => by rw [zero_add]; exact amounts c)
    (fun k _ _ => (posted.sload k).trans (words.1 k))
    (fun key _ h => by unfold sqrtPrice slot0; rwa [(posted.sload _).trans (words.1 _)]) apart fresh⟩

end Blanc.V4.Proof
