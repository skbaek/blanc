import Blanc.Uniswap.V4.Proof.SegmentParseInput

/-!
# H0, the solvency step across one segment of a manager frame, at the world level (history part D7)

Goal `blanc-uniswap-line-v1`, unit hist-d7. The step from a boundary `a` to the next boundary `b`
inside one manager frame consumes the walk side's `SegmentRulesDone` (`SolvencyInterface.lean`).
This module proves the step **from the segment's effect**, given what the history says about the
two ends (`SegLink`: the hashed preimages and the two worlds) and about the scan and the balance
between them (the arguments of `segment_token`, `segment_ether`). It shows that every clause the
invariant needs is supplied by the walk clauses:

* **the ghost and the book**: `SegmentRulesDone` over the seeded preimages at `a` (the seeds first,
  so a segment's preimages append), with `PreApart` from the hash premise, `FreshZero` from H2 and
  the invariant's ghost; the book clause, the scan's bookkeeping (`effUnposted` moves by the resumed
  and the suspended after-hook amounts, `inProgress` by the opened allowance less the charged falls)
  and the premise's answer give I1 and I2 at `b`; the settle credit is paid from I2 at `a` and the
  query's reply (`segment_backed_token`);
* **the kept words**: a second instance of `SegmentRulesDone`, over what the manager hashed from `p`
  alone (the seeds that the manager did not hash read zero at `a`, so the ghost is related over it
  too: `relOn_restrict`), whose `frame` clause gives `UnattributedKept` at `b` in its seed-free form
  (the seeded instance's `frame` clause allows the segment to write a seed's words, so it alone
  cannot);
* **the lock facts**: `count` with H6 on both sides, `lockedKeeps` and `relock` with the fresh words
  (`segment_lockFacts`).

The stack's lock facts (`StackLocks`) and the manager's code at `b` are arguments here: they read
the scan's entries and the code, not the segment's effect (see the report for `StackLocks`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open Classical

/-! ## Lists of preimages -/

theorem preApart_sub {P Q : List Bytes} (h : PreApart P) (hsub : ∀ x ∈ Q, x ∈ P) : PreApart Q :=
  ⟨fun x hx y hy i hi j hj he => h.1 x (hsub x hx) y (hsub y hy) i hi j hj he,
    fun x hx i hi n hn => h.2 x (hsub x hx) i hi n hn⟩

/-- The hash premise to `q`, at a place `b ≤ q`, separates the seeded preimages and the constants. -/
theorem preApart_seeded {hist : History} {p q b : hist.Place} {L : Finset Bytes} (hs : HashesApart hist p q L)
    (hbq : b ≤ q) : PreApart (seeded hist p L b ++ constantPres) := by
  refine preApart_sub (P := spanPre manager hist p q ++ L.toList ++ constantPres) hs fun x hx => ?_
  unfold seeded at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
    · exact List.mem_append_left _ (List.mem_append_left _ (spanPre_mono manager hist hbq x hx))
  · exact List.mem_append_right _ hx

/-- The same, for what the manager hashed alone. -/
theorem preApart_span {hist : History} {p q b : hist.Place} {L : Finset Bytes} (hs : HashesApart hist p q L)
    (hbq : b ≤ q) : PreApart (spanPre manager hist p b ++ constantPres) :=
  preApart_sub (preApart_seeded hs hbq) fun x hx => by
    rcases List.mem_append.mp hx with hx | hx
    · exact List.mem_append_left _ (List.mem_append_right _ hx)
    · exact List.mem_append_right _ hx

/-- **What the manager hashed and the seeds it did not are fresh against what it hashed**: a seed
the manager has not hashed by `a` reads zero there (H2). -/
theorem freshIn_span_seeded {hist : History} {p q a : hist.Place} {L : Finset Bytes} (hr : ManagerRooted hist p)
    (hpa : p ≤ a) (haq : a ≤ q) (hs : HashesApart hist p q L) (hkept : UnattributedKept hist p a) :
    FreshIn (spanPre manager hist p a) (seeded hist p L a) (hist.world a) := by
  intro x hx hxa hxc j hj
  have hxL : x ∈ L.toList := by
    unfold seeded at hx
    rcases List.mem_append.mp hx with h | h
    · exact h
    · exact absurd h hxa
  exact freshZero_at hist p a q L hr hpa haq hs hkept x (List.mem_append_right _ hxL) hxa hxc j hj

/-- A ghost related over a list is related over a sublist whose extra preimages read zero, with the
old fields of the records the sublist does not parse zero. -/
theorem relOn_restrict {S S' : List Bytes} {w : World} {G : Ghost} (hsub : ∀ x ∈ S, x ∈ S')
    (hf : FreshIn S S' w) (hc : ParseZero S S' w) (h : RelOn S' w G) : RelOn S w G := by
  intro key hk
  have hk' := poolKeysOf_mono hsub key hk
  have := h key hk'
  rw [viewOn_extend hsub hf key, poolStoreOn_extend hsub hf hc hk'] at this
  exact this

/-- The seeds parse no nonzero old field of what the manager hashed. -/
theorem parseZero_span_seeded {hist : History} {p q a : hist.Place} {L : Finset Bytes} (haq : a ≤ q)
    (hs : HashesApart hist p q L) (origins : PersistentOriginsKept hist p a) :
    ParseZero (spanPre manager hist p a) (seeded hist p L a) (hist.world a) := by
  refine parseZero_of_storeOrigin hs (fun _ hx => hx) (fun x hx => List.mem_append_right _ hx) ?_ origins
  intro x hx
  unfold seeded at hx
  rcases List.mem_append.mp hx with hx | hx
  · exact List.mem_append_left _ (List.mem_append_right _ hx)
  · exact List.mem_append_left _ (List.mem_append_left _ (spanPre_mono manager hist haq x hx))

/-! ## What the history says about a segment's two ends -/

/-- **The two ends of a segment step** from `a` to `b`, the segment `n … m`: what the manager hashed
from `a` to `b` is what the segment's nodes hash, and the worlds are the nodes'. -/
structure SegLink (hist : History) (p : hist.Place) (a b : hist.Place) (n m : Frame.Run.Node) : Prop where
  le : a ≤ b
  span : spanPre manager hist p b = spanPre manager hist p a ++ segPreN n m
  worldA : hist.world a = nodeWorldN n
  worldB : hist.world b = nodeWorldN m

theorem SegLink.seeds {hist : History} {p a b : hist.Place} {n m : Frame.Run.Node} (h : SegLink hist p a b n m)
    (L : Finset Bytes) : seeded hist p L b = seeded hist p L a ++ segPreN n m := by
  unfold Blanc.V4.Proof.seeded
  rw [h.span, List.append_assoc]

/-- Typed write origins supply the old words for each newly recognized holder or pool.
Both lists used in the accounting proof extend by the hashes of the actual segment. -/
theorem SegLink.parseInputs {hist : History} {p q a b : hist.Place} {L : Finset Bytes}
    {n m : Frame.Run.Node} (h : SegLink hist p a b n m) (hbq : b ≤ q)
    (apart : HashesApart hist p q L) (origins : PersistentOriginsKept hist p a) :
    ParseZero (seeded hist p L a) (seeded hist p L a ++ segPreN n m) (nodeWorldN n) ∧
      ParseZero (spanPre manager hist p a) (spanPre manager hist p a ++ segPreN n m) (nodeWorldN n) := by
  rw [← h.seeds L, ← h.span, ← h.worldA]
  exact segment_parse_inputs h.le hbq apart origins

/-- The segment hypothesis's antecedents at a segment step, over the seeded preimages and over what
the manager hashed alone. -/
theorem SegLink.antecedents {hist : History} {p q a b : hist.Place} {L : Finset Bytes} {n m : Frame.Run.Node}
    (h : SegLink hist p a b n m) (hr : ManagerRooted hist p) (hpa : p ≤ a) (hbq : b ≤ q)
    (hs : HashesApart hist p q L) (hkept : UnattributedKept hist p a) :
    PreApart (seeded hist p L a ++ segPreN n m ++ constantPres) ∧
      FreshZero (seeded hist p L a) (segPreN n m) (nodeWorldN n) ∧
      PreApart (spanPre manager hist p a ++ segPreN n m ++ constantPres) ∧
      FreshZero (spanPre manager hist p a) (segPreN n m) (nodeWorldN n) := by
  have hab := h.le
  have hf := freshIn_seeded hr hpa hab hbq hs hkept
  refine ⟨?_, fun x hx hxa hxc j hj => ?_, ?_, fun x hx hxa hxc j hj => ?_⟩
  · rw [← h.seeds L]; exact preApart_seeded hs hbq
  · rw [← h.worldA]
    exact hf x (by rw [h.seeds L]; exact List.mem_append_right _ hx) hxa hxc j hj
  · rw [← h.span]; exact preApart_span hs hbq
  · rw [← h.worldA]
    have hxb : x ∈ spanPre manager hist p b := by rw [h.span]; exact List.mem_append_right _ hx
    exact freshZero_at hist p a q L hr hpa (le_trans hab hbq) hs hkept x
      (List.mem_append_left _ (spanPre_mono manager hist hbq x hxb)) hxa hxc j hj

/-! ## The kept words -/

/-- **The kept words across a segment**, from the `frame` clause of the instance over what the
manager hashed alone. -/
theorem segment_kept {hist : History} {p a b : hist.Place} {n m : Frame.Run.Node} (h : SegLink hist p a b n m)
    (ha : UnattributedKept hist p a)
    (hframe : ∀ k < 2 ^ 256, ¬ Attributed (spanPre manager hist p a ++ segPreN n m ++ constantPres) k →
      sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k ∧
        tload manager (nodeWorldN m) k = tload manager (nodeWorldN n) k) :
    UnattributedKept hist p b := by
  intro k hk hna
  rw [h.span] at hna
  obtain ⟨h1, h2⟩ := hframe k hk hna
  have hna' : ¬ Attributed (spanPre manager hist p a ++ constantPres) k := by
    rintro (hp | ⟨x, hx, j, hj, he⟩)
    · exact hna (Or.inl hp)
    · refine hna (Or.inr ⟨x, ?_, j, hj, he⟩)
      rcases List.mem_append.mp hx with hx | hx
      · exact List.mem_append_left _ (List.mem_append_left _ hx)
      · exact List.mem_append_right _ hx
  obtain ⟨k1, k2⟩ := ha k hk hna'
  rw [h.worldB, h1, h2, ← h.worldA]
  exact ⟨k1, k2⟩

/-- A segment preserves typed origins of nonzero words. A word outside all its possible
stores must have its old value and thus already had an origin in the shorter prefix. -/
theorem segment_origins {hist : History} {p a b : hist.Place} {n m : Frame.Run.Node}
    (h : SegLink hist p a b n m) (ha : PersistentOriginsKept hist p a)
    (hframe : ∀ k < 2 ^ 256, ¬ StoreOrigin (spanPre manager hist p a ++ segPreN n m) k →
      sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k) :
    PersistentOriginsKept hist p b := by
  intro k hk hn
  by_contra hno
  have he := hframe k hk (h.span ▸ hno)
  rw [h.worldB, he, ← h.worldA] at hn
  exact hno ((ha k hk hn).mono (spanPre_mono manager hist h.le))

/-! ## The lock facts -/

theorem tload_lt (a : Address) (w : World) (k : Nat) : tload a w k < 2 ^ 256 := by
  unfold tload; exact U256.toNat_lt _

/-- No nonzero touched delta: every touched delta word is zero. -/
theorem deltas_zero_of_count {S : List Bytes} {w : World} (h : nonzeroDeltas S w = 0) :
    ∀ x ∈ deltaPresOf S, tload manager w (hashSlot x 0) = 0 := fun x hx => by
  unfold nonzeroDeltas at h
  have := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp h) x hx
  rw [decide_eq_true_iff, not_not] at this
  exact this

/-- **The lock facts across a segment**, from `count`, `lockedKeeps` and `relock`. -/
theorem segment_lockFacts {hist : History} {p q a b : hist.Place} {L : Finset Bytes} {n m : Frame.Run.Node}
    (h : SegLink hist p a b n m) (hr : ManagerRooted hist p) (hpa : p ≤ a) (hbq : b ≤ q)
    (hs : HashesApart hist p q L) (ha : LockFacts hist p L a) (hkept : UnattributedKept hist p a)
    (hcount : ((deltaCount (nodeWorldN m) : Int) - (deltaCount (nodeWorldN n) : Int)) % 2 ^ 256 =
      ((nonzeroDeltas (seeded hist p L a ++ segPreN n m) (nodeWorldN m) : Int) -
        (nonzeroDeltas (seeded hist p L a) (nodeWorldN n) : Int)) % 2 ^ 256)
    (hkeeps : Locked (nodeWorldN n) →
      (∀ x ∈ deltaPresOf (seeded hist p L a ++ segPreN n m),
        tload manager (nodeWorldN m) (hashSlot x 0) = tload manager (nodeWorldN n) (hashSlot x 0)))
    (hrelock : Unlocked (nodeWorldN n) → Locked (nodeWorldN m) →
      deltaCount (nodeWorldN n) = 0 ∧ ∀ x ∈ deltaPresOf (seeded hist p L a ++ segPreN n m),
        tload manager (nodeWorldN m) (hashSlot x 0) = tload manager (nodeWorldN n) (hashSlot x 0)) :
    LockFacts hist p L b := by
  have hf := freshIn_seeded hr hpa h.le hbq hs hkept
  rw [h.worldA] at hf
  have hS := h.seeds L
  have hca := ha.count
  rw [h.worldA] at hca
  refine ⟨?_, fun hl => ?_⟩
  · rw [hS, h.worldB]
    rw [hca] at hcount
    have hlt1 := tload_lt manager (nodeWorldN m) countSlot
    have hlt2 := count_fits _ (nodeWorldN m) (preApart_sub (h.antecedents hr hpa hbq hs hkept).1
      fun x hx => List.mem_append_left _ hx)
    unfold deltaCount at hcount hlt1 ⊢
    omega
  · rw [hS, h.worldB]
    rw [h.worldB] at hl
    -- every touched delta reads zero at the start
    have hz : ∀ x ∈ deltaPresOf (seeded hist p L a ++ segPreN n m),
        tload manager (nodeWorldN n) (hashSlot x 0) = 0 := by
      rw [← hS]
      refine deltasZero_extend hf ?_
      by_cases hla : Locked (nodeWorldN n)
      · have := ha.lockedZero (by rw [h.worldA]; exact hla)
        rw [h.worldA] at this
        exact this
      · obtain ⟨h0, -⟩ := hrelock hla hl
        rw [h0] at hca
        exact deltas_zero_of_count hca.symm
    intro x hx
    by_cases hla : Locked (nodeWorldN n)
    · rw [hkeeps hla x hx]; exact hz x hx
    · rw [(hrelock hla hl).2 x hx]; exact hz x hx

/-! ## The backing inequalities -/

theorem creditStatic_token_zero {F : Frame.Run.Node} {prev : Option Frame.Run.Node} {n : Frame.Run.Node}
    {w₀ w₁ : World} {c : Address} (hc : c ≠ 0) (h : syncedCurrency w₁ = c) :
    creditStatic F prev n w₀ w₁ c = 0 := by
  unfold creditStatic
  rw [ite_eq_right fun h' => hc h'.1, ite_eq_right fun h' => h'.2.2 h, add_zero]

/-- **The settle credit is paid by the reply**: from I1 and I2 at the start, and the premise's
answer to the resumed static balance query, the left side plus the credit is within the balance at
the start. -/
theorem lhs_add_credit_le {F : Frame.Run.Node} {prev : Option Frame.Run.Node} {n : Frame.Run.Node}
    {w₀ w₁ : World} {c : Address} (hc : c ≠ 0) {lhs : ℚ} {bal : Nat}
    (h1 : lhs ≤ bal) (h2 : syncedCurrency w₀ = c → lhs ≤ (syncedReserve w₀ : ℚ))
    (hreply : ∀ s x, startSpawnN prev = some s → IsStaticBalanceQuery F.start.context c s →
      decodedWord? s.result = some x → x = bal) :
    lhs + creditStatic F prev n w₀ w₁ c ≤ bal := by
  unfold creditStatic
  rw [ite_eq_right fun h' => hc h'.1, zero_add]
  by_cases hcond : c ≠ 0 ∧ syncedCurrency w₀ = c ∧ syncedCurrency w₁ ≠ c
  · rw [ite_eq_left hcond]
    rcases hsp : startSpawnN prev with _ | s
    · rw [add_zero]; exact h1
    · dsimp only
      rcases hx : decodedWord? s.result with _ | x
      · rw [add_zero]; exact h1
      · dsimp only
        by_cases hq : IsStaticBalanceQuery F.start.context c s
        · rw [ite_eq_left hq, hreply s x hsp hq hx]
          have := h2 hcond.2.1
          linarith
        · rw [ite_eq_right hq, add_zero]; exact h1
  · rw [ite_eq_right hcond, add_zero]; exact h1

/-- **I1 and I2 across a segment, for a token** (H0's arithmetic). -/
theorem segment_backed_token {F : Frame.Run.Node} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    {c : Address} (hc : c ≠ 0) {bookA bookB : ℚ} {uA uB : Int} {tA tB balA balB f : Nat}
    (hbook : bookB + (pendingOf c F.start.context (nodeSpawn m) : ℚ) + (openedAllow c F.start.context (nodeSpawn m) : ℚ)
      ≤ bookA + (pendingOf c F.start.context (startSpawnN prev) : ℚ) +
        creditStatic F prev n (nodeWorldN n) (nodeWorldN m) c)
    (hsync : c ≠ 0 → syncedCurrency (nodeWorldN m) = c →
      (syncedCurrency (nodeWorldN n) = c ∧ syncedReserve (nodeWorldN m) = syncedReserve (nodeWorldN n)) ∨
        ∃ s x, startSpawnN prev = some s ∧ IsStaticBalanceQuery F.start.context c s ∧
          decodedWord? s.result = some x ∧ syncedReserve (nodeWorldN m) = x)
    (hu : uB + pendingOf c F.start.context (startSpawnN prev) = uA + pendingOf c F.start.context (nodeSpawn m))
    (ht : tB + f ≤ tA + openedAllow c F.start.context (nodeSpawn m)) (hbal : balA ≤ balB + f)
    (hreply : ∀ s x, startSpawnN prev = some s → IsStaticBalanceQuery F.start.context c s →
      decodedWord? s.result = some x → x = balA)
    (h1 : bookA + (uA : ℚ) + (tA : ℚ) ≤ balA)
    (h2 : syncedCurrency (nodeWorldN n) = c → bookA + (uA : ℚ) + (tA : ℚ) ≤ (syncedReserve (nodeWorldN n) : ℚ)) :
    bookB + (uB : ℚ) + (tB : ℚ) ≤ balB ∧
      (syncedCurrency (nodeWorldN m) = c → bookB + (uB : ℚ) + (tB : ℚ) ≤ (syncedReserve (nodeWorldN m) : ℚ)) := by
  have hu' : (uB : ℚ) + (pendingOf c F.start.context (startSpawnN prev) : ℚ) =
      (uA : ℚ) + (pendingOf c F.start.context (nodeSpawn m) : ℚ) := by exact_mod_cast hu
  have ht' : (tB : ℚ) + (f : ℚ) ≤ (tA : ℚ) + (openedAllow c F.start.context (nodeSpawn m) : ℚ) := by
    exact_mod_cast ht
  have hbal' : (balA : ℚ) ≤ (balB : ℚ) + (f : ℚ) := by exact_mod_cast hbal
  have hcr := lhs_add_credit_le (F := F) (prev := prev) (n := n) (w₁ := nodeWorldN m) hc h1 h2 hreply
  refine ⟨by linarith, fun hs => ?_⟩
  rw [creditStatic_token_zero hc hs] at hbook
  rcases hsync hc hs with ⟨hs0, hr⟩ | ⟨s, x, hsp, hq, hx, hr⟩
  · rw [hr]
    have := h2 hs0
    linarith
  · rw [hr, hreply s x hsp hq hx]
    linarith

/-- **I1 across a segment, for ether** (H0's arithmetic): what the start's paying call had in flight
and the entry's slack pay for what the end's paying call has in flight and the credit. -/
theorem segment_backed_ether {F : Frame.Run.Node} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    {bookA bookB : ℚ} {uA uB : Int} {flA slA flB slB balA balB : Nat}
    (hbook : bookB + (pendingOf 0 F.start.context (nodeSpawn m) : ℚ) + (openedAllow 0 F.start.context (nodeSpawn m) : ℚ)
      ≤ bookA + (pendingOf 0 F.start.context (startSpawnN prev) : ℚ) +
        creditStatic F prev n (nodeWorldN n) (nodeWorldN m) 0)
    (hu : uB + pendingOf 0 F.start.context (startSpawnN prev) = uA + pendingOf 0 F.start.context (nodeSpawn m))
    (hfl : flB + slB ≤ openedAllow 0 F.start.context (nodeSpawn m))
    (hcr : creditStatic F prev n (nodeWorldN n) (nodeWorldN m) 0 ≤ (slA : ℚ))
    (hbal : balA ≤ balB + flA)
    (h1 : bookA + (uA : ℚ) + (flA : ℚ) + (slA : ℚ) ≤ balA) :
    bookB + (uB : ℚ) + (flB : ℚ) + (slB : ℚ) ≤ balB := by
  have hu' : (uB : ℚ) + (pendingOf 0 F.start.context (startSpawnN prev) : ℚ) =
      (uA : ℚ) + (pendingOf 0 F.start.context (nodeSpawn m) : ℚ) := by exact_mod_cast hu
  have hfl' : (flB : ℚ) + (slB : ℚ) ≤ (openedAllow 0 F.start.context (nodeSpawn m) : ℚ) := by exact_mod_cast hfl
  have hbal' : (balA : ℚ) ≤ (balB : ℚ) + (flA : ℚ) := by exact_mod_cast hbal
  linarith

/-! ## The step, from the segment's effect -/

/-- **The token step across a segment** (H0), from `SegmentRulesDone` applied twice (over the seeded
preimages, and over what the manager hashed alone), given the history's facts at the two ends: the
scan's after-hook amounts (`hu`), its allowances against the balance's falls (`ht`, `hbal`), the
premise's answer to the resumed static query (`hreply`), and the stack's lock facts and the code at
`b`. -/
theorem segment_token (hrules : SegmentRulesDone) {hist : History} {c : Token} {p q a b : hist.Place}
    {L : Finset Bytes} {F : Frame.Run.Node} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (hF : ManagerFrame F) (hfin : Frame.rawFinished F.exit = true) (hstat : AllStaticProtectedKept F)
    (hsz : FrameSized F) (hss : SegStartDone F prev n) (hse : SegEndN n m)
    (hr : ManagerRooted hist p) (hpa : p ≤ a) (hbq : b ≤ q) (hs : HashesApart hist p q L)
    (h : SegLink hist p a b n m) (prior : PriorFrameHashes F n (spanPre manager hist p a))
    (keep : PriorCallsKeepUnlocked F prev n) (keepPrice : PriorKeepsPrice F n (seeded hist p L a))
    (starts : PriorStartsRelated F n) (recipients : RecipientOK F.start)
    (inv : SolvInvToken hist c p L a)
    (hu : effUnposted hist c.addr (fun w => c.balance w manager) p b c.addr +
        pendingOf c.addr F.start.context (startSpawnN prev) =
      effUnposted hist c.addr (fun w => c.balance w manager) p a c.addr +
        pendingOf c.addr F.start.context (nodeSpawn m))
    (hfall : ∃ f : Nat, inProgress hist c.addr (fun w => c.balance w manager) p b + f ≤
        inProgress hist c.addr (fun w => c.balance w manager) p a + openedAllow c.addr F.start.context (nodeSpawn m) ∧
      c.balance (hist.world a) manager ≤ c.balance (hist.world b) manager + f)
    (hreply : ∀ s x, startSpawnN prev = some s → IsStaticBalanceQuery F.start.context c.addr s →
      decodedWord? s.result = some x → x = c.balance (hist.world a) manager)
    (hlocks : StackLocks hist c.addr (fun w => c.balance w manager) p b) (hcode : ManagerCoded hist b) :
    SolvInvToken hist c p L b := by
  obtain ⟨G, hrel, h1, h2⟩ := inv.backed
  obtain ⟨hpS, hfS, hpT, hfT⟩ := h.antecedents hr hpa hbq hs inv.kept
  have codeN : ((nodeWorldN n).state.get manager).code.size ≠ 0 := h.worldA ▸ inv.code.size_ne
  obtain ⟨parseS, parseT⟩ := h.parseInputs hbq hs inv.origins
  have hrelA : RelOn (seeded hist p L a) (nodeWorldN n) G := by rw [← h.worldA]; exact hrel
  obtain ⟨G', hrel', eff⟩ := hrules F (seeded hist p L a) prev n m G hF hfin hstat hsz hss hse (prior.prepend _) keep keepPrice starts recipients codeN hpS hfS parseS hrelA
  -- the instance over what the manager hashed alone, for the kept words
  have hfr := freshIn_span_seeded hr hpa (le_trans h.le hbq) hs inv.kept
  have hrelT : RelOn (spanPre manager hist p a) (nodeWorldN n) G := by
    rw [← h.worldA]
    exact relOn_restrict (fun x hx => List.mem_append_right _ hx) hfr
      (parseZero_span_seeded (le_trans h.le hbq) hs inv.origins) hrel
  obtain ⟨_, _, effT⟩ := hrules F _ prev n m G hF hfin hstat hsz hss hse prior keep (keepPrice.mono fun x hx => List.mem_append_right _ hx) starts recipients codeN hpT hfT parseT hrelT
  obtain ⟨f, ht, hbal⟩ := hfall
  have hS := h.seeds L
  unfold lhsToken at h1 h2
  have hb := segment_backed_token c.addr_ne_zero (eff.book c.addr) (eff.synced c.addr)
    hu ht hbal hreply (by rw [← h.worldA]; exact h1) (by rw [← h.worldA]; exact h2)
  have eb : book (seeded hist p L b) (hist.world b) G' c.addr =
      book (seeded hist p L a ++ segPreN n m) (nodeWorldN m) G' c.addr := by rw [hS, h.worldB]
  refine ⟨hcode, segment_kept h inv.kept effT.frame, segment_origins h inv.origins effT.persistentFrame,
    segment_lockFacts h hr hpa hbq hs inv.lock inv.kept eff.count (fun hl => (eff.lockedKeeps hl).1)
      (fun hu' hl => ⟨(eff.relock hu' hl).2.1, (eff.relock hu' hl).2.2⟩), hlocks, G', ?_, ?_, ?_⟩
  · rw [hS, h.worldB]; exact hrel'
  · unfold lhsToken
    rw [eb]
    exact hb.1
  · intro hsy
    unfold lhsToken
    rw [eb, h.worldB]
    rw [h.worldB] at hsy
    exact hb.2 hsy

/-- **The ether step across a segment** (H0, ether), likewise: the after-hook amounts (`hu`), what is
in flight and the slack at the two ends (`hfl`, `hcr`), the manager's ether (`hbal`). -/
theorem segment_ether (hrules : SegmentRulesDone) {hist : History} {p q a b : hist.Place}
    {L : Finset Bytes} {F : Frame.Run.Node} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (hF : ManagerFrame F) (hfin : Frame.rawFinished F.exit = true) (hstat : AllStaticProtectedKept F)
    (hsz : FrameSized F) (hss : SegStartDone F prev n) (hse : SegEndN n m)
    (hr : ManagerRooted hist p) (hpa : p ≤ a) (hbq : b ≤ q) (hs : HashesApart hist p q L)
    (h : SegLink hist p a b n m) (prior : PriorFrameHashes F n (spanPre manager hist p a))
    (keep : PriorCallsKeepUnlocked F prev n) (keepPrice : PriorKeepsPrice F n (seeded hist p L a))
    (starts : PriorStartsRelated F n) (recipients : RecipientOK F.start)
    (inv : SolvInvEther hist p L a)
    (hu : effUnposted hist 0 etherBalance p b 0 + pendingOf 0 F.start.context (startSpawnN prev) =
      effUnposted hist 0 etherBalance p a 0 + pendingOf 0 F.start.context (nodeSpawn m))
    (hfl : etherInFlight hist b + etherSlack hist b ≤ openedAllow 0 F.start.context (nodeSpawn m))
    (hcr : creditStatic F prev n (nodeWorldN n) (nodeWorldN m) 0 ≤ (etherSlack hist a : ℚ))
    (hbal : etherBalance (hist.world a) ≤ etherBalance (hist.world b) + etherInFlight hist a)
    (hlocks : StackLocks hist 0 etherBalance p b) (hcode : ManagerCoded hist b) :
    SolvInvEther hist p L b := by
  obtain ⟨G, hrel, h1⟩ := inv.backed
  obtain ⟨hpS, hfS, hpT, hfT⟩ := h.antecedents hr hpa hbq hs inv.kept
  have codeN : ((nodeWorldN n).state.get manager).code.size ≠ 0 := h.worldA ▸ inv.code.size_ne
  obtain ⟨parseS, parseT⟩ := h.parseInputs hbq hs inv.origins
  have hrelA : RelOn (seeded hist p L a) (nodeWorldN n) G := by rw [← h.worldA]; exact hrel
  obtain ⟨G', hrel', eff⟩ := hrules F (seeded hist p L a) prev n m G hF hfin hstat hsz hss hse (prior.prepend _) keep keepPrice starts recipients codeN hpS hfS parseS hrelA
  have hfr := freshIn_span_seeded hr hpa (le_trans h.le hbq) hs inv.kept
  have hrelT : RelOn (spanPre manager hist p a) (nodeWorldN n) G := by
    rw [← h.worldA]
    exact relOn_restrict (fun x hx => List.mem_append_right _ hx) hfr
      (parseZero_span_seeded (le_trans h.le hbq) hs inv.origins) hrel
  obtain ⟨_, _, effT⟩ := hrules F _ prev n m G hF hfin hstat hsz hss hse prior keep (keepPrice.mono fun x hx => List.mem_append_right _ hx) starts recipients codeN hpT hfT parseT hrelT
  have hS := h.seeds L
  refine ⟨hcode, segment_kept h inv.kept effT.frame, segment_origins h inv.origins effT.persistentFrame,
    segment_lockFacts h hr hpa hbq hs inv.lock inv.kept eff.count (fun hl => (eff.lockedKeeps hl).1)
      (fun hu' hl => ⟨(eff.relock hu' hl).2.1, (eff.relock hu' hl).2.2⟩), hlocks, G', ?_, ?_⟩
  · rw [hS, h.worldB]; exact hrel'
  · unfold lhsEther at h1 ⊢
    have eb : book (seeded hist p L b) (hist.world b) G' 0 =
        book (seeded hist p L a ++ segPreN n m) (nodeWorldN m) G' 0 := by rw [hS, h.worldB]
    rw [eb]
    have e : book (seeded hist p L a) (nodeWorldN n) G 0 = book (seeded hist p L a) (hist.world a) G 0 := by
      rw [h.worldA]
    have hbk := eff.book 0
    rw [e] at hbk
    exact segment_backed_ether hbk hu hfl hcr hbal h1

/-- **The ghost step across a segment**: the ghost, the kept words and the code. -/
theorem segment_ghost (hrules : SegmentRulesDone) {hist : History} {p q a b : hist.Place}
    {L : Finset Bytes} {F : Frame.Run.Node} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (hF : ManagerFrame F) (hfin : Frame.rawFinished F.exit = true) (hstat : AllStaticProtectedKept F)
    (hsz : FrameSized F) (hss : SegStartDone F prev n) (hse : SegEndN n m)
    (hr : ManagerRooted hist p) (hpa : p ≤ a) (hbq : b ≤ q) (hs : HashesApart hist p q L)
    (h : SegLink hist p a b n m) (prior : PriorFrameHashes F n (spanPre manager hist p a))
    (keep : PriorCallsKeepUnlocked F prev n) (keepPrice : PriorKeepsPrice F n (seeded hist p L a))
    (starts : PriorStartsRelated F n) (recipients : RecipientOK F.start)
    (inv : GhostInv hist p L a) (hcode : ManagerCoded hist b) :
    GhostInv hist p L b := by
  obtain ⟨G, hrel⟩ := inv.ghost
  obtain ⟨hpS, hfS, hpT, hfT⟩ := h.antecedents hr hpa hbq hs inv.kept
  have codeN : ((nodeWorldN n).state.get manager).code.size ≠ 0 := h.worldA ▸ inv.code.size_ne
  obtain ⟨parseS, parseT⟩ := h.parseInputs hbq hs inv.origins
  have hrelA : RelOn (seeded hist p L a) (nodeWorldN n) G := by rw [← h.worldA]; exact hrel
  obtain ⟨G', hrel', -⟩ := hrules F (seeded hist p L a) prev n m G hF hfin hstat hsz hss hse (prior.prepend _) keep keepPrice starts recipients codeN hpS hfS parseS hrelA
  have hfr := freshIn_span_seeded hr hpa (le_trans h.le hbq) hs inv.kept
  have hrelT : RelOn (spanPre manager hist p a) (nodeWorldN n) G := by
    rw [← h.worldA]
    exact relOn_restrict (fun x hx => List.mem_append_right _ hx) hfr
      (parseZero_span_seeded (le_trans h.le hbq) hs inv.origins) hrel
  obtain ⟨_, _, effT⟩ := hrules F _ prev n m G hF hfin hstat hsz hss hse prior keep (keepPrice.mono fun x hx => List.mem_append_right _ hx) starts recipients codeN hpT hfT parseT hrelT
  refine ⟨hcode, segment_kept h inv.kept effT.frame, segment_origins h inv.origins effT.persistentFrame, G', ?_⟩
  rw [h.seeds L, h.worldB]
  exact hrel'

end Blanc.V4.Proof
