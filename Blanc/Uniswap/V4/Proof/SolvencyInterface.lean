import Blanc.Uniswap.V4.Proof.StoreOrigin

/-!
# The walk side's contract for the solvency statements (F4), consolidated

Goal `blanc-uniswap-line-v1`, unit hist-d3. This module is **what the walk side discharges** for
`Blanc.V4.v4_solvent` and `Blanc.V4.v4_solvent_ether`: the segment hypothesis in its corrected
form, the lock clause, and three facts about the manager's bytecode. The history side proves the
two frozen statements from `InterfaceHyps` and `WalkOwedFacts` together with its own owed facts
(`Blanc/Uniswap/V4/Proof/SolvencyStatements.lean`, `HistoryOwedFacts`).

It corrects `Interface.lean`'s `SegmentRules` in three places, each accepted by the master on
2026-11-28 (reports `proof/hist-d`, `proof/hist-d2`), without editing `Interface.lean`:

1. **A call that finished at entry resumes from itself** (`SegStartDone`). `SegStartAt` gave such a
   start no call to resume from, so its clauses could not see the call's reply or its after-hook
   amount (a `sync` against a precompile changes the synced pair with no call to account for it).
2. **A frame entered locked finishes locked** (`FinishLocked`). Nothing else says it; a frame that
   unlocks, lets its callback take, and finishes unlocked would satisfy every other clause.
3. **The balance query must be static** (`SegmentEffectStatic`). The synced pair and the settle
   credit may rest on a balance query's reply only if the query was a static call. A non-static
   query's subtree may move tokens in and settle them through a nested manager frame before the
   reply returns, so the reply would count them twice. The manager's `balanceOfSelf` is a
   `STATICCALL`.

The persistent frame clause also records the typed origin of a changed storage word. The history
uses this clause on an unseeded prefix to preserve the ancestry of every nonzero word.

The bytecode facts in section 4 cover which code the manager runs, its first step, and the
step after a call. Persistent store origins are carried by the history to justify newly parsed
fields when the list grows.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

noncomputable section

open Classical

/-! ## 1. Segment starts -/

/-- **A segment start of a frame, with the call it resumes from.** Three cases: the frame's first
node, resumed from nothing (`prev = none`); the node at which the frame resumes after a call `c`
whose child ran code (`prev = some c`); or a call of the frame that finished at entry (a
precompile), which resumes from itself (`prev = some n`), so that its reply and its after-hook
amount belong to the segment it starts. -/
def SegStartDone (F : Frame.Run.Node) (prev : Option Frame.Run.Node) (n : Frame.Run.Node) : Prop :=
  (prev = none ∧ n = F) ∨
    (∃ c, prev = some c ∧ c ∈ Frame.Run.spine F.run ∧ IsRanCall c = true ∧ c.parentNext = some n) ∨
    (prev = some n ∧ n ∈ Frame.Run.spine F.run ∧ IsDoneCall n = true)

/-! ## 2. What one segment does, with static balance queries -/

/-- A balance query the manager made as a **static** call: `IsBalanceQuery`, and the child runs
static. -/
def IsStaticBalanceQuery (ctx : CallContext) (c : Address) (s : Spawn) : Prop :=
  IsBalanceQuery manager c ctx s ∧ s.child.message.context.isStatic = true

/-- **The credit a segment may post beyond its book**, with a static query. As `credit`, except
that the settle term counts a balance query's reply only when the query was a static call. For
ether: the frame's call value when the segment starts at the frame's entry (a native `settle`). For
a token `c`: the reply minus the saved reserve, when the segment resumes from a static balance query
of `c` by the manager, `c` was synced at the start, and `c` is no longer synced at the end. -/
def creditStatic (F : Frame.Run.Node) (prev : Option Frame.Run.Node) (n : Frame.Run.Node) (w₀ w₁ : World)
    (c : Address) : ℚ :=
  (if c = 0 ∧ prev = none ∧ n = F then (F.start.context.value.toNat : ℚ) else 0) +
    (if c ≠ 0 ∧ syncedCurrency w₀ = c ∧ syncedCurrency w₁ ≠ c then
      match startSpawnN prev with
      | some s =>
        match decodedWord? s.result with
        | some x => if IsStaticBalanceQuery F.start.context c s then (x : ℚ) - (syncedReserve w₀ : ℚ) else 0
        | none => 0
      | none => 0
    else 0)

/-- **What one segment does**, from the world at its start `n` (preimages hashed so far `S`, ghost
`G`, resumed call `prev`) to the world at its end `m` (preimages `S ++ segPreN n m`, ghost `G'`).
The fields are `SegmentEffect`'s; `book` uses `creditStatic` and `synced`'s second case asks for a
static query. -/
structure SegmentEffectStatic (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node)
    (n m : Frame.Run.Node) (G G' : Ghost) : Prop where
  /-- For every currency: the book at the end, plus what the call at the end suspends (an
  after-hook's amount) or opens (a transfer's amount, a call's value), is at most the book at the
  start, plus what the resumed call's after-hook posts, plus the credit. `[value identity]` -/
  book : ∀ c : Address,
    book (S ++ segPreN n m) (nodeWorldN m) G' c
        + (pendingOf c F.start.context (nodeSpawn m) : ℚ)
        + (openedAllow c F.start.context (nodeSpawn m) : ℚ)
      ≤ book S (nodeWorldN n) G c
        + (pendingOf c F.start.context (startSpawnN prev) : ℚ)
        + creditStatic F prev n (nodeWorldN n) (nodeWorldN m) c
  /-- A token synced at the end was synced with the same reserve at the start, or the segment saved
  as reserve the decoded reply of a static balance query of that token by the manager (`sync`).
  `[no preimage]` -/
  synced : ∀ c : Address, c ≠ 0 → syncedCurrency (nodeWorldN m) = c →
    (syncedCurrency (nodeWorldN n) = c ∧ syncedReserve (nodeWorldN m) = syncedReserve (nodeWorldN n)) ∨
      ∃ s x, startSpawnN prev = some s ∧ IsStaticBalanceQuery F.start.context c s ∧
        decodedWord? s.result = some x ∧ syncedReserve (nodeWorldN m) = x
  /-- From a locked start, no touched delta word moves and the count does not move. `[provenance]` -/
  lockedKeeps : Locked (nodeWorldN n) →
    (∀ x ∈ deltaPresOf (S ++ segPreN n m),
        tload manager (nodeWorldN m) (hashSlot x 0) = tload manager (nodeWorldN n) (hashSlot x 0)) ∧
      deltaCount (nodeWorldN m) = deltaCount (nodeWorldN n)
  /-- A segment that locks moved no delta, found the count zero, and its frame was entered locked
  (`unlock`'s last segment). `[provenance]` -/
  relock : Unlocked (nodeWorldN n) → Locked (nodeWorldN m) →
    Locked F.start.state.world ∧ deltaCount (nodeWorldN n) = 0 ∧
      ∀ x ∈ deltaPresOf (S ++ segPreN n m),
        tload manager (nodeWorldN m) (hashSlot x 0) = tload manager (nodeWorldN n) (hashSlot x 0)
  /-- A segment that ends at an after-hook call ends unlocked. `[no preimage]` -/
  hookUnlocked : ∀ c : Address, pendingOf c F.start.context (nodeSpawn m) ≠ 0 → Unlocked (nodeWorldN m)
  /-- The count moves, modulo `2^256`, by the change in the number of nonzero touched delta words.
  `[provenance]` -/
  count : ((deltaCount (nodeWorldN m) : Int) - (deltaCount (nodeWorldN n) : Int)) % 2 ^ 256 =
    ((nonzeroDeltas (S ++ segPreN n m) (nodeWorldN m) : Int) - (nonzeroDeltas S (nodeWorldN n) : Int)) % 2 ^ 256
  /-- A manager word (persistent or transient) not attributed to the hashed preimages and the
  constants is unchanged. `[provenance]` -/
  frame : ∀ k < 2 ^ 256, ¬ Attributed (S ++ segPreN n m ++ constantPres) k →
    sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k ∧
      tload manager (nodeWorldN m) k = tload manager (nodeWorldN n) k

  /-- A persistent word can change only at a typed store address, including the hash inputs of
  its mapping ancestors. The history uses the instance with actual prior manager hashes. -/
  persistentFrame : ∀ k < 2 ^ 256, ¬ StoreOrigin (S ++ segPreN n m) k →
    sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k

/-! ## 3. The hypotheses the walks discharge -/

/-- The old masked fields for a holder or pool newly parsed by the target list are zero. -/
def ParseZero (S T : List Bytes) (w : World) : Prop :=
  (∀ h ∈ claimHoldersOf T, h ∉ claimHoldersOf S →
    ∀ c : Address, claimOuterPre h c ∈ S → claimBalance w c h = 0) ∧
  (∀ key ∈ poolKeysOf T, key ∉ poolKeysOf S →
    (viewOn S w key).sqrtPrice = 0 ∧
      (∀ t, ((viewOn S w key).ticks t).liquidityGross = 0) ∧
      ∀ k, ((poolStoreOn S w key).positions k).liquidity = 0)

/-- The inputs already hashed on the frame's spine before the start of this segment. -/
def PriorFrameHashes (F n : Frame.Run.Node) (S : List Bytes) : Prop :=
  ∀ P, Frame.Run.spine F.run = P ++ Frame.Run.spine n.run →
    ∀ x ∈ P.filterMap (fun w => hashedAt? (bare w)), x ∈ S

/-- Adding seeds preserves every earlier input. -/
theorem PriorFrameHashes.prepend {F n : Frame.Run.Node} {S : List Bytes}
    (h : PriorFrameHashes F n S) (seeds : List Bytes) : PriorFrameHashes F n (seeds ++ S) :=
  fun P hp x hx => List.mem_append_right _ (h P hp x hx)

/-- **The segment hypothesis, corrected.** For every finished frame `F` of the manager whose static
calls keep the protected accounts and whose sizes fit, every segment `n … m` of its spine (started
as `SegStartDone` says), every list `S` of preimages and every ghost related to the world at the
start: if the preimages are hash-separated, and those the segment hashes first (none of them a
constant's string) have zero words at the start, and old records newly exposed by parsing are zero,
then some ghost is related to the world at the end
over the extended list, and the segment does what `SegmentEffectStatic` says. -/
def SegmentRulesAt (F : Frame.Run.Node) : Prop :=
  ∀ (S : List Bytes) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node) (G : Ghost),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    SegStartDone F prev n → SegEndN n m →
    PriorFrameHashes F n S → ((nodeWorldN n).state.get manager).code.size ≠ 0 →
    PreApart (S ++ segPreN n m ++ constantPres) →
    FreshZero S (segPreN n m) (nodeWorldN n) →
    ParseZero S (S ++ segPreN n m) (nodeWorldN n) →
    RelOn S (nodeWorldN n) G →
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G'

/-- Every completed manager frame obeys the accounting rule for each of its segments. -/
def SegmentRulesDone : Prop := ∀ F, SegmentRulesAt F

/-- Call sites on a manager frame's spine strictly before segment start `n` (plus `n` itself when
starting at an immediate `callDone` node) keep `Unlocked` across both settled child results and
parent resumptions. -/
def PriorCallsKeepUnlocked (F : Frame.Run.Node) (prev : Option Frame.Run.Node)
    (n : Frame.Run.Node) : Prop :=
  ∀ w, ((∃ P, Frame.Run.spine F.run = P ++ Frame.Run.spine n.run ∧ w ∈ P) ∨
      (prev = some w ∧ w = n)) →
    IsCallNode w = true →
    (∀ sp out gas sg w' sub trail,
      nodeSpawn w = some sp →
      sp.result = .ok (.success out gas sg w' sub trail) →
      Unlocked (nodeWorldN w) → Unlocked w') ∧
    (∀ nx, w.parentNext = some nx → Unlocked (nodeWorldN w) → Unlocked (nodeWorldN nx))

/-- Segment accounting for a finished manager frame given `Unlocked`-preservation on prior calls. -/
def SegmentRulesAtUnlocked (F : Frame.Run.Node) : Prop :=
  ∀ (S : List Bytes) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node) (G : Ghost),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    SegStartDone F prev n → SegEndN n m →
    PriorFrameHashes F n S → PriorCallsKeepUnlocked F prev n →
    ((nodeWorldN n).state.get manager).code.size ≠ 0 →
    PreApart (S ++ segPreN n m ++ constantPres) →
    FreshZero S (segPreN n m) (nodeWorldN n) →
    ParseZero S (S ++ segPreN n m) (nodeWorldN n) →
    RelOn S (nodeWorldN n) G →
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G'

/-- Every completed manager frame obeys its segment rule when prior calls preserve `Unlocked`. -/
def SegmentRulesUnlockedDone : Prop := ∀ F, SegmentRulesAtUnlocked F

/-- Any unconditional bare-frame segment rule immediately satisfies the unlocked-call variant. -/
theorem SegmentRulesAt.toUnlocked {F : Frame.Run.Node} (h : SegmentRulesAt F) :
    SegmentRulesAtUnlocked F :=
  fun S prev n m G frame ok static sized start stop prior _ code apart fresh parse rel =>
    h S prev n m G frame ok static sized start stop prior code apart fresh parse rel

/-- **A frame entered locked finishes locked.** The segment that finishes a finished manager frame
entered locked ends locked. `[no preimage]`. For the deployed code: no entry but `unlock` writes the
lock word, and `unlock` relocks before it returns. -/
def FinishLocked : Prop :=
  ∀ (F : Frame.Run.Node) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    SegStartDone F prev n → SegEndN n m → IsFinishNode m = true →
    Locked F.start.state.world → Locked (nodeWorldN m)

/-- **The walk-side hypotheses** for F4. -/
def InterfaceHyps : Prop := SegmentRulesDone ∧ FinishLocked

/-! ## 4. Facts about the manager's bytecode -/

/-- **Every frame running as the manager runs the manager's code**: from a rooted place on, a visit
whose frame's storage account is the manager runs `managerCode`. Owed by the bytecode
(`managerCode` has no `DELEGATECALL`, `CALLCODE` or `SELFDESTRUCT`) and by Jaune (no authorisation
or creation re-codes an account that holds code: `authorizations_keep` and `create_fresh` in
`Blanc/Chain/FrameFacts.lean`). -/
def ManagerCodeStatement : Prop :=
  ∀ (hist : History) (p j : hist.Place) (v : Frame.Run.Visit), ManagerRooted hist p → p ≤ j →
    (hist.pt j).visit = some v → RunsAs manager v.node.start.context = true →
    v.node.start.context.code = managerCode

/-- **The manager's first step is not a call** (`managerCode` begins with `PUSH1 0xa0`). So a
frame's entry segment is never also a finished-at-entry call's segment. -/
def ManagerEntryNotCallStatement : Prop :=
  ∀ F : Frame.Run.Node, ManagerFrame F → IsCallNode F = false

/-- **The manager's step after a call is not a call**: in a manager frame, the node that follows a
call (of either kind, ran code or finished at entry) is not itself a call. In the bytecode, the
opcode after every `CALL` and `STATICCALL` of `managerCode` is not a call. So the segment a call's
return starts is never empty of the manager's own steps. -/
def ManagerResumeNotCallStatement : Prop :=
  ∀ F : Frame.Run.Node, ManagerFrame F → ∀ c ∈ Frame.Run.spine F.run, IsCallNode c = true →
    ∀ n, c.parentNext = some n → IsCallNode n = false

/-- The bytecode facts the walk side owes, together. -/
def WalkOwedFacts : Prop :=
  ManagerCodeStatement ∧ ManagerEntryNotCallStatement ∧ ManagerResumeNotCallStatement

end

/-! ## 5. Sanity -/

/-- A static balance query is a balance query. -/
theorem IsStaticBalanceQuery.query {ctx : CallContext} {c : Address} {s : Spawn}
    (h : IsStaticBalanceQuery ctx c s) : IsBalanceQuery manager c ctx s := h.1

/-- The frame's entry is a segment start, resumed from nothing. -/
theorem segStartDone_entry (F : Frame.Run.Node) : SegStartDone F none F := Or.inl ⟨rfl, rfl⟩

end Blanc.V4.Proof
