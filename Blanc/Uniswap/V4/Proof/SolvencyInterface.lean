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

Everything else in `SegmentEffect` is unchanged.

The bytecode facts (section 4): every frame running as the manager runs its code; its first step
and its step after a call are not calls; and it hashes the preimages the book parses in pairs
(`ManagerHashPairsStatement`, added by hist-d3: the book's holders and pools are parsed from the
inner and id preimages, so an outer, base, tick or position preimage hashed without its partner
would let an undone subtree raise the book).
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

/-- **The segment hypothesis, corrected.** For every finished frame `F` of the manager whose static
calls keep the protected accounts and whose sizes fit, every segment `n … m` of its spine (started
as `SegStartDone` says), every list `S` of preimages and every ghost related to the world at the
start: if the preimages are hash-separated, and those the segment hashes first (none of them a
constant's string) have zero words at the start, then some ghost is related to the world at the end
over the extended list, and the segment does what `SegmentEffectStatic` says. -/
def SegmentRulesDone : Prop :=
  ∀ (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node) (G : Ghost),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    SegStartDone F prev n → SegEndN n m →
    PreApart (S ++ segPreN n m ++ constantPres) →
    FreshZero S (segPreN n m) (nodeWorldN n) →
    RelOn S (nodeWorldN n) G →
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G'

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

/-- **The parsed sets are closed in `S`**: a claim's outer preimage is in `S` only with its holder's
inner preimage, and a pool's base, tick or position preimage only with the pool's id preimage. -/
def ParseClosed (S : List Bytes) : Prop :=
  (∀ (h c : Address), claimOuterPre h c ∈ S → claimInnerPre h ∈ S) ∧
    ∀ key : PoolKey, (poolPre key ∈ S ∨ (∃ t, tickPre key t ∈ S) ∨
      ∃ k, positionPre (posOf key k) ∈ S) → key.idPre ∈ S

/-- **The manager hashes the parsed preimages in pairs**: from a rooted place on, among what the
manager's frames hash, a claim's outer preimage comes with its holder's inner preimage, and a pool's
base, tick or position preimage with the pool's id preimage (`ParseClosed`). In the bytecode,
`balanceOf[h][id]` hashes `h ‖ 4` and then `id ‖ keccak(h ‖ 4)`; every entry reaching a pool's words
computes the pool's id from its key (`keccak(key, 0xa0)`) before hashing `id ‖ 6`. The book reads
holders and pools by parsing the inner and id preimages (`claimHoldersOf`, `poolKeysOf`), so
without this an undone subtree that hashes a holder's inner preimage alone would add to the book a
claim word read since `p` (history part D3's finding). It covers every manager frame, failing ones
included, so no segment clause gives it. `[provenance]` -/
def ManagerHashPairsStatement : Prop :=
  ∀ (hist : History) (p a : hist.Place), ManagerRooted hist p → p ≤ a →
    ParseClosed (spanPre manager hist p a)

/-- The bytecode facts the walk side owes, together. -/
def WalkOwedFacts : Prop :=
  ManagerCodeStatement ∧ ManagerEntryNotCallStatement ∧ ManagerResumeNotCallStatement ∧
    ManagerHashPairsStatement

end

/-! ## 5. Sanity -/

/-- A static balance query is a balance query. -/
theorem IsStaticBalanceQuery.query {ctx : CallContext} {c : Address} {s : Spawn}
    (h : IsStaticBalanceQuery ctx c s) : IsBalanceQuery manager c ctx s := h.1

/-- The frame's entry is a segment start, resumed from nothing. -/
theorem segStartDone_entry (F : Frame.Run.Node) : SegStartDone F none F := Or.inl ⟨rfl, rfl⟩

end Blanc.V4.Proof
