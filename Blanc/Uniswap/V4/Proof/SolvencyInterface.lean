import Blanc.Chain.Recipients
import Blanc.Uniswap.V4.Proof.StoreOrigin

/-!
# The walk side's contract for the solvency statements (F4), consolidated

Goal `blanc-uniswap-line-v1`, unit hist-d3. This module is **what the walk side discharges** for
`Blanc.V4.v4_solvent` and `Blanc.V4.v4_solvent_ether`: the segment hypothesis in its corrected
form, the lock clause, and three facts about the manager's bytecode. The history side proves the
two frozen statements from `InterfaceHyps` and `WalkOwedFacts` together with its own owed facts
(`Blanc/Uniswap/V4/Proof/SolvencyStatements.lean`, `HistoryOwedFacts`).

It restates `Interface.lean`'s `SegmentRules` as `SegmentRulesAt`. The restatement differs from
`SegmentRules` in these ways.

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
4. **A changed persistent word has a typed origin** (`SegmentEffectStatic.persistentFrame`). The
   history uses this clause on an unseeded prefix to keep the ancestry of every nonzero word.
5. **The walk side is handed three more facts at the segment start.** `ParseZero` says that the
   fields of a holder or pool first parsed by the extended list are zero; for a pool that is all
   of `PoolUninit`. `PriorFrameHashes` says that the inputs hashed earlier on the frame's spine are
   in `S`. The manager's code is nonempty there.
6. **Calls before the segment keep the manager unlocked** (`PriorCallsKeepUnlocked`). Every call
   on the frame's spine before the segment start, and the start itself when it is a call that
   finished at entry, preserves `Unlocked` across the child's settled result and the parent's
   resumption. The history proves this for every located segment
   (`LocatedSegment.priorCallsKeepUnlocked`). `donate` needs it after its `beforeDonate` callback.
   It replaces the parallel `SegmentRulesAtUnlocked` interface, which had no producer or consumer
   and was removed on 2026-11-29.
7. **The frame's pool keeps a nonzero price** (`PriorKeepsPrice`, `SegmentEffectStatic.priceKept`).
   `swap` and `modifyLiquidity` check that the pool is initialised only before their before-hook;
   `RelOn` alone allows the pool to read `PoolUninit` when the segment after the hook starts. Each
   segment keeps a nonzero stored price of a hashed pool (`priceKept`), and the segment hypothesis
   is handed that the price of the frame's pool, nonzero at the frame's entry, is nonzero at the
   segment start, when its base preimage is listed (`PriorKeepsPrice`). The history proves this
   by the boundary induction from `priceKept` (`priorKeepsPrice_of_rules`). Item 7 was decided by
   the WSL master on 2026-11-29.
9. **Earlier segment starts carry a related ghost** (`PriorStartsRelated`). A segment may need the
   pool's stored words at an earlier start of its frame: `swap`'s last segment, which posts the
   hook's and the caller's deltas, walks the swap again from the update node. The segment
   hypothesis is handed, for every earlier segment start, a list holding the frame's earlier
   hashes, the price relation, and a ghost related to the world there. The history proves it from
   the ghost the boundary induction carries at every earlier boundary. Decided by the WSL master on
   2026-11-29.
8. **An initialised pool's currencies are ordered** (`Interface.lean`, `RelOn`). The initialised
   branch also says `currency0 < currency1` as `uint160`, the check `initialize` makes before it
   writes a price (`initializeOb`'s `sstore` clause); a pool with equal currencies would let a
   swap post both sides to one currency while `pendingAmount` counts one. Decided by the WSL master
   on 2026-11-29.
10. **The frame's recipient is protected or its code empty** (`RecipientOK F.start`). `ManagerFrame`
   says nothing about the world at the frame's start, and `swap` needs the manager protected at a
   `beforeSwap` call that finishes at entry. The history proves it for every visit
   (`history_recipients`). Decided by the WSL master on 2026-11-29.

The items above were accepted by the master on 2026-11-28 and 2026-11-29: items 1 to 3 in reports
`proof/hist-d` and `proof/hist-d2`, items 4 and 5 in the Mac's history commits `75e11e08`, `faf8a779`,
`d18b806f` and `c1fabc76`, and item 6 at WSL `8915384f`.

`Interface.lean` itself has since changed in five places that this module relies on:

- `poolKeysOf` lists a key only when both its id preimage and its base preimage `poolPre key` are
  in `S` (`faf8a779`).
- `ViewAgreesOn` constrains only `int24` ticks (`2d64f257`).
- `SwapRefines` assumes `ViewSane` at the update node (`35d04ddc`, `c51b87cd`), and at the frame's
  entry when the stored price there is nonzero (WSL swap-segment unit, 2026-11-29).
- `FrameSized`'s bounds come from the history (`d9d9994a`).
- `RelOn`'s uninitialised branch is `PoolUninit` (WSL `74b0e485`). Every word of the pool's record
  is zero: price, liquidity, both global growths, every tick record, every bitmap word and every
  position record. `initialize` needs this to show that the stored record refines `initPool`. The
  old branch gave only price, gross liquidity and position liquidity.

The bytecode facts in section 4 cover which code the manager runs, its first step, and the step
after a call (`WalkOwedFacts`). The manager-hash-pairs fact that once sat there is now carried by
the history from typed store origins (`faf8a779`).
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
  /-- A pool whose base preimage is hashed and whose stored price is nonzero at the start has a
  nonzero stored price at the end. No manager entry clears an initialised pool's price:
  `initialize` writes a price only for a pool whose price is zero, a swap writes a price in
  `[MIN_SQRT_PRICE, MAX_SQRT_PRICE)`, and the fee setters keep the price bits of `slot0`.
  The history uses this to discharge `PriorKeepsPrice`. `[provenance]` -/
  priceKept : ∀ key, poolPre key ∈ S → sqrtPrice (nodeWorldN n) key ≠ 0 →
    sqrtPrice (nodeWorldN m) key ≠ 0

/-! ## 3. The hypotheses the walks discharge -/

/-- The old masked fields for a holder, pool or position newly parsed by the target list are zero:
a newly parsed pool's masked words all read zero (`PoolUninit`), and so does the record of a
position whose record preimage was hashed and whose packed key preimage is newly hashed. -/
def ParseZero (S T : List Bytes) (w : World) : Prop :=
  (∀ h ∈ claimHoldersOf T, h ∉ claimHoldersOf S →
    ∀ c : Address, claimOuterPre h c ∈ S → claimBalance w c h = 0) ∧
  (∀ key ∈ poolKeysOf T, key ∉ poolKeysOf S →
    PoolUninit (viewOn S w key) (poolStoreOn S w key).positions) ∧
  (∀ key ∈ poolKeysOf T, ∀ k : Blanc.CL.Model.V4KeyW, positionPre (posOf key k) ∈ S →
    (posOf key k).keyPre ∉ S → (posOf key k).keyPre ∈ T →
    ∀ j < 3, sload manager w (hashSlot (positionPre (posOf key k)) j) = 0)

/-- Adding seeds preserves every earlier input. -/
theorem PriorFrameHashes.prepend {F n : Frame.Run.Node} {S : List Bytes}
    (h : PriorFrameHashes F n S) (seeds : List Bytes) : PriorFrameHashes F n (seeds ++ S) :=
  fun P hp x hx => List.mem_append_right _ (h P hp x hx)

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

/-- **The frame's pool keeps a nonzero price up to the segment start.** If the base preimage of the
pool the frame's calldata names is among the preimages `S` and the pool's stored price is nonzero
when the frame is entered, the price is nonzero at the segment start `n`. Every manager segment
before `n` keeps it (`SegmentEffectStatic.priceKept`), and frames that do not run as the manager do
not write the manager's storage. A `swap` or `modifyLiquidity`
segment that resumes after its before-hook uses this with its entry check (`checkPoolInitialized`)
to learn that the pool's branch of `RelOn` at `n` is the initialised one
(`RelOn.frameKey_initialized`). -/
def PriorKeepsPrice (F n : Frame.Run.Node) (S : List Bytes) : Prop :=
  poolPre (frameKey F) ∈ S →
    sqrtPrice F.start.state.world (frameKey F) ≠ 0 → sqrtPrice (nodeWorldN n) (frameKey F) ≠ 0

/-- `PriorKeepsPrice` for a list holds for every sublist. -/
theorem PriorKeepsPrice.mono {F n : Frame.Run.Node} {S T : List Bytes} (h : PriorKeepsPrice F n T)
    (sub : ∀ x ∈ S, x ∈ T) : PriorKeepsPrice F n S :=
  fun mem => h (sub _ mem)

/-- **Every earlier segment start of the frame carries a related ghost.** For every segment start
`n₀` of `F` (resumed from `prev₀`) at or before the segment start `n` on the frame's spine, some
list `S₀` of preimages holds the inputs hashed on the spine before `n₀`, keeps the frame's pool's
nonzero price up to `n₀` (`PriorKeepsPrice`), and some ghost is related to the world at `n₀` over
`S₀`. Every segment start of a manager frame is a boundary of the history's induction, and the
induction carries a ghost at every boundary (`priorKeepsPrice_of_rules`). A segment that walks
the frame again from its entry uses this for what the pool's stored words were at an earlier
start: `swap`'s last segment reads the pool's view at the update node
(`PriorStartsRelated.viewSane`, `HistoryPriorStarts.lean`). The list `S₀` is the history's
seeded list at `n₀`'s place, not a sublist of the segment's `S`, so the premise does not mention
`S`. The list also lists the frame's key when the pool's stored price at `n₀` is nonzero and the
key is hashed on the spine before `n`: the nonzero `slot0` word has a typed origin whose hashed
ancestors are in `S₀`, and the key's hashes before `n` make that origin the key's own
(`PriorStartsRelated.viewSane_of_price`). -/
def PriorStartsRelated (F n : Frame.Run.Node) : Prop :=
  ∀ (prev₀ : Option Frame.Run.Node) (n₀ : Frame.Run.Node), SegStartDone F prev₀ n₀ →
    n ∈ Frame.Run.spine n₀.run →
    ∃ (S₀ : List Bytes) (G₀ : Ghost), PriorFrameHashes F n₀ S₀ ∧ PriorKeepsPrice F n₀ S₀ ∧
      RelOn S₀ (nodeWorldN n₀) G₀ ∧
      ((∀ T, PriorFrameHashes F n T → frameKey F ∈ poolKeysOf T) →
        sqrtPrice (nodeWorldN n₀) (frameKey F) ≠ 0 → frameKey F ∈ poolKeysOf S₀)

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
    PriorFrameHashes F n S → PriorCallsKeepUnlocked F prev n → PriorKeepsPrice F n S →
    PriorStartsRelated F n → RecipientOK F.start →
    ((nodeWorldN n).state.get manager).code.size ≠ 0 →
    PreApart (S ++ segPreN n m ++ constantPres) →
    FreshZero S (segPreN n m) (nodeWorldN n) →
    ParseZero S (S ++ segPreN n m) (nodeWorldN n) →
    RelOn S (nodeWorldN n) G →
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffectStatic F S prev n m G G'

/-- Every completed manager frame obeys the accounting rule for each of its segments. -/
def SegmentRulesDone : Prop := ∀ F, SegmentRulesAt F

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
  ∀ (hist : History), UnderManagerForks hist → ∀ (p j : hist.Place) (v : Frame.Run.Visit),
    ManagerRooted hist p → p ≤ j → (hist.pt j).visit = some v →
    RunsAs manager v.node.start.context = true → v.node.start.context.code = managerCode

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

/-- **The frame's pool is initialised at the segment start.** Under `PriorKeepsPrice`, a frame whose
pool had a nonzero stored price at its entry still has one at the segment start `n`. -/
theorem PriorKeepsPrice.price {F n : Frame.Run.Node} {S : List Bytes} (keep : PriorKeepsPrice F n S)
    (listed : frameKey F ∈ poolKeysOf S) (entry : sqrtPrice F.start.state.world (frameKey F) ≠ 0) :
    sqrtPrice (nodeWorldN n) (frameKey F) ≠ 0 :=
  keep (mem_poolKeysOf_iff.mp listed).2 entry

/-- **`RelOn`'s branch for the frame's pool at the segment start is the initialised one.** Under
`PriorKeepsPrice` and a nonzero stored price at the frame's entry (the `checkPoolInitialized` of
`swap` and `modifyLiquidity`), a listed frame pool's masked price at `n` is the stored one and
nonzero, so it is not `PoolUninit`: the model pool keeps C2's invariant, the masked store refines
it, and the pool's currencies are ordered (`currency0 < currency1`, so the two sides differ). -/
theorem RelOn.frameKey_initialized {F n : Frame.Run.Node} {S : List Bytes} {G : Ghost}
    (rel : RelOn S (nodeWorldN n) G) (keep : PriorKeepsPrice F n S)
    (entry : sqrtPrice F.start.state.world (frameKey F) ≠ 0) (listed : frameKey F ∈ poolKeysOf S) :
    Blanc.CL.Model.Inv (G (frameKey F)) ∧
      Blanc.CL.Model.Refines (poolStoreOn S (nodeWorldN n) (frameKey F)) (G (frameKey F)) ∧
      (frameKey F).currency0.toU256.toNat < (frameKey F).currency1.toU256.toNat := by
  refine (rel _ listed).resolve_right (fun ⟨uninit, _⟩ => keep.price listed entry ?_)
  have zero := uninit.sqrtPrice
  unfold viewOn at zero
  dsimp only at zero
  rwa [ite_eq_left (mem_poolKeysOf_iff.mp listed).2] at zero

/-- A static balance query is a balance query. -/
theorem IsStaticBalanceQuery.query {ctx : CallContext} {c : Address} {s : Spawn}
    (h : IsStaticBalanceQuery ctx c s) : IsBalanceQuery manager c ctx s := h.1

/-- The frame's entry is a segment start, resumed from nothing. -/
theorem segStartDone_entry (F : Frame.Run.Node) : SegStartDone F none F := Or.inl ⟨rfl, rfl⟩

end Blanc.V4.Proof
