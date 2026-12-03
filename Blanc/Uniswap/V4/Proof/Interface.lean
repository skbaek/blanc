import Blanc.Uniswap.V4.Solvency
import Blanc.Uniswap.V4.FeeAccrual
import Blanc.CL.Model.Export
import Blanc.Chain.SpineBridge
import Blanc.Chain.FrameFacts
import Jaune.FrameRun.Entered

/-!
# The interface between the bytecode walks and the history induction (v2)

Goal `blanc-uniswap-line-v1`, episode mac-uni-iface-v2. The frozen `v4_solvent`,
`v4_solvent_ether` and `v4_fees_accrue` are proved by two machines: the walk side proves, from the
deployed manager's bytecode, the hypotheses `SegmentRules`, `SwapRefines`, `DonateRefines` and
`GrowthFrame` below; the history side proves the frozen statements from them by induction over
the kept places of a history (design `proof/interface.md`). This module fixes the hypotheses in
Lean, as the walk side's review (`lift/interface-review-wsl.md`) restated the text draft
(`proof/Interface.lean.txt`). It holds definitions only, and a few sanity facts.

**Segments are named by spine nodes**, not list indices (review item (a)): a frame `F` (its first
node), a segment start `n` (`SegStartAt F prev n`, with `prev` the call whose return `n` resumes
at), and a segment end `m ∈ spine n.run` (`SegEndN n m`); what the segment hashes is `segPreN n m`,
and the worlds are `nodeWorldN n`, `nodeWorldN m`. `SegmentNodesStatement` states how the history's
index-based bridge (`Blanc.Chain.SegmentBridgeStatement`, over `SegStart`, `SegEnd`, `segPre`)
meets this form; it is owed by the history side.

**What a walk must prove, preimage by preimage** (the review's main finding). A clause that names
a word by a specific preimage (`deltaPre caller c`, `tickPre key t₀`, a claim's holder, the pool's
key) needs the walk to show that this very preimage is among `S ++ segPreN n m`: **value
identity**. A clause that needs only "every word written is a plain slot, a transient constant, or
a record word of *some* hashed preimage of a fixed shape" (with the pool's id pinned to its key,
`pid = key.id`, by the layout bridge) needs only **provenance**, which the store-key checker can
record. Each clause below carries its mark in its docstring:

* `[value identity]`: the walk shows the named preimage is hashed (node-indexed CPS kit);
* `[provenance]`: shape-level attribution suffices (store-key checker under `H ++` the hashes);
* `[no preimage]`: the clause reads only the transient constants or a call's reply;
* `[antecedent]`: the history supplies it; the walk only uses it.

The definitions shared with the history's invariant (`PreApart` … `book`) were provisional in
`Blanc/Uniswap/V4/Proof/Book.lean` and now live here; `Book.lean` imports this module.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

noncomputable section

open Classical

/-! ## 1. Segments of a manager frame, by spine nodes -/

/-- The nodes of the spine from `n` up to and including `m`, for `m ∈ spine n.run` (whose own
spine is then a suffix of `n`'s). -/
def segNodes (n m : Frame.Run.Node) : List Frame.Run.Node :=
  (Frame.Run.spine n.run).take ((Frame.Run.spine n.run).length - (Frame.Run.spine m.run).length + 1)

/-- **The byte strings the segment's `KECCAK256` steps hash**, from node `n` to node `m`. -/
def segPreN (n m : Frame.Run.Node) : List Bytes :=
  (segNodes n m).filterMap fun x => hashedAt? (bare x)

/-- The inputs already hashed on the frame's spine before the start of this segment. -/
def PriorFrameHashes (F n : Frame.Run.Node) (S : List Bytes) : Prop :=
  ∀ P, Frame.Run.spine F.run = P ++ Frame.Run.spine n.run →
    ∀ x ∈ P.filterMap (fun w => hashedAt? (bare w)), x ∈ S

/-- The world at the start of a node. -/
def nodeWorldN (n : Frame.Run.Node) : World := n.start.state.world

/-- **A segment start** `n` of the frame `F`, with the call it resumes from: the frame's first node
(`prev = none`); the node a caller resumes at after a call `c` of the frame whose child ran code
(`prev = some c`); or a call of the frame that finished at entry (`prev = none`), whose own step
belongs to the segment it starts. -/
def SegStartAt (F : Frame.Run.Node) (prev : Option Frame.Run.Node) (n : Frame.Run.Node) : Prop :=
  (prev = none ∧ n = F) ∨
    (∃ c, prev = some c ∧ c ∈ Frame.Run.spine F.run ∧ IsRanCall c = true ∧ c.parentNext = some n) ∨
    (prev = none ∧ n ∈ Frame.Run.spine F.run ∧ IsDoneCall n = true)

/-- `n` is a segment start of `F`. -/
def SegStartN (F n : Frame.Run.Node) : Prop := ∃ prev, SegStartAt F prev n

/-- **The end `m` of the segment starting at `n`**: the first node of `spine n.run` that calls out
or finishes the frame, `m ≠ n` when `n` is itself a call that finished at entry. -/
def SegEndN (n m : Frame.Run.Node) : Prop :=
  m ∈ Frame.Run.spine n.run ∧ (IsCallNode m || IsFinishNode m) = true ∧ (m = n → IsDoneCall m = false) ∧
    ∀ x ∈ Frame.Run.spine n.run, m ∈ Frame.Run.spine x.run → x ≠ m →
      (IsCallNode x || IsFinishNode x) = false ∨ (x = n ∧ IsDoneCall x = true)

/-- The call a segment's start resumes from, with its result (`none` unless it starts at a return). -/
def startSpawnN (prev : Option Frame.Run.Node) : Option Spawn := prev.bind nodeSpawn

/-- **How the index form meets the node form** (owed by the history side; route: the spine of the
`i`-th node is the spine's `drop i`, and `spine_next`). For a segment `[i, k]` of a frame's spine in
the bridge's index form, the nodes at `i` and `k` are a node segment with the same start spawn, end
spawn, worlds and hashed preimages. -/
def SegmentNodesStatement : Prop :=
  ∀ (F : Frame.Run.Node) (i k : Nat) (n m : Frame.Run.Node),
    (Frame.Run.spine F.run)[i]? = some n → (Frame.Run.spine F.run)[k]? = some m →
    SegStart (Frame.Run.spine F.run) i → SegEnd (Frame.Run.spine F.run) i k →
    ∃ prev, SegStartAt F prev n ∧ startSpawnN prev = startSpawn (Frame.Run.spine F.run) i ∧
      SegEndN n m ∧ segPreN n m = segPre (Frame.Run.spine F.run) i k ∧
      nodeWorldN n = nodeWorld (Frame.Run.spine F.run) i ∧
      nodeWorldN m = nodeWorld (Frame.Run.spine F.run) k ∧
      nodeSpawn m = endSpawn (Frame.Run.spine F.run) k

/-- **A frame of the manager**: it runs as the manager, with the manager's deployed code, entered
fresh (Jaune's `Frame.Running.Entered`, which `KeptHistory.frames_entered` gives for every frame of
a history), under a fork without state gas (every covered fork, Cancun to BPO2). -/
structure ManagerFrame (F : Frame.Run.Node) : Prop where
  runsAs : RunsAs manager F.start.context = true
  code : F.start.context.code = managerCode
  entered : F.start.Entered
  noStateGas : F.start.context.block.rules.stateGas = none

/-- **Static calls keep the protected accounts** (review item (g), replacing
`Blanc.Lift.AllStaticWorldPreserved`): every static call in the frame's tree that succeeds returns
a world that keeps, from the child's entered world, the whole transient storage and the storage,
code and nonce of every protected account (`Blanc.Chain.ProtectedKept`). `[antecedent]`: the
history discharges it from `Blanc.Chain.static_run_keeps` (with `call_entry_world` for the entered
world); the walks use it only for the manager and the token, both protected. -/
def AllStaticProtectedKept (F : Frame.Run.Node) : Prop :=
  ∀ c ∈ Frame.Run.calls F.run, c.child.message.context.isStatic = true →
    ∀ out gas sg w' sub trail, c.result = .ok (.success out gas sg w' sub trail) →
      ProtectedKept c.child.enteredWorld w'

/-- **The frame's sizes** (review item 10): the frame's calldata is below `2^128`, and every reply a
call of the frame's own spine returns is below `2^63` bytes (the walks' `hcd_len`, `hout_lt`).
`[antecedent]`. The history supplies both bounds via `History.frame_start_sizes`. -/
def FrameSized (F : Frame.Run.Node) : Prop :=
  F.start.context.calldata.length < 2 ^ 128 ∧
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → ∀ out, replyBytes? s.result = some out →
      out.length < 2 ^ 63

/-! ## 2. The hash side: what the history passes the walk -/

/-- **Hash separation over a list of preimages**: the body of `Blanc.Chain.SlotsApart` for the
manager's offsets and plain slots, over an explicit list. `HashesApart hist p q L` is this for
`spanPre manager hist p q ++ L.toList ++ constantPres`, so any sublist inherits it. `[antecedent]` -/
def PreApart (P : List Bytes) : Prop :=
  (∀ x ∈ P, ∀ y ∈ P, ∀ i ∈ slotOffsets, ∀ j ∈ slotOffsets, hashSlot x i = hashSlot y j → x = y ∧ i = j) ∧
    ∀ x ∈ P, ∀ i ∈ slotOffsets, ∀ n < plainSlots, hashSlot x i ≠ n

/-- **Fresh words read zero**: every preimage in `new` that is neither in `S` nor one of the four
transient constants' strings has zero persistent and transient words at every record offset in
`w`. The constants are excluded (hist-b finding 1): a constant's word at offset `2^256 − 1` is a live
transient word; the walk excludes them by length (constants are 6 to 17 bytes, the manager's
preimages 64 or 160). `[antecedent]`: H2 (`freshZero_at`). -/
def FreshZero (S new : List Bytes) (w : World) : Prop :=
  ∀ x ∈ new, x ∉ S → x ∉ constantPres → ∀ j ∈ slotOffsets,
    sload manager w (hashSlot x j) = 0 ∧ tload manager w (hashSlot x j) = 0

/-- A slot is **attributed** to a list of preimages: a plain slot, or a record word of one of them. -/
def Attributed (P : List Bytes) (k : Nat) : Prop :=
  k < plainSlots ∨ ∃ x ∈ P, ∃ j ∈ slotOffsets, k = hashSlot x j

/-! ## 3. The book: what the ledger reads, masked to the hashed preimages -/

/-- The `i`-th 32-byte word of a byte string, as a number. -/
def wordAt (x : Bytes) (i : Nat) : Nat := (Bytes.toU256 ((x.drop (32 * i)).take 32)).toNat

/-- The pool key a 160-byte id preimage encodes (fields read back at the contract's widths). -/
def keyOfPre (x : Bytes) : PoolKey where
  currency0 := wordAddr (wordAt x 0)
  currency1 := wordAddr (wordAt x 1)
  fee := ⟨wordAt x 2 % 2 ^ 24, Nat.mod_lt _ (Nat.two_pow_pos 24)⟩
  tickSpacing := TickIndex.ofInt (wordAt x 3 : Int)
  hooks := wordAddr (wordAt x 4)

/-- **The pools touched**: the keys whose id and base preimages are both in `S`. -/
def poolKeysOf (S : List Bytes) : List PoolKey :=
  (S.filterMap fun x =>
    let key := keyOfPre x
    if x.length = 160 ∧ key.idPre = x ∧ poolPre key ∈ S then some key else none).dedup

/-- **The claim holders touched**: the holders whose inner claim preimage `h ‖ 4` is in `S`. -/
def claimHoldersOf (S : List Bytes) : List Address :=
  (S.filterMap fun x =>
    if x.length = 64 ∧ claimInnerPre (wordAddr (wordAt x 0)) = x then some (wordAddr (wordAt x 0)) else none).dedup

/-- **The accounts with a touched delta** in `c`: those `a` with `a ‖ c` itself in `S`, by the
exact filter `deltaPre (wordAddr (wordAt x 0)) c = x` (review item (d); the text draft's
`x.drop 32 = addrWord c` also admitted, for instance, a pool's `poolPre`, whose first word need not
be an address). `Blanc.V4.deltaAccounts` (`Ledger.lean`) keeps its own filter until F3's freeze. -/
def deltaAccountsOf (S : List Bytes) (c : Address) : List Address :=
  (S.filterMap fun x => if deltaPre (wordAddr (wordAt x 0)) c = x then some (wordAddr (wordAt x 0)) else none).dedup

/-- The touched delta preimages `target ‖ currency` (both words address-shaped). -/
def deltaPresOf (S : List Bytes) : List Bytes :=
  (S.filter fun x => x.length = 64 ∧ deltaPre (wordAddr (wordAt x 0)) (wordAddr (wordAt x 1)) = x).dedup

/-- The number of nonzero touched delta words. -/
def nonzeroDeltas (S : List Bytes) (w : World) : Nat :=
  ((deltaPresOf S).filter fun x => tload manager w (hashSlot x 0) ≠ 0).length

/-- The position a key of the model's key type names in pool `key`. -/
def posOf (key : PoolKey) (k : Blanc.CL.Model.V4KeyW) : Pos :=
  ⟨key, k.1.owner.toU256.toAddress, ⟨k.1.lower, k.2.2.1⟩, ⟨k.1.upper, k.2.2.2.1⟩, k.1.salt.toU256⟩

/-- **A pool's stored words, masked to `S`**: a word whose preimage (the pool's base, a tick's, a
bitmap word's, a position's) is not in `S` reads as zero. Under the frozen premise an unhashed word
can collide with a written slot, so a ghost can refine only the masked store (risk R1). -/
def viewOn (S : List Bytes) (w : World) (key : PoolKey) : Blanc.CL.PoolView where
  sqrtPrice := if poolPre key ∈ S then sqrtPrice w key else 0
  tick := if poolPre key ∈ S then tick w key else 0
  protocolFee := if poolPre key ∈ S then protocolFee w key else 0
  lpFee := if poolPre key ∈ S then lpFee w key else 0
  liquidity := if poolPre key ∈ S then liquidity w key else 0
  feeGrowthGlobal0 := if poolPre key ∈ S then feeGrowthGlobal w key 0 else 0
  feeGrowthGlobal1 := if poolPre key ∈ S then feeGrowthGlobal w key 1 else 0
  tickSpacing := key.tickSpacing
  bitmap := fun pos => if bitmapPre key pos ∈ S then bitmapWord w key pos else 0
  ticks := fun t => if tickPre key t ∈ S then tickInfo w key t else ⟨0, 0, 0, 0⟩

/-- The masked store C2's relation is asked of (replaces the Lift's `worldPoolStore` in proofs).
A position record is read for a model key only when both its 64-byte record preimage and the key's
own 58-byte packed preimage `Pos.keyPre` are in `S`: the record preimage holds only the key's
256-bit hash, so distinct keys of the model's key type can share a record, and the key preimage
separates them (two listed key preimages with equal hashes are equal, `PreApart`). -/
def poolStoreOn (S : List Bytes) (w : World) (key : PoolKey) :
    Blanc.CL.Model.Store Blanc.CL.Model.V4KeyW where
  view := viewOn S w key
  positions := fun k =>
    if positionPre (posOf key k) ∈ S ∧ (posOf key k).keyPre ∈ S then
      ⟨positionLiquidity w (posOf key k), positionLast w (posOf key k) 0, positionLast w (posOf key k) 1⟩
    else ⟨0, 0, 0⟩

/-- **The ghost**: a C2 model pool for every pool key. -/
abbrev Ghost : Type := PoolKey → Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW

/-- **An uninitialised pool's words read zero**, for a pool's view and position records: the
price, the active liquidity, both global fee growths, and every tick record, bitmap word and
position record. `initialize` writes only `slot0`, so the model pool it creates
(`Blanc.CL.Model.initPool`) is refined exactly when these words read zero; every later operation
on the pool reads them. Stated of the view and the positions (not of `S` and the world) so that a
rewrite of `viewOn` or `poolStoreOn` reaches it. -/
structure PoolUninit (v : Blanc.CL.PoolView)
    (pos : Blanc.CL.Model.V4KeyW → Blanc.CL.Model.PositionStore) : Prop where
  sqrtPrice : v.sqrtPrice = 0
  liquidity : v.liquidity = 0
  global0 : v.feeGrowthGlobal0 = 0
  global1 : v.feeGrowthGlobal1 = 0
  ticks : ∀ t, v.ticks t = ⟨0, 0, 0, 0⟩
  bitmap : ∀ p, v.bitmap p = 0
  positions : ∀ k, pos k = ⟨0, 0, 0⟩

/-- **The ghost is related to the world** over `S`: every touched pool is either a model pool
keeping C2's invariant that the masked store refines, with its currencies in the order
`initialize` checks (`currency0 < currency1` as `uint160`), or uninitialised: every masked word of the
pool reads zero (`PoolUninit`; review item 4: an `initialize` segment cannot meet ticks carrying
liquidity, and it creates a pool whose untouched words refine the empty model pool), and its
potential is zero. `[value identity]` when a walk re-establishes it: the model step's tick,
position and bitmap words are the named preimages'. -/
def RelOn (S : List Bytes) (w : World) (G : Ghost) : Prop :=
  ∀ key ∈ poolKeysOf S,
    (Blanc.CL.Model.Inv (G key) ∧ Blanc.CL.Model.Refines (poolStoreOn S w key) (G key) ∧
        key.currency0.toU256.toNat < key.currency1.toU256.toNat) ∨
      (PoolUninit (viewOn S w key) (poolStoreOn S w key).positions ∧ ∀ i, (G key).potential i = 0)

/-- **The book** of currency `c`: the claims of the touched holders, the accrued protocol fees as
stored, each touched pool's potential on `c`'s side, and the touched posted deltas, every word
masked to `S`. The stored fees are used, not the unwrapped ones: the contract adds to them
unchecked, and a wrap only lowers the book. -/
def book (S : List Bytes) (w : World) (G : Ghost) (c : Address) : ℚ :=
  ((claimHoldersOf S).map fun h => if claimOuterPre h c ∈ S then (claimBalance w c h : ℚ) else 0).sum
    + (if feesPre c ∈ S then (protocolFeesAccrued w c : ℚ) else 0)
    + ((poolKeysOf S).map fun key => match key.side c with
        | some i => (G key).potential i
        | none => 0).sum
    + ((deltaAccountsOf S c).map fun a => (delta w a c : ℚ)).sum

/-- The amount an after-hook call leaves computed and not posted (`Blanc.V4.pendingAmount`, which
reads only the site's context and the spawn). -/
def pendingOf (c : Address) (ctx : CallContext) : Option Spawn → Int
  | some s => pendingAmount c ⟨0, ctx, s, none, []⟩
  | none => 0

/-- What a call the manager makes may still take of `c` from its call step: a token transfer's
amount (`transferAmount?`), or for ether (`c = 0`) the call's value. -/
def openedAllow (c : Address) (ctx : CallContext) : Option Spawn → Nat
  | some s =>
    if c = 0 then (if s.child.message.transfersValue then s.child.message.context.value.toNat else 0)
    else (transferAmount? manager c ctx s).getD 0
  | none => 0

/-- **The credit a segment may post beyond its book**: for ether, the frame's call value when the
segment starts at the frame's entry (a native `settle`); for a token `c`, the decoded reply minus
the saved reserve, when the segment starts at the return of a balance query of `c` by the manager,
`c` was synced at the start and is no longer synced at the end (`settle`). -/
def credit (F : Frame.Run.Node) (prev : Option Frame.Run.Node) (n : Frame.Run.Node) (w₀ w₁ : World)
    (c : Address) : ℚ :=
  (if c = 0 ∧ prev = none ∧ n = F then (F.start.context.value.toNat : ℚ) else 0) +
    (if c ≠ 0 ∧ syncedCurrency w₀ = c ∧ syncedCurrency w₁ ≠ c then
      match startSpawnN prev with
      | some s =>
        match decodedWord? s.result with
        | some x => if IsBalanceQuery manager c F.start.context s then (x : ℚ) - (syncedReserve w₀ : ℚ) else 0
        | none => 0
      | none => 0
    else 0)

/-! ## 4. The segment hypothesis (F4) -/

/-- **What one segment does**, from the world at its start `n` (preimages hashed so far `S`, ghost
`G`, resumed call `prev`) to the world at its end `m` (preimages `S ++ segPreN n m`, ghost `G'`). -/
structure SegmentEffect (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node)
    (n m : Frame.Run.Node) (G G' : Ghost) : Prop where
  /-- For every currency, the book plus what the call at the end suspends (after-hook) or opens
  (transfer, value) is at most the book plus what the start's resumed after-hook posts, plus the
  credit: the whole of I1 and I2's arithmetic for the segment (H0). `[value identity]`: the walk
  shows the delta it posts is `deltaPre caller c`'s, the claim it moves the holder's, the pool the
  calldata key's, each among `S ++ segPreN n m`. -/
  book : ∀ c : Address,
    book (S ++ segPreN n m) (nodeWorldN m) G' c
        + (pendingOf c F.start.context (nodeSpawn m) : ℚ)
        + (openedAllow c F.start.context (nodeSpawn m) : ℚ)
      ≤ book S (nodeWorldN n) G c
        + (pendingOf c F.start.context (startSpawnN prev) : ℚ)
        + credit F prev n (nodeWorldN n) (nodeWorldN m) c
  /-- A token synced at the end was synced with the same reserve at the start, or the segment saved
  as reserve the decoded reply of a balance query of that token by the manager (`sync`).
  `[no preimage]`: the synced pair's two transient constants and the resumed call's reply. -/
  synced : ∀ c : Address, c ≠ 0 → syncedCurrency (nodeWorldN m) = c →
    (syncedCurrency (nodeWorldN n) = c ∧ syncedReserve (nodeWorldN m) = syncedReserve (nodeWorldN n)) ∨
      ∃ s x, startSpawnN prev = some s ∧ IsBalanceQuery manager c F.start.context s ∧
        decodedWord? s.result = some x ∧ syncedReserve (nodeWorldN m) = x
  /-- From a locked start, no touched delta word and not the count moves. `[provenance]`: a locked
  segment writes no delta word (every delta-writing entry reverts locked), and the count is a
  constant. -/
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
  `[provenance]`: every delta word written is a record word of some hashed `a ‖ c` of address
  shape, hence in `deltaPresOf (S ++ segPreN n m)`; which `a` and `c` it is does not matter. -/
  count : ((deltaCount (nodeWorldN m) : Int) - (deltaCount (nodeWorldN n) : Int)) % 2 ^ 256 =
    ((nonzeroDeltas (S ++ segPreN n m) (nodeWorldN m) : Int) - (nonzeroDeltas S (nodeWorldN n) : Int)) % 2 ^ 256
  /-- A manager word (persistent or transient) not attributed to the hashed preimages and the
  constants is unchanged. `[provenance]` (review item (f)). -/
  frame : ∀ k < 2 ^ 256, ¬ Attributed (S ++ segPreN n m ++ constantPres) k →
    sload manager (nodeWorldN m) k = sload manager (nodeWorldN n) k ∧
      tload manager (nodeWorldN m) k = tload manager (nodeWorldN n) k

/-- **The segment hypothesis** (the walks' deliverable for F4). For every finished frame `F` of the
manager whose static calls keep the protected accounts and whose sizes fit, every segment `n … m`
of its spine, every list `S` of preimages and every ghost related to the world at the start: if the
preimages are hash-separated, and those the segment hashes first (none of them a constant's
string) have zero words at the start, then some ghost is related to the world at the end over the
extended list, and the segment does what `SegmentEffect` says. Nothing about the token's balance,
the children's behaviour, or any hook is assumed or promised. -/
def SegmentRules : Prop :=
  ∀ (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node) (G : Ghost),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    SegStartAt F prev n → SegEndN n m →
    PreApart (S ++ segPreN n m ++ constantPres) →
    FreshZero S (segPreN n m) (nodeWorldN n) →
    RelOn S (nodeWorldN n) G →
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffect F S prev n m G G'

/-! ## 5. The swap hypothesis (F11) and its two companions -/

/-- The key a manager frame's calldata names (its first argument). -/
def frameKey (F : Frame.Run.Node) : PoolKey := calldataKey F.start.context.calldata 0

/-- The frame's first call, if any. -/
def firstCallNode (F : Frame.Run.Node) : Option Frame.Run.Node := (Frame.Run.spine F.run).find? IsCallNode

/-- **The before-callback**: the frame's first call, when it selects `sel`. -/
def beforeCall (F : Frame.Run.Node) (sel : Nat) : Option Frame.Run.Node :=
  match firstCallNode F with
  | some c =>
    match nodeSpawn c with
    | some s => if calldataSelector s.child.message.context.calldata = sel then some c else none
    | none => none
  | none => none

/-- The before-callback's spawn, with its reply (`Blanc.V4.swapParams` reads it). -/
def beforeSpawn (F : Frame.Run.Node) (sel : Nat) : Option Spawn := (beforeCall F sel).bind nodeSpawn

/-- **The node of the statement's update place** (`Blanc.V4.updatePlace`): the node the frame
resumes at after its before-callback when there is one, and otherwise the node after the entry. -/
def updateNode (F : Frame.Run.Node) (sel : Nat) : Option Frame.Run.Node :=
  match beforeCall F sel with
  | some c => c.parentNext
  | none => F.parentNext

/-- **The start of the update segment**: the resumption after a before-callback that ran code
(resumed from it), the callback itself when it finished at entry, and the entry otherwise. -/
def IsUpdateStart (F : Frame.Run.Node) (sel : Nat) (prev : Option Frame.Run.Node) (n : Frame.Run.Node) : Prop :=
  match beforeCall F sel with
  | some c => if IsRanCall c = true then prev = some c ∧ c.parentNext = some n else prev = none ∧ n = c
  | none => prev = none ∧ n = F

/-- **A sane view**, as `Blanc.CL.swap_ne_outOfFuel` asks of it: a tick spacing in `[1, 32767]`, a
stored tick in `[MIN_TICK − 1, MAX_TICK]`, and valid protocol and LP fees (C2's `FeesValid`). The
history derives it from `RelOn` and C2's `Inv` (`viewSane_toView`). -/
def ViewSane (v : Blanc.CL.PoolView) : Prop :=
  1 ≤ v.tickSpacing ∧ v.tickSpacing ≤ 32767 ∧ -887273 ≤ v.tick ∧ v.tick ≤ 887272 ∧
    v.protocolFee % 4096 ≤ 1000 ∧ v.protocolFee / 4096 ≤ 1000 ∧ v.lpFee ≤ Blanc.CL.LPFeeLibrary.maxLPFee

instance (v : Blanc.CL.PoolView) : Decidable (ViewSane v) := by unfold ViewSane; infer_instance

/-- Two views of a pool agree on what the fee-growth readers and the next swap read: price, tick,
active liquidity, both global growths, and every `int24` tick record whose preimage is in `S`. -/
def ViewAgreesOn (S : List Bytes) (key : PoolKey) (v v' : Blanc.CL.PoolView) : Prop :=
  v.sqrtPrice = v'.sqrtPrice ∧ v.tick = v'.tick ∧ v.liquidity = v'.liquidity ∧
    v.feeGrowthGlobal0 = v'.feeGrowthGlobal0 ∧ v.feeGrowthGlobal1 = v'.feeGrowthGlobal1 ∧
    ∀ t, Blanc.CL.InI 24 t → tickPre key t ∈ S → v.ticks t = v'.ticks t

/-- **The swap hypothesis** (the walks' deliverable for F11). For every finished frame of the
manager whose calldata selects `swap`, with the update segment `n … m` and the update node `u`:
if the pool's stored words at the update node are sane
(review item 2's view-sanity antecedent, `[antecedent]`), and those at the frame's entry are sane
whenever the pool is initialised there (its stored price is nonzero; the history gives both from
`RelOn` at the two segment starts, the entry's uninitialised branch reading a zero price), then the
statement's effective parameters
exist (`Blanc.V4.swapParams`, with the before-callback's reply), the specification's swap from the
stored words at `u` returns some `res` (so `swapCredits` is `ok res.credits`), and
the two facts below hold. The entry antecedent is what lets the walk exclude a `beforeSwap`
callback on the paths whose hook flag or caller skips it: the update node is the node after the
entry only once no such callback is known, and that takes the pool's swap from the entry words.

* the stored words at `m` agree with `res.view` on price, tick, liquidity, both global growths and
  every tick record whose preimage is hashed (`[value identity]`: the pool is the calldata key's);
* every tick whose record the swap changes (each crossed tick whose record moves) has its preimage
  hashed (`[value identity]`: the crossed tick `t₀` is the one the walk hashed). -/
def SwapRefines : Prop :=
  ∀ (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node) (n m u : Frame.Run.Node),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    calldataSelector F.start.context.calldata = selSwap →
    IsUpdateStart F selBeforeSwap prev n → SegEndN n m → updateNode F selBeforeSwap = some u →
    PreApart (S ++ segPreN F m ++ constantPres) →
    FreshZero S (segPreN F m) (nodeWorldN F) →
    ViewSane (poolView (nodeWorldN u) (frameKey F)) →
    ((poolView (nodeWorldN F) (frameKey F)).sqrtPrice ≠ 0 → ViewSane (poolView (nodeWorldN F) (frameKey F))) →
    ∃ q, swapParams F.start.context.calldata (frameKey F) ((beforeSpawn F selBeforeSwap).map (·.result)) = some q ∧
      ∃ res, Blanc.CL.swap (poolView (nodeWorldN u) (frameKey F)) q = .ok res ∧
        ViewAgreesOn (S ++ segPreN F m) (frameKey F) (poolView (nodeWorldN m) (frameKey F)) res.view ∧
        ∀ t, res.view.ticks t ≠ (poolView (nodeWorldN u) (frameKey F)).ticks t →
          tickPre (frameKey F) t ∈ S ++ segPreN F m

/-- **The donation hypothesis**: the same for `donate`, with `Blanc.CL.donateCredit` on each side
(the global growth raised by the credit's growth modulo `2^256`; tick and hashed tick records
unchanged). `[provenance]`, given `pid = key.id`: the donation writes only its pool's two global
growth words (accepted as stated, review item 3). -/
def DonateRefines : Prop :=
  ∀ (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node) (n m u : Frame.Run.Node),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    calldataSelector F.start.context.calldata = selDonate →
    IsUpdateStart F selBeforeDonate prev n → SegEndN n m → updateNode F selBeforeDonate = some u →
    PreApart (S ++ segPreN F m ++ constantPres) →
    FreshZero S (segPreN F m) (nodeWorldN F) →
    ∀ i : Fin 2, ∃ cr, Blanc.CL.donateCredit (poolView (nodeWorldN u) (frameKey F))
          (calldataWord F.start.context.calldata 5) (calldataWord F.start.context.calldata 6) i = some cr ∧
      (poolView (nodeWorldN m) (frameKey F)).feeGrowthGlobal i =
        ((poolView (nodeWorldN u) (frameKey F)).feeGrowthGlobal i + cr.growth.toNat) % 2 ^ 256 ∧
      (poolView (nodeWorldN m) (frameKey F)).tick = (poolView (nodeWorldN u) (frameKey F)).tick ∧
      ∀ t, tickPre (frameKey F) t ∈ S ++ segPreN F m →
        (poolView (nodeWorldN m) (frameKey F)).ticks t = (poolView (nodeWorldN u) (frameKey F)).ticks t

/-- The segment starting at `n` (resumed from `prev`) is the update segment of a swap or donation
of the pool `key`. -/
def IsUpdateSegment (F : Frame.Run.Node) (prev : Option Frame.Run.Node) (n : Frame.Run.Node) (key : PoolKey) :
    Prop :=
  (frameKey F).id = key.id ∧
    ((calldataSelector F.start.context.calldata = selSwap ∧ IsUpdateStart F selBeforeSwap prev n) ∨
      (calldataSelector F.start.context.calldata = selDonate ∧ IsUpdateStart F selBeforeDonate prev n))

/-- **Nothing else moves the growth inside a range** (restated, review item 4). Every other segment
of a finished manager frame keeps `feeGrowthInsideAt` of every pool and range whose key is touched
(`key ∈ poolKeysOf S`), whose base and two ticks are already listed, and whose two
ticks have positive gross liquidity at both ends, given the ghost related to the world at the
segment's start (`RelOn`, whose uninitialised branch has no gross liquidity: an `initialize`
segment then meets no such range). `[provenance]`, given `pid = key.id`: a segment on another pool,
or a liquidity change on other ticks, writes none of these words. The history seeds `S` with
F11's listed preimages (`key.idPre`, `poolPre key`, the two ticks'), which gives the three
membership antecedents. -/
def GrowthFrameAt (F : Frame.Run.Node) : Prop :=
  ∀ (S : List Bytes) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node) (G : Ghost),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    SegStartAt F prev n → SegEndN n m →
    PriorFrameHashes F n S → ((nodeWorldN n).state.get manager).code.size ≠ 0 →
    PreApart (S ++ segPreN n m ++ constantPres) →
    FreshZero S (segPreN n m) (nodeWorldN n) →
    RelOn S (nodeWorldN n) G →
    ∀ (key : PoolKey) (r : TickRange) (side : Fin 2), ¬ IsUpdateSegment F prev n key →
      key ∈ poolKeysOf S → poolPre key ∈ S →
      tickPre key r.lo ∈ S → tickPre key r.hi ∈ S →
      0 < (tickInfo (nodeWorldN n) key r.lo).liquidityGross →
      0 < (tickInfo (nodeWorldN n) key r.hi).liquidityGross →
      0 < (tickInfo (nodeWorldN m) key r.lo).liquidityGross →
      0 < (tickInfo (nodeWorldN m) key r.hi).liquidityGross →
      feeGrowthInsideAt (nodeWorldN m) key side r.lo r.hi = feeGrowthInsideAt (nodeWorldN n) key side r.lo r.hi

/-- The growth frame supplied by every deployed selector. -/
def GrowthFrame : Prop := ∀ F, GrowthFrameAt F

end

/-! ## 6. Sanity: the definitions are not vacuous where a trivial instance exists -/

/-- The frame's entry is a segment start, resumed from nothing. -/
theorem segStartAt_entry (F : Frame.Run.Node) : SegStartAt F none F := Or.inl ⟨rfl, rfl⟩

/-- The empty list of preimages is hash-separated. -/
theorem preApart_nil : PreApart [] :=
  ⟨fun _ hx => absurd hx List.not_mem_nil, fun _ hx => absurd hx List.not_mem_nil⟩

/-- Nothing new is fresh. -/
theorem freshZero_nil (S : List Bytes) (w : World) : FreshZero S [] w :=
  fun _ hx => absurd hx List.not_mem_nil

/-- A plain slot is attributed to any list. -/
theorem attributed_plain (P : List Bytes) {k : Nat} (h : k < plainSlots) : Attributed P k := Or.inl h

/-- C2's invariant makes a model pool's view sane: the view-sanity antecedent of `SwapRefines` is
what `RelOn`'s first branch gives. -/
theorem viewSane_toView {K : Type} [Blanc.CL.Model.PositionKey K] {s : Blanc.CL.Model.Pool K}
    (I : Blanc.CL.Model.Inv s) : ViewSane s.toView := by
  have ht := I.1.tickRange
  refine ⟨I.1.spacing.1, I.1.spacing.2, ?_, ?_, I.2.1, I.2.2.1, I.2.2.2⟩
  · show -887273 ≤ s.tick; omega
  · show s.tick ≤ 887272; omega

end Blanc.V4.Proof
