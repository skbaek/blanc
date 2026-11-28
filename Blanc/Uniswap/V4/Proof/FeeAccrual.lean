import Blanc.Uniswap.V4.Proof.BookFacts
import Blanc.CL.SwapInside

/-!
# Fee accrual (F11) from the interface: statements (history part E)

Goal `blanc-uniswap-line-v1`, episode mac-uni-hist-e-20261128. The frozen `Blanc.V4.v4_fees_accrue`
is to be proved from the walk side's `SwapRefines`, `DonateRefines` and `GrowthFrame`
(`Blanc/Uniswap/V4/Proof/Interface.lean`) with their antecedents. This module states the pieces.

**Per segment** (proved in `FeeAccrualFacts.lean` from the interface and C1):

* `SwapSegmentLawStatement`: the update segment of a kept swap on the pool raises the growth inside
  the range, on the side paid in, by the swap's step credits at ticks in the range (modulo `2^256`),
  and leaves the other side; from `SwapRefines`, H11 (`Blanc.CL.SwapInsideStatement`) and the owed
  facts `SwapKeyHashedStatement`, `KeyOfPreStatement`, `UpdatePrefixStatement`.
* `DonateSegmentLawStatement`: the same for a donation, from `DonateRefines`.

**Owed facts**, each with where it belongs:

* `SwapKeyHashedStatement` (bytecode, value identity): a finished swap frame hashes its calldata
  key's 160-byte id preimage before its update segment ends (`PoolIdLibrary.toId` at the head of
  `swap`). The interface's `SwapRefines` computes with the calldata key `frameKey F`; the frozen
  statement computes with its own `key`, and only `(frameKey F).id = key.id` is known. The two
  differ in the tick spacing the swap searches with, the fee flag and the hook flags unless the
  keys are equal, which needs the calldata key's preimage among the hashed ones (then the hash
  premise and `KeyOfPreStatement` give equality). A donation needs no such fact: `donateCredit`
  reads only the tick and the liquidity, which depend on the key only through its id.
* `KeyOfPreStatement` (encoding): a key's id preimage is 160 bytes and `keyOfPre` reads the key
  back (so the seeded key is in `poolKeysOf`, and the id preimage is injective).
* `UpdatePrefixStatement` (Jaune/bytecode): from the update segment's start to the update node the
  manager's persistent storage does not move (the start is the update node when the callback ran
  code; otherwise one step lies between: `managerCode`'s first instruction `PUSH1`, or a call whose
  child finished at entry, which writes no storage of the caller).
* `ManagerFramesStatement` (Jaune J9 to J11 and `KeptHistory.frames_entered`, with
  `Blanc.Chain.static_run_keeps`): a kept frame entered as the manager after the root is a
  `ManagerFrame`, finished, and keeps protected accounts across its static calls.
* `FrameSizedStatement` (Jaune or history: a gas bound): the frame-size antecedent (`hsize`).
* `GhostAtStatement` (history, part D's induction): at every kept place a ghost is related to the
  world over what the manager hashed so far **and F11's seeds** (`feeSeeds`). Part D carries
  `RelOn` over `spanPre` alone; F11's `GrowthFrame` needs the seeds in `S` (its membership
  antecedents), so part D's ghost induction must be stated over `spanPre ++ L` for a listed `L`
  under `HashesApart … L` (`SegmentRules` and H2 already range over any `S` and any `L`).

* `UnattributedAtStatement` (history, part D's induction; added by part E2): the unattributed
  words are kept at every kept place, H2's premise for the `FreshZero` antecedents.
* `ManagerEntryNotCallStatement`, `ManagerEntryNotFinishStatement` (bytecode, added by part E2):
  the manager's first step is neither a call nor a finish.

**The history assembly** (`FeeHistoryStatement`): the telescoping of the segment laws over the
kept places from `r₁` to `r₂`, with the order of updates (the bridge), undone subtrees skipped
(restoration), the manager's words kept outside its segments (J1), the credits `ok`, and the
sum. Part E2 (`FeeAccrualHistory.lean`) splits it into hops between boundaries.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

noncomputable section

open Classical

/-- **F11's listed preimages**: the pool's id preimage, its base, and the range's two ticks (the
frozen statement's `HashesApart` list). -/
def feeSeeds (key : PoolKey) (r : TickRange) : Finset Bytes :=
  {key.idPre, poolPre key, tickPre key r.lo, tickPre key r.hi}

/-- The side a swap frame's calldata pays in (`Blanc.V4.frameCredits`'s `paid`). -/
def paidOf (cd : Bytes) : Fin 2 := if calldataWord cd 5 ≠ 0 then 0 else 1

/-! ## Owed facts -/

/-- **Owed (bytecode, value identity): a swap hashes its key's id preimage** before its update
segment ends. -/
def SwapKeyHashedStatement : Prop :=
  ∀ (F : Frame.Run.Node) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    calldataSelector F.start.context.calldata = selSwap →
    IsUpdateStart F selBeforeSwap prev n → SegEndN n m → (frameKey F).idPre ∈ segPreN F m

/-- **Owed (encoding): the id preimage is 160 bytes and reads back as its key.** -/
def KeyOfPreStatement : Prop := ∀ k : PoolKey, k.idPre.length = 160 ∧ keyOfPre k.idPre = k

/-- **Owed (Jaune/bytecode): nothing is stored from the update segment's start to the update
node.** -/
def UpdatePrefixStatement : Prop :=
  ∀ (F : Frame.Run.Node) (sel : Nat) (prev : Option Frame.Run.Node) (n u : Frame.Run.Node),
    ManagerFrame F → Frame.rawFinished F.exit = true →
    IsUpdateStart F sel prev n → updateNode F sel = some u →
    ∀ k, sload manager (nodeWorldN u) k = sload manager (nodeWorldN n) k

/-- A kept frame entered as the manager at position `j` of a history, at or after `p`. -/
def KeptManagerEntry (hist : History) (p : hist.Place) (j : Nat) (v : Frame.Run.Visit) : Prop :=
  p.val ≤ j ∧ ∃ pt, hist.points[j]? = some pt ∧ pt.visit = some v ∧ v.frameStart = true ∧
    v.kept = true ∧ pt.rootCommits = true ∧ RunsAs manager v.node.start.context = true

/-- **Owed (Jaune J9–J11, `KeptHistory.frames_entered`, `static_run_keeps`): a kept frame entered
as the manager after the root is a finished manager frame whose static calls keep the protected
accounts.** -/
def ManagerFramesStatement : Prop :=
  ∀ (hist : History) (p : hist.Place) (j : Nat) (v : Frame.Run.Visit), ManagerRooted hist p →
    KeptManagerEntry hist p j v →
    ManagerFrame v.node ∧ Frame.rawFinished v.node.exit = true ∧ AllStaticProtectedKept v.node

/-- **Owed (`hsize`): the frame-size antecedent of every kept manager frame.** -/
def FrameSizedStatement : Prop :=
  ∀ (hist : History) (p : hist.Place) (j : Nat) (v : Frame.Run.Visit), ManagerRooted hist p →
    KeptManagerEntry hist p j v → FrameSized v.node

/-- **Owed (history, part D's induction, seeded): a ghost at every kept place**, related to the
world over what the manager hashed from `p` and the listed preimages. -/
def GhostAtStatement : Prop :=
  ∀ (hist : History) (p q : hist.Place) (L : Finset Bytes), ManagerRooted hist p →
    HashesApart hist p q L → ∀ a : hist.Place, p ≤ a → a ≤ q → (hist.pt a).kept = true →
      ∃ G : Ghost, RelOn (spanPre manager hist p a ++ L.toList) (hist.world a) G

/-- **Owed (history, part D's induction): the unattributed words are kept at every kept place**
(the solvency invariant's `kept` clause, `UnattributedKept`, in `GhostAtStatement`'s shape). Added
by history part E2: the segment laws' `FreshZero` antecedent at a frame's entry is H2
(`freshZero_at`), whose premise is `UnattributedKept` at that place; `GhostAtStatement` does not
give it, and without the walk side's `SegmentRules` (its `frame` clause) nothing in
`FeeHistoryStatement`'s premises constrains the words a segment writes outside the pool. -/
def UnattributedAtStatement : Prop :=
  ∀ (hist : History) (p q : hist.Place) (L : Finset Bytes), ManagerRooted hist p →
    HashesApart hist p q L → ∀ a : hist.Place, p ≤ a → a ≤ q → (hist.pt a).kept = true →
      UnattributedKept hist p a

/-- **Owed (bytecode: `managerCode` begins with `PUSH1`): a manager frame's first step is not a
call** (history part D's `ManagerEntryNotCallStatement`, same shape). -/
def ManagerEntryNotCallStatement : Prop :=
  ∀ F : Frame.Run.Node, ManagerFrame F → IsCallNode F = false

/-- **Owed (bytecode, as above): a manager frame's first step does not finish it.** With the last
fact, the node after the entry exists and is the frame's own, so a swap or donation without a
before-callback has an update node (`updateNode`), and its update place (the point after the
entry) is that node's visit. -/
def ManagerEntryNotFinishStatement : Prop :=
  ∀ F : Frame.Run.Node, ManagerFrame F → IsFinishNode F = false

/-! ## The segment laws -/

/-- **The swap's update segment.** For a finished swap frame of the manager on a key with the id of
`key`, its update segment `n … m` and update node `u`: with the statement's seeds hashed before
the frame (`S`) and among the preimages over which a ghost is related to the world at `n` (`S'`),
and the range's ticks initialised at `n`, the statement's effective parameters exist, the swap
from the stored words at `u` returns `res`, and the growth inside the range at `m` is that at `n`
plus, on the side paid in, `res`'s step credits at ticks in the range, modulo `2^256`. -/
def SwapSegmentLawStatement : Prop :=
  ∀ (F : Frame.Run.Node) (S S' : List Bytes) (prev : Option Frame.Run.Node) (n m u : Frame.Run.Node)
    (G : Ghost) (key : PoolKey) (r : TickRange),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    calldataSelector F.start.context.calldata = selSwap → (frameKey F).id = key.id →
    IsUpdateStart F selBeforeSwap prev n → SegEndN n m → updateNode F selBeforeSwap = some u →
    PreApart (S ++ segPreN F m ++ constantPres) → FreshZero S (segPreN F m) (nodeWorldN F) →
    key.idPre ∈ S → tickPre key r.lo ∈ S → tickPre key r.hi ∈ S →
    key.idPre ∈ S' → poolPre key ∈ S' → tickPre key r.lo ∈ S' → tickPre key r.hi ∈ S' →
    RelOn S' (nodeWorldN n) G →
    0 < (tickInfo (nodeWorldN n) key r.lo).liquidityGross →
    0 < (tickInfo (nodeWorldN n) key r.hi).liquidityGross →
    ∃ q, swapParams F.start.context.calldata key (beforeSpawn F selBeforeSwap) = some q ∧
      ∃ res, Blanc.CL.swap (poolView (nodeWorldN u) key) q = .ok res ∧
        ∀ i : Fin 2, feeGrowthInsideAt (nodeWorldN m) key i r.lo r.hi =
          (feeGrowthInsideAt (nodeWorldN n) key i r.lo r.hi +
            if i = paidOf F.start.context.calldata then Blanc.CL.creditsIn r.lo r.hi res.credits else 0)
            % 2 ^ 256

/-- **The donation's update segment.** For a finished donation frame of the manager on a key with
the id of `key`: on each side, the donation's credit exists and the growth inside the range at
`m` is that at `n` plus the credit when its tick (the stored tick at `u`) is in the range, modulo
`2^256`. -/
def DonateSegmentLawStatement : Prop :=
  ∀ (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node) (n m u : Frame.Run.Node)
    (key : PoolKey) (r : TickRange),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    calldataSelector F.start.context.calldata = selDonate → (frameKey F).id = key.id →
    IsUpdateStart F selBeforeDonate prev n → SegEndN n m → updateNode F selBeforeDonate = some u →
    PreApart (S ++ segPreN F m ++ constantPres) → FreshZero S (segPreN F m) (nodeWorldN F) →
    tickPre key r.lo ∈ S → tickPre key r.hi ∈ S →
    ∀ i : Fin 2, ∃ cr, Blanc.CL.donateCredit (poolView (nodeWorldN u) key)
        (calldataWord F.start.context.calldata 5) (calldataWord F.start.context.calldata 6) i = some cr ∧
      feeGrowthInsideAt (nodeWorldN m) key i r.lo r.hi =
        (feeGrowthInsideAt (nodeWorldN n) key i r.lo r.hi +
          if r.Contains cr.tick then cr.growth else 0) % 2 ^ 256

/-! ## The history assembly and the target -/

/-- **The history assembly** (history part E2). From the segment laws, the interface's
`GrowthFrame`, the manager-frame facts, the seeded ghost, the kept unattributed words, and the
frozen antecedents, the frozen statement: the telescoping over kept places from `r₁` to `r₂` (bridge
H3 for the order of updates and the worlds, restoration H7 for undone subtrees, J1 for every
transition outside a manager segment, H2 for the fresh-zero antecedents, the credits `ok` from the
segment laws, and the sum).

Part E2 added three premises, each an owed fact already named elsewhere: `UnattributedAtStatement`
(H2's premise; the solvency invariant's `kept` clause), `KeyOfPreStatement` (part E's; it puts the
statement's key in `poolKeysOf`, as `GrowthFrame` asks) and the two entry facts (part D's
`ManagerEntryNotCallStatement`, and its companion `ManagerEntryNotFinishStatement`). -/
def FeeHistoryStatement : Prop :=
  SwapSegmentLawStatement → DonateSegmentLawStatement → GrowthFrame →
    ManagerFramesStatement → FrameSizedStatement → GhostAtStatement → UnattributedAtStatement →
    KeyOfPreStatement → ManagerEntryNotCallStatement → ManagerEntryNotFinishStatement → v4_fees_accrue

end

end Blanc.V4.Proof
