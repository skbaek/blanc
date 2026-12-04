import Blanc.Uniswap.V4.Proof.SolvencyStatements
import Blanc.Uniswap.V4.Proof.OwedEncoding
import Blanc.Chain.Recipients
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
  back. Together with the seeded base preimage it puts the key in `poolKeysOf`. The round trip
  also makes the id preimage injective.
* `UpdatePrefixStatement` (Jaune/bytecode): from the update segment's start to the update node the
  manager's persistent storage does not move (the start is the update node when the callback ran
  code; otherwise one step lies between: `managerCode`'s first instruction `PUSH1`, or a call whose
  child finished at entry, which writes no storage of the caller).
* `KeptManagerFramesStatement` (Jaune J9 to J11 and `KeptHistory.frames_entered`, with
  `Blanc.Chain.static_run_keeps`): a kept frame entered as the manager after the root is a
  `ManagerFrame`, finished, and keeps protected accounts across its static calls.
* `FrameSizedStatement` (Jaune or history: a gas bound): the frame-size antecedent (`hsize`).
* `GhostAtStatement` (history, part D's induction): at every history boundary a ghost is related to the
  world over what the manager hashed so far **and F11's seeds** (`feeSeeds`). The ghost induction carries the seeds under the same finite hash premise.

* `UnattributedAtStatement` (history, part D's induction; added by part E2): the unattributed
  words are kept at every history boundary, H2's premise for the `FreshZero` antecedents.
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

/-- **Owed (Jaune/bytecode): nothing is stored from the update segment's start to the update
node.** -/
def UpdatePrefixStatement : Prop :=
  ∀ (F : Frame.Run.Node) (sel : Nat) (prev : Option Frame.Run.Node) (n u : Frame.Run.Node),
    ManagerFrame F → RecipientOK F.start →
    IsUpdateStart F sel prev n → updateNode F sel = some u →
    ∀ k, sload manager (nodeWorldN u) k = sload manager (nodeWorldN n) k

/-- A kept frame entered as the manager at position `j` of a history, at or after `p`. -/
def KeptManagerEntry (hist : History) (p : hist.Place) (j : Nat) (v : Frame.Run.Visit) : Prop :=
  p.val ≤ j ∧ ∃ pt, hist.points[j]? = some pt ∧ pt.visit = some v ∧ v.frameStart = true ∧
    v.kept = true ∧ pt.rootCommits = true ∧ RunsAs manager v.node.start.context = true

/-- **Owed (Jaune J9–J11, `KeptHistory.frames_entered`, `static_run_keeps`): a kept frame entered
as the manager after the root is a finished manager frame whose static calls keep the protected
accounts.** -/
def KeptManagerFramesStatement : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (p : hist.Place) (j : Nat) (v : Frame.Run.Visit),
    ManagerRooted hist p → KeptManagerEntry hist p j v →
    ManagerFrame v.node ∧ Frame.rawFinished v.node.exit = true ∧ AllStaticProtectedKept v.node

/-- **Owed (bytecode): a manager frame's first step does not finish it.** With the last
fact, the node after the entry exists and is the frame's own, so a swap or donation without a
before-callback has an update node (`updateNode`), and its update place (the point after the
entry) is that node's visit. -/
def ManagerEntryNotFinishStatement : Prop :=
  ∀ F : Frame.Run.Node, ManagerFrame F → IsFinishNode F = false

/-! ## The segment laws -/

/-- **The swap's update segment.** For a finished swap frame of the manager on a key with the id of
`key`, its update segment `n … m` and update node `u`: with the statement's seeds hashed before
the frame (`S`) and among the preimages over which a ghost is related to the world at `n` (`S'`),
the pool's id and base among those over which a ghost is related to the world at the frame's entry
(`S₀`, for `SwapRefines`'s entry antecedent),
and the range's ticks initialised at `n`, the statement's effective parameters exist, the swap
from the stored words at `u` returns `res`, and the growth inside the range at `m` is that at `n`
plus, on the side paid in, `res`'s step credits at ticks in the range, modulo `2^256`. -/
def SwapSegmentLawStatement : Prop :=
  ∀ (F : Frame.Run.Node) (S S' S₀ : List Bytes) (prev : Option Frame.Run.Node) (n m u : Frame.Run.Node)
    (G G₀ : Ghost) (key : PoolKey) (r : TickRange),
    ManagerFrame F → RecipientOK F.start → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    calldataSelector F.start.context.calldata = selSwap → (frameKey F).id = key.id →
    IsUpdateStart F selBeforeSwap prev n → SegEndN n m → updateNode F selBeforeSwap = some u →
    PreApart (S ++ segPreN F m ++ constantPres) → FreshZero S (segPreN F m) (nodeWorldN F) →
    key.idPre ∈ S → tickPre key r.lo ∈ S → tickPre key r.hi ∈ S →
    key.idPre ∈ S' → poolPre key ∈ S' → tickPre key r.lo ∈ S' → tickPre key r.hi ∈ S' →
    RelOn S' (nodeWorldN n) G →
    key.idPre ∈ S₀ → poolPre key ∈ S₀ → RelOn S₀ (nodeWorldN F) G₀ →
    0 < (tickInfo (nodeWorldN n) key r.lo).liquidityGross →
    0 < (tickInfo (nodeWorldN n) key r.hi).liquidityGross →
    ∃ q, swapParams F.start.context.calldata key ((beforeSpawn F selBeforeSwap).map (·.result)) = some q ∧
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
    ManagerFrame F → RecipientOK F.start → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    calldataSelector F.start.context.calldata = selDonate → (frameKey F).id = key.id →
    IsUpdateStart F selBeforeDonate prev n → SegEndN n m → updateNode F selBeforeDonate = some u →
    PreApart (S ++ segPreN F m ++ constantPres) → FreshZero S (segPreN F m) (nodeWorldN F) →
    tickPre key r.lo ∈ S → tickPre key r.hi ∈ S →
    ∀ i : Fin 2, ∃ cr, Blanc.CL.donateCredit (poolView (nodeWorldN u) key)
        (calldataWord F.start.context.calldata 5) (calldataWord F.start.context.calldata 6) i = some cr ∧
      feeGrowthInsideAt (nodeWorldN m) key i r.lo r.hi =
        (feeGrowthInsideAt (nodeWorldN n) key i r.lo r.hi +
          if r.Contains cr.tick then cr.growth.toNat else 0) % 2 ^ 256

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
    KeptManagerFramesStatement → FrameSizedStatement → GhostAtStatement → UnattributedAtStatement →
    KeyOfPreStatement → ManagerEntryNotCallStatement → ManagerEntryNotFinishStatement → v4_fees_accrue

end

end Blanc.V4.Proof
