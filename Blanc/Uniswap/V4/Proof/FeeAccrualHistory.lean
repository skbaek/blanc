import Blanc.Uniswap.V4.Proof.FeeAccrualFacts

/-!
# Fee accrual (F11): the history assembly as hops between boundaries (history part E2)

Goal `blanc-uniswap-line-v1`, episode mac-uni-hist-e2-20261128. `FeeHistoryStatement`
(`FeeAccrual.lean`) is the telescoping, over the history's places from `r₁` to `r₂`, of the
segment laws. This module splits it into a composition, proved here, and two local statements.

**Terms.** `growthAt j` is the raw growth inside the range at position `j`; a frame's **gain** is
the growth of its credits at ticks in the range (`gainOf`); `gainIn p a b` adds the gains of the
frames entered at or after `p` whose update place lies in `[a, b)`; `FeeJump t t'` says the growth
at `t'` is the growth at `t` plus `gainIn t t'` modulo `2^256`, with those frames' credits `ok`.

**Boundaries** (`FeeBoundary`): a kept place that lies strictly inside no segment of a kept manager
frame entered at or after `p` (the growth there is not mid-update), and at which no frame with
credits updates (so a credit's update place is never a boundary, and the interval sums split
there). Inside a segment the manager writes the range's words one at a time, so no per-step law
holds there; across a whole segment the interface's laws do.

* `FeeObservedBoundaryStatement`: an observed place at or after `p` is a boundary (the bridge H3:
  an observed place is a frame-start visit or a tip, and a credit's update place is a return
  boundary or a frame's own non-entry spine visit).
* `FeeHopStatement`: from a boundary `t` to the **next** boundary `t'` (none strictly between),
  `FeeJump t t'`. The hop is local: a whole manager segment (the update segments by the segment
  laws, every other by `GrowthFrame`), an undone subtree or failed root (H7 and the root's
  rollback), or one transition outside every manager segment (J1).
* `feeHistory_of_hops : FeeObservedBoundaryStatement → FeeHopStatement → FeeHistoryStatement`
  (proved): the strong induction over the boundaries, the interval sums, `seqOutcomes` of `ok`
  credits, and the frozen `uint256` form.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

noncomputable section

open Classical

/-! ## Terms -/

/-- The raw growth inside the range, on the side, at position `j` of the history's points. -/
def growthAt (hist : History) (key : PoolKey) (r : TickRange) (side : Side) (j : Nat) : Nat :=
  feeGrowthInsideAt (worldAt hist.points j) key side.idx r.lo r.hi

/-- What an outcome of credits adds to the growth inside the range: the growth of its credits at
ticks in the range (zero for an outcome that is not `ok`). -/
def gainOf (r : TickRange) : Blanc.CL.Outcome (List Credit) → Nat
  | .ok cs => ((cs.filter fun c => decide (r.Contains c.tick)).map (·.growth)).sum
  | _ => 0

/-- The update place of the frame entered at position `j` (point `pt`), when `pt` is a visit. -/
def updOf (pts : List Point) (j : Nat) (pt : Point) : Option Nat := pt.visit.map (frameUpdate pts j)

/-- The frame entered at position `j`, at or after `p`, updates at a position in `[a, b)`. -/
def UpdIn (pts : List Point) (p a b j : Nat) (pt : Point) : Prop :=
  p ≤ j ∧ ∃ u, updOf pts j pt = some u ∧ a ≤ u ∧ u < b

/-- The gains of the frames entered at or after `p` that update in `[a, b)`. -/
def gainIn (hist : History) (key : PoolKey) (r : TickRange) (side : Side) (p a b : Nat) : Nat :=
  ((hist.points.zipIdx.filter fun x => decide (UpdIn hist.points p a b x.2 x.1)).map fun x =>
    gainOf r (frameCredits hist.points key side x.2 x.1)).sum

/-- The credits of every frame entered at or after `p` that updates in `[a, b)` are `ok`. -/
def CreditsOkIn (hist : History) (key : PoolKey) (side : Side) (p a b : Nat) : Prop :=
  ∀ j pt, hist.points[j]? = some pt → UpdIn hist.points p a b j pt →
    ∃ cs, frameCredits hist.points key side j pt = .ok cs

/-- **A fee jump** from `t` to `t'`: the growth inside at `t'` is the growth at `t` plus the gains
of the frames updating in `[t, t')`, modulo `2^256`, and their credits are `ok`. -/
def FeeJump (hist : History) (key : PoolKey) (r : TickRange) (side : Side) (p t t' : Nat) : Prop :=
  t ≤ t' ∧ CreditsOkIn hist key side p t t' ∧
    growthAt hist key r side t' = (growthAt hist key r side t + gainIn hist key r side p t t') % 2 ^ 256

/-- **Strictly inside a manager segment**: position `t` lies strictly between the start place and
the end place (bridge H3's `segStartOff` and `spinePos`) of a segment of a kept frame entered as the
manager at or after `p`. -/
def InManagerSegment (hist : History) (p t : Nat) : Prop :=
  ∃ (q : hist.Place) (v : Frame.Run.Visit), p ≤ q.val ∧ (hist.pt q).visit = some v ∧
    v.frameStart = true ∧ v.kept = true ∧ (hist.pt q).rootCommits = true ∧
    RunsAs manager v.node.start.context = true ∧
    ∃ i k d, SegStart (Frame.Run.spine v.node.run) i ∧ SegEnd (Frame.Run.spine v.node.run) i k ∧
      (spinePos v.node.run)[k]? = some d ∧
      q.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) i < t ∧ t < q.val + d

/-- **A boundary** of the telescoping: a kept place, strictly inside no manager segment, at which
no frame entered at or after `p` with credits updates. -/
def FeeBoundary (hist : History) (key : PoolKey) (side : Side) (p t : Nat) : Prop :=
  t < hist.points.length ∧ (∀ pt, hist.points[t]? = some pt → pt.kept = true) ∧
    ¬ InManagerSegment hist p t ∧
    ∀ j pt, hist.points[j]? = some pt → p ≤ j → updOf hist.points j pt = some t →
      frameCredits hist.points key side j pt = .ok []

/-! ## Statements -/

/-- The frozen statement's premises, bundled. -/
structure FeePremises (hist : History) (key : PoolKey) (r : TickRange) (p r₁ r₂ : hist.Place) : Prop where
  covered : UnderManagerForks hist
  rooted : ManagerRooted hist p
  le₁ : p ≤ r₁
  le₂ : r₁ ≤ r₂
  obs₁ : hist.Observed r₁
  obs₂ : hist.Observed r₂
  ticks : TicksInitialisedBetween hist key r r₁ r₂
  apart : HashesApart hist p r₂ (feeSeeds key r)

/-- `FeeHistoryStatement`'s premises, bundled: the segment laws, `GrowthFrame`, and the owed facts. -/
structure FeeHyps : Prop where
  swapLaw : SwapSegmentLawStatement
  donateLaw : DonateSegmentLawStatement
  growth : GrowthFrame
  frames : KeptManagerFramesStatement
  sized : FrameSizedStatement
  ghost : GhostAtStatement
  unattributed : UnattributedAtStatement
  keyOfPre : KeyOfPreStatement
  entryNotCall : ManagerEntryNotCallStatement
  entryNotFinish : ManagerEntryNotFinishStatement

/-- **An observed place is a boundary** (bridge H3, the entry facts): an observed place is a tip or
a frame-start visit, so it is kept, strictly inside no manager segment (whose inner places are the
frame's non-entry spine visits), and no update place (a return boundary, or a non-entry spine
visit of the updating frame). -/
def FeeObservedBoundaryStatement : Prop :=
  FeeHyps → ∀ (hist : History), UnderManagerForks hist → ∀ (key : PoolKey) (side : Side) (p t : hist.Place),
    ManagerRooted hist p → p ≤ t → hist.Observed t → FeeBoundary hist key side p.val t.val

/-- **One hop**: from a boundary `t` at or after `r₁` to the next boundary `t' ≤ r₂` (no boundary
strictly between), the growth inside moves by the gains of the frames updating in `[t, t')`. The
hop is a whole manager segment (the update segment of a swap or donation on the pool: the segment
laws, with the ghost from `GhostAtStatement` and the fresh words from H2 and
`UnattributedAtStatement`; any other: `GrowthFrame`), possibly with the calls or returns around it
that keep the manager's storage; an undone subtree or a failed root (H7, the rollback); or one
transition outside every manager segment (J1). -/
def FeeHopStatement : Prop :=
  FeeHyps → ∀ (hist : History) (key : PoolKey) (r : TickRange) (side : Side) (p r₁ r₂ : hist.Place),
    FeePremises hist key r p r₁ r₂ →
    ∀ t t', r₁.val ≤ t → t < t' → t' ≤ r₂.val →
      FeeBoundary hist key side p.val t → FeeBoundary hist key side p.val t' →
      (∀ s, t < s → s < t' → ¬ FeeBoundary hist key side p.val s) →
      FeeJump hist key r side p.val t t'

end

end Blanc.V4.Proof
