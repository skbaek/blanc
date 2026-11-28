import Blanc.Chain.RunFacts
import Blanc.Chain.HashPremise

/-!
# The bridge between a frame's spine and the history's places (H3)

A frame's own nodes, in order, are Jaune's `Frame.Run.spine`; a frame's events
(`Frame.Run.eventsFrom`) interleave them with the events of the children that ran code, each
child's events followed by the return boundary `.exit` of its call site. The history's points of a
root are one per event (`Blanc.Chain.eventPoints`). This module locates, for a frame entered at a
place `q` of a history, the place of each of its spine nodes (`q + spinePos t`), and states what the
places between two of them are (goal `blanc-uniswap-line-v1`, unit hist-b, the design's H3).

* `SpineEventsStatement` (events level, any run): the spine nodes' visits sit at the offsets
  `spinePos t` of `eventsFrom t …`, consecutive unless the node is a call whose child ran code; then
  the child's events (every one on a path strictly extending the frame's) and the return boundary
  come in between.
* `PlaceInRootStatement`: every place of a history whose point is a visit lies in the event points
  of one root of the history (`rootPoints`), at the position of that visit's event.
* `SpineBridgeStatement` (H3, place level): the same as the events statement, for the places of a
  history, with the worlds, frames, paths, kept flags and the return boundaries' worlds.
* `SegmentBridgeStatement` (H3, the design's form): for a segment `[i, k]` of a frame's spine
  (`SegStart`, `SegEnd`), the places from the segment's start place to its end place are the
  visits of the spine nodes `i … k` (preceded, at a return boundary, by that boundary), the worlds
  at the two ends are `nodeWorld sp i` and `nodeWorld sp k`, and what a contract's frames hash
  between them (`spanPre`) is `segPre sp i k` when the frame runs as that contract.

**Provisional definitions.** `bare`, `nodeSpawn`, `IsRanCall`, `IsDoneCall`, `IsCallNode`,
`IsFinishNode`, `SegStart`, `SegEnd`, `nodeWorld`, `segPre`, `startSpawn` and `endSpawn` are the
interface design's section 1 (`proof/Interface.lean.txt`), moved here unchanged and contract-neutral
because H3 states them. The walk side is reviewing that interface; if its review changes them, these
change with it.
-/

namespace Blanc.Chain

open Jaune

/-! ## The design's spine segments (provisional: the interface review may change them) -/

/-- A visit made of a bare node, so that the visit-level readers (`spawnOf`, `hashedAt?`), which
look only at the node, apply to a spine node. -/
def bare (n : Frame.Run.Node) : Frame.Run.Visit := ⟨n, [], true, false, []⟩

/-- What a node's step spawns, with its result. -/
def nodeSpawn (n : Frame.Run.Node) : Option Spawn := spawnOf (bare n)

/-- The node's step is a call whose child ran code, after which the caller resumes. -/
def IsRanCall (n : Frame.Run.Node) : Bool :=
  match n.head with
  | .callRan .. => true
  | _ => false

/-- The node's step is a call that finished at entry, after which the caller resumes. -/
def IsDoneCall (n : Frame.Run.Node) : Bool :=
  match n.head with
  | .callDone .. => true
  | _ => false

/-- The node's step calls out, of any kind. -/
def IsCallNode (n : Frame.Run.Node) : Bool := n.head.spawned?.isSome

/-- The node's step finishes its frame (`STOP`, `RETURN`). -/
def IsFinishNode (n : Frame.Run.Node) : Bool :=
  match n.head with
  | .halt (.ok (.finished ..)) => true
  | _ => false

/-- **A segment start** at index `i` of a spine: the frame's first node, the node a caller resumes
at after a child that ran code, or a call that finished at entry. -/
def SegStart (sp : List Frame.Run.Node) (i : Nat) : Prop :=
  i = 0 ∨ (∃ n, 0 < i ∧ sp[i - 1]? = some n ∧ IsRanCall n = true) ∨
    (∃ n, sp[i]? = some n ∧ IsDoneCall n = true)

/-- **The end of the segment** starting at `i`: the first index `k ≥ i` whose node calls out or
finishes the frame (`k > i` when the start is itself a finished-at-entry call). -/
def SegEnd (sp : List Frame.Run.Node) (i k : Nat) : Prop :=
  i ≤ k ∧
    (∃ n, sp[k]? = some n ∧ (IsCallNode n || IsFinishNode n) = true ∧ (k = i → IsDoneCall n = false)) ∧
    ∀ m n, i ≤ m → m < k → sp[m]? = some n →
      (IsCallNode n || IsFinishNode n) = false ∨ (m = i ∧ IsDoneCall n = true)

/-- The world at the start of the node at index `i` of a spine. -/
def nodeWorld (sp : List Frame.Run.Node) (i : Nat) : World :=
  ((sp[i]?).map fun n => n.start.state.world).getD (stateWorld .empty)

/-- The byte strings the segment's `KECCAK256` steps hash (nodes `i` to `k`). -/
def segPre (sp : List Frame.Run.Node) (i k : Nat) : List Bytes :=
  ((sp.drop i).take (k + 1 - i)).filterMap fun n => hashedAt? (bare n)

/-- The call the segment's start resumes from (a child that ran code), if it starts at a return. -/
def startSpawn (sp : List Frame.Run.Node) (i : Nat) : Option Spawn :=
  if 0 < i then
    match sp[i - 1]? with
    | some n => if IsRanCall n = true then nodeSpawn n else none
    | none => none
  else none

/-- The call the segment ends at, if it ends at a call. -/
def endSpawn (sp : List Frame.Run.Node) (k : Nat) : Option Spawn := (sp[k]?).bind nodeSpawn

/-! ## Where the spine nodes sit in a frame's events -/

/-- The number of events of a run (`(Frame.Run.eventsFrom t …).length`, whatever the path, flags,
enclosing contexts and counter). -/
def evLen {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) : Nat :=
  match t with
  | .halt _ | .callDoneEnd .. => 1
  | .next _ rest => evLen rest + 1
  | .callDone _ _ _ rest => evLen rest + 1
  | .callRan _ _ child _ rest => evLen child + 2 + evLen rest
  | .callRanEnd _ _ child _ => evLen child + 2
termination_by sizeOf t

/-- **The offsets of the spine nodes' visits** in the events of a run: the first at `0`; the next
right after, unless the node is a call whose child ran code, whose events and return boundary come
in between. -/
def spinePos {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) : List Nat :=
  match t with
  | .halt _ | .callDoneEnd .. | .callRanEnd .. => [0]
  | .next _ rest => 0 :: (spinePos rest).map (· + 1)
  | .callDone _ _ _ rest => 0 :: (spinePos rest).map (· + 1)
  | .callRan _ _ child _ rest => 0 :: (spinePos rest).map (· + (evLen child + 2))
termination_by sizeOf t

/-- The visit a frame's events make of its `m`-th spine node. -/
def spineVisit (n : Frame.Run.Node) (path : List Nat) (kept fs : Bool) (enc : List CallContext) (m : Nat) :
    Frame.Run.Visit :=
  ⟨n, path, kept, if m = 0 then fs else false, enc⟩

/-! ## Statements -/

/-- **The spine in the events.** For every run `t` and every reading of its events: the offsets
`spinePos t` are one per spine node; at each is the visit of that node (on the frame's path, with
its kept flag and enclosing contexts, a frame start only for the first); two consecutive nodes sit
at consecutive offsets unless the first is a call whose child ran code, in which case the events in
between are on paths strictly extending the frame's and the last of them is the return boundary of
that call. Every spine node runs under the run's call context, and the node after a spine node is
its `parentNext`. -/
def SpineEventsStatement : Prop :=
  ∀ (r : Frame.Running) (out : Except Fault Frame.Exit) (t : Frame.Run r (.exit out))
    (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat),
    let E := Frame.Run.eventsFrom t path kept fs enc counter
    let sp := Frame.Run.spine t
    let P := spinePos t
    E.length = evLen t ∧ P.length = sp.length ∧
    (∀ n ∈ sp, n.start.context = r.context) ∧
    (∀ m n n', sp[m]? = some n → sp[m + 1]? = some n' → n.parentNext = some n') ∧
    (∀ m n d, sp[m]? = some n → P[m]? = some d → E[d]? = some (Frame.Run.Event.visit (spineVisit n path kept fs enc m))) ∧
    (∀ m n d d', sp[m]? = some n → P[m]? = some d → P[m + 1]? = some d' →
      (IsRanCall n = false → d' = d + 1) ∧
      (IsRanCall n = true → d + 1 < d' ∧
        E[d' - 1]? = some (Frame.Run.Event.exit (spineVisit n path kept fs enc m)) ∧
        ∀ e, d < e → e + 1 < d' → ∃ ev, E[e]? = some ev ∧ path.length < (eventPath ev).length ∧
          path <+: eventPath ev))

/-- **Every visit of a history lies in a root's event points**: the history's points split as
`X ++ rootPoints b root ++ Y`, with the place at the position of the visit's event in the root's
events. -/
def PlaceInRootStatement : Prop :=
  ∀ (hist : History) (j : Nat) (pt : Point) (v : Frame.Run.Visit),
    hist.points[j]? = some pt → pt.visit = some v →
      ∃ X Y b root, hist.points = X ++ rootPoints b root ++ Y ∧ X.length ≤ j ∧
        (Frame.Run.events root.run)[j - X.length]? = some (Frame.Run.Event.visit v) ∧
        pt.rootCommits = Frame.settlementCommits root.frame root.outcome

/-- **H3, the bridge at the places of a history.** For a frame entered at the place `q` (its point
is a frame-start visit `v`) with spine `sp` and offsets `P`: the place `q + P[m]` is the visit of the
`m`-th spine node, in the frame's context and path, with that node's start world, kept as `q` is;
two consecutive nodes sit at consecutive places unless the first is a call whose child ran code,
and then the place just before the second is that call's return boundary (closing, no visit, the
second node's start world, restored exactly when the child's settlement does not commit) and every
place strictly between the call and its return boundary lies in a frame below (its path strictly
extends `v.path`). -/
def SpineBridgeStatement : Prop :=
  ∀ (hist : History) (q : Nat) (pt₀ : Point) (v : Frame.Run.Visit),
    hist.points[q]? = some pt₀ → pt₀.visit = some v → v.frameStart = true →
    let sp := Frame.Run.spine v.node.run
    let P := spinePos v.node.run
    P.length = sp.length ∧
    (∀ m n d, sp[m]? = some n → P[m]? = some d → ∃ pt, hist.points[q + d]? = some pt ∧
      pt.visit = some (spineVisit n v.path v.kept true v.enclosing m) ∧
      pt.world = n.start.state.world ∧ pt.frame = some v.node.start.context ∧ pt.path = some v.path ∧
      pt.kept = pt₀.kept ∧ pt.rootCommits = pt₀.rootCommits ∧ pt.closes = false ∧ pt.restored = false) ∧
    (∀ m n n' d d', sp[m]? = some n → sp[m + 1]? = some n' → P[m]? = some d → P[m + 1]? = some d' →
      (IsRanCall n = false → d' = d + 1) ∧
      (IsRanCall n = true → d + 1 < d' ∧
        (∃ pt, hist.points[q + d' - 1]? = some pt ∧ pt.closes = true ∧ pt.visit = none ∧
          pt.world = n'.start.state.world ∧ pt.frame = some v.node.start.context ∧
          pt.path = some v.path ∧ pt.kept = pt₀.kept ∧ pt.rootCommits = pt₀.rootCommits ∧
          ∀ f cr raw pc s, n.head = .callRan f cr raw pc s →
            pt.restored = !Frame.settlementCommits f raw ∧ s = n'.start.state) ∧
        ∀ e, q + d < e → e + 1 < q + d' → ∃ pt π, hist.points[e]? = some pt ∧ pt.path = some π ∧
          v.path.length < π.length ∧ v.path <+: π))

/-- The offset of a segment's start place from the frame's entry: the return boundary before node
`i` when node `i - 1` is a call whose child ran code, else node `i`'s visit. -/
def segStartOff (sp : List Frame.Run.Node) (P : List Nat) (i : Nat) : Nat :=
  if 0 < i ∧ (sp[i - 1]?.map IsRanCall) = some true then P[i]?.getD 0 - 1 else P[i]?.getD 0

/-- **H3, the design's form.** For a frame entered at the place `q` (a frame-start visit `v`, spine
`sp`, offsets `P`) and a segment `[i, k]` of its spine: node `k` sits `k − i` places after node `i`,
every place between them is the visit of the spine node in between; the start place
(`q + segStartOff sp P i`) holds `nodeWorld sp i`, and is the return boundary of `startSpawn sp i`'s
call when the segment starts at a return; the end place (node `k`'s visit) holds `nodeWorld sp k`;
and over the places from the start place to the end place, a contract `a`'s frames hash exactly
`segPre sp i k` if the frame runs as `a`, and nothing otherwise. -/
def SegmentBridgeStatement : Prop :=
  ∀ (hist : History) (q : hist.Place) (v : Frame.Run.Visit),
    (hist.pt q).visit = some v → v.frameStart = true →
    let sp := Frame.Run.spine v.node.run
    let P := spinePos v.node.run
    ∀ i k, SegStart sp i → SegEnd sp i k →
      ∃ (a b : hist.Place) (d : Nat), P[i]? = some d ∧ P[k]? = some (d + (k - i)) ∧
        a.val = q.val + segStartOff sp P i ∧ b.val = q.val + d + (k - i) ∧ a ≤ b ∧
        hist.world a = nodeWorld sp i ∧ hist.world b = nodeWorld sp k ∧
        (∀ j n, i ≤ j → j ≤ k → sp[j]? = some n →
          ∃ pt, hist.points[q.val + d + (j - i)]? = some pt ∧
            pt.visit = some (spineVisit n v.path v.kept true v.enclosing j) ∧ pt.world = n.start.state.world) ∧
        (a.val < q.val + d → (hist.pt a).closes = true ∧ (hist.pt a).visit = none ∧
          ∃ n, sp[i - 1]? = some n ∧ IsRanCall n = true ∧ startSpawn sp i = nodeSpawn n) ∧
        ∀ m : Address, spanPre m hist a b =
          if RunsAs m v.node.start.context = true then segPre sp i k else []

end Blanc.Chain
