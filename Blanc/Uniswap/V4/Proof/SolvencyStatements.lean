import Blanc.Uniswap.V4.Proof.Root
import Blanc.Uniswap.V4.Proof.SolvencyInterface

/-!
# The solvency induction, conditional on the interface: statements (history parts D, D3)

Goal `blanc-uniswap-line-v1`. The frozen `Blanc.V4.v4_solvent` and `Blanc.V4.v4_solvent_ether`
follow by induction over the **boundaries** of a history from the rooted place `p` (the kept named
places and the observed places, design `proof/interface.md`, section 1), from the walk side's
hypotheses (`InterfaceHyps`, `WalkOwedFacts`, in `SolvencyInterface.lean`) and from the history
side's owed facts (`HistoryOwedFacts`, here). This module states everything; `Solvency.lean`
proves what is proved.

**Seeded preimages** (part D3, the master's coordination point for fee accrual). Every invariant is
carried over the preimages the manager hashed from `p` *together with a listed seed set* `L`, a
parameter of the induction, under the hash premise `HashesApart hist p q L` over that same `L`:
`seeded hist p L q = L.toList ++ spanPre manager hist p q`. The solvency targets take `L` to be the
frozen statement's `listedPre`; fee accrual takes `L` to be its `feeSeeds`. With `L` in the book,
the obligations' words are among the book's preimages, so H4 needs no "an untouched listed word
reads zero" argument. The seeds come first so that a segment's preimages append at the end.

**The strengthened invariant** (part D2's finding 2, accepted): besides the backing inequality, the
lock facts and the kept words, the invariant carries `StackLocks`, entry by entry over the scan's
stack: (i) while locked, every open entry and every just-closed entry that is not a marker has no
pending after-hook amount; (ii) at and below an open entry whose child is a manager frame entered
locked, no entry has a pending amount (the entry itself included since part D6); (iii) with no manager frame open the manager is locked, and the
outermost open manager frame opened from `p` on was entered locked. Part D's `lockedQuiet` is (i)
summed (`effUnposted_locked`).

**Statements** (each a `…Statement`, proved or not as `Solvency.lean` says): the invariant; the
base; the step from one boundary to the next, in three cases; the induction; the ghost alone at
every boundary (for fee accrual); H4; H6; the targets.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

noncomputable section

open Classical

/-! ## 1. Owed facts of the history side -/

/-- **The frame sizes** (the brief's `hsize`): every manager frame entered at or after a rooted
place has calldata below `2^128` and replies below `2^63` bytes. Proved in `OwedSizes.lean` using Jaune’s bounds on frames of a kept history. -/
def FrameSizedStatement : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (p j : hist.Place) (v : Frame.Run.Visit),
    ManagerRooted hist p → p ≤ j → (hist.pt j).visit = some v → v.frameStart = true →
    RunsAs manager v.node.start.context = true → FrameSized v.node

/-- **A static subtree keeps the token's balance** (Jaune, J2's strong form restricted to the
token): a static child that succeeds, inside a history, returns a world in which every account the
token reads has the storage of the child's entered world. `static_run_keeps` gives this for
protected accounts only; a token may read an unprotected account. -/
def StaticBalanceKeptStatement : Prop :=
  ∀ (hist : History) (c : Token) (j : hist.Place) (v : Frame.Run.Visit) (sp : Spawn),
    (hist.pt j).visit = some v → spawnOf v = some sp → sp.child.message.context.isStatic = true →
    ∀ out gas sg w' sub trail, sp.result = .ok (.success out gas sg w' sub trail) →
      ∀ a ∈ c.reads, ∀ k, (w'.state.get a).storage.get k = (sp.child.enteredWorld.state.get a).storage.get k

/-- The history side's owed facts, together. -/
def HistoryOwedFacts : Prop := FrameSizedStatement ∧ StaticBalanceKeptStatement

/-- All owed facts: the walk side's bytecode facts and the history side's. -/
def OwedFacts : Prop := WalkOwedFacts ∧ HistoryOwedFacts

/-! ## 2. The invariant carried at every boundary -/

/-- **The preimages the invariant is carried over** at `q`: the listed seeds, then what the manager
hashed from `p` to `q`. -/
def seeded (hist : History) (p : hist.Place) (L : Finset Bytes) (q : hist.Place) : List Bytes :=
  L.toList ++ spanPre manager hist p q

/-- **The entries the induction counts as unposted**: the open entries and the just-closed entries
that are not markers of calls that finished at entry (those are counted at their own site, the
stack's top, and a marker would count them a second time at the next point). -/
def counted (s : Scan) : List Open := s.stack ++ s.closed.filter fun e => !e.sp.atEntry

/-- **The amounts the induction counts as unposted**, summed over `counted`. At an observed place
nothing is closed, so this is `Blanc.V4.unposted` there. -/
def effUnposted (hist : History) (tok : Address) (bal : World → Nat) (p q : hist.Place) (c : Address) : Int :=
  ((counted (scan hist tok bal p q)).map (pendingAmount c)).sum

/-- The left side of the token's backing inequality, over the masked book. -/
def lhsToken (hist : History) (c : Token) (p : hist.Place) (L : Finset Bytes) (q : hist.Place) (G : Ghost) : ℚ :=
  book (seeded hist p L q) (hist.world q) G c.addr +
    (effUnposted hist c.addr (fun w => c.balance w manager) p q c.addr : ℚ) +
    (inProgress hist c.addr (fun w => c.balance w manager) p q : ℚ)

/-- **The ether a manager frame's entry brought** (H8, entry slack): at the entry visit of a frame
running as the manager, its call value; else zero. The frame's first segment may post it
(`creditStatic`'s native `settle` term). -/
def etherSlack (hist : History) (q : hist.Place) : Nat :=
  match (hist.pt q).visit with
  | some v => if v.frameStart = true ∧ RunsAs manager v.node.start.context = true then
      v.node.start.context.value.toNat else 0
  | none => 0

/-- The left side of the ether backing inequality, with the entry slack. -/
def lhsEther (hist : History) (p : hist.Place) (L : Finset Bytes) (q : hist.Place) (G : Ghost) : ℚ :=
  book (seeded hist p L q) (hist.world q) G 0 + (effUnposted hist 0 etherBalance p q 0 : ℚ) +
    (etherInFlight hist q : ℚ) + (etherSlack hist q : ℚ)

/-- The lock facts on the count carried with the invariant (H5, H6): the count is the number of
nonzero touched delta words, and while locked every touched delta is zero. -/
structure LockFacts (hist : History) (p : hist.Place) (L : Finset Bytes) (q : hist.Place) : Prop where
  count : deltaCount (hist.world q) = nonzeroDeltas (seeded hist p L q) (hist.world q)
  lockedZero : Locked (hist.world q) →
    ∀ x ∈ deltaPresOf (seeded hist p L q), tload manager (hist.world q) (hashSlot x 0) = 0

/-- An open entry's child is a frame running as the manager. -/
def MgrChild (e : Open) : Prop := RunsAs manager e.sp.child.message.context = true

/-- An open entry's child is a manager frame **entered locked**: its checkpoint (the world its
entry starts from, before any value moves) is locked. -/
def MgrChildLocked (e : Open) : Prop := MgrChild e ∧ Locked e.sp.child.checkpoint.world

/-- **The lock facts over the scan's stack** (part D2's finding 2), for the scan of the balance
`bal` of `tok` (the facts read only the entries' sites and spawns, the same for every token). -/
structure StackLocks (hist : History) (tok : Address) (bal : World → Nat) (p q : hist.Place) : Prop where
  /-- (i) While locked, no counted entry has a pending after-hook amount, in any currency. -/
  lockedPending : Locked (hist.world q) →
    ∀ e ∈ counted (scan hist tok bal p q), ∀ c, pendingAmount c e = 0
  /-- (ii) At and below an open entry whose child is a manager frame entered locked, no open entry
  has a pending amount (the entry itself included: part D6, the master's ruling on the segment
  unit's finding that clause (ii) over the entries strictly below is not inductive at a relocking
  segment). -/
  belowLocked : ∀ (i : Nat) (e : Open), (scan hist tok bal p q).stack[i]? = some e → MgrChildLocked e →
    ∀ e' ∈ (scan hist tok bal p q).stack.drop i, ∀ c, pendingAmount c e' = 0
  /-- (iii) With no frame running as the manager open, the manager is locked. -/
  noFrameLocked : (∀ ctx ∈ (hist.pt q).openFrames, RunsAs manager ctx = false) → Locked (hist.world q)
  /-- (iii) An open entry opened from `p` on whose child is a manager frame and that no manager
  frame encloses (its site and every site below run as other accounts) was entered locked. -/
  outermostLocked : ∀ (i : Nat) (e : Open), (scan hist tok bal p q).stack[i]? = some e → p.val ≤ e.site →
    MgrChild e → (∀ e' ∈ (scan hist tok bal p q).stack.drop i, RunsAs manager e'.siteCtx = false) →
    Locked e.sp.child.checkpoint.world

/-- **The manager's code persists** (part D4's finding 1, the master's ruling 1): at `q` the
manager's account holds the deployed runtime, so it is protected (J1, J9 and H7 at the transitions
of other frames need that at every step's start). -/
def ManagerCoded (hist : History) (q : hist.Place) : Prop :=
  (hist.world q).state.getCode manager = managerCode

/-- **The induction's invariant for a token** at a boundary `q` (the ledger started at `p`, seeds
`L`). -/
structure SolvInvToken (hist : History) (c : Token) (p : hist.Place) (L : Finset Bytes) (q : hist.Place) :
    Prop where
  code : ManagerCoded hist q
  kept : UnattributedKept hist p q
  origins : PersistentOriginsKept hist p q
  lock : LockFacts hist p L q
  locks : StackLocks hist c.addr (fun w => c.balance w manager) p q
  backed : ∃ G : Ghost, RelOn (seeded hist p L q) (hist.world q) G ∧
    lhsToken hist c p L q G ≤ (c.balance (hist.world q) manager : ℚ) ∧
    (syncedCurrency (hist.world q) = c.addr → lhsToken hist c p L q G ≤ (syncedReserve (hist.world q) : ℚ))

/-- **The induction's invariant for ether** at a boundary `q`. -/
structure SolvInvEther (hist : History) (p : hist.Place) (L : Finset Bytes) (q : hist.Place) : Prop where
  code : ManagerCoded hist q
  kept : UnattributedKept hist p q
  origins : PersistentOriginsKept hist p q
  lock : LockFacts hist p L q
  locks : StackLocks hist 0 etherBalance p q
  backed : ∃ G : Ghost, RelOn (seeded hist p L q) (hist.world q) G ∧
    lhsEther hist p L q G ≤ (etherBalance (hist.world q) : ℚ)

/-- **The ghost's invariant** (for fee accrual): the kept words and a ghost related to the world
over the seeded preimages. No token and no ether premise is needed for it. -/
structure GhostInv (hist : History) (p : hist.Place) (L : Finset Bytes) (q : hist.Place) : Prop where
  code : ManagerCoded hist q
  kept : UnattributedKept hist p q
  origins : PersistentOriginsKept hist p q
  ghost : ∃ G : Ghost, RelOn (seeded hist p L q) (hist.world q) G

/-! ## 3. Boundaries and the step between two of them -/

/-- **A boundary** of the induction from `p`: `p` itself, a kept named place, or an observed place. -/
def Boundary (hist : History) (p b : hist.Place) : Prop :=
  b = p ∨ ((hist.pt b).kept = true ∧ Named hist b) ∨ hist.Observed b

/-- `b` is the **next boundary** after `a`: no boundary lies strictly between them. -/
def NextBoundary (hist : History) (p a b : hist.Place) : Prop :=
  a < b ∧ Boundary hist p b ∧ ∀ j : hist.Place, a < j → j < b → ¬ Boundary hist p j

/-- `a` and `b` lie in one frame running as the manager (same context and path): the step from `a`
to `b` is a segment of that frame. -/
def SameManagerFrame (hist : History) (a b : hist.Place) : Prop :=
  ∃ ctx, (hist.pt a).frame = some ctx ∧ RunsAs manager ctx = true ∧ (hist.pt b).frame = some ctx ∧
    (hist.pt b).path = (hist.pt a).path

/-- The token step from boundary `a` to the next boundary `b`, inside the stretch to `q`. -/
def TokenStepFrom (hist : History) (c : Token) (p q a b : hist.Place) (L : Finset Bytes) : Prop :=
  ManagerRooted hist p → p ≤ a → Boundary hist p a → NextBoundary hist p a b → b ≤ q →
    Token.HonestOn manager c hist p q → HashesApart hist p q L →
    SolvInvToken hist c p L a → SolvInvToken hist c p L b

/-- The ether step from boundary `a` to the next boundary `b`. -/
def EtherStepFrom (hist : History) (p q a b : hist.Place) (L : Finset Bytes) : Prop :=
  ManagerRooted hist p → p ≤ a → Boundary hist p a → NextBoundary hist p a b → b ≤ q →
    hist.EtherBelowFrom p → HashesApart hist p q L →
    SolvInvEther hist p L a → SolvInvEther hist p L b

/-- The ghost step from boundary `a` to the next boundary `b`. -/
def GhostStepFrom (hist : History) (p q a b : hist.Place) (L : Finset Bytes) : Prop :=
  ManagerRooted hist p → p ≤ a → Boundary hist p a → NextBoundary hist p a b → b ≤ q →
    HashesApart hist p q L → GhostInv hist p L a → GhostInv hist p L b

/-! The step and induction statements take the walk assumptions as a parameter. The full interface
remains the default. On rooted histories the segment rules suffice once the outermost return lock
has been proved there. The ghost used for fee accrual needs the segment rules alone. -/

/-- **Step, a segment of a manager frame** (row 1: H0 with the bridge H3 and
`SegmentNodesStatement`, the premise's charges inside the segment, `relOn` carried). -/
def StepSegmentTokenStatement (rules : Prop := InterfaceHyps) : Prop :=
  rules → OwedFacts → ∀ (hist : History), UnderManagerForks hist →
    ∀ (c : Token) (p q a b : hist.Place) (L : Finset Bytes),
      SameManagerFrame hist a b → TokenStepFrom hist c p q a b L

/-- **Step, an undoing** (row 5: H7 `restore_skip`, the root rollback, `restoreAllows`). -/
def StepUndoTokenStatement (rules : Prop := InterfaceHyps) : Prop :=
  rules → OwedFacts → ∀ (hist : History) (c : Token) (p q a b : hist.Place) (L : Finset Bytes),
    ¬ SameManagerFrame hist a b → (hist.pt b).restored = true → TokenStepFrom hist c p q a b L

/-- **Step, every other transition** (rows 2-4 and 7-11: J1 locality, frame entries, committing
return boundaries, settlement sub-steps and the transient drop, withdrawals, tips). -/
def StepOtherTokenStatement (rules : Prop := InterfaceHyps) : Prop :=
  rules → OwedFacts → ∀ (hist : History), UnderManagerForks hist →
    ∀ (c : Token) (p q a b : hist.Place) (L : Finset Bytes),
      ¬ SameManagerFrame hist a b → (hist.pt b).restored = false → TokenStepFrom hist c p q a b L

/-- **The token step**, whole. -/
def StepTokenStatement (rules : Prop := InterfaceHyps) : Prop :=
  rules → OwedFacts → ∀ (hist : History), UnderManagerForks hist →
    ∀ (c : Token) (p q a b : hist.Place) (L : Finset Bytes), TokenStepFrom hist c p q a b L

/-- Step, a segment of a manager frame, for ether. -/
def StepSegmentEtherStatement (rules : Prop := InterfaceHyps) : Prop :=
  rules → OwedFacts → ∀ (hist : History), UnderManagerForks hist →
    ∀ (p q a b : hist.Place) (L : Finset Bytes),
      SameManagerFrame hist a b → EtherStepFrom hist p q a b L

/-- Step, an undoing, for ether. -/
def StepUndoEtherStatement (rules : Prop := InterfaceHyps) : Prop :=
  rules → OwedFacts → ∀ (hist : History) (p q a b : hist.Place) (L : Finset Bytes),
    ¬ SameManagerFrame hist a b → (hist.pt b).restored = true → EtherStepFrom hist p q a b L

/-- Step, every other transition, for ether (with the ether premise, J12, H8). -/
def StepOtherEtherStatement (rules : Prop := InterfaceHyps) : Prop :=
  rules → OwedFacts → ∀ (hist : History), UnderManagerForks hist →
    ∀ (p q a b : hist.Place) (L : Finset Bytes),
      ¬ SameManagerFrame hist a b → (hist.pt b).restored = false → EtherStepFrom hist p q a b L

/-- **The ether step**, whole. -/
def StepEtherStatement (rules : Prop := InterfaceHyps) : Prop :=
  rules → OwedFacts → ∀ (hist : History), UnderManagerForks hist →
    ∀ (p q a b : hist.Place) (L : Finset Bytes), EtherStepFrom hist p q a b L

/-- **The ghost step**, whole (the segment, undoing and other cases of the token step, without the
backing inequality). -/
def StepGhostStatement (rules : Prop := InterfaceHyps) : Prop :=
  rules → OwedFacts → ∀ (hist : History), UnderManagerForks hist →
    ∀ (p q a b : hist.Place) (L : Finset Bytes), GhostStepFrom hist p q a b L

/-! ## 4. Base, induction, the ghost at every boundary, H4, H6, targets -/

/-- **The base** (from H9, with the seeds): the invariant holds at the rooted place, for any seeds
that are hash-separated from `p` to some `q`. -/
def SolvBaseTokenStatement : Prop :=
  ∀ (hist : History) (c : Token) (p q : hist.Place) (L : Finset Bytes), ManagerRooted hist p →
    HashesApart hist p q L → SolvInvToken hist c p L p

/-- The base, for ether. -/
def SolvBaseEtherStatement : Prop :=
  ∀ (hist : History) (p q : hist.Place) (L : Finset Bytes), ManagerRooted hist p →
    HashesApart hist p q L → SolvInvEther hist p L p

/-- The base, for the ghost. -/
def GhostBaseStatement : Prop :=
  ∀ (hist : History) (p q : hist.Place) (L : Finset Bytes), ManagerRooted hist p →
    HashesApart hist p q L → GhostInv hist p L p

/-- **The induction**: the invariant holds at every boundary from the rooted place up to `q`. -/
def SolvInductionTokenStatement (rules : Prop := InterfaceHyps) : Prop :=
  rules → OwedFacts → ∀ (hist : History), UnderManagerForks hist →
    ∀ (c : Token) (p q : hist.Place) (L : Finset Bytes),
      ManagerRooted hist p → p ≤ q → Token.HonestOn manager c hist p q → HashesApart hist p q L →
      ∀ b : hist.Place, p ≤ b → b ≤ q → Boundary hist p b → SolvInvToken hist c p L b

/-- The induction, for ether. -/
def SolvInductionEtherStatement (rules : Prop := InterfaceHyps) : Prop :=
  rules → OwedFacts → ∀ (hist : History), UnderManagerForks hist →
    ∀ (p q : hist.Place) (L : Finset Bytes),
      ManagerRooted hist p → p ≤ q → hist.EtherBelowFrom p → HashesApart hist p q L →
      ∀ b : hist.Place, p ≤ b → b ≤ q → Boundary hist p b → SolvInvEther hist p L b

/-- The induction, for the ghost. -/
def GhostInductionStatement (rules : Prop := InterfaceHyps) : Prop :=
  rules → OwedFacts → ∀ (hist : History), UnderManagerForks hist →
    ∀ (p q : hist.Place) (L : Finset Bytes),
      ManagerRooted hist p → p ≤ q → HashesApart hist p q L →
      ∀ b : hist.Place, p ≤ b → b ≤ q → Boundary hist p b → GhostInv hist p L b

/-- The ghost relation used by fee accrual at a kept named boundary or an observation.
The preimages include the hashes listed for the queried pool. -/
def GhostAtStatement : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (p q : hist.Place) (L : Finset Bytes), ManagerRooted hist p →
    HashesApart hist p q L → ∀ a : hist.Place, p ≤ a → a ≤ q → Boundary hist p a →
      ∃ G : Ghost, RelOn (spanPre manager hist p a ++ L.toList) (hist.world a) G

/-- The word preservation used at the manager frame's entry when applying a fee segment law. -/
def UnattributedAtStatement : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (p q : hist.Place) (L : Finset Bytes), ManagerRooted hist p →
    HashesApart hist p q L → ∀ a : hist.Place, p ≤ a → a ≤ q → Boundary hist p a →
      UnattributedKept hist p a

abbrev GhostAtBoundaryStatement (rules : Prop := InterfaceHyps) : Prop := rules → OwedFacts → GhostAtStatement

abbrev UnattributedAtBoundaryStatement (rules : Prop := InterfaceHyps) : Prop := rules → OwedFacts → UnattributedAtStatement

/-- **H4, the obligations are within the book**: at a place `q` with every touched delta zero, the
listed obligations (hash-separated) are at most the book over the listed and hashed preimages of any
ghost related to the world (claims and fees are words of listed preimages, so of the book's;
positions by C2's `model_export.bridge` on `poolStoreOn`). -/
def ObligationsLeBookStatement : Prop :=
  ∀ (hist : History) (c : Address) (p q : hist.Place) (holders : Finset Address) (positions : Finset Pos)
    (G : Ghost),
    ManagerRooted hist p → p ≤ q → HashesApart hist p q (listedPre c holders positions) →
    UnattributedKept hist p q → RelOn (seeded hist p (listedPre c holders positions) q) (hist.world q) G →
    (∀ x ∈ deltaPresOf (seeded hist p (listedPre c holders positions) q),
      tload manager (hist.world q) (hashSlot x 0) = 0) →
    (obligations (hist.world q) c holders positions : ℚ) ≤
      book (seeded hist p (listedPre c holders positions) q) (hist.world q) G c

/-- **H6, the count fits its word**: over hash-separated preimages, fewer than `2^256` touched delta
words are nonzero (their slots are distinct words off the plain slots). -/
def CountFitsStatement : Prop :=
  ∀ (S : List Bytes) (w : World), PreApart S → nonzeroDeltas S w < 2 ^ 256

/-- **The token target**: `v4_solvent` from the corrected interface and the owed facts. -/
def SolventOfInterfaceStatement (rules : Prop := InterfaceHyps) : Prop := rules → OwedFacts → v4_solvent

/-- **The ether target**: `v4_solvent_ether` from the corrected interface and the owed facts. -/
def SolventEtherOfInterfaceStatement (rules : Prop := InterfaceHyps) : Prop := rules → OwedFacts → v4_solvent_ether

/-- **The brief's form** (from the interface as it stands, `SegmentRules`, and the frame sizes).
Not provable from the history side: `SegmentRules` is false for a finished-at-entry start
(part D's finding 1), nothing in it gives a locked root end (finding 2), and its balance query need
not be static (part D2's finding 1). Stated so the record names it. -/
def SolventOfSegmentRulesStatement : Prop :=
  SegmentRules → FrameSizedStatement → ManagerCodeStatement → ManagerEntryNotCallStatement →
    StaticBalanceKeptStatement → v4_solvent

end

end Blanc.V4.Proof
