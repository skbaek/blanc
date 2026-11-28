import Blanc.Uniswap.V4.Proof.Root

/-!
# The solvency induction, conditional on the interface: statements (history part D)

Goal `blanc-uniswap-line-v1`, unit hist-d. The frozen `Blanc.V4.v4_solvent` and
`Blanc.V4.v4_solvent_ether` are to follow, by induction over the **boundaries** of a history from
the rooted place `p` (the kept named places, design `proof/interface.md`, section 1), from the
walk-side hypotheses of `Blanc/Uniswap/V4/Proof/Interface.lean` and from separately listed owed
facts. This module states everything; `Solvency.lean` proves what is proved.

**Two findings on the interface** (section 1 below; the report gives the arguments):

1. `SegmentRules` is **false as stated** for a segment that starts at a call which finished at
   entry (a precompile): `SegStartAt` gives such a start `prev = none`, so `startSpawnN prev` is
   `none` and the clauses that read the call the segment resumes from (`synced`, `credit`, the
   right side's pending) cannot see that call. Instance: `sync(0x04)` from an externally owned
   account (the identity precompile answers `balanceOf(manager)` with its own 36-byte input, the
   manager saves the first word as the reserve; `synced` then has neither disjunct). Corrected form
   `SegmentRulesDone`: the finished-at-entry start resumes from itself (`prev = some n`).
2. No clause says that **a manager frame entered locked finishes locked**. Without it the history
   cannot show that at a root's end the manager is locked with every delta zero (design row 9,
   H5), so the transient drop at the end of a transaction may raise the book (a caller's negative
   delta dropped). Every other clause is satisfied by a frame that unlocks, lets its callback
   `take`, and finishes unlocked. Added clause `FinishLocked`.

**Statements** (each a `…Statement`, proved or not as `Solvency.lean` says):

* the invariant `SolvInvToken` / `SolvInvEther` carried at every boundary;
* the base (`SolvBaseTokenStatement`, `SolvBaseEtherStatement`, from H9);
* the step from one boundary to the next, split into a segment of a manager frame (H0 with the
  bridge H3), an undoing (H7), and every other transition (rows 2-4, 7-11, with J1, J12, H8);
* the induction (`SolvInductionTokenStatement`, …) from base and step;
* H4 `ObligationsLeBookStatement`; H6 `CountFitsStatement`;
* the targets `SolventOfInterfaceStatement`, `SolventEtherOfInterfaceStatement`.

**Owed facts** (section 2; not about the history): the frame sizes (`FrameSizedStatement`, Jaune or a
gas bound), the manager's code at every frame running as it (`ManagerCodeStatement`, bytecode
J9 with Jaune J10/J11), the manager's first step is not a call (`ManagerEntryNotCallStatement`,
bytecode), and a static subtree keeps the token's balance (`StaticBalanceKeptStatement`, Jaune J2's
strong form restricted to what the token reads).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

noncomputable section

open Classical

/-! ## 1. The interface, corrected (findings 1 and 2) -/

/-- **A segment start, with a finished-at-entry call resuming from itself** (finding 1). As
`SegStartAt`, except that a call of the frame that finished at entry is the call its own segment
resumes from (`prev = some n`), so that `startSpawnN prev` is that call's spawn: its after-hook
amount is on the right of `book`, and `synced` and `credit` see its reply. -/
def SegStartDone (F : Frame.Run.Node) (prev : Option Frame.Run.Node) (n : Frame.Run.Node) : Prop :=
  (prev = none ∧ n = F) ∨
    (∃ c, prev = some c ∧ c ∈ Frame.Run.spine F.run ∧ IsRanCall c = true ∧ c.parentNext = some n) ∨
    (prev = some n ∧ n ∈ Frame.Run.spine F.run ∧ IsDoneCall n = true)

/-- **The segment hypothesis, corrected** (finding 1): `SegmentRules` over `SegStartDone`. -/
def SegmentRulesDone : Prop :=
  ∀ (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node) (G : Ghost),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    SegStartDone F prev n → SegEndN n m →
    PreApart (S ++ segPreN n m ++ constantPres) →
    FreshZero S (segPreN n m) (nodeWorldN n) →
    RelOn S (nodeWorldN n) G →
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SegmentEffect F S prev n m G G'

/-- **A frame entered locked finishes locked** (finding 2; `[no preimage]`): the segment that
finishes a finished manager frame entered locked ends locked. For the deployed code: every entry
but `unlock` leaves the lock word alone, and `unlock` relocks before it returns. -/
def FinishLocked : Prop :=
  ∀ (F : Frame.Run.Node) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node),
    ManagerFrame F → Frame.rawFinished F.exit = true → AllStaticProtectedKept F → FrameSized F →
    SegStartDone F prev n → SegEndN n m → IsFinishNode m = true →
    Locked F.start.state.world → Locked (nodeWorldN m)

/-- The walk-side hypotheses the induction uses for F4. -/
def InterfaceHyps : Prop := SegmentRulesDone ∧ FinishLocked

/-! ## 2. Owed facts that are not about the history -/

/-- **The frame sizes** (the brief's `hsize`): every manager frame entered at or after a rooted
place has calldata below `2^128` and replies below `2^63` bytes. Owed by Jaune or by a gas bound
(no Jaune fact gives it at this pin: `Frame.Running.Entered` bounds the calldata by `2^256`). -/
def FrameSizedStatement : Prop :=
  ∀ (hist : History) (p j : hist.Place) (v : Frame.Run.Visit), ManagerRooted hist p → p ≤ j →
    (hist.pt j).visit = some v → v.frameStart = true → RunsAs manager v.node.start.context = true →
    FrameSized v.node

/-- **Every frame running as the manager runs the manager's code** (J9 with J10, J11): from a rooted
place on, a visit whose frame's storage account is the manager runs `managerCode`. Owed by the
bytecode (no `DELEGATECALL`, `CALLCODE`, `SELFDESTRUCT` in `managerCode`) and by Jaune (no
authorisation or creation re-codes an account holding code: `authorizations_keep`,
`create_fresh`, proved in `FrameFacts.lean`). -/
def ManagerCodeStatement : Prop :=
  ∀ (hist : History) (p j : hist.Place) (v : Frame.Run.Visit), ManagerRooted hist p → p ≤ j →
    (hist.pt j).visit = some v → RunsAs manager v.node.start.context = true →
    v.node.start.context.code = managerCode

/-- **The manager's first step is not a call** (bytecode: `managerCode` begins with `PUSH1 0x80`).
Needed so that a frame's entry segment is never also a finished-at-entry call's (the ether entry
credit and the call's own amount would otherwise be asked of one segment). -/
def ManagerEntryNotCallStatement : Prop :=
  ∀ F : Frame.Run.Node, ManagerFrame F → IsCallNode F = false

/-- **A static subtree keeps the token's balance** (Jaune, J2's strong form restricted to the
token): a static child that succeeds, inside a history, returns a world in which every account the
token reads has the storage of the child's entered world. `static_run_keeps` gives this for
protected accounts only; a token may read an unprotected account. -/
def StaticBalanceKeptStatement : Prop :=
  ∀ (hist : History) (c : Token) (j : hist.Place) (v : Frame.Run.Visit) (sp : Spawn),
    (hist.pt j).visit = some v → spawnOf v = some sp → sp.child.message.context.isStatic = true →
    ∀ out gas sg w' sub trail, sp.result = .ok (.success out gas sg w' sub trail) →
      ∀ a ∈ c.reads, ∀ k, (w'.state.get a).storage.get k = (sp.child.enteredWorld.state.get a).storage.get k

/-- The owed facts, together. -/
def OwedFacts : Prop :=
  FrameSizedStatement ∧ ManagerCodeStatement ∧ ManagerEntryNotCallStatement ∧ StaticBalanceKeptStatement

/-! ## 3. The invariant carried at every boundary -/

/-- **The amounts the induction counts as unposted**: the open entries and the entry a return
boundary closes, not the markers of calls that finished at entry (those are counted at their own
site, the stack's top, and a marker would count them a second time at the next point). At an
observed place nothing is closed, so this is `Blanc.V4.unposted` there. -/
def effUnposted (hist : History) (tok : Address) (bal : World → Nat) (p q : hist.Place) (c : Address) : Int :=
  let s := scan hist tok bal p q
  ((s.stack ++ s.closed.filter fun e => !e.sp.atEntry).map (pendingAmount c)).sum

/-- The left side of the token's backing inequality, over the masked book. -/
def lhsToken (hist : History) (c : Token) (p q : hist.Place) (G : Ghost) : ℚ :=
  book (spanPre manager hist p q) (hist.world q) G c.addr +
    (effUnposted hist c.addr (fun w => c.balance w manager) p q c.addr : ℚ) +
    (inProgress hist c.addr (fun w => c.balance w manager) p q : ℚ)

/-- **The ether a manager frame's entry brought** (H8, entry slack): at the entry visit of a frame
running as the manager, its call value; else zero. The frame's first segment may post it
(`credit`'s native `settle` term). -/
def etherSlack (hist : History) (q : hist.Place) : Nat :=
  match (hist.pt q).visit with
  | some v => if v.frameStart = true ∧ RunsAs manager v.node.start.context = true then
      v.node.start.context.value.toNat else 0
  | none => 0

/-- The left side of the ether backing inequality, with the entry slack. -/
def lhsEther (hist : History) (p q : hist.Place) (G : Ghost) : ℚ :=
  book (spanPre manager hist p q) (hist.world q) G 0 + (effUnposted hist 0 etherBalance p q 0 : ℚ) +
    (etherInFlight hist q : ℚ) + (etherSlack hist q : ℚ)

/-- The lock facts carried with the invariant (H5, H6): the count is the number of nonzero touched
delta words, and while locked every touched delta is zero. -/
structure LockFacts (hist : History) (p q : hist.Place) : Prop where
  count : deltaCount (hist.world q) = nonzeroDeltas (spanPre manager hist p q) (hist.world q)
  lockedZero : Locked (hist.world q) →
    ∀ x ∈ deltaPresOf (spanPre manager hist p q), tload manager (hist.world q) (hashSlot x 0) = 0

/-- **The induction's invariant for a token** at a boundary `q` (the ledger started at `p`). -/
structure SolvInvToken (hist : History) (c : Token) (p q : hist.Place) : Prop where
  kept : UnattributedKept hist p q
  lock : LockFacts hist p q
  /-- While locked nothing is unposted (H5: an after-hook is open only while unlocked). -/
  lockedQuiet : Locked (hist.world q) → effUnposted hist c.addr (fun w => c.balance w manager) p q c.addr = 0
  backed : ∃ G : Ghost, RelOn (spanPre manager hist p q) (hist.world q) G ∧
    lhsToken hist c p q G ≤ (c.balance (hist.world q) manager : ℚ) ∧
    (syncedCurrency (hist.world q) = c.addr → lhsToken hist c p q G ≤ (syncedReserve (hist.world q) : ℚ))

/-- **The induction's invariant for ether** at a boundary `q`. -/
structure SolvInvEther (hist : History) (p q : hist.Place) : Prop where
  kept : UnattributedKept hist p q
  lock : LockFacts hist p q
  lockedQuiet : Locked (hist.world q) → effUnposted hist 0 etherBalance p q 0 = 0
  backed : ∃ G : Ghost, RelOn (spanPre manager hist p q) (hist.world q) G ∧
    lhsEther hist p q G ≤ (etherBalance (hist.world q) : ℚ)

/-! ## 4. Boundaries and the step between two of them -/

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
    SolvInvToken hist c p a → SolvInvToken hist c p b

/-- The ether step from boundary `a` to the next boundary `b`. -/
def EtherStepFrom (hist : History) (p q a b : hist.Place) (L : Finset Bytes) : Prop :=
  ManagerRooted hist p → p ≤ a → Boundary hist p a → NextBoundary hist p a b → b ≤ q →
    hist.EtherBelowFrom p → HashesApart hist p q L →
    SolvInvEther hist p a → SolvInvEther hist p b

/-- **Step, a segment of a manager frame** (row 1: H0 with the bridge H3 and
`SegmentNodesStatement`, the premise's charges inside the segment, `relOn` carried). -/
def StepSegmentTokenStatement : Prop :=
  InterfaceHyps → OwedFacts → ∀ (hist : History) (c : Token) (p q a b : hist.Place) (L : Finset Bytes),
    SameManagerFrame hist a b → TokenStepFrom hist c p q a b L

/-- **Step, an undoing** (row 5: H7 `restore_skip`, the root rollback, `restoreAllows`). -/
def StepUndoTokenStatement : Prop :=
  InterfaceHyps → OwedFacts → ∀ (hist : History) (c : Token) (p q a b : hist.Place) (L : Finset Bytes),
    ¬ SameManagerFrame hist a b → (hist.pt b).restored = true → TokenStepFrom hist c p q a b L

/-- **Step, every other transition** (rows 2-4 and 7-11: J1 locality, frame entries, committing
return boundaries, settlement sub-steps and the transient drop, withdrawals, tips). -/
def StepOtherTokenStatement : Prop :=
  InterfaceHyps → OwedFacts → ∀ (hist : History) (c : Token) (p q a b : hist.Place) (L : Finset Bytes),
    ¬ SameManagerFrame hist a b → (hist.pt b).restored = false → TokenStepFrom hist c p q a b L

/-- **The token step**, whole. -/
def StepTokenStatement : Prop :=
  InterfaceHyps → OwedFacts → ∀ (hist : History) (c : Token) (p q a b : hist.Place) (L : Finset Bytes),
    TokenStepFrom hist c p q a b L

/-- Step, a segment of a manager frame, for ether. -/
def StepSegmentEtherStatement : Prop :=
  InterfaceHyps → OwedFacts → ∀ (hist : History) (p q a b : hist.Place) (L : Finset Bytes),
    SameManagerFrame hist a b → EtherStepFrom hist p q a b L

/-- Step, an undoing, for ether. -/
def StepUndoEtherStatement : Prop :=
  InterfaceHyps → OwedFacts → ∀ (hist : History) (p q a b : hist.Place) (L : Finset Bytes),
    ¬ SameManagerFrame hist a b → (hist.pt b).restored = true → EtherStepFrom hist p q a b L

/-- Step, every other transition, for ether (with the ether premise, J12, H8). -/
def StepOtherEtherStatement : Prop :=
  InterfaceHyps → OwedFacts → ∀ (hist : History) (p q a b : hist.Place) (L : Finset Bytes),
    ¬ SameManagerFrame hist a b → (hist.pt b).restored = false → EtherStepFrom hist p q a b L

/-- **The ether step**, whole. -/
def StepEtherStatement : Prop :=
  InterfaceHyps → OwedFacts → ∀ (hist : History) (p q a b : hist.Place) (L : Finset Bytes),
    EtherStepFrom hist p q a b L

/-! ## 5. Base, induction, H4, H6, targets -/

/-- **The base** (from H9): the invariant holds at the rooted place. -/
def SolvBaseTokenStatement : Prop :=
  ∀ (hist : History) (c : Token) (p : hist.Place), ManagerRooted hist p → SolvInvToken hist c p p

/-- The base, for ether. -/
def SolvBaseEtherStatement : Prop :=
  ∀ (hist : History) (p : hist.Place), ManagerRooted hist p → SolvInvEther hist p p

/-- **The induction**: the invariant holds at every boundary from the rooted place up to `q`. -/
def SolvInductionTokenStatement : Prop :=
  InterfaceHyps → OwedFacts → ∀ (hist : History) (c : Token) (p q : hist.Place) (L : Finset Bytes),
    ManagerRooted hist p → p ≤ q → Token.HonestOn manager c hist p q → HashesApart hist p q L →
    ∀ b : hist.Place, p ≤ b → b ≤ q → Boundary hist p b → SolvInvToken hist c p b

/-- The induction, for ether. -/
def SolvInductionEtherStatement : Prop :=
  InterfaceHyps → OwedFacts → ∀ (hist : History) (p q : hist.Place) (L : Finset Bytes),
    ManagerRooted hist p → p ≤ q → hist.EtherBelowFrom p → HashesApart hist p q L →
    ∀ b : hist.Place, p ≤ b → b ≤ q → Boundary hist p b → SolvInvEther hist p b

/-- **H4, the obligations are within the book**: at a place `q` whose unattributed words are kept
from the root, with every touched delta zero, the listed obligations (hash-separated) are at most the
masked book of any ghost related to the world (claims: masked holders, an untouched listed word
reading zero by H2; fees as stored; positions by C2's `model_export.bridge` on `poolStoreOn`). -/
def ObligationsLeBookStatement : Prop :=
  ∀ (hist : History) (c : Address) (p q : hist.Place) (holders : Finset Address) (positions : Finset Pos)
    (G : Ghost),
    ManagerRooted hist p → p ≤ q → HashesApart hist p q (listedPre c holders positions) →
    UnattributedKept hist p q → RelOn (spanPre manager hist p q) (hist.world q) G →
    (∀ x ∈ deltaPresOf (spanPre manager hist p q), tload manager (hist.world q) (hashSlot x 0) = 0) →
    (obligations (hist.world q) c holders positions : ℚ) ≤ book (spanPre manager hist p q) (hist.world q) G c

/-- **H6, the count fits its word**: over hash-separated preimages, fewer than `2^256` touched delta
words are nonzero (their slots are distinct words off the plain slots). -/
def CountFitsStatement : Prop :=
  ∀ (S : List Bytes) (w : World), PreApart S → nonzeroDeltas S w < 2 ^ 256

/-- **The token target**: `v4_solvent` from the corrected interface and the owed facts. -/
def SolventOfInterfaceStatement : Prop := InterfaceHyps → OwedFacts → v4_solvent

/-- **The ether target**: `v4_solvent_ether` from the corrected interface and the owed facts. -/
def SolventEtherOfInterfaceStatement : Prop := InterfaceHyps → OwedFacts → v4_solvent_ether

/-- **The brief's form** (from the interface as it stands, `SegmentRules`, and the frame sizes).
Not provable from the history side: `SegmentRules` is false for a finished-at-entry start
(finding 1), and nothing in it gives a locked root end (finding 2). Stated so the record names it. -/
def SolventOfSegmentRulesStatement : Prop :=
  SegmentRules → FrameSizedStatement → ManagerCodeStatement → ManagerEntryNotCallStatement →
    StaticBalanceKeptStatement → v4_solvent

end

end Blanc.V4.Proof
