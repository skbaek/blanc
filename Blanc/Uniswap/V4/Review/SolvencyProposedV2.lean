import Blanc.Uniswap.V4.Solvency

/-!
# Uniswap v4 solvency at block ends and at call starts: the proposed restatement

A draft for the user's review, to be read beside `SolvencyCurrent.lean`. Nothing here is frozen,
and the frozen statements are not changed. Written against Blanc `9e21dc644` (Jaune `eadc6fcf1`).
The first version of this draft is kept as `SolvencyProposedV1.lean`.

## What the reader sees

One statement per currency. It speaks at a **moment** of a history, and a moment is one of two
things:

* **the end of a block**, or
* **the start of a call that is never reverted**: any frame that runs code, at any depth.

The world at a moment is read from Jaune's own records: the state a block leaves
(`Block.Run.post`) and the state a recorded frame starts from (`Frame.Run.Kept`).
`Jaune/Check/ExecutionAdequacy.lean` ties both to the executable.

## What is underneath

A moment also carries where it sits in the project's internal timeline (a place of
`History.points`). That field is what lets the statement say "no later than this moment" and
"from the deployment up to this moment"; the statement itself never names a place.

Section 3 proves the two facts that make the hidden field harmless: **every block end is a
moment, and every never-reverted call is a moment.** So nothing the statement appears to cover is
missing. Section 4 proves the statements from the frozen ones.

## What is not here

* **The end of a transaction** is not a moment. The frozen statements do not speak there either,
  so that needs the solvency proof itself extended, not a restatement.
* Two calls with identical recorded runs are the same `Frame.Run.Kept` value. Each still has its
  own moment (its own place); the statement holds at both.
-/

namespace Jaune

open Blanc.Chain

/-- **The world at the end of block `n`** of a history (blocks numbered from `0`, in the order
they ran): the state the block leaves, with transient storage empty, as it is between
transactions. -/
def History.worldAfterBlock (hist : History) (n : Nat) (inHist : n < hist.runs.length) : World :=
  stateWorld hist.runs[n].post.state

/-- **The calls of block `n` that are never reverted**: every frame that ran code in the block
(a message call or a contract creation, at any depth, a transaction's own top-level call
included) and whose effects stand, because it, every call enclosing it and its transaction all
succeeded. Jaune's record (`Block.BodyRecord.frames`). -/
def History.committedCalls (hist : History) (n : Nat) (inHist : n < hist.runs.length) :
    List Frame.Run.Kept :=
  hist.runs[n].body.frames

/-- **The world a call starts in**: the state, and the transient storage, at its first
instruction. -/
def Frame.Run.Kept.entryWorld (call : Frame.Run.Kept) : World := call.node.start.state.world

end Jaune

namespace Blanc.V4.Review

open Jaune Blanc.Chain Blanc.V4

/-! ## 1. Vocabulary -/

/-- **What a moment is**: the end of a block, or the start of a call that is never reverted. -/
inductive Moment.What (hist : History) where
  /-- The end of block `n`. -/
  | blockEnd (n : Nat) (inHist : n < hist.runs.length)
  /-- The start of `call`, one of the never-reverted calls of block `n`. -/
  | callStart (n : Nat) (inHist : n < hist.runs.length) (call : Frame.Run.Kept)
      (committed : call ∈ hist.committedCalls n inHist)

/-- **The world at a moment**, read from Jaune's records. -/
def Moment.What.world {hist : History} : Moment.What hist → World
  | .blockEnd n inHist => hist.worldAfterBlock n inHist
  | .callStart _ _ call _ => call.entryWorld

/-- Internal: place `q` of the history is where the moment sits. For a block end, the point at
`q` is that block's tip. For a call start, the point at `q` lies in block `n`, in a top-level call
that succeeds, and is the first instruction of a never-reverted frame whose recorded run is the
call's. -/
def Moment.What.At {hist : History} (w : Moment.What hist) (q : hist.Place) : Prop :=
  match w with
  | .blockEnd n _ => hist.pt q = tipPoint (n + 1) hist.runs[n].post.state
  | .callStart n _ call _ =>
    (hist.pt q).block = n ∧ (hist.pt q).rootCommits = true ∧
      ∃ v, (hist.pt q).visit = some v ∧ v.node = call.node ∧ v.frameStart = true ∧
        v.kept = true ∧ (hist.pt q).world = call.entryWorld

/-- **A moment of a history**: the end of a block, or the start of a call that is never reverted.

`place` is where the moment sits in the project's internal timeline. The statements never name
it; section 3 proves that every block end and every never-reverted call has one. -/
structure Moment (hist : History) where
  what : Moment.What hist
  place : hist.Place
  located : what.At place

/-- **The world at a moment.** -/
def Moment.world {hist : History} (m : Moment hist) : World := m.what.world

/-- **A deployment of the PoolManager in a history**: a point of the history's timeline at which
the manager has just been deployed and nothing has used it yet. Its code is the deployed runtime,
its storage holds the owner alone, its transient storage is empty, no call into it is in progress,
it is not scheduled for deletion, and the point is never reverted.

`place` is internal, as for a moment. -/
structure Deployment (hist : History) where
  place : hist.Place
  justDeployed : ManagerRooted hist place

/-- **The deployment happened no later than the moment.** -/
def Deployment.NoLaterThan {hist : History} (d : Deployment hist) (m : Moment hist) : Prop :=
  d.place ≤ m.place

/-- **The token premise**, from the deployment up to the moment: the manager's balance of the
token falls only while the manager itself is sending a `transfer`, by no more in total than that
transfer's amount; and each `balanceOf` the manager asks about itself is answered truly.
(`Blanc.Chain.Token.HonestOn`, for the manager.) -/
def TokenHonest {hist : History} (c : Token) (d : Deployment hist) (m : Moment hist) : Prop :=
  Token.HonestOn manager c hist d.place m.place

/-- **The hash premise**, from the deployment up to the moment: the storage slots of the chosen
holders' and positions' entries do not collide with one another, with any slot the manager
computed by hashing in that stretch, or with the manager's fixed slots.
(`Blanc.V4.HashesApart`.) -/
def NoSlotCollision {hist : History} (d : Deployment hist) (m : Moment hist) (currency : Address)
    (holders : Finset Address) (positions : Finset Pos) : Prop :=
  HashesApart hist d.place m.place (listedPre currency holders positions)

/-- **The ether premise**: in every block from the deployment's block on, the ether in existence
when the block starts, plus the validator withdrawals it pays, is below `2^256` wei.
(`History.EtherBelowFrom`.) -/
def EtherFits {hist : History} (d : Deployment hist) : Prop := hist.EtherBelowFrom d.place

/-- **Solvent in a token**, in a world: the manager's balance of the token covers what it owes the
chosen holders and positions in that token (their claim tokens, plus the accrued protocol fees,
plus the positions' claims). -/
def Solvent (c : Token) (w : World) (holders : Finset Address) (positions : Finset Pos) : Prop :=
  obligations w c.addr holders positions ≤ c.balance w manager

/-- **Solvent in native ether**, in a world: the same, for currency `0` and the manager's ether
balance. -/
def SolventInEther (w : World) (holders : Finset Address) (positions : Finset Pos) : Prop :=
  obligations w 0 holders positions ≤ etherBalance w

/-! ## 2. The proposed statements -/

/-- **v4 solvency at block ends and at call starts** (token). For every history (Cancun through
BPO2) in which the manager is deployed, every token, and every moment no earlier than the
deployment at which the manager is locked: if the token premise holds from the deployment up to
the moment, then for any holders and positions whose slots do not collide, the manager is solvent
in the token at the moment.

At the end of a block the manager is always locked (`Moment.locked_of_blockEnd`), so there the
lock premise costs nothing. Any contract that reads the manager's books or a token balance does so
by making a call, so the state it sees is the state at a call's start. -/
def v4_solvent_at_moments : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (c : Token) (d : Deployment hist) (m : Moment hist),
    d.NoLaterThan m → Locked m.world →
    TokenHonest c d m →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      NoSlotCollision d m c.addr holders positions →
      Solvent c m.world holders positions

/-- **v4 solvency at block ends and at call starts** (native ether): the same, with the ether
premise in place of the token premise. -/
def v4_solvent_ether_at_moments : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (d : Deployment hist) (m : Moment hist),
    d.NoLaterThan m → Locked m.world →
    EtherFits d →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      NoSlotCollision d m 0 holders positions →
      SolventInEther m.world holders positions

/-! ## 3. Nothing is missing: every block end and every never-reverted call is a moment -/

/-- **Every block end is a moment.** -/
theorem Moment.exists_blockEnd (hist : History) (n : Nat) (inHist : n < hist.runs.length) :
    ∃ m : Moment hist, m.what = .blockEnd n inHist := by
  have hz : (hist.runs[n], n) ∈ hist.runs.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem inHist)
  have hmem : tipPoint (n + 1) hist.runs[n].post.state ∈ hist.points := by
    unfold History.points
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨(hist.runs[n], n), hz, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩)
  obtain ⟨q, hq⟩ := List.get_of_mem hmem
  exact ⟨⟨.blockEnd n inHist, q, hq⟩, rfl⟩

/-- The first event of a frame's events is the visit of its first node. -/
private theorem eventsFrom_head {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept fs : Bool) (enc : List CallContext)
    (counter : Nat) :
    ∃ rest, Frame.Run.eventsFrom t path kept fs enc counter =
      .visit ⟨⟨r, out, t⟩, path, kept, fs, enc⟩ :: rest := by
  cases t <;> rw [Frame.Run.eventsFrom] <;> exact ⟨_, rfl⟩

/-- A never-reverted frame of a run is the node of a visit that starts a frame and is kept. -/
private theorem visit_of_committedFrame {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) {k : Frame.Run.Kept} (hk : k ∈ Frame.Run.committedFrames t) :
    ∃ v, Frame.Run.Event.visit v ∈ Frame.Run.events t ∧ v.node = k.node ∧ v.frameStart = true ∧
      v.kept = true := by
  unfold Frame.Run.committedFrames at hk
  split at hk
  · rcases List.mem_cons.mp hk with rfl | hk
    · obtain ⟨rest, hrest⟩ := eventsFrom_head t [] true true [] 0
      refine ⟨⟨⟨r, out, t⟩, [], true, true, []⟩, ?_, rfl, rfl, rfl⟩
      unfold Frame.Run.events
      rw [hrest]
      exact List.mem_cons_self ..
    · unfold Frame.Run.descendantFrames at hk
      obtain ⟨v, hv, hvk⟩ := List.mem_filterMap.mp hk
      split at hvk
      · cases hvk
      · unfold Frame.Run.Visit.toKept? at hvk
        split at hvk
        · rename_i h
          cases hvk
          unfold Frame.Run.visits at hv
          obtain ⟨e, he, hev⟩ := List.mem_filterMap.mp hv
          cases e with
          | visit w =>
            have hw : w = v := by simpa [Frame.Run.Event.visit?] using hev
            subst hw
            exact ⟨w, he, rfl, h.2.1, h.1⟩
          | exit _ => simp [Frame.Run.Event.visit?] at hev
        · cases hvk
  · cases hk

/-- The point of an event of a list is among the list's points. -/
private theorem eventPoint_mem {b : Nat} {c : Bool} :
    ∀ {o : List (List Address)} {es : List Frame.Run.Event} {e : Frame.Run.Event}, e ∈ es →
      ∃ o', (eventPoint b c o' e).1 ∈ eventPoints b c o es
  | _, [], _, h => by cases h
  | o, e' :: es, e, h => by
    rw [eventPoints]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨o, List.mem_cons_self ..⟩
    · obtain ⟨o', ho'⟩ := eventPoint_mem (o := (eventPoint b c o e').2) h
      exact ⟨o', List.mem_cons_of_mem _ ho'⟩

/-- The point of an event of a root's run is among the root's points. -/
private theorem rootPoints_of_event {b : Nat} {root : Root} {e : Frame.Run.Event}
    (he : e ∈ Frame.Run.events root.run) :
    ∃ o, (eventPoint b (Frame.settlementCommits root.frame root.outcome) o e).1 ∈
      rootPoints b root := by
  obtain ⟨o, ho⟩ := eventPoint_mem (b := b)
    (c := Frame.settlementCommits root.frame root.outcome) (o := []) he
  exact ⟨o, List.mem_append_left _ ho⟩

/-- The points of a top-level call's root are among the top-level call's points. -/
private theorem topPoints_of_root {b : Nat} {tl : TopLevel.Result} {root : Root}
    (h : tl.enteredRoot = some root) : ∀ p ∈ rootPoints b root, p ∈ topPoints b tl := by
  intro p hp
  cases tl with
  | refused _ => simp [TopLevel.Result.enteredRoot] at h
  | frame f refund top =>
    simp only [TopLevel.Result.enteredRoot] at h
    cases hr : top.root with
    | none => simp [hr] at h
    | some r =>
      rw [hr] at h
      have hroot : Root.ofEntry f r = root := by simpa using h
      subst hroot
      simp only [topPoints, hr]
      exact List.mem_cons_of_mem _ hp

/-- The points of an operation's root are among the operation's points. -/
private theorem opPoints_of_root {b : Nat} {σ : State} {op : Body.OperationResult} {root : Root}
    (h : op.enteredRoot = some root) : ∀ p ∈ rootPoints b root, p ∈ opPoints b σ op := by
  intro p hp
  cases op with
  | systemCall _ _ sr =>
    have ht := topPoints_of_root (b := b) (tl := sr.message) h p hp
    simp only [opPoints, sysPoints]
    exact List.mem_cons_of_mem _ ht
  | requestCall _ _ _ sr =>
    have ht := topPoints_of_root (b := b) (tl := sr.message) h p hp
    simp only [opPoints, sysPoints]
    exact List.mem_cons_of_mem _ ht
  | transaction run =>
    have ht := topPoints_of_root (b := b) (tl := run.message) h p hp
    simp only [opPoints, txPoints, List.mem_cons, List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr (Or.inr ht))))
  | withdrawals _ _ => simp [Body.OperationResult.enteredRoot] at h
  | depositRequests _ => simp [Body.OperationResult.enteredRoot] at h
  | rewards _ _ _ => simp [Body.OperationResult.enteredRoot] at h
  | buildAccessList _ => simp [Body.OperationResult.enteredRoot] at h
  | checkAccessListLimit => simp [Body.OperationResult.enteredRoot] at h

/-- The points of an operation of a block are among the block's points, from some starting
state. -/
theorem opsPoints_of_mem {b : Nat} :
    ∀ {σ : State} {ops : List Body.OperationResult} {op : Body.OperationResult}, op ∈ ops →
      ∃ σ', ∀ p ∈ opPoints b σ' op, p ∈ opsPoints b σ ops
  | _, [], _, h => by cases h
  | σ, o :: ops, op, h => by
    rw [opsPoints]
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨σ, fun p hp => List.mem_append_left _ hp⟩
    · obtain ⟨σ', h'⟩ := opsPoints_of_mem (σ := opAfter σ o) h
      exact ⟨σ', fun p hp => List.mem_append_right _ (h' p hp)⟩

/-- **Every never-reverted call is a moment.** -/
theorem Moment.exists_callStart (hist : History) (n : Nat) (inHist : n < hist.runs.length)
    (call : Frame.Run.Kept) (committed : call ∈ hist.committedCalls n inHist) :
    ∃ m : Moment hist, m.what = .callStart n inHist call committed := by
  have hc : call ∈ hist.runs[n].body.frames := committed
  unfold Block.BodyRecord.frames at hc
  obtain ⟨root, hroot, hcall⟩ := List.mem_flatMap.mp hc
  unfold Block.BodyRecord.roots at hroot
  obtain ⟨op, hop, hopr⟩ := List.mem_filterMap.mp hroot
  have commits : Frame.settlementCommits root.frame root.outcome = true := by
    by_contra hne
    rw [Root.frames_of_failed (by simpa using hne)] at hcall
    cases hcall
  rw [Root.frames_of_success commits] at hcall
  obtain ⟨v, hev, hnode, hfs, hkept⟩ := visit_of_committedFrame root.run hcall
  obtain ⟨o, hpt⟩ := rootPoints_of_event (b := n) hev
  obtain ⟨σ', hσ⟩ := opsPoints_of_mem (b := n) (σ := hist.runs[n].parent.state) hop
  have hz : (hist.runs[n], n) ∈ hist.runs.zipIdx :=
    List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem inHist)
  have hmem : (eventPoint n (Frame.settlementCommits root.frame root.outcome) o (.visit v)).1 ∈
      hist.points := by
    unfold History.points
    exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨(hist.runs[n], n), hz, List.mem_append_left _ (hσ _ (opPoints_of_root hopr _ hpt))⟩)
  obtain ⟨q, hq⟩ := List.get_of_mem hmem
  have hq' : hist.pt q =
      (eventPoint n (Frame.settlementCommits root.frame root.outcome) o (.visit v)).1 := hq
  refine ⟨⟨.callStart n inHist call committed, q, ?_⟩, rfl⟩
  show (hist.pt q).block = n ∧ (hist.pt q).rootCommits = true ∧
    ∃ v, (hist.pt q).visit = some v ∧ v.node = call.node ∧ v.frameStart = true ∧
      v.kept = true ∧ (hist.pt q).world = call.entryWorld
  rw [hq']
  refine ⟨rfl, commits, v, rfl, hnode, hfs, hkept, ?_⟩
  show v.node.start.state.world = call.node.start.state.world
  rw [hnode]

/-! ## 4. The statements follow from the frozen ones -/

/-- A moment's place is an observed place. -/
theorem Moment.observed {hist : History} (m : Moment hist) : hist.Observed m.place := by
  obtain ⟨what, place, located⟩ := m
  cases what with
  | blockEnd n inHist =>
    have h : hist.pt place = tipPoint (n + 1) hist.runs[n].post.state := located
    exact Or.inl (by rw [h]; rfl)
  | callStart n inHist call committed =>
    obtain ⟨-, hroot, v, hv, -, hfs, hkept, -⟩ := located
    exact Or.inr ⟨v, hv, hfs, hkept, hroot⟩

/-- The world at a moment's place is the moment's world. -/
theorem Moment.world_place {hist : History} (m : Moment hist) : hist.world m.place = m.world := by
  obtain ⟨what, place, located⟩ := m
  cases what with
  | blockEnd n inHist =>
    have h : hist.pt place = tipPoint (n + 1) hist.runs[n].post.state := located
    show (hist.pt place).world = stateWorld hist.runs[n].post.state
    rw [h]
    rfl
  | callStart n inHist call committed =>
    obtain ⟨-, -, v, -, -, -, -, hw⟩ := located
    exact hw

/-- Between transactions the manager is locked: a world built from a state alone has empty
transient storage. -/
theorem locked_stateWorld (s : State) : Locked (stateWorld s) := by
  simp [Locked, tload, stateWorld, Storage.get, Storage.empty]
  rfl

/-- **At the end of a block the manager is locked.** -/
theorem Moment.locked_of_blockEnd {hist : History} (m : Moment hist) {n : Nat}
    {inHist : n < hist.runs.length} (h : m.what = .blockEnd n inHist) : Locked m.world := by
  unfold Moment.world
  rw [h]
  exact locked_stateWorld _

/-- **The frozen token statement gives the proposed one.** -/
theorem at_moments_of_frozen (frozen : v4_solvent) : v4_solvent_at_moments := by
  intro hist covered c d m later locked honest holders positions apart
  have h := frozen hist covered c d.place m.place d.justDeployed later m.observed
    (by rw [m.world_place]; exact locked) honest holders positions apart
  rw [m.world_place] at h
  exact h

/-- **The frozen ether statement gives the proposed one.** -/
theorem ether_at_moments_of_frozen (frozen : v4_solvent_ether) : v4_solvent_ether_at_moments := by
  intro hist covered d m later locked fits holders positions apart
  have h := frozen hist covered d.place m.place d.justDeployed later m.observed
    (by rw [m.world_place]; exact locked) fits holders positions apart
  rw [m.world_place] at h
  exact h

end Blanc.V4.Review
