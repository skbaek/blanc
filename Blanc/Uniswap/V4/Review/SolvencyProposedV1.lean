import Blanc.Uniswap.V4.Solvency

/-!
# Uniswap v4 solvency: a proposed restatement at block ends and at call starts

A draft for the user's review, to be read beside `SolvencyCurrent.lean`. Nothing here is frozen,
and the frozen statements are not changed. Written against Blanc `9e21dc644` (Jaune `eadc6fcf1`).

## What changes for the reader

The frozen statements conclude at an *observed place* of a history. Unfolded, an observed place is
a block tip or the entry of a frame that is never undone. This file says that directly, in two
statements per currency:

* **at the end of every block**, and
* **at the start of every call that is never reverted**, when the manager is locked there.

The conclusion no longer mentions a place. It reads the state a block leaves
(`Block.Run.post`) and the state a recorded frame starts from (`Frame.Run.Kept`), which are
Jaune's own records: `Jaune/Check/ExecutionAdequacy.lean` proves that a history exists exactly
when the block function accepts the blocks, and that each recorded frame is a run of the frame
function from its recorded start.

Places are still used underneath, in three definitions of section 1 that a reader can take by
their one-line descriptions: the moment of deployment, the token premise and the hash premise.

## What it costs

* The premises are asked from the deployment **through the end of the block** the conclusion is
  in. For a block end that is exactly the frozen premise. For a call start it is a little more
  than the frozen premise, which stops at the call.
* A call in the deployment's own block, after the deployment, is not covered. Calls are covered
  from the next block on; block ends are covered from the deployment's own block on.
* Section 3 states the two facts that would make these statements corollaries of the frozen
  ones, and proves all four statements from the frozen ones and those two facts.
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

/-- **A deployment of the PoolManager in a history**: a moment of the history at which the
manager has just been deployed and nothing has used it yet. Its code is the deployed runtime, its
storage holds the owner alone, its transient storage is empty, no call into it is in progress, it
is not scheduled for deletion, and the moment is never reverted.

The moment is kept as a place of the history, which is the project's internal vocabulary. The
statements below never name it. -/
structure Deployment (hist : History) where
  place : hist.Place
  justDeployed : ManagerRooted hist place

/-- **The deployment happened before block `n` starts.** (Blocks are numbered from `0`. A moment
inside block `i` carries index `i`; the moment between block `i` and block `i + 1` carries
`i + 1`.) -/
def Deployment.BeforeBlock {hist : History} (d : Deployment hist) (n : Nat) : Prop :=
  (hist.pt d.place).block < n ∨ ((hist.pt d.place).block = n ∧ (hist.pt d.place).tip = true)

/-- **The deployment happened no later than the end of block `n`.** -/
def Deployment.ByEndOfBlock {hist : History} (d : Deployment hist) (n : Nat) : Prop :=
  d.BeforeBlock (n + 1)

/-- Place `q` is the end of block `n`. Internal: used only to say "through the end of block `n`"
in the two premises below. -/
def IsEndOfBlock (hist : History) (n : Nat) (q : hist.Place) : Prop :=
  (hist.pt q).tip = true ∧ (hist.pt q).block = n + 1

/-- **The token premise**, from the deployment through the end of block `n`: the manager's
balance of the token falls only while the manager itself is sending a `transfer`, by no more in
total than that transfer's amount; and each `balanceOf` the manager asks about itself is answered
truly. (`Blanc.Chain.Token.HonestOn`, for the manager.) -/
def TokenHonest {hist : History} (c : Token) (d : Deployment hist) (n : Nat) : Prop :=
  ∀ q : hist.Place, IsEndOfBlock hist n q → Token.HonestOn manager c hist d.place q

/-- **The hash premise**, from the deployment through the end of block `n`: the storage slots of
the chosen holders' and positions' entries do not collide with one another, with any slot the
manager computed by hashing in that stretch, or with the manager's fixed slots.
(`Blanc.V4.HashesApart`.) -/
def NoSlotCollision {hist : History} (d : Deployment hist) (n : Nat) (currency : Address)
    (holders : Finset Address) (positions : Finset Pos) : Prop :=
  ∀ q : hist.Place, IsEndOfBlock hist n q →
    HashesApart hist d.place q (listedPre currency holders positions)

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

/-- **Solvency at the end of every block** (token). For every history (Cancun through BPO2) in
which the manager is deployed, every token, and every block `n` whose end comes at or after the
deployment: if the token premise holds through the end of block `n`, then for any holders and
positions whose slots do not collide, the manager is solvent in the token at the end of block
`n`.

No lock premise: between transactions the manager is always locked. -/
def v4_solvent_at_block_ends : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (d : Deployment hist) (c : Token)
    (n : Nat) (inHist : n < hist.runs.length), d.ByEndOfBlock n →
    TokenHonest c d n →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      NoSlotCollision d n c.addr holders positions →
      Solvent c (hist.worldAfterBlock n inHist) holders positions

/-- **Solvency at the start of every call** (token). For every history (Cancun through BPO2) in
which the manager is deployed, every token, every block `n` that starts after the deployment, and
every call of that block that is never reverted: if the manager is locked when the call starts,
and the token premise holds through the end of block `n`, then for any holders and positions
whose slots do not collide, the manager is solvent in the token when the call starts.

Any contract that reads the manager's books or a token balance does so by making a call, so the
state it sees is the state at a call's start. -/
def v4_solvent_at_call_starts : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (d : Deployment hist) (c : Token)
    (n : Nat) (inHist : n < hist.runs.length), d.BeforeBlock n →
    TokenHonest c d n →
    ∀ call ∈ hist.committedCalls n inHist, Locked call.entryWorld →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      NoSlotCollision d n c.addr holders positions →
      Solvent c call.entryWorld holders positions

/-- **Solvency at the end of every block** (native ether): the same, with the ether premise in
place of the token premise. -/
def v4_solvent_ether_at_block_ends : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (d : Deployment hist)
    (n : Nat) (inHist : n < hist.runs.length), d.ByEndOfBlock n →
    EtherFits d →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      NoSlotCollision d n 0 holders positions →
      SolventInEther (hist.worldAfterBlock n inHist) holders positions

/-- **Solvency at the start of every call** (native ether): the same, with the ether premise in
place of the token premise. -/
def v4_solvent_ether_at_call_starts : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (d : Deployment hist)
    (n : Nat) (inHist : n < hist.runs.length), d.BeforeBlock n →
    EtherFits d →
    ∀ call ∈ hist.committedCalls n inHist, Locked call.entryWorld →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      NoSlotCollision d n 0 holders positions →
      SolventInEther call.entryWorld holders positions

/-! ## 3. How these relate to the frozen statements

Two facts about `History.points` would make all four statements corollaries of the frozen
`v4_solvent` and `v4_solvent_ether`. Neither is in the tree today. They are stated here so that
the gap is exact; they are the "coverage" half of the question whether a history's points are the
states the executable goes through, asked only of the two kinds of moment the headlines use. -/

/-- **Owed: block ends are places.** The end of block `n` is a place of the history: its point is
the block's tip, and it comes at or after every moment that is before block `n + 1` starts. -/
def BlockEndsArePlaces : Prop :=
  ∀ (hist : History) (n : Nat) (inHist : n < hist.runs.length),
    ∃ q : hist.Place, hist.pt q = tipPoint (n + 1) hist.runs[n].post.state ∧
      ∀ p : hist.Place,
        ((hist.pt p).block < n + 1 ∨ ((hist.pt p).block = n + 1 ∧ (hist.pt p).tip = true)) → p ≤ q

/-- **Owed: committed calls are observed places.** Each never-reverted call of block `n` is an
observed place of the history with the call's starting world. It comes after every moment that is
before block `n` starts, and no later than the end of block `n`. -/
def CommittedCallsAreObserved : Prop :=
  ∀ (hist : History) (n : Nat) (inHist : n < hist.runs.length),
    ∀ call ∈ hist.committedCalls n inHist,
      ∃ q : hist.Place, hist.Observed q ∧ hist.world q = call.entryWorld ∧
        (∀ p : hist.Place,
          ((hist.pt p).block < n ∨ ((hist.pt p).block = n ∧ (hist.pt p).tip = true)) → p ≤ q) ∧
        ∀ e : hist.Place, IsEndOfBlock hist n e → q ≤ e

/-- Between transactions the manager is locked: a world built from a state alone has empty
transient storage. -/
theorem locked_stateWorld (s : State) : Locked (stateWorld s) := by
  simp [Locked, tload, stateWorld, Storage.get, Storage.empty]
  rfl

/-- The frozen token statement gives the block-end statement, given that block ends are places. -/
theorem at_block_ends_of_frozen (frozen : v4_solvent) (ends : BlockEndsArePlaces) :
    v4_solvent_at_block_ends := by
  intro hist covered d c n inHist deployed honest holders positions apart
  obtain ⟨q, hq, after⟩ := ends hist n inHist
  have tip : (hist.pt q).tip = true := by rw [hq]; rfl
  have blk : (hist.pt q).block = n + 1 := by rw [hq]; rfl
  have hw : hist.world q = hist.worldAfterBlock n inHist := by
    unfold History.world History.worldAfterBlock
    rw [hq]
    rfl
  have h := frozen hist covered c d.place q d.justDeployed (after d.place deployed) (Or.inl tip)
    (by rw [hw]; exact locked_stateWorld _) (honest q ⟨tip, blk⟩) holders positions
    (apart q ⟨tip, blk⟩)
  rw [hw] at h
  exact h

/-- The frozen ether statement gives the block-end statement, given that block ends are places. -/
theorem ether_at_block_ends_of_frozen (frozen : v4_solvent_ether) (ends : BlockEndsArePlaces) :
    v4_solvent_ether_at_block_ends := by
  intro hist covered d n inHist deployed fits holders positions apart
  obtain ⟨q, hq, after⟩ := ends hist n inHist
  have tip : (hist.pt q).tip = true := by rw [hq]; rfl
  have blk : (hist.pt q).block = n + 1 := by rw [hq]; rfl
  have hw : hist.world q = hist.worldAfterBlock n inHist := by
    unfold History.world History.worldAfterBlock
    rw [hq]
    rfl
  have h := frozen hist covered d.place q d.justDeployed (after d.place deployed) (Or.inl tip)
    (by rw [hw]; exact locked_stateWorld _) fits holders positions (apart q ⟨tip, blk⟩)
  rw [hw] at h
  exact h

/-- The token premise up to a later place gives it up to an earlier one. -/
theorem honestOn_mono {hist : History} {c : Token} {p q e : hist.Place} (h : q ≤ e)
    (H : Token.HonestOn manager c hist p e) : Token.HonestOn manager c hist p q :=
  fun j hpj hjq => H j hpj (le_trans hjq h)

/-- What the manager hashed up to an earlier place, it hashed up to a later one. -/
theorem spanPre_subset {hist : History} {p q e : hist.Place} (h : q ≤ e) :
    ∀ x ∈ spanPre manager hist p q, x ∈ spanPre manager hist p e := by
  intro x hx
  unfold spanPre at hx ⊢
  rw [List.mem_filterMap] at hx ⊢
  obtain ⟨a, ha, hfa⟩ := hx
  rw [List.mem_filter] at ha
  refine ⟨a, List.mem_filter.mpr ⟨ha.1, ?_⟩, hfa⟩
  have hb := ha.2
  simp only [decide_eq_true_eq] at hb ⊢
  exact ⟨hb.1, le_trans hb.2 h⟩

/-- The hash premise up to a later place gives it up to an earlier one. -/
theorem hashesApart_mono {hist : History} {p q e : hist.Place} {L : Finset Bytes} (h : q ≤ e)
    (H : HashesApart hist p e L) : HashesApart hist p q L := by
  unfold HashesApart SlotsApart at H ⊢
  have sub : ∀ x, x ∈ spanPre manager hist p q ++ L.toList ++ constantPres →
      x ∈ spanPre manager hist p e ++ L.toList ++ constantPres := by
    intro x hx
    simp only [List.mem_append] at hx ⊢
    rcases hx with (hx | hx) | hx
    · exact Or.inl (Or.inl (spanPre_subset h x hx))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  exact ⟨fun x hx y hy i hi j hj he => H.1 x (sub x hx) y (sub y hy) i hi j hj he,
    fun x hx i hi n hn => H.2 x (sub x hx) i hi n hn⟩

/-- The frozen token statement gives the call-start statement, given both owed facts. -/
theorem at_call_starts_of_frozen (frozen : v4_solvent) (ends : BlockEndsArePlaces)
    (calls : CommittedCallsAreObserved) : v4_solvent_at_call_starts := by
  intro hist covered d c n inHist deployed honest call hcall locked holders positions apart
  obtain ⟨q, observed, hw, after, before⟩ := calls hist n inHist call hcall
  obtain ⟨e, he, -⟩ := ends hist n inHist
  have isEnd : IsEndOfBlock hist n e := ⟨by rw [he]; rfl, by rw [he]; rfl⟩
  have qe : q ≤ e := before e isEnd
  have h := frozen hist covered c d.place q d.justDeployed (after d.place deployed) observed
    (by rw [hw]; exact locked) (honestOn_mono qe (honest e isEnd)) holders positions
    (hashesApart_mono qe (apart e isEnd))
  rw [hw] at h
  exact h

/-- The frozen ether statement gives the call-start statement, given both owed facts. -/
theorem ether_at_call_starts_of_frozen (frozen : v4_solvent_ether) (ends : BlockEndsArePlaces)
    (calls : CommittedCallsAreObserved) : v4_solvent_ether_at_call_starts := by
  intro hist covered d n inHist deployed fits call hcall locked holders positions apart
  obtain ⟨q, observed, hw, after, before⟩ := calls hist n inHist call hcall
  obtain ⟨e, he, -⟩ := ends hist n inHist
  have isEnd : IsEndOfBlock hist n e := ⟨by rw [he]; rfl, by rw [he]; rfl⟩
  have qe : q ≤ e := before e isEnd
  have h := frozen hist covered d.place q d.justDeployed (after d.place deployed) observed
    (by rw [hw]; exact locked) fits holders positions (hashesApart_mono qe (apart e isEnd))
  rw [hw] at h
  exact h

end Blanc.V4.Review
