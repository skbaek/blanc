import Blanc.Composition.Uniswap.V4.Proof.FeesOwedSnapshotJoin
import Blanc.Composition.Uniswap.V4.Proof.AsAskedReach

/-!
# The manager's books where every call starts

Internal lemmas for `v4_adds_as_asked_headline` and `v4_removes_as_asked_headline` (package WP3 of
the proof plan). The manager's frame lemmas take the books at the frame's entry; this file gives
them for every call that ran code, at any depth, inside a frame entered with books over seeds that
cover what its code hashed.

* `seededFrame_spineBooks`: in such a frame, the books hold at every node of its spine that ran a
  call (`RelatedSegments.ranBooks` for the manager, `poolBooks_nonManagerSpine'` otherwise).
* `booksCarry`, `seededFrame_callBooks`: a `SpineCarry` whose frames are entered with the books,
  and its conclusion: every call that ran code inside such a frame starts with the books.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline Blanc.Lift

/-- **A frame entered with the books over seeds**: it has the entry facts, it finished, what the
manager hashed in what its code did is among the seeds `S₀`, and the books over `S₀ ++ listed` hold
where it starts. -/
structure BooksFrame (S₀ listed : List Bytes) (F : Frame.Run.Node) : Prop where
  facts : FrameEntryFacts F
  finished : Frame.rawFinished F.exit = true
  seeded : HashedAmong S₀ (did F.run)
  books : ∃ G, RelOn (S₀ ++ listed) F.start.state.world G

/-- **The books at every call a seeded frame runs**: in a frame entered with the books over seeds,
the books hold at every node of its spine that ran a call. -/
theorem seededFrame_spineBooks {S₀ listed : List Bytes} (apart : PreApart (S₀ ++ listed ++ constantPres))
    {key : PoolKey} (idListed : key.idPre ∈ listed) {F : Frame.Run.Node} (frm : BooksFrame S₀ listed F) :
    ∀ m ∈ Frame.Run.spine F.run, IsRanCall m = true → ∃ G, RelOn (S₀ ++ listed) (nodeWorldN m) G := by
  obtain ⟨facts, finished, seeded, G, initial⟩ := frm
  have step := seeded_resumeStep apart idListed facts seeded
  have resumeBooks : ∀ m ∈ Frame.Run.spine F.run, ∀ u, m.parentNext = some u → IsRanCall m = true →
      ∀ G, RelOn (S₀ ++ listed) (nodeWorldN m) G →
        ∃ G', RelOn (S₀ ++ listed) (nodeWorldN u) G' ∧
          KeepsPoolPrices (S₀ ++ listed) (nodeWorldN m) (nodeWorldN u) :=
    fun m hm u hu ran G b => (step m hm u hu ran G b).1
  intro m member ran
  by_cases isManager : F.start.context.recipient = manager
  · have frame : ManagerFrame F :=
      ⟨beq_iff_eq.mpr isManager, facts.executes isManager, facts.entered, facts.noStateGas⟩
    obtain ⟨last, -, -, -, -, -, walk⟩ := seededManager_spineWalk apart facts frame finished seeded resumeBooks
      initial
    exact RelatedSegments.ranBooks walk member ran
  · obtain ⟨G', books, -⟩ := poolBooks_nonManagerSpine' facts isManager resumeBooks initial m member
    exact ⟨G', books⟩

/-- What the books carry observes of an item: a call that ran code starts with the books. -/
def BooksSeen (S : List Bytes) : Item → Prop
  | .call made _ _ => made.ranCode = true → ∃ G, RelOn S made.start G
  | .step _ => True

/-- **The books carry**: frames entered with the books over seeds, a trivial invariant, and the
observation that every call that ran code starts with the books. -/
theorem booksCarry {S₀ listed : List Bytes} (apart : PreApart (S₀ ++ listed ++ constantPres))
    {key : PoolKey} (idListed : key.idPre ∈ listed) :
    SpineCarry (BooksFrame S₀ listed) (fun _ => False) (fun _ => True) (BooksSeen (S₀ ++ listed)) := by
  have atCall : ∀ {F : Frame.Run.Node} {i : Nat} (c : RanAt F i), BooksFrame S₀ listed F →
      ∃ G, RelOn (S₀ ++ listed) c.cr.state.world G := by
    intro F i c frm
    obtain ⟨G, books⟩ := seededFrame_spineBooks apart idListed frm c.node c.node_mem rfl
    have head : c.node.head = .callRan c.f c.cr c.raw c.pc c.state := rfl
    exact ⟨G, relOn_sload (callRan_entry_words (a := manager) head
      (frm.facts.spineHasCode' c.node_mem)).1 books⟩
  exact {
    instruction := fun _ _ _ => trivial
    next := fun _ _ _ => trivial
    halt := fun _ _ _ _ _ _ => trivial
    callDone := fun _ _ _ => ⟨trivial, fun ran => nomatch ran⟩
    enter := fun _ _ _ => trivial
    rollback := fun _ _ _ _ => trivial
    jumped := fun _ _ jump => jump.elim
    descend := by
      intro F i c frm _ _ kept _
      have seenChild : HashedAmong S₀ (did c.child) :=
        frm.seeded.of_subset fun item seen => everywhere_of_spine F.run c.node_mem item
          (everywhere_of_keptChild c.stepped c.entered c.child c.returned c.rest kept item seen)
      exact ⟨frm.facts.childAt c.node_mem c.child c.stepped c.entered,
        Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept),
        seenChild, atCall c frm⟩
    returned := fun _ _ _ _ _ _ => trivial
    callSeen := fun c frm _ _ _ => fun _ => atCall c frm }

/-- **Every call that ran code inside a seeded frame entered with the books starts with them.** -/
theorem seededFrame_callBooks {S₀ listed : List Bytes} (apart : PreApart (S₀ ++ listed ++ constantPres))
    {key : PoolKey} (idListed : key.idPre ∈ listed) {F : Frame.Run.Node} (frm : BooksFrame S₀ listed F)
    {made : Call} {inside : List Item} {after : World}
    (member : Item.call made inside after ∈ everywhere (did F.run)) (ran : made.ranCode = true) :
    ∃ G, RelOn (S₀ ++ listed) made.start G :=
  ((booksCarry apart idListed).frame F frm trivial).2.2 _ member ran

/-- **The books where every call of a later block starts**: under `UnderManagerForks`, with the
manager fresh at the end of block `freshAt` and the listed preimages kept apart from what it hashed in
the history, every call that ran code, found anywhere in what a block after `freshAt` did, starts
with the books over `managerHashed hist ++ listed`. -/
theorem relOn_at_call_of_block {hist : History} (forks : UnderManagerForks hist) {listed : List Bytes}
    (separated : NoSlotCollision hist listed.toFinset) {freshAt : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    {key : PoolKey} (idListed : key.idPre ∈ listed) {blk : Block.Run hist.cfg}
    (inBlk : blk ∈ hist.runs.drop (freshAt + 1)) {made : Call} {inside : List Item} {after : World}
    (member : Item.call made inside after ∈ everywhere (blockDid blk)) (ran : made.ranCode = true) :
    ∃ G, RelOn (managerHashed hist ++ listed) made.start G := by
  obtain ⟨j, hj, atJ⟩ := List.mem_iff_getElem.mp inBlk
  have hj' : freshAt + 1 + j < hist.runs.length := by rw [List.length_drop] at hj; omega
  have hidx : hist.runs[freshAt + 1 + j] = blk := by rw [← atJ]; exact List.getElem_drop.symm
  have inHist : blk ∈ hist.runs := List.mem_of_mem_drop inBlk
  obtain ⟨root, inBlock, seen⟩ := mem_everywhere_blockDid.mp member
  have rootBooks := ((poolBooks_fromFresh forks separated fresh (freshAt + 1 + j) hj' (by omega)).2
    (by omega)) root (by rw [hidx]; exact inBlock)
  have code := ((managerCodeFromFresh forks fresh (freshAt + 1 + j) hj' (by omega)).2 (by omega)) root
    (by rw [hidx]; exact inBlock)
  by_cases kept : succeeded root.settled = true
  · rcases (mem_everywhere_executionDid_kept kept).mp seen with here | deeper
    · unfold executionDid at here
      cases here
      exact rootBooks.1
    · have frm : BooksFrame (managerHashed hist) listed (rootNode root) :=
        ⟨FrameEntryFacts.ofRoot inHist inBlock code, root_finished kept,
          hashedAmong_of_retained inHist (everywhere_of_keptRoot inBlock kept), rootBooks.1⟩
      exact seededFrame_callBooks separated.preApart_listed idListed frm deeper ran
  · have empty : executionDid root = .call ⟨none, root.frame.message, true, root.running.state.world,
        root.settled⟩ [] (settledWorld root) := by
      unfold executionDid; rw [ite_eq_right kept]
    rw [empty] at seen
    simp only [everywhere, List.append_nil, List.mem_singleton] at seen
    cases seen
    exact rootBooks.1

end Blanc.V4.Proof
