import Blanc.Uniswap.V4.Proof.FeesOwedMoments
import Blanc.Uniswap.V4.Proof.SolvencyInProgress
import Blanc.Uniswap.V4.Headline.Withdrawal

/-!
# The fee chain in a block in progress

`recordedBlock_opChain` chains the operations of a recorded block of a history. A transaction about
to run is in a block that has no record yet; this file chains what that block has done so far
(`didSoFar`) from the state the history ends in, over seeds that hold what the manager hashed in
the history and in the block so far.

* `relOn_historyEnd`: the manager's code and the ghost relation `RelOn` where the history ends,
  from the manager fresh at the end of some block and `NoSlotCollision` (the pool books carried
  through the history, `poolBooks_fromFresh`).
* `didSoFar_opChain`: the `OpChain` of what a block in progress has done so far, over any seeds
  holding what the manager hashed in it, and the books carried to where its next transaction
  starts.
* `didSoFar_opChain_of_slotsApart`: the same from the hash premise the withdrawal headline states
  (`AccountSlotsApart` over the block so far and the attempted call), with `RelOn` where the
  history ends supplied by `relOn_historyEnd`.
* `didSoFar_opChain_as_read`: its instance for `ManagerSlotsApart` of a position as read, whose
  words (`Pos.readPre`) are among the seeds.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager

/-- **The hash premise reads its preimages by membership**: preimages kept apart stay apart in any
list of their members. -/
theorem SlotsApart.mono {plain : Nat} {P Q : List Bytes} (apart : SlotsApart plain P)
    (sub : ∀ x ∈ Q, x ∈ P) : SlotsApart plain Q :=
  ⟨fun x hx y hy ne => apart.1 x (sub x hx) y (sub y hy) ne, fun x hx => apart.2 x (sub x hx)⟩

/-- **The ghost relation where the history ends**: with the manager fresh at the end of block `k`
and its slots kept apart over the history and `listed`, the manager's code is in place where the
history ends and the pool books are related there. -/
theorem relOn_historyEnd {hist : History} (forks : UnderManagerForks hist) {listed : List Bytes}
    (separated : NoSlotCollision hist listed.toFinset) {k : Nat} (fresh : FreshAtBlockEnd hist k) :
    hist.now.state.getCode manager = managerCode ∧
      ∃ G, RelOn (managerHashed hist ++ listed) (stateWorld hist.now.state) G := by
  have kIn := fresh.1
  have atLast := (poolBooks_fromFresh forks separated fresh (hist.runs.length - 1) (by omega)
    (by omega)).1
  rw [isHistory_last_post hist.isHistory (by omega)] at atLast
  exact atLast

/-- **The fee chain across a block in progress, over seeds.** The block's top-level calls so far
enter as `RootEntry` says (`Lp.landing_rootsOK` proves it of every block in progress), the seeds
`S₀` hold what the manager hashed in them, `S₀`, `listed` and the manager's constants are apart,
and the manager's code is in place, with related books, where the history ends. Then what the
block has done so far chains the operations on pool `key` from there to where its next
transaction starts, and the code and the books are there too. -/
theorem didSoFar_opChain {hist : History} (landing : BlockInProgress hist)
    (rootsOK : ∀ root ∈ landing.pre.executions ++ landing.txs.executions, RootEntry root)
    {S₀ listed : List Bytes} (apart : PreApart (S₀ ++ listed ++ constantPres))
    (seeded : HashedAmong S₀ (didSoFar landing))
    (code : hist.now.state.getCode manager = managerCode)
    {G : Ghost} (books : RelOn (S₀ ++ listed) (stateWorld hist.now.state) G)
    {key : PoolKey} (idListed : key.idPre ∈ listed) :
    (landing.state.getCode manager = managerCode ∧ ∃ G', RelOn (S₀ ++ listed) landing.world G') ∧
      OpChain (S₀ ++ listed) key (stateWorld hist.now.state) landing.world
        (opsOf key (didSoFar landing)) := by
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  let B : World → Prop := fun w => ∃ G', RelOn (S₀ ++ listed) w G'
  have keepsB : ∀ {w w' : World}, StorageUnchanged manager w.state w'.state → B w → B w' :=
    fun kept ⟨G', related⟩ => ⟨G', relOn_of_storageUnchanged kept related⟩
  have roots : ∀ root ∈ landing.pre.executions ++ landing.txs.executions,
      enterWith root.frame root.frame.checkpoint = .run root.running →
        RootCodeAt root manager managerCode → B root.frame.checkpoint.world →
        B (settledWorld root) ∧ OpChain (S₀ ++ listed) key root.frame.checkpoint.world
          (settledWorld root) (opsOf key [executionDid root]) := by
    intro root member entry rootCode ⟨G', related⟩
    refine seededRoot_opChain apart (rootsOK root member) (fun kept => seeded.of_subset ?_) entry
      rootCode related idListed
    intro item seen
    change item ∈ everywhere ((landing.pre.executions ++ landing.txs.executions).map executionDid)
    rw [everywhere_roots]
    exact List.mem_flatMap.mpr ⟨root, member, mem_everywhere_executionDid kept seen⟩
  obtain ⟨⟨preCode, preBooks⟩, preChain⟩ := body_opChain (key := key) noGas B keepsB landing.preRan
    code ⟨G, books⟩ (fun root member => roots root (List.mem_append_left _ member))
  obtain ⟨⟨txsCode, txsBooks⟩, txsChain⟩ := body_opChain (key := key) noGas B keepsB
    landing.txsRan preCode preBooks (fun root member => roots root (List.mem_append_right _ member))
  refine ⟨⟨txsCode, txsBooks⟩, ?_⟩
  have chain := preChain.append txsChain
  rw [← opsOf_append, ← List.map_append] at chain
  exact chain

/-- **The fee chain across a block in progress, from the withdrawal headline's hash premise.**
The manager is fresh at the end of block `k`, and what it hashed in the history and in the block so
far with the attempted call, with the words `watched` (the manager's constants and the pool's id
among them), is kept apart (`AccountSlotsApart`, the form `ManagerSlotsApart` takes). Then, over
those seeds, the books are related where the history ends and where the block's next transaction
starts, and what the block has done so far chains the operations on pool `key` between them. -/
theorem didSoFar_opChain_of_slotsApart {hist : History} (forks : UnderManagerForks hist) {k : Nat}
    (fresh : FreshAtBlockEnd hist k) (landing : BlockInProgress hist)
    (rootsOK : ∀ root ∈ landing.pre.executions ++ landing.txs.executions, RootEntry root)
    {attempted : Item} {watched : List Bytes}
    (apart : AccountSlotsApart manager plainSlots hist (didSoFar landing ++ [attempted]) watched)
    (constants : ∀ x ∈ constantPres, x ∈ watched) {key : PoolKey} (idListed : key.idPre ∈ watched) :
    let S := managerHashed hist ++ hashedBy manager (didSoFar landing ++ [attempted]) ++ watched
    (∃ G, RelOn S (stateWorld hist.now.state) G) ∧ (∃ G', RelOn S landing.world G') ∧
      OpChain S key (stateWorld hist.now.state) landing.world (opsOf key (didSoFar landing)) := by
  intro S
  have all : SlotsApart plainSlots S := apart
  let L := hashedBy manager (didSoFar landing ++ [attempted]) ++ watched
  have separated : NoSlotCollision hist L.toFinset := by
    refine all.mono fun x member => ?_
    simp only [S, L, List.mem_append, Finset.mem_toList, List.mem_toFinset] at member ⊢
    rcases member with (inHist | inRun | inWatched) | inConst
    · exact Or.inl (Or.inl inHist)
    · exact Or.inl (Or.inr inRun)
    · exact Or.inr inWatched
    · exact Or.inr (constants x inConst)
  obtain ⟨code, G, books₀⟩ := relOn_historyEnd forks separated fresh
  have books : RelOn S (stateWorld hist.now.state) G := by
    rw [show S = managerHashed hist ++ L from List.append_assoc _ _ _]
    exact books₀
  have preApart : PreApart (S ++ constantPres) := by
    refine SlotsApart.preApart hist (all.mono fun x member => ?_)
      (fun x member => List.mem_append_right _ member)
    rcases List.mem_append.mp member with inS | inConst
    · exact inS
    · exact List.mem_append_right _ (constants x inConst)
  have seeded : HashedAmong (managerHashed hist ++ hashedBy manager (didSoFar landing ++ [attempted]))
      (didSoFar landing) := by
    refine hashedAmong_of_hashedIn fun x member => List.mem_append_right _ ?_
    obtain ⟨item, seen, hashed⟩ := List.mem_filterMap.mp member
    exact List.mem_filterMap.mpr ⟨item, mem_everywhere_append.mpr (Or.inl seen), hashed⟩
  obtain ⟨⟨-, after⟩, chain⟩ := didSoFar_opChain landing rootsOK preApart seeded code books idListed
  exact ⟨⟨G, books⟩, after, chain⟩

/-- **The fee chain across a block in progress, for a position as read.** `didSoFar_opChain_of_slotsApart`
with the hash premise `ManagerSlotsApart` of position `t` at world `w` (the form
`SlotsApartAsRead` states at the end of the block the position is read in): its seeds hold the
position's words, so the chain tracks the position, on its pool. -/
theorem didSoFar_opChain_as_read {hist : History} (forks : UnderManagerForks hist) {k : Nat}
    (fresh : FreshAtBlockEnd hist k) (landing : BlockInProgress hist)
    (rootsOK : ∀ root ∈ landing.pre.executions ++ landing.txs.executions, RootEntry root)
    {attempted : Item} {w : World} {t : U256}
    (apart : ManagerSlotsApart hist w t (didSoFar landing ++ [attempted])) :
    ∃ S : List Bytes, (∀ pre ∈ (Lp.position w t).readPre, pre ∈ S) ∧
      PreApart (S ++ constantPres) ∧
      (∃ G, RelOn S (stateWorld hist.now.state) G) ∧ (∃ G', RelOn S landing.world G') ∧
      OpChain S (Lp.poolKey w t) (stateWorld hist.now.state) landing.world
        (opsOf (Lp.poolKey w t) (didSoFar landing)) := by
  unfold ManagerSlotsApart ManagerSlotsApartState managerPositionWords at apart
  refine ⟨_, ?_, ?_, didSoFar_opChain_of_slotsApart forks fresh landing rootsOK apart
    (fun x member => List.mem_append_right _ member) ?_⟩
  · intro x member
    refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
      (Finset.mem_toList.mpr ?_)))
    refine Finset.mem_union_left _ ?_
    unfold listedPre
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_singleton_self _, List.mem_toFinset.mpr member⟩))
  · refine SlotsApart.preApart hist (SlotsApart.mono apart fun x member => ?_)
      (fun x member => List.mem_append_right _ member)
    rcases List.mem_append.mp member with inS | inConst
    · exact inS
    · exact List.mem_append_right _ (List.mem_append_right _ inConst)
  · refine List.mem_append_left _ (List.mem_append_left _ (Finset.mem_toList.mpr ?_))
    refine Finset.mem_union_left _ ?_
    unfold listedPre
    exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨_, Finset.mem_singleton_self _, List.mem_toFinset.mpr (List.mem_cons_self)⟩))

end Blanc.V4.Headline
