import Blanc.Uniswap.V4.Proof.OpsOfMem
import Blanc.Composition.Uniswap.V4.Proof.PositionNoSlotCollision
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinPayments

/-!
# The manager's side of an addition or removal: the liquidity call among the pool's moments

Internal lemmas for `v4_adds_as_asked_headline` and `v4_removes_as_asked_headline` (package WP3 of
the proof plan): the position manager's liquidity call, found among what a block after the
manager's fresh reading did, is one of its pool's moments (`liq_in_moments`). The fee statement
(`feesReported_eq_lpFeesOwed`) reads a liquidity call at such a place. The headlines' hash premise
covers what such a call's code did (`managerSeeds_of_positionSlotsApart`): what the manager hashed
in it is among what it hashed in the history (`hashedAmong_of_retained`), and the history's
hashes, the position's words and the constants are kept apart
(`noSlotCollision_of_positionSlotsApart`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **An operation on the pool, done in a block after block `freshAt`, is one of the pool's moments
from the end of block `freshAt`**: a call item found anywhere in what such a block did (nested calls
included), which is an operation on the pool with key `key`, sits at some place of
`momentsOnPool hist key freshAt`. -/
theorem liq_in_moments {hist : History} {key : PoolKey} {freshAt : Nat} {blk : Block.Run hist.cfg}
    (inHist : blk ∈ hist.runs.drop (freshAt + 1)) {made : Call} {inside : List Item} {after : World}
    (member : Item.call made inside after ∈ everywhere (blockDid blk)) (isOp : isOpOn key made = true) :
    ∃ place : Nat, (momentsOnPool hist key freshAt)[place]? = some (Moment.op ⟨made, inside, after⟩) := by
  have inOps : (⟨made, inside, after⟩ : PoolOp) ∈ opsIn blk key := mem_opsIn.mpr ⟨member, isOp⟩
  have inMoments : Moment.op ⟨made, inside, after⟩ ∈ momentsOnPool hist key freshAt := by
    unfold momentsOnPool
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨blk, inHist, List.mem_append_left _ (List.mem_map_of_mem inOps)⟩)
  obtain ⟨place, atPlace⟩ := List.mem_iff_getElem?.mp inMoments
  exact ⟨place, atPlace⟩

/-- The call's hashes and the position's manager keys are covered even when the caller
has already cleared its own token record. -/
theorem managerSeeds_of_noSlotCollision {hist : History} {blk : Block.Run hist.cfg}
    (inHist : blk ∈ hist.runs) {made : Call} {inside : List Item} {after : World}
    (member : Item.call made inside after ∈ everywhere (blockDid blk)) {p : Pos}
    (apart : NoSlotCollision hist p.readPre.toFinset) :
    HashedAmong (managerHashed hist) inside ∧
      PreApart (managerHashed hist ++ p.readPre ++ constantPres) ∧ p.key.idPre ∈ p.readPre :=
  ⟨hashedAmong_of_retained inHist fun _ seen => mem_everywhere_nested seen _ member,
    apart.preApart_listed, List.mem_cons_self⟩

/-- **The headlines' hash premise covers a call made in a block of the history**: for a call item
found anywhere in what a block of the history did, what the manager hashed in what its code did is
among what it hashed in the history; and `PositionSlotsApart` for position `t` of world `w` keeps
the history's hashes, the words of that position (`Pos.readPre`, which lists its pool's id first)
and the manager's constants apart. These are the seeds (`S₀ := managerHashed hist`,
`listed := (Lp.position w t).readPre`) the manager's frame lemmas take. -/
theorem managerSeeds_of_positionSlotsApart {hist : History} {blk : Block.Run hist.cfg}
    (inHist : blk ∈ hist.runs) {made : Call} {inside : List Item} {after : World}
    (member : Item.call made inside after ∈ everywhere (blockDid blk)) {w : World} {t : U256} {a : Address}
    (apart : PositionSlotsApart hist w t a) :
    HashedAmong (managerHashed hist) inside ∧
      PreApart (managerHashed hist ++ (Lp.position w t).readPre ++ constantPres) ∧
      (Lp.position w t).key.idPre ∈ (Lp.position w t).readPre :=
  managerSeeds_of_noSlotCollision inHist member (noSlotCollision_of_positionSlotsApart apart)

end Blanc.V4.Proof
