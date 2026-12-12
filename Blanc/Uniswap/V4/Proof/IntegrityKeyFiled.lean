import Blanc.Chain.SlotOffset
import Blanc.Uniswap.V4.Proof.IntegrityInterface
import Blanc.Uniswap.V4.Proof.ZeroSpacingNoLiquidity

/-! # The filed key, from the reading

The reading's pool has a nonzero tick spacing: the position holds liquidity at the reading, and from
the fresh manager on no position under a pool of tick spacing zero does
(`noLiquidityAtZeroSpacing`, by the user's decision of 2026-12-12 a proof, not a premise). The tick
spacing `Lp.poolKey` decodes is the field `KeyFiled` reads, so the reading itself gives the filed
key, and no induction over the past (C4) is owed. -/

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

namespace Blanc.V4.Proof

/-- The word after a hashed slot, with the preimage held abstract (rewriting under `keccakN` of a
concrete-length preimage lets the kernel try to evaluate the hash). -/
theorem hashSlot_zero_succ (pre : Bytes) : (hashSlot pre 0 + 1) % 2 ^ 256 = hashSlot pre 1 :=
  hashSlot_add pre 1

/-- A tick spacing decoded from zero bits is zero. -/
theorem tickSpacing_ofBits_zero {n : Nat} (h : n = 0) :
    (TickIndex.ofInt (Blanc.CL.wrapI 24 (n : Int))).val = 0 := by
  subst h
  have z : Blanc.CL.InI 24 0 := ⟨by omega, by omega⟩
  show Blanc.CL.wrapI 24 (Blanc.CL.wrapI 24 ((0 : Nat) : Int)) = 0
  rw [Int.natCast_zero, Blanc.CL.wrapI_of_inI (by omega) z, Blanc.CL.wrapI_of_inI (by omega) z]

/-- A position whose pool key decodes with a nonzero tick spacing has its key filed. -/
theorem keyFiled_of_poolKey {w : World} {t : U256} {K : PoolKey} (pool : Lp.poolKey w t = K)
    (spacing : K.tickSpacing.val ≠ 0) : KeyFiled w t := by
  intro h0
  apply spacing
  rw [← pool]
  have slot : (hashSlot (Posm.poolKeyPre w t) 0 + 1) % 2 ^ 256 = filedSlot w t 1 := hashSlot_zero_succ _
  have h1 : bits (sload Posm.addr w ((hashSlot (Posm.poolKeyPre w t) 0 + 1) % 2 ^ 256)) 184 24 = 0 := by
    rw [slot]
    exact h0
  exact tickSpacing_ofBits_zero h1

/-- **The manager's hash premise for a position covers its reads**: `ManagerSlotsApart` over any
run gives `NoSlotCollision` over the preimages of the words that hold the position
(`Pos.readPre`), as `noSlotCollision_of_positionSlotsApart` does for the empty run. -/
theorem noSlotCollision_of_managerSlotsApart {hist : History} {w : World} {t : U256} {run : List Item}
    (apart : ManagerSlotsApart hist w t run) :
    NoSlotCollision hist (Lp.position w t).readPre.toFinset := by
  unfold ManagerSlotsApart ManagerSlotsApartState managerPositionWords AccountSlotsApart at apart
  unfold NoSlotCollision
  refine slotsApart_mono apart fun x hx => ?_
  rw [List.mem_append, List.mem_append] at hx
  rcases hx with (hist' | read) | const
  · exact List.mem_append_left _ (List.mem_append_left _ (by rw [← managerHashed_eq]; exact hist'))
  · refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ ?_))
    rw [Finset.mem_toList]
    exact Finset.mem_union_left _
      (readPre_mem_listedPre (List.mem_toFinset.mp (Finset.mem_toList.mp read)))
  · exact List.mem_append_right _ (List.mem_append_right _ const)

/-- **The pool of a position read at a block's end has a nonzero tick spacing.** The position holds
liquidity there, and under the manager's forks, from the block it is fresh in on, a position under a
pool of tick spacing zero holds none (`noLiquidityAtZeroSpacing`), given the manager's hash premise
for the position as read. -/
theorem spacing_ne_zero_of_read {hist : History} {freshAt posmFreshAt readAt : Nat} {held : Holding}
    (forks : UnderManagerForks hist) (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (inHist : readAt < hist.runs.length) {run : List Item}
    (apart : ManagerSlotsApart hist (stateWorld hist.runs[readAt].post.state) held.t run) :
    held.pool.tickSpacing.val ≠ 0 := by
  obtain ⟨placed, ⟨_, heldAs⟩, holds, -⟩ := read
  intro zero
  have key : (Lp.position (stateWorld hist.runs[readAt].post.state) held.t).key.tickSpacing.val = 0 := by
    change (Lp.poolKey (stateWorld hist.runs[readAt].post.state) held.t).tickSpacing.val = 0
    rw [heldAs.2.2.1]
    exact zero
  have none := (noLiquidityAtZeroSpacing forks placed _ key (noSlotCollision_of_managerSlotsApart apart)
    readAt inHist placed.2.1).2
  have liquidity : Lp.liquidity (stateWorld hist.runs[readAt].post.state) held.t = held.liquidity :=
    heldAs.2.2.2.1
  unfold Lp.liquidity at liquidity
  omega

/-- **The position read at the end of block `readAt` has its key filed there.** -/
theorem keyFiled_of_read {hist : History} {freshAt posmFreshAt readAt : Nat} {held : Holding}
    (forks : UnderManagerForks hist) (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (inHist : readAt < hist.runs.length) {run : List Item}
    (apart : ManagerSlotsApart hist (stateWorld hist.runs[readAt].post.state) held.t run) :
    KeyFiled (stateWorld hist.runs[readAt].post.state) held.t :=
  keyFiled_of_poolKey read.2.1.2.2.2.1 (spacing_ne_zero_of_read forks read inHist apart)

end Blanc.V4.Proof
