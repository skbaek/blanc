import Blanc.Uniswap.V4.Proof.IntegrityInterface

/-! # The filed key, from the reading

By the user's decision of 2026-12-11 the reading's pool has a nonzero tick spacing (`PoolCovered`).
The tick spacing `Lp.poolKey` decodes is the field `KeyFiled` reads, so the reading itself gives
the filed key, and no induction over the past (C4) is owed. -/

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline

namespace Blanc.V4.Proof

/-- A position whose pool key decodes with a nonzero tick spacing has its key filed. -/
theorem keyFiled_of_poolKey {w : World} {t : U256} {K : PoolKey} (pool : Lp.poolKey w t = K)
    (spacing : K.tickSpacing.val ≠ 0) : KeyFiled w t := by
  intro h0
  apply spacing
  rw [← pool]
  unfold KeyFiled spacingBits filedSlot Posm.poolKeyPre at h0
  simp only [Lp.poolKey, filedUnder, TickIndex.ofInt, hashSlot, Nat.zero_add, Nat.add_mod_mod] at h0 ⊢
  rw [h0]
  decide

/-- **The position read at the end of block `readAt` has its key filed there.** -/
theorem keyFiled_of_read {hist : History} {freshAt posmFreshAt readAt : Nat} {held : Holding}
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held) (inHist : readAt < hist.runs.length) :
    KeyFiled (stateWorld hist.runs[readAt].post.state) held.t := by
  obtain ⟨-, ⟨_, heldAs⟩, -, covered⟩ := read
  exact keyFiled_of_poolKey heldAs.2.2.1 covered.2.2

end Blanc.V4.Proof
