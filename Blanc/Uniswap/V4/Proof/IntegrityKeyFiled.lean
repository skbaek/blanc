import Blanc.Uniswap.V4.Proof.IntegrityInterface

/-! # The filed key, from the reading

By the user's decision of 2026-12-11 the reading's pool has a nonzero tick spacing (`PoolCovered`).
The tick spacing `Lp.poolKey` decodes is the field `KeyFiled` reads, so the reading itself gives
the filed key, and no induction over the past (C4) is owed. -/

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline

namespace Blanc.V4.Proof

/-- A tick spacing decoded from zero bits is zero. -/
private theorem tickSpacing_of_zero (n : Nat) (h : n = 0) :
    (TickIndex.ofInt (Blanc.CL.wrapI 24 (n : Int))).val = 0 := by
  subst h
  have z : Blanc.CL.InI 24 0 := ⟨by omega, by omega⟩
  show Blanc.CL.wrapI 24 (Blanc.CL.wrapI 24 ((0 : Nat) : Int)) = 0
  rw [Int.natCast_zero, Blanc.CL.wrapI_of_inI (by omega) z, Blanc.CL.wrapI_of_inI (by omega) z]

/-- The slot after a hashed slot, with the hash held abstract: rewriting under `keccakN` of a
concrete-length preimage lets the kernel try to evaluate the hash, which exhausts memory. -/
private theorem mod_succ_slot (k : Nat) : ((k + 0) % 2 ^ 256 + 1) % 2 ^ 256 = (k + 1) % 2 ^ 256 := by
  rw [Nat.add_zero, Nat.mod_add_mod]

/-- A position whose pool key decodes with a nonzero tick spacing has its key filed. -/
theorem keyFiled_of_poolKey {w : World} {t : U256} {K : PoolKey} (pool : Lp.poolKey w t = K)
    (spacing : K.tickSpacing.val ≠ 0) : KeyFiled w t := by
  intro h0
  apply spacing
  rw [← pool]
  have slot : (hashSlot (Posm.poolKeyPre w t) 0 + 1) % 2 ^ 256 = filedSlot w t 1 := mod_succ_slot _
  have h1 : bits (sload Posm.addr w ((hashSlot (Posm.poolKeyPre w t) 0 + 1) % 2 ^ 256)) 184 24 = 0 := by
    rw [slot]
    exact h0
  exact tickSpacing_of_zero _ h1

/-- **The position read at the end of block `readAt` has its key filed there.** -/
theorem keyFiled_of_read {hist : History} {freshAt posmFreshAt readAt : Nat} {held : Holding}
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held) (inHist : readAt < hist.runs.length) :
    KeyFiled (stateWorld hist.runs[readAt].post.state) held.t := by
  obtain ⟨-, ⟨_, heldAs⟩, -, covered⟩ := read
  have pool := heldAs.2.2.1
  have spacing : held.pool.tickSpacing.val ≠ 0 := covered.2.2
  exact keyFiled_of_poolKey pool spacing

end Blanc.V4.Proof
