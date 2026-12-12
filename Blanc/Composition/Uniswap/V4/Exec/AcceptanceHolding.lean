import Blanc.Uniswap.V4.Exec.Harness
import Blanc.Composition.Uniswap.V4.Exec.WidenedRequestCheck
import Blanc.Chain.SlotOffset

/-!
# The six authenticated words for position 484266

At the end of block 26505969 the position manager supplied five storage proofs
and the pool manager supplied one. The proof file is
`application/484266-26505969/block-end-proofs.json` (SHA-256 144ad799fbca08e7b393c76b4be7ba7214f3a2b971e962932e51e0a88f68ab93).
The offline verifier checks each value against the execution state root
`0xd2e490bc82ded969d155fb8417780d1693ce4c9592f24107d995286542a14ec9`.

The first two guards match the slots derived by the Lean readers to the proved
slot keys, including the zero currency word. The last guard reads the holding
through the headline's decision procedure on those six words.
-/

namespace Blanc.V4.Witness.Acceptance.BlockEnd

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Exec Blanc.V4.Headline

private def positionManagerWords : List (Nat × Nat) :=
  [(0x90595502d0b26646241a67bd3d113775bea15b017a3d632d4db66f45ae11bc71,
    0xf156d173e3d6b29d145aa82518781b8ddad6ee90),
   (0x4ad89025a476cdb0a3737b080e8936c764afd51aed9df50ddd8c1396fbc53180,
    0x98316e8405502774a5d0a0761276b5d26505a8195c19051698fcfd40fcef8800),
   (0x8140b0c415dfc4bea0f8356da9911f2266abc06f6c835a5cd0aa6f5415211b7e,
    0x0),
   (0x8140b0c415dfc4bea0f8356da9911f2266abc06f6c835a5cd0aa6f5415211b7f,
    0x4800000a0b86991c6218b36c1d19d4a2e9eb0ce3606eb48),
   (0x8140b0c415dfc4bea0f8356da9911f2266abc06f6c835a5cd0aa6f5415211b80,
    0x22ec4ebd6b12294396e852e4c3876b253cc0)]

private def poolManagerWords : List (Nat × Nat) :=
  [(0x593d8d5003274ea1fca6378d74a5fd57c376139c915c7d6e28624d85fb71a20f,
    0x125008f530570)]

/-- The state that places the authenticated values in their named account slots. -/
def reading : State :=
  let s : State := Std.TreeMap.empty
  let s := s.insert Posm.addr { State.get s Posm.addr with storage := storageOf positionManagerWords }
  s.insert manager { State.get s manager with storage := storageOf poolManagerWords }

/-- The owner, record and filed-key slots read for the holding. -/
def positionManagerKeys : List Nat :=
  let t := WidenedRequest.held.t
  let filed := Posm.poolKeyPreAt reading t
  [hashSlot (Posm.tokenPre t Posm.ownerOfBase) 0, hashSlot (Posm.tokenPre t Posm.infoBase) 0,
   hashSlot filed 0, hashSlot filed 1, hashSlot filed 2]

/-- The pool manager slot whose low 128 bits give the holding's liquidity. -/
def liquidityKey : Nat := hashSlot (positionPre (Lp.positionAt reading WidenedRequest.held.t)) 0

#guard positionManagerKeys == positionManagerWords.map Prod.fst
#guard [liquidityKey] == poolManagerWords.map Prod.fst
#guard Withdrawal.heldAsB reading WidenedRequest.held

/-- The actual state agrees with the reading on the five position manager slots and the
liquidity slot of the pool manager. -/
structure HoldingSlotsAgree (actual : State) : Prop where
  positionManager : ∀ k ∈ positionManagerKeys,
    storageWord Posm.addr actual k = storageWord Posm.addr reading k
  poolManager : storageWord manager actual liquidityKey = storageWord manager reading liquidityKey

/-- The six authenticated slot reads suffice to transport the checked holding to the actual state. -/
theorem heldAs_of_slots {actual : State} (slots : HoldingSlotsAgree actual)
    (checked : Withdrawal.heldAsB reading WidenedRequest.held = true) :
    HeldAs actual WidenedRequest.held := by
  let t := WidenedRequest.held.t
  have info : Posm.infoAt actual t = Posm.infoAt reading t := by
    unfold Posm.infoAt
    apply slots.positionManager
    exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have preimage : Posm.poolKeyPreAt actual t = Posm.poolKeyPreAt reading t := by
    unfold Posm.poolKeyPreAt
    rw [info]
  have word (j : Nat) (bound : j < 3) :
      storageWord Posm.addr actual (hashSlot (Posm.poolKeyPreAt reading t) j) =
        storageWord Posm.addr reading (hashSlot (Posm.poolKeyPreAt reading t) j) := by
    have which : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    apply slots.positionManager
    simp only [positionManagerKeys, List.mem_cons]
    rcases which with rfl | rfl | rfl
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have pool : Lp.poolKeyAt actual t = Lp.poolKeyAt reading t := by
    simp only [Lp.poolKeyAt, preimage, hashSlot_add, word 0 (by decide), word 1 (by decide), word 2 (by decide)]
  have position : Lp.positionAt actual t = Lp.positionAt reading t := by
    unfold Lp.positionAt
    rw [pool, info]
  have owner : Lp.ownerAt actual t = Lp.ownerAt reading t := by
    unfold Lp.ownerAt
    exact congrArg wordAddr
      (slots.positionManager (hashSlot (Posm.tokenPre t Posm.ownerOfBase) 0) (List.mem_cons_self ..))
  have liquidity : Lp.liquidityAt actual t = Lp.liquidityAt reading t := by
    unfold Lp.liquidityAt positionLiquidityAt
    rw [position]
    exact congrArg (fun v : Nat => bits v 0 128) slots.poolManager
  have flag : Lp.hasSubscriberAt actual t = Lp.hasSubscriberAt reading t := by
    unfold Lp.hasSubscriberAt
    rw [info]
  obtain ⟨ownerNonzero, ownerRead, poolRead, liquidityRead, flagRead⟩ :=
    (Withdrawal.heldAsB_iff reading WidenedRequest.held).mp checked
  exact ⟨ownerNonzero, owner.trans ownerRead, pool.trans poolRead, liquidity.trans liquidityRead,
    flag.trans flagRead⟩

/-- Six matching reads at the indexed block end give the holding premise for the withdrawal. -/
theorem heldAtBlockEnd_of_slots {hist : History} {readAt : Nat} (inHist : readAt < hist.runs.length)
    (slots : HoldingSlotsAgree hist.runs[readAt].post.state)
    (checked : Withdrawal.heldAsB reading WidenedRequest.held = true) :
    HeldAtBlockEnd hist readAt WidenedRequest.held :=
  ⟨inHist, heldAs_of_slots slots checked⟩

end Blanc.V4.Witness.Acceptance.BlockEnd
