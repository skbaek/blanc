import Blanc.Chain.SpineCarry
import Blanc.Uniswap.V4.Proof.IntegrityInterface

/-!
# The integrity carry's invariant (C2, unit U0)

Goal `blanc-uniswap-line-v1`, C2 unit U0. The invariant the block carry takes along every spine
node of a frame it examines (`Blanc.Chain.CallView.SpineCarry`, with `Inv := IntegrityInv`):

* `KeptAt hist read t w` (`Proof/IntegrityInterface.lean`): position `t` is the same as at the
  reading, its record and its filed key are word for word as at the reading, and nobody whose
  operator word is kept apart may act on it who could not at the reading; and
* `FiledKept read t w` (the design's `G`): the three words of the pool key filed under the
  reading's id bits are unchanged. It is `RecordKept`'s second part, kept as its own conjunct so
  that the invariant does not move if `RecordKept` is amended (design finding F1).

The invariant reads only the storage of the position manager and of the manager
(`IntegrityInv.of_sameBooks`), so it reads only words (`integrityInv_readsWords`), which is what the
carry's `rollback` rule asks (`RanAt.rollback_of_words`).

`Stranger` is the party a step of an examined frame belongs to: not the zero address, its operator
word kept apart, and unable to act on the position at the reading. Where the invariant holds, the
position manager's own check fails for a stranger (`IntegrityInv.not_passes`); this is how the Posm
per-step rule (U3) refutes the sender's and the locker's checks.

**Not here: "a key filed under id bits `p` hashes to `p`."** The I0 revision asks the carry to keep
this invariant so that `RecordOfHashedKey` keeps `RecordKept`'s id bits across a jumped call. It
cannot be kept from the interface's clauses: `PosmFrameStores.filed` says only that a filed word is
stored after the filed tick spacing reads zero, not what is stored, and the hash premises watch the
filed words of the reading's id bits only. See the U0/U3 worker report (2026-12-11).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## The invariant -/

/-- **The design's `G`**: the three words of the pool key filed under the reading's id bits are as
at the reading. -/
def FiledKept (read : World) (t : U256) (w : World) : Prop :=
  ∀ j < 3, sload Posm.addr w (filedSlot read t j) = sload Posm.addr read (filedSlot read t j)

/-- **The carry's invariant**: `KeptAt` and `FiledKept`. -/
def IntegrityInv (hist : History) (read : World) (t : U256) (w : World) : Prop :=
  KeptAt hist read t w ∧ FiledKept read t w

/-- The reading satisfies the invariant. -/
theorem integrityInv_read (hist : History) (read : World) (t : U256) :
    IntegrityInv hist read t read :=
  ⟨keptAt_read hist read t, fun _ _ => rfl⟩

/-- `KeptAt` gives `FiledKept`: it is `RecordKept`'s second part. -/
theorem KeptAt.filedKept {hist : History} {read : World} {t : U256} {w : World}
    (kept : KeptAt hist read t w) : FiledKept read t w :=
  kept.2.1.2

/-- The invariant is `KeptAt`. -/
theorem integrityInv_iff_keptAt (hist : History) (read : World) (t : U256) (w : World) :
    IntegrityInv hist read t w ↔ KeptAt hist read t w :=
  ⟨And.left, fun kept => ⟨kept, kept.filedKept⟩⟩

/-! ## It reads only the two contracts' storage -/

/-- **Two worlds with the same books**: the position manager's and the manager's storage agree,
word for word. -/
def SameBooks (w w' : World) : Prop :=
  (∀ k, sload Posm.addr w' k = sload Posm.addr w k) ∧ ∀ k, sload manager w' k = sload manager w k

theorem SameBooks.of_storage {w w' : World}
    (posm : (w'.state.get Posm.addr).storage = (w.state.get Posm.addr).storage)
    (mgr : (w'.state.get manager).storage = (w.state.get manager).storage) : SameBooks w w' :=
  ⟨fun k => by unfold sload; rw [posm], fun k => by unfold sload; rw [mgr]⟩

theorem SameBooks.info {w w' : World} (same : SameBooks w w') (t : U256) :
    Posm.info w' t = Posm.info w t := by
  unfold Posm.info
  exact same.1 _

theorem SameBooks.owner {w w' : World} (same : SameBooks w w') (t : U256) :
    Lp.owner w' t = Lp.owner w t := by
  unfold Lp.owner
  rw [same.1]

theorem SameBooks.approved {w w' : World} (same : SameBooks w w') (t : U256) :
    Lp.approved w' t = Lp.approved w t := by
  unfold Lp.approved
  rw [same.1]

theorem SameBooks.subscriber {w w' : World} (same : SameBooks w w') (t : U256) :
    Lp.subscriber w' t = Lp.subscriber w t := by
  unfold Lp.subscriber
  rw [same.1]

theorem SameBooks.isOperator {w w' : World} (same : SameBooks w w') (h a : Address) :
    Lp.IsOperator w' h a ↔ Lp.IsOperator w h a := by
  unfold Lp.IsOperator
  rw [same.1]

theorem SameBooks.filedUnder {w w' : World} (same : SameBooks w w') (p : Nat) :
    Blanc.V4.filedUnder w' p = Blanc.V4.filedUnder w p := by
  unfold Blanc.V4.filedUnder
  simp only [same.1]

theorem SameBooks.position {w w' : World} (same : SameBooks w w') (t : U256) :
    Lp.position w' t = Lp.position w t := by
  unfold Lp.position Lp.poolKey
  rw [same.info, same.filedUnder]

theorem SameBooks.liquidity {w w' : World} (same : SameBooks w w') (t : U256) :
    Lp.liquidity w' t = Lp.liquidity w t := by
  unfold Lp.liquidity positionLiquidity
  rw [same.position, same.2]

theorem SameBooks.positionLast {w w' : World} (same : SameBooks w w') (p : Pos) (i : Fin 2) :
    Blanc.V4.positionLast w' p i = Blanc.V4.positionLast w p i := by
  unfold Blanc.V4.positionLast
  exact same.2 _

theorem SameBooks.hasSubscriber {w w' : World} (same : SameBooks w w') (t : U256) :
    Lp.hasSubscriber w' t = Lp.hasSubscriber w t := by
  unfold Lp.hasSubscriber
  rw [same.info]

theorem SameBooks.approvedOrOwner {w w' : World} (same : SameBooks w w') (a : Address) (t : U256) :
    Lp.ApprovedOrOwner w' a t ↔ Lp.ApprovedOrOwner w a t := by
  unfold Lp.ApprovedOrOwner
  rw [same.owner, same.approved, same.isOperator]

theorem SameBooks.samePosition {w w' : World} (same : SameBooks w w') {t : U256} {read : World}
    (before : SamePosition t read w) : SamePosition t read w' := by
  obtain ⟨owner, position, liquidity, last, has, sub, info⟩ := before
  refine ⟨(same.owner t).trans owner, (same.position t).trans position,
    (same.liquidity t).trans liquidity, fun side => ?_, (same.hasSubscriber t).trans has,
    (same.subscriber t).trans sub, (congrArg (· / 2 ^ 8) (same.info t)).trans info⟩
  rw [same.position, same.positionLast]
  exact last side

/-- **`keptAt_of_storage_eq`**: `KeptAt` reads only the two contracts' storage. -/
theorem keptAt_of_storage_eq {hist : History} {read : World} {t : U256} {w w' : World}
    (same : SameBooks w w') (kept : KeptAt hist read t w) : KeptAt hist read t w' := by
  obtain ⟨position, ⟨record, filed⟩, closed⟩ := kept
  have record' : Posm.info w' t / 2 ^ 8 = Posm.info read t / 2 ^ 8 := by
    rw [same.info]
    exact record
  refine ⟨same.samePosition position, ⟨record', fun j lt => ?_⟩,
    fun account apart mayAct => closed account apart ((same.approvedOrOwner account t).mp mayAct)⟩
  rw [same.1]
  exact filed j lt

/-- The invariant reads only the two contracts' storage. -/
theorem IntegrityInv.of_sameBooks {hist : History} {read : World} {t : U256} {w w' : World}
    (same : SameBooks w w') (inv : IntegrityInv hist read t w) : IntegrityInv hist read t w' :=
  ⟨keptAt_of_storage_eq same inv.1, fun j lt => (same.1 _).trans (inv.2 j lt)⟩

/-- **The invariant reads only words**, so the carry's `rollback` rule holds of it
(`RanAt.rollback_of_words`). -/
theorem integrityInv_readsWords (hist : History) (read : World) (t : U256) :
    ReadsWords (IntegrityInv hist read t) :=
  fun _ _ _ accounts inv => inv.of_sameBooks (.of_storage (accounts _) (accounts _))

/-! ## What the invariant refutes -/

/-- **A stranger to position `t` at the reading**: not the zero address, its operator word kept
apart (`PosmSlotsApart`, nothing hashed beyond the history), and unable to act on `t` at the
reading. The sender of an examined frame of the position manager is one (`NoCallFromZero`,
`CallersSlotsApartIn` and the frame not being jumped); so is the holder of the lock it runs under. -/
def Stranger (hist : History) (read : World) (t : U256) (x : Address) : Prop :=
  x ≠ 0 ∧ PosmSlotsApart hist read t x [] ∧ ¬ Lp.ApprovedOrOwner read x t

/-- Where the invariant holds, the owner is the reading's. -/
theorem IntegrityInv.owner_eq {hist : History} {read : World} {t : U256} {w : World}
    (inv : IntegrityInv hist read t w) : Lp.owner w t = Lp.owner read t :=
  inv.1.1.1

/-- Where the invariant holds, a position that existed at the reading has an owner: the minting
check (`Unminted`) fails. -/
theorem IntegrityInv.not_unminted {hist : History} {read : World} {t : U256} {w : World}
    (inv : IntegrityInv hist read t w) (exists_ : Lp.owner read t ≠ 0) : ¬ Unminted t w := by
  unfold Unminted
  rw [inv.owner_eq]
  exact exists_

/-- Where the invariant holds, a stranger cannot act on the position. -/
theorem IntegrityInv.stranger_cannot {hist : History} {read : World} {t : U256} {w : World}
    (inv : IntegrityInv hist read t w) {x : Address} (stranger : Stranger hist read t x) :
    ¬ Lp.ApprovedOrOwner w x t :=
  fun mayAct => stranger.2.2 (inv.1.2.2 x stranger.2.1 mayAct)

/-- **Where the invariant holds, the position manager's own check fails for a stranger**, for a
position that existed at the reading. -/
theorem IntegrityInv.not_passes {hist : History} {read : World} {t : U256} {w : World}
    (inv : IntegrityInv hist read t w) (exists_ : Lp.owner read t ≠ 0) {x : Address}
    (stranger : Stranger hist read t x) : ¬ Passes w x t := by
  intro passes
  apply inv.stranger_cannot stranger
  refine (approvedOrOwner_iff_passes w x t).mpr ⟨?_, stranger.1, passes⟩
  rw [inv.owner_eq]
  exact exists_

/-- Where the invariant holds and the key was filed at the reading, the filed tick spacing does not
read zero: the check before a filing (`Unfiled`) fails. -/
theorem IntegrityInv.not_unfiled {hist : History} {read : World} {t : U256} {w : World}
    (inv : IntegrityInv hist read t w) (filed : KeyFiled read t) : ¬ Unfiled read t w := by
  unfold Unfiled spacingBits
  rw [inv.2 1 (by decide)]
  exact filed

/-- The owner at the reading is no stranger: it may act. -/
theorem owner_not_stranger {hist : History} {read : World} {t : U256}
    (exists_ : Lp.owner read t ≠ 0) : ¬ Stranger hist read t (Lp.owner read t) :=
  fun stranger => stranger.2.2 ⟨exists_, exists_, .inl rfl⟩

end Blanc.V4.Proof
