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

**Over `run`.** The general forms take the hash premise's `run` (what was hashed beyond the
history): `KeptAtIn`, `IntegrityInvIn` and `StrangerIn`; `KeptAt`, `IntegrityInv` and `Stranger` are
their `[]` instances, and `KeptAt.toKeptAtIn` weakens `KeptAt` to any `run` (the landing's start in
the span carry).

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

/-- **`KeptAt` with the hash premise over `run`**: as `KeptAt`, but the accounts whose operator
word is kept apart are those apart from what the position manager hashed in the history *and in
`run`* (`PosmSlotsApart hist read t account run`). `KeptAt` is its `[]` instance
(`keptAt_iff_keptAtIn_nil`, by `Iff.rfl`). The span's carry takes it with `run` the block so far
and what the transaction tried: a frame there hashes preimages that are in no history block. -/
def KeptAtIn (hist : History) (run : List Item) (read : World) (t : U256) (w : World) : Prop :=
  SamePosition t read w ∧ RecordKept read t w ∧
    ∀ account, PosmSlotsApart hist read t account run →
      Lp.ApprovedOrOwner w account t → Lp.ApprovedOrOwner read account t

/-- `KeptAt` is `KeptAtIn` with nothing hashed beyond the history. -/
theorem keptAt_iff_keptAtIn_nil (hist : History) (read : World) (t : U256) (w : World) :
    KeptAt hist read t w ↔ KeptAtIn hist [] read t w :=
  Iff.rfl

/-- The position manager's hash premise over `run` gives it with nothing hashed beyond the
history. -/
theorem PosmSlotsApart.nil {hist : History} {w : World} {t : U256} {a : Address} {run : List Item}
    (apart : PosmSlotsApart hist w t a run) : PosmSlotsApart hist w t a [] :=
  AccountSlotsApart.nil apart

/-- **The weakening at the landing's start**: `KeptAt` (the hash premise over the history alone)
gives `KeptAtIn` over any `run`, since an account apart over `run` is apart over `[]`
(`PosmSlotsApart.nil`). -/
theorem KeptAt.toKeptAtIn {hist : History} {read : World} {t : U256} {w : World}
    (kept : KeptAt hist read t w) (run : List Item) : KeptAtIn hist run read t w :=
  ⟨kept.1, kept.2.1, fun account apart mayAct => kept.2.2 account (PosmSlotsApart.nil apart) mayAct⟩

/-- **The carry's invariant, over `run`**: `KeptAtIn` and `FiledKept`. -/
def IntegrityInvIn (hist : History) (run : List Item) (read : World) (t : U256) (w : World) :
    Prop :=
  KeptAtIn hist run read t w ∧ FiledKept read t w

/-- **The carry's invariant**: `KeptAt` and `FiledKept` (`IntegrityInvIn` over `[]`). -/
abbrev IntegrityInv (hist : History) (read : World) (t : U256) (w : World) : Prop :=
  IntegrityInvIn hist [] read t w

/-- The reading keeps the position, over any `run`. -/
theorem keptAtIn_read (hist : History) (run : List Item) (read : World) (t : U256) :
    KeptAtIn hist run read t read :=
  (keptAt_read hist read t).toKeptAtIn run

/-- The reading satisfies the invariant, over any `run`. -/
theorem integrityInvIn_read (hist : History) (run : List Item) (read : World) (t : U256) :
    IntegrityInvIn hist run read t read :=
  ⟨keptAtIn_read hist run read t, fun _ _ => rfl⟩

/-- The reading satisfies the invariant. -/
theorem integrityInv_read (hist : History) (read : World) (t : U256) :
    IntegrityInv hist read t read :=
  integrityInvIn_read hist [] read t

/-- `KeptAtIn` gives `FiledKept`: it is `RecordKept`'s second part. -/
theorem KeptAtIn.filedKept {hist : History} {run : List Item} {read : World} {t : U256} {w : World}
    (kept : KeptAtIn hist run read t w) : FiledKept read t w :=
  kept.2.1.2

/-- `KeptAt` gives `FiledKept`: it is `RecordKept`'s second part. -/
theorem KeptAt.filedKept {hist : History} {read : World} {t : U256} {w : World}
    (kept : KeptAt hist read t w) : FiledKept read t w :=
  kept.2.1.2

/-- The invariant over `run` is `KeptAtIn`. -/
theorem integrityInvIn_iff_keptAtIn (hist : History) (run : List Item) (read : World) (t : U256)
    (w : World) : IntegrityInvIn hist run read t w ↔ KeptAtIn hist run read t w :=
  ⟨And.left, fun kept => ⟨kept, kept.filedKept⟩⟩

/-- The invariant is `KeptAt`. -/
theorem integrityInv_iff_keptAt (hist : History) (read : World) (t : U256) (w : World) :
    IntegrityInv hist read t w ↔ KeptAt hist read t w :=
  integrityInvIn_iff_keptAtIn hist [] read t w

/-- **The invariant over `[]` gives it over any `run`** (`KeptAt.toKeptAtIn`). -/
theorem IntegrityInv.toIn {hist : History} {read : World} {t : U256} {w : World}
    (inv : IntegrityInv hist read t w) (run : List Item) : IntegrityInvIn hist run read t w :=
  ⟨KeptAt.toKeptAtIn inv.1 run, inv.2⟩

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

/-- **`keptAtIn_of_storage_eq`**: `KeptAtIn` reads only the two contracts' storage. -/
theorem keptAtIn_of_storage_eq {hist : History} {run : List Item} {read : World} {t : U256}
    {w w' : World} (same : SameBooks w w') (kept : KeptAtIn hist run read t w) :
    KeptAtIn hist run read t w' := by
  obtain ⟨position, ⟨record, filed⟩, closed⟩ := kept
  have record' : Posm.info w' t / 2 ^ 8 = Posm.info read t / 2 ^ 8 := by
    rw [same.info]
    exact record
  refine ⟨same.samePosition position, ⟨record', fun j lt => ?_⟩,
    fun account apart mayAct => closed account apart ((same.approvedOrOwner account t).mp mayAct)⟩
  rw [same.1]
  exact filed j lt

/-- **`keptAt_of_storage_eq`**: `KeptAt` reads only the two contracts' storage. -/
theorem keptAt_of_storage_eq {hist : History} {read : World} {t : U256} {w w' : World}
    (same : SameBooks w w') (kept : KeptAt hist read t w) : KeptAt hist read t w' :=
  keptAtIn_of_storage_eq (run := []) same kept

/-- The invariant over `run` reads only the two contracts' storage. -/
theorem IntegrityInvIn.of_sameBooks {hist : History} {run : List Item} {read : World} {t : U256}
    {w w' : World} (same : SameBooks w w') (inv : IntegrityInvIn hist run read t w) :
    IntegrityInvIn hist run read t w' :=
  ⟨keptAtIn_of_storage_eq same inv.1, fun j lt => (same.1 _).trans (inv.2 j lt)⟩

/-- The invariant reads only the two contracts' storage. -/
theorem IntegrityInv.of_sameBooks {hist : History} {read : World} {t : U256} {w w' : World}
    (same : SameBooks w w') (inv : IntegrityInv hist read t w) : IntegrityInv hist read t w' :=
  IntegrityInvIn.of_sameBooks same inv

/-- **The invariant over `run` reads only words**, so the carry's `rollback` rule holds of it
(`RanAt.rollback_of_words`). -/
theorem integrityInvIn_readsWords (hist : History) (run : List Item) (read : World) (t : U256) :
    ReadsWords (IntegrityInvIn hist run read t) :=
  fun _ _ _ accounts inv => inv.of_sameBooks (.of_storage (accounts _) (accounts _))

/-- **The invariant reads only words**, so the carry's `rollback` rule holds of it
(`RanAt.rollback_of_words`). -/
theorem integrityInv_readsWords (hist : History) (read : World) (t : U256) :
    ReadsWords (IntegrityInv hist read t) :=
  integrityInvIn_readsWords hist [] read t

/-! ## What the invariant refutes -/

/-- **A stranger to position `t` at the reading, over `run`**: not the zero address, its operator
word kept apart (`PosmSlotsApart` over `run`: nothing hashed beyond the history and `run`), and
unable to act on `t` at the reading. The sender of an examined frame of the position manager is one
(`NoCallFromZero`, `CallersSlotsApartIn` and the frame not being jumped); so is the holder of the
lock it runs under. -/
def StrangerIn (hist : History) (run : List Item) (read : World) (t : U256) (x : Address) : Prop :=
  x ≠ 0 ∧ PosmSlotsApart hist read t x run ∧ ¬ Lp.ApprovedOrOwner read x t

/-- **A stranger to position `t` at the reading**: `StrangerIn` with nothing hashed beyond the
history. -/
abbrev Stranger (hist : History) (read : World) (t : U256) (x : Address) : Prop :=
  StrangerIn hist [] read t x

section
variable {hist : History} {run : List Item} {read : World} {t : U256} {w : World}

/-- Where the invariant holds, the owner is the reading's. -/
theorem IntegrityInvIn.owner_eq (inv : IntegrityInvIn hist run read t w) :
    Lp.owner w t = Lp.owner read t :=
  inv.1.1.1

/-- Where the invariant holds, a position that existed at the reading has an owner: the minting
check (`Unminted`) fails. -/
theorem IntegrityInvIn.not_unminted (inv : IntegrityInvIn hist run read t w)
    (exists_ : Lp.owner read t ≠ 0) : ¬ Unminted t w := by
  unfold Unminted
  rw [inv.owner_eq]
  exact exists_

/-- Where the invariant holds, a stranger cannot act on the position. -/
theorem IntegrityInvIn.stranger_cannot (inv : IntegrityInvIn hist run read t w) {x : Address}
    (stranger : StrangerIn hist run read t x) : ¬ Lp.ApprovedOrOwner w x t :=
  fun mayAct => stranger.2.2 (inv.1.2.2 x stranger.2.1 mayAct)

/-- **Where the invariant holds, the position manager's own check fails for a stranger**, for a
position that existed at the reading. -/
theorem IntegrityInvIn.not_passes (inv : IntegrityInvIn hist run read t w)
    (exists_ : Lp.owner read t ≠ 0) {x : Address} (stranger : StrangerIn hist run read t x) :
    ¬ Passes w x t := by
  intro passes
  apply inv.stranger_cannot stranger
  refine (approvedOrOwner_iff_passes w x t).mpr ⟨?_, stranger.1, passes⟩
  rw [inv.owner_eq]
  exact exists_

/-- Where the invariant holds and the key was filed at the reading, the filed tick spacing does not
read zero: the check before a filing (`Unfiled`) fails. -/
theorem IntegrityInvIn.not_unfiled (inv : IntegrityInvIn hist run read t w)
    (filed : KeyFiled read t) : ¬ Unfiled read t w := by
  unfold Unfiled spacingBits
  rw [inv.2 1 (by decide)]
  exact filed

/-- The owner at the reading is no stranger, over any `run`: it may act. -/
theorem owner_not_strangerIn (exists_ : Lp.owner read t ≠ 0) :
    ¬ StrangerIn hist run read t (Lp.owner read t) :=
  fun stranger => stranger.2.2 ⟨exists_, exists_, .inl rfl⟩

/-- Where the invariant holds, the owner is the reading's. -/
theorem IntegrityInv.owner_eq (inv : IntegrityInv hist read t w) :
    Lp.owner w t = Lp.owner read t :=
  IntegrityInvIn.owner_eq inv

/-- Where the invariant holds, a position that existed at the reading has an owner: the minting
check (`Unminted`) fails. -/
theorem IntegrityInv.not_unminted (inv : IntegrityInv hist read t w)
    (exists_ : Lp.owner read t ≠ 0) : ¬ Unminted t w :=
  IntegrityInvIn.not_unminted inv exists_

/-- Where the invariant holds, a stranger cannot act on the position. -/
theorem IntegrityInv.stranger_cannot (inv : IntegrityInv hist read t w) {x : Address}
    (stranger : Stranger hist read t x) : ¬ Lp.ApprovedOrOwner w x t :=
  IntegrityInvIn.stranger_cannot inv stranger

/-- **Where the invariant holds, the position manager's own check fails for a stranger**, for a
position that existed at the reading. -/
theorem IntegrityInv.not_passes (inv : IntegrityInv hist read t w)
    (exists_ : Lp.owner read t ≠ 0) {x : Address} (stranger : Stranger hist read t x) :
    ¬ Passes w x t :=
  IntegrityInvIn.not_passes inv exists_ stranger

/-- Where the invariant holds and the key was filed at the reading, the filed tick spacing does not
read zero: the check before a filing (`Unfiled`) fails. -/
theorem IntegrityInv.not_unfiled (inv : IntegrityInv hist read t w)
    (filed : KeyFiled read t) : ¬ Unfiled read t w :=
  IntegrityInvIn.not_unfiled inv filed

/-- The owner at the reading is no stranger: it may act. -/
theorem owner_not_stranger (exists_ : Lp.owner read t ≠ 0) :
    ¬ Stranger hist read t (Lp.owner read t) :=
  owner_not_strangerIn exists_

end

end Blanc.V4.Proof
