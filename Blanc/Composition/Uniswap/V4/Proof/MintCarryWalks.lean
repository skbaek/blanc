import Blanc.Composition.Uniswap.V4.Proof.MintCarryHist
import Blanc.Composition.Uniswap.V4.Proof.RequestOwnerKept
import Blanc.Composition.Uniswap.V4.Proof.IntegrityRequestPosition
import Blanc.Composition.Uniswap.V4.Proof.TransferOwnerNonzero
import Blanc.Composition.Uniswap.V4.Proof.ZeroSpacingNested

/-!
# The mint carry's walks, and obligation (e)

Goal `blanc-uniswap-line-v1`, brief `v4-mac-mintcarry3-20261212`. The named walks the mint carry
takes (`MintCarryWalks`), and obligation (e) of `MintCarryObligations` proved from them
(`mint_posmNext`).

**(e)**: a plain step of an examined frame of the position manager entered by neither a shell nor
`unlockCallback` keeps `MintInv hist t p`. The manager's words are kept, so `p`'s liquidity is. `read`'s
id bits are `p`'s pool id's (`MintCtx.idBits`), so the hash premise for `read`'s words covers the
key filed under them, and the entry spares the record (`posm_sparesRecord_off_requests`): the record
above its flag byte and the key filed under `p`'s id prefix are kept, so both cases of `MintInv`
are. The owner word is kept
by every row but the transfers' (`*_sparesOwner`), and a transfer stores a nonzero owner (W-T).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- A later start keeps the fact. -/
theorem NestedZeroSpacing.mono {hist : History} {a b : Nat} (h : NestedZeroSpacing hist a)
    (le : a ≤ b) : NestedZeroSpacing hist b := by
  intro blk member
  obtain ⟨j, hj, later, rfl⟩ := exists_getElem_of_mem_drop member
  exact h _ (getElem_mem_drop hj (by omega))

/-- **The burn's manager call removes all of the burned record's liquidity before it returns**
(W-B remainder, manager-side form agreed with WSL 2026-12-12; WSL proves it as
`Blanc.V4.Proof.burnRemovesAll` in `HistoricalBurnMoves`): in every block from `start` on, inside a
kept request shell `R` of the position manager sent by a nonzero sender, every kept call `c` that
the position manager sends to the manager selecting `modifyLiquidity`, with the manager's code
installed where it is made, no slot collision on the position it names, and asking to remove
exactly the liquidity that position holds where the call is made, leaves the position empty where
it returns. The premises after `R` are those of `shell_untouched_liquidityCall`, which keeps hooks
off the position. The consumer is route Y (`InWindow.ran`): the burn's call (`BurnCallAt`) carries
the delta, so this fact closes the burn window. The former owner-zero premise (G1) is dropped: the
delta replaces it. -/
def BurnRemovesAll (hist : History) (start : Nat) : Prop :=
  ∀ blk ∈ hist.runs.drop (start + 1),
  PosmCodeRunsIn (blockDid blk) → ManagerCallsBackToUnlocker (blockDid blk) →
  ∀ {R : Frame.Run.Node}, ScopeFrame (blockDid blk) R → R.start.context.recipient = Posm.addr →
    entrySelector R ∈ shellSelectors → senderOf R ≠ 0 →
  ∀ {F : Frame.Run.Node} {i : Nat} (c : RanAt F i), ScopeFrame (blockDid blk) F →
    c.item ∈ everywhere (did R.run) → succeeded c.made.result = true →
    c.f.message.context.recipient = manager → c.f.message.context.caller = Posm.addr →
    calldataSelector c.f.message.context.calldata = selModifyLiquidity →
    (nodeWorldN c.node).state.getCode manager = managerCode →
    NoSlotCollision hist (positionNamed c.made).readPre.toFinset →
    Blanc.CL.wrapI 256 (calldataWord c.made.message.context.calldata 7) =
      -(positionLiquidity (nodeWorldN c.node) (positionNamed c.made) : Int) →
    positionLiquidity c.state.world (positionNamed c.made) = 0

/-- A later start keeps the fact. -/
theorem BurnRemovesAll.mono {hist : History} {a b : Nat} (h : BurnRemovesAll hist a)
    (le : a ≤ b) : BurnRemovesAll hist b := by
  intro blk member
  obtain ⟨j, hj, later, rfl⟩ := exists_getElem_of_mem_drop member
  exact h _ (getElem_mem_drop hj (by omega))

/-- **No call from index `i` up to `k`** of frame `A`'s spine: every node at an index in `[i, k)`
spawns nothing. -/
def NoSpawnFromTo (A : Frame.Run.Node) (i k : Nat) : Prop :=
  ∀ m, i ≤ m → m < k → ∀ x, (Frame.Run.spine A.run)[m]? = some x → nodeSpawn x = none

/-- **Only static calls from index `i` up to `k`** of frame `A`'s spine. -/
def StaticFromTo (A : Frame.Run.Node) (i k : Nat) : Prop :=
  ∀ m, i ≤ m → m < k → ∀ x s, (Frame.Run.spine A.run)[m]? = some x → nodeSpawn x = some s →
    s.child.message.context.isStatic = true

/-- **Stores only to the words `Slot` admits from index `i` up to `k`**, and no call. -/
def OnlyStoresFromTo (A : Frame.Run.Node) (Slot : Frame.Run.Node → Prop) (i k : Nat) : Prop :=
  NoSpawnFromTo A i k ∧ ∀ m, i ≤ m → m < k → ∀ x, (Frame.Run.spine A.run)[m]? = some x →
    Blanc.Lift.IsSStoreNode x → Slot x

/-- **A balance word store**: its key is the balance word of an account the frame hashed. -/
def BalanceStore (A x : Frame.Run.Node) : Prop :=
  ∃ k : U256, k.toBytes ++ (3 : U256).toBytes ∈ Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk.hashed A ∧
    Blanc.Lift.SStoreKey x = Blanc.Lift.keccakTwoWords k 3

/-- **The burn's call at index `k`** of frame `A`'s spine, for token `t` and position `p`: a call
(not static, and running the manager's code) to the manager's `modifyLiquidity` with salt `t`,
naming `p`, kept, asking to remove exactly the liquidity `p` holds where it is made (the delta;
WSL's `HistoricalBurnDelta.burnLiquidityAsked`; replaces the owner-zero clause G1, 2026-12-12). -/
def BurnCallAt (A : Frame.Run.Node) (t : U256) (p : Pos) (k : Nat) : Prop :=
  ∃ y s, (Frame.Run.spine A.run)[k]? = some y ∧ nodeSpawn y = some s ∧ s.atEntry = false ∧
    s.child.message.context.isStatic = false ∧ s.child.message.context.recipient = manager ∧
    calldataSelector s.child.message.context.calldata = selModifyLiquidity ∧
    calldataWord s.child.message.context.calldata 8 = t.toNat ∧ SpawnNamesPosition s p ∧
    succeeded s.result = true ∧
    Blanc.CL.wrapI 256 (calldataWord s.child.message.context.calldata 7) =
      -(positionLiquidity (nodeWorldN y) p : Int)

/-- **The burn's record clear at index `i`** of frame `A`'s spine: a store to token `t`'s record
word, where the record's position holds no liquidity, or after which the next state-changing call
is the burn's call naming that position (`BurnCallAt`), with only static calls between. -/
def RecordClearAt (A : Frame.Run.Node) (t : U256) (i : Nat) (x : Frame.Run.Node) : Prop :=
  StoreTo A x (tokenSlot t Posm.infoBase) ∧
    (Lp.liquidity (nodeWorldN x) t = 0 ∨
      ∃ k, i < k ∧ StaticFromTo A i k ∧ BurnCallAt A t (Lp.position (nodeWorldN x) t) k)

/-- **The order of an action frame's stores to a token's owner and record words** (master
decisions (b), G1, G2; Mac-proved, `Proof/MintCarryBurnOrder.lean`), in a frame `A` that finishes,
by index on its spine. A store at index `i` to token `t`'s owner or record word is one of:

* **the mint's**: after a node at index `i' ≤ i` where `t` has no owner (`ALREADY_MINTED`), with
  only stores to balance words and `t`'s owner word, and no call, between;
* **the burn's record clear** (`RecordClearAt`);
* **the burn's owner clear**: after the burn's record clear at an index `i₁ < i`, with only stores
  to balance words and `t`'s approval word, and no call, between.

Under the hash premise for any reference world `ref` and account `a` (as `FilingOrder`; master
decision 2026-12-12, discharged from `ActHyps.preRead`). The consumer is route Y's induction over an
action frame: the record clear opens the burn window (`BurnCallAt` is the window's end), the owner
clear lies inside it, and the mint's stores keep the invariant's second case from its check. -/
def BurnStoreOrder (A : Frame.Run.Node) (t : U256) : Prop :=
  Frame.rawFinished A.exit = true →
  ∀ (ref : World) (a : Address), PosmPreApart (ownHashes A ++ watchedPre ref t a) →
  ∀ i x, (Frame.Run.spine A.run)[i]? = some x →
    (StoreTo A x (tokenSlot t Posm.ownerOfBase) ∨ StoreTo A x (tokenSlot t Posm.infoBase)) →
    (∃ i' g, i' ≤ i ∧ (Frame.Run.spine A.run)[i']? = some g ∧ Unminted t (nodeWorldN g) ∧
        OnlyStoresFromTo A (fun y => BalanceStore A y ∨ StoreTo A y (tokenSlot t Posm.ownerOfBase)) i' i) ∨
      RecordClearAt A t i x ∨
      (StoreTo A x (tokenSlot t Posm.ownerOfBase) ∧
        ∃ i₁ x₁, i₁ < i ∧ (Frame.Run.spine A.run)[i₁]? = some x₁ ∧ RecordClearAt A t i₁ x₁ ∧
          OnlyStoresFromTo A (fun y => BalanceStore A y ∨ StoreTo A y (tokenSlot t Posm.approvedBase))
            (i₁ + 1) i)

/-- **A pool-key filing is one unit** (master decision G3; Mac-proved,
`Proof/MintCarryBurnOrder.lean`): in a frame `A` that finishes, under the hash premise for a
reference world `ref`, a store at index `i` to one of the three words filed under `ref`'s record
of `t` follows a node at index `i' ≤ i` where the filed tick spacing reads zero (`Unfiled`), with
only stores to those three words, and no call, between. The consumer is route Y's store step: the
filing is carried as a unit from its check. -/
def FilingOrder (A : Frame.Run.Node) (t : U256) : Prop :=
  Frame.rawFinished A.exit = true →
  ∀ (ref : World) (a : Address), PosmPreApart (ownHashes A ++ watchedPre ref t a) →
  ∀ i x j, (Frame.Run.spine A.run)[i]? = some x → j < 3 → StoreTo A x (filedSlot ref t j) →
    ∃ i' g, i' ≤ i ∧ (Frame.Run.spine A.run)[i']? = some g ∧ Unfiled ref t (nodeWorldN g) ∧
      OnlyStoresFromTo A (fun y => ∃ j' < 3, StoreTo A y (filedSlot ref t j')) i' i

/-- **The record at a manager liquidity call of an action frame** (Mac-named clause, brief
`v4-mac-mintcarry12-20261212`; consumer form for route Y's `liqCross`): in a frame `A` that
finishes, every call it makes to the manager's `modifyLiquidity` with salt `t`, read where the call
is made (node `y`), either asks to remove exactly the liquidity of the position it names (the burn;
`HistoricalBurnDelta.burnLiquidityAsked`), or finds `t` owned, the record's filed key's preimage
hashed by `A`, and the record naming the position the call names or another key filed for good under
that position's id prefix (`FiledOther`). Increases and decreases read the record at their approval
check, with no store to the token's words before the call; a mint stores its owner and record and
files or reads the key (hashing its slot) before the call.

Why the call's own world: `RequestPositionHashedCall` gives the record at the approval check, but
the clauses on stores (`BurnStoreOrder`, `FilingOrder`) do not place that check after the action's
last store to the token's owner and record words, so they do not carry the record from the check to
the call. -/
def CallRecordAt (A : Frame.Run.Node) (t : U256) : Prop :=
  Frame.rawFinished A.exit = true →
  ∀ y ∈ Frame.Run.spine A.run, ∀ s, nodeSpawn y = some s →
    s.child.message.context.recipient = manager →
    calldataSelector s.child.message.context.calldata = selModifyLiquidity →
    calldataWord s.child.message.context.calldata 8 = t.toNat →
    ∀ made : Call, made.message = s.child.message →
      (Lp.owner (nodeWorldN y) t ≠ 0 ∧ Posm.poolKeyPre (nodeWorldN y) t ∈ ownHashes A ∧
        (Lp.position (nodeWorldN y) t = positionNamed made ∨
          FiledOther (positionNamed made) (nodeWorldN y))) ∨
      Blanc.CL.wrapI 256 (calldataWord s.child.message.context.calldata 7) =
        -(positionLiquidity (nodeWorldN y) (positionNamed made) : Int)

/-- **The walks the mint carry takes as named hypotheses.** W-B (`burnRemovesAll`) and the hashed
request walk (`requestPositionHashed`) are proved (WSL, `HistoricalBurnMoves`,
`IntegrityRequestPosition`) and used directly. -/
structure MintCarryWalks : Prop where
  /-- Every action frame, for any action list, orders its stores to a token's owner and record
  words as `BurnStoreOrder` says (named, master decision (b); the burn walk's prover gives it,
  `Proof/MintCarryBurnOrder.lean`, with the premises `callRecord` takes for the burn's liquidity
  read: the position manager's code, the manager's code on the spine, the manager no precompile). -/
  burnStoreOrder : ∀ {F : Frame.Run.Node},
    (entrySelector F = selModifyLiquiditiesWithoutUnlock ∨ entrySelector F = selCallbackEntry) →
    PosmFrame F → AllStaticProtectedKept F → FrameSized F →
    (F.start.state.world.state.get Posm.addr).code.size ≠ 0 →
    (∀ g ∈ Frame.Run.spine F.run, g.start.state.world.state.getCode manager = managerCode) →
    ¬ F.start.context.block.rules.isPrecompile manager → ∀ t : U256, BurnStoreOrder F t
  /-- Every action frame files a pool key as one unit (`FilingOrder`; named, master decision G3;
  WSL proves it). -/
  filingOrder : ∀ {F : Frame.Run.Node},
    (entrySelector F = selModifyLiquiditiesWithoutUnlock ∨ entrySelector F = selCallbackEntry) →
    PosmFrame F → AllStaticProtectedKept F → FrameSized F → ∀ t : U256, FilingOrder F t
  /-- Every action frame, for any action list, gives the record at its manager liquidity calls as
  `CallRecordAt` says (named 2026-12-12, part 12; WSL proves it, `Proof/MintCarryCallRecord.lean`,
  from the frame's own hashes kept apart, the manager's code on its spine, and the manager no
  precompile; restated in that form 2026-12-12, part 13). -/
  callRecord : ∀ {F : Frame.Run.Node},
    (entrySelector F = selModifyLiquiditiesWithoutUnlock ∨ entrySelector F = selCallbackEntry) →
    PosmFrame F → FrameSized F → (F.start.state.world.state.get Posm.addr).code.size ≠ 0 →
    PosmPreApart (ownHashes F) →
    (∀ g ∈ Frame.Run.spine F.run, g.start.state.world.state.getCode manager = managerCode) →
    ¬ F.start.context.block.rules.isPrecompile manager → ∀ t : U256, CallRecordAt F t

/-- **Off the request rows, every store to a token's owner word stores a nonzero address**: rows
B2a, B2b, B2d, B2h and B2g store nothing there, and the transfers store a nonzero owner (W-T,
`transferOwnerNonzero`). -/
theorem posm_ownerStore_nonzero {F : Frame.Run.Node} (frame : PosmFrame F)
    (notRequest : entrySelector F ∉ rowB2ef) {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) :
    ∀ w, StoreTo F w (tokenSlot t Posm.ownerOfBase) → wordAddr (storedWord w) ≠ 0 := by
  intro w st
  by_cases hc : entrySelector F ∈ rowB2c
  · exact transferOwnerNonzero F hc frame ref t a apart w st
  exfalso
  by_cases ha : entrySelector F ∈ rowB2a
  · exact approval_entries_sparesOwner F ha frame ref t a apart w st
  by_cases hb : entrySelector F ∈ rowB2b
  · exact permit_entries_sparesOwner F hb frame ref t a apart w st
  by_cases hd : entrySelector F ∈ rowB2d
  · exact subscribe_entries_sparesOwner F hd frame ref t a apart w st
  by_cases hh : entrySelector F ∈ rowB2h
  · exact multicall_sparesOwner F hh frame ref t a apart w st
  exact other_entry_sparesOwner F ⟨ha, hb, hc, hd, notRequest, hh⟩ frame ref t a apart w st

/-- **An examined frame of the position manager not entered with the callback is off the request
rows.** -/
theorem MintFrm.notRequest {L : List Item} {F : Frame.Run.Node} (frm : MintFrm L F)
    (recipient : F.start.context.recipient = Posm.addr) (callback : entrySelector F ≠ selCallbackEntry) :
    entrySelector F ∉ rowB2ef := by
  simp only [rowB2ef, List.mem_cons, List.not_mem_nil, or_false]
  rintro (sel | sel | sel)
  · exact frm.notShell ⟨recipient, show entrySelector F ∈ shellSelectors by
      rw [sel]; exact List.mem_cons_self⟩
  · exact frm.notShell ⟨recipient, show entrySelector F ∈ shellSelectors by
      rw [sel]; exact List.mem_cons_of_mem _ List.mem_cons_self⟩
  · exact callback sel

/-! ## A reference world carrying a record's id bits -/

/-- `w` with the position manager's word `k` set to `v`. -/
def withPosmWord (w : World) (k : Nat) (v : U256) : World :=
  let acct : Account := w.state.get Posm.addr
  { w with state := w.state.setPresent Posm.addr ({ acct with storage := acct.storage.set k.toU256 v }) }

theorem sload_withPosmWord_self (w : World) (k : Nat) (v : U256) :
    sload Posm.addr (withPosmWord w k v) k = v.toNat := by
  unfold sload withPosmWord
  simp only [State.get_setPresent_self, Storage.get_set_self]

theorem sload_withPosmWord_ne {w : World} {k k' : Nat} (v : U256) (ne : k.toU256 ≠ k'.toU256) :
    sload Posm.addr (withPosmWord w k v) k' = sload Posm.addr w k' := by
  unfold sload withPosmWord
  simp only [State.get_setPresent_self, Storage.get_set_ne _ ne]

/-- **The reference world for a record**: `read` with token `t`'s record word taken from `w`. Its
owner word is `read`'s and its record word `w`'s, so its watched preimages are `read`'s but the
filed key's, which is `w`'s. -/
def recordRef (read w : World) (t : U256) : World :=
  withPosmWord read (tokenSlot t Posm.infoBase)
    ((w.state.get Posm.addr).storage.get (tokenSlot t Posm.infoBase).toU256)

theorem recordRef_info (read w : World) (t : U256) : Posm.info (recordRef read w t) t = Posm.info w t :=
  sload_withPosmWord_self _ _ _

theorem poolKeyPre_recordRef (read w : World) (t : U256) :
    Posm.poolKeyPre (recordRef read w t) t = Posm.poolKeyPre w t := by
  unfold Posm.poolKeyPre
  rw [recordRef_info]

/-- **The record and owner words of a token are apart**, under the position manager's hash
premise for any list holding the watched words. -/
theorem infoSlot_ne_ownerSlot {P : List Bytes} {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (P ++ watchedPre ref t a)) :
    (tokenSlot t Posm.infoBase).toU256 ≠ (tokenSlot t Posm.ownerOfBase).toU256 := by
  intro h
  have lt : ∀ b, tokenSlot t b < 2 ^ 256 := fun _ => Nat.mod_lt _ (by decide)
  have e : tokenSlot t Posm.infoBase = tokenSlot t Posm.ownerOfBase := by
    have := congrArg U256.toNat h
    rwa [U256.toNat_toU256_of_lt (lt _), U256.toNat_toU256_of_lt (lt _)] at this
  have memI : Posm.tokenPre t Posm.infoBase ∈ P ++ watchedPre ref t a := by
    simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]
  have memO : Posm.tokenPre t Posm.ownerOfBase ∈ P ++ watchedPre ref t a := by
    simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or, or_true]
  have zero : (0 : Nat) ∈ slotOffsets := List.mem_append_left _ (List.mem_range.mpr (by decide))
  have same := (apart.1 _ memI _ memO 0 zero 0 zero e).1
  unfold Posm.tokenPre mapPre at same
  exact absurd (List.append_cancel_left same) (by decide +kernel)

theorem recordRef_owner {P : List Bytes} {read w : World} {t : U256} {a : Address}
    (apart : PosmPreApart (P ++ watchedPre read t a)) :
    Lp.owner (recordRef read w t) t = Lp.owner read t := by
  show wordAddr (sload Posm.addr (recordRef read w t) (tokenSlot t Posm.ownerOfBase)) =
    wordAddr (sload Posm.addr read (tokenSlot t Posm.ownerOfBase))
  unfold recordRef
  rw [sload_withPosmWord_ne _ (infoSlot_ne_ownerSlot apart)]

/-- **The position manager's hash premise for a reference world** whose owner is the reading's and
whose filed key's preimage the position manager hashed in the history. -/
theorem posmSlotsApart_of_ref {hist : History} {read ref : World} {t : U256} {a : Address}
    (apart : PosmSlotsApart hist read t a []) (owner : Lp.owner ref t = Lp.owner read t)
    (hashed : Posm.poolKeyPre ref t ∈ posmHashed hist) : PosmSlotsApart hist ref t a [] := by
  unfold PosmSlotsApart PosmSlotsApartState AccountSlotsApart at *
  refine ⟨fun x hx y hy ne => apart.1 x (sub x hx) y (sub y hy) ne, fun x hx => apart.2 x (sub x hx)⟩
where
  sub : ∀ x ∈ (hist.runs.flatMap fun r => hashedBy Posm.addr (blockDid r)) ++ hashedBy Posm.addr [] ++
      (Posm.listedPre ref t a ++ [asciiBytes "LockedBy"]),
      x ∈ (hist.runs.flatMap fun r => hashedBy Posm.addr (blockDid r)) ++ hashedBy Posm.addr [] ++
      (Posm.listedPre read t a ++ [asciiBytes "LockedBy"]) := by
    intro x hx
    rcases List.mem_append.mp hx with hl | hw
    · exact List.mem_append_left _ hl
    · by_cases e : x = Posm.poolKeyPre ref t
      · rw [e]
        exact List.mem_append_left _ (List.mem_append_left _ hashed)
      · refine List.mem_append_right _ ?_
        unfold Posm.listedPre Posm.tokenPreimages at hw ⊢
        rw [owner] at hw
        simp only [List.cons_append, List.mem_cons] at hw ⊢
        rcases hw with h | h | h | h | h | h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact .inr (.inr (.inr (.inl h)))
        · exact .inr (.inr (.inr (.inr (.inl h))))
        · exact .inr (.inr (.inr (.inr (.inr (.inl h)))))
        · exact absurd h e
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))

/-- **The invariant's cases without its liquidity condition** in world `w`: `t` has an owner, its
record names `p`, and its filed key's preimage is among what the position manager hashed; or another
key is filed for good under `p`'s id prefix. It reads only the position manager's words. -/
def MintNamed (hist : History) (t : U256) (p : Pos) (w : World) : Prop :=
  (Lp.owner w t ≠ 0 ∧ Lp.position w t = p ∧ Posm.poolKeyPre w t ∈ posmHashed hist) ∨ FiledOther p w

/-- **(e)'s first case without the liquidity condition**: a plain step of an examined frame of the
position manager, entered by neither a shell nor the callback, in a block after
`max freshAt posmFreshAt`, keeps an owner of `t`, a record naming `p`, and its filed key's preimage
among what the position manager hashed. The entry spares the record
(`posm_sparesRecord_off_requests`); the reference world is the reading's with the step's record word
(`recordRef`): its owner is the reading's and its filed key's preimage is hashed, so the hash premise
covers it (`posmSlotsApart_of_ref`), and the record and the filed words under its id prefix are kept,
with the same preimage. The owner word is kept by every row but the transfers' (`*_sparesOwner`), and
a transfer stores a nonzero owner (W-T). -/
theorem mintFirst3_posmNext {hist : History} {freshAt posmFreshAt readAt : Nat}
    {read : World} {t : U256} {p : Pos} (ctx : MintCtx hist freshAt posmFreshAt readAt read t p)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1))
    {F : Frame.Run.Node} {i : Nat} (c : NextAt F i) (frm : MintFrm (blockDid blk) F)
    (recipient : F.start.context.recipient = Posm.addr) (callback : entrySelector F ≠ selCallbackEntry)
    (named : Lp.owner c.r.state.world t ≠ 0 ∧ Lp.position c.r.state.world t = p ∧
      Posm.poolKeyPre c.r.state.world t ∈ posmHashed hist) :
    Lp.owner c.state.world t ≠ 0 ∧ Lp.position c.state.world t = p ∧
      Posm.poolKeyPre c.state.world t ∈ posmHashed hist := by
  obtain ⟨owner, position, hashedPre⟩ := named
  have frame := frm.scope.posmFrame recipient
  have notRow := frm.notRequest recipient callback
  have apart := posmApart_of_block (List.mem_of_mem_drop member) F frm.scope.listed frame _ ctx.apart.2
  have SR := posm_sparesRecord_off_requests F notRow frame read t _ apart
  -- the reference world: the reading's owner, the record word where the step starts
  have apartRef := posmApart_of_block (List.mem_of_mem_drop member) F frm.scope.listed frame _
    (posmSlotsApart_of_ref ctx.apart.2 (recordRef_owner (w := c.r.state.world) apart)
      (by rw [poolKeyPre_recordRef]; exact hashedPre))
  have SRr := posm_sparesRecord_off_requests F notRow frame _ t _ apartRef
  have infoEq : Posm.info c.state.world t / 2 ^ 8 = Posm.info c.r.state.world t / 2 ^ 8 := by
    show sload Posm.addr c.state.world (tokenSlot t Posm.infoBase) / 2 ^ 8 =
      sload Posm.addr c.r.state.world (tokenSlot t Posm.infoBase) / 2 ^ 8
    rcases PosmFrame.next_word frame frm.scope.posmCodedStart c (k := tokenSlot t Posm.infoBase)
        (Nat.mod_lt _ (by decide)) with same | ⟨st, val⟩
    · rw [same]
    · rw [val, SR.1 _ st]
      rfl
  have slotEq : ∀ j, filedSlot (recordRef read c.r.state.world t) t j = filedSlot c.r.state.world t j := by
    intro j
    unfold filedSlot
    rw [poolKeyPre_recordRef]
  have filedR : ∀ j < 3, sload Posm.addr c.state.world (filedSlot c.r.state.world t j) =
      sload Posm.addr c.r.state.world (filedSlot c.r.state.world t j) := by
    intro j lt
    rw [← slotEq]
    rcases PosmFrame.next_word frame frm.scope.posmCodedStart c
        (k := filedSlot (recordRef read c.r.state.world t) t j) (Nat.mod_lt _ (by decide)) with same | ⟨st, -⟩
    · exact same
    · exact absurd st (SRr.2 _ j lt)
  have posEq : Lp.position c.state.world t = Lp.position c.r.state.world t :=
    Lp.position_eq_of_recordKept ⟨infoEq, filedR⟩
  have preEq : Posm.poolKeyPre c.state.world t = Posm.poolKeyPre c.r.state.world t := by
    unfold Posm.poolKeyPre
    rw [bits_idBits_eq infoEq]
  have ownerNe : Lp.owner c.state.world t ≠ 0 := by
    show wordAddr (sload Posm.addr c.state.world (tokenSlot t Posm.ownerOfBase)) ≠ 0
    rcases PosmFrame.next_word frame frm.scope.posmCodedStart c (k := tokenSlot t Posm.ownerOfBase)
        (Nat.mod_lt _ (by decide)) with same | ⟨st, val⟩
    · rw [same]
      exact owner
    · rw [val]
      exact posm_ownerStore_nonzero frame notRow apart _ st
  refine ⟨ownerNe, posEq.trans position, ?_⟩
  rw [preEq]
  exact hashedPre

/-- **(e)'s second case**: such a step keeps another key filed for good under `p`'s id prefix. `read`'s
id bits are `p`'s pool id's (`MintCtx.idBits`), and the entry spares the words filed under them. -/
theorem filedOther_posmNext {hist : History} {freshAt posmFreshAt readAt : Nat}
    {read : World} {t : U256} {p : Pos} (ctx : MintCtx hist freshAt posmFreshAt readAt read t p)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1))
    {F : Frame.Run.Node} {i : Nat} (c : NextAt F i) (frm : MintFrm (blockDid blk) F)
    (recipient : F.start.context.recipient = Posm.addr) (callback : entrySelector F ≠ selCallbackEntry)
    (other : FiledOther p c.r.state.world) : FiledOther p c.state.world := by
  have frame := frm.scope.posmFrame recipient
  have notRow := frm.notRequest recipient callback
  have apart := posmApart_of_block (List.mem_of_mem_drop member) F frm.scope.listed frame _ ctx.apart.2
  have SR := posm_sparesRecord_off_requests F notRow frame read t _ apart
  have filedEq : ∀ j < 3, sload Posm.addr c.state.world (filedSlot read t j) =
      sload Posm.addr c.r.state.world (filedSlot read t j) := by
    intro j lt
    rcases PosmFrame.next_word frame frm.scope.posmCodedStart c (k := filedSlot read t j)
        (Nat.mod_lt _ (by decide)) with same | ⟨st, -⟩
    · exact same
    · exact absurd st (SR.2 _ j lt)
  have filedJ : filedUnder c.state.world (bits p.key.id 56 200) =
      filedUnder c.r.state.world (bits p.key.id 56 200) := by
    apply filedUnder_eq_of_slots
    intro j lt
    have e := filedEq j lt
    unfold filedSlot Posm.poolKeyPre at e
    rwa [ctx.idBits] at e
  unfold FiledOther
  rw [filedJ]
  exact other

/-- **(e): a plain step of an examined frame of the position manager, entered by neither a shell
nor the callback, keeps `MintInv hist t p`**, in a block after `max freshAt posmFreshAt`: the
manager's words are kept, so `p`'s liquidity is, and both cases are kept (`mintFirst3_posmNext`,
`filedOther_posmNext`). -/
theorem mint_posmNext {hist : History} {freshAt posmFreshAt readAt : Nat}
    {read : World} {t : U256} {p : Pos} (ctx : MintCtx hist freshAt posmFreshAt readAt read t p)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1))
    {F : Frame.Run.Node} {i : Nat} (c : NextAt F i) (frm : MintFrm (blockDid blk) F)
    (recipient : F.start.context.recipient = Posm.addr) (callback : entrySelector F ≠ selCallbackEntry)
    (upTo : SpineUpTo (MintInv hist t p) F i) : MintInv hist t p c.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have at_ : (Frame.Run.spine F.run)[i]? = some node := c.onSpine
  have onSpine : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? at_
  have inv : MintInv hist t p c.r.state.world := upTo i (Nat.le_refl i) node at_
  have ctxF : c.r.context = F.start.context := spine_context F.run node onSpine
  have mgr : ∀ k, sload manager c.state.world k = sload manager c.r.state.world k :=
    c.sload_other (frm.scope.managerCoded onSpine) (by rw [ctxF, recipient]; exact CarryFrm.manager_ne_posm.symm)
  have liq : positionLiquidity c.state.world p = positionLiquidity c.r.state.world p := by
    unfold positionLiquidity
    rw [mgr]
  intro nonzero
  rw [liq] at nonzero
  rcases inv nonzero with ⟨owner, position, hashedPre, spacing⟩ | other
  · obtain ⟨o, pos, h⟩ := mintFirst3_posmNext ctx member c frm recipient callback ⟨owner, position, hashedPre⟩
    exact .inl ⟨o, pos, h, spacing⟩
  · exact .inr (filedOther_posmNext ctx member c frm recipient callback other)

/-- **The obligations of the mint carry, from the walks and (a)**: (e) is `mint_posmNext`. The walks
are not used yet. -/
theorem mintCarryObligations_of_walks (_walks : MintCarryWalks)
    (request : ∀ (hist : History) (freshAt posmFreshAt readAt : Nat) (read : World) (t : U256) (p : Pos),
      MintCtx hist freshAt posmFreshAt readAt read t p →
      ∀ blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1), ∀ made inside after,
      Item.call made inside after ∈ everywhere (blockDid blk) → ShellCall made.message.context →
      succeeded made.result = true → MintInv hist t p made.start → MintInv hist t p after) :
    MintCarryObligations where
  request := request
  posmNext := by
    intro hist freshAt posmFreshAt readAt read t p ctx blk member F i c frm recipient callback upTo
    exact mint_posmNext ctx member c frm recipient callback upTo

end Blanc.V4.Proof
