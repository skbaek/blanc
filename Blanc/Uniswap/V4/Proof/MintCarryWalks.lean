import Blanc.Uniswap.V4.Proof.MintCarryHist
import Blanc.Uniswap.V4.Proof.RequestOwnerKept
import Blanc.Uniswap.V4.Proof.IntegrityRequestPosition
import Blanc.Uniswap.V4.Proof.TransferOwnerNonzero

/-!
# The mint carry's walks, and obligation (e)

Goal `blanc-uniswap-line-v1`, brief `v4-mac-mintcarry3-20261212`. The named walks the mint carry
takes (`MintCarryWalks`), and obligation (e) of `MintCarryObligations` proved from them
(`mint_posmNext`).

**(e)**: a plain step of an examined frame of the position manager entered by neither a shell nor
`unlockCallback` keeps `MintInv' t p read`. The manager's words are kept, so `p`'s liquidity is; while
it is nonzero, the record's id bits are `read`'s (`MintInv'`), so the hash premise for `read`'s
words covers the key filed under them, and the entry spares the record
(`posm_sparesRecord_off_requests`): the position the record names is kept. The owner word is kept
by every row but the transfers' (`*_sparesOwner`), and a transfer stores a nonzero owner (W-T).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **`RequestPositionCall` with the owner nonzero at the locker's check**: every manager liquidity
call of an action frame has its same-round check; an approved call names the position filed at that
check, where the token has an owner (solmate's `ownerOf`, `NOT_MINTED`); a mint has the
`ALREADY_MINTED` check. The mint branch is `RequestPositionCall`'s. -/
def RequestPositionCallOwned (F x : Frame.Run.Node) (s : Spawn) : Prop :=
  ∀ t : U256, s.child.message.context.recipient = manager →
    calldataSelector s.child.message.context.calldata = selModifyLiquidity →
    calldataWord s.child.message.context.calldata 8 = t.toNat →
    CheckedBefore F x (fun w => LockerPasses F t w ∧ Lp.owner w t ≠ 0 ∧
        SpawnNamesPosition s (Lp.position w t)) ∨
      CheckedBefore F x (Unminted t)

/-- **G2, `guardOwnerNonzero`, in the form the mint carry consumes**: `requestPositionWalk`'s
signature with the strengthened conclusion `RequestPositionCallOwned` (master decision 2026-12-12).
`[antecedent]`: not proved here; WSL is proving it in its own file, and its theorem discharges this
once it lands. -/
def GuardOwnerNonzero : Prop :=
  ∀ {F : Frame.Run.Node},
    (entrySelector F = selModifyLiquiditiesWithoutUnlock ∨ entrySelector F = selCallbackEntry) →
    PosmFrame F → AllStaticProtectedKept F → FrameSized F → BurnRequestPositionSpec F →
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → RequestPositionCallOwned F x s

/-- **The walks the mint carry takes as named hypotheses.** -/
structure MintCarryWalks : Prop where
  /-- G2: the locker's check of an increase or decrease finds the token owned. -/
  guardOwnerNonzero : GuardOwnerNonzero

/-- `RequestPositionCallOwned` weakens to `RequestPositionCall`. -/
theorem RequestPositionCallOwned.toCall {F x : Frame.Run.Node} {s : Spawn}
    (h : RequestPositionCallOwned F x s) : RequestPositionCall F x s := by
  intro t r sel w
  rcases h t r sel w with ⟨y, up, quiet, pass, -, names⟩ | un
  · exact .inl ⟨y, up, quiet, pass, names⟩
  · exact .inr un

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

/-- **(e): a plain step of an examined frame of the position manager, entered by neither a shell
nor the callback, keeps `MintInv' t p read`**, in a block after `max freshAt posmFreshAt`. -/
theorem mint_posmNext {hist : History} {freshAt posmFreshAt readAt : Nat}
    {read : World} {t : U256} {p : Pos} (ctx : MintCtx hist freshAt posmFreshAt readAt read t p)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1))
    {F : Frame.Run.Node} {i : Nat} (c : NextAt F i) (frm : MintFrm (blockDid blk) F)
    (recipient : F.start.context.recipient = Posm.addr) (callback : entrySelector F ≠ selCallbackEntry)
    (upTo : SpineUpTo (MintInv' t p read) F i) : MintInv' t p read c.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have at_ : (Frame.Run.spine F.run)[i]? = some node := c.onSpine
  have onSpine : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? at_
  have inv : MintInv' t p read c.r.state.world := upTo i (Nat.le_refl i) node at_
  have ctxF : c.r.context = F.start.context := spine_context F.run node onSpine
  have frame := frm.scope.posmFrame recipient
  have notRow := frm.notRequest recipient callback
  have apart := posmApart_of_block (List.mem_of_mem_drop member) F frm.scope.listed frame _ ctx.apart.2
  have SR := posm_sparesRecord_off_requests F notRow frame read t _ apart
  have mgr : ∀ k, sload manager c.state.world k = sload manager c.r.state.world k :=
    c.sload_other (frm.scope.managerCoded onSpine) (by rw [ctxF, recipient]; exact CarryFrm.manager_ne_posm.symm)
  have liq : positionLiquidity c.state.world p = positionLiquidity c.r.state.world p := by
    unfold positionLiquidity
    rw [mgr]
  by_cases zero : positionLiquidity c.r.state.world p = 0
  · have zero' : positionLiquidity c.state.world p = 0 := liq.trans zero
    exact ⟨fun nonzero => absurd zero' nonzero, fun nonzero => absurd zero' nonzero⟩
  obtain ⟨owner, position⟩ := inv.1 zero
  have info := inv.2 zero
  have infoEq : Posm.info c.state.world t / 2 ^ 8 = Posm.info c.r.state.world t / 2 ^ 8 := by
    show sload Posm.addr c.state.world (tokenSlot t Posm.infoBase) / 2 ^ 8 =
      sload Posm.addr c.r.state.world (tokenSlot t Posm.infoBase) / 2 ^ 8
    rcases PosmFrame.next_word frame frm.scope.posmCodedStart c (k := tokenSlot t Posm.infoBase)
        (Nat.mod_lt _ (by decide)) with same | ⟨st, val⟩
    · rw [same]
    · rw [val, SR.1 _ st]
      rfl
  have idBits : bits (Posm.info c.r.state.world t) 56 200 = bits (Posm.info read t) 56 200 :=
    bits_idBits_eq info
  have filedEq : ∀ j < 3, sload Posm.addr c.state.world (filedSlot c.r.state.world t j) =
      sload Posm.addr c.r.state.world (filedSlot c.r.state.world t j) := by
    intro j lt
    have slotEq : filedSlot c.r.state.world t j = filedSlot read t j := by
      unfold filedSlot Posm.poolKeyPre
      rw [idBits]
    rw [slotEq]
    rcases PosmFrame.next_word frame frm.scope.posmCodedStart c (k := filedSlot read t j)
        (Nat.mod_lt _ (by decide)) with same | ⟨st, -⟩
    · exact same
    · exact absurd st (SR.2 _ j lt)
  have posEq : Lp.position c.state.world t = Lp.position c.r.state.world t :=
    Lp.position_eq_of_recordKept ⟨infoEq, filedEq⟩
  have ownerNe : Lp.owner c.state.world t ≠ 0 := by
    show wordAddr (sload Posm.addr c.state.world (tokenSlot t Posm.ownerOfBase)) ≠ 0
    rcases PosmFrame.next_word frame frm.scope.posmCodedStart c (k := tokenSlot t Posm.ownerOfBase)
        (Nat.mod_lt _ (by decide)) with same | ⟨st, val⟩
    · rw [same]
      exact owner
    · rw [val]
      exact posm_ownerStore_nonzero frame notRow apart _ st
  exact ⟨fun _ => ⟨ownerNe, posEq.trans position⟩, fun _ => infoEq.trans info⟩

/-- **The obligations of the mint carry, from the walks and (a)**: (e) is `mint_posmNext`. The walks
are not used yet: G2 enters with (a). -/
theorem mintCarryObligations_of_walks (_walks : MintCarryWalks)
    (request : ∀ (hist : History) (freshAt posmFreshAt readAt : Nat) (read : World) (t : U256) (p : Pos),
      MintCtx hist freshAt posmFreshAt readAt read t p →
      ∀ blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1), ∀ made inside after,
      Item.call made inside after ∈ everywhere (blockDid blk) → ShellCall made.message.context →
      succeeded made.result = true → MintInv' t p read made.start → MintInv' t p read after) :
    MintCarryObligations where
  request := request
  posmNext := by
    intro hist freshAt posmFreshAt readAt read t p ctx blk member F i c frm recipient callback upTo
    exact mint_posmNext ctx member c frm recipient callback upTo

end Blanc.V4.Proof
