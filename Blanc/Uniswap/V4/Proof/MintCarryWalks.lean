import Blanc.Uniswap.V4.Proof.MintCarryHist
import Blanc.Uniswap.V4.Proof.RequestOwnerKept
import Blanc.Uniswap.V4.Proof.IntegrityRequestPosition
import Blanc.Uniswap.V4.Proof.TransferOwnerNonzero
import Blanc.Uniswap.V4.Proof.ZeroSpacingNoLiquidity

/-!
# The mint carry's walks, and obligation (e)

Goal `blanc-uniswap-line-v1`, brief `v4-mac-mintcarry3-20261212`. The named walks the mint carry
takes (`MintCarryWalks`), and obligation (e) of `MintCarryObligations` proved from them
(`mint_posmNext`).

**(e)**: a plain step of an examined frame of the position manager entered by neither a shell nor
`unlockCallback` keeps `MintInv t p`. The manager's words are kept, so `p`'s liquidity is. `read`'s
id bits are `p`'s pool id's (`MintCtx.idBits`), so the hash premise for `read`'s words covers the
key filed under them, and the entry spares the record (`posm_sparesRecord_off_requests`): the record
above its flag byte and the key filed under `p`'s id prefix are kept, so both cases of `MintInv`
are. The owner word is kept
by every row but the transfers' (`*_sparesOwner`), and a transfer stores a nonzero owner (W-T).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **No liquidity under a pool of tick spacing zero, where a nested liquidity call returns**
(brief `v4-mac-mintcarry6-20261212`; named, to be proved from the manager's side): in every block
from `start` on, inside every kept request shell of the position manager, at the world where each
kept call to the manager selecting `modifyLiquidity` returns, every position whose pool has tick
spacing zero and whose reads the manager's hash premise covers holds no liquidity. The consumer is
obligation (a) of the mint carry, with `start = max freshAt posmFreshAt`. It is the in-request
counterpart of `NoLiquidityAtZeroSpacing` (block ends). The call's sender is not restricted. -/
def NestedZeroSpacing (hist : History) (start : Nat) : Prop :=
  ∀ blk ∈ hist.runs.drop (start + 1), ∀ (made : Call) (inside : List Item) (after : World),
    Item.call made inside after ∈ everywhere (blockDid blk) → ShellCall made.message.context →
    succeeded made.result = true →
    ∀ (m : Call) (mInside : List Item) (mAfter : World), Item.call m mInside mAfter ∈ everywhere inside →
    succeeded m.result = true → m.message.context.recipient = manager →
    calldataSelector m.message.context.calldata = selModifyLiquidity →
    ∀ p : Pos, p.key.tickSpacing.val = 0 → NoSlotCollision hist p.readPre.toFinset →
      positionLiquidity mAfter p = 0

/-- A later start keeps the fact. -/
theorem NestedZeroSpacing.mono {hist : History} {a b : Nat} (h : NestedZeroSpacing hist a)
    (le : a ≤ b) : NestedZeroSpacing hist b := by
  intro blk member
  obtain ⟨j, hj, later, rfl⟩ := exists_getElem_of_mem_drop member
  exact h _ (getElem_mem_drop hj (by omega))

/-- **The burn's manager call removes all of the burned record's liquidity before it returns** (W-B
remainder, brief `v4-mac-mintcarry7-20261212`; named, WSL proves the burn): in every block from
`start` on, inside every kept request shell of the position manager, every kept call the position
manager sends to the manager selecting `modifyLiquidity` with salt word `t`, where `t` has no owner
as the call starts, leaves the position it names (the record of `t` before the burn cleared it,
`BurnRequestPositionSpec`) without liquidity where it returns. Only the burn sends such a call: a
minting stores the owner before its call, and an increase or decrease finds the token owned at its
check (`RequestPositionCall`). The consumer is the in-request carry of obligation (a): from the
burn's clearing stores to this call's return the invariant is the burn window (owner zero, record
cleared), and this fact closes the window. -/
def BurnRemovesAll (hist : History) (start : Nat) : Prop :=
  ∀ blk ∈ hist.runs.drop (start + 1), ∀ (made : Call) (inside : List Item) (after : World),
    Item.call made inside after ∈ everywhere (blockDid blk) → ShellCall made.message.context →
    succeeded made.result = true →
    ∀ (m : Call) (mInside : List Item) (mAfter : World), Item.call m mInside mAfter ∈ everywhere inside →
    succeeded m.result = true → m.message.context.recipient = manager →
    m.message.context.caller = Posm.addr →
    calldataSelector m.message.context.calldata = selModifyLiquidity →
    ∀ t : U256, calldataWord m.message.context.calldata 8 = t.toNat → Lp.owner m.start t = 0 →
    NoSlotCollision hist (positionNamed m).readPre.toFinset →
      positionLiquidity mAfter (positionNamed m) = 0

/-- A later start keeps the fact. -/
theorem BurnRemovesAll.mono {hist : History} {a b : Nat} (h : BurnRemovesAll hist a)
    (le : a ≤ b) : BurnRemovesAll hist b := by
  intro blk member
  obtain ⟨j, hj, later, rfl⟩ := exists_getElem_of_mem_drop member
  exact h _ (getElem_mem_drop hj (by omega))

/-- **The walks the mint carry takes as named hypotheses.** G2 (the locker's check of an increase or
decrease finds the token owned) is no longer one: `RequestPositionCall` carries `Lp.owner w t ≠ 0`
at the check (WSL c30fe9a7a), so `requestPositionWalk` gives it. `nestedZeroSpacing` and
`burnRemovesAll`: the facts named above, from the manager's forks and both contracts in place (the
form their provers give). -/
structure MintCarryWalks : Prop where
  nestedZeroSpacing : ∀ (hist : History) (freshAt posmFreshAt readAt : Nat), UnderManagerForks hist →
    ContractsInPlaceBy hist freshAt posmFreshAt readAt → NestedZeroSpacing hist (max freshAt posmFreshAt)
  burnRemovesAll : ∀ (hist : History) (freshAt posmFreshAt readAt : Nat), UnderManagerForks hist →
    ContractsInPlaceBy hist freshAt posmFreshAt readAt → BurnRemovesAll hist (max freshAt posmFreshAt)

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
nor the callback, keeps `MintInv t p`**, in a block after `max freshAt posmFreshAt`. The entry spares
the record under `read`'s hash premise (`posm_sparesRecord_off_requests`), and `read`'s id bits are
`p`'s (`MintCtx.idBits`): so the three words filed under `p`'s id prefix are kept, and so is the
record above its flag byte, which keeps both cases of the invariant. -/
theorem mint_posmNext {hist : History} {freshAt posmFreshAt readAt : Nat}
    {read : World} {t : U256} {p : Pos} (ctx : MintCtx hist freshAt posmFreshAt readAt read t p)
    {blk : Block.Run hist.cfg} (member : blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1))
    {F : Frame.Run.Node} {i : Nat} (c : NextAt F i) (frm : MintFrm (blockDid blk) F)
    (recipient : F.start.context.recipient = Posm.addr) (callback : entrySelector F ≠ selCallbackEntry)
    (upTo : SpineUpTo (MintInv t p) F i) : MintInv t p c.state.world := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have at_ : (Frame.Run.spine F.run)[i]? = some node := c.onSpine
  have onSpine : node ∈ Frame.Run.spine F.run := List.mem_of_getElem? at_
  have inv : MintInv t p c.r.state.world := upTo i (Nat.le_refl i) node at_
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
  intro nonzero
  rw [liq] at nonzero
  -- the words filed under `read`'s id prefix, which is `p`'s, are kept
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
  rcases inv nonzero with ⟨owner, position, ids⟩ | other
  · refine .inl ?_
    have infoEq : Posm.info c.state.world t / 2 ^ 8 = Posm.info c.r.state.world t / 2 ^ 8 := by
      show sload Posm.addr c.state.world (tokenSlot t Posm.infoBase) / 2 ^ 8 =
        sload Posm.addr c.r.state.world (tokenSlot t Posm.infoBase) / 2 ^ 8
      rcases PosmFrame.next_word frame frm.scope.posmCodedStart c (k := tokenSlot t Posm.infoBase)
          (Nat.mod_lt _ (by decide)) with same | ⟨st, val⟩
      · rw [same]
      · rw [val, SR.1 _ st]
        rfl
    have slotEq : ∀ j, filedSlot c.r.state.world t j = filedSlot read t j := by
      intro j
      unfold filedSlot Posm.poolKeyPre
      rw [ids, ctx.idBits]
    have posEq : Lp.position c.state.world t = Lp.position c.r.state.world t :=
      Lp.position_eq_of_recordKept ⟨infoEq, fun j lt => by rw [slotEq]; exact filedEq j lt⟩
    have ownerNe : Lp.owner c.state.world t ≠ 0 := by
      show wordAddr (sload Posm.addr c.state.world (tokenSlot t Posm.ownerOfBase)) ≠ 0
      rcases PosmFrame.next_word frame frm.scope.posmCodedStart c (k := tokenSlot t Posm.ownerOfBase)
          (Nat.mod_lt _ (by decide)) with same | ⟨st, val⟩
      · rw [same]
        exact owner
      · rw [val]
        exact posm_ownerStore_nonzero frame notRow apart _ st
    exact ⟨ownerNe, posEq.trans position, (bits_idBits_eq infoEq).trans ids⟩
  · refine .inr ?_
    unfold FiledOther
    rw [filedJ]
    exact other

/-- **The obligations of the mint carry, from the walks and (a)**: (e) is `mint_posmNext`. The walks
are not used yet. -/
theorem mintCarryObligations_of_walks (_walks : MintCarryWalks)
    (request : ∀ (hist : History) (freshAt posmFreshAt readAt : Nat) (read : World) (t : U256) (p : Pos),
      MintCtx hist freshAt posmFreshAt readAt read t p →
      ∀ blk ∈ hist.runs.drop (max freshAt posmFreshAt + 1), ∀ made inside after,
      Item.call made inside after ∈ everywhere (blockDid blk) → ShellCall made.message.context →
      succeeded made.result = true → MintInv t p made.start → MintInv t p after) :
    MintCarryObligations where
  request := request
  posmNext := by
    intro hist freshAt posmFreshAt readAt read t p ctx blk member F i c frm recipient callback upTo
    exact mint_posmNext ctx member c frm recipient callback upTo

end Blanc.V4.Proof
