import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferOwnerEntries
import Blanc.Composition.Uniswap.V4.Proof.IntegrityTransfers

/-! # A transfer of the position manager stores only a nonzero owner (row B2c)

Goal `blanc-uniswap-line-v1`, brief `v4-mac-wt-20261212`; the fact the mint carry's obligation
(e) `posmNext` asks of the transfer entries (`Proof/MintCarryHist.lean`).

The deployed transfers (solmate's `transferFrom`, inlined into `transferFrom` and both
`safeTransferFrom` entries) revert on `to == address(0)` before they write `_ownerOf[id] = to`.
The owner-valued walk (`TransferWalk.transfer_frameOwner`) proves the store's address bits not all zero; hash
separation identifies a store to the owner word of `t` with that store. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PositionManager (code cert cert_check t_0000_c0)
open Blanc.Lift.UniswapV4.PositionManager.TransferWalk
open Blanc.Lift.UniswapV4.PoolManager (calldataWord_shr_of_selector)

/-- The owner-valued walk of a transfer frame, from the frame's first instruction. -/
private theorem ownerSteps {F : Frame.Run.Node} (member : entrySelector F ∈ rowB2c)
    (frame : PosmFrame F) :
    ∀ x ∈ Frame.Run.spine F.run,
      (IsSStoreNode x → TransferStoreNZ F x) ∧ ∀ s, nodeSpawn x = some s → TransferCall x s := by
  have via : ∀ (n : Nat) (e : TransferEntry), entrySelector F = n → n < 2 ^ 32 → n.toU256 = e.selector →
      ∀ x ∈ Frame.Run.spine F.run,
        (IsSStoreNode x → TransferStoreNZ F x) ∧ ∀ s, nodeSpawn x = some s → TransferCall x s := by
    intro n e h small enc
    obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
    cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
    have memory : F.start.state.memory.ByteEq Memory.empty :=
      frame.entered.memory ▸ Memory.ByteEq.refl _
    exact transfer_frameOwner e frame.noStateGas ((calldataWord_shr_of_selector h small).trans enc) spine
      frame.entered.stack memory
  simp only [rowB2c, transferSelectors, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with h | h | h
  · exact via _ .transferFrom h (by decide +kernel) (by decide +kernel)
  · exact via _ .safeTransferFrom h (by decide +kernel) (by decide +kernel)
  · exact via _ .safeTransferFromData h (by decide +kernel) (by decide +kernel)

/-- **Row B2c writes only a nonzero owner** (W-T): in a frame of the position manager running a
transfer entry (`transferFrom` or either `safeTransferFrom`), whatever its exit, under the hash
premise for `t`, every store of the frame's own steps to the owner word of `t` (`_ownerOf[t]`,
base `2`) stores a nonzero address. -/
theorem transfer_entries_ownerNonzero {F : Frame.Run.Node} (member : entrySelector F ∈ rowB2c)
    (frame : PosmFrame F) {ref : World} {t : U256} {a : Address}
    (apart : PosmPreApart (ownHashes F ++ watchedPre ref t a)) (w : Frame.Run.Node)
    (store : StoreTo F w (tokenSlot t Posm.ownerOfBase)) : wordAddr (storedWord w) ≠ 0 := by
  unfold storedWord
  rw [Blanc.Lift.UniswapV4.PoolManager.wordAddr_eq_toAddress]
  have mem : Posm.tokenPre t Posm.ownerOfBase ∈ watchedPre ref t a := by
    simp only [watchedPre, Posm.listedPre, Posm.tokenPreimages, List.mem_append, List.mem_cons, true_or]
  have preEq : Posm.tokenPre t Posm.ownerOfBase = pairPre t (2 : Nat).toU256 := Posm.tokenPre_eq t 2
  rw [preEq] at mem
  unfold tokenSlot at store
  rw [preEq] at store
  rcases (ownerSteps member frame w store.1).1 store.2.1 with ⟨k, seen, key⟩ |
      ⟨g, tok, base, gF, inG, allowed, named, seen, key, which⟩
  · have same := (alignWrite apart zeroOffset seen key mem store).2
    exact absurd same (by decide +kernel)
  · obtain ⟨-, rfl⟩ := alignWrite apart zeroOffset seen key mem store
    rcases which with h | h | h | h
    · exact h.2.1
    · exact absurd h (by decide +kernel)
    · exact absurd h.1 (by decide +kernel)
    · exact absurd h.1 (by decide +kernel)

/-- **W-T in the mint carry's form** (`TransferOwnerNonzero`, `Proof/MintCarryWalks.lean` on the
mint-carry branch, restated here verbatim for every `F`, `ref`, `t`, `a`). -/
theorem transferOwnerNonzero :
    ∀ F : Frame.Run.Node, entrySelector F ∈ rowB2c → PosmFrame F → ∀ (ref : World) (t : U256) (a : Address),
      PosmPreApart (ownHashes F ++ watchedPre ref t a) →
      ∀ w, StoreTo F w (tokenSlot t Posm.ownerOfBase) → wordAddr (storedWord w) ≠ 0 :=
  fun _ member frame _ _ _ apart w store => transfer_entries_ownerNonzero member frame apart w store

end Blanc.V4.Proof
