import Blanc.Lift.LocalWord
import Blanc.Composition.Uniswap.V4.Usdc.V2Classified

/-! # The extent of a committed string assignment

Later stores to the header slot must repeat the same encoding. This
identifies each copy offset with a tail word of the exit world. Clearing
an old tail writes zero and cannot increase a watched balance or allowance. -/

namespace Blanc.V4.Usdc.Upgrade

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.SolcStringStore Blanc.V4.Headline

variable {F x : Frame.Run.Node} {codes : UsdcCodes} {v : UsdcVersion} {fork : Fork}
  {p i : Nat} {len old : U256} {w : World} {refs : List (Bytes × Nat)}

private theorem fieldBound (field : p ∈ usdcStringSlots) : p < usdcPlainSlots ∧ p ≠ 11 := by
  simp only [usdcStringSlots, List.mem_cons, List.not_mem_nil, or_false] at field
  unfold usdcPlainSlots
  omega

private theorem fieldEq (field : p ∈ usdcStringSlots) (key : SStoreKey x = p.toU256) :
    (SStoreKey x).toNat = p := by
  rw [key, U256.toNat_toU256_of_lt (lt_trans (fieldBound field).1 (by decide))]

private theorem tailBound (field : p ∈ usdcStringSlots)
    (key : (SStoreKey x).toNat = p.toU256.toBytes.keccak.toNat + i) :
    usdcPlainSlots ≤ (SStoreKey x).toNat := by
  have bound := (stringTail_slot_bounds (i := 0) (header := 65) field (by decide)).1
  rw [hashSlot_zero] at bound
  rw [key]
  exact Nat.le_trans bound (Nat.le_add_right _ _)

private theorem postApart (post : Post F x) (field : p ∈ usdcStringSlots)
    (apart : UsdcFrameApart F refs) : SStoreKey x ≠ p.toU256 := by
  intro same
  have eq := fieldEq field same
  rcases post with first | second | ⟨_, _, _, _, seen, key, _⟩
  · simp only [usdcStringSlots, List.mem_cons, List.not_mem_nil, or_false] at field
    omega
  · simp only [usdcStringSlots, List.mem_cons, List.not_mem_nil, or_false] at field
    omega
  · exact apart.2 _ (List.mem_append_left _ seen) _ (fieldBound field).1 (key.symm.trans eq)

theorem Header.exit (header : Header F p.toU256 old len)
    (field : p ∈ usdcStringSlots) (large : 32 ≤ len.toNat)
    (scope : StringFrame F) (frame : UsdcFrame codes v fork F)
    (apart : UsdcFrameApart F refs) (out : exitWorld? F.exit = some w) :
    sload usdc w p = (1 + (len + len)).toNat := by
  obtain ⟨h, mem, store, key, value, later⟩ := header
  obtain ⟨_, s, finished⟩ := rawFinished_form frame.committed
  rw [finished] at out
  change some s.world = some w at out
  cases Option.some.inj out
  have recipient : h.start.context.recipient = usdc := by
    rw [spine_context F.run h mem]
    exact beq_iff_eq.mp frame.runsAs
  refine congrArg U256.toNat (local_word_after_store (P := fun a => a = 1 + (len + len))
    ?_ recipient store key value ?_ ((CallView.spine_exit_eq (F := F) mem).trans finished))
  · intro n hn
    exact scope.ops n (CallView.spine_mem_trans mem hn)
  · intro n hn written atSlot _
    rcases later n hn written with write | post
    · have small : (SStoreKey n).toNat < usdcPlainSlots := by
        rw [fieldEq field atSlot]
        exact (fieldBound field).1
      cases write with
      | short short => omega
      | long _ _ fixed => exact fixed
      | copy _ _ _ address | clear _ _ address _ =>
        exact (Nat.not_lt_of_ge (tailBound field address) small).elim
    · exact (postApart post field apart atSlot).elim

/-- The possibilities relevant to the ledger. The symbol migration can
reach the packed balance mapping. The name initializer cannot. -/
inductive Effect (F x : Frame.Run.Node) : Prop where
  | plain (small : (SStoreKey x).toNat < usdcPlainSlots) (other : (SStoreKey x).toNat ≠ 11)
  | clear (above : usdcPlainSlots ≤ (SStoreKey x).toNat) (zero : SStoreVal x = 0)
  | copy (p i : Nat) (seen : (wordOf p, i) ∈ usdcFrameRefs F)
      (key : (SStoreKey x).toNat = hashSlot (wordOf p) i)
  | migration (symbol : BinaryDispatch.word F.start.context.calldata = 0x430239b4)
      (owner : U256) (base : Nat) (kind : base = 3 ∨ base = 9)
      (seen : (mapPre owner.toBytes base, 0) ∈ usdcFrameRefs F)
      (key : (SStoreKey x).toNat = hashSlot (mapPre owner.toBytes base) 0)
      (safe : Packed.MoveFlags.Safe x)

theorem effect (scope : StringFrame F) (frame : UsdcFrame codes v fork F)
    (apart : UsdcFrameApart F refs) (out : exitWorld? F.exit = some w)
    (mem : x ∈ Frame.Run.spine F.run) (store : IsSStoreNode x) : Effect F x := by
  rcases (scope.writes x mem store).2 with post | ⟨p, old, len, field, fits, write, header⟩
  · rcases post with first | second | ⟨sym, owner, base, kind, seen, key, safe⟩
    · exact .plain (by rw [first]; decide) (by rw [first]; decide)
    · exact .plain (by rw [second]; decide) (by rw [second]; decide)
    · exact .migration sym owner base kind seen key safe
  cases write with
  | short _ key | long _ key =>
    have eq := fieldEq field key
    exact .plain (eq.symm ▸ (fieldBound field).1) (eq.symm ▸ (fieldBound field).2)
  | clear i _ key zero => exact .clear (tailBound field key) zero
  | copy large i bound key =>
    have extent := (header large).exit field large scope frame apart out
    have tail : i < tailWords (sload usdc w p) := by
      rw [extent, longValue_eq len fits]
      unfold tailWords
      split <;> omega
    refine .copy p i (stringTail_mem_frameRefs (.inr out) field tail) ?_
    change (SStoreKey x).toNat = (p.toU256.toBytes.keccak.toNat + i) % 2 ^ 256
    rw [← key, Nat.mod_eq_of_lt (U256.toNat_lt _)]

end Blanc.V4.Usdc.Upgrade
