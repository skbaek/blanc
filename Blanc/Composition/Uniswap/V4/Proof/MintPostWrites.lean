import Blanc.Composition.Uniswap.V4.Proof.IntegrityBridgeMint
import Blanc.Composition.Uniswap.V4.Proof.LiquidityCallData

/-! # The mint's store values as read through the position manager's layout -/

namespace Blanc.V4.Proof.MintPostWrites

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.HandlerMint (FiledWrites MintWrites cdWord add_natZero)

private theorem small_offset {i : Nat} (lt : i < 8) : i ∈ slotOffsets :=
  List.mem_append_left _ (List.mem_range.mpr lt)

private theorem pairSlot_ne {F : Frame.Run.Node} (apart : PosmPreApart (ownHashes F))
    {a b c d : U256} (seenA : pairPre a b ∈ ownHashes F) (seenC : pairPre c d ∈ ownHashes F)
    {i j : Nat} (hi : i < 8) (hj : j < 8) (ne : b ≠ d ∨ i ≠ j) :
    keccakTwoWords a b + i.toU256 ≠ keccakTwoWords c d + j.toU256 := by
  intro eq
  have natEq := congrArg U256.toNat eq
  rw [keccakTwoWords_add_toNat a b (by omega : i < 2 ^ 256),
    keccakTwoWords_add_toNat c d (by omega : j < 2 ^ 256)] at natEq
  obtain ⟨preEq, offEq⟩ := apart.1 _ seenA _ seenC _ (small_offset hi) _ (small_offset hj) natEq
  exact ne.elim (fun diff => diff (pairPre_eq preEq).2) (fun diff => diff offEq)

private theorem filingSlot_ne {F : Frame.Run.Node} (apart : PosmPreApart (ownHashes F))
    {a b pid : U256} (seenA : pairPre a b ∈ ownHashes F) (seenP : pairPre pid 10 ∈ ownHashes F)
    (ne : b ≠ 10) {j : Nat} (hj : j < 3) : keccakTwoWords a b ≠ keccakTwoWords pid 10 + j.toU256 := by
  simpa only [add_natZero] using pairSlot_ne apart seenA seenP (by decide : 0 < 8)
    (by omega : j < 8) (Or.inl ne)

private theorem filedWrites_keeps {F : Frame.Run.Node} {a0 pid k : U256} {W V : World}
    (writes : FiledWrites F a0 pid W V)
    (ne : ∀ j < 3, k ≠ keccakTwoWords pid 10 + j.toU256) :
    (V.state.get F.start.context.recipient).storage.get k =
      (W.state.get F.start.context.recipient).storage.get k := by
  obtain ⟨_, _, _, _, _, _, _, first, _, second, _, packed, _, _, _, last, _⟩ := writes
  have ne0 : k ≠ keccakTwoWords pid 10 := by
    simpa only [add_natZero] using ne 0 (by decide)
  rw [last.2 k (ne 2 (by decide)), packed.2 k (ne 1 (by decide)), second.2 k (ne 1 (by decide)),
    first.2 k ne0]

/-- The words of the new position after the mint's store sequence. The filed key's three words
are either unchanged from before the sequence, with nonzero spacing, or loaded with the five
fields of the mint's calldata key. -/
structure ReadMintWrites (F : Frame.Run.Node) (a0 a6 T I : U256) (W V : World) : Prop where
  info : Posm.info V T = I.toNat
  owner : Lp.owner V T = wordAddr a6.toNat
  filed : ∃ pid : U256,
    wordOf (bits I.toNat 56 200 * 2 ^ 56) = pid.toBytes ∧ pairPre pid 10 ∈ ownHashes F ∧
    (((Posm.word V (keccakTwoWords pid 10 + 1)).toNat / 2 ^ 184 % 2 ^ 24 ≠ 0 ∧
        (∀ j < 3, Posm.word V (keccakTwoWords pid 10 + j.toU256) =
          Posm.word W (keccakTwoWords pid 10 + j.toU256))) ∨
      ((Posm.word V (keccakTwoWords pid 10)).toNat % 2 ^ 160 =
          (cdWord F.start.context.calldata a0).toNat % 2 ^ 160 ∧
        (Posm.word V (keccakTwoWords pid 10 + 1)).toNat % 2 ^ 160 =
          (cdWord F.start.context.calldata (a0 + 32)).toNat % 2 ^ 160 ∧
        (Posm.word V (keccakTwoWords pid 10 + 1)).toNat / 2 ^ 160 % 2 ^ 24 =
          (cdWord F.start.context.calldata (a0 + 64)).toNat % 2 ^ 24 ∧
        (Posm.word V (keccakTwoWords pid 10 + 1)).toNat / 2 ^ 184 % 2 ^ 24 =
          (cdWord F.start.context.calldata (a0 + 96)).toNat % 2 ^ 24 ∧
        (Posm.word V (keccakTwoWords pid 10 + 2)).toNat % 2 ^ 160 =
          (cdWord F.start.context.calldata (a0 + 128)).toNat % 2 ^ 160))

theorem readMintWrites {F : Frame.Run.Node} {a0 a6 T I : U256} {W V : World}
    (frame : PosmFrame F) (apart : PosmPreApart (ownHashes F))
    (seen2 : pairPre T 2 ∈ ownHashes F) (writes : MintWrites F a0 a6 T I W V) :
    ReadMintWrites F a0 a6 T I W V := by
  obtain ⟨kb, _, v2, pid, W1, W2, W3, W4, seen3, seen9, up8, up3, up2, low2, up9,
    pidEq, seen10, branch⟩ := writes
  have recip : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  have ne29 : keccakTwoWords T 2 ≠ keccakTwoWords T 9 := by
    simpa only [add_natZero] using pairSlot_ne apart seen2 seen9
      (by decide : 0 < 8) (by decide : 0 < 8) (Or.inl (by decide))
  have notFiling2 : ∀ j < 3, keccakTwoWords T 2 ≠ keccakTwoWords pid 10 + j.toU256 :=
    fun _ => filingSlot_ne apart seen2 seen10 (by decide)
  have notFiling9 : ∀ j < 3, keccakTwoWords T 9 ≠ keccakTwoWords pid 10 + j.toU256 :=
    fun _ => filingSlot_ne apart seen9 seen10 (by decide)
  have kept : ∀ k, (∀ j < 3, k ≠ keccakTwoWords pid 10 + j.toU256) →
      (V.state.get F.start.context.recipient).storage.get k =
        (W4.state.get F.start.context.recipient).storage.get k := by
    intro k ne
    rcases branch with ⟨rfl, _⟩ | ⟨_, file⟩
    · rfl
    · exact filedWrites_keeps file ne
  constructor
  · rw [Posm.info_eq, Posm.word, ← recip, kept _ notFiling9, up9.1]
  · rw [Lp.owner_eq, Posm.word, ← recip, kept _ notFiling2, up9.2 _ ne29, up2.1,
      ← Blanc.Lift.UniswapV4.PoolManager.wordAddr_eq_toAddress v2]
    unfold wordAddr bits
    simp only [Nat.pow_zero, Nat.div_one, low2]
  · refine ⟨pid, ?_, seen10, ?_⟩
    · rw [poolIdWord_eq, pidEq]
      congr 1
      apply U256.toNat_inj
      rw [U256.toNat_and, U256.toNat_and, U256.toNat_and, ← Nat.and_assoc, Nat.and_self]
      congr 1
    · rcases branch with ⟨rfl, nonzero⟩ | ⟨_, file⟩
      · refine Or.inl ⟨by rwa [Posm.word, ← recip], ?_⟩
        intro j lt
        have ne8 : keccakTwoWords pid 10 + j.toU256 ≠ Bytes.toU256 [8] := by
          intro eq
          have natEq := congrArg U256.toNat eq
          rw [keccakTwoWords_add_toNat pid 10 (by omega : j < 2 ^ 256)] at natEq
          exact apart.2 _ seen10 _ (small_offset (by omega : j < 8)) 8 (by decide) natEq
        have ne3 : keccakTwoWords pid 10 + j.toU256 ≠ keccakTwoWords kb 3 :=
          (filingSlot_ne apart seen3 seen10 (by decide) lt).symm
        rw [Posm.word, Posm.word, ← recip, up9.2 _ (notFiling9 j lt).symm, up2.2 _ (notFiling2 j lt).symm,
          up3.2 _ ne3, up8.2 _ ne8]
      · obtain ⟨v0, v1, v, v3, W5, W6, W7, first, low0, second, low1, packed,
          lowV, fee, spacing, last, low3⟩ := file
        have offNe : ∀ i < 3, ∀ j < 3, i ≠ j →
            keccakTwoWords pid 10 + i.toU256 ≠ keccakTwoWords pid 10 + j.toU256 :=
          fun _ hi _ hj diff => pairSlot_ne apart seen10 seen10 (by omega) (by omega) (Or.inr diff)
        have u1 : (1 : Nat).toU256 = (1 : U256) := by decide
        have u2 : (2 : Nat).toU256 = (2 : U256) := by decide
        have keep02 : keccakTwoWords pid 10 ≠ keccakTwoWords pid 10 + 2 := by
          simpa only [add_natZero, u2] using offNe 0 (by decide) 2 (by decide) (by decide)
        have keep01 : keccakTwoWords pid 10 ≠ keccakTwoWords pid 10 + 1 := by
          simpa only [add_natZero, u1] using offNe 0 (by decide) 1 (by decide) (by decide)
        have keep12 : keccakTwoWords pid 10 + 1 ≠ keccakTwoWords pid 10 + 2 := by
          simpa only [u1, u2] using offNe 1 (by decide) 2 (by decide) (by decide)
        refine Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [Posm.word, ← recip, last.2 _ keep02, packed.2 _ keep01, second.2 _ keep01, first.1, low0]
        · rw [Posm.word, ← recip, last.2 _ keep12, packed.1, lowV, low1]
        · rw [Posm.word, ← recip, last.2 _ keep12, packed.1, fee]
        · rw [Posm.word, ← recip, last.2 _ keep12, packed.1, spacing]
        · rw [Posm.word, ← recip, last.1, low3]

end Blanc.V4.Proof.MintPostWrites
