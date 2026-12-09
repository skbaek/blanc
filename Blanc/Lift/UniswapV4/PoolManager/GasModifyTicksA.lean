import Blanc.Lift.UniswapV4.PoolManager.GasModifyTicksKit

/-!
# W12: the manager's `modifyLiquidity`, steps 590 to 757 of the walk (generated)

The per-step lines of the pool manager's `modifyLiquidity` for a removal with no hook,
for a delta that is not zero, from pc `0x1659` to pc `0x1bea` (168 own steps, 26944 gas with every
storage access priced at its worst case), written by `hgen.py`/`hmk2.py` from an independent
symbolic trace of the deployed bytes (see `GasModifyKit.lean`). The kernel checks every decode
(through the certified trie), word and
charge; the generator is not trusted.
-/

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- Steps 590 to 613 (pc `0x1659` to `0x1b55`, 24 steps, 2213 gas):
`MLOAD`, 2 `MSTORE`, `KECCAK256`, `SLOAD`. -/
theorem tb0 {s : Frame.State} {G : Nat} (R : Req ctx) (T : TickFacts W ctx)
    (h590 : Sh W s [0x1b25, (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))), 0x0, 0x140,
      (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf
      (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm27 ctx) G 4513)
    (hg : 6726 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [0x1b61, 0xffffffffffffffffffffffffffffffff,
      (lowerWord W ctx), 0x1b7e, (lowerSlot ctx), (U256.signextend 0xf (cw ctx 0xe4)),
      (U256.signextend 0x2 (cw ctx 0xa4)), ((poolSlot ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280,
      0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)),
      (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm29 ctx) G' 6726 → Reach ⟨0x1b55, ctx, s'⟩ P) :
    Reach ⟨0x1659, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h590.jumpi_taken hc (pc := 0x1659) (jumpAt_trie (by decide +kernel)) T.removing jd1b25
    (by omega) 0x1b25 4523
    (by decide +kernel) rfl fun s591 h591 => ?_
  refine h591.jumpdest hc (pc := 0x1b25) (jumpAt_trie (by decide +kernel)) (by omega) 4524 rfl fun
    s592 h592 => ?_
  refine h592.push hc (pc := 0x1b26) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 4527 (by decide +kernel) rfl fun s593 h593 => ?_
  refine h593.push hc (pc := 0x1b28) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 4530 (by decide +kernel) rfl fun s594 h594 => ?_
  refine h594.mload hc (pc := 0x1b2a) (nextAt_trie (by decide +kernel))
    (by rw [(mm27_size ctx)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (poolSlot ctx) (mm27_w80 ctx) 4533 rfl fun s595 h595 => ?_
  refine h595.bin hc (op := .add) rfl (pc := 0x1b2b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    ((poolSlot ctx) + 0x4) rfl 4536 rfl fun s596 h596 => ?_
  refine h596.dup hc 9 (v := (U256.signextend 0x2 (cw ctx 0xa4))) rfl (pc := 0x1b2c)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 4539 rfl fun s597 h597 =>
    ?_
  refine h597.push hc (pc := 0x1b2d) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 4542 (by decide +kernel) rfl fun s598 h598 => ?_
  refine h598.binLow hc (op := .signextend) rfl (pc := 0x1b2f) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (U256.signextend 0x2 (cw ctx 0xa4))) rfl 4547 rfl fun s599 h599 => ?_
  refine h599.push0 hc (pc := 0x1b30) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 4549 rfl fun s600 h600 => ?_
  refine h600.mstore hc (pc := 0x1b31) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mm27_size ctx)]; decide +kernel) (by omega) 4552
    rfl fun s601 h601m => ?_
  have h601 := h601m.mem_eq (m' := (mm28 ctx)) rfl
  refine h601.dup hc 0 (v := ((poolSlot ctx) + 0x4)) rfl (pc := 0x1b32)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 4555 rfl fun s602 h602 =>
    ?_
  refine h602.push hc (pc := 0x1b33) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 4558 (by decide +kernel) rfl fun s603 h603 => ?_
  refine h603.mstore hc (pc := 0x1b35) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mm28_size ctx)]; decide +kernel) (by omega) 4561
    rfl fun s604 h604m => ?_
  have h604 := h604m.mem_eq (m' := (mm29 ctx)) rfl
  refine h604.dup hc 9 (v := (U256.signextend 0x2 (cw ctx 0xa4))) rfl (pc := 0x1b36)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 4564 rfl fun s605 h605 =>
    ?_
  refine h605.dup hc 9 (v := (U256.signextend 0xf (cw ctx 0xe4))) rfl (pc := 0x1b37)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 4567 rfl fun s606 h606 =>
    ?_
  refine h606.push hc (pc := 0x1b38) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 4570 (by decide +kernel) rfl fun s607 h607 => ?_
  refine h607.push0 hc (pc := 0x1b3a) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 4572 rfl fun s608 h608 => ?_
  refine h608.keccak hc (pc := 0x1b3b) (nextAt_trie (by decide +kernel))
    (by rw [(mm29_size ctx)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (lowerSlot ctx) (scratch_hash _ _ _ (mm29_w0 ctx) (mm29_w20 ctx)) 4614 rfl fun s609 h609 => ?_
  refine h609.push hc (pc := 0x1b3c) [0x1b, 0x7e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1b7e 4617 (by decide +kernel) rfl fun s610 h610 => ?_
  refine h610.dup hc 1 (v := (lowerSlot ctx)) rfl (pc := 0x1b3f) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 4620 rfl fun s611 h611 => ?_
  refine h611.sload hc (pc := 0x1b40) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 6720 rfl fun s612 G612 hG612 hG612' h612r => ?_
  have h612 := h612r.top_eq (b := (lowerWord W ctx)) rfl
  refine h612.push hc (pc := 0x1b41) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffff 6723 (by decide +kernel) rfl fun s613 h613 => ?_
  refine h613.push hc (pc := 0x1b52) [0x1b, 0x61] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1b61 6726 (by decide +kernel) rfl fun s614 h614 => ?_
  exact k _ _ (by omega) (by omega) h614

/-- Steps 614 to 637 (pc `0x1b55` to `0x4591`, 24 steps, 86 gas). -/
theorem tb1 {s : Frame.State} {G : Nat} (R : Req ctx) (T : TickFacts W ctx)
    (h614 : Sh W s [0x1b61, 0xffffffffffffffffffffffffffffffff, (lowerWord W ctx), 0x1b7e,
      (lowerSlot ctx), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)),
      ((poolSlot ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw
      ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
      0x1c0, 0x5a6bcfda]
      (mm29 ctx) G 6726)
    (hg : 6812 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [0x1b61, (lowerGross W ctx),
      0xffffffffffffffffffffffffffffffff, (lowerWord W ctx), 0x1b7e, (lowerSlot ctx), (U256.and
      (lowerWord W ctx) 0xffffffffffffffffffffffffffffffff), (U256.signextend 0x2 (cw ctx 0xa4)),
      ((poolSlot ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw
      ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
      0x1c0, 0x5a6bcfda]
      (mm29 ctx) G' 6812 → Reach ⟨0x4591, ctx, s'⟩ P) :
    Reach ⟨0x1b55, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h614.dup hc 1 (v := 0xffffffffffffffffffffffffffffffff) rfl (pc := 0x1b55)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 6729 rfl fun s615 h615 =>
    ?_
  refine h615.dup hc 3 (v := (lowerWord W ctx)) rfl (pc := 0x1b56)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 6732 rfl fun s616 h616 =>
    ?_
  refine h616.bin hc (op := .and) rfl (pc := 0x1b57) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (lowerWord W ctx) 0xffffffffffffffffffffffffffffffff) rfl 6735 rfl fun s617 h617 => ?_
  refine h617.swap hc 5 (S' := [(U256.signextend 0xf (cw ctx 0xe4)), 0x1b61,
    0xffffffffffffffffffffffffffffffff, (lowerWord W ctx), 0x1b7e, (lowerSlot ctx), (U256.and
    (lowerWord W ctx) 0xffffffffffffffffffffffffffffffff), (U256.signextend 0x2 (cw ctx 0xa4)),
    ((poolSlot ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw
    ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
    0x1c0, 0x5a6bcfda]) rfl (pc := 0x1b58) (nextAt_trie (by decide +kernel))
    (by omega) 6738 rfl fun s618 h618 => ?_
  refine h618.push hc (pc := 0x1b59) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xf 6741 (by decide +kernel) rfl fun s619 h619 => ?_
  refine h619.binLow hc (op := .signextend) rfl (pc := 0x1b5b) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))) rfl 6746 rfl fun s620 h620 => ?_
  refine h620.dup hc 6 (v := (U256.and (lowerWord W ctx) 0xffffffffffffffffffffffffffffffff)) rfl
    (pc := 0x1b5c) (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 6749 rfl
    fun s621 h621 => ?_
  refine h621.push hc (pc := 0x1b5d) [0x45, 0x6e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x456e 6752 (by decide +kernel) rfl fun s622 h622 => ?_
  refine h622.jump hc (pc := 0x1b60) (jumpAt_trie (by decide +kernel)) jd456e (by omega) 0x456e
    6760 (by decide +kernel) rfl fun s623 h623 => ?_
  refine h623.jumpdest hc (pc := 0x456e) (jumpAt_trie (by decide +kernel)) (by omega) 6761 rfl fun
    s624 h624 => ?_
  refine h624.swap hc 0 (S' := [(U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))),
    (U256.and (lowerWord W ctx) 0xffffffffffffffffffffffffffffffff), 0x1b61,
    0xffffffffffffffffffffffffffffffff, (lowerWord W ctx), 0x1b7e, (lowerSlot ctx), (U256.and
    (lowerWord W ctx) 0xffffffffffffffffffffffffffffffff), (U256.signextend 0x2 (cw ctx 0xa4)),
    ((poolSlot ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw
    ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
    0x1c0, 0x5a6bcfda]) rfl (pc := 0x456f) (nextAt_trie (by decide +kernel))
    (by omega) 6764 rfl fun s625 h625 => ?_
  refine h625.push hc (pc := 0x4570) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffff 6767 (by decide +kernel) rfl fun s626 h626 => ?_
  refine h626.swap hc 0 (S' := [(U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))),
    0xffffffffffffffffffffffffffffffff, (U256.and (lowerWord W ctx)
    0xffffffffffffffffffffffffffffffff), 0x1b61, 0xffffffffffffffffffffffffffffffff, (lowerWord W
    ctx), 0x1b7e, (lowerSlot ctx), (U256.and (lowerWord W ctx) 0xffffffffffffffffffffffffffffffff),
    (U256.signextend 0x2 (cw ctx 0xa4)), ((poolSlot ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280,
    0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)),
    (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x4581)
    (nextAt_trie (by decide +kernel))
    (by omega) 6770 rfl fun s627 h627 => ?_
  refine h627.push hc (pc := 0x4582) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xf 6773 (by decide +kernel) rfl fun s628 h628 => ?_
  refine h628.binLow hc (op := .signextend) rfl (pc := 0x4584) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0xf (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4)))) rfl 6778 rfl
      fun s629 h629 => ?_
  refine h629.swap hc 1 (S' := [(U256.and (lowerWord W ctx) 0xffffffffffffffffffffffffffffffff),
    0xffffffffffffffffffffffffffffffff, (U256.signextend 0xf (U256.signextend 0xf (U256.signextend
    0xf (cw ctx 0xe4)))), 0x1b61, 0xffffffffffffffffffffffffffffffff, (lowerWord W ctx), 0x1b7e,
    (lowerSlot ctx), (U256.and (lowerWord W ctx) 0xffffffffffffffffffffffffffffffff),
    (U256.signextend 0x2 (cw ctx 0xa4)), ((poolSlot ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280,
    0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)),
    (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x4585)
    (nextAt_trie (by decide +kernel))
    (by omega) 6781 rfl fun s630 h630 => ?_
  refine h630.bin hc (op := .and) rfl (pc := 0x4586) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (U256.and (lowerWord W ctx) 0xffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffff) rfl 6784 rfl fun s631 h631 => ?_
  refine h631.bin hc (op := .add) rfl (pc := 0x4587) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (lowerGross W ctx) rfl 6787 rfl fun s632 h632 => ?_
  refine h632.swap hc 0 (S' := [0x1b61, (lowerGross W ctx), 0xffffffffffffffffffffffffffffffff,
    (lowerWord W ctx), 0x1b7e, (lowerSlot ctx), (U256.and (lowerWord W ctx)
    0xffffffffffffffffffffffffffffffff), (U256.signextend 0x2 (cw ctx 0xa4)), ((poolSlot ctx) +
    0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
    (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0,
    0x5a6bcfda]) rfl (pc := 0x4588) (nextAt_trie (by decide +kernel))
    (by omega) 6790 rfl fun s633 h633 => ?_
  refine h633.dup hc 1 (v := (lowerGross W ctx)) rfl (pc := 0x4589)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 6793 rfl fun s634 h634 =>
    ?_
  refine h634.push hc (pc := 0x458a) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 6796 (by decide +kernel) rfl fun s635 h635 => ?_
  refine h635.shrv hc (pc := 0x458c) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    ((lowerGross W ctx) >>> U256.toNat 0x80) rfl 6799 rfl fun s636 h636 => ?_
  refine h636.push hc (pc := 0x458d) [0x45, 0x92] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4592 6802 (by decide +kernel) rfl fun s637 h637 => ?_
  refine (h637.snd_eq T.lowerGrossFits).jumpi_fall hc (pc := 0x4590)
    (jumpAt_trie (by decide +kernel)) (by omega) 6812 rfl fun s638 h638 => ?_
  exact k _ _ (by omega) (by omega) h638

/-- Steps 638 to 661 (pc `0x4591` to `0x3d3a`, 24 steps, 86 gas). -/
theorem tb2 {s : Frame.State} {G : Nat} (R : Req ctx) (T : TickFacts W ctx)
    (h638 : Sh W s [0x1b61, (lowerGross W ctx), 0xffffffffffffffffffffffffffffffff, (lowerWord W
      ctx), 0x1b7e, (lowerSlot ctx), (U256.and (lowerWord W ctx)
      0xffffffffffffffffffffffffffffffff), (U256.signextend 0x2 (cw ctx 0xa4)), ((poolSlot ctx) +
      0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
      (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0,
      0x5a6bcfda]
      (mm29 ctx) G 6812)
    (hg : 6898 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [(U256.arithmeticShiftRight (lowerWord W ctx)
      (U256.toNat 0x80)), (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))), 0x1b7e,
      (lowerSlot ctx), (U256.and (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff),
      (U256.eqCheck (lowerSame W ctx) 0), ((poolSlot ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280,
      0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)),
      (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm29 ctx) G' 6898 → Reach ⟨0x3d3a, ctx, s'⟩ P) :
    Reach ⟨0x4591, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h638.jump hc (pc := 0x4591) (jumpAt_trie (by decide +kernel)) jd1b61 (by omega) 0x1b61
    6820 (by decide +kernel) rfl fun s639 h639 => ?_
  refine h639.jumpdest hc (pc := 0x1b61) (jumpAt_trie (by decide +kernel)) (by omega) 6821 rfl fun
    s640 h640 => ?_
  refine h640.bin hc (op := .and) rfl (pc := 0x1b62) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff) rfl 6824 rfl fun s641 h641 =>
      ?_
  refine h641.swap hc 3 (S' := [(U256.and (lowerWord W ctx) 0xffffffffffffffffffffffffffffffff),
    (lowerWord W ctx), 0x1b7e, (lowerSlot ctx), (U256.and (lowerGross W ctx)
    0xffffffffffffffffffffffffffffffff), (U256.signextend 0x2 (cw ctx 0xa4)), ((poolSlot ctx) +
    0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
    (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0,
    0x5a6bcfda]) rfl (pc := 0x1b63) (nextAt_trie (by decide +kernel))
    (by omega) 6827 rfl fun s642 h642 => ?_
  refine h642.un hc (op := .iszero) rfl (pc := 0x1b64) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.eqCheck (U256.and (lowerWord W ctx) 0xffffffffffffffffffffffffffffffff) 0) rfl 6830 rfl
      fun s643 h643 => ?_
  refine h643.swap hc 4 (S' := [(U256.signextend 0x2 (cw ctx 0xa4)), (lowerWord W ctx), 0x1b7e,
    (lowerSlot ctx), (U256.and (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff),
    (U256.eqCheck (U256.and (lowerWord W ctx) 0xffffffffffffffffffffffffffffffff) 0), ((poolSlot
    ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
    (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0,
    0x5a6bcfda]) rfl (pc := 0x1b65) (nextAt_trie (by decide +kernel))
    (by omega) 6833 rfl fun s644 h644 => ?_
  refine h644.dup hc 5 (v := (U256.eqCheck (U256.and (lowerWord W ctx)
    0xffffffffffffffffffffffffffffffff) 0)) rfl (pc := 0x1b66) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 6836 rfl fun s645 h645 => ?_
  refine h645.dup hc 5 (v := (U256.and (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff)) rfl
    (pc := 0x1b67) (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 6839 rfl
    fun s646 h646 => ?_
  refine h646.un hc (op := .iszero) rfl (pc := 0x1b68) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.eqCheck (U256.and (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff) 0) rfl 6842 rfl
      fun s647 h647 => ?_
  refine h647.bin hc (op := .eq) rfl (pc := 0x1b69) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (lowerSame W ctx) rfl 6845 rfl fun s648 h648 => ?_
  refine h648.un hc (op := .iszero) rfl (pc := 0x1b6a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.eqCheck (lowerSame W ctx) 0) rfl 6848 rfl fun s649 h649 => ?_
  refine h649.swap hc 5 (S' := [(U256.eqCheck (U256.and (lowerWord W ctx)
    0xffffffffffffffffffffffffffffffff) 0), (U256.signextend 0x2 (cw ctx 0xa4)), (lowerWord W ctx),
    0x1b7e, (lowerSlot ctx), (U256.and (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff),
    (U256.eqCheck (lowerSame W ctx) 0), ((poolSlot ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280,
    0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)),
    (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x1b6b)
    (nextAt_trie (by decide +kernel))
    (by omega) 6851 rfl fun s650 h650 => ?_
  refine h650.push hc (pc := 0x1b6c) [0x1d, 0xee] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1dee 6854 (by decide +kernel) rfl fun s651 h651 => ?_
  refine (h651.snd_eq T.lowerGrossBefore).jumpi_fall hc (pc := 0x1b6f)
    (jumpAt_trie (by decide +kernel)) (by omega) 6864 rfl fun s652 h652 => ?_
  refine h652.jumpdest hc (pc := 0x1b70) (jumpAt_trie (by decide +kernel)) (by omega) 6865 rfl fun
    s653 h653 => ?_
  refine h653.pop hc (pc := 0x1b71) (nextAt_trie (by decide +kernel)) (by omega) 6867 rfl fun s654
    h654 => ?_
  refine h654.dup hc 13 (v := (U256.signextend 0xf (cw ctx 0xe4))) rfl (pc := 0x1b72)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 6870 rfl fun s655 h655 =>
    ?_
  refine h655.push hc (pc := 0x1b73) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xf 6873 (by decide +kernel) rfl fun s656 h656 => ?_
  refine h656.binLow hc (op := .signextend) rfl (pc := 0x1b75) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))) rfl 6878 rfl fun s657 h657 => ?_
  refine h657.swap hc 0 (S' := [(lowerWord W ctx), (U256.signextend 0xf (U256.signextend 0xf (cw
    ctx 0xe4))), 0x1b7e, (lowerSlot ctx), (U256.and (lowerGross W ctx)
    0xffffffffffffffffffffffffffffffff), (U256.eqCheck (lowerSame W ctx) 0), ((poolSlot ctx) +
    0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
    (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0,
    0x5a6bcfda]) rfl (pc := 0x1b76) (nextAt_trie (by decide +kernel))
    (by omega) 6881 rfl fun s658 h658 => ?_
  refine h658.push hc (pc := 0x1b77) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 6884 (by decide +kernel) rfl fun s659 h659 => ?_
  refine h659.sar hc (pc := 0x1b79) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    (U256.arithmeticShiftRight (lowerWord W ctx) (U256.toNat 0x80)) rfl 6887 rfl fun s660 h660 => ?_
  refine h660.push hc (pc := 0x1b7a) [0x3d, 0x3a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3d3a 6890 (by decide +kernel) rfl fun s661 h661 => ?_
  refine h661.jump hc (pc := 0x1b7d) (jumpAt_trie (by decide +kernel)) jd3d3a (by omega) 0x3d3a
    6898 (by decide +kernel) rfl fun s662 h662 => ?_
  exact k _ _ (by omega) (by omega) h662

/-- Steps 662 to 685 (pc `0x3d3a` to `0x1b84`, 24 steps, 84 gas). -/
theorem tb3 {s : Frame.State} {G : Nat} (R : Req ctx) (T : TickFacts W ctx)
    (h662 : Sh W s [(U256.arithmeticShiftRight (lowerWord W ctx) (U256.toNat 0x80)),
      (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))), 0x1b7e, (lowerSlot ctx), (U256.and
      (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff), (U256.eqCheck (lowerSame W ctx) 0),
      ((poolSlot ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw
      ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
      0x1c0, 0x5a6bcfda]
      (mm29 ctx) G 6898)
    (hg : 6982 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh W s' [(U256.or (U256.and (lowerGross W ctx)
      0xffffffffffffffffffffffffffffffff) ((lowerNet W ctx) <<< U256.toNat 0x80)), (lowerSlot ctx),
      (U256.and (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff), (U256.eqCheck (lowerSame W
      ctx) 0), ((poolSlot ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0,
      (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend
      0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm29 ctx) G' 6982 → Reach ⟨0x1b84, ctx, s'⟩ P) :
    Reach ⟨0x3d3a, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h662.jumpdest hc (pc := 0x3d3a) (jumpAt_trie (by decide +kernel)) (by omega) 6899 rfl fun
    s663 h663 => ?_
  refine h663.swap hc 0 (S' := [(U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))),
    (U256.arithmeticShiftRight (lowerWord W ctx) (U256.toNat 0x80)), 0x1b7e, (lowerSlot ctx),
    (U256.and (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff), (U256.eqCheck (lowerSame W
    ctx) 0), ((poolSlot ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend
    0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)),
    0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x3d3b) (nextAt_trie (by decide +kernel))
    (by omega) 6902 rfl fun s664 h664 => ?_
  refine h664.push hc (pc := 0x3d3c) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xf 6905 (by decide +kernel) rfl fun s665 h665 => ?_
  refine h665.binLow hc (op := .signextend) rfl (pc := 0x3d3e) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0xf (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4)))) rfl 6910 rfl
      fun s666 h666 => ?_
  refine h666.swap hc 0 (S' := [(U256.arithmeticShiftRight (lowerWord W ctx) (U256.toNat 0x80)),
    (U256.signextend 0xf (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4)))), 0x1b7e,
    (lowerSlot ctx), (U256.and (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff),
    (U256.eqCheck (lowerSame W ctx) 0), ((poolSlot ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280,
    0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)),
    (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x3d3f)
    (nextAt_trie (by decide +kernel))
    (by omega) 6913 rfl fun s667 h667 => ?_
  refine h667.push hc (pc := 0x3d40) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xf 6916 (by decide +kernel) rfl fun s668 h668 => ?_
  refine h668.binLow hc (op := .signextend) rfl (pc := 0x3d42) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0xf (U256.arithmeticShiftRight (lowerWord W ctx) (U256.toNat 0x80))) rfl 6921
      rfl fun s669 h669 => ?_
  refine h669.bin hc (op := .add) rfl (pc := 0x3d43) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (lowerNet W ctx) rfl 6924 rfl fun s670 h670 => ?_
  refine h670.swap hc 0 (S' := [0x1b7e, (lowerNet W ctx), (lowerSlot ctx), (U256.and (lowerGross W
    ctx) 0xffffffffffffffffffffffffffffffff), (U256.eqCheck (lowerSame W ctx) 0), ((poolSlot ctx) +
    0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
    (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0,
    0x5a6bcfda]) rfl (pc := 0x3d44) (nextAt_trie (by decide +kernel))
    (by omega) 6927 rfl fun s671 h671 => ?_
  refine h671.push hc (pc := 0x3d45) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffff80000000000000000000000000000000 6930 (by decide +kernel) rfl
      fun s672 h672 => ?_
  refine h672.dup hc 2 (v := (lowerNet W ctx)) rfl (pc := 0x3d66) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 6933 rfl fun s673 h673 => ?_
  refine h673.bin hc (op := .slt) rfl (pc := 0x3d67) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.sltCheck (lowerNet W ctx)
      0xffffffffffffffffffffffffffffffff80000000000000000000000000000000) rfl 6936 rfl fun s674
      h674 => ?_
  refine h674.push hc (pc := 0x3d68) [0x7f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x7fffffffffffffffffffffffffffffff 6939 (by decide +kernel) rfl fun s675 h675 => ?_
  refine h675.dup hc 3 (v := (lowerNet W ctx)) rfl (pc := 0x3d79) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 6942 rfl fun s676 h676 => ?_
  refine h676.bin hc (op := .sgt) rfl (pc := 0x3d7a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.sgtCheck (lowerNet W ctx) 0x7fffffffffffffffffffffffffffffff) rfl 6945 rfl fun s677 h677
      => ?_
  refine h677.bin hc (op := .or) rfl (pc := 0x3d7b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (lowerNetOut W ctx) rfl 6948 rfl fun s678 h678 => ?_
  refine h678.push hc (pc := 0x3d7c) [0x1d, 0x94] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1d94 6951 (by decide +kernel) rfl fun s679 h679 => ?_
  refine (h679.snd_eq T.lowerNetFits).jumpi_fall hc (pc := 0x3d7f)
    (jumpAt_trie (by decide +kernel)) (by omega) 6961 rfl fun s680 h680 => ?_
  refine h680.jump hc (pc := 0x3d80) (jumpAt_trie (by decide +kernel)) jd1b7e (by omega) 0x1b7e
    6969 (by decide +kernel) rfl fun s681 h681 => ?_
  refine h681.jumpdest hc (pc := 0x1b7e) (jumpAt_trie (by decide +kernel)) (by omega) 6970 rfl fun
    s682 h682 => ?_
  refine h682.push hc (pc := 0x1b7f) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 6973 (by decide +kernel) rfl fun s683 h683 => ?_
  refine h683.shl hc (pc := 0x1b81) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    ((lowerNet W ctx) <<< U256.toNat 0x80) rfl 6976 rfl fun s684 h684 => ?_
  refine h684.dup hc 2 (v := (U256.and (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff)) rfl
    (pc := 0x1b82) (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 6979 rfl
    fun s685 h685 => ?_
  refine h685.bin hc (op := .or) rfl (pc := 0x1b83) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.or (U256.and (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff) ((lowerNet W ctx) <<<
      U256.toNat 0x80)) rfl 6982 rfl fun s686 h686 => ?_
  exact k _ _ (by omega) (by omega) h686

/-- Steps 686 to 709 (pc `0x1b84` to `0x1bb0`, 24 steps, 24305 gas):
`SSTORE`, 4 `MSTORE`, `KECCAK256`, `SLOAD`. -/
theorem tb4 {s : Frame.State} {G : Nat} (R : Req ctx)
    (h686 : Sh W s [(U256.or (U256.and (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff)
      ((lowerNet W ctx) <<< U256.toNat 0x80)), (lowerSlot ctx), (U256.and (lowerGross W ctx)
      0xffffffffffffffffffffffffffffffff), (U256.eqCheck (lowerSame W ctx) 0), ((poolSlot ctx) +
      0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
      (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0,
      0x5a6bcfda]
      (mm29 ctx) G 6982)
    (hg : 31287 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 24100 → Sh (worldLower W ctx) s' [(U256.and (upperWord W ctx)
      0xffffffffffffffffffffffffffffffff), (upperSlot ctx), (upperWord W ctx), 0x0, 0x140, (poolId
      ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx
      0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm33 W ctx) G' 31287 → Reach ⟨0x1bb0, ctx, s'⟩ P) :
    Reach ⟨0x1b84, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h686.swap hc 0 (S' := [(lowerSlot ctx), (U256.or (U256.and (lowerGross W ctx)
    0xffffffffffffffffffffffffffffffff) ((lowerNet W ctx) <<< U256.toNat 0x80)), (U256.and
    (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff), (U256.eqCheck (lowerSame W ctx) 0),
    ((poolSlot ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw
    ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
    0x1c0, 0x5a6bcfda]) rfl (pc := 0x1b84) (nextAt_trie (by decide +kernel))
    (by omega) 6985 rfl fun s687 h687 => ?_
  refine h687.sstore hc (pc := 0x1b85) (nextAt_trie (by decide +kernel)) R.fork R.notStatic
    (by omega) 29085 rfl fun s688 G688 hG688 hG688' h688w => ?_
  have h688 := h688w.world_eq (W' := (worldLower W ctx)) rfl
  refine h688.push hc (pc := 0x1b86) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 29088 (by decide +kernel) rfl fun s689 h689 => ?_
  refine h689.dup hc 7 (v := 0x280) rfl (pc := 0x1b88) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 29091 rfl fun s690 h690 => ?_
  refine h690.bin hc (op := .add) rfl (pc := 0x1b89) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2a0 (by decide +kernel) 29094 rfl fun s691 h691 => ?_
  refine h691.mstore hc (pc := 0x1b8a) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mm29_size ctx)]; decide +kernel) (by omega) 29097
    rfl fun s692 h692m => ?_
  have h692 := h692m.mem_eq (m' := (mm30 W ctx)) rfl
  refine h692.dup hc 5 (v := 0x280) rfl (pc := 0x1b8b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 29100 rfl fun s693 h693 => ?_
  refine h693.mstore hc (pc := 0x1b8c) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mm30_size W ctx)]; decide +kernel) (by omega) 29103
    rfl fun s694 h694m => ?_
  have h694 := h694m.mem_eq (m' := (mm31 W ctx)) rfl
  refine h694.dup hc 7 (v := (U256.signextend 0x2 (cw ctx 0xc4))) rfl (pc := 0x1b8d)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 29106 rfl fun s695 h695 =>
    ?_
  refine h695.push hc (pc := 0x1b8e) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 29109 (by decide +kernel) rfl fun s696 h696 => ?_
  refine h696.binLow hc (op := .signextend) rfl (pc := 0x1b90) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (U256.signextend 0x2 (cw ctx 0xc4))) rfl 29114 rfl fun s697 h697 => ?_
  refine h697.push0 hc (pc := 0x1b91) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 29116 rfl fun s698 h698 => ?_
  refine h698.mstore hc (pc := 0x1b92) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mm31_size W ctx)]; decide +kernel) (by omega) 29119
    rfl fun s699 h699m => ?_
  have h699 := h699m.mem_eq (m' := (mm32 W ctx)) rfl
  refine h699.push hc (pc := 0x1b93) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 29122 (by decide +kernel) rfl fun s700 h700 => ?_
  refine h700.mstore hc (pc := 0x1b95) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mm32_size W ctx)]; decide +kernel) (by omega) 29125
    rfl fun s701 h701m => ?_
  have h701 := h701m.mem_eq (m' := (mm33 W ctx)) rfl
  refine h701.push hc (pc := 0x1b96) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 29128 (by decide +kernel) rfl fun s702 h702 => ?_
  refine h702.push0 hc (pc := 0x1b98) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 29130 rfl fun s703 h703 => ?_
  refine h703.keccak hc (pc := 0x1b99) (nextAt_trie (by decide +kernel))
    (by rw [(mm33_size W ctx)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (upperSlot ctx) (scratch_hash _ _ _ (mm33_w0 W ctx) (mm33_w20 W ctx)) 29172 rfl fun s704 h704
      => ?_
  refine h704.dup hc 0 (v := (upperSlot ctx)) rfl (pc := 0x1b9a) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 29175 rfl fun s705 h705 => ?_
  refine h705.sload hc (pc := 0x1b9b) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 31275 rfl fun s706 G706 hG706 hG706' h706r => ?_
  have h706 := h706r.top_eq (b := (upperWord W ctx)) rfl
  refine h706.swap hc 0 (S' := [(upperSlot ctx), (upperWord W ctx), 0x0, 0x140, (poolId ctx),
    0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)),
    (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x1b9c)
    (nextAt_trie (by decide +kernel))
    (by omega) 31278 rfl fun s707 h707 => ?_
  refine h707.push hc (pc := 0x1b9d) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffff 31281 (by decide +kernel) rfl fun s708 h708 => ?_
  refine h708.dup hc 2 (v := (upperWord W ctx)) rfl (pc := 0x1bae)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 31284 rfl fun s709 h709 =>
    ?_
  refine h709.bin hc (op := .and) rfl (pc := 0x1baf) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (upperWord W ctx) 0xffffffffffffffffffffffffffffffff) rfl 31287 rfl fun s710 h710 =>
      ?_
  exact k _ _ (by omega) (by omega) h710

/-- Steps 710 to 733 (pc `0x1bb0` to `0x1bbd`, 24 steps, 89 gas). -/
theorem tb5 {s : Frame.State} {G : Nat} (R : Req ctx) (T : TickFacts W ctx)
    (h710 : Sh (worldLower W ctx) s [(U256.and (upperWord W ctx)
      0xffffffffffffffffffffffffffffffff), (upperSlot ctx), (upperWord W ctx), 0x0, 0x140, (poolId
      ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx
      0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm33 W ctx) G 31287)
    (hg : 31376 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh (worldLower W ctx) s' [(upperGross W ctx), (U256.and
      (upperWord W ctx) 0xffffffffffffffffffffffffffffffff), (upperSlot ctx), (upperWord W ctx),
      0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
      (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0,
      0x5a6bcfda]
      (mm33 W ctx) G' 31376 → Reach ⟨0x1bbd, ctx, s'⟩ P) :
    Reach ⟨0x1bb0, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h710.push hc (pc := 0x1bb0) [0x1b, 0xbc] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1bbc 31290 (by decide +kernel) rfl fun s711 h711 => ?_
  refine h711.dup hc 11 (v := (U256.signextend 0xf (cw ctx 0xe4))) rfl (pc := 0x1bb3)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 31293 rfl fun s712 h712 =>
    ?_
  refine h712.push hc (pc := 0x1bb4) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xf 31296 (by decide +kernel) rfl fun s713 h713 => ?_
  refine h713.binLow hc (op := .signextend) rfl (pc := 0x1bb6) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))) rfl 31301 rfl fun s714 h714 => ?_
  refine h714.dup hc 2 (v := (U256.and (upperWord W ctx) 0xffffffffffffffffffffffffffffffff)) rfl
    (pc := 0x1bb7) (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 31304 rfl
    fun s715 h715 => ?_
  refine h715.push hc (pc := 0x1bb8) [0x45, 0x6e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x456e 31307 (by decide +kernel) rfl fun s716 h716 => ?_
  refine h716.jump hc (pc := 0x1bbb) (jumpAt_trie (by decide +kernel)) jd456e (by omega) 0x456e
    31315 (by decide +kernel) rfl fun s717 h717 => ?_
  refine h717.jumpdest hc (pc := 0x456e) (jumpAt_trie (by decide +kernel)) (by omega) 31316 rfl fun
    s718 h718 => ?_
  refine h718.swap hc 0 (S' := [(U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))),
    (U256.and (upperWord W ctx) 0xffffffffffffffffffffffffffffffff), 0x1bbc, (U256.and (upperWord W
    ctx) 0xffffffffffffffffffffffffffffffff), (upperSlot ctx), (upperWord W ctx), 0x0, 0x140,
    (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw
    ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x456f)
    (nextAt_trie (by decide +kernel))
    (by omega) 31319 rfl fun s719 h719 => ?_
  refine h719.push hc (pc := 0x4570) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffff 31322 (by decide +kernel) rfl fun s720 h720 => ?_
  refine h720.swap hc 0 (S' := [(U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))),
    0xffffffffffffffffffffffffffffffff, (U256.and (upperWord W ctx)
    0xffffffffffffffffffffffffffffffff), 0x1bbc, (U256.and (upperWord W ctx)
    0xffffffffffffffffffffffffffffffff), (upperSlot ctx), (upperWord W ctx), 0x0, 0x140, (poolId
    ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx
    0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x4581)
    (nextAt_trie (by decide +kernel))
    (by omega) 31325 rfl fun s721 h721 => ?_
  refine h721.push hc (pc := 0x4582) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xf 31328 (by decide +kernel) rfl fun s722 h722 => ?_
  refine h722.binLow hc (op := .signextend) rfl (pc := 0x4584) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0xf (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4)))) rfl 31333 rfl
      fun s723 h723 => ?_
  refine h723.swap hc 1 (S' := [(U256.and (upperWord W ctx) 0xffffffffffffffffffffffffffffffff),
    0xffffffffffffffffffffffffffffffff, (U256.signextend 0xf (U256.signextend 0xf (U256.signextend
    0xf (cw ctx 0xe4)))), 0x1bbc, (U256.and (upperWord W ctx) 0xffffffffffffffffffffffffffffffff),
    (upperSlot ctx), (upperWord W ctx), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0,
    (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2
    (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x4585) (nextAt_trie (by decide +kernel))
    (by omega) 31336 rfl fun s724 h724 => ?_
  refine h724.bin hc (op := .and) rfl (pc := 0x4586) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (U256.and (upperWord W ctx) 0xffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffff) rfl 31339 rfl fun s725 h725 => ?_
  refine h725.bin hc (op := .add) rfl (pc := 0x4587) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (upperGross W ctx) rfl 31342 rfl fun s726 h726 => ?_
  refine h726.swap hc 0 (S' := [0x1bbc, (upperGross W ctx), (U256.and (upperWord W ctx)
    0xffffffffffffffffffffffffffffffff), (upperSlot ctx), (upperWord W ctx), 0x0, 0x140, (poolId
    ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx
    0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x4588)
    (nextAt_trie (by decide +kernel))
    (by omega) 31345 rfl fun s727 h727 => ?_
  refine h727.dup hc 1 (v := (upperGross W ctx)) rfl (pc := 0x4589)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 31348 rfl fun s728 h728 =>
    ?_
  refine h728.push hc (pc := 0x458a) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 31351 (by decide +kernel) rfl fun s729 h729 => ?_
  refine h729.shrv hc (pc := 0x458c) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    ((upperGross W ctx) >>> U256.toNat 0x80) rfl 31354 rfl fun s730 h730 => ?_
  refine h730.push hc (pc := 0x458d) [0x45, 0x92] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4592 31357 (by decide +kernel) rfl fun s731 h731 => ?_
  refine (h731.snd_eq T.upperGrossFits).jumpi_fall hc (pc := 0x4590)
    (jumpAt_trie (by decide +kernel)) (by omega) 31367 rfl fun s732 h732 => ?_
  refine h732.jump hc (pc := 0x4591) (jumpAt_trie (by decide +kernel)) jd1bbc (by omega) 0x1bbc
    31375 (by decide +kernel) rfl fun s733 h733 => ?_
  refine h733.jumpdest hc (pc := 0x1bbc) (jumpAt_trie (by decide +kernel)) (by omega) 31376 rfl fun
    s734 h734 => ?_
  exact k _ _ (by omega) (by omega) h734

/-- Steps 734 to 757 (pc `0x1bbd` to `0x1bea`, 24 steps, 81 gas). -/
theorem tb6 {s : Frame.State} {G : Nat} (R : Req ctx) (T : TickFacts W ctx)
    (h734 : Sh (worldLower W ctx) s [(upperGross W ctx), (U256.and (upperWord W ctx)
      0xffffffffffffffffffffffffffffffff), (upperSlot ctx), (upperWord W ctx), 0x0, 0x140, (poolId
      ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx
      0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm33 W ctx) G 31376)
    (hg : 31457 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh (worldLower W ctx) s' [(upperSlot ctx), (upperGross W
      ctx), (upperNet W ctx), (U256.eqCheck (upperSame W ctx) 0), 0x0, 0x140, (poolId ctx), 0x280,
      0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)),
      (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm33 W ctx) G' 31457 → Reach ⟨0x1bea, ctx, s'⟩ P) :
    Reach ⟨0x1bbd, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h734.swap hc 0 (S' := [(U256.and (upperWord W ctx) 0xffffffffffffffffffffffffffffffff),
    (upperGross W ctx), (upperSlot ctx), (upperWord W ctx), 0x0, 0x140, (poolId ctx), 0x280, 0x164,
    0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend
    0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x1bbd)
    (nextAt_trie (by decide +kernel))
    (by omega) 31379 rfl fun s735 h735 => ?_
  refine h735.un hc (op := .iszero) rfl (pc := 0x1bbe) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.eqCheck (U256.and (upperWord W ctx) 0xffffffffffffffffffffffffffffffff) 0) rfl 31382 rfl
      fun s736 h736 => ?_
  refine h736.swap hc 2 (S' := [(upperWord W ctx), (upperGross W ctx), (upperSlot ctx),
    (U256.eqCheck (U256.and (upperWord W ctx) 0xffffffffffffffffffffffffffffffff) 0), 0x0, 0x140,
    (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw
    ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x1bbf)
    (nextAt_trie (by decide +kernel))
    (by omega) 31385 rfl fun s737 h737 => ?_
  refine h737.dup hc 3 (v := (U256.eqCheck (U256.and (upperWord W ctx)
    0xffffffffffffffffffffffffffffffff) 0)) rfl (pc := 0x1bc0) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 31388 rfl fun s738 h738 => ?_
  refine h738.push hc (pc := 0x1bc1) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffff 31391 (by decide +kernel) rfl fun s739 h739 => ?_
  refine h739.dup hc 3 (v := (upperGross W ctx)) rfl (pc := 0x1bd2)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 31394 rfl fun s740 h740 =>
    ?_
  refine h740.bin hc (op := .and) rfl (pc := 0x1bd3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (upperGross W ctx) 0xffffffffffffffffffffffffffffffff) rfl 31397 rfl fun s741 h741 =>
      ?_
  refine h741.un hc (op := .iszero) rfl (pc := 0x1bd4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.eqCheck (U256.and (upperGross W ctx) 0xffffffffffffffffffffffffffffffff) 0) rfl 31400 rfl
      fun s742 h742 => ?_
  refine h742.bin hc (op := .eq) rfl (pc := 0x1bd5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (upperSame W ctx) rfl 31403 rfl fun s743 h743 => ?_
  refine h743.un hc (op := .iszero) rfl (pc := 0x1bd6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.eqCheck (upperSame W ctx) 0) rfl 31406 rfl fun s744 h744 => ?_
  refine h744.swap hc 3 (S' := [(U256.eqCheck (U256.and (upperWord W ctx)
    0xffffffffffffffffffffffffffffffff) 0), (upperWord W ctx), (upperGross W ctx), (upperSlot ctx),
    (U256.eqCheck (upperSame W ctx) 0), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0,
    (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2
    (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x1bd7) (nextAt_trie (by decide +kernel))
    (by omega) 31409 rfl fun s745 h745 => ?_
  refine h745.push hc (pc := 0x1bd8) [0x1d, 0xc1] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1dc1 31412 (by decide +kernel) rfl fun s746 h746 => ?_
  refine (h746.snd_eq T.upperGrossBefore).jumpi_fall hc (pc := 0x1bdb)
    (jumpAt_trie (by decide +kernel)) (by omega) 31422 rfl fun s747 h747 => ?_
  refine h747.jumpdest hc (pc := 0x1bdc) (jumpAt_trie (by decide +kernel)) (by omega) 31423 rfl fun
    s748 h748 => ?_
  refine h748.dup hc 11 (v := (U256.signextend 0xf (cw ctx 0xe4))) rfl (pc := 0x1bdd)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 31426 rfl fun s749 h749 =>
    ?_
  refine h749.push hc (pc := 0x1bde) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xf 31429 (by decide +kernel) rfl fun s750 h750 => ?_
  refine h750.binLow hc (op := .signextend) rfl (pc := 0x1be0) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))) rfl 31434 rfl fun s751 h751 => ?_
  refine h751.swap hc 0 (S' := [(upperWord W ctx), (U256.signextend 0xf (U256.signextend 0xf (cw
    ctx 0xe4))), (upperGross W ctx), (upperSlot ctx), (U256.eqCheck (upperSame W ctx) 0), 0x0,
    0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend
    0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl
    (pc := 0x1be1) (nextAt_trie (by decide +kernel))
    (by omega) 31437 rfl fun s752 h752 => ?_
  refine h752.push hc (pc := 0x1be2) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 31440 (by decide +kernel) rfl fun s753 h753 => ?_
  refine h753.sar hc (pc := 0x1be4) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    (U256.arithmeticShiftRight (upperWord W ctx) (U256.toNat 0x80)) rfl 31443 rfl fun s754 h754 =>
      ?_
  refine h754.push hc (pc := 0x1be5) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xf 31446 (by decide +kernel) rfl fun s755 h755 => ?_
  refine h755.binLow hc (op := .signextend) rfl (pc := 0x1be7) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0xf (U256.arithmeticShiftRight (upperWord W ctx) (U256.toNat 0x80))) rfl 31451
      rfl fun s756 h756 => ?_
  refine h756.bin hc (op := .sub) rfl (pc := 0x1be8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (upperNet W ctx) rfl 31454 rfl fun s757 h757 => ?_
  refine h757.swap hc 1 (S' := [(upperSlot ctx), (upperGross W ctx), (upperNet W ctx),
    (U256.eqCheck (upperSame W ctx) 0), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0,
    (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2
    (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x1be9) (nextAt_trie (by decide +kernel))
    (by omega) 31457 rfl fun s758 h758 => ?_
  exact k _ _ (by omega) (by omega) h758

end Blanc.Lift.UniswapV4.PoolManager.GasModify
