import Blanc.Lift.UniswapV4.PoolManager.GasModifyTicksKit

/-!
# W12: the manager's `modifyLiquidity`, steps 758 to 799 of the walk (generated)

The per-step lines of the pool manager's `modifyLiquidity` for a removal with no hook,
for a delta that is not zero, from pc `0x1bea` to pc `0x1c5e` (42 own steps, 22235 gas with every
storage access priced at its worst case), written by `hgen.py`/`hmk2.py` from an independent
symbolic trace of the deployed bytes (see `GasModifyKit.lean`). The kernel checks every decode
(through the certified trie), word and
charge; the generator is not trusted.
-/

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- Steps 758 to 781 (pc `0x1bea` to `0x1c46`, 24 steps, 22175 gas):
`SSTORE`. -/
theorem tb7 {s : Frame.State} {G : Nat} (R : Req ctx) (T : TickFacts W ctx)
    (h758 : Sh (worldLower W ctx) s [(upperSlot ctx), (upperGross W ctx), (upperNet W ctx),
      (U256.eqCheck (upperSame W ctx) 0), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0,
      (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend
      0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm33 W ctx) G 31457)
    (hg : 53632 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 22100 → Sh (worldTicks W ctx) s' [0x280, 0x60, (U256.and
      (upperGross W ctx) 0xffffffffffffffffffffffffffffffff), (U256.eqCheck (upperSame W ctx) 0),
      0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
      (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0,
      0x5a6bcfda]
      (mm33 W ctx) G' 53632 → Reach ⟨0x1c46, ctx, s'⟩ P) :
    Reach ⟨0x1bea, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h758.push hc (pc := 0x1bea) [0x7f, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x7fffffffffffffffffffffffffffffff 31460 (by decide +kernel) rfl fun s759 h759 => ?_
  refine h759.dup hc 3 (v := (upperNet W ctx)) rfl (pc := 0x1bfb) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 31463 rfl fun s760 h760 => ?_
  refine h760.bin hc (op := .sgt) rfl (pc := 0x1bfc) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.sgtCheck (upperNet W ctx) 0x7fffffffffffffffffffffffffffffff) rfl 31466 rfl fun s761 h761
      => ?_
  refine h761.push hc (pc := 0x1bfd) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffff80000000000000000000000000000000 31469 (by decide +kernel)
      rfl fun s762 h762 => ?_
  refine h762.dup hc 4 (v := (upperNet W ctx)) rfl (pc := 0x1c1e) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 31472 rfl fun s763 h763 => ?_
  refine h763.bin hc (op := .slt) rfl (pc := 0x1c1f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.sltCheck (upperNet W ctx)
      0xffffffffffffffffffffffffffffffff80000000000000000000000000000000) rfl 31475 rfl fun s764
      h764 => ?_
  refine h764.bin hc (op := .or) rfl (pc := 0x1c20) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (upperNetOut W ctx) rfl 31478 rfl fun s765 h765 => ?_
  refine h765.push hc (pc := 0x1c21) [0x1d, 0x94] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1d94 31481 (by decide +kernel) rfl fun s766 h766 => ?_
  refine (h766.snd_eq T.upperNetFits).jumpi_fall hc (pc := 0x1c24)
    (jumpAt_trie (by decide +kernel)) (by omega) 31491 rfl fun s767 h767 => ?_
  refine h767.dup hc 2 (v := (upperNet W ctx)) rfl (pc := 0x1c25) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 31494 rfl fun s768 h768 => ?_
  refine h768.push hc (pc := 0x1c26) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffff 31497 (by decide +kernel) rfl fun s769 h769 => ?_
  refine h769.swap hc 3 (S' := [(upperNet W ctx), (upperNet W ctx), (upperSlot ctx), (upperGross W
    ctx), 0xffffffffffffffffffffffffffffffff, (U256.eqCheck (upperSame W ctx) 0), 0x0, 0x140,
    (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw
    ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x1c37)
    (nextAt_trie (by decide +kernel))
    (by omega) 31500 rfl fun s770 h770 => ?_
  refine h770.pop hc (pc := 0x1c38) (nextAt_trie (by decide +kernel)) (by omega) 31502 rfl fun s771
    h771 => ?_
  refine h771.push hc (pc := 0x1c39) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 31505 (by decide +kernel) rfl fun s772 h772 => ?_
  refine h772.shl hc (pc := 0x1c3b) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    ((upperNet W ctx) <<< U256.toNat 0x80) rfl 31508 rfl fun s773 h773 => ?_
  refine h773.dup hc 3 (v := 0xffffffffffffffffffffffffffffffff) rfl (pc := 0x1c3c)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 31511 rfl fun s774 h774 =>
    ?_
  refine h774.dup hc 3 (v := (upperGross W ctx)) rfl (pc := 0x1c3d)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 31514 rfl fun s775 h775 =>
    ?_
  refine h775.bin hc (op := .and) rfl (pc := 0x1c3e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (upperGross W ctx) 0xffffffffffffffffffffffffffffffff) rfl 31517 rfl fun s776 h776 =>
      ?_
  refine h776.bin hc (op := .or) rfl (pc := 0x1c3f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.or (U256.and (upperGross W ctx) 0xffffffffffffffffffffffffffffffff) ((upperNet W ctx) <<<
      U256.toNat 0x80)) rfl 31520 rfl fun s777 h777 => ?_
  refine h777.swap hc 0 (S' := [(upperSlot ctx), (U256.or (U256.and (upperGross W ctx)
    0xffffffffffffffffffffffffffffffff) ((upperNet W ctx) <<< U256.toNat 0x80)), (upperGross W
    ctx), 0xffffffffffffffffffffffffffffffff, (U256.eqCheck (upperSame W ctx) 0), 0x0, 0x140,
    (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw
    ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]) rfl (pc := 0x1c40)
    (nextAt_trie (by decide +kernel))
    (by omega) 31523 rfl fun s778 h778 => ?_
  refine h778.sstore hc (pc := 0x1c41) (nextAt_trie (by decide +kernel)) R.fork R.notStatic
    (by omega) 53623 rfl fun s779 G779 hG779 hG779' h779w => ?_
  have h779 := h779w.world_eq (W' := (worldTicks W ctx)) rfl
  refine h779.bin hc (op := .and) rfl (pc := 0x1c42) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (upperGross W ctx) 0xffffffffffffffffffffffffffffffff) rfl 53626 rfl fun s780 h780 =>
      ?_
  refine h780.push hc (pc := 0x1c43) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 53629 (by decide +kernel) rfl fun s781 h781 => ?_
  refine h781.dup hc 6 (v := 0x280) rfl (pc := 0x1c45) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 53632 rfl fun s782 h782 => ?_
  exact k _ _ (by omega) (by omega) h782

/-- Steps 782 to 799 (pc `0x1c46` to `0x1c5e`, 18 steps, 60 gas):
2 `MSTORE`, `MLOAD`. -/
theorem tb8 {s : Frame.State} {G : Nat} (R : Req ctx) (T : TickFacts W ctx)
    (h782 : Sh (worldTicks W ctx) s [0x280, 0x60, (U256.and (upperGross W ctx)
      0xffffffffffffffffffffffffffffffff), (U256.eqCheck (upperSame W ctx) 0), 0x0, 0x140, (poolId
      ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx
      0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm33 W ctx) G 53632)
    (hg : 53692 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 0 → Sh (worldTicks W ctx) s' [0x1c85, (U256.eqCheck (lowerSame
      W ctx) 0), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
      (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0,
      0x5a6bcfda]
      (mm35 W ctx) G' 53692 → Reach ⟨0x1c5e, ctx, s'⟩ P) :
    Reach ⟨0x1c46, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h782.bin hc (op := .add) rfl (pc := 0x1c46) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2e0 (by decide +kernel) 53635 rfl fun s783 h783 => ?_
  refine h783.mstore hc (pc := 0x1c47) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mm33_size W ctx)]; decide +kernel) (by omega) 53638
    rfl fun s784 h784m => ?_
  have h784 := h784m.mem_eq (m' := (mm34 W ctx)) rfl
  refine h784.push hc (pc := 0x1c48) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 53641 (by decide +kernel) rfl fun s785 h785 => ?_
  refine h785.dup hc 5 (v := 0x280) rfl (pc := 0x1c4a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 53644 rfl fun s786 h786 => ?_
  refine h786.bin hc (op := .add) rfl (pc := 0x1c4b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2c0 (by decide +kernel) 53647 rfl fun s787 h787 => ?_
  refine h787.mstore hc (pc := 0x1c4c) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(mm34_size W ctx)]; decide +kernel) (by omega) 53650
    rfl fun s788 h788m => ?_
  have h788 := h788m.mem_eq (m' := (mm35 W ctx)) rfl
  refine h788.push0 hc (pc := 0x1c4d) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 53652 rfl fun s789 h789 => ?_
  refine h789.dup hc 8 (v := (U256.signextend 0xf (cw ctx 0xe4))) rfl (pc := 0x1c4e)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 53655 rfl fun s790 h790 =>
    ?_
  refine h790.push hc (pc := 0x1c4f) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xf 53658 (by decide +kernel) rfl fun s791 h791 => ?_
  refine h791.binLow hc (op := .signextend) rfl (pc := 0x1c51) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))) rfl 53663 rfl fun s792 h792 => ?_
  refine h792.bin hc (op := .slt) rfl (pc := 0x1c52) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))) 0x0) rfl 53666 rfl fun
      s793 h793 => ?_
  refine h793.un hc (op := .iszero) rfl (pc := 0x1c53) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.eqCheck (U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))) 0x0) 0)
      rfl 53669 rfl fun s794 h794 => ?_
  refine h794.push hc (pc := 0x1c54) [0x1c, 0xa1] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1ca1 53672 (by decide +kernel) rfl fun s795 h795 => ?_
  refine (h795.snd_eq T.deltaNegative).jumpi_fall hc (pc := 0x1c57)
    (jumpAt_trie (by decide +kernel)) (by omega) 53682 rfl fun s796 h796 => ?_
  refine h796.jumpdest hc (pc := 0x1c58) (jumpAt_trie (by decide +kernel)) (by omega) 53683 rfl fun
    s797 h797 => ?_
  refine h797.dup hc 3 (v := 0x280) rfl (pc := 0x1c59) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 53686 rfl fun s798 h798 => ?_
  refine h798.mload hc (pc := 0x1c5a) (nextAt_trie (by decide +kernel))
    (by rw [(mm35_size W ctx)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (U256.eqCheck (lowerSame W ctx) 0) (mm35_w280 W ctx) 53689 rfl fun s799 h799 => ?_
  refine h799.push hc (pc := 0x1c5b) [0x1c, 0x85] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1c85 53692 (by decide +kernel) rfl fun s800 h800 => ?_
  exact k _ _ (by omega) (by omega) h800

end Blanc.Lift.UniswapV4.PoolManager.GasModify
