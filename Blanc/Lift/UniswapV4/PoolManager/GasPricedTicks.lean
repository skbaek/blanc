import Blanc.Lift.GasWalkPriced
import Blanc.Lift.UniswapV4.PoolManager.GasModifyTicksA
import Blanc.Lift.UniswapV4.PoolManager.GasModifyTicksB

/-!
# W12: the two tick updates of a removal, with storage priced by what the walk knows

`ticks_walk` (`GasModifyTicks.lean`) prices the two ticks' first-word writes (`SSTORE` at
`0x1b85` and `0x1c41`) at their worst case, `22100` each. Both words are read just before they are
written (`SLOAD` at `0x1b40` and `0x1b9b`), so the writes are to warm slots, and both words are
nonzero before (`TickFacts.lowerGrossBefore`, `TickFacts.upperGrossBefore`: the tick's gross
liquidity, the word's low half, is not zero). Each write is therefore priced at most `2900`
(`Sh.sstore_warm_nz`), `19200` less.

* `tb0Priced` is `tb0` with the lower read handing on the slot's warmth (`Sh.sload_mark`);
* `tb4Priced` is `tb4` with the lower write priced `2900` and the upper read handing on warmth;
* `tb7Priced` is `tb7` with the upper write priced `2900`.

Each re-priced site raises its start figure by the saving (`Sh.raise`), so every other line of the
old walk is unchanged; `tb4Priced` and `tb7Priced` hand on a start figure `19200` above their own.
`ticks_walk_priced` composes them with the old `tb1`–`tb3`, `tb5`, `tb6`, `tb8` (warmth carried
across them by `Sh.warm`) and lowers the count by the `38400` saved: **15292** from the frame's
entry in place of `53692`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- A tick's first word is not zero when its gross liquidity (the low 128 bits) is not. -/
theorem tickWord_ne_zero {w : U256}
    (h : U256.eqCheck (U256.and w 0xffffffffffffffffffffffffffffffff) 0 = 0x0) : w ≠ 0 := by
  rintro rfl
  exact U256.eqCheck_ne_zero_iff.2 (by decide) h

/-- `tb0` (pc `0x1659` to `0x1b55`, `2213` gas), handing on the lower tick slot's warmth after its
read (`SLOAD` at `0x1b40`). -/
theorem tb0Priced {s : Frame.State} {G : Nat} (R : Req ctx) (T : TickFacts W ctx)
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
      (mm29 ctx) G' 6726 → (ctx.recipient, lowerSlot ctx) ∈ s'.accessedStorageKeys →
      Reach ⟨0x1b55, ctx, s'⟩ P) :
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
  refine h611.sload_mark hc (pc := 0x1b40) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 6720 rfl fun s612 G612 hG612 hG612' h612r hot612 => ?_
  refine Sh.warm (pc' := 0x1b55) (R := fun t => Sh W t [0x1b61, 0xffffffffffffffffffffffffffffffff,
          (lowerWord W ctx), 0x1b7e, (lowerSlot ctx), (U256.signextend 0xf (cw ctx 0xe4)),
          (U256.signextend 0x2 (cw ctx 0xa4)), ((poolSlot ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280,
          0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)),
          (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
    (mm29 ctx) G612 6726) hot612 ?_ ?_
  · intro P' kw
    have h612 := h612r.top_eq (b := (lowerWord W ctx)) rfl
    refine h612.push hc (pc := 0x1b41) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
      (by omega) (of_decide_eq_true rfl)
      0xffffffffffffffffffffffffffffffff 6723 (by decide +kernel) rfl fun s613 h613 => ?_
    refine h613.push hc (pc := 0x1b52) [0x1b, 0x61] (by decide) (nextAt_trie (by decide +kernel))
      (by decide) (by omega) (of_decide_eq_true rfl)
      0x1b61 6726 (by decide +kernel) rfl fun s614 h614 => ?_
    exact kw _ h614
  · intro s614 h614 hot614
    exact k _ _ (by omega) (by omega) h614 hot614

/-- `tb4` (pc `0x1b84` to `0x1bb0`) with the lower tick's first word written to a warm, nonzero
slot (`SSTORE` at `0x1b85`, at most `2900`), so `5105` gas in place of `24305`; the start figure handed
on is raised by the `19200` saved, and the upper tick slot's warmth after its read (`0x1b9b`) is
handed on. -/
theorem tb4Priced {s : Frame.State} {G : Nat} (R : Req ctx) (T : TickFacts W ctx)
    (h686 : Sh W s [(U256.or (U256.and (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff)
      ((lowerNet W ctx) <<< U256.toNat 0x80)), (lowerSlot ctx), (U256.and (lowerGross W ctx)
      0xffffffffffffffffffffffffffffffff), (U256.eqCheck (lowerSame W ctx) 0), ((poolSlot ctx) +
      0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
      (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0,
      0x5a6bcfda]
      (mm29 ctx) G 6982)
    (hot : (ctx.recipient, lowerSlot ctx) ∈ s.accessedStorageKeys)
    (hg : 12087 ≤ G)
    (k : ∀ s' G', G + 19200 ≤ G' → G' ≤ G + 24100 → Sh (worldLower W ctx) s' [(U256.and (upperWord W ctx)
      0xffffffffffffffffffffffffffffffff), (upperSlot ctx), (upperWord W ctx), 0x0, 0x140, (poolId
      ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx
      0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm33 W ctx) G' 31287 → (ctx.recipient, upperSlot ctx) ∈ s'.accessedStorageKeys →
      Reach ⟨0x1bb0, ctx, s'⟩ P) :
    Reach ⟨0x1b84, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine Sh.warm (pc' := 0x1b85) (R := fun t => Sh W t [(lowerSlot ctx), (U256.or (U256.and (lowerGross W ctx)
      0xffffffffffffffffffffffffffffffff) ((lowerNet W ctx) <<< U256.toNat 0x80)), (U256.and
      (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff), (U256.eqCheck (lowerSame W ctx) 0),
      ((poolSlot ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw
      ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
      0x1c0, 0x5a6bcfda]
    (mm29 ctx) G 6985) hot ?_ ?_
  · intro P' kw
    refine h686.swap hc 0 (S' := [(lowerSlot ctx), (U256.or (U256.and (lowerGross W ctx)
      0xffffffffffffffffffffffffffffffff) ((lowerNet W ctx) <<< U256.toNat 0x80)), (U256.and
      (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff), (U256.eqCheck (lowerSame W ctx) 0),
      ((poolSlot ctx) + 0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw
      ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
      0x1c0, 0x5a6bcfda]) rfl (pc := 0x1b84) (nextAt_trie (by decide +kernel))
      (by omega) 6985 rfl fun s687 h687 => kw _ h687
  intro s687 h687 hot687
  refine h687.sstore_warm_nz hc (pc := 0x1b85) (nextAt_trie (by decide +kernel)) R.fork R.notStatic
    hot687 (fun hz => tickWord_ne_zero T.lowerGrossBefore hz.1) (by omega) 9885 rfl
    fun s688 G688 hG688 hG688' h688p => ?_
  have h688w := h688p.raise 19200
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
  refine h705.sload_mark hc (pc := 0x1b9b) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 31275 rfl fun s706 G706 hG706 hG706' h706r hot706 => ?_
  refine Sh.warm (pc' := 0x1bb0) (R := fun t => Sh (worldLower W ctx) t [(U256.and (upperWord W ctx)
          0xffffffffffffffffffffffffffffffff), (upperSlot ctx), (upperWord W ctx), 0x0, 0x140, (poolId
          ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx
          0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
    (mm33 W ctx) G706 31287) hot706 ?_ ?_
  · intro P' kw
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
    exact kw _ h710
  · intro s710 h710 hot710
    exact k _ _ (by omega) (by omega) h710 hot710

/-- `tb7` (pc `0x1bea` to `0x1c46`) with the upper tick's first word written to a warm, nonzero
slot (`SSTORE` at `0x1c41`, at most `2900`), so `2975` gas in place of `22175`; the start figure handed
on is raised by the `19200` saved. -/
theorem tb7Priced {s : Frame.State} {G : Nat} (R : Req ctx) (T : TickFacts W ctx)
    (h758 : Sh (worldLower W ctx) s [(upperSlot ctx), (upperGross W ctx), (upperNet W ctx),
      (U256.eqCheck (upperSame W ctx) 0), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0,
      (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend
      0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm33 W ctx) G 31457)
    (hot : (ctx.recipient, upperSlot ctx) ∈ s.accessedStorageKeys)
    (hg : 34432 ≤ G)
    (k : ∀ s' G', G + 19200 ≤ G' → G' ≤ G + 22100 → Sh (worldTicks W ctx) s' [0x280, 0x60, (U256.and
      (upperGross W ctx) 0xffffffffffffffffffffffffffffffff), (U256.eqCheck (upperSame W ctx) 0),
      0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
      (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0,
      0x5a6bcfda]
      (mm33 W ctx) G' 53632 → Reach ⟨0x1c46, ctx, s'⟩ P) :
    Reach ⟨0x1bea, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine Sh.warm (pc' := 0x1c41) (R := fun t => Sh (worldLower W ctx) t [(upperSlot ctx), (U256.or (U256.and (upperGross W ctx)
      0xffffffffffffffffffffffffffffffff) ((upperNet W ctx) <<< U256.toNat 0x80)), (upperGross W
      ctx), 0xffffffffffffffffffffffffffffffff, (U256.eqCheck (upperSame W ctx) 0), 0x0, 0x140,
      (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw
      ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
    (mm33 W ctx) G 31523) hot ?_ ?_
  · intro P' kw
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
      (by omega) 31523 rfl fun s778 h778 => kw _ h778
  intro s778 h778 hot778
  refine h778.sstore_warm_nz hc (pc := 0x1c41) (nextAt_trie (by decide +kernel)) R.fork R.notStatic
    hot778 (fun hz => tickWord_ne_zero T.upperGrossBefore hz.1) (by omega) 34423 rfl
    fun s779 G779 hG779 hG779' h779p => ?_
  have h779w := h779p.raise 19200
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

/-- **The two tick updates of a removal, priced by what the walk knows** (pc `0x1659` to `0x1c5e`,
at most `10779` gas, `15292` from the frame's entry): `ticks_walk` with both ticks' first-word
writes priced `2900` (warm: read just before; nonzero: `TickFacts`), in place of `22100`. -/
theorem ticks_walk_priced {s : Frame.State} {G : Nat} (R : Req ctx) (T : TickFacts W ctx)
    (h590 : Sh W s [0x1b25, (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))), 0x0, 0x140,
      (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf
      (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm27 ctx) G 4513)
    (hg : 15292 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 9800 → Sh (worldTicks W ctx) s' [0x1c85, (U256.eqCheck
      (lowerSame W ctx) 0), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw
      ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
      0x1c0, 0x5a6bcfda]
      (mm35 W ctx) G' 15292 → Reach ⟨0x1c5e, ctx, s'⟩ P) :
    Reach ⟨0x1659, ctx, s⟩ P := by
  refine tb0Priced R T h590 (by omega) fun s1 G1 l1 u1 q1 hot1 => ?_
  refine Sh.warm (pc' := 0x1b84) (R := fun t => ∃ G3, G1 ≤ G3 ∧ G3 ≤ G1 ∧
    Sh W t [(U256.or (U256.and (lowerGross W ctx) 0xffffffffffffffffffffffffffffffff)
        ((lowerNet W ctx) <<< U256.toNat 0x80)), (lowerSlot ctx), (U256.and (lowerGross W ctx)
        0xffffffffffffffffffffffffffffffff), (U256.eqCheck (lowerSame W ctx) 0), ((poolSlot ctx) +
        0x4), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)),
        (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0,
        0x5a6bcfda]
      (mm29 ctx) G3 6982) hot1 ?_ ?_
  · intro P' kw
    refine tb1 R T q1 (by omega) fun s2 G2 l2 u2 q2 => ?_
    refine tb2 R T q2 (by omega) fun s3 G3 l3 u3 q3 => ?_
    refine tb3 R T q3 (by omega) fun s4 G4 l4 u4 q4 => ?_
    exact kw _ ⟨G4, by omega, by omega, q4⟩
  rintro s4 ⟨G4, l4, u4, q4⟩ hot4
  refine tb4Priced R T q4 hot4 (by omega) fun s5 G5 l5 u5 q5 hot5 => ?_
  refine Sh.warm (pc' := 0x1bea) (R := fun t => ∃ G7, G5 ≤ G7 ∧ G7 ≤ G5 ∧
    Sh (worldLower W ctx) t [(upperSlot ctx), (upperGross W ctx), (upperNet W ctx),
        (U256.eqCheck (upperSame W ctx) 0), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0,
        (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend
        0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm33 W ctx) G7 31457) hot5 ?_ ?_
  · intro P' kw
    refine tb5 R T q5 (by omega) fun s6 G6 l6 u6 q6 => ?_
    refine tb6 R T q6 (by omega) fun s7 G7 l7 u7 q7 => ?_
    exact kw _ ⟨G7, by omega, by omega, q7⟩
  rintro s7 ⟨G7, l7, u7, q7⟩ hot7
  refine tb7Priced R T q7 hot7 (by omega) fun s8 G8 l8 u8 q8 => ?_
  refine tb8 R T q8 (by omega) fun s9 G9 l9 u9 q9 => ?_
  exact k _ _ (by omega) (by omega) (q9.lower (d := 38400) (by omega))

end Blanc.Lift.UniswapV4.PoolManager.GasModify
