import Blanc.Lift.GasWalkPriced
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityPosition

/-!
# One position-liquidity write, re-priced (demonstration for the priced storage combinators)

The deployed `modifyLiquidity` position update at `0x1aa2` (`positionUpdate_store` in
`ModifyLiquidityPosition.lean`) reads the position word (`SLOAD` at `0x1ac6`), packs the new low
half with its high half, and writes it back (`SSTORE` at `0x1aca`). The walk there prices the
read cold (`2100`) and the write at its worst case (`22100`): `24230` for the stretch.

Here the same stretch is walked with the priced combinators, changing three lines of that walk:

* the read is `Sh.sload_mark` (same numeral; the continuation also gets the key's warmth);
* the three word steps between are wrapped in `Sh.warm`, which carries the warmth across them;
* the write is `Sh.sstore_warm_nz` with numeral `2900` in place of `Sh.sstore` with `22100`,
  under the fact that the position word is nonzero before the write (a removal from a position
  with liquidity).

The stretch then counts `5030` instead of `24230`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- **The position word's write-back, priced by what the walk knows**: `5030` gas from `0x1aa2`
to `0x173e` when the position word is nonzero, in place of `24230`. -/
theorem positionUpdate_store_priced {s : Frame.State}
    {m : Memory} {G c : Nat} {new slot up d pid tp off len in0 lo in1 : U256}
    (R : Req ctx)
    (h : Sh W s (new :: mask128W :: positionFeeStack (sget W ctx slot) slot up d pid tp off len in0 lo in1) m G c)
    (held : sget W ctx slot ≠ 0)
    (gas : c + 5030 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 4900 →
      Sh (sstoreWorld W ctx.recipient slot (positionLiquidityStoreWord (sget W ctx slot) new))
        t (positionFeeStack (sget W ctx slot) slot up d pid tp off len in0 lo in1) m G' (c + 5030) →
      Reach ⟨0x173e, ctx, t⟩ P) :
    Reach ⟨0x1aa2, ctx, s⟩ P := by
  have hc := R.code
  let old := sget W ctx slot
  refine h.jumpdest hc (pc := 0x1aa2) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.bin hc (pc := 0x1aa3) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 20 < 1024; decide) (new.and mask128W) rfl
    (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x1aa4)
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by change 21 < 1024; decide) highMask128W (c + 7) rfl (by omega) fun _ h7 => ?_
  refine h7.dup hc (pc := 0x1ac5) 4 (v := slot) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 22 < 1024; decide) (c + 10) (by omega) fun _ h10 => ?_
  -- changed: `Sh.sload` → `Sh.sload_mark` (same numeral; one more binder, the key's warmth)
  refine h10.sload_mark hc (pc := 0x1ac6) (nextAt_trie (by decide +kernel)) R.fork
    (by omega) (by change 22 < 1024; decide) (c + 2110) (by omega)
    fun _ G1 lower1 upper1 h2110 hot => ?_
  -- changed: the three word steps are wrapped in `Sh.warm`, which hands on the warmth
  refine Sh.warm hot (fun kw =>
    h2110.bin hc (pc := 0x1ac7) (op := .and) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by change 21 < 1024; decide) (old.and highMask128W) rfl
      (c + 2113) (by omega) fun _ h2113 =>
    h2113.bin hc (pc := 0x1ac8) (op := .or) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by change 20 < 1024; decide) (positionLiquidityStoreWord old new) rfl
      (c + 2116) (by omega) fun _ h2116 =>
    h2116.dup hc (pc := 0x1ac9) 3 (v := slot) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by change 21 < 1024; decide) (c + 2119) (by omega) kw)
    fun _ h2119 hot' => ?_
  -- changed: `Sh.sstore … 22100` → `Sh.sstore_warm_nz … hot' nz … 2900`
  refine h2119.sstore_warm_nz hc (pc := 0x1aca) (nextAt_trie (by decide +kernel)) R.fork R.notStatic
    hot' (fun hz => held hz.1) (by omega) (c + 5019) (by omega) fun _ G2 lower2 upper2 h5019 => ?_
  refine h5019.push hc (pc := 0x1acb) [0x17, 0x3e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 20 < 1024; decide) 0x173e
    (c + 5022) rfl (by omega) fun _ h5022 => ?_
  exact h5022.jump hc (pc := 0x1ace) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x173e (c + 5030) rfl (by omega) fun t ready =>
      k t G2 (lower1.trans lower2) (by omega) ready

end Blanc.Lift.UniswapV4.PoolManager.GasModify
