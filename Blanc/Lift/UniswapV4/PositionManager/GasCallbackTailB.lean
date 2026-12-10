import Blanc.Lift.UniswapV4.PositionManager.GasCallbackKit

/-!
# W12: `unlockCallback(bytes)`, the call data of `modifyLiquidity`

The modify parameters (the record's two ticks, the negated amount, the token as salt) are
written at `0x1c0`, and the call data of the manager's `modifyLiquidity` is built at `0x240`: the
selector, the pool key's five words, the four parameters, and empty hook data; then the operands
of the `CALL` at pc `0x5791`.

Each theorem carries the walk's state (`Sh`: stack, memory, world, gas spent) over a stretch of
own steps of the deployed position manager, in continuation form. The per-step lines were written
by a script from an independent Python trace of the bytes (pc, opcode, stack and charge at each
step); the kernel checks each decode (through the certified trie of the bytes), word and charge.
Words the path does not fix are the fields of `v` (`Vals`); a storage read is priced cold
(`Sh.sload`).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.GasCallback

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie lockKey managerWord)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World} {v : Vals}

/-- Steps 896 to 919 (pc `0x6d3` to `0x5713`, 24 steps, 85 gas): `MSTORE`. -/
theorem tl10 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 96)
    (h896 : Sh W s [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x1f, 0x80,
      0x1c0, 0x2b5, 0x570d, 0x1c0, 0x5762, 0x120, 0x0, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x204,
      v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      (tm16 m0 v) G 9301)
    (hg : 9386 ≤ G)
    (k : ∀ s', Sh W s' [(v.info >>> U256.toNat 0x8), 0x1c0, 0x5762, 0x120, 0x0, 0x40, (0x0 - v.x),
      v.t, 0x4a73, 0x204, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4,
      0x2, 0x2, 0xe4, 0x91dd7346]
      (tm17 m0 v) G 9386 → Reach ⟨0x5713, ctx, s'⟩ P) :
    Reach ⟨0x6d3, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h896.swap hc 1 (S' := [0x80, 0x1f,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x1c0, 0x2b5, 0x570d,
    0x1c0, 0x5762, 0x120, 0x0, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x204, v.info, 0x435d, v.m0, v.m1,
    0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x6d3)
    (nextAt_trie (by decide +kernel))
    (by omega) 9304 rfl fun s897 h897 => ?_
  refine h897.bin hc (op := .add) rfl (pc := 0x6d4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x9f (by decide +kernel) 9307 rfl fun s898 h898 => ?_
  refine h898.bin hc (op := .and) rfl (pc := 0x6d5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x80 (by decide +kernel) 9310 rfl fun s899 h899 => ?_
  refine h899.dup hc 1 (v := 0x1c0) rfl (pc := 0x6d6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9313 rfl fun s900 h900 => ?_
  refine h900.bin hc (op := .add) rfl (pc := 0x6d7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x240 (by decide +kernel) 9316 rfl fun s901 h901 => ?_
  refine h901.swap hc 0 (S' := [0x1c0, 0x240, 0x2b5, 0x570d, 0x1c0, 0x5762, 0x120, 0x0, 0x40, (0x0
    - v.x), v.t, 0x4a73, 0x204, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x6d8) (nextAt_trie (by decide +kernel))
    (by omega) 9319 rfl fun s902 h902 => ?_
  refine h902.dup hc 1 (v := 0x240) rfl (pc := 0x6d9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9322 rfl fun s903 h903 => ?_
  refine h903.bin hc (op := .lt) rfl (pc := 0x6da) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 9325 rfl fun s904 h904 => ?_
  refine h904.push hc (pc := 0x6db) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 9328 (by decide +kernel) rfl fun s905 h905 => ?_
  refine h905.dup hc 2 (v := 0x240) rfl (pc := 0x6e4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9331 rfl fun s906 h906 => ?_
  refine h906.bin hc (op := .gt) rfl (pc := 0x6e5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 9334 rfl fun s907 h907 => ?_
  refine h907.bin hc (op := .or) rfl (pc := 0x6e6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 9337 rfl fun s908 h908 => ?_
  refine h908.push hc (pc := 0x6e7) [0x06, 0xa9] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x6a9 9340 (by decide +kernel) rfl fun s909 h909 => ?_
  refine h909.jumpi_fall hc (pc := 0x6ea) (jumpAt_trie (by decide +kernel)) (by omega) 9350 rfl fun
    s910 h910 => ?_
  refine h910.push hc (pc := 0x6eb) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 9353 (by decide +kernel) rfl fun s911 h911 => ?_
  refine h911.mstore hc (pc := 0x6ed) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(tm16_size m0 v h0)]; decide +kernel) (by omega) 9356
    rfl fun s912 h912m => ?_
  have h912 := h912m.mem_eq (m' := (tm17 m0 v)) rfl
  refine h912.jump hc (pc := 0x6ee) (jumpAt_trie (by decide +kernel)) jd2b5 (by omega) 0x2b5 9364
    (by decide +kernel) rfl fun s913 h913 => ?_
  refine h913.jumpdest hc (pc := 0x2b5) (jumpAt_trie (by decide +kernel)) (by omega) 9365 rfl fun
    s914 h914 => ?_
  refine h914.jump hc (pc := 0x2b6) (jumpAt_trie (by decide +kernel)) jd570d (by omega) 0x570d 9373
    (by decide +kernel) rfl fun s915 h915 => ?_
  refine h915.jumpdest hc (pc := 0x570d) (jumpAt_trie (by decide +kernel)) (by omega) 9374 rfl fun
    s916 h916 => ?_
  refine h916.push hc (pc := 0x570e) [0x08] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x8 9377 (by decide +kernel) rfl fun s917 h917 => ?_
  refine h917.dup hc 10 (v := v.info) rfl (pc := 0x5710) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9380 rfl fun s918 h918 => ?_
  refine h918.swap hc 0 (S' := [0x8, v.info, 0x1c0, 0x5762, 0x120, 0x0, 0x40, (0x0 - v.x), v.t,
    0x4a73, 0x204, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2,
    0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x5711) (nextAt_trie (by decide +kernel))
    (by omega) 9383 rfl fun s919 h919 => ?_
  refine h919.shr hc (pc := 0x5712) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl) 9386 rfl fun s920 h920 => ?_
  exact k _ h920

/-- Steps 920 to 943 (pc `0x5713` to `0x572f`, 24 steps, 85 gas): 3 `MSTORE`. -/
theorem tl11 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 96)
    (h920 : Sh W s [(v.info >>> U256.toNat 0x8), 0x1c0, 0x5762, 0x120, 0x0, 0x40, (0x0 - v.x), v.t,
      0x4a73, 0x204, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2,
      0x2, 0xe4, 0x91dd7346]
      (tm17 m0 v) G 9386)
    (hg : 9471 ≤ G)
    (k : ∀ s', Sh W s' [0x220, v.t, 0x0, 0x5762, 0x120, 0x1c0, 0x40, (0x0 - v.x), v.t, 0x4a73,
      0x204, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2,
      0xe4, 0x91dd7346]
      (tm20 m0 v) G 9471 → Reach ⟨0x572f, ctx, s'⟩ P) :
    Reach ⟨0x5713, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h920.push hc (pc := 0x5713) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 9389 (by decide +kernel) rfl fun s921 h921 => ?_
  refine h921.binLow hc (op := .signextend) rfl (pc := 0x5715) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (v.info >>> U256.toNat 0x8)) rfl 9394 rfl fun s922 h922 => ?_
  refine h922.dup hc 1 (v := 0x1c0) rfl (pc := 0x5716) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9397 rfl fun s923 h923 => ?_
  refine h923.mstore hc (pc := 0x5717) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm17_size m0 v h0)]; decide +kernel) (by omega) 9403
    rfl fun s924 h924m => ?_
  have h924 := h924m.mem_eq (m' := (tm18 m0 v)) rfl
  refine h924.swap hc 2 (S' := [0x0, 0x5762, 0x120, 0x1c0, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x204,
    v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
    0x91dd7346]) rfl (pc := 0x5718) (nextAt_trie (by decide +kernel))
    (by omega) 9406 rfl fun s925 h925 => ?_
  refine h925.push hc (pc := 0x5719) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 9409 (by decide +kernel) rfl fun s926 h926 => ?_
  refine h926.dup hc 10 (v := v.info) rfl (pc := 0x571b) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9412 rfl fun s927 h927 => ?_
  refine h927.dup hc 1 (v := 0x20) rfl (pc := 0x571c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9415 rfl fun s928 h928 => ?_
  refine h928.shr hc (pc := 0x571d) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl) 9418 rfl fun s929 h929 => ?_
  refine h929.push hc (pc := 0x571e) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 9421 (by decide +kernel) rfl fun s930 h930 => ?_
  refine h930.binLow hc (op := .signextend) rfl (pc := 0x5720) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (v.info >>> U256.toNat 0x20)) rfl 9426 rfl fun s931 h931 => ?_
  refine h931.swap hc 0 (S' := [0x20, (U256.signextend 0x2 (v.info >>> U256.toNat 0x20)), 0x0,
    0x5762, 0x120, 0x1c0, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x204, v.info, 0x435d, v.m0, v.m1, 0x2b5,
    0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x5721)
    (nextAt_trie (by decide +kernel))
    (by omega) 9429 rfl fun s932 h932 => ?_
  refine h932.dup hc 5 (v := 0x1c0) rfl (pc := 0x5722) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9432 rfl fun s933 h933 => ?_
  refine h933.bin hc (op := .add) rfl (pc := 0x5723) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1e0 (by decide +kernel) 9435 rfl fun s934 h934 => ?_
  refine h934.mstore hc (pc := 0x5724) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm18_size m0 v h0)]; decide +kernel) (by omega) 9441
    rfl fun s935 h935m => ?_
  have h935 := h935m.mem_eq (m' := (tm19 m0 v)) rfl
  refine h935.dup hc 5 (v := (0x0 - v.x)) rfl (pc := 0x5725) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9444 rfl fun s936 h936 => ?_
  refine h936.dup hc 5 (v := 0x40) rfl (pc := 0x5726) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9447 rfl fun s937 h937 => ?_
  refine h937.dup hc 5 (v := 0x1c0) rfl (pc := 0x5727) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9450 rfl fun s938 h938 => ?_
  refine h938.bin hc (op := .add) rfl (pc := 0x5728) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x200 (by decide +kernel) 9453 rfl fun s939 h939 => ?_
  refine h939.mstore hc (pc := 0x5729) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm19_size m0 v h0)]; decide +kernel) (by omega) 9459
    rfl fun s940 h940m => ?_
  have h940 := h940m.mem_eq (m' := (tm20 m0 v)) rfl
  refine h940.dup hc 6 (v := v.t) rfl (pc := 0x572a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9462 rfl fun s941 h941 => ?_
  refine h941.push hc (pc := 0x572b) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 9465 (by decide +kernel) rfl fun s942 h942 => ?_
  refine h942.dup hc 5 (v := 0x1c0) rfl (pc := 0x572d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9468 rfl fun s943 h943 => ?_
  refine h943.bin hc (op := .add) rfl (pc := 0x572e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x220 (by decide +kernel) 9471 rfl fun s944 h944 => ?_
  exact k _ h944

/-- Steps 944 to 967 (pc `0x572f` to `0x4408`, 24 steps, 81 gas): 2 `MSTORE`, `MLOAD`. -/
theorem tl12 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 96)
    (h944 : Sh W s [0x220, v.t, 0x0, 0x5762, 0x120, 0x1c0, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x204,
      v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      (tm20 m0 v) G 9471)
    (hg : 9552 ≤ G)
    (k : ∀ s', Sh W s' [0x140, 0x244, 0x444a, 0x1c0, 0x60, 0x244, 0x120, 0x0, 0x204, 0x339, 0x5762,
      0x240, 0x240, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5,
      0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm22 m0 v) G 9552 → Reach ⟨0x4408, ctx, s'⟩ P) :
    Reach ⟨0x572f, ctx, s⟩ P := by
  have hc := R.code
  refine h944.mstore hc (pc := 0x572f) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm20_size m0 v h0)]; decide +kernel) (by omega) 9477
    rfl fun s945 h945m => ?_
  have h945 := h945m.mem_eq (m' := (tm21 m0 v)) rfl
  refine h945.dup hc 4 (v := 0x40) rfl (pc := 0x5730) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9480 rfl fun s946 h946 => ?_
  refine h946.mload hc (pc := 0x5731) (nextAt_trie (by decide +kernel))
    (by rw [(tm21_size m0 v h0)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x240 (tm21_w40 m0 v) 9483 rfl fun s947 h947 => ?_
  refine h947.swap hc 8 (S' := [0x204, 0x0, 0x5762, 0x120, 0x1c0, 0x40, (0x0 - v.x), v.t, 0x4a73,
    0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
    0x91dd7346]) rfl (pc := 0x5732) (nextAt_trie (by decide +kernel))
    (by omega) 9486 rfl fun s948 h948 => ?_
  refine h948.dup hc 9 (v := 0x240) rfl (pc := 0x5733) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9489 rfl fun s949 h949 => ?_
  refine h949.swap hc 4 (S' := [0x1c0, 0x204, 0x0, 0x5762, 0x120, 0x240, 0x40, (0x0 - v.x), v.t,
    0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2,
    0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x5734) (nextAt_trie (by decide +kernel))
    (by omega) 9492 rfl fun s950 h950 => ?_
  refine h950.dup hc 5 (v := 0x240) rfl (pc := 0x5735) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9495 rfl fun s951 h951 => ?_
  refine h951.swap hc 4 (S' := [0x120, 0x1c0, 0x204, 0x0, 0x5762, 0x240, 0x240, 0x40, (0x0 - v.x),
    v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4,
    0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x5736) (nextAt_trie (by decide +kernel))
    (by omega) 9498 rfl fun s952 h952 => ?_
  refine h952.push hc (pc := 0x5737) [0x5a, 0x6b, 0xcf, 0xda, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x5a6bcfda00000000000000000000000000000000000000000000000000000000 9501 (by decide +kernel) rfl
      fun s953 h953 => ?_
  refine h953.dup hc 6 (v := 0x240) rfl (pc := 0x5758) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9504 rfl fun s954 h954 => ?_
  refine h954.mstore hc (pc := 0x5759) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm21_size m0 v h0)]; decide +kernel) (by omega) 9510
    rfl fun s955 h955m => ?_
  have h955 := h955m.mem_eq (m' := (tm22 m0 v)) rfl
  refine h955.push hc (pc := 0x575a) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 9513 (by decide +kernel) rfl fun s956 h956 => ?_
  refine h956.dup hc 6 (v := 0x240) rfl (pc := 0x575c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9516 rfl fun s957 h957 => ?_
  refine h957.bin hc (op := .add) rfl (pc := 0x575d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x244 (by decide +kernel) 9519 rfl fun s958 h958 => ?_
  refine h958.push hc (pc := 0x575e) [0x43, 0xf9] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x43f9 9522 (by decide +kernel) rfl fun s959 h959 => ?_
  refine h959.jump hc (pc := 0x5761) (jumpAt_trie (by decide +kernel)) jd43f9 (by omega) 0x43f9
    9530 (by decide +kernel) rfl fun s960 h960 => ?_
  refine h960.jumpdest hc (pc := 0x43f9) (jumpAt_trie (by decide +kernel)) (by omega) 9531 rfl fun
    s961 h961 => ?_
  refine h961.push hc (pc := 0x43fa) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 9534 (by decide +kernel) rfl fun s962 h962 => ?_
  refine h962.push hc (pc := 0x43fc) [0x03, 0x39] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x339 9537 (by decide +kernel) rfl fun s963 h963 => ?_
  refine h963.swap hc 5 (S' := [0x0, 0x60, 0x244, 0x120, 0x1c0, 0x204, 0x339, 0x5762, 0x240, 0x240,
    0x40, (0x0 - v.x), v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0,
    0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x43ff)
    (nextAt_trie (by decide +kernel))
    (by omega) 9540 rfl fun s964 h964 => ?_
  refine h964.swap hc 3 (S' := [0x1c0, 0x60, 0x244, 0x120, 0x0, 0x204, 0x339, 0x5762, 0x240, 0x240,
    0x40, (0x0 - v.x), v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0,
    0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4400)
    (nextAt_trie (by decide +kernel))
    (by omega) 9543 rfl fun s965 h965 => ?_
  refine h965.push hc (pc := 0x4401) [0x44, 0x4a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x444a 9546 (by decide +kernel) rfl fun s966 h966 => ?_
  refine h966.dup hc 3 (v := 0x244) rfl (pc := 0x4404) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9549 rfl fun s967 h967 => ?_
  refine h967.push hc (pc := 0x4405) [0x01, 0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x140 9552 (by decide +kernel) rfl fun s968 h968 => ?_
  exact k _ h968

/-- Steps 968 to 991 (pc `0x4408` to `0x4426`, 24 steps, 75 gas): 2 `MLOAD`, `MSTORE`. -/
theorem tl13 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 96)
    (h968 : Sh W s [0x140, 0x244, 0x444a, 0x1c0, 0x60, 0x244, 0x120, 0x0, 0x204, 0x339, 0x5762,
      0x240, 0x240, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5,
      0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm22 m0 v) G 9552)
    (hg : 9627 ≤ G)
    (k : ∀ s', Sh W s' [0x264, (U256.and (U256.and v.k1 0xffffffffffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffffffffffff), 0x120, 0x80,
      0xffffffffffffffffffffffffffffffffffffffff, 0x80, 0x244, 0x444a, 0x1c0, 0x60, 0x244, 0x140,
      0x0, 0x204, 0x339, 0x5762, 0x240, 0x240, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x240, v.info,
      0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm23 m0 v) G 9627 → Reach ⟨0x4426, ctx, s'⟩ P) :
    Reach ⟨0x4408, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h968.swap hc 5 (S' := [0x120, 0x244, 0x444a, 0x1c0, 0x60, 0x244, 0x140, 0x0, 0x204, 0x339,
    0x5762, 0x240, 0x240, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5,
    0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4408)
    (nextAt_trie (by decide +kernel))
    (by omega) 9555 rfl fun s969 h969 => ?_
  refine h969.push hc (pc := 0x4409) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 9558 (by decide +kernel) rfl fun s970 h970 => ?_
  refine h970.push hc (pc := 0x440b) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 9561 (by decide +kernel) rfl fun s971 h971 => ?_
  refine h971.push hc (pc := 0x440d) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 9564 (by decide +kernel) rfl fun s972 h972 => ?_
  refine h972.shl hc (pc := 0x440f) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 9567 rfl fun s973 h973 => ?_
  refine h973.bin hc (op := .sub) rfl (pc := 0x4410) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 9570 rfl fun s974 h974 => ?_
  refine h974.push hc (pc := 0x4411) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 9573 (by decide +kernel) rfl fun s975 h975 => ?_
  refine h975.dup hc 0 (v := 0x80) rfl (pc := 0x4413) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9576 rfl fun s976 h976 => ?_
  refine h976.swap hc 2 (S' := [0x120, 0x80, 0xffffffffffffffffffffffffffffffffffffffff, 0x80,
    0x244, 0x444a, 0x1c0, 0x60, 0x244, 0x140, 0x0, 0x204, 0x339, 0x5762, 0x240, 0x240, 0x40, (0x0 -
    v.x), v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4414) (nextAt_trie (by decide +kernel))
    (by omega) 9579 rfl fun s977 h977 => ?_
  refine h977.dup hc 2 (v := 0xffffffffffffffffffffffffffffffffffffffff) rfl (pc := 0x4415)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 9582 rfl fun s978 h978 =>
    ?_
  refine h978.dup hc 1 (v := 0x120) rfl (pc := 0x4416) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9585 rfl fun s979 h979 => ?_
  refine h979.mload hc (pc := 0x4417) (nextAt_trie (by decide +kernel))
    (by rw [(tm22_size m0 v h0)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (U256.and v.k0 0xffffffffffffffffffffffffffffffffffffffff) (tm22_w120 m0 v) 9588 rfl fun s980
      h980 => ?_
  refine h980.bin hc (op := .and) rfl (pc := 0x4418) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (U256.and v.k0 0xffffffffffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffffffffffff) rfl 9591 rfl fun s981 h981 => ?_
  refine h981.dup hc 5 (v := 0x244) rfl (pc := 0x4419) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9594 rfl fun s982 h982 => ?_
  refine h982.mstore hc (pc := 0x441a) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm22_size m0 v h0)]; decide +kernel) (by omega) 9600
    rfl fun s983 h983m => ?_
  have h983 := h983m.mem_eq (m' := (tm23 m0 v)) rfl
  refine h983.dup hc 2 (v := 0xffffffffffffffffffffffffffffffffffffffff) rfl (pc := 0x441b)
    (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 9603 rfl fun s984 h984 =>
    ?_
  refine h984.push hc (pc := 0x441c) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 9606 (by decide +kernel) rfl fun s985 h985 => ?_
  refine h985.dup hc 2 (v := 0x120) rfl (pc := 0x441e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9609 rfl fun s986 h986 => ?_
  refine h986.bin hc (op := .add) rfl (pc := 0x441f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x140 (by decide +kernel) 9612 rfl fun s987 h987 => ?_
  refine h987.mload hc (pc := 0x4420) (nextAt_trie (by decide +kernel))
    (by rw [(tm23_size m0 v h0)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (U256.and v.k1 0xffffffffffffffffffffffffffffffffffffffff) (tm23_w140 m0 v) 9615 rfl fun s988
      h988 => ?_
  refine h988.bin hc (op := .and) rfl (pc := 0x4421) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (U256.and v.k1 0xffffffffffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffffffffffff) rfl 9618 rfl fun s989 h989 => ?_
  refine h989.push hc (pc := 0x4422) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 9621 (by decide +kernel) rfl fun s990 h990 => ?_
  refine h990.dup hc 6 (v := 0x244) rfl (pc := 0x4424) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9624 rfl fun s991 h991 => ?_
  refine h991.bin hc (op := .add) rfl (pc := 0x4425) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x264 (by decide +kernel) 9627 rfl fun s992 h992 => ?_
  exact k _ h992

/-- Steps 992 to 1015 (pc `0x4426` to `0x4446`, 24 steps, 84 gas): 3 `MSTORE`, 3 `MLOAD`. -/
theorem tl14 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 96)
    (h992 : Sh W s [0x264, (U256.and (U256.and v.k1 0xffffffffffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffffffffffff), 0x120, 0x80,
      0xffffffffffffffffffffffffffffffffffffffff, 0x80, 0x244, 0x444a, 0x1c0, 0x60, 0x244, 0x140,
      0x0, 0x204, 0x339, 0x5762, 0x240, 0x240, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x240, v.info,
      0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm23 m0 v) G 9627)
    (hg : 9711 ≤ G)
    (k : ∀ s', Sh W s' [(U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.k2))
      0xffffffffffffffffffffffffffffffffffffffff), 0x80, 0x244, 0x444a, 0x1c0, 0x60, 0x244, 0x140,
      0x0, 0x204, 0x339, 0x5762, 0x240, 0x240, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x240, v.info,
      0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm26 m0 v) G 9711 → Reach ⟨0x4446, ctx, s'⟩ P) :
    Reach ⟨0x4426, ctx, s⟩ P := by
  have hc := R.code
  refine h992.mstore hc (pc := 0x4426) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm23_size m0 v h0)]; decide +kernel) (by omega) 9633
    rfl fun s993 h993m => ?_
  have h993 := h993m.mem_eq (m' := (tm24 m0 v)) rfl
  refine h993.push hc (pc := 0x4427) [0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffff 9636 (by decide +kernel) rfl fun s994 h994 => ?_
  refine h994.push hc (pc := 0x442b) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 9639 (by decide +kernel) rfl fun s995 h995 => ?_
  refine h995.dup hc 2 (v := 0x120) rfl (pc := 0x442d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9642 rfl fun s996 h996 => ?_
  refine h996.bin hc (op := .add) rfl (pc := 0x442e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x160 (by decide +kernel) 9645 rfl fun s997 h997 => ?_
  refine h997.mload hc (pc := 0x442f) (nextAt_trie (by decide +kernel))
    (by rw [(tm24_size m0 v h0)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (U256.and (v.k1 >>> U256.toNat 0xa0) 0xffffff) (tm24_w160 m0 v) 9648 rfl fun s998 h998 => ?_
  refine h998.bin hc (op := .and) rfl (pc := 0x4430) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (U256.and (v.k1 >>> U256.toNat 0xa0) 0xffffff) 0xffffff) rfl 9651 rfl fun s999 h999
      => ?_
  refine h999.push hc (pc := 0x4431) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 9654 (by decide +kernel) rfl fun s1000 h1000 => ?_
  refine h1000.dup hc 6 (v := 0x244) rfl (pc := 0x4433) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9657 rfl fun s1001 h1001 => ?_
  refine h1001.bin hc (op := .add) rfl (pc := 0x4434) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x284 (by decide +kernel) 9660 rfl fun s1002 h1002 => ?_
  refine h1002.mstore hc (pc := 0x4435) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm24_size m0 v h0)]; decide +kernel) (by omega) 9666
    rfl fun s1003 h1003m => ?_
  have h1003 := h1003m.mem_eq (m' := (tm25 m0 v)) rfl
  refine h1003.push hc (pc := 0x4436) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 9669 (by decide +kernel) rfl fun s1004 h1004 => ?_
  refine h1004.dup hc 1 (v := 0x120) rfl (pc := 0x4438) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9672 rfl fun s1005 h1005 => ?_
  refine h1005.bin hc (op := .add) rfl (pc := 0x4439) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x180 (by decide +kernel) 9675 rfl fun s1006 h1006 => ?_
  refine h1006.mload hc (pc := 0x443a) (nextAt_trie (by decide +kernel))
    (by rw [(tm25_size m0 v h0)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (U256.signextend 0x2 (v.k1 >>> U256.toNat 0xb8))) (tm25_w180 m0 v) 9678
      rfl fun s1007 h1007 => ?_
  refine h1007.push hc (pc := 0x443b) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 9681 (by decide +kernel) rfl fun s1008 h1008 => ?_
  refine h1008.binLow hc (op := .signextend) rfl (pc := 0x443d) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (U256.signextend 0x2 (U256.signextend 0x2 (v.k1 >>> U256.toNat 0xb8))))
      rfl 9686 rfl fun s1009 h1009 => ?_
  refine h1009.push hc (pc := 0x443e) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 9689 (by decide +kernel) rfl fun s1010 h1010 => ?_
  refine h1010.dup hc 6 (v := 0x244) rfl (pc := 0x4440) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9692 rfl fun s1011 h1011 => ?_
  refine h1011.bin hc (op := .add) rfl (pc := 0x4441) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2a4 (by decide +kernel) 9695 rfl fun s1012 h1012 => ?_
  refine h1012.mstore hc (pc := 0x4442) (nextAt_trie (by decide +kernel)) (k := 7)
    (by rw [(tm25_size m0 v h0)]; decide +kernel) (by omega) 9702
    rfl fun s1013 h1013m => ?_
  have h1013 := h1013m.mem_eq (m' := (tm26 m0 v)) rfl
  refine h1013.bin hc (op := .add) rfl (pc := 0x4443) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1a0 (by decide +kernel) 9705 rfl fun s1014 h1014 => ?_
  refine h1014.mload hc (pc := 0x4444) (nextAt_trie (by decide +kernel))
    (by rw [(tm26_size m0 v h0)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (U256.and 0xffffffffffffffffffffffffffffffffffffffff (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.k2)) (tm26_w1a0 m0 v) 9708 rfl fun s1015 h1015
      => ?_
  refine h1015.bin hc (op := .and) rfl (pc := 0x4445) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.k2)) 0xffffffffffffffffffffffffffffffffffffffff)
      rfl 9711 rfl fun s1016 h1016 => ?_
  exact k _ h1016

/-- Steps 1016 to 1039 (pc `0x4446` to `0x4464`, 24 steps, 88 gas): 3 `MSTORE`, 2 `MLOAD`. -/
theorem tl15 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 96)
    (h1016 : Sh W s [(U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.k2))
      0xffffffffffffffffffffffffffffffffffffffff), 0x80, 0x244, 0x444a, 0x1c0, 0x60, 0x244, 0x140,
      0x0, 0x204, 0x339, 0x5762, 0x240, 0x240, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x240, v.info,
      0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm26 m0 v) G 9711)
    (hg : 9799 ≤ G)
    (k : ∀ s', Sh W s' [0x40, 0x1c0, 0x60, 0x244, 0x140, 0x0, 0x204, 0x339, 0x5762, 0x240, 0x240,
      0x40, (0x0 - v.x), v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0,
      0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm29 m0 v) G 9799 → Reach ⟨0x4464, ctx, s'⟩ P) :
    Reach ⟨0x4446, ctx, s⟩ P := by
  have hc := R.code
  refine h1016.swap hc 1 (S' := [0x244, 0x80, (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff (U256.and 0xffffffffffffffffffffffffffffffffffffffff
    v.k2)) 0xffffffffffffffffffffffffffffffffffffffff), 0x444a, 0x1c0, 0x60, 0x244, 0x140, 0x0,
    0x204, 0x339, 0x5762, 0x240, 0x240, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0,
    v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (pc := 0x4446) (nextAt_trie (by decide +kernel))
    (by omega) 9714 rfl fun s1017 h1017 => ?_
  refine h1017.bin hc (op := .add) rfl (pc := 0x4447) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2c4 (by decide +kernel) 9717 rfl fun s1018 h1018 => ?_
  refine h1018.mstore hc (pc := 0x4448) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm26_size m0 v h0)]; decide +kernel) (by omega) 9723
    rfl fun s1019 h1019m => ?_
  have h1019 := h1019m.mem_eq (m' := (tm27 m0 v)) rfl
  refine h1019.jump hc (pc := 0x4449) (jumpAt_trie (by decide +kernel)) jd444a (by omega) 0x444a
    9731 (by decide +kernel) rfl fun s1020 h1020 => ?_
  refine h1020.jumpdest hc (pc := 0x444a) (jumpAt_trie (by decide +kernel)) (by omega) 9732 rfl fun
    s1021 h1021 => ?_
  refine h1021.dup hc 0 (v := 0x1c0) rfl (pc := 0x444b) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9735 rfl fun s1022 h1022 => ?_
  refine h1022.mload hc (pc := 0x444c) (nextAt_trie (by decide +kernel))
    (by rw [(tm27_size m0 v h0)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (v.info >>> U256.toNat 0x8)) (tm27_w1c0 m0 v) 9738 rfl fun s1023 h1023 =>
      ?_
  refine h1023.push hc (pc := 0x444d) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 9741 (by decide +kernel) rfl fun s1024 h1024 => ?_
  refine h1024.binLow hc (op := .signextend) rfl (pc := 0x444f) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (U256.signextend 0x2 (v.info >>> U256.toNat 0x8))) rfl 9746 rfl fun s1025
      h1025 => ?_
  refine h1025.push hc (pc := 0x4450) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 9749 (by decide +kernel) rfl fun s1026 h1026 => ?_
  refine h1026.dup hc 4 (v := 0x244) rfl (pc := 0x4452) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9752 rfl fun s1027 h1027 => ?_
  refine h1027.bin hc (op := .add) rfl (pc := 0x4453) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2e4 (by decide +kernel) 9755 rfl fun s1028 h1028 => ?_
  refine h1028.mstore hc (pc := 0x4454) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm27_size m0 v h0)]; decide +kernel) (by omega) 9761
    rfl fun s1029 h1029m => ?_
  have h1029 := h1029m.mem_eq (m' := (tm28 m0 v)) rfl
  refine h1029.push hc (pc := 0x4455) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 9764 (by decide +kernel) rfl fun s1030 h1030 => ?_
  refine h1030.dup hc 1 (v := 0x1c0) rfl (pc := 0x4457) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9767 rfl fun s1031 h1031 => ?_
  refine h1031.bin hc (op := .add) rfl (pc := 0x4458) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1e0 (by decide +kernel) 9770 rfl fun s1032 h1032 => ?_
  refine h1032.mload hc (pc := 0x4459) (nextAt_trie (by decide +kernel))
    (by rw [(tm28_size m0 v h0)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (v.info >>> U256.toNat 0x20)) (tm28_w1e0 m0 v) 9773 rfl fun s1033 h1033 =>
      ?_
  refine h1033.push hc (pc := 0x445a) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 9776 (by decide +kernel) rfl fun s1034 h1034 => ?_
  refine h1034.binLow hc (op := .signextend) rfl (pc := 0x445c) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (U256.signextend 0x2 (v.info >>> U256.toNat 0x20))) rfl 9781 rfl fun s1035
      h1035 => ?_
  refine h1035.push hc (pc := 0x445d) [0xc0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xc0 9784 (by decide +kernel) rfl fun s1036 h1036 => ?_
  refine h1036.dup hc 4 (v := 0x244) rfl (pc := 0x445f) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9787 rfl fun s1037 h1037 => ?_
  refine h1037.bin hc (op := .add) rfl (pc := 0x4460) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x304 (by decide +kernel) 9790 rfl fun s1038 h1038 => ?_
  refine h1038.mstore hc (pc := 0x4461) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm28_size m0 v h0)]; decide +kernel) (by omega) 9796
    rfl fun s1039 h1039m => ?_
  have h1039 := h1039m.mem_eq (m' := (tm29 m0 v)) rfl
  refine h1039.push hc (pc := 0x4462) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 9799 (by decide +kernel) rfl fun s1040 h1040 => ?_
  exact k _ h1040

/-- Steps 1040 to 1063 (pc `0x4464` to `0x23c3`, 24 steps, 84 gas): 2 `MLOAD`, 3 `MSTORE`. -/
theorem tl16 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 96)
    (h1040 : Sh W s [0x40, 0x1c0, 0x60, 0x244, 0x140, 0x0, 0x204, 0x339, 0x5762, 0x240, 0x240,
      0x40, (0x0 - v.x), v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0,
      0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm29 m0 v) G 9799)
    (hg : 9883 ≤ G)
    (k : ∀ s', Sh W s' [0x1f, 0x204, 0x0, 0x384, 0x339, 0x5762, 0x240, 0x240, 0x40, (0x0 - v.x),
      v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4,
      0x2, 0x2, 0xe4, 0x91dd7346]
      (tm32 m0 v) G 9883 → Reach ⟨0x23c3, ctx, s'⟩ P) :
    Reach ⟨0x4464, ctx, s⟩ P := by
  have hc := R.code
  refine h1040.dup hc 1 (v := 0x1c0) rfl (pc := 0x4464) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9802 rfl fun s1041 h1041 => ?_
  refine h1041.bin hc (op := .add) rfl (pc := 0x4465) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x200 (by decide +kernel) 9805 rfl fun s1042 h1042 => ?_
  refine h1042.mload hc (pc := 0x4466) (nextAt_trie (by decide +kernel))
    (by rw [(tm29_size m0 v h0)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    (0x0 - v.x) (tm29_w200 m0 v) 9808 rfl fun s1043 h1043 => ?_
  refine h1043.push hc (pc := 0x4467) [0xe0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xe0 9811 (by decide +kernel) rfl fun s1044 h1044 => ?_
  refine h1044.dup hc 4 (v := 0x244) rfl (pc := 0x4469) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9814 rfl fun s1045 h1045 => ?_
  refine h1045.bin hc (op := .add) rfl (pc := 0x446a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x324 (by decide +kernel) 9817 rfl fun s1046 h1046 => ?_
  refine h1046.mstore hc (pc := 0x446b) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm29_size m0 v h0)]; decide +kernel) (by omega) 9823
    rfl fun s1047 h1047m => ?_
  have h1047 := h1047m.mem_eq (m' := (tm30 m0 v)) rfl
  refine h1047.bin hc (op := .add) rfl (pc := 0x446c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x220 (by decide +kernel) 9826 rfl fun s1048 h1048 => ?_
  refine h1048.mload hc (pc := 0x446d) (nextAt_trie (by decide +kernel))
    (by rw [(tm30_size m0 v h0)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    v.t (tm30_w220 m0 v) 9829 rfl fun s1049 h1049 => ?_
  refine h1049.push hc (pc := 0x446e) [0x01, 0x00] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x100 9832 (by decide +kernel) rfl fun s1050 h1050 => ?_
  refine h1050.dup hc 2 (v := 0x244) rfl (pc := 0x4471) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9835 rfl fun s1051 h1051 => ?_
  refine h1051.bin hc (op := .add) rfl (pc := 0x4472) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x344 (by decide +kernel) 9838 rfl fun s1052 h1052 => ?_
  refine h1052.mstore hc (pc := 0x4473) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm30_size m0 v h0)]; decide +kernel) (by omega) 9844
    rfl fun s1053 h1053m => ?_
  have h1053 := h1053m.mem_eq (m' := (tm31 m0 v)) rfl
  refine h1053.dup hc 1 (v := 0x140) rfl (pc := 0x4474) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9847 rfl fun s1054 h1054 => ?_
  refine h1054.push hc (pc := 0x4475) [0x01, 0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x120 9850 (by decide +kernel) rfl fun s1055 h1055 => ?_
  refine h1055.dup hc 2 (v := 0x244) rfl (pc := 0x4478) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9853 rfl fun s1056 h1056 => ?_
  refine h1056.bin hc (op := .add) rfl (pc := 0x4479) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x364 (by decide +kernel) 9856 rfl fun s1057 h1057 => ?_
  refine h1057.mstore hc (pc := 0x447a) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm31_size m0 v h0)]; decide +kernel) (by omega) 9862
    rfl fun s1058 h1058m => ?_
  have h1058 := h1058m.mem_eq (m' := (tm32 m0 v)) rfl
  refine h1058.bin hc (op := .add) rfl (pc := 0x447b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x384 (by decide +kernel) 9865 rfl fun s1059 h1059 => ?_
  refine h1059.swap hc 1 (S' := [0x204, 0x0, 0x384, 0x339, 0x5762, 0x240, 0x240, 0x40, (0x0 - v.x),
    v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4,
    0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x447c) (nextAt_trie (by decide +kernel))
    (by omega) 9868 rfl fun s1060 h1060 => ?_
  refine h1060.push hc (pc := 0x447d) [0x23, 0xc0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x23c0 9871 (by decide +kernel) rfl fun s1061 h1061 => ?_
  refine h1061.jump hc (pc := 0x4480) (jumpAt_trie (by decide +kernel)) jd23c0 (by omega) 0x23c0
    9879 (by decide +kernel) rfl fun s1062 h1062 => ?_
  refine h1062.jumpdest hc (pc := 0x23c0) (jumpAt_trie (by decide +kernel)) (by omega) 9880 rfl fun
    s1063 h1063 => ?_
  refine h1063.push hc (pc := 0x23c1) [0x1f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f 9883 (by decide +kernel) rfl fun s1064 h1064 => ?_
  exact k _ h1064

/-- Steps 1064 to 1087 (pc `0x23c3` to `0x23fc`, 24 steps, 77 gas): 2 `MSTORE`, `CALLDATACOPY`. -/
theorem tl17 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 96)
    (h1064 : Sh W s [0x1f, 0x204, 0x0, 0x384, 0x339, 0x5762, 0x240, 0x240, 0x40, (0x0 - v.x), v.t,
      0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2,
      0x2, 0xe4, 0x91dd7346]
      (tm32 m0 v) G 9883)
    (hg : 9960 ≤ G)
    (k : ∀ s', Sh W s' [0x3a4, 0x339, 0x5762, 0x240, 0x240, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x240,
      v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      (tm34 m0 v) G 9960 → Reach ⟨0x23fc, ctx, s'⟩ P) :
    Reach ⟨0x23c3, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h1064.dup hc 2 (v := 0x0) rfl (pc := 0x23c3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9886 rfl fun s1065 h1065 => ?_
  refine h1065.push hc (pc := 0x23c4) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 9889 (by decide +kernel) rfl fun s1066 h1066 => ?_
  refine h1066.swap hc 4 (S' := [0x384, 0x0, 0x1f, 0x204, 0x0, 0x20, 0x339, 0x5762, 0x240, 0x240,
    0x40, (0x0 - v.x), v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0,
    0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x23c6)
    (nextAt_trie (by decide +kernel))
    (by omega) 9892 rfl fun s1067 h1067 => ?_
  refine h1067.swap hc 3 (S' := [0x0, 0x0, 0x1f, 0x204, 0x384, 0x20, 0x339, 0x5762, 0x240, 0x240,
    0x40, (0x0 - v.x), v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0,
    0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x23c7)
    (nextAt_trie (by decide +kernel))
    (by omega) 9895 rfl fun s1068 h1068 => ?_
  refine h1068.push hc (pc := 0x23c8) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 9898 (by decide +kernel) rfl
      fun s1069 h1069 => ?_
  refine h1069.swap hc 3 (S' := [0x204, 0x0, 0x0, 0x1f,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x384, 0x20, 0x339, 0x5762,
    0x240, 0x240, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5,
    0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x23e9)
    (nextAt_trie (by decide +kernel))
    (by omega) 9901 rfl fun s1070 h1070 => ?_
  refine h1070.dup hc 1 (v := 0x0) rfl (pc := 0x23ea) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9904 rfl fun s1071 h1071 => ?_
  refine h1071.dup hc 6 (v := 0x384) rfl (pc := 0x23eb) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9907 rfl fun s1072 h1072 => ?_
  refine h1072.mstore hc (pc := 0x23ec) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm32_size m0 v h0)]; decide +kernel) (by omega) 9913
    rfl fun s1073 h1073m => ?_
  have h1073 := h1073m.mem_eq (m' := (tm33 m0 v)) rfl
  refine h1073.dup hc 6 (v := 0x20) rfl (pc := 0x23ed) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9916 rfl fun s1074 h1074 => ?_
  refine h1074.dup hc 6 (v := 0x384) rfl (pc := 0x23ee) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9919 rfl fun s1075 h1075 => ?_
  refine h1075.bin hc (op := .add) rfl (pc := 0x23ef) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x3a4 (by decide +kernel) 9922 rfl fun s1076 h1076 => ?_
  refine h1076.calldatacopy hc (pc := 0x23f0) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(tm33_size m0 v h0)]; decide +kernel) (by omega) 9925
    rfl fun s1077 h1077m => ?_
  have h1077 := h1077m.mem_eq (m' := (tm33 m0 v)) (write_sliceD_zero _ _ _ _ _ (by decide +kernel))
  refine h1077.push0 hc (pc := 0x23f1) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 9927 rfl fun s1078 h1078 => ?_
  refine h1078.dup hc 5 (v := 0x20) rfl (pc := 0x23f2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9930 rfl fun s1079 h1079 => ?_
  refine h1079.dup hc 2 (v := 0x0) rfl (pc := 0x23f3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9933 rfl fun s1080 h1080 => ?_
  refine h1080.dup hc 6 (v := 0x384) rfl (pc := 0x23f4) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9936 rfl fun s1081 h1081 => ?_
  refine h1081.bin hc (op := .add) rfl (pc := 0x23f5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x384 (by decide +kernel) 9939 rfl fun s1082 h1082 => ?_
  refine h1082.bin hc (op := .add) rfl (pc := 0x23f6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x3a4 (by decide +kernel) 9942 rfl fun s1083 h1083 => ?_
  refine h1083.mstore hc (pc := 0x23f7) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm33_size m0 v h0)]; decide +kernel) (by omega) 9948
    rfl fun s1084 h1084m => ?_
  have h1084 := h1084m.mem_eq (m' := (tm34 m0 v)) rfl
  refine h1084.bin hc (op := .add) rfl (pc := 0x23f8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1f (by decide +kernel) 9951 rfl fun s1085 h1085 => ?_
  refine h1085.bin hc (op := .and) rfl (pc := 0x23f9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 9954 rfl fun s1086 h1086 => ?_
  refine h1086.bin hc (op := .add) rfl (pc := 0x23fa) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x384 (by decide +kernel) 9957 rfl fun s1087 h1087 => ?_
  refine h1087.bin hc (op := .add) rfl (pc := 0x23fb) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x3a4 (by decide +kernel) 9960 rfl fun s1088 h1088 => ?_
  exact k _ h1088

/-- Steps 1088 to 1104 (pc `0x23fc` to `0x5791`, 17 steps, 55 gas): `GAS`. -/
theorem tl18 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v)
    (h1088 : Sh W s [0x3a4, 0x339, 0x5762, 0x240, 0x240, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x240,
      v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      (tm34 m0 v) G 9960)
    (hg : 10015 ≤ G)
    (k : ∀ s', Sh W s' [(G - 10015).toU256, managerWord, 0x0, 0x240, 0x164, 0x240, 0x40, (0x0 -
      v.x), v.t, 0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957,
      0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm34 m0 v) G 10015 → Reach ⟨0x5791, ctx, s'⟩ P) :
    Reach ⟨0x23fc, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h1088.swap hc 0 (S' := [0x339, 0x3a4, 0x5762, 0x240, 0x240, 0x40, (0x0 - v.x), v.t,
    0x4a73, 0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2,
    0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x23fc) (nextAt_trie (by decide +kernel))
    (by omega) 9963 rfl fun s1089 h1089 => ?_
  refine h1089.jump hc (pc := 0x23fd) (jumpAt_trie (by decide +kernel)) jd339 (by omega) 0x339 9971
    (by decide +kernel) rfl fun s1090 h1090 => ?_
  refine h1090.jumpdest hc (pc := 0x339) (jumpAt_trie (by decide +kernel)) (by omega) 9972 rfl fun
    s1091 h1091 => ?_
  refine h1091.swap hc 0 (S' := [0x5762, 0x3a4, 0x240, 0x240, 0x40, (0x0 - v.x), v.t, 0x4a73,
    0x240, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
    0x91dd7346]) rfl (pc := 0x33a) (nextAt_trie (by decide +kernel))
    (by omega) 9975 rfl fun s1092 h1092 => ?_
  refine h1092.jump hc (pc := 0x33b) (jumpAt_trie (by decide +kernel)) jd5762 (by omega) 0x5762
    9983 (by decide +kernel) rfl fun s1093 h1093 => ?_
  refine h1093.jumpdest hc (pc := 0x5762) (jumpAt_trie (by decide +kernel)) (by omega) 9984 rfl fun
    s1094 h1094 => ?_
  refine h1094.bin hc (op := .sub) rfl (pc := 0x5763) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x164 (by decide +kernel) 9987 rfl fun s1095 h1095 => ?_
  refine h1095.dup hc 1 (v := 0x240) rfl (pc := 0x5764) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 9990 rfl fun s1096 h1096 => ?_
  refine h1096.push0 hc (pc := 0x5765) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 9992 rfl fun s1097 h1097 => ?_
  refine h1097.push hc (pc := 0x5766) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 9995 (by decide +kernel) rfl fun s1098 h1098 => ?_
  refine h1098.push hc (pc := 0x5768) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 9998 (by decide +kernel) rfl fun s1099 h1099 => ?_
  refine h1099.push hc (pc := 0x576a) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 10001 (by decide +kernel) rfl fun s1100 h1100 => ?_
  refine h1100.shl hc (pc := 0x576c) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 10004 rfl fun s1101 h1101 => ?_
  refine h1101.bin hc (op := .sub) rfl (pc := 0x576d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 10007 rfl fun s1102 h1102 => ?_
  refine h1102.push hc (pc := 0x576e) [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x44, 0x4c, 0x5d, 0xc7, 0x5c, 0xb3, 0x58, 0x38,
    0x0d, 0x2e, 0x3d, 0xe0, 0x8a, 0x90] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    managerWord 10010 (by decide +kernel) rfl fun s1103 h1103 => ?_
  refine h1103.bin hc (op := .and) rfl (pc := 0x578f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    managerWord (by decide +kernel) 10013 rfl fun s1104 h1104 => ?_
  refine h1104.gasop hc (pc := 0x5790) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 10015 rfl fun s1105 h1105 => ?_
  exact k _ h1105

end Blanc.Lift.UniswapV4.PositionManager.GasCallback
