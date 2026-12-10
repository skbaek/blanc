import Blanc.Lift.UniswapV4.PositionManager.GasCallbackKit

/-!
# W12: `unlockCallback(bytes)`, the position's record and its pool key

After the approval check (pc `0x4a44`), over whatever memory `m0` the check left (96 bytes, the
free-memory pointer `0x80`): `positionInfo[t]` is hashed and read, the pool key's three words
are read into memory at `0x120`, and the amount is cast and negated. The gas count restarts at
the approval check's end.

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

/-- Steps 656 to 679 (pc `0x4a44` to `0x2674`, 24 steps, 80 gas): `MLOAD`. -/
theorem tl0 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 96) (hfp :
  m0.wordAt (U256.toNat 0x40) = 0x80)
    (h656 : Sh W s [0x0, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957,
      0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      m0 G 0)
    (hg : 80 ≤ G)
    (k : ∀ s', Sh W s' [0x80, 0x2678, 0x80, 0x80, 0x0, v.t, 0x4a65, 0x4a6d, v.x, 0x42ac, v.t,
      0x204, 0x0, 0x4a73, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2,
      0xe4, 0x91dd7346]
      m0 G 80 → Reach ⟨0x2674, ctx, s'⟩ P) :
    Reach ⟨0x4a44, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h656.push hc (pc := 0x4a44) [0x43, 0xae] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x43ae 3 (by decide +kernel) rfl fun s657 h657 => ?_
  refine h657.jumpi_fall hc (pc := 0x4a47) (jumpAt_trie (by decide +kernel)) (by omega) 13 rfl fun
    s658 h658 => ?_
  refine h658.pop hc (pc := 0x4a48) (nextAt_trie (by decide +kernel)) (by omega) 15 rfl fun s659
    h659 => ?_
  refine h659.swap hc 5 (S' := [0x0, v.t, 0x204, v.m0, v.m1, 0x2b5, v.x, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4a49) (nextAt_trie (by decide +kernel))
    (by omega) 18 rfl fun s660 h660 => ?_
  refine h660.push hc (pc := 0x4a4a) [0x43, 0x5d] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x435d 21 (by decide +kernel) rfl fun s661 h661 => ?_
  refine h661.swap hc 2 (S' := [0x204, 0x0, v.t, 0x435d, v.m0, v.m1, 0x2b5, v.x, 0x379e, 0x0, 0x1,
    0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4a4d) (nextAt_trie (by decide +kernel))
    (by omega) 24 rfl fun s662 h662 => ?_
  refine h662.dup hc 2 (v := v.t) rfl (pc := 0x4a4e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 27 rfl fun s663 h663 => ?_
  refine h663.push hc (pc := 0x4a4f) [0x42, 0xac] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x42ac 30 (by decide +kernel) rfl fun s664 h664 => ?_
  refine h664.push hc (pc := 0x4a52) [0x02, 0xb5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2b5 33 (by decide +kernel) rfl fun s665 h665 => ?_
  refine h665.swap hc 8 (S' := [0x2b5, 0x42ac, v.t, 0x204, 0x0, v.t, 0x435d, v.m0, v.m1, 0x2b5, v.x,
    0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4a55)
    (nextAt_trie (by decide +kernel))
    (by omega) 36 rfl fun s666 h666 => ?_
  refine h666.swap hc 9 (S' := [v.x, 0x42ac, v.t, 0x204, 0x0, v.t, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5,
    0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4a56)
    (nextAt_trie (by decide +kernel))
    (by omega) 39 rfl fun s667 h667 => ?_
  refine h667.push hc (pc := 0x4a57) [0x4a, 0x6d] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4a6d 42 (by decide +kernel) rfl fun s668 h668 => ?_
  refine h668.push hc (pc := 0x4a5a) [0x4a, 0x65] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4a65 45 (by decide +kernel) rfl fun s669 h669 => ?_
  refine h669.push hc (pc := 0x4a5d) [0x4a, 0x73] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4a73 48 (by decide +kernel) rfl fun s670 h670 => ?_
  refine h670.swap hc 7 (S' := [v.t, 0x4a65, 0x4a6d, v.x, 0x42ac, v.t, 0x204, 0x0, 0x4a73, 0x435d,
    v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (pc := 0x4a60) (nextAt_trie (by decide +kernel))
    (by omega) 51 rfl fun s671 h671 => ?_
  refine h671.push hc (pc := 0x4a61) [0x26, 0x69] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2669 54 (by decide +kernel) rfl fun s672 h672 => ?_
  refine h672.jump hc (pc := 0x4a64) (jumpAt_trie (by decide +kernel)) jd2669 (by omega) 0x2669 62
    (by decide +kernel) rfl fun s673 h673 => ?_
  refine h673.jumpdest hc (pc := 0x2669) (jumpAt_trie (by decide +kernel)) (by omega) 63 rfl fun
    s674 h674 => ?_
  refine h674.push0 hc (pc := 0x266a) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 65 rfl fun s675 h675 => ?_
  refine h675.push hc (pc := 0x266b) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 68 (by decide +kernel) rfl fun s676 h676 => ?_
  refine h676.push hc (pc := 0x266d) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 71 (by decide +kernel) rfl fun s677 h677 => ?_
  refine h677.mload hc (pc := 0x266f) (nextAt_trie (by decide +kernel))
    (by rw [h0]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x80 hfp 74 rfl fun s678 h678 => ?_
  refine h678.push hc (pc := 0x2670) [0x26, 0x78] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2678 77 (by decide +kernel) rfl fun s679 h679 => ?_
  refine h679.dup hc 1 (v := 0x80) rfl (pc := 0x2673) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 80 rfl fun s680 h680 => ?_
  exact k _ h680

/-- Steps 680 to 703 (pc `0x2674` to `0x267f`, 24 steps, 91 gas): 2 `MSTORE`. -/
theorem tl1 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 96)
    (h680 : Sh W s [0x80, 0x2678, 0x80, 0x80, 0x0, v.t, 0x4a65, 0x4a6d, v.x, 0x42ac, v.t, 0x204,
      0x0, 0x4a73, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      m0 G 80)
    (hg : 171 ≤ G)
    (k : ∀ s', Sh W s' [0x20, 0x0, 0x80, 0x80, 0x0, v.t, 0x4a65, 0x4a6d, v.x, 0x42ac, v.t, 0x204,
      0x0, 0x4a73, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      (tm2 m0) G 171 → Reach ⟨0x267f, ctx, s'⟩ P) :
    Reach ⟨0x2674, ctx, s⟩ P := by
  have hc := R.code
  refine h680.push hc (pc := 0x2674) [0x06, 0x8d] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x68d 83 (by decide +kernel) rfl fun s681 h681 => ?_
  refine h681.jump hc (pc := 0x2677) (jumpAt_trie (by decide +kernel)) jd68d (by omega) 0x68d 91
    (by decide +kernel) rfl fun s682 h682 => ?_
  refine h682.jumpdest hc (pc := 0x68d) (jumpAt_trie (by decide +kernel)) (by omega) 92 rfl fun
    s683 h683 => ?_
  refine h683.push hc (pc := 0x68e) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 95 (by decide +kernel) rfl fun s684 h684 => ?_
  refine h684.dup hc 1 (v := 0x80) rfl (pc := 0x690) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 98 rfl fun s685 h685 => ?_
  refine h685.bin hc (op := .add) rfl (pc := 0x691) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x120 (by decide +kernel) 101 rfl fun s686 h686 => ?_
  refine h686.swap hc 0 (S' := [0x80, 0x120, 0x2678, 0x80, 0x80, 0x0, v.t, 0x4a65, 0x4a6d, v.x,
    0x42ac, v.t, 0x204, 0x0, 0x4a73, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x692) (nextAt_trie (by decide +kernel))
    (by omega) 104 rfl fun s687 h687 => ?_
  refine h687.dup hc 1 (v := 0x120) rfl (pc := 0x693) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 107 rfl fun s688 h688 => ?_
  refine h688.bin hc (op := .lt) rfl (pc := 0x694) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 110 rfl fun s689 h689 => ?_
  refine h689.push hc (pc := 0x695) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 113 (by decide +kernel) rfl fun s690 h690 => ?_
  refine h690.dup hc 2 (v := 0x120) rfl (pc := 0x69e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 116 rfl fun s691 h691 => ?_
  refine h691.bin hc (op := .gt) rfl (pc := 0x69f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 119 rfl fun s692 h692 => ?_
  refine h692.bin hc (op := .or) rfl (pc := 0x6a0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 122 rfl fun s693 h693 => ?_
  refine h693.push hc (pc := 0x6a1) [0x06, 0xa9] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x6a9 125 (by decide +kernel) rfl fun s694 h694 => ?_
  refine h694.jumpi_fall hc (pc := 0x6a4) (jumpAt_trie (by decide +kernel)) (by omega) 135 rfl fun
    s695 h695 => ?_
  refine h695.push hc (pc := 0x6a5) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 138 (by decide +kernel) rfl fun s696 h696 => ?_
  refine h696.mstore hc (pc := 0x6a7) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [h0]; decide +kernel) (by omega) 141
    rfl fun s697 h697m => ?_
  have h697 := h697m.mem_eq (m' := (tm1 m0)) rfl
  refine h697.jump hc (pc := 0x6a8) (jumpAt_trie (by decide +kernel)) jd2678 (by omega) 0x2678 149
    (by decide +kernel) rfl fun s698 h698 => ?_
  refine h698.jumpdest hc (pc := 0x2678) (jumpAt_trie (by decide +kernel)) (by omega) 150 rfl fun
    s699 h699 => ?_
  refine h699.dup hc 2 (v := 0x0) rfl (pc := 0x2679) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 153 rfl fun s700 h700 => ?_
  refine h700.dup hc 1 (v := 0x80) rfl (pc := 0x267a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 156 rfl fun s701 h701 => ?_
  refine h701.mstore hc (pc := 0x267b) (nextAt_trie (by decide +kernel)) (k := 9)
    (by rw [(tm1_size m0 h0)]; decide +kernel) (by omega) 165
    rfl fun s702 h702m => ?_
  have h702 := h702m.mem_eq (m' := (tm2 m0)) rfl
  refine h702.dup hc 2 (v := 0x0) rfl (pc := 0x267c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 168 rfl fun s703 h703 => ?_
  refine h703.push hc (pc := 0x267d) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 171 (by decide +kernel) rfl fun s704 h704 => ?_
  exact k _ h704

/-- Steps 704 to 727 (pc `0x267f` to `0x269c`, 24 steps, 2218 gas): 6 `MSTORE`, `KECCAK256`,
  `SLOAD`. -/
theorem tl2 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Rd : Reads W ctx v) (h0 :
  m0.size = 96)
    (h704 : Sh W s [0x20, 0x0, 0x80, 0x80, 0x0, v.t, 0x4a65, 0x4a6d, v.x, 0x42ac, v.t, 0x204, 0x0,
      0x4a73, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      (tm2 m0) G 171)
    (hg : 2389 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [v.info, 0x4a65, 0x4a6d, v.x, 0x42ac, v.t,
      0x204, 0x0, 0x4a73, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2,
      0xe4, 0x91dd7346]
      (tm8 m0 v) G' 2389 → Reach ⟨0x269c, ctx, s'⟩ P) :
    Reach ⟨0x267f, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h704.dup hc 2 (v := 0x80) rfl (pc := 0x267f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 174 rfl fun s705 h705 => ?_
  refine h705.bin hc (op := .add) rfl (pc := 0x2680) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa0 (by decide +kernel) 177 rfl fun s706 h706 => ?_
  refine h706.mstore hc (pc := 0x2681) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm2_size m0 h0)]; decide +kernel) (by omega) 183
    rfl fun s707 h707m => ?_
  have h707 := h707m.mem_eq (m' := (tm3 m0)) rfl
  refine h707.dup hc 2 (v := 0x0) rfl (pc := 0x2682) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 186 rfl fun s708 h708 => ?_
  refine h708.push hc (pc := 0x2683) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 189 (by decide +kernel) rfl fun s709 h709 => ?_
  refine h709.dup hc 2 (v := 0x80) rfl (pc := 0x2685) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 192 rfl fun s710 h710 => ?_
  refine h710.bin hc (op := .add) rfl (pc := 0x2686) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xc0 (by decide +kernel) 195 rfl fun s711 h711 => ?_
  refine h711.mstore hc (pc := 0x2687) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm3_size m0 h0)]; decide +kernel) (by omega) 201
    rfl fun s712 h712m => ?_
  have h712 := h712m.mem_eq (m' := (tm4 m0)) rfl
  refine h712.dup hc 2 (v := 0x0) rfl (pc := 0x2688) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 204 rfl fun s713 h713 => ?_
  refine h713.push hc (pc := 0x2689) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 207 (by decide +kernel) rfl fun s714 h714 => ?_
  refine h714.dup hc 2 (v := 0x80) rfl (pc := 0x268b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 210 rfl fun s715 h715 => ?_
  refine h715.bin hc (op := .add) rfl (pc := 0x268c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xe0 (by decide +kernel) 213 rfl fun s716 h716 => ?_
  refine h716.mstore hc (pc := 0x268d) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm4_size m0 h0)]; decide +kernel) (by omega) 219
    rfl fun s717 h717m => ?_
  have h717 := h717m.mem_eq (m' := (tm5 m0)) rfl
  refine h717.bin hc (op := .add) rfl (pc := 0x268e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x100 (by decide +kernel) 222 rfl fun s718 h718 => ?_
  refine h718.mstore hc (pc := 0x268f) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm5_size m0 h0)]; decide +kernel) (by omega) 228
    rfl fun s719 h719m => ?_
  have h719 := h719m.mem_eq (m' := (tm6 m0)) rfl
  refine h719.push0 hc (pc := 0x2690) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 230 rfl fun s720 h720 => ?_
  refine h720.mstore hc (pc := 0x2691) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(tm6_size m0 h0)]; decide +kernel) (by omega) 233
    rfl fun s721 h721m => ?_
  have h721 := h721m.mem_eq (m' := (tm7 m0 v)) rfl
  refine h721.push hc (pc := 0x2692) [0x09] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x9 236 (by decide +kernel) rfl fun s722 h722 => ?_
  refine h722.push hc (pc := 0x2694) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 239 (by decide +kernel) rfl fun s723 h723 => ?_
  refine h723.mstore hc (pc := 0x2696) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(tm7_size m0 v h0)]; decide +kernel) (by omega) 242
    rfl fun s724 h724m => ?_
  have h724 := h724m.mem_eq (m' := (tm8 m0 v)) rfl
  refine h724.push hc (pc := 0x2697) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 245 (by decide +kernel) rfl fun s725 h725 => ?_
  refine h725.push0 hc (pc := 0x2699) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 247 rfl fun s726 h726 => ?_
  refine h726.keccak hc (pc := 0x269a) (nextAt_trie (by decide +kernel))
    (by rw [(tm8_size m0 v h0)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (keccakTwoWords v.t 0x9) (scratch_hash _ _ _ (tm8_w0 m0 v) (tm8_w20 m0 v)) 289 rfl fun s727
      h727 => ?_
  refine h727.sload hc (pc := 0x269b) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 2389 rfl fun s728 G728 hG728 hG728' h728r => ?_
  have h728 := h728r.top_eq Rd.info
  exact k _ _ hG728 hG728' h728

/-- Steps 728 to 751 (pc `0x269c` to `0x691`, 24 steps, 112 gas): 2 `MSTORE`, `KECCAK256`, `MLOAD`.
  -/
theorem tl3 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 96)
    (h728 : Sh W s [v.info, 0x4a65, 0x4a6d, v.x, 0x42ac, v.t, 0x204, 0x0, 0x4a73, 0x435d, v.m0, v.m1,
      0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm8 m0 v) G 2389)
    (hg : 2501 ≤ G)
    (k : ∀ s', Sh W s' [0x120, 0xa0, 0x120, 0x26de, v.pkSlot, 0x2, 0x2734, 0x2744, 0x120, v.info,
      0x4a65, 0x4a6d, v.x, 0x42ac, v.t, 0x204, 0x0, 0x4a73, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e,
      0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm10 m0 v) G 2501 → Reach ⟨0x691, ctx, s'⟩ P) :
    Reach ⟨0x269c, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h728.dup hc 0 (v := v.info) rfl (pc := 0x269c) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 2392 rfl fun s729 h729 => ?_
  refine h729.push hc (pc := 0x269d) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000 2395 (by decide +kernel) rfl
      fun s730 h730 => ?_
  refine h730.bin hc (op := .and) rfl (pc := 0x26be) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and 0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000 v.info) rfl 2398
      rfl fun s731 h731 => ?_
  refine h731.push0 hc (pc := 0x26bf) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 2400 rfl fun s732 h732 => ?_
  refine h732.mstore hc (pc := 0x26c0) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(tm8_size m0 v h0)]; decide +kernel) (by omega) 2403
    rfl fun s733 h733m => ?_
  have h733 := h733m.mem_eq (m' := (tm9 m0 v)) rfl
  refine h733.push hc (pc := 0x26c1) [0x0a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa 2406 (by decide +kernel) rfl fun s734 h734 => ?_
  refine h734.push hc (pc := 0x26c3) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 2409 (by decide +kernel) rfl fun s735 h735 => ?_
  refine h735.mstore hc (pc := 0x26c5) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(tm9_size m0 v h0)]; decide +kernel) (by omega) 2412
    rfl fun s736 h736m => ?_
  have h736 := h736m.mem_eq (m' := (tm10 m0 v)) rfl
  refine h736.push hc (pc := 0x26c6) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 2415 (by decide +kernel) rfl fun s737 h737 => ?_
  refine h737.push0 hc (pc := 0x26c8) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 2417 rfl fun s738 h738 => ?_
  refine h738.keccak hc (pc := 0x26c9) (nextAt_trie (by decide +kernel))
    (by rw [(tm10_size m0 v h0)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    v.pkSlot (scratch_hash _ _ _ (tm10_w0 m0 v) (tm10_w20 m0 v)) 2459 rfl fun s739 h739 => ?_
  refine h739.push hc (pc := 0x26ca) [0x27, 0x44] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2744 2462 (by decide +kernel) rfl fun s740 h740 => ?_
  refine h740.push hc (pc := 0x26cd) [0x27, 0x34] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2734 2465 (by decide +kernel) rfl fun s741 h741 => ?_
  refine h741.push hc (pc := 0x26d0) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 2468 (by decide +kernel) rfl fun s742 h742 => ?_
  refine h742.push hc (pc := 0x26d2) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 2471 (by decide +kernel) rfl fun s743 h743 => ?_
  refine h743.mload hc (pc := 0x26d4) (nextAt_trie (by decide +kernel))
    (by rw [(tm10_size m0 v h0)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x120 (tm10_w40 m0 v) 2474 rfl fun s744 h744 => ?_
  refine h744.swap hc 3 (S' := [v.pkSlot, 0x2, 0x2734, 0x2744, 0x120, v.info, 0x4a65, 0x4a6d, v.x,
    0x42ac, v.t, 0x204, 0x0, 0x4a73, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x26d5) (nextAt_trie (by decide +kernel))
    (by omega) 2477 rfl fun s745 h745 => ?_
  refine h745.push hc (pc := 0x26d6) [0x26, 0xde] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x26de 2480 (by decide +kernel) rfl fun s746 h746 => ?_
  refine h746.dup hc 5 (v := 0x120) rfl (pc := 0x26d9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 2483 rfl fun s747 h747 => ?_
  refine h747.push hc (pc := 0x26da) [0x06, 0x8d] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x68d 2486 (by decide +kernel) rfl fun s748 h748 => ?_
  refine h748.jump hc (pc := 0x26dd) (jumpAt_trie (by decide +kernel)) jd68d (by omega) 0x68d 2494
    (by decide +kernel) rfl fun s749 h749 => ?_
  refine h749.jumpdest hc (pc := 0x68d) (jumpAt_trie (by decide +kernel)) (by omega) 2495 rfl fun
    s750 h750 => ?_
  refine h750.push hc (pc := 0x68e) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 2498 (by decide +kernel) rfl fun s751 h751 => ?_
  refine h751.dup hc 1 (v := 0x120) rfl (pc := 0x690) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 2501 rfl fun s752 h752 => ?_
  exact k _ h752

/-- Steps 752 to 775 (pc `0x691` to `0x26ec`, 24 steps, 2182 gas): 2 `MSTORE`, `SLOAD`. -/
theorem tl4 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Rd : Reads W ctx v) (h0 :
  m0.size = 96)
    (h752 : Sh W s [0x120, 0xa0, 0x120, 0x26de, v.pkSlot, 0x2, 0x2734, 0x2744, 0x120, v.info,
      0x4a65, 0x4a6d, v.x, 0x42ac, v.t, 0x204, 0x0, 0x4a73, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e,
      0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm10 m0 v) G 2501)
    (hg : 4683 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [v.pkSlot, 0x2, 0x2734, 0x2744, 0x120, v.info,
      0x4a65, 0x4a6d, v.x, 0x42ac, v.t, 0x204, 0x0, 0x4a73, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e,
      0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm12 m0 v) G' 4683 → Reach ⟨0x26ec, ctx, s'⟩ P) :
    Reach ⟨0x691, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h752.bin hc (op := .add) rfl (pc := 0x691) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1c0 (by decide +kernel) 2504 rfl fun s753 h753 => ?_
  refine h753.swap hc 0 (S' := [0x120, 0x1c0, 0x26de, v.pkSlot, 0x2, 0x2734, 0x2744, 0x120, v.info,
    0x4a65, 0x4a6d, v.x, 0x42ac, v.t, 0x204, 0x0, 0x4a73, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e,
    0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x692)
    (nextAt_trie (by decide +kernel))
    (by omega) 2507 rfl fun s754 h754 => ?_
  refine h754.dup hc 1 (v := 0x1c0) rfl (pc := 0x693) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 2510 rfl fun s755 h755 => ?_
  refine h755.bin hc (op := .lt) rfl (pc := 0x694) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 2513 rfl fun s756 h756 => ?_
  refine h756.push hc (pc := 0x695) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 2516 (by decide +kernel) rfl fun s757 h757 => ?_
  refine h757.dup hc 2 (v := 0x1c0) rfl (pc := 0x69e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 2519 rfl fun s758 h758 => ?_
  refine h758.bin hc (op := .gt) rfl (pc := 0x69f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 2522 rfl fun s759 h759 => ?_
  refine h759.bin hc (op := .or) rfl (pc := 0x6a0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 2525 rfl fun s760 h760 => ?_
  refine h760.push hc (pc := 0x6a1) [0x06, 0xa9] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x6a9 2528 (by decide +kernel) rfl fun s761 h761 => ?_
  refine h761.jumpi_fall hc (pc := 0x6a4) (jumpAt_trie (by decide +kernel)) (by omega) 2538 rfl fun
    s762 h762 => ?_
  refine h762.push hc (pc := 0x6a5) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 2541 (by decide +kernel) rfl fun s763 h763 => ?_
  refine h763.mstore hc (pc := 0x6a7) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(tm10_size m0 v h0)]; decide +kernel) (by omega) 2544
    rfl fun s764 h764m => ?_
  have h764 := h764m.mem_eq (m' := (tm11 m0 v)) rfl
  refine h764.jump hc (pc := 0x6a8) (jumpAt_trie (by decide +kernel)) jd26de (by omega) 0x26de 2552
    (by decide +kernel) rfl fun s765 h765 => ?_
  refine h765.jumpdest hc (pc := 0x26de) (jumpAt_trie (by decide +kernel)) (by omega) 2553 rfl fun
    s766 h766 => ?_
  refine h766.push hc (pc := 0x26df) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 2556 (by decide +kernel) rfl fun s767 h767 => ?_
  refine h767.push hc (pc := 0x26e1) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 2559 (by decide +kernel) rfl fun s768 h768 => ?_
  refine h768.push hc (pc := 0x26e3) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 2562 (by decide +kernel) rfl fun s769 h769 => ?_
  refine h769.shl hc (pc := 0x26e5) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 2565 rfl fun s770 h770 => ?_
  refine h770.bin hc (op := .sub) rfl (pc := 0x26e6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 2568 rfl fun s771 h771 => ?_
  refine h771.dup hc 1 (v := v.pkSlot) rfl (pc := 0x26e7) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 2571 rfl fun s772 h772 => ?_
  refine h772.sload hc (pc := 0x26e8) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 4671 rfl fun s773 G773 hG773 hG773' h773r => ?_
  have h773 := h773r.top_eq Rd.k0
  refine h773.bin hc (op := .and) rfl (pc := 0x26e9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and v.k0 0xffffffffffffffffffffffffffffffffffffffff) rfl 4674 rfl fun s774 h774 => ?_
  refine h774.dup hc 5 (v := 0x120) rfl (pc := 0x26ea) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4677 rfl fun s775 h775 => ?_
  refine h775.mstore hc (pc := 0x26eb) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm11_size m0 v h0)]; decide +kernel) (by omega) 4683
    rfl fun s776 h776m => ?_
  have h776 := h776m.mem_eq (m' := (tm12 m0 v)) rfl
  exact k _ _ hG773 hG773' h776

/-- Steps 776 to 799 (pc `0x26ec` to `0x2712`, 24 steps, 2172 gas): `SLOAD`, `MSTORE`. -/
theorem tl5 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Rd : Reads W ctx v) (h0 :
  m0.size = 96)
    (h776 : Sh W s [v.pkSlot, 0x2, 0x2734, 0x2744, 0x120, v.info, 0x4a65, 0x4a6d, v.x, 0x42ac, v.t,
      0x204, 0x0, 0x4a73, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2,
      0xe4, 0x91dd7346]
      (tm12 m0 v) G 4683)
    (hg : 6855 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [0x120, 0x40, (U256.and (v.k1 >>> U256.toNat
      0xa0) 0xffffff), v.k1, 0x271c, 0x2726, v.pkSlot, 0x2, 0x2734, 0x2744, 0x120, v.info, 0x4a65,
      0x4a6d, v.x, 0x42ac, v.t, 0x204, 0x0, 0x4a73, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0,
      0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm13 m0 v) G' 6855 → Reach ⟨0x2712, ctx, s'⟩ P) :
    Reach ⟨0x26ec, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h776.push hc (pc := 0x26ec) [0x27, 0x26] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2726 4686 (by decide +kernel) rfl fun s777 h777 => ?_
  refine h777.push hc (pc := 0x26ef) [0x27, 0x1c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x271c 4689 (by decide +kernel) rfl fun s778 h778 => ?_
  refine h778.push hc (pc := 0x26f2) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 4692 (by decide +kernel) rfl fun s779 h779 => ?_
  refine h779.dup hc 3 (v := v.pkSlot) rfl (pc := 0x26f4) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 4695 rfl fun s780 h780 => ?_
  refine h780.bin hc (op := .add) rfl (pc := 0x26f5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (v.pkSlot + 0x1) rfl 4698 rfl fun s781 h781 => ?_
  refine h781.sload hc (pc := 0x26f6) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 6798 rfl fun s782 G782 hG782 hG782' h782r => ?_
  have h782 := h782r.top_eq Rd.k1
  refine h782.push hc (pc := 0x26f7) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 6801 (by decide +kernel) rfl fun s783 h783 => ?_
  refine h783.push hc (pc := 0x26f9) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 6804 (by decide +kernel) rfl fun s784 h784 => ?_
  refine h784.push hc (pc := 0x26fb) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 6807 (by decide +kernel) rfl fun s785 h785 => ?_
  refine h785.shl hc (pc := 0x26fd) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 6810 rfl fun s786 h786 => ?_
  refine h786.bin hc (op := .sub) rfl (pc := 0x26fe) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 6813 rfl fun s787 h787 => ?_
  refine h787.dup hc 1 (v := v.k1) rfl (pc := 0x26ff) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 6816 rfl fun s788 h788 => ?_
  refine h788.bin hc (op := .and) rfl (pc := 0x2700) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and v.k1 0xffffffffffffffffffffffffffffffffffffffff) rfl 6819 rfl fun s789 h789 => ?_
  refine h789.push hc (pc := 0x2701) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 6822 (by decide +kernel) rfl fun s790 h790 => ?_
  refine h790.dup hc 9 (v := 0x120) rfl (pc := 0x2703) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 6825 rfl fun s791 h791 => ?_
  refine h791.bin hc (op := .add) rfl (pc := 0x2704) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x140 (by decide +kernel) 6828 rfl fun s792 h792 => ?_
  refine h792.mstore hc (pc := 0x2705) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm12_size m0 v h0)]; decide +kernel) (by omega) 6834
    rfl fun s793 h793m => ?_
  have h793 := h793m.mem_eq (m' := (tm13 m0 v)) rfl
  refine h793.push hc (pc := 0x2706) [0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffff 6837 (by decide +kernel) rfl fun s794 h794 => ?_
  refine h794.dup hc 1 (v := v.k1) rfl (pc := 0x270a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 6840 rfl fun s795 h795 => ?_
  refine h795.push hc (pc := 0x270b) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 6843 (by decide +kernel) rfl fun s796 h796 => ?_
  refine h796.shr hc (pc := 0x270d) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl) 6846 rfl fun s797 h797 => ?_
  refine h797.bin hc (op := .and) rfl (pc := 0x270e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (v.k1 >>> U256.toNat 0xa0) 0xffffff) rfl 6849 rfl fun s798 h798 => ?_
  refine h798.push hc (pc := 0x270f) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 6852 (by decide +kernel) rfl fun s799 h799 => ?_
  refine h799.dup hc 9 (v := 0x120) rfl (pc := 0x2711) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 6855 rfl fun s800 h800 => ?_
  exact k _ _ hG782 hG782' h800

/-- Steps 800 to 823 (pc `0x2712` to `0x2731`, 24 steps, 2185 gas): 2 `MSTORE`, `SLOAD`. -/
theorem tl6 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (Rd : Reads W ctx v) (h0 :
  m0.size = 96)
    (h800 : Sh W s [0x120, 0x40, (U256.and (v.k1 >>> U256.toNat 0xa0) 0xffffff), v.k1, 0x271c,
      0x2726, v.pkSlot, 0x2, 0x2734, 0x2744, 0x120, v.info, 0x4a65, 0x4a6d, v.x, 0x42ac, v.t,
      0x204, 0x0, 0x4a73, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2,
      0xe4, 0x91dd7346]
      (tm13 m0 v) G 6855)
    (hg : 9040 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [0xffffffffffffffffffffffffffffffffffffffff,
      v.k2, 0x2734, 0x2744, 0x120, v.info, 0x4a65, 0x4a6d, v.x, 0x42ac, v.t, 0x204, 0x0, 0x4a73,
      0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm15 m0 v) G' 9040 → Reach ⟨0x2731, ctx, s'⟩ P) :
    Reach ⟨0x2712, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h800.bin hc (op := .add) rfl (pc := 0x2712) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x160 (by decide +kernel) 6858 rfl fun s801 h801 => ?_
  refine h801.mstore hc (pc := 0x2713) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm13_size m0 v h0)]; decide +kernel) (by omega) 6864
    rfl fun s802 h802m => ?_
  have h802 := h802m.mem_eq (m' := (tm14 m0 v)) rfl
  refine h802.push hc (pc := 0x2714) [0xb8] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xb8 6867 (by decide +kernel) rfl fun s803 h803 => ?_
  refine h803.shr hc (pc := 0x2716) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl) 6870 rfl fun s804 h804 => ?_
  refine h804.push hc (pc := 0x2717) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 6873 (by decide +kernel) rfl fun s805 h805 => ?_
  refine h805.binLow hc (op := .signextend) rfl (pc := 0x2719) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (v.k1 >>> U256.toNat 0xb8)) rfl 6878 rfl fun s806 h806 => ?_
  refine h806.swap hc 0 (S' := [0x271c, (U256.signextend 0x2 (v.k1 >>> U256.toNat 0xb8)), 0x2726,
    v.pkSlot, 0x2, 0x2734, 0x2744, 0x120, v.info, 0x4a65, 0x4a6d, v.x, 0x42ac, v.t, 0x204, 0x0,
    0x4a73, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
    0x91dd7346]) rfl (pc := 0x271a) (nextAt_trie (by decide +kernel))
    (by omega) 6881 rfl fun s807 h807 => ?_
  refine h807.jump hc (pc := 0x271b) (jumpAt_trie (by decide +kernel)) jd271c (by omega) 0x271c
    6889 (by decide +kernel) rfl fun s808 h808 => ?_
  refine h808.jumpdest hc (pc := 0x271c) (jumpAt_trie (by decide +kernel)) (by omega) 6890 rfl fun
    s809 h809 => ?_
  refine h809.push hc (pc := 0x271d) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 6893 (by decide +kernel) rfl fun s810 h810 => ?_
  refine h810.binLow hc (op := .signextend) rfl (pc := 0x271f) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl)
    (U256.signextend 0x2 (U256.signextend 0x2 (v.k1 >>> U256.toNat 0xb8))) rfl 6898 rfl fun s811
      h811 => ?_
  refine h811.push hc (pc := 0x2720) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 6901 (by decide +kernel) rfl fun s812 h812 => ?_
  refine h812.dup hc 7 (v := 0x120) rfl (pc := 0x2722) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 6904 rfl fun s813 h813 => ?_
  refine h813.bin hc (op := .add) rfl (pc := 0x2723) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x180 (by decide +kernel) 6907 rfl fun s814 h814 => ?_
  refine h814.mstore hc (pc := 0x2724) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm14_size m0 v h0)]; decide +kernel) (by omega) 6913
    rfl fun s815 h815m => ?_
  have h815 := h815m.mem_eq (m' := (tm15 m0 v)) rfl
  refine h815.jump hc (pc := 0x2725) (jumpAt_trie (by decide +kernel)) jd2726 (by omega) 0x2726
    6921 (by decide +kernel) rfl fun s816 h816 => ?_
  refine h816.jumpdest hc (pc := 0x2726) (jumpAt_trie (by decide +kernel)) (by omega) 6922 rfl fun
    s817 h817 => ?_
  refine h817.bin hc (op := .add) rfl (pc := 0x2727) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (v.pkSlot + 0x2) rfl 6925 rfl fun s818 h818 => ?_
  refine h818.sload hc (pc := 0x2728) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 9025 rfl fun s819 G819 hG819 hG819' h819r => ?_
  have h819 := h819r.top_eq Rd.k2
  refine h819.push hc (pc := 0x2729) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 9028 (by decide +kernel) rfl fun s820 h820 => ?_
  refine h820.push hc (pc := 0x272b) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 9031 (by decide +kernel) rfl fun s821 h821 => ?_
  refine h821.push hc (pc := 0x272d) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 9034 (by decide +kernel) rfl fun s822 h822 => ?_
  refine h822.shl hc (pc := 0x272f) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 9037 rfl fun s823 h823 => ?_
  refine h823.bin hc (op := .sub) rfl (pc := 0x2730) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 9040 rfl fun s824 h824 => ?_
  exact k _ _ hG819 hG819' h824

/-- Steps 824 to 847 (pc `0x2731` to `0x507e`, 24 steps, 89 gas): `MSTORE`. -/
theorem tl7 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 96)
    (h824 : Sh W s [0xffffffffffffffffffffffffffffffffffffffff, v.k2, 0x2734, 0x2744, 0x120,
      v.info, 0x4a65, 0x4a6d, v.x, 0x42ac, v.t, 0x204, 0x0, 0x4a73, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5,
      0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm15 m0 v) G 9040)
    (hg : 9129 ≤ G)
    (k : ∀ s', Sh W s' [v.x, 0x42ac, 0x4a6d, 0x120, v.info, v.t, 0x204, 0x0, 0x4a73, 0x435d, v.m0,
      v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm16 m0 v) G 9129 → Reach ⟨0x507e, ctx, s'⟩ P) :
    Reach ⟨0x2731, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h824.bin hc (op := .and) rfl (pc := 0x2731) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.k2) rfl 9043 rfl fun s825 h825 => ?_
  refine h825.swap hc 0 (S' := [0x2734, (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.k2),
    0x2744, 0x120, v.info, 0x4a65, 0x4a6d, v.x, 0x42ac, v.t, 0x204, 0x0, 0x4a73, 0x435d, v.m0, v.m1,
    0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x2732)
    (nextAt_trie (by decide +kernel))
    (by omega) 9046 rfl fun s826 h826 => ?_
  refine h826.jump hc (pc := 0x2733) (jumpAt_trie (by decide +kernel)) jd2734 (by omega) 0x2734
    9054 (by decide +kernel) rfl fun s827 h827 => ?_
  refine h827.jumpdest hc (pc := 0x2734) (jumpAt_trie (by decide +kernel)) (by omega) 9055 rfl fun
    s828 h828 => ?_
  refine h828.push hc (pc := 0x2735) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 9058 (by decide +kernel) rfl fun s829 h829 => ?_
  refine h829.push hc (pc := 0x2737) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 9061 (by decide +kernel) rfl fun s830 h830 => ?_
  refine h830.push hc (pc := 0x2739) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 9064 (by decide +kernel) rfl fun s831 h831 => ?_
  refine h831.shl hc (pc := 0x273b) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 9067 rfl fun s832 h832 => ?_
  refine h832.bin hc (op := .sub) rfl (pc := 0x273c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 9070 rfl fun s833 h833 => ?_
  refine h833.bin hc (op := .and) rfl (pc := 0x273d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and 0xffffffffffffffffffffffffffffffffffffffff (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.k2)) rfl 9073 rfl fun s834 h834 => ?_
  refine h834.push hc (pc := 0x273e) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 9076 (by decide +kernel) rfl fun s835 h835 => ?_
  refine h835.dup hc 3 (v := 0x120) rfl (pc := 0x2740) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9079 rfl fun s836 h836 => ?_
  refine h836.bin hc (op := .add) rfl (pc := 0x2741) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1a0 (by decide +kernel) 9082 rfl fun s837 h837 => ?_
  refine h837.mstore hc (pc := 0x2742) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [(tm15_size m0 v h0)]; decide +kernel) (by omega) 9088
    rfl fun s838 h838m => ?_
  have h838 := h838m.mem_eq (m' := (tm16 m0 v)) rfl
  refine h838.jump hc (pc := 0x2743) (jumpAt_trie (by decide +kernel)) jd2744 (by omega) 0x2744
    9096 (by decide +kernel) rfl fun s839 h839 => ?_
  refine h839.jumpdest hc (pc := 0x2744) (jumpAt_trie (by decide +kernel)) (by omega) 9097 rfl fun
    s840 h840 => ?_
  refine h840.swap hc 1 (S' := [0x4a65, v.info, 0x120, 0x4a6d, v.x, 0x42ac, v.t, 0x204, 0x0,
    0x4a73, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
    0x91dd7346]) rfl (pc := 0x2745) (nextAt_trie (by decide +kernel))
    (by omega) 9100 rfl fun s841 h841 => ?_
  refine h841.jump hc (pc := 0x2746) (jumpAt_trie (by decide +kernel)) jd4a65 (by omega) 0x4a65
    9108 (by decide +kernel) rfl fun s842 h842 => ?_
  refine h842.jumpdest hc (pc := 0x4a65) (jumpAt_trie (by decide +kernel)) (by omega) 9109 rfl fun
    s843 h843 => ?_
  refine h843.swap hc 3 (S' := [0x42ac, 0x120, 0x4a6d, v.x, v.info, v.t, 0x204, 0x0, 0x4a73,
    0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346])
    rfl (pc := 0x4a66) (nextAt_trie (by decide +kernel))
    (by omega) 9112 rfl fun s844 h844 => ?_
  refine h844.swap hc 0 (S' := [0x120, 0x42ac, 0x4a6d, v.x, v.info, v.t, 0x204, 0x0, 0x4a73,
    0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346])
    rfl (pc := 0x4a67) (nextAt_trie (by decide +kernel))
    (by omega) 9115 rfl fun s845 h845 => ?_
  refine h845.swap hc 2 (S' := [v.x, 0x42ac, 0x4a6d, 0x120, v.info, v.t, 0x204, 0x0, 0x4a73,
    0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346])
    rfl (pc := 0x4a68) (nextAt_trie (by decide +kernel))
    (by omega) 9118 rfl fun s846 h846 => ?_
  refine h846.push hc (pc := 0x4a69) [0x50, 0x7e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x507e 9121 (by decide +kernel) rfl fun s847 h847 => ?_
  refine h847.jump hc (pc := 0x4a6c) (jumpAt_trie (by decide +kernel)) jd507e (by omega) 0x507e
    9129 (by decide +kernel) rfl fun s848 h848 => ?_
  exact k _ h848

/-- Steps 848 to 871 (pc `0x507e` to `0x4a72`, 24 steps, 91 gas). -/
theorem tl8 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (F : Facts v)
    (h848 : Sh W s [v.x, 0x42ac, 0x4a6d, 0x120, v.info, v.t, 0x204, 0x0, 0x4a73, 0x435d, v.m0, v.m1,
      0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm16 m0 v) G 9129)
    (hg : 9220 ≤ G)
    (k : ∀ s', Sh W s' [0x56fc, v.info, 0x120, (0x0 - v.x), v.t, 0x204, 0x0, 0x4a73, 0x435d, v.m0,
      v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm16 m0 v) G 9220 → Reach ⟨0x4a72, ctx, s'⟩ P) :
    Reach ⟨0x507e, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h848.jumpdest hc (pc := 0x507e) (jumpAt_trie (by decide +kernel)) (by omega) 9130 rfl fun
    s849 h849 => ?_
  refine h849.swap hc 0 (S' := [0x42ac, v.x, 0x4a6d, 0x120, v.info, v.t, 0x204, 0x0, 0x4a73,
    0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346])
    rfl (pc := 0x507f) (nextAt_trie (by decide +kernel))
    (by omega) 9133 rfl fun s850 h850 => ?_
  refine h850.push0 hc (pc := 0x5080) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 9135 rfl fun s851 h851 => ?_
  refine h851.dup hc 2 (v := v.x) rfl (pc := 0x5081) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9138 rfl fun s852 h852 => ?_
  refine h852.bin hc (op := .slt) rfl (pc := 0x5082) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 F.xpos 9141 rfl fun s853 h853 => ?_
  refine h853.push hc (pc := 0x5083) [0x50, 0x88] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x5088 9144 (by decide +kernel) rfl fun s854 h854 => ?_
  refine h854.jumpi_fall hc (pc := 0x5086) (jumpAt_trie (by decide +kernel)) (by omega) 9154 rfl
    fun s855 h855 => ?_
  refine h855.jump hc (pc := 0x5087) (jumpAt_trie (by decide +kernel)) jd42ac (by omega) 0x42ac
    9162 (by decide +kernel) rfl fun s856 h856 => ?_
  refine h856.jumpdest hc (pc := 0x42ac) (jumpAt_trie (by decide +kernel)) (by omega) 9163 rfl fun
    s857 h857 => ?_
  refine h857.push hc (pc := 0x42ad) [0x3e, 0x06] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3e06 9166 (by decide +kernel) rfl fun s858 h858 => ?_
  refine h858.jump hc (pc := 0x42b0) (jumpAt_trie (by decide +kernel)) jd3e06 (by omega) 0x3e06
    9174 (by decide +kernel) rfl fun s859 h859 => ?_
  refine h859.jumpdest hc (pc := 0x3e06) (jumpAt_trie (by decide +kernel)) (by omega) 9175 rfl fun
    s860 h860 => ?_
  refine h860.push hc (pc := 0x3e07) [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x8000000000000000000000000000000000000000000000000000000000000000 9178 (by decide +kernel) rfl
      fun s861 h861 => ?_
  refine h861.dup hc 1 (v := v.x) rfl (pc := 0x3e28) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9181 rfl fun s862 h862 => ?_
  refine h862.bin hc (op := .eq) rfl (pc := 0x3e29) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 F.xmin 9184 rfl fun s863 h863 => ?_
  refine h863.push hc (pc := 0x3e2a) [0x2b, 0xd1] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2bd1 9187 (by decide +kernel) rfl fun s864 h864 => ?_
  refine h864.jumpi_fall hc (pc := 0x3e2d) (jumpAt_trie (by decide +kernel)) (by omega) 9197 rfl
    fun s865 h865 => ?_
  refine h865.push0 hc (pc := 0x3e2e) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 9199 rfl fun s866 h866 => ?_
  refine h866.bin hc (op := .sub) rfl (pc := 0x3e2f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (0x0 - v.x) rfl 9202 rfl fun s867 h867 => ?_
  refine h867.swap hc 0 (S' := [0x4a6d, (0x0 - v.x), 0x120, v.info, v.t, 0x204, 0x0, 0x4a73,
    0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346])
    rfl (pc := 0x3e30) (nextAt_trie (by decide +kernel))
    (by omega) 9205 rfl fun s868 h868 => ?_
  refine h868.jump hc (pc := 0x3e31) (jumpAt_trie (by decide +kernel)) jd4a6d (by omega) 0x4a6d
    9213 (by decide +kernel) rfl fun s869 h869 => ?_
  refine h869.jumpdest hc (pc := 0x4a6d) (jumpAt_trie (by decide +kernel)) (by omega) 9214 rfl fun
    s870 h870 => ?_
  refine h870.swap hc 1 (S' := [v.info, 0x120, (0x0 - v.x), v.t, 0x204, 0x0, 0x4a73, 0x435d, v.m0,
    v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (pc := 0x4a6e) (nextAt_trie (by decide +kernel))
    (by omega) 9217 rfl fun s871 h871 => ?_
  refine h871.push hc (pc := 0x4a6f) [0x56, 0xfc] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x56fc 9220 (by decide +kernel) rfl fun s872 h872 => ?_
  exact k _ h872

/-- Steps 872 to 895 (pc `0x4a72` to `0x6d3`, 24 steps, 81 gas): `MLOAD`. -/
theorem tl9 {s : Frame.State} {G : Nat} {m0 : Memory} (R : Req ctx v) (h0 : m0.size = 96)
    (h872 : Sh W s [0x56fc, v.info, 0x120, (0x0 - v.x), v.t, 0x204, 0x0, 0x4a73, 0x435d, v.m0, v.m1,
      0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (tm16 m0 v) G 9220)
    (hg : 9301 ≤ G)
    (k : ∀ s', Sh W s' [0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0x1f,
      0x80, 0x1c0, 0x2b5, 0x570d, 0x1c0, 0x5762, 0x120, 0x0, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x204,
      v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      (tm16 m0 v) G 9301 → Reach ⟨0x6d3, ctx, s'⟩ P) :
    Reach ⟨0x4a72, ctx, s⟩ P := by
  have hc := R.code
  refine h872.jump hc (pc := 0x4a72) (jumpAt_trie (by decide +kernel)) jd56fc (by omega) 0x56fc
    9228 (by decide +kernel) rfl fun s873 h873 => ?_
  refine h873.jumpdest hc (pc := 0x56fc) (jumpAt_trie (by decide +kernel)) (by omega) 9229 rfl fun
    s874 h874 => ?_
  refine h874.swap hc 5 (S' := [0x4a73, 0x120, (0x0 - v.x), v.t, 0x204, 0x0, v.info, 0x435d, v.m0,
    v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (pc := 0x56fd) (nextAt_trie (by decide +kernel))
    (by omega) 9232 rfl fun s875 h875 => ?_
  refine h875.swap hc 3 (S' := [0x204, 0x120, (0x0 - v.x), v.t, 0x4a73, 0x0, v.info, 0x435d, v.m0,
    v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (pc := 0x56fe) (nextAt_trie (by decide +kernel))
    (by omega) 9235 rfl fun s876 h876 => ?_
  refine h876.swap hc 4 (S' := [0x0, 0x120, (0x0 - v.x), v.t, 0x4a73, 0x204, v.info, 0x435d, v.m0,
    v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (pc := 0x56ff) (nextAt_trie (by decide +kernel))
    (by omega) 9238 rfl fun s877 h877 => ?_
  refine h877.push hc (pc := 0x5700) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 9241 (by decide +kernel) rfl fun s878 h878 => ?_
  refine h878.swap hc 1 (S' := [0x120, 0x0, 0x40, (0x0 - v.x), v.t, 0x4a73, 0x204, v.info, 0x435d,
    v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (pc := 0x5702) (nextAt_trie (by decide +kernel))
    (by omega) 9244 rfl fun s879 h879 => ?_
  refine h879.push hc (pc := 0x5703) [0x57, 0x62] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x5762 9247 (by decide +kernel) rfl fun s880 h880 => ?_
  refine h880.push hc (pc := 0x5706) [0x57, 0x0d] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x570d 9250 (by decide +kernel) rfl fun s881 h881 => ?_
  refine h881.push hc (pc := 0x5709) [0x24, 0x09] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2409 9253 (by decide +kernel) rfl fun s882 h882 => ?_
  refine h882.jump hc (pc := 0x570c) (jumpAt_trie (by decide +kernel)) jd2409 (by omega) 0x2409
    9261 (by decide +kernel) rfl fun s883 h883 => ?_
  refine h883.jumpdest hc (pc := 0x2409) (jumpAt_trie (by decide +kernel)) (by omega) 9262 rfl fun
    s884 h884 => ?_
  refine h884.push hc (pc := 0x240a) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 9265 (by decide +kernel) rfl fun s885 h885 => ?_
  refine h885.mload hc (pc := 0x240c) (nextAt_trie (by decide +kernel))
    (by rw [(tm16_size m0 v h0)]; decide +kernel) (by omega) (of_decide_eq_true rfl)
    0x1c0 (tm16_w40 m0 v) 9268 rfl fun s886 h886 => ?_
  refine h886.swap hc 0 (S' := [0x570d, 0x1c0, 0x5762, 0x120, 0x0, 0x40, (0x0 - v.x), v.t, 0x4a73,
    0x204, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
    0x91dd7346]) rfl (pc := 0x240d) (nextAt_trie (by decide +kernel))
    (by omega) 9271 rfl fun s887 h887 => ?_
  refine h887.push hc (pc := 0x240e) [0x02, 0xb5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2b5 9274 (by decide +kernel) rfl fun s888 h888 => ?_
  refine h888.push hc (pc := 0x2411) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 9277 (by decide +kernel) rfl fun s889 h889 => ?_
  refine h889.dup hc 3 (v := 0x1c0) rfl (pc := 0x2413) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 9280 rfl fun s890 h890 => ?_
  refine h890.push hc (pc := 0x2414) [0x06, 0xae] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x6ae 9283 (by decide +kernel) rfl fun s891 h891 => ?_
  refine h891.jump hc (pc := 0x2417) (jumpAt_trie (by decide +kernel)) jd6ae (by omega) 0x6ae 9291
    (by decide +kernel) rfl fun s892 h892 => ?_
  refine h892.jumpdest hc (pc := 0x6ae) (jumpAt_trie (by decide +kernel)) (by omega) 9292 rfl fun
    s893 h893 => ?_
  refine h893.swap hc 0 (S' := [0x80, 0x1c0, 0x2b5, 0x570d, 0x1c0, 0x5762, 0x120, 0x0, 0x40, (0x0 -
    v.x), v.t, 0x4a73, 0x204, v.info, 0x435d, v.m0, v.m1, 0x2b5, 0x2b5, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x6af) (nextAt_trie (by decide +kernel))
    (by omega) 9295 rfl fun s894 h894 => ?_
  refine h894.push hc (pc := 0x6b0) [0x1f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f 9298 (by decide +kernel) rfl fun s895 h895 => ?_
  refine h895.push hc (pc := 0x6b2) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 9301 (by decide +kernel) rfl
      fun s896 h896 => ?_
  exact k _ h896

end Blanc.Lift.UniswapV4.PositionManager.GasCallback
