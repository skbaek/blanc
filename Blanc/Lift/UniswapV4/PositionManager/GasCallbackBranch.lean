import Blanc.Lift.UniswapV4.PositionManager.GasCallbackKit

/-!
# W12: `unlockCallback(bytes)`, the approval check, three ways

From the comparison of the sender with the token's owner (pc `0x32d6`) to the end of the
approval check (pc `0x4a44`), by which of the three ways the sender is approved: it is the owner
(`bh`); it is the address approved for the token, one more hash and `SLOAD` (`ba`); or it is an
operator of the owner, which reads the approved address, the owner again, and the operator flag
(`bo`, three more `SLOAD`s). The three end with the same stack; the scratch memory differs.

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

/-- Steps 638 to 655 (pc `0x32d6` to `0x4a44`, 18 steps, 66 gas). -/
theorem bh0 {s : Frame.State} {G : Nat} (R : Req ctx v) (B : IsHolder v)
    (h638 : Sh W s [(U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), (U256.and
      (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffffffffffff), v.t, v.lockW, (U256.and v.lockW
      0xffffffffffffffffffffffffffffffffffffffff), 0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1,
      0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (hm3 v) G 4538)
    (hg : 4604 ≤ G)
    (k : ∀ s', Sh W s' [0x0, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1,
      0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (hm3 v) G 4604 → Reach ⟨0x4a44, ctx, s'⟩ P) :
    Reach ⟨0x32d6, ctx, s⟩ P := by
  have hc := R.code
  refine h638.bin hc (op := .eq) rfl (pc := 0x32d6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 B.own 4541 rfl fun s639 h639 => ?_
  refine h639.swap hc 2 (S' := [(U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), v.t,
    v.lockW, 0x1, 0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x32d7) (nextAt_trie (by decide +kernel))
    (by omega) 4544 rfl fun s640 h640 => ?_
  refine h640.dup hc 3 (v := 0x1) rfl (pc := 0x32d8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4547 rfl fun s641 h641 => ?_
  refine h641.un hc (op := .iszero) rfl (pc := 0x32d9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 4550 rfl fun s642 h642 => ?_
  refine h642.push hc (pc := 0x32da) [0x33, 0x2a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x332a 4553 (by decide +kernel) rfl fun s643 h643 => ?_
  refine h643.jumpi_fall hc (pc := 0x32dd) (jumpAt_trie (by decide +kernel)) (by omega) 4563 rfl
    fun s644 h644 => ?_
  refine h644.jumpdest hc (pc := 0x32de) (jumpAt_trie (by decide +kernel)) (by omega) 4564 rfl fun
    s645 h645 => ?_
  refine h645.pop hc (pc := 0x32df) (nextAt_trie (by decide +kernel)) (by omega) 4566 rfl fun s646
    h646 => ?_
  refine h646.dup hc 2 (v := 0x1) rfl (pc := 0x32e0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4569 rfl fun s647 h647 => ?_
  refine h647.un hc (op := .iszero) rfl (pc := 0x32e1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 4572 rfl fun s648 h648 => ?_
  refine h648.push hc (pc := 0x32e2) [0x32, 0xea] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x32ea 4575 (by decide +kernel) rfl fun s649 h649 => ?_
  refine h649.jumpi_fall hc (pc := 0x32e5) (jumpAt_trie (by decide +kernel)) (by omega) 4585 rfl
    fun s650 h650 => ?_
  refine h650.pop hc (pc := 0x32e6) (nextAt_trie (by decide +kernel)) (by omega) 4587 rfl fun s651
    h651 => ?_
  refine h651.pop hc (pc := 0x32e7) (nextAt_trie (by decide +kernel)) (by omega) 4589 rfl fun s652
    h652 => ?_
  refine h652.swap hc 0 (S' := [0x4a42, 0x1, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0,
    0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x32e8)
    (nextAt_trie (by decide +kernel))
    (by omega) 4592 rfl fun s653 h653 => ?_
  refine h653.jump hc (pc := 0x32e9) (jumpAt_trie (by decide +kernel)) jd4a42 (by omega) 0x4a42
    4600 (by decide +kernel) rfl fun s654 h654 => ?_
  refine h654.jumpdest hc (pc := 0x4a42) (jumpAt_trie (by decide +kernel)) (by omega) 4601 rfl fun
    s655 h655 => ?_
  refine h655.un hc (op := .iszero) rfl (pc := 0x4a43) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 4604 rfl fun s656 h656 => ?_
  exact k _ h656

/-- Steps 638 to 661 (pc `0x32d6` to `0x3342`, 24 steps, 113 gas): 2 `MSTORE`, `KECCAK256`. -/
theorem ba0 {s : Frame.State} {G : Nat} (R : Req ctx v) (B : IsApproved v)
    (h638 : Sh W s [(U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), (U256.and
      (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffffffffffff), v.t, v.lockW, (U256.and v.lockW
      0xffffffffffffffffffffffffffffffffffffffff), 0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1,
      0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (hm3 v) G 4538)
    (hg : 4651 ≤ G)
    (k : ∀ s', Sh W s' [(keccakTwoWords v.t 0x4), 0xffffffffffffffffffffffffffffffffffffffff,
      (U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), v.lockW, v.t, 0x4a42, v.lockW,
      v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      (am5 v) G 4651 → Reach ⟨0x3342, ctx, s'⟩ P) :
    Reach ⟨0x32d6, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h638.bin hc (op := .eq) rfl (pc := 0x32d6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 B.own 4541 rfl fun s639 h639 => ?_
  refine h639.swap hc 2 (S' := [(U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), v.t,
    v.lockW, 0x0, 0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x32d7) (nextAt_trie (by decide +kernel))
    (by omega) 4544 rfl fun s640 h640 => ?_
  refine h640.dup hc 3 (v := 0x0) rfl (pc := 0x32d8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4547 rfl fun s641 h641 => ?_
  refine h641.un hc (op := .iszero) rfl (pc := 0x32d9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 4550 rfl fun s642 h642 => ?_
  refine h642.push hc (pc := 0x32da) [0x33, 0x2a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x332a 4553 (by decide +kernel) rfl fun s643 h643 => ?_
  refine h643.jumpi_taken hc (pc := 0x32dd) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd332a (by omega) 0x332a 4563
    (by decide +kernel) rfl fun s644 h644 => ?_
  refine h644.jumpdest hc (pc := 0x332a) (jumpAt_trie (by decide +kernel)) (by omega) 4564 rfl fun
    s645 h645 => ?_
  refine h645.swap hc 0 (S' := [v.t, (U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff),
    v.lockW, 0x0, 0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x332b) (nextAt_trie (by decide +kernel))
    (by omega) 4567 rfl fun s646 h646 => ?_
  refine h646.dup hc 0 (v := v.t) rfl (pc := 0x332c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4570 rfl fun s647 h647 => ?_
  refine h647.swap hc 3 (S' := [0x0, v.t, (U256.and v.lockW
    0xffffffffffffffffffffffffffffffffffffffff), v.lockW, v.t, 0x4a42, v.lockW, v.x, v.t, 0x204,
    v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (pc := 0x332d) (nextAt_trie (by decide +kernel))
    (by omega) 4573 rfl fun s648 h648 => ?_
  refine h648.pop hc (pc := 0x332e) (nextAt_trie (by decide +kernel)) (by omega) 4575 rfl fun s649
    h649 => ?_
  refine h649.push0 hc (pc := 0x332f) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 4577 rfl fun s650 h650 => ?_
  refine h650.mstore hc (pc := 0x3330) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(hm3_size v)]; decide +kernel) (by omega) 4580
    rfl fun s651 h651m => ?_
  have h651 := h651m.mem_eq (m' := (am4 v)) rfl
  refine h651.push hc (pc := 0x3331) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 4583 (by decide +kernel) rfl fun s652 h652 => ?_
  refine h652.push hc (pc := 0x3333) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 4586 (by decide +kernel) rfl fun s653 h653 => ?_
  refine h653.mstore hc (pc := 0x3335) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(am4_size v)]; decide +kernel) (by omega) 4589
    rfl fun s654 h654m => ?_
  have h654 := h654m.mem_eq (m' := (am5 v)) rfl
  refine h654.push hc (pc := 0x3336) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 4592 (by decide +kernel) rfl fun s655 h655 => ?_
  refine h655.push hc (pc := 0x3338) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 4595 (by decide +kernel) rfl fun s656 h656 => ?_
  refine h656.push hc (pc := 0x333a) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 4598 (by decide +kernel) rfl fun s657 h657 => ?_
  refine h657.shl hc (pc := 0x333c) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 4601 rfl fun s658 h658 => ?_
  refine h658.bin hc (op := .sub) rfl (pc := 0x333d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 4604 rfl fun s659 h659 => ?_
  refine h659.push hc (pc := 0x333e) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 4607 (by decide +kernel) rfl fun s660 h660 => ?_
  refine h660.push0 hc (pc := 0x3340) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 4609 rfl fun s661 h661 => ?_
  refine h661.keccak hc (pc := 0x3341) (nextAt_trie (by decide +kernel))
    (by rw [(am5_size v)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (keccakTwoWords v.t 0x4) (scratch_hash _ _ _ (am5_w0 v) (am5_w20 v)) 4651 rfl fun s662 h662 =>
      ?_
  exact k _ h662

/-- Steps 662 to 680 (pc `0x3342` to `0x4a44`, 19 steps, 2163 gas): `SLOAD`. -/
theorem ba1 {s : Frame.State} {G : Nat} (R : Req ctx v) (Rd : Reads W ctx v) (B : IsApproved v)
    (h662 : Sh W s [(keccakTwoWords v.t 0x4), 0xffffffffffffffffffffffffffffffffffffffff, (U256.and
      v.lockW 0xffffffffffffffffffffffffffffffffffffffff), v.lockW, v.t, 0x4a42, v.lockW, v.x, v.t,
      0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (am5 v) G 4651)
    (hg : 6814 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [0x0, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5,
      0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (am5 v) G' 6814 → Reach ⟨0x4a44, ctx, s'⟩ P) :
    Reach ⟨0x3342, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h662.sload hc (pc := 0x3342) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 6751 rfl fun s663 G663 hG663 hG663' h663r => ?_
  have h663 := h663r.top_eq Rd.approved
  refine h663.bin hc (op := .and) rfl (pc := 0x3343) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and v.apw 0xffffffffffffffffffffffffffffffffffffffff) rfl 6754 rfl fun s664 h664 => ?_
  refine h664.bin hc (op := .eq) rfl (pc := 0x3344) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 B.app 6757 rfl fun s665 h665 => ?_
  refine h665.swap hc 1 (S' := [v.t, v.lockW, 0x1, 0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1,
    0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x3345)
    (nextAt_trie (by decide +kernel))
    (by omega) 6760 rfl fun s666 h666 => ?_
  refine h666.push0 hc (pc := 0x3346) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 6762 rfl fun s667 h667 => ?_
  refine h667.push hc (pc := 0x3347) [0x32, 0xde] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x32de 6765 (by decide +kernel) rfl fun s668 h668 => ?_
  refine h668.jump hc (pc := 0x334a) (jumpAt_trie (by decide +kernel)) jd32de (by omega) 0x32de
    6773 (by decide +kernel) rfl fun s669 h669 => ?_
  refine h669.jumpdest hc (pc := 0x32de) (jumpAt_trie (by decide +kernel)) (by omega) 6774 rfl fun
    s670 h670 => ?_
  refine h670.pop hc (pc := 0x32df) (nextAt_trie (by decide +kernel)) (by omega) 6776 rfl fun s671
    h671 => ?_
  refine h671.dup hc 2 (v := 0x1) rfl (pc := 0x32e0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 6779 rfl fun s672 h672 => ?_
  refine h672.un hc (op := .iszero) rfl (pc := 0x32e1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 6782 rfl fun s673 h673 => ?_
  refine h673.push hc (pc := 0x32e2) [0x32, 0xea] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x32ea 6785 (by decide +kernel) rfl fun s674 h674 => ?_
  refine h674.jumpi_fall hc (pc := 0x32e5) (jumpAt_trie (by decide +kernel)) (by omega) 6795 rfl
    fun s675 h675 => ?_
  refine h675.pop hc (pc := 0x32e6) (nextAt_trie (by decide +kernel)) (by omega) 6797 rfl fun s676
    h676 => ?_
  refine h676.pop hc (pc := 0x32e7) (nextAt_trie (by decide +kernel)) (by omega) 6799 rfl fun s677
    h677 => ?_
  refine h677.swap hc 0 (S' := [0x4a42, 0x1, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0,
    0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x32e8)
    (nextAt_trie (by decide +kernel))
    (by omega) 6802 rfl fun s678 h678 => ?_
  refine h678.jump hc (pc := 0x32e9) (jumpAt_trie (by decide +kernel)) jd4a42 (by omega) 0x4a42
    6810 (by decide +kernel) rfl fun s679 h679 => ?_
  refine h679.jumpdest hc (pc := 0x4a42) (jumpAt_trie (by decide +kernel)) (by omega) 6811 rfl fun
    s680 h680 => ?_
  refine h680.un hc (op := .iszero) rfl (pc := 0x4a43) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 6814 rfl fun s681 h681 => ?_
  exact k _ _ hG663 hG663' h681

/-- Steps 638 to 661 (pc `0x32d6` to `0x3342`, 24 steps, 113 gas): 2 `MSTORE`, `KECCAK256`. -/
theorem bo0 {s : Frame.State} {G : Nat} (R : Req ctx v) (B : IsOperator v)
    (h638 : Sh W s [(U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), (U256.and
      (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffffffffffff), v.t, v.lockW, (U256.and v.lockW
      0xffffffffffffffffffffffffffffffffffffffff), 0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1,
      0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (hm3 v) G 4538)
    (hg : 4651 ≤ G)
    (k : ∀ s', Sh W s' [(keccakTwoWords v.t 0x4), 0xffffffffffffffffffffffffffffffffffffffff,
      (U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), v.lockW, v.t, 0x4a42, v.lockW,
      v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      (om5 v) G 4651 → Reach ⟨0x3342, ctx, s'⟩ P) :
    Reach ⟨0x32d6, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h638.bin hc (op := .eq) rfl (pc := 0x32d6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 B.own 4541 rfl fun s639 h639 => ?_
  refine h639.swap hc 2 (S' := [(U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), v.t,
    v.lockW, 0x0, 0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x32d7) (nextAt_trie (by decide +kernel))
    (by omega) 4544 rfl fun s640 h640 => ?_
  refine h640.dup hc 3 (v := 0x0) rfl (pc := 0x32d8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4547 rfl fun s641 h641 => ?_
  refine h641.un hc (op := .iszero) rfl (pc := 0x32d9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 4550 rfl fun s642 h642 => ?_
  refine h642.push hc (pc := 0x32da) [0x33, 0x2a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x332a 4553 (by decide +kernel) rfl fun s643 h643 => ?_
  refine h643.jumpi_taken hc (pc := 0x32dd) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd332a (by omega) 0x332a 4563
    (by decide +kernel) rfl fun s644 h644 => ?_
  refine h644.jumpdest hc (pc := 0x332a) (jumpAt_trie (by decide +kernel)) (by omega) 4564 rfl fun
    s645 h645 => ?_
  refine h645.swap hc 0 (S' := [v.t, (U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff),
    v.lockW, 0x0, 0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x332b) (nextAt_trie (by decide +kernel))
    (by omega) 4567 rfl fun s646 h646 => ?_
  refine h646.dup hc 0 (v := v.t) rfl (pc := 0x332c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 4570 rfl fun s647 h647 => ?_
  refine h647.swap hc 3 (S' := [0x0, v.t, (U256.and v.lockW
    0xffffffffffffffffffffffffffffffffffffffff), v.lockW, v.t, 0x4a42, v.lockW, v.x, v.t, 0x204,
    v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (pc := 0x332d) (nextAt_trie (by decide +kernel))
    (by omega) 4573 rfl fun s648 h648 => ?_
  refine h648.pop hc (pc := 0x332e) (nextAt_trie (by decide +kernel)) (by omega) 4575 rfl fun s649
    h649 => ?_
  refine h649.push0 hc (pc := 0x332f) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 4577 rfl fun s650 h650 => ?_
  refine h650.mstore hc (pc := 0x3330) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(hm3_size v)]; decide +kernel) (by omega) 4580
    rfl fun s651 h651m => ?_
  have h651 := h651m.mem_eq (m' := (om4 v)) rfl
  refine h651.push hc (pc := 0x3331) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 4583 (by decide +kernel) rfl fun s652 h652 => ?_
  refine h652.push hc (pc := 0x3333) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 4586 (by decide +kernel) rfl fun s653 h653 => ?_
  refine h653.mstore hc (pc := 0x3335) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(om4_size v)]; decide +kernel) (by omega) 4589
    rfl fun s654 h654m => ?_
  have h654 := h654m.mem_eq (m' := (om5 v)) rfl
  refine h654.push hc (pc := 0x3336) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 4592 (by decide +kernel) rfl fun s655 h655 => ?_
  refine h655.push hc (pc := 0x3338) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 4595 (by decide +kernel) rfl fun s656 h656 => ?_
  refine h656.push hc (pc := 0x333a) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 4598 (by decide +kernel) rfl fun s657 h657 => ?_
  refine h657.shl hc (pc := 0x333c) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 4601 rfl fun s658 h658 => ?_
  refine h658.bin hc (op := .sub) rfl (pc := 0x333d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 4604 rfl fun s659 h659 => ?_
  refine h659.push hc (pc := 0x333e) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 4607 (by decide +kernel) rfl fun s660 h660 => ?_
  refine h660.push0 hc (pc := 0x3340) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 4609 rfl fun s661 h661 => ?_
  refine h661.keccak hc (pc := 0x3341) (nextAt_trie (by decide +kernel))
    (by rw [(om5_size v)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (keccakTwoWords v.t 0x4) (scratch_hash _ _ _ (om5_w0 v) (om5_w20 v)) 4651 rfl fun s662 h662 =>
      ?_
  exact k _ h662

/-- Steps 662 to 685 (pc `0x3342` to `0x32fb`, 24 steps, 2174 gas): `SLOAD`. -/
theorem bo1 {s : Frame.State} {G : Nat} (R : Req ctx v) (Rd : Reads W ctx v) (B : IsOperator v)
    (h662 : Sh W s [(keccakTwoWords v.t 0x4), 0xffffffffffffffffffffffffffffffffffffffff, (U256.and
      v.lockW 0xffffffffffffffffffffffffffffffffffffffff), v.lockW, v.t, 0x4a42, v.lockW, v.x, v.t,
      0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (om5 v) G 4651)
    (hg : 6825 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [0x3303,
      0xffffffffffffffffffffffffffffffffffffffff, v.lockW, v.t, 0xff, 0x4a42, v.lockW, v.x, v.t,
      0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (om5 v) G' 6825 → Reach ⟨0x32fb, ctx, s'⟩ P) :
    Reach ⟨0x3342, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h662.sload hc (pc := 0x3342) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 6751 rfl fun s663 G663 hG663 hG663' h663r => ?_
  have h663 := h663r.top_eq Rd.approved
  refine h663.bin hc (op := .and) rfl (pc := 0x3343) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and v.apw 0xffffffffffffffffffffffffffffffffffffffff) rfl 6754 rfl fun s664 h664 => ?_
  refine h664.bin hc (op := .eq) rfl (pc := 0x3344) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 B.app 6757 rfl fun s665 h665 => ?_
  refine h665.swap hc 1 (S' := [v.t, v.lockW, 0x0, 0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1,
    0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x3345)
    (nextAt_trie (by decide +kernel))
    (by omega) 6760 rfl fun s666 h666 => ?_
  refine h666.push0 hc (pc := 0x3346) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 6762 rfl fun s667 h667 => ?_
  refine h667.push hc (pc := 0x3347) [0x32, 0xde] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x32de 6765 (by decide +kernel) rfl fun s668 h668 => ?_
  refine h668.jump hc (pc := 0x334a) (jumpAt_trie (by decide +kernel)) jd32de (by omega) 0x32de
    6773 (by decide +kernel) rfl fun s669 h669 => ?_
  refine h669.jumpdest hc (pc := 0x32de) (jumpAt_trie (by decide +kernel)) (by omega) 6774 rfl fun
    s670 h670 => ?_
  refine h670.pop hc (pc := 0x32df) (nextAt_trie (by decide +kernel)) (by omega) 6776 rfl fun s671
    h671 => ?_
  refine h671.dup hc 2 (v := 0x0) rfl (pc := 0x32e0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 6779 rfl fun s672 h672 => ?_
  refine h672.un hc (op := .iszero) rfl (pc := 0x32e1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 6782 rfl fun s673 h673 => ?_
  refine h673.push hc (pc := 0x32e2) [0x32, 0xea] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x32ea 6785 (by decide +kernel) rfl fun s674 h674 => ?_
  refine h674.jumpi_taken hc (pc := 0x32e5) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd32ea (by omega) 0x32ea 6795
    (by decide +kernel) rfl fun s675 h675 => ?_
  refine h675.jumpdest hc (pc := 0x32ea) (jumpAt_trie (by decide +kernel)) (by omega) 6796 rfl fun
    s676 h676 => ?_
  refine h676.push hc (pc := 0x32eb) [0xff] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xff 6799 (by decide +kernel) rfl fun s677 h677 => ?_
  refine h677.swap hc 2 (S' := [0x0, v.t, v.lockW, 0xff, 0x4a42, v.lockW, v.x, v.t, 0x204, v.m0,
    v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (pc := 0x32ed) (nextAt_trie (by decide +kernel))
    (by omega) 6802 rfl fun s678 h678 => ?_
  refine h678.pop hc (pc := 0x32ee) (nextAt_trie (by decide +kernel)) (by omega) 6804 rfl fun s679
    h679 => ?_
  refine h679.swap hc 0 (S' := [v.lockW, v.t, 0xff, 0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1,
    0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x32ef)
    (nextAt_trie (by decide +kernel))
    (by omega) 6807 rfl fun s680 h680 => ?_
  refine h680.push hc (pc := 0x32f0) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 6810 (by decide +kernel) rfl fun s681 h681 => ?_
  refine h681.push hc (pc := 0x32f2) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 6813 (by decide +kernel) rfl fun s682 h682 => ?_
  refine h682.push hc (pc := 0x32f4) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 6816 (by decide +kernel) rfl fun s683 h683 => ?_
  refine h683.shl hc (pc := 0x32f6) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 6819 rfl fun s684 h684 => ?_
  refine h684.bin hc (op := .sub) rfl (pc := 0x32f7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 6822 rfl fun s685 h685 => ?_
  refine h685.push hc (pc := 0x32f8) [0x33, 0x03] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3303 6825 (by decide +kernel) rfl fun s686 h686 => ?_
  exact k _ _ hG663 hG663' h686

/-- Steps 686 to 709 (pc `0x32fb` to `0x2664`, 24 steps, 2209 gas): 2 `MSTORE`, `KECCAK256`,
  `SLOAD`. -/
theorem bo2 {s : Frame.State} {G : Nat} (R : Req ctx v) (Rd : Reads W ctx v) (F : Facts v)
    (h686 : Sh W s [0x3303, 0xffffffffffffffffffffffffffffffffffffffff, v.lockW, v.t, 0xff, 0x4a42,
      v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2,
      0xe4, 0x91dd7346]
      (om5 v) G 6825)
    (hg : 9034 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [0x0, 0x2b5, 0x3303, (U256.and v.ow
      0xffffffffffffffffffffffffffffffffffffffff), 0xffffffffffffffffffffffffffffffffffffffff,
      v.lockW, 0x3325, 0xff, 0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0,
      0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (om7 v) G' 9034 → Reach ⟨0x2664, ctx, s'⟩ P) :
    Reach ⟨0x32fb, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h686.push hc (pc := 0x32fb) [0x33, 0x25] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3325 6828 (by decide +kernel) rfl fun s687 h687 => ?_
  refine h687.swap hc 3 (S' := [v.t, 0x3303, 0xffffffffffffffffffffffffffffffffffffffff, v.lockW,
    0x3325, 0xff, 0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x32fe) (nextAt_trie (by decide +kernel))
    (by omega) 6831 rfl fun s688 h688 => ?_
  refine h688.push hc (pc := 0x32ff) [0x26, 0x48] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2648 6834 (by decide +kernel) rfl fun s689 h689 => ?_
  refine h689.jump hc (pc := 0x3302) (jumpAt_trie (by decide +kernel)) jd2648 (by omega) 0x2648
    6842 (by decide +kernel) rfl fun s690 h690 => ?_
  refine h690.jumpdest hc (pc := 0x2648) (jumpAt_trie (by decide +kernel)) (by omega) 6843 rfl fun
    s691 h691 => ?_
  refine h691.push0 hc (pc := 0x2649) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 6845 rfl fun s692 h692 => ?_
  refine h692.mstore hc (pc := 0x264a) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(om5_size v)]; decide +kernel) (by omega) 6848
    rfl fun s693 h693m => ?_
  have h693 := h693m.mem_eq (m' := (om6 v)) rfl
  refine h693.push hc (pc := 0x264b) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 6851 (by decide +kernel) rfl fun s694 h694 => ?_
  refine h694.push hc (pc := 0x264d) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 6854 (by decide +kernel) rfl fun s695 h695 => ?_
  refine h695.mstore hc (pc := 0x264f) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(om6_size v)]; decide +kernel) (by omega) 6857
    rfl fun s696 h696m => ?_
  have h696 := h696m.mem_eq (m' := (om7 v)) rfl
  refine h696.push hc (pc := 0x2650) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 6860 (by decide +kernel) rfl fun s697 h697 => ?_
  refine h697.push hc (pc := 0x2652) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 6863 (by decide +kernel) rfl fun s698 h698 => ?_
  refine h698.push hc (pc := 0x2654) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 6866 (by decide +kernel) rfl fun s699 h699 => ?_
  refine h699.shl hc (pc := 0x2656) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 6869 rfl fun s700 h700 => ?_
  refine h700.bin hc (op := .sub) rfl (pc := 0x2657) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 6872 rfl fun s701 h701 => ?_
  refine h701.push hc (pc := 0x2658) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 6875 (by decide +kernel) rfl fun s702 h702 => ?_
  refine h702.push0 hc (pc := 0x265a) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 6877 rfl fun s703 h703 => ?_
  refine h703.keccak hc (pc := 0x265b) (nextAt_trie (by decide +kernel))
    (by rw [(om7_size v)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (keccakTwoWords v.t 0x2) (scratch_hash _ _ _ (om7_w0 v) (om7_w20 v)) 6919 rfl fun s704 h704 =>
      ?_
  refine h704.sload hc (pc := 0x265c) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 9019 rfl fun s705 G705 hG705 hG705' h705r => ?_
  have h705 := h705r.top_eq Rd.owner
  refine h705.bin hc (op := .and) rfl (pc := 0x265d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff) rfl 9022 rfl fun s706 h706 => ?_
  refine h706.swap hc 0 (S' := [0x3303, (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff),
    0xffffffffffffffffffffffffffffffffffffffff, v.lockW, 0x3325, 0xff, 0x4a42, v.lockW, v.x, v.t,
    0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (pc := 0x265e) (nextAt_trie (by decide +kernel))
    (by omega) 9025 rfl fun s707 h707 => ?_
  refine h707.push hc (pc := 0x265f) [0x02, 0xb5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2b5 9028 (by decide +kernel) rfl fun s708 h708 => ?_
  refine h708.dup hc 2 (v := (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff)) rfl
    (pc := 0x2662) (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 9031 rfl
    fun s709 h709 => ?_
  refine h709.un hc (op := .iszero) rfl (pc := 0x2663) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 F.ownerNZ 9034 rfl fun s710 h710 => ?_
  exact k _ _ hG705 hG705' h710

/-- Steps 710 to 733 (pc `0x2664` to `0x3317`, 24 steps, 125 gas): 2 `MSTORE`, `KECCAK256`. -/
theorem bo3 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h710 : Sh W s [0x0, 0x2b5, 0x3303, (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff),
      0xffffffffffffffffffffffffffffffffffffffff, v.lockW, 0x3325, 0xff, 0x4a42, v.lockW, v.x, v.t,
      0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (om7 v) G 9034)
    (hg : 9159 ≤ G)
    (k : ∀ s', Sh W s' [0xa0, 0x1, 0x1, v.lockW, v.opInner, 0x3325, 0xff, 0x4a42, v.lockW, v.x,
      v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (om9 v) G 9159 → Reach ⟨0x3317, ctx, s'⟩ P) :
    Reach ⟨0x2664, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h710.un hc (op := .iszero) rfl (pc := 0x2664) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 9037 rfl fun s711 h711 => ?_
  refine h711.push hc (pc := 0x2665) [0x25, 0xe3] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x25e3 9040 (by decide +kernel) rfl fun s712 h712 => ?_
  refine h712.jump hc (pc := 0x2668) (jumpAt_trie (by decide +kernel)) jd25e3 (by omega) 0x25e3
    9048 (by decide +kernel) rfl fun s713 h713 => ?_
  refine h713.jumpdest hc (pc := 0x25e3) (jumpAt_trie (by decide +kernel)) (by omega) 9049 rfl fun
    s714 h714 => ?_
  refine h714.un hc (op := .iszero) rfl (pc := 0x25e4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 9052 rfl fun s715 h715 => ?_
  refine h715.push hc (pc := 0x25e5) [0x25, 0xea] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x25ea 9055 (by decide +kernel) rfl fun s716 h716 => ?_
  refine h716.jumpi_fall hc (pc := 0x25e8) (jumpAt_trie (by decide +kernel)) (by omega) 9065 rfl
    fun s717 h717 => ?_
  refine h717.jump hc (pc := 0x25e9) (jumpAt_trie (by decide +kernel)) jd2b5 (by omega) 0x2b5 9073
    (by decide +kernel) rfl fun s718 h718 => ?_
  refine h718.jumpdest hc (pc := 0x2b5) (jumpAt_trie (by decide +kernel)) (by omega) 9074 rfl fun
    s719 h719 => ?_
  refine h719.jump hc (pc := 0x2b6) (jumpAt_trie (by decide +kernel)) jd3303 (by omega) 0x3303 9082
    (by decide +kernel) rfl fun s720 h720 => ?_
  refine h720.jumpdest hc (pc := 0x3303) (jumpAt_trie (by decide +kernel)) (by omega) 9083 rfl fun
    s721 h721 => ?_
  refine h721.bin hc (op := .and) rfl (pc := 0x3304) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffffffffffff) rfl 9086 rfl fun s722 h722 => ?_
  refine h722.push0 hc (pc := 0x3305) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 9088 rfl fun s723 h723 => ?_
  refine h723.mstore hc (pc := 0x3306) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(om7_size v)]; decide +kernel) (by omega) 9091
    rfl fun s724 h724m => ?_
  have h724 := h724m.mem_eq (m' := (om8 v)) rfl
  refine h724.push hc (pc := 0x3307) [0x05] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x5 9094 (by decide +kernel) rfl fun s725 h725 => ?_
  refine h725.push hc (pc := 0x3309) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 9097 (by decide +kernel) rfl fun s726 h726 => ?_
  refine h726.mstore hc (pc := 0x330b) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(om8_size v)]; decide +kernel) (by omega) 9100
    rfl fun s727 h727m => ?_
  have h727 := h727m.mem_eq (m' := (om9 v)) rfl
  refine h727.push hc (pc := 0x330c) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 9103 (by decide +kernel) rfl fun s728 h728 => ?_
  refine h728.push0 hc (pc := 0x330e) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 9105 rfl fun s729 h729 => ?_
  refine h729.keccak hc (pc := 0x330f) (nextAt_trie (by decide +kernel))
    (by rw [(om9_size v)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    v.opInner (scratch_hash _ _ _ (om9_w0 v) (om9_w20 v)) 9147 rfl fun s730 h730 => ?_
  refine h730.swap hc 0 (S' := [v.lockW, v.opInner, 0x3325, 0xff, 0x4a42, v.lockW, v.x, v.t, 0x204,
    v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (pc := 0x3310) (nextAt_trie (by decide +kernel))
    (by omega) 9150 rfl fun s731 h731 => ?_
  refine h731.push hc (pc := 0x3311) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 9153 (by decide +kernel) rfl fun s732 h732 => ?_
  refine h732.push hc (pc := 0x3313) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 9156 (by decide +kernel) rfl fun s733 h733 => ?_
  refine h733.push hc (pc := 0x3315) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 9159 (by decide +kernel) rfl fun s734 h734 => ?_
  exact k _ h734

/-- Steps 734 to 752 (pc `0x3317` to `0x4a44`, 19 steps, 2197 gas): 2 `MSTORE`, `KECCAK256`,
  `SLOAD`. -/
theorem bo4 {s : Frame.State} {G : Nat} (R : Req ctx v) (Rd : Reads W ctx v) (B : IsOperator v)
    (h734 : Sh W s [0xa0, 0x1, 0x1, v.lockW, v.opInner, 0x3325, 0xff, 0x4a42, v.lockW, v.x, v.t,
      0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (om9 v) G 9159)
    (hg : 11356 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [0x0, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5,
      0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (om11 v) G' 11356 → Reach ⟨0x4a44, ctx, s'⟩ P) :
    Reach ⟨0x3317, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h734.shl hc (pc := 0x3317) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 9162 rfl fun s735 h735 => ?_
  refine h735.bin hc (op := .sub) rfl (pc := 0x3318) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 9165 rfl fun s736 h736 => ?_
  refine h736.bin hc (op := .and) rfl (pc := 0x3319) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.lockW) rfl 9168 rfl fun s737 h737 => ?_
  refine h737.push0 hc (pc := 0x331a) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 9170 rfl fun s738 h738 => ?_
  refine h738.mstore hc (pc := 0x331b) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(om9_size v)]; decide +kernel) (by omega) 9173
    rfl fun s739 h739m => ?_
  have h739 := h739m.mem_eq (m' := (om10 v)) rfl
  refine h739.push hc (pc := 0x331c) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 9176 (by decide +kernel) rfl fun s740 h740 => ?_
  refine h740.mstore hc (pc := 0x331e) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(om10_size v)]; decide +kernel) (by omega) 9179
    rfl fun s741 h741m => ?_
  have h741 := h741m.mem_eq (m' := (om11 v)) rfl
  refine h741.push hc (pc := 0x331f) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 9182 (by decide +kernel) rfl fun s742 h742 => ?_
  refine h742.push0 hc (pc := 0x3321) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 9184 rfl fun s743 h743 => ?_
  refine h743.keccak hc (pc := 0x3322) (nextAt_trie (by decide +kernel))
    (by rw [(om11_size v)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (keccakTwoWords (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.lockW) v.opInner)
      (scratch_hash _ _ _ (om11_w0 v) (om11_w20 v)) 9226 rfl fun s744 h744 => ?_
  refine h744.swap hc 0 (S' := [0x3325, (keccakTwoWords (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.lockW) v.opInner), 0xff, 0x4a42, v.lockW, v.x,
    v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346])
    rfl (pc := 0x3323) (nextAt_trie (by decide +kernel))
    (by omega) 9229 rfl fun s745 h745 => ?_
  refine h745.jump hc (pc := 0x3324) (jumpAt_trie (by decide +kernel)) jd3325 (by omega) 0x3325
    9237 (by decide +kernel) rfl fun s746 h746 => ?_
  refine h746.jumpdest hc (pc := 0x3325) (jumpAt_trie (by decide +kernel)) (by omega) 9238 rfl fun
    s747 h747 => ?_
  refine h747.sload hc (pc := 0x3326) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 11338 rfl fun s748 G748 hG748 hG748' h748r => ?_
  have h748 := h748r.top_eq Rd.operator
  refine h748.bin hc (op := .and) rfl (pc := 0x3327) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and v.opw 0xff) rfl 11341 rfl fun s749 h749 => ?_
  refine h749.swap hc 0 (S' := [0x4a42, (U256.and v.opw 0xff), v.lockW, v.x, v.t, 0x204, v.m0, v.m1,
    0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x3328)
    (nextAt_trie (by decide +kernel))
    (by omega) 11344 rfl fun s750 h750 => ?_
  refine h750.jump hc (pc := 0x3329) (jumpAt_trie (by decide +kernel)) jd4a42 (by omega) 0x4a42
    11352 (by decide +kernel) rfl fun s751 h751 => ?_
  refine h751.jumpdest hc (pc := 0x4a42) (jumpAt_trie (by decide +kernel)) (by omega) 11353 rfl fun
    s752 h752 => ?_
  refine h752.un hc (op := .iszero) rfl (pc := 0x4a43) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 B.opr 11356 rfl fun s753 h753 => ?_
  exact k _ _ hG748 hG748' h753

end Blanc.Lift.UniswapV4.PositionManager.GasCallback
