import Blanc.Lift.UniswapV4.PositionManager.GasCallbackKit

/-!
# W12: `unlockCallback(bytes)`, the decrease's parameters and the owner read

The second half of the head: the decode of the two actions' parameters is finished, the
`DECREASE_LIQUIDITY` arm (action `0x01`) is selected and its parameters read (the token `v.t`, the
amount `v.x`, the two minima `v.m0`, `v.m1`, empty hook data), the lock's transient word (the sender) is
read, and `_ownerOf[t]` is hashed and read (one `SLOAD`), up to the comparison of the sender with
the owner at pc `0x32d6`.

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

/-- Steps 413 to 436 (pc `0x3783` to `0x279c`, 24 steps, 82 gas): `CALLDATALOAD`. -/
theorem hd11 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h413 : Sh W s [0x1, 0x0, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      hm1 G 1536)
    (hg : 1618 ≤ G)
    (k : ∀ s', Sh W s' [0x40, 0xe4, 0x3794, 0xa4, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      hm1 G 1618 → Reach ⟨0x279c, ctx, s'⟩ P) :
    Reach ⟨0x3783, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h413.swap hc 0 (S' := [0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (pc := 0x3783) (nextAt_trie (by decide +kernel))
    (by omega) 1539 rfl fun s414 h414 => ?_
  refine h414.push hc (pc := 0x3784) [0x37, 0x9e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x379e 1542 (by decide +kernel) rfl fun s415 h415 => ?_
  refine h415.dup hc 1 (v := 0x0) rfl (pc := 0x3787) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1545 rfl fun s416 h416 => ?_
  refine h416.dup hc 5 (v := 0xa4) rfl (pc := 0x3788) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1548 rfl fun s417 h417 => ?_
  refine h417.bin hc (op := .add) rfl (pc := 0x3789) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa4 (by decide +kernel) 1551 rfl fun s418 h418 => ?_
  refine h418.push hc (pc := 0x378a) [0x37, 0x94] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3794 1554 (by decide +kernel) rfl fun s419 h419 => ?_
  refine h419.dup hc 3 (v := 0x0) rfl (pc := 0x378d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1557 rfl fun s420 h420 => ?_
  refine h420.dup hc 8 (v := 0x2) rfl (pc := 0x378e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1560 rfl fun s421 h421 => ?_
  refine h421.dup hc 11 (v := 0xe4) rfl (pc := 0x378f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1563 rfl fun s422 h422 => ?_
  refine h422.push hc (pc := 0x3790) [0x27, 0x8c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x278c 1566 (by decide +kernel) rfl fun s423 h423 => ?_
  refine h423.jump hc (pc := 0x3793) (jumpAt_trie (by decide +kernel)) jd278c (by omega) 0x278c
    1574 (by decide +kernel) rfl fun s424 h424 => ?_
  refine h424.jumpdest hc (pc := 0x278c) (jumpAt_trie (by decide +kernel)) (by omega) 1575 rfl fun
    s425 h425 => ?_
  refine h425.swap hc 1 (S' := [0x0, 0x2, 0xe4, 0x3794, 0xa4, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2,
    0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x278d) (nextAt_trie (by decide +kernel))
    (by omega) 1578 rfl fun s426 h426 => ?_
  refine h426.swap hc 0 (S' := [0x2, 0x0, 0xe4, 0x3794, 0xa4, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2,
    0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x278e) (nextAt_trie (by decide +kernel))
    (by omega) 1581 rfl fun s427 h427 => ?_
  refine h427.dup hc 1 (v := 0x0) rfl (pc := 0x278f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1584 rfl fun s428 h428 => ?_
  refine h428.bin hc (op := .lt) rfl (pc := 0x2790) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 1587 rfl fun s429 h429 => ?_
  refine h429.un hc (op := .iszero) rfl (pc := 0x2791) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1590 rfl fun s430 h430 => ?_
  refine h430.push hc (pc := 0x2792) [0x27, 0xec] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x27ec 1593 (by decide +kernel) rfl fun s431 h431 => ?_
  refine h431.jumpi_fall hc (pc := 0x2795) (jumpAt_trie (by decide +kernel)) (by omega) 1603 rfl
    fun s432 h432 => ?_
  refine h432.push hc (pc := 0x2796) [0x05] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x5 1606 (by decide +kernel) rfl fun s433 h433 => ?_
  refine h433.shl hc (pc := 0x2798) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1609 rfl fun s434 h434 => ?_
  refine h434.dup hc 1 (v := 0xe4) rfl (pc := 0x2799) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1612 rfl fun s435 h435 => ?_
  refine h435.bin hc (op := .add) rfl (pc := 0x279a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xe4 (by decide +kernel) 1615 rfl fun s436 h436 => ?_
  refine h436.calldataload hc (pc := 0x279b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1618 rfl fun s437 h437r => ?_
  have h437 := h437r.top_eq R.we4
  exact k _ h437

/-- Steps 437 to 460 (pc `0x279c` to `0x27e1`, 24 steps, 85 gas): `CALLDATASIZE`, `CALLDATALOAD`. -/
theorem hd12 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h437 : Sh W s [0x40, 0xe4, 0x3794, 0xa4, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      hm1 G 1618)
    (hg : 1703 ≤ G)
    (k : ∀ s', Sh W s' [0xc0, 0x144, 0x3794, 0xc0, 0xa4, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2,
      0xe4, 0x91dd7346]
      hm1 G 1703 → Reach ⟨0x27e1, ctx, s'⟩ P) :
    Reach ⟨0x279c, ctx, s⟩ P := by
  have hc := R.code
  refine h437.swap hc 0 (S' := [0xe4, 0x40, 0x3794, 0xa4, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2,
    0xe4, 0x91dd7346]) rfl (pc := 0x279c) (nextAt_trie (by decide +kernel))
    (by omega) 1621 rfl fun s438 h438 => ?_
  refine h438.push hc (pc := 0x279d) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xe1] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1 1624 (by decide +kernel) rfl
      fun s439 h439 => ?_
  refine h439.dup hc 1 (v := 0xe4) rfl (pc := 0x27be) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1627 rfl fun s440 h440 => ?_
  refine h440.calldatasize hc (pc := 0x27bf) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1629 rfl fun s441 h441r => ?_
  have h441 := h441r.top_eq R.sizeWord
  refine h441.bin hc (op := .sub) rfl (pc := 0x27c0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1a0 (by decide +kernel) 1632 rfl fun s442 h442 => ?_
  refine h442.bin hc (op := .add) rfl (pc := 0x27c1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x181 (by decide +kernel) 1635 rfl fun s443 h443 => ?_
  refine h443.dup hc 2 (v := 0x40) rfl (pc := 0x27c2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1638 rfl fun s444 h444 => ?_
  refine h444.bin hc (op := .slt) rfl (pc := 0x27c3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 1641 rfl fun s445 h445 => ?_
  refine h445.un hc (op := .iszero) rfl (pc := 0x27c4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1644 rfl fun s446 h446 => ?_
  refine h446.push hc (pc := 0x27c5) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 1647 (by decide +kernel) rfl fun s447 h447 => ?_
  refine h447.jumpi_fall hc (pc := 0x27c8) (jumpAt_trie (by decide +kernel)) (by omega) 1657 rfl
    fun s448 h448 => ?_
  refine h448.bin hc (op := .add) rfl (pc := 0x27c9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x124 (by decide +kernel) 1660 rfl fun s449 h449 => ?_
  refine h449.swap hc 0 (S' := [0x3794, 0x124, 0xa4, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2,
    0xe4, 0x91dd7346]) rfl (pc := 0x27ca) (nextAt_trie (by decide +kernel))
    (by omega) 1663 rfl fun s450 h450 => ?_
  refine h450.dup hc 1 (v := 0x124) rfl (pc := 0x27cb) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1666 rfl fun s451 h451 => ?_
  refine h451.calldataload hc (pc := 0x27cc) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1669 rfl fun s452 h452r => ?_
  have h452 := h452r.top_eq R.w124
  refine h452.swap hc 1 (S' := [0x124, 0x3794, 0xc0, 0xa4, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2,
    0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x27cd) (nextAt_trie (by decide +kernel))
    (by omega) 1672 rfl fun s453 h453 => ?_
  refine h453.push hc (pc := 0x27ce) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 1675 (by decide +kernel) rfl fun s454 h454 => ?_
  refine h454.dup hc 3 (v := 0xc0) rfl (pc := 0x27d7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1678 rfl fun s455 h455 => ?_
  refine h455.bin hc (op := .gt) rfl (pc := 0x27d8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1681 rfl fun s456 h456 => ?_
  refine h456.push hc (pc := 0x27d9) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 1684 (by decide +kernel) rfl fun s457 h457 => ?_
  refine h457.jumpi_fall hc (pc := 0x27dc) (jumpAt_trie (by decide +kernel)) (by omega) 1694 rfl
    fun s458 h458 => ?_
  refine h458.push hc (pc := 0x27dd) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 1697 (by decide +kernel) rfl fun s459 h459 => ?_
  refine h459.bin hc (op := .add) rfl (pc := 0x27df) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x144 (by decide +kernel) 1700 rfl fun s460 h460 => ?_
  refine h460.dup hc 2 (v := 0xc0) rfl (pc := 0x27e0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1703 rfl fun s461 h461 => ?_
  exact k _ h461

/-- Steps 461 to 484 (pc `0x27e1` to `0x3805`, 24 steps, 84 gas): `CALLDATASIZE`, `CALLDATALOAD`. -/
theorem hd13 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h461 : Sh W s [0xc0, 0x144, 0x3794, 0xc0, 0xa4, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2,
      0xe4, 0x91dd7346]
      hm1 G 1703)
    (hg : 1787 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0x1, 0xc0, 0x144, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      hm1 G 1787 → Reach ⟨0x3805, ctx, s'⟩ P) :
    Reach ⟨0x27e1, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h461.calldatasize hc (pc := 0x27e1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1705 rfl fun s462 h462r => ?_
  have h462 := h462r.top_eq R.sizeWord
  refine h462.bin hc (op := .sub) rfl (pc := 0x27e2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1c4 (by decide +kernel) 1708 rfl fun s463 h463 => ?_
  refine h463.dup hc 1 (v := 0x144) rfl (pc := 0x27e3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1711 rfl fun s464 h464 => ?_
  refine h464.bin hc (op := .sgt) rfl (pc := 0x27e4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1714 rfl fun s465 h465 => ?_
  refine h465.push hc (pc := 0x27e5) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 1717 (by decide +kernel) rfl fun s466 h466 => ?_
  refine h466.jumpi_fall hc (pc := 0x27e8) (jumpAt_trie (by decide +kernel)) (by omega) 1727 rfl
    fun s467 h467 => ?_
  refine h467.swap hc 1 (S' := [0xc0, 0x3794, 0x144, 0xa4, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2,
    0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x27e9) (nextAt_trie (by decide +kernel))
    (by omega) 1730 rfl fun s468 h468 => ?_
  refine h468.swap hc 0 (S' := [0x3794, 0xc0, 0x144, 0xa4, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2,
    0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x27ea) (nextAt_trie (by decide +kernel))
    (by omega) 1733 rfl fun s469 h469 => ?_
  refine h469.jump hc (pc := 0x27eb) (jumpAt_trie (by decide +kernel)) jd3794 (by omega) 0x3794
    1741 (by decide +kernel) rfl fun s470 h470 => ?_
  refine h470.jumpdest hc (pc := 0x3794) (jumpAt_trie (by decide +kernel)) (by omega) 1742 rfl fun
    s471 h471 => ?_
  refine h471.swap hc 1 (S' := [0xa4, 0x144, 0xc0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
    0x91dd7346]) rfl (pc := 0x3795) (nextAt_trie (by decide +kernel))
    (by omega) 1745 rfl fun s472 h472 => ?_
  refine h472.calldataload hc (pc := 0x3796) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1748 rfl fun s473 h473r => ?_
  have h473 := h473r.top_eq R.wa4
  refine h473.push hc (pc := 0x3797) [0xf8] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xf8 1751 (by decide +kernel) rfl fun s474 h474 => ?_
  refine h474.shr hc (pc := 0x3799) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl) 1754 rfl fun s475 h475r => ?_
  have h475 := h475r.top_eq (b := 0x1) (by decide +kernel)
  refine h475.push hc (pc := 0x379a) [0x37, 0xfc] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x37fc 1757 (by decide +kernel) rfl fun s476 h476 => ?_
  refine h476.jump hc (pc := 0x379d) (jumpAt_trie (by decide +kernel)) jd37fc (by omega) 0x37fc
    1765 (by decide +kernel) rfl fun s477 h477 => ?_
  refine h477.jumpdest hc (pc := 0x37fc) (jumpAt_trie (by decide +kernel)) (by omega) 1766 rfl fun
    s478 h478 => ?_
  refine h478.swap hc 0 (S' := [0x144, 0x1, 0xc0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
    0x91dd7346]) rfl (pc := 0x37fd) (nextAt_trie (by decide +kernel))
    (by omega) 1769 rfl fun s479 h479 => ?_
  refine h479.swap hc 1 (S' := [0xc0, 0x1, 0x144, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
    0x91dd7346]) rfl (pc := 0x37fe) (nextAt_trie (by decide +kernel))
    (by omega) 1772 rfl fun s480 h480 => ?_
  refine h480.swap hc 0 (S' := [0x1, 0xc0, 0x144, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
    0x91dd7346]) rfl (pc := 0x37ff) (nextAt_trie (by decide +kernel))
    (by omega) 1775 rfl fun s481 h481 => ?_
  refine h481.push hc (pc := 0x3800) [0x0b] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xb 1778 (by decide +kernel) rfl fun s482 h482 => ?_
  refine h482.dup hc 1 (v := 0x1) rfl (pc := 0x3802) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1781 rfl fun s483 h483 => ?_
  refine h483.bin hc (op := .lt) rfl (pc := 0x3803) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 1784 rfl fun s484 h484 => ?_
  refine h484.un hc (op := .iszero) rfl (pc := 0x3804) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1787 rfl fun s485 h485 => ?_
  exact k _ h485

/-- Steps 485 to 508 (pc `0x3805` to `0x49cc`, 24 steps, 100 gas). -/
theorem hd14 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h485 : Sh W s [0x0, 0x1, 0xc0, 0x144, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      hm1 G 1787)
    (hg : 1887 ≤ G)
    (k : ∀ s', Sh W s' [0x144, 0xc0, 0x385c, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      hm1 G 1887 → Reach ⟨0x49cc, ctx, s'⟩ P) :
    Reach ⟨0x3805, ctx, s⟩ P := by
  have hc := R.code
  refine h485.push hc (pc := 0x3805) [0x39, 0x17] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3917 1790 (by decide +kernel) rfl fun s486 h486 => ?_
  refine h486.jumpi_fall hc (pc := 0x3808) (jumpAt_trie (by decide +kernel)) (by omega) 1800 rfl
    fun s487 h487 => ?_
  refine h487.dup hc 0 (v := 0x1) rfl (pc := 0x3809) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1803 rfl fun s488 h488 => ?_
  refine h488.push hc (pc := 0x380a) [0x38, 0x27] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3827 1806 (by decide +kernel) rfl fun s489 h489 => ?_
  refine h489.jumpi_taken hc (pc := 0x380d) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd3827 (by omega) 0x3827 1816
    (by decide +kernel) rfl fun s490 h490 => ?_
  refine h490.jumpdest hc (pc := 0x3827) (jumpAt_trie (by decide +kernel)) (by omega) 1817 rfl fun
    s491 h491 => ?_
  refine h491.push hc (pc := 0x3828) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 1820 (by decide +kernel) rfl fun s492 h492 => ?_
  refine h492.dup hc 1 (v := 0x1) rfl (pc := 0x382a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1823 rfl fun s493 h493 => ?_
  refine h493.bin hc (op := .sub) rfl (pc := 0x382b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd (by decide +kernel) 1826 rfl
      fun s494 h494 => ?_
  refine h494.push hc (pc := 0x382c) [0x38, 0x46] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3846 1829 (by decide +kernel) rfl fun s495 h495 => ?_
  refine h495.jumpi_taken hc (pc := 0x382f) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd3846 (by omega) 0x3846 1839
    (by decide +kernel) rfl fun s496 h496 => ?_
  refine h496.jumpdest hc (pc := 0x3846) (jumpAt_trie (by decide +kernel)) (by omega) 1840 rfl fun
    s497 h497 => ?_
  refine h497.push hc (pc := 0x3847) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 1843 (by decide +kernel) rfl fun s498 h498 => ?_
  refine h498.dup hc 1 (v := 0x1) rfl (pc := 0x3849) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1846 rfl fun s499 h499 => ?_
  refine h499.bin hc (op := .sub) rfl (pc := 0x384a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1849 rfl fun s500 h500 => ?_
  refine h500.push hc (pc := 0x384b) [0x38, 0x68] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3868 1852 (by decide +kernel) rfl fun s501 h501 => ?_
  refine h501.jumpi_fall hc (pc := 0x384e) (jumpAt_trie (by decide +kernel)) (by omega) 1862 rfl
    fun s502 h502 => ?_
  refine h502.pop hc (pc := 0x384f) (nextAt_trie (by decide +kernel)) (by omega) 1864 rfl fun s503
    h503 => ?_
  refine h503.push hc (pc := 0x3850) [0x38, 0x5c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x385c 1867 (by decide +kernel) rfl fun s504 h504 => ?_
  refine h504.swap hc 0 (S' := [0xc0, 0x385c, 0x144, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2,
    0xe4, 0x91dd7346]) rfl (pc := 0x3853) (nextAt_trie (by decide +kernel))
    (by omega) 1870 rfl fun s505 h505 => ?_
  refine h505.push hc (pc := 0x3854) [0x02, 0xb5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2b5 1873 (by decide +kernel) rfl fun s506 h506 => ?_
  refine h506.swap hc 2 (S' := [0x144, 0xc0, 0x385c, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2,
    0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x3857) (nextAt_trie (by decide +kernel))
    (by omega) 1876 rfl fun s507 h507 => ?_
  refine h507.push hc (pc := 0x3858) [0x49, 0xcc] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x49cc 1879 (by decide +kernel) rfl fun s508 h508 => ?_
  refine h508.jump hc (pc := 0x385b) (jumpAt_trie (by decide +kernel)) jd49cc (by omega) 0x49cc
    1887 (by decide +kernel) rfl fun s509 h509 => ?_
  exact k _ h509

/-- Steps 509 to 532 (pc `0x49cc` to `0x49ec`, 24 steps, 70 gas): 4 `CALLDATALOAD`. -/
theorem hd15 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h509 : Sh W s [0x144, 0xc0, 0x385c, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4,
      0x91dd7346]
      hm1 G 1887)
    (hg : 1957 ≤ G)
    (k : ∀ s', Sh W s' [0x144, 0x80, 0xffffffff, 0xc0, 0x385c, 0x144, v.m1, v.m0, v.x, v.t, 0x2b5,
      0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      hm1 G 1957 → Reach ⟨0x49ec, ctx, s'⟩ P) :
    Reach ⟨0x49cc, ctx, s⟩ P := by
  have hc := R.code
  refine h509.jumpdest hc (pc := 0x49cc) (jumpAt_trie (by decide +kernel)) (by omega) 1888 rfl fun
    s510 h510 => ?_
  refine h510.swap hc 0 (S' := [0xc0, 0x144, 0x385c, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2,
    0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x49cd) (nextAt_trie (by decide +kernel))
    (by omega) 1891 rfl fun s511 h511 => ?_
  refine h511.swap hc 1 (S' := [0x385c, 0x144, 0xc0, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2,
    0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x49ce) (nextAt_trie (by decide +kernel))
    (by omega) 1894 rfl fun s512 h512 => ?_
  refine h512.dup hc 1 (v := 0x144) rfl (pc := 0x49cf) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1897 rfl fun s513 h513 => ?_
  refine h513.calldataload hc (pc := 0x49d0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1900 rfl fun s514 h514r => ?_
  have h514 := h514r.top_eq R.w144
  refine h514.swap hc 2 (S' := [0xc0, 0x385c, 0x144, v.t, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4,
    0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x49d1) (nextAt_trie (by decide +kernel))
    (by omega) 1903 rfl fun s515 h515 => ?_
  refine h515.push hc (pc := 0x49d2) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 1906 (by decide +kernel) rfl fun s516 h516 => ?_
  refine h516.dup hc 3 (v := 0x144) rfl (pc := 0x49d4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1909 rfl fun s517 h517 => ?_
  refine h517.bin hc (op := .add) rfl (pc := 0x49d5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x164 (by decide +kernel) 1912 rfl fun s518 h518 => ?_
  refine h518.calldataload hc (pc := 0x49d6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1915 rfl fun s519 h519r => ?_
  have h519 := h519r.top_eq R.w164
  refine h519.swap hc 2 (S' := [0x144, 0xc0, 0x385c, v.x, v.t, 0x2b5, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x49d7) (nextAt_trie (by decide +kernel))
    (by omega) 1918 rfl fun s520 h520 => ?_
  refine h520.push hc (pc := 0x49d8) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 1921 (by decide +kernel) rfl fun s521 h521 => ?_
  refine h521.dup hc 1 (v := 0x144) rfl (pc := 0x49da) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1924 rfl fun s522 h522 => ?_
  refine h522.bin hc (op := .add) rfl (pc := 0x49db) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x184 (by decide +kernel) 1927 rfl fun s523 h523 => ?_
  refine h523.calldataload hc (pc := 0x49dc) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1930 rfl fun s524 h524r => ?_
  have h524 := h524r.top_eq R.w184
  refine h524.swap hc 2 (S' := [0x385c, 0x144, 0xc0, v.m0, v.x, v.t, 0x2b5, 0x379e, 0x0, 0x1,
    0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x49dd) (nextAt_trie (by decide +kernel))
    (by omega) 1933 rfl fun s525 h525 => ?_
  refine h525.push hc (pc := 0x49de) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 1936 (by decide +kernel) rfl fun s526 h526 => ?_
  refine h526.dup hc 2 (v := 0x144) rfl (pc := 0x49e0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1939 rfl fun s527 h527 => ?_
  refine h527.bin hc (op := .add) rfl (pc := 0x49e1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1a4 (by decide +kernel) 1942 rfl fun s528 h528 => ?_
  refine h528.calldataload hc (pc := 0x49e2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1945 rfl fun s529 h529r => ?_
  have h529 := h529r.top_eq R.w1a4
  refine h529.swap hc 2 (S' := [0xc0, 0x385c, 0x144, v.m1, v.m0, v.x, v.t, 0x2b5, 0x379e, 0x0, 0x1,
    0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x49e3) (nextAt_trie (by decide +kernel))
    (by omega) 1948 rfl fun s530 h530 => ?_
  refine h530.push hc (pc := 0x49e4) [0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffff 1951 (by decide +kernel) rfl fun s531 h531 => ?_
  refine h531.push hc (pc := 0x49e9) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 1954 (by decide +kernel) rfl fun s532 h532 => ?_
  refine h532.dup hc 4 (v := 0x144) rfl (pc := 0x49eb) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1957 rfl fun s533 h533 => ?_
  exact k _ h533

/-- Steps 533 to 556 (pc `0x49ec` to `0x4a0b`, 24 steps, 79 gas): 2 `CALLDATALOAD`. -/
theorem hd16 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h533 : Sh W s [0x144, 0x80, 0xffffffff, 0xc0, 0x385c, 0x144, v.m1, v.m0, v.x, v.t, 0x2b5,
      0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      hm1 G 1957)
    (hg : 2036 ≤ G)
    (k : ∀ s', Sh W s' [0x204, 0x385c, 0x0, v.m1, v.m0, v.x, v.t, 0x2b5, 0x379e, 0x0, 0x1, 0x1957,
      0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      hm1 G 2036 → Reach ⟨0x4a0b, ctx, s'⟩ P) :
    Reach ⟨0x49ec, ctx, s⟩ P := by
  have hc := R.code
  refine h533.bin hc (op := .add) rfl (pc := 0x49ec) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1c4 (by decide +kernel) 1960 rfl fun s534 h534 => ?_
  refine h534.calldataload hc (pc := 0x49ed) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1963 rfl fun s535 h535r => ?_
  have h535 := h535r.top_eq R.w1c4
  refine h535.bin hc (op := .and) rfl (pc := 0x49ee) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa0 (by decide +kernel) 1966 rfl fun s536 h536 => ?_
  refine h536.dup hc 3 (v := 0x144) rfl (pc := 0x49ef) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1969 rfl fun s537 h537 => ?_
  refine h537.bin hc (op := .add) rfl (pc := 0x49f0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1e4 (by decide +kernel) 1972 rfl fun s538 h538 => ?_
  refine h538.swap hc 0 (S' := [0xc0, 0x1e4, 0x385c, 0x144, v.m1, v.m0, v.x, v.t, 0x2b5, 0x379e, 0x0,
    0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x49f1)
    (nextAt_trie (by decide +kernel))
    (by omega) 1975 rfl fun s539 h539 => ?_
  refine h539.push hc (pc := 0x49f2) [0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffff 1978 (by decide +kernel) rfl fun s540 h540 => ?_
  refine h540.dup hc 2 (v := 0x1e4) rfl (pc := 0x49f7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1981 rfl fun s541 h541 => ?_
  refine h541.calldataload hc (pc := 0x49f8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1984 rfl fun s542 h542r => ?_
  have h542 := h542r.top_eq R.w1e4
  refine h542.bin hc (op := .and) rfl (pc := 0x49f9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1987 rfl fun s543 h543 => ?_
  refine h543.swap hc 3 (S' := [0x144, 0xc0, 0x1e4, 0x385c, 0x0, v.m1, v.m0, v.x, v.t, 0x2b5, 0x379e,
    0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x49fa)
    (nextAt_trie (by decide +kernel))
    (by omega) 1990 rfl fun s544 h544 => ?_
  refine h544.push hc (pc := 0x49fb) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 1993 (by decide +kernel) rfl fun s545 h545 => ?_
  refine h545.dup hc 0 (v := 0x20) rfl (pc := 0x49fd) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1996 rfl fun s546 h546 => ?_
  refine h546.dup hc 4 (v := 0x1e4) rfl (pc := 0x49fe) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1999 rfl fun s547 h547 => ?_
  refine h547.bin hc (op := .add) rfl (pc := 0x49ff) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x204 (by decide +kernel) 2002 rfl fun s548 h548 => ?_
  refine h548.swap hc 3 (S' := [0x1e4, 0x20, 0x144, 0xc0, 0x204, 0x385c, 0x0, v.m1, v.m0, v.x, v.t,
    0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4a00)
    (nextAt_trie (by decide +kernel))
    (by omega) 2005 rfl fun s549 h549 => ?_
  refine h549.dup hc 6 (v := 0x0) rfl (pc := 0x4a01) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 2008 rfl fun s550 h550 => ?_
  refine h550.bin hc (op := .add) rfl (pc := 0x4a02) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1e4 (by decide +kernel) 2011 rfl fun s551 h551 => ?_
  refine h551.bin hc (op := .add) rfl (pc := 0x4a03) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x204 (by decide +kernel) 2014 rfl fun s552 h552 => ?_
  refine h552.swap hc 1 (S' := [0xc0, 0x144, 0x204, 0x204, 0x385c, 0x0, v.m1, v.m0, v.x, v.t, 0x2b5,
    0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4a04)
    (nextAt_trie (by decide +kernel))
    (by omega) 2017 rfl fun s553 h553 => ?_
  refine h553.bin hc (op := .add) rfl (pc := 0x4a05) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x204 (by decide +kernel) 2020 rfl fun s554 h554 => ?_
  refine h554.bin hc (op := .lt) rfl (pc := 0x4a06) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 2023 rfl fun s555 h555 => ?_
  refine h555.push hc (pc := 0x4a07) [0x19, 0x62] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1962 2026 (by decide +kernel) rfl fun s556 h556 => ?_
  refine h556.jumpi_fall hc (pc := 0x4a0a) (jumpAt_trie (by decide +kernel)) (by omega) 2036 rfl
    fun s557 h557 => ?_
  exact k _ h557

/-- Steps 557 to 580 (pc `0x4a0b` to `0x4a39`, 24 steps, 175 gas): `TLOAD`. -/
theorem hd17 {s : Frame.State} {G : Nat} (R : Req ctx v) (Rd : Reads W ctx v)
    (h557 : Sh W s [0x204, 0x385c, 0x0, v.m1, v.m0, v.x, v.t, 0x2b5, 0x379e, 0x0, 0x1, 0x1957, 0xa4,
      0x2, 0x2, 0xe4, 0x91dd7346]
      hm1 G 2036)
    (hg : 2211 ≤ G)
    (k : ∀ s', Sh W s' [v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957,
      0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      hm1 G 2211 → Reach ⟨0x4a39, ctx, s'⟩ P) :
    Reach ⟨0x4a0b, ctx, s⟩ P := by
  have hc := R.code
  have hacc := forks_access _ R.fork
  refine h557.swap hc 1 (S' := [0x0, 0x385c, 0x204, v.m1, v.m0, v.x, v.t, 0x2b5, 0x379e, 0x0, 0x1,
    0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4a0b) (nextAt_trie (by decide +kernel))
    (by omega) 2039 rfl fun s558 h558 => ?_
  refine h558.swap hc 0 (S' := [0x385c, 0x0, 0x204, v.m1, v.m0, v.x, v.t, 0x2b5, 0x379e, 0x0, 0x1,
    0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4a0c) (nextAt_trie (by decide +kernel))
    (by omega) 2042 rfl fun s559 h559 => ?_
  refine h559.jump hc (pc := 0x4a0d) (jumpAt_trie (by decide +kernel)) jd385c (by omega) 0x385c
    2050 (by decide +kernel) rfl fun s560 h560 => ?_
  refine h560.jumpdest hc (pc := 0x385c) (jumpAt_trie (by decide +kernel)) (by omega) 2051 rfl fun
    s561 h561 => ?_
  refine h561.swap hc 4 (S' := [v.t, 0x204, v.m1, v.m0, v.x, 0x0, 0x2b5, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x385d) (nextAt_trie (by decide +kernel))
    (by omega) 2054 rfl fun s562 h562 => ?_
  refine h562.swap hc 3 (S' := [v.x, 0x204, v.m1, v.m0, v.t, 0x0, 0x2b5, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x385e) (nextAt_trie (by decide +kernel))
    (by omega) 2057 rfl fun s563 h563 => ?_
  refine h563.swap hc 0 (S' := [0x204, v.x, v.m1, v.m0, v.t, 0x0, 0x2b5, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x385f) (nextAt_trie (by decide +kernel))
    (by omega) 2060 rfl fun s564 h564 => ?_
  refine h564.swap hc 3 (S' := [v.t, v.x, v.m1, v.m0, 0x204, 0x0, 0x2b5, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x3860) (nextAt_trie (by decide +kernel))
    (by omega) 2063 rfl fun s565 h565 => ?_
  refine h565.swap hc 2 (S' := [v.m0, v.x, v.m1, v.t, 0x204, 0x0, 0x2b5, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x3861) (nextAt_trie (by decide +kernel))
    (by omega) 2066 rfl fun s566 h566 => ?_
  refine h566.swap hc 1 (S' := [v.m1, v.x, v.m0, v.t, 0x204, 0x0, 0x2b5, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x3862) (nextAt_trie (by decide +kernel))
    (by omega) 2069 rfl fun s567 h567 => ?_
  refine h567.swap hc 2 (S' := [v.t, v.x, v.m0, v.m1, 0x204, 0x0, 0x2b5, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x3863) (nextAt_trie (by decide +kernel))
    (by omega) 2072 rfl fun s568 h568 => ?_
  refine h568.push hc (pc := 0x3864) [0x4a, 0x0e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4a0e 2075 (by decide +kernel) rfl fun s569 h569 => ?_
  refine h569.jump hc (pc := 0x3867) (jumpAt_trie (by decide +kernel)) jd4a0e (by omega) 0x4a0e
    2083 (by decide +kernel) rfl fun s570 h570 => ?_
  refine h570.jumpdest hc (pc := 0x4a0e) (jumpAt_trie (by decide +kernel)) (by omega) 2084 rfl fun
    s571 h571 => ?_
  refine h571.swap hc 0 (S' := [v.x, v.t, v.m0, v.m1, 0x204, 0x0, 0x2b5, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4a0f) (nextAt_trie (by decide +kernel))
    (by omega) 2087 rfl fun s572 h572 => ?_
  refine h572.swap hc 5 (S' := [0x2b5, v.t, v.m0, v.m1, 0x204, 0x0, v.x, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4a10) (nextAt_trie (by decide +kernel))
    (by omega) 2090 rfl fun s573 h573 => ?_
  refine h573.swap hc 4 (S' := [0x0, v.t, v.m0, v.m1, 0x204, 0x2b5, v.x, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4a11) (nextAt_trie (by decide +kernel))
    (by omega) 2093 rfl fun s574 h574 => ?_
  refine h574.swap hc 5 (S' := [v.x, v.t, v.m0, v.m1, 0x204, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4a12) (nextAt_trie (by decide +kernel))
    (by omega) 2096 rfl fun s575 h575 => ?_
  refine h575.swap hc 3 (S' := [0x204, v.t, v.m0, v.m1, v.x, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4a13) (nextAt_trie (by decide +kernel))
    (by omega) 2099 rfl fun s576 h576 => ?_
  refine h576.swap hc 1 (S' := [v.m0, v.t, 0x204, v.m1, v.x, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4a14) (nextAt_trie (by decide +kernel))
    (by omega) 2102 rfl fun s577 h577 => ?_
  refine h577.swap hc 2 (S' := [v.m1, v.t, 0x204, v.m0, v.x, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4a15) (nextAt_trie (by decide +kernel))
    (by omega) 2105 rfl fun s578 h578 => ?_
  refine h578.swap hc 3 (S' := [v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957,
    0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x4a16) (nextAt_trie (by decide +kernel))
    (by omega) 2108 rfl fun s579 h579 => ?_
  refine h579.push hc (pc := 0x4a17) [0x0a, 0xed, 0xd6, 0xbd, 0xe1, 0x0e, 0x3a, 0xa2, 0xad, 0xec,
    0x09, 0x2b, 0x02, 0xa3, 0xe3, 0xe8, 0x05, 0x79, 0x55, 0x16, 0xcd, 0xa4, 0x1f, 0x27, 0xaa, 0x14,
    0x5b, 0x8f, 0x30, 0x0a, 0xf8, 0x7a] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    lockKey 2111 (by decide +kernel) rfl fun s580 h580 => ?_
  refine h580.tload hc (pc := 0x4a38) (nextAt_trie (by decide +kernel)) hacc.1 (by omega)
    (of_decide_eq_true rfl) 2211 rfl fun s581 h581r => ?_
  have h581 := h581r.top_eq Rd.lock
  exact k _ h581

/-- Steps 581 to 604 (pc `0x4a39` to `0x2656`, 24 steps, 77 gas): 2 `MSTORE`. -/
theorem hd18 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h581 : Sh W s [v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4,
      0x2, 0x2, 0xe4, 0x91dd7346]
      hm1 G 2211)
    (hg : 2288 ≤ G)
    (k : ∀ s', Sh W s' [0xa0, 0x1, 0x1, 0x32c7, 0xffffffffffffffffffffffffffffffffffffffff,
      v.lockW, v.t, 0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1,
      0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (hm3 v) G 2288 → Reach ⟨0x2656, ctx, s'⟩ P) :
    Reach ⟨0x4a39, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h581.push hc (pc := 0x4a39) [0x4a, 0x42] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4a42 2214 (by decide +kernel) rfl fun s582 h582 => ?_
  refine h582.dup hc 3 (v := v.t) rfl (pc := 0x4a3c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 2217 rfl fun s583 h583 => ?_
  refine h583.dup hc 2 (v := v.lockW) rfl (pc := 0x4a3d) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 2220 rfl fun s584 h584 => ?_
  refine h584.push hc (pc := 0x4a3e) [0x32, 0xb6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x32b6 2223 (by decide +kernel) rfl fun s585 h585 => ?_
  refine h585.jump hc (pc := 0x4a41) (jumpAt_trie (by decide +kernel)) jd32b6 (by omega) 0x32b6
    2231 (by decide +kernel) rfl fun s586 h586 => ?_
  refine h586.jumpdest hc (pc := 0x32b6) (jumpAt_trie (by decide +kernel)) (by omega) 2232 rfl fun
    s587 h587 => ?_
  refine h587.push hc (pc := 0x32b7) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 2235 (by decide +kernel) rfl fun s588 h588 => ?_
  refine h588.push hc (pc := 0x32b9) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 2238 (by decide +kernel) rfl fun s589 h589 => ?_
  refine h589.push hc (pc := 0x32bb) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 2241 (by decide +kernel) rfl fun s590 h590 => ?_
  refine h590.shl hc (pc := 0x32bd) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 2244 rfl fun s591 h591 => ?_
  refine h591.bin hc (op := .sub) rfl (pc := 0x32be) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 2247 rfl fun s592 h592 => ?_
  refine h592.push hc (pc := 0x32bf) [0x32, 0xc7] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x32c7 2250 (by decide +kernel) rfl fun s593 h593 => ?_
  refine h593.dup hc 3 (v := v.t) rfl (pc := 0x32c2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 2253 rfl fun s594 h594 => ?_
  refine h594.push hc (pc := 0x32c3) [0x26, 0x48] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2648 2256 (by decide +kernel) rfl fun s595 h595 => ?_
  refine h595.jump hc (pc := 0x32c6) (jumpAt_trie (by decide +kernel)) jd2648 (by omega) 0x2648
    2264 (by decide +kernel) rfl fun s596 h596 => ?_
  refine h596.jumpdest hc (pc := 0x2648) (jumpAt_trie (by decide +kernel)) (by omega) 2265 rfl fun
    s597 h597 => ?_
  refine h597.push0 hc (pc := 0x2649) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 2267 rfl fun s598 h598 => ?_
  refine h598.mstore hc (pc := 0x264a) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [hm1_size]; decide +kernel) (by omega) 2270
    rfl fun s599 h599m => ?_
  have h599 := h599m.mem_eq (m' := (hm2 v)) rfl
  refine h599.push hc (pc := 0x264b) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2 2273 (by decide +kernel) rfl fun s600 h600 => ?_
  refine h600.push hc (pc := 0x264d) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 2276 (by decide +kernel) rfl fun s601 h601 => ?_
  refine h601.mstore hc (pc := 0x264f) (nextAt_trie (by decide +kernel)) (k := 3)
    (by rw [(hm2_size v)]; decide +kernel) (by omega) 2279
    rfl fun s602 h602m => ?_
  have h602 := h602m.mem_eq (m' := (hm3 v)) rfl
  refine h602.push hc (pc := 0x2650) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 2282 (by decide +kernel) rfl fun s603 h603 => ?_
  refine h603.push hc (pc := 0x2652) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 2285 (by decide +kernel) rfl fun s604 h604 => ?_
  refine h604.push hc (pc := 0x2654) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 2288 (by decide +kernel) rfl fun s605 h605 => ?_
  exact k _ h605

/-- Steps 605 to 628 (pc `0x2656` to `0x32ca`, 24 steps, 2223 gas): `KECCAK256`, `SLOAD`. -/
theorem hd19 {s : Frame.State} {G : Nat} (R : Req ctx v) (Rd : Reads W ctx v) (F : Facts v)
    (h605 : Sh W s [0xa0, 0x1, 0x1, 0x32c7, 0xffffffffffffffffffffffffffffffffffffffff, v.lockW,
      v.t, 0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4,
      0x2, 0x2, 0xe4, 0x91dd7346]
      (hm3 v) G 2288)
    (hg : 4511 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Sh W s' [v.t, v.lockW, (U256.and (U256.and v.ow
      0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff),
      0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2,
      0x2, 0xe4, 0x91dd7346]
      (hm3 v) G' 4511 → Reach ⟨0x32ca, ctx, s'⟩ P) :
    Reach ⟨0x2656, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h605.shl hc (pc := 0x2656) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 2291 rfl fun s606 h606 => ?_
  refine h606.bin hc (op := .sub) rfl (pc := 0x2657) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 2294 rfl fun s607 h607 => ?_
  refine h607.push hc (pc := 0x2658) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 2297 (by decide +kernel) rfl fun s608 h608 => ?_
  refine h608.push0 hc (pc := 0x265a) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 2299 rfl fun s609 h609 => ?_
  refine h609.keccak hc (pc := 0x265b) (nextAt_trie (by decide +kernel))
    (by rw [(hm3_size v)]; decide +kernel) (k := 42) (by decide +kernel) (by omega)
    (of_decide_eq_true rfl)
    (keccakTwoWords v.t 0x2) (scratch_hash _ _ _ (hm3_w0 v) (hm3_w20 v)) 2341 rfl fun s610 h610 =>
      ?_
  refine h610.sload hc (pc := 0x265c) (nextAt_trie (by decide +kernel)) R.fork (by omega)
    (of_decide_eq_true rfl) 4441 rfl fun s611 G611 hG611 hG611' h611r => ?_
  have h611 := h611r.top_eq Rd.owner
  refine h611.bin hc (op := .and) rfl (pc := 0x265d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff) rfl 4444 rfl fun s612 h612 => ?_
  refine h612.swap hc 0 (S' := [0x32c7, (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff),
    0xffffffffffffffffffffffffffffffffffffffff, v.lockW, v.t, 0x4a42, v.lockW, v.x, v.t, 0x204,
    v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (pc := 0x265e) (nextAt_trie (by decide +kernel))
    (by omega) 4447 rfl fun s613 h613 => ?_
  refine h613.push hc (pc := 0x265f) [0x02, 0xb5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2b5 4450 (by decide +kernel) rfl fun s614 h614 => ?_
  refine h614.dup hc 2 (v := (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff)) rfl
    (pc := 0x2662) (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 4453 rfl
    fun s615 h615 => ?_
  refine h615.un hc (op := .iszero) rfl (pc := 0x2663) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 F.ownerNZ 4456 rfl fun s616 h616 => ?_
  refine h616.un hc (op := .iszero) rfl (pc := 0x2664) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 4459 rfl fun s617 h617 => ?_
  refine h617.push hc (pc := 0x2665) [0x25, 0xe3] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x25e3 4462 (by decide +kernel) rfl fun s618 h618 => ?_
  refine h618.jump hc (pc := 0x2668) (jumpAt_trie (by decide +kernel)) jd25e3 (by omega) 0x25e3
    4470 (by decide +kernel) rfl fun s619 h619 => ?_
  refine h619.jumpdest hc (pc := 0x25e3) (jumpAt_trie (by decide +kernel)) (by omega) 4471 rfl fun
    s620 h620 => ?_
  refine h620.un hc (op := .iszero) rfl (pc := 0x25e4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 4474 rfl fun s621 h621 => ?_
  refine h621.push hc (pc := 0x25e5) [0x25, 0xea] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x25ea 4477 (by decide +kernel) rfl fun s622 h622 => ?_
  refine h622.jumpi_fall hc (pc := 0x25e8) (jumpAt_trie (by decide +kernel)) (by omega) 4487 rfl
    fun s623 h623 => ?_
  refine h623.jump hc (pc := 0x25e9) (jumpAt_trie (by decide +kernel)) jd2b5 (by omega) 0x2b5 4495
    (by decide +kernel) rfl fun s624 h624 => ?_
  refine h624.jumpdest hc (pc := 0x2b5) (jumpAt_trie (by decide +kernel)) (by omega) 4496 rfl fun
    s625 h625 => ?_
  refine h625.jump hc (pc := 0x2b6) (jumpAt_trie (by decide +kernel)) jd32c7 (by omega) 0x32c7 4504
    (by decide +kernel) rfl fun s626 h626 => ?_
  refine h626.jumpdest hc (pc := 0x32c7) (jumpAt_trie (by decide +kernel)) (by omega) 4505 rfl fun
    s627 h627 => ?_
  refine h627.bin hc (op := .and) rfl (pc := 0x32c8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffffffffffff) rfl 4508 rfl fun s628 h628 => ?_
  refine h628.swap hc 1 (S' := [v.t, v.lockW, (U256.and (U256.and v.ow
    0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff),
    0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2,
    0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x32c9) (nextAt_trie (by decide +kernel))
    (by omega) 4511 rfl fun s629 h629 => ?_
  exact k _ _ hG611 hG611' h629

/-- Steps 629 to 637 (pc `0x32ca` to `0x32d6`, 9 steps, 27 gas). -/
theorem hd20 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h629 : Sh W s [v.t, v.lockW, (U256.and (U256.and v.ow
      0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff),
      0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2,
      0x2, 0xe4, 0x91dd7346]
      (hm3 v) G 4511)
    (hg : 4538 ≤ G)
    (k : ∀ s', Sh W s' [(U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), (U256.and
      (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffffffffffff), v.t, v.lockW, (U256.and v.lockW
      0xffffffffffffffffffffffffffffffffffffffff), 0x4a42, v.lockW, v.x, v.t, 0x204, v.m0, v.m1,
      0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      (hm3 v) G 4538 → Reach ⟨0x32d6, ctx, s'⟩ P) :
    Reach ⟨0x32ca, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h629.push hc (pc := 0x32ca) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 4514 (by decide +kernel) rfl fun s630 h630 => ?_
  refine h630.push hc (pc := 0x32cc) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 4517 (by decide +kernel) rfl fun s631 h631 => ?_
  refine h631.push hc (pc := 0x32ce) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 4520 (by decide +kernel) rfl fun s632 h632 => ?_
  refine h632.shl hc (pc := 0x32d0) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 4523 rfl fun s633 h633 => ?_
  refine h633.bin hc (op := .sub) rfl (pc := 0x32d1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 4526 rfl fun s634 h634 => ?_
  refine h634.dup hc 2 (v := v.lockW) rfl (pc := 0x32d2) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 4529 rfl fun s635 h635 => ?_
  refine h635.bin hc (op := .and) rfl (pc := 0x32d3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    (U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff) rfl 4532 rfl fun s636 h636 => ?_
  refine h636.swap hc 2 (S' := [(U256.and (U256.and v.ow
    0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff), v.t,
    v.lockW, (U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff), 0x4a42, v.lockW, v.x,
    v.t, 0x204, v.m0, v.m1, 0x2b5, 0x0, 0x379e, 0x0, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346])
    rfl (pc := 0x32d4) (nextAt_trie (by decide +kernel))
    (by omega) 4535 rfl fun s637 h637 => ?_
  refine h637.dup hc 3 (v := (U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff)) rfl
    (pc := 0x32d5) (nextAt_trie (by decide +kernel)) (by omega) (of_decide_eq_true rfl) 4538 rfl
    fun s638 h638 => ?_
  exact k _ h638

end Blanc.Lift.UniswapV4.PositionManager.GasCallback
