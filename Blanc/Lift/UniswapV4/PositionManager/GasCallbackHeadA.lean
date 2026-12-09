import Blanc.Lift.UniswapV4.PositionManager.GasCallbackKit

/-!
# W12: `unlockCallback(bytes)`, from pc `0` into the actions' decode

The prologue and the selector read (pc `0` to `0x28`), then from the dispatcher's hit at pc
`0x150`: `unlockCallback` rejects value, decodes its `bytes` argument, checks that the caller is
the manager, and starts decoding the two actions and their parameters.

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

/-- Steps 0 to 13 (pc `0x0` to `0x28`, 14 steps, 54 gas): `MSTORE`, `CALLDATASIZE`, `CALLDATALOAD`.
  -/
theorem pre0 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h0 : Sh W s []
      Memory.empty G 0)
    (hg : 54 ≤ G)
    (k : ∀ s', Sh W s' [0x91dd7346]
      hm1 G 54 → Reach ⟨0x28, ctx, s'⟩ P) :
    Reach ⟨0x0, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h0.push hc (pc := 0x0) [0x80] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x80 3 (by decide +kernel) rfl fun s1 h1 => ?_
  refine h1.push hc (pc := 0x2) [0x40] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x40 6 (by decide +kernel) rfl fun s2 h2 => ?_
  refine h2.mstore hc (pc := 0x4) (nextAt_trie (by decide +kernel)) (k := 12)
    (by rw [empty_size]; decide +kernel) (by omega) 18
    rfl fun s3 h3m => ?_
  have h3 := h3m.mem_eq (m' := hm1) rfl
  refine h3.push hc (pc := 0x5) [0x04] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x4 21 (by decide +kernel) rfl fun s4 h4 => ?_
  refine h4.calldatasize hc (pc := 0x7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 23 rfl fun s5 h5r => ?_
  have h5 := h5r.top_eq R.sizeWord
  refine h5.bin hc (op := .lt) rfl (pc := 0x8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 26 rfl fun s6 h6 => ?_
  refine h6.un hc (op := .iszero) rfl (pc := 0x9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 29 rfl fun s7 h7 => ?_
  refine h7.push hc (pc := 0xa) [0x00, 0x22] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x22 32 (by decide +kernel) rfl fun s8 h8 => ?_
  refine h8.jumpi_taken hc (pc := 0xd) (jumpAt_trie (by decide +kernel)) (by decide +kernel) jd22
    (by omega) 0x22 42
    (by decide +kernel) rfl fun s9 h9 => ?_
  refine h9.jumpdest hc (pc := 0x22) (jumpAt_trie (by decide +kernel)) (by omega) 43 rfl fun s10
    h10 => ?_
  refine h10.push0 hc (pc := 0x23) (by decide) (nextAt_trie (by decide +kernel)) hop.1 (by omega)
    (of_decide_eq_true rfl) 45 rfl fun s11 h11 => ?_
  refine h11.calldataload hc (pc := 0x24) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 48 rfl fun s12 h12r => ?_
  have h12 := h12r.top_eq R.w0
  refine h12.push hc (pc := 0x25) [0xe0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xe0 51 (by decide +kernel) rfl fun s13 h13 => ?_
  refine h13.shr hc (pc := 0x27) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl) 54 rfl fun s14 h14r => ?_
  have h14 := h14r.top_eq (b := 0x91dd7346) (by decide +kernel)
  exact k _ h14

/-- Steps 149 to 172 (pc `0x150` to `0x18a3`, 24 steps, 92 gas): `CALLVALUE`, `CALLDATASIZE`,
  `CALLDATALOAD`. -/
theorem hd0 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h149 : Sh W s [0x91dd7346]
      hm1 G 648)
    (hg : 740 ≤ G)
    (k : ∀ s', Sh W s' [0x20, 0xffffffffffffffff, 0x20, 0x91dd7346]
      hm1 G 740 → Reach ⟨0x18a3, ctx, s'⟩ P) :
    Reach ⟨0x150, ctx, s⟩ P := by
  have hc := R.code
  refine h149.dup hc 0 (v := 0x91dd7346) rfl (pc := 0x150) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 651 rfl fun s150 h150 => ?_
  refine h150.push hc (pc := 0x151) [0x91, 0xdd, 0x73, 0x46] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x91dd7346 654 (by decide +kernel) rfl fun s151 h151 => ?_
  refine h151.bin hc (op := .eq) rfl (pc := 0x156) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 657 rfl fun s152 h152 => ?_
  refine h152.push hc (pc := 0x157) [0x02, 0x09] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x209 660 (by decide +kernel) rfl fun s153 h153 => ?_
  refine h153.jumpi_taken hc (pc := 0x15a) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd209 (by omega) 0x209 670
    (by decide +kernel) rfl fun s154 h154 => ?_
  refine h154.jumpdest hc (pc := 0x209) (jumpAt_trie (by decide +kernel)) (by omega) 671 rfl fun
    s155 h155 => ?_
  refine h155.push hc (pc := 0x20a) [0x18, 0x84] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1884 674 (by decide +kernel) rfl fun s156 h156 => ?_
  refine h156.jump hc (pc := 0x20d) (jumpAt_trie (by decide +kernel)) jd1884 (by omega) 0x1884 682
    (by decide +kernel) rfl fun s157 h157 => ?_
  refine h157.jumpdest hc (pc := 0x1884) (jumpAt_trie (by decide +kernel)) (by omega) 683 rfl fun
    s158 h158 => ?_
  refine h158.callvalue hc (pc := 0x1885) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 685 rfl fun s159 h159r => ?_
  have h159 := h159r.top_eq R.noValue
  refine h159.push hc (pc := 0x1886) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 688 (by decide +kernel) rfl fun s160 h160 => ?_
  refine h160.jumpi_fall hc (pc := 0x1889) (jumpAt_trie (by decide +kernel)) (by omega) 698 rfl fun
    s161 h161 => ?_
  refine h161.push hc (pc := 0x188a) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 701 (by decide +kernel) rfl fun s162 h162 => ?_
  refine h162.push hc (pc := 0x188c) [0x03] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3 704 (by decide +kernel) rfl fun s163 h163 => ?_
  refine h163.un hc (op := .not) rfl (pc := 0x188e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc (by decide +kernel) 707 rfl
      fun s164 h164 => ?_
  refine h164.calldatasize hc (pc := 0x188f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 709 rfl fun s165 h165r => ?_
  have h165 := h165r.top_eq R.sizeWord
  refine h165.bin hc (op := .add) rfl (pc := 0x1890) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x280 (by decide +kernel) 712 rfl fun s166 h166 => ?_
  refine h166.bin hc (op := .slt) rfl (pc := 0x1891) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 715 rfl fun s167 h167 => ?_
  refine h167.push hc (pc := 0x1892) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 718 (by decide +kernel) rfl fun s168 h168 => ?_
  refine h168.jumpi_fall hc (pc := 0x1895) (jumpAt_trie (by decide +kernel)) (by omega) 728 rfl fun
    s169 h169 => ?_
  refine h169.push hc (pc := 0x1896) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 731 (by decide +kernel) rfl fun s170 h170 => ?_
  refine h170.calldataload hc (pc := 0x1898) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 734 rfl fun s171 h171r => ?_
  have h171 := h171r.top_eq R.w4
  refine h171.push hc (pc := 0x1899) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 737 (by decide +kernel) rfl fun s172 h172 => ?_
  refine h172.dup hc 1 (v := 0x20) rfl (pc := 0x18a2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 740 rfl fun s173 h173 => ?_
  exact k _ h173

/-- Steps 173 to 196 (pc `0x18a3` to `0x2c7`, 24 steps, 88 gas): `CALLDATASIZE`, `CALLDATALOAD`. -/
theorem hd1 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h173 : Sh W s [0x20, 0xffffffffffffffff, 0x20, 0x91dd7346]
      hm1 G 740)
    (hg : 828 ≤ G)
    (k : ∀ s', Sh W s' [0x284, 0x18b5, 0x240, 0x24, 0x91dd7346]
      hm1 G 828 → Reach ⟨0x2c7, ctx, s'⟩ P) :
    Reach ⟨0x18a3, ctx, s⟩ P := by
  have hc := R.code
  refine h173.bin hc (op := .gt) rfl (pc := 0x18a3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 743 rfl fun s174 h174 => ?_
  refine h174.push hc (pc := 0x18a4) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 746 (by decide +kernel) rfl fun s175 h175 => ?_
  refine h175.jumpi_fall hc (pc := 0x18a7) (jumpAt_trie (by decide +kernel)) (by omega) 756 rfl fun
    s176 h176 => ?_
  refine h176.push hc (pc := 0x18a8) [0x18, 0xb5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x18b5 759 (by decide +kernel) rfl fun s177 h177 => ?_
  refine h177.swap hc 0 (S' := [0x20, 0x18b5, 0x91dd7346]) rfl (pc := 0x18ab)
    (nextAt_trie (by decide +kernel))
    (by omega) 762 rfl fun s178 h178 => ?_
  refine h178.calldatasize hc (pc := 0x18ac) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 764 rfl fun s179 h179r => ?_
  have h179 := h179r.top_eq R.sizeWord
  refine h179.swap hc 0 (S' := [0x20, 0x284, 0x18b5, 0x91dd7346]) rfl (pc := 0x18ad)
    (nextAt_trie (by decide +kernel))
    (by omega) 767 rfl fun s180 h180 => ?_
  refine h180.push hc (pc := 0x18ae) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 770 (by decide +kernel) rfl fun s181 h181 => ?_
  refine h181.bin hc (op := .add) rfl (pc := 0x18b0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x24 (by decide +kernel) 773 rfl fun s182 h182 => ?_
  refine h182.push hc (pc := 0x18b1) [0x02, 0xb7] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2b7 776 (by decide +kernel) rfl fun s183 h183 => ?_
  refine h183.jump hc (pc := 0x18b4) (jumpAt_trie (by decide +kernel)) jd2b7 (by omega) 0x2b7 784
    (by decide +kernel) rfl fun s184 h184 => ?_
  refine h184.jumpdest hc (pc := 0x2b7) (jumpAt_trie (by decide +kernel)) (by omega) 785 rfl fun
    s185 h185 => ?_
  refine h185.swap hc 1 (S' := [0x18b5, 0x284, 0x24, 0x91dd7346]) rfl (pc := 0x2b8)
    (nextAt_trie (by decide +kernel))
    (by omega) 788 rfl fun s186 h186 => ?_
  refine h186.dup hc 1 (v := 0x284) rfl (pc := 0x2b9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 791 rfl fun s187 h187 => ?_
  refine h187.push hc (pc := 0x2ba) [0x1f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f 794 (by decide +kernel) rfl fun s188 h188 => ?_
  refine h188.dup hc 4 (v := 0x24) rfl (pc := 0x2bc) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 797 rfl fun s189 h189 => ?_
  refine h189.bin hc (op := .add) rfl (pc := 0x2bd) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x43 (by decide +kernel) 800 rfl fun s190 h190 => ?_
  refine h190.bin hc (op := .slt) rfl (pc := 0x2be) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 803 rfl fun s191 h191 => ?_
  refine h191.un hc (op := .iszero) rfl (pc := 0x2bf) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 806 rfl fun s192 h192 => ?_
  refine h192.push hc (pc := 0x2c0) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 809 (by decide +kernel) rfl fun s193 h193 => ?_
  refine h193.jumpi_fall hc (pc := 0x2c3) (jumpAt_trie (by decide +kernel)) (by omega) 819 rfl fun
    s194 h194 => ?_
  refine h194.dup hc 2 (v := 0x24) rfl (pc := 0x2c4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 822 rfl fun s195 h195 => ?_
  refine h195.calldataload hc (pc := 0x2c5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 825 rfl fun s196 h196r => ?_
  have h196 := h196r.top_eq R.w24
  refine h196.swap hc 1 (S' := [0x284, 0x18b5, 0x240, 0x24, 0x91dd7346]) rfl (pc := 0x2c6)
    (nextAt_trie (by decide +kernel))
    (by omega) 828 rfl fun s197 h197 => ?_
  exact k _ h197

/-- Steps 197 to 220 (pc `0x2c7` to `0x18bf`, 24 steps, 89 gas). -/
theorem hd2 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h197 : Sh W s [0x284, 0x18b5, 0x240, 0x24, 0x91dd7346]
      hm1 G 828)
    (hg : 917 ≤ G)
    (k : ∀ s', Sh W s' [0xffffffffffffffffffffffffffffffffffffffff, 0x44, 0x240, 0x91dd7346]
      hm1 G 917 → Reach ⟨0x18bf, ctx, s'⟩ P) :
    Reach ⟨0x2c7, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h197.push hc (pc := 0x2c7) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 831 (by decide +kernel) rfl fun s198 h198 => ?_
  refine h198.dup hc 3 (v := 0x240) rfl (pc := 0x2d0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 834 rfl fun s199 h199 => ?_
  refine h199.bin hc (op := .gt) rfl (pc := 0x2d1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 837 rfl fun s200 h200 => ?_
  refine h200.push hc (pc := 0x2d2) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 840 (by decide +kernel) rfl fun s201 h201 => ?_
  refine h201.jumpi_fall hc (pc := 0x2d5) (jumpAt_trie (by decide +kernel)) (by omega) 850 rfl fun
    s202 h202 => ?_
  refine h202.push hc (pc := 0x2d6) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 853 (by decide +kernel) rfl fun s203 h203 => ?_
  refine h203.dup hc 3 (v := 0x240) rfl (pc := 0x2d8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 856 rfl fun s204 h204 => ?_
  refine h204.dup hc 1 (v := 0x20) rfl (pc := 0x2d9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 859 rfl fun s205 h205 => ?_
  refine h205.dup hc 6 (v := 0x24) rfl (pc := 0x2da) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 862 rfl fun s206 h206 => ?_
  refine h206.bin hc (op := .add) rfl (pc := 0x2db) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x44 (by decide +kernel) 865 rfl fun s207 h207 => ?_
  refine h207.swap hc 5 (S' := [0x24, 0x240, 0x20, 0x284, 0x18b5, 0x240, 0x44, 0x91dd7346]) rfl
    (pc := 0x2dc) (nextAt_trie (by decide +kernel))
    (by omega) 868 rfl fun s208 h208 => ?_
  refine h208.bin hc (op := .add) rfl (pc := 0x2dd) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x264 (by decide +kernel) 871 rfl fun s209 h209 => ?_
  refine h209.bin hc (op := .add) rfl (pc := 0x2de) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x284 (by decide +kernel) 874 rfl fun s210 h210 => ?_
  refine h210.bin hc (op := .gt) rfl (pc := 0x2df) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 877 rfl fun s211 h211 => ?_
  refine h211.push hc (pc := 0x2e0) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 880 (by decide +kernel) rfl fun s212 h212 => ?_
  refine h212.jumpi_fall hc (pc := 0x2e3) (jumpAt_trie (by decide +kernel)) (by omega) 890 rfl fun
    s213 h213 => ?_
  refine h213.jump hc (pc := 0x2e4) (jumpAt_trie (by decide +kernel)) jd18b5 (by omega) 0x18b5 898
    (by decide +kernel) rfl fun s214 h214 => ?_
  refine h214.jumpdest hc (pc := 0x18b5) (jumpAt_trie (by decide +kernel)) (by omega) 899 rfl fun
    s215 h215 => ?_
  refine h215.swap hc 0 (S' := [0x44, 0x240, 0x91dd7346]) rfl (pc := 0x18b6)
    (nextAt_trie (by decide +kernel))
    (by omega) 902 rfl fun s216 h216 => ?_
  refine h216.push hc (pc := 0x18b7) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 905 (by decide +kernel) rfl fun s217 h217 => ?_
  refine h217.push hc (pc := 0x18b9) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 908 (by decide +kernel) rfl fun s218 h218 => ?_
  refine h218.push hc (pc := 0x18bb) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 911 (by decide +kernel) rfl fun s219 h219 => ?_
  refine h219.shl hc (pc := 0x18bd) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 914 rfl fun s220 h220 => ?_
  refine h220.bin hc (op := .sub) rfl (pc := 0x18be) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 917 rfl fun s221 h221 => ?_
  exact k _ h221

/-- Steps 221 to 244 (pc `0x18bf` to `0x1905`, 24 steps, 78 gas): `CALLER`, 2 `CALLDATALOAD`. -/
theorem hd3 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h221 : Sh W s [0xffffffffffffffffffffffffffffffffffffffff, 0x44, 0x240, 0x91dd7346]
      hm1 G 917)
    (hg : 995 ≤ G)
    (k : ∀ s', Sh W s' [0x60, 0x0, 0x2, 0x44, 0x20, 0x240, 0x91dd7346]
      hm1 G 995 → Reach ⟨0x1905, ctx, s'⟩ P) :
    Reach ⟨0x18bf, ctx, s⟩ P := by
  have hc := R.code
  refine h221.push hc (pc := 0x18bf) [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x44, 0x4c, 0x5d, 0xc7, 0x5c, 0xb3, 0x58, 0x38,
    0x0d, 0x2e, 0x3d, 0xe0, 0x8a, 0x90] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    managerWord 920 (by decide +kernel) rfl fun s222 h222 => ?_
  refine h222.bin hc (op := .and) rfl (pc := 0x18e0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    managerWord (by decide +kernel) 923 rfl fun s223 h223 => ?_
  refine h223.caller hc (pc := 0x18e1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 925 rfl fun s224 h224r => ?_
  have h224 := h224r.top_eq R.callerWord
  refine h224.bin hc (op := .sub) rfl (pc := 0x18e2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 928 rfl fun s225 h225 => ?_
  refine h225.push hc (pc := 0x18e3) [0x19, 0x9e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x199e 931 (by decide +kernel) rfl fun s226 h226 => ?_
  refine h226.jumpi_fall hc (pc := 0x18e6) (jumpAt_trie (by decide +kernel)) (by omega) 941 rfl fun
    s227 h227 => ?_
  refine h227.push hc (pc := 0x18e7) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 944 (by decide +kernel) rfl fun s228 h228 => ?_
  refine h228.dup hc 1 (v := 0x44) rfl (pc := 0x18e9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 947 rfl fun s229 h229 => ?_
  refine h229.calldataload hc (pc := 0x18ea) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 950 rfl fun s230 h230r => ?_
  have h230 := h230r.top_eq R.w44
  refine h230.bin hc (op := .xor) rfl (pc := 0x18eb) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 953 rfl fun s231 h231 => ?_
  refine h231.swap hc 0 (S' := [0x44, 0x0, 0x240, 0x91dd7346]) rfl (pc := 0x18ec)
    (nextAt_trie (by decide +kernel))
    (by omega) 956 rfl fun s232 h232 => ?_
  refine h232.push hc (pc := 0x18ed) [0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffff 959 (by decide +kernel) rfl fun s233 h233 => ?_
  refine h233.push hc (pc := 0x18f2) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 962 (by decide +kernel) rfl fun s234 h234 => ?_
  refine h234.dup hc 2 (v := 0x44) rfl (pc := 0x18f4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 965 rfl fun s235 h235 => ?_
  refine h235.bin hc (op := .add) rfl (pc := 0x18f5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x84 (by decide +kernel) 968 rfl fun s236 h236 => ?_
  refine h236.calldataload hc (pc := 0x18f6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 971 rfl fun s237 h237r => ?_
  have h237 := h237r.top_eq R.w84
  refine h237.bin hc (op := .and) rfl (pc := 0x18f7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2 (by decide +kernel) 974 rfl fun s238 h238 => ?_
  refine h238.push hc (pc := 0x18f8) [0xff, 0xff, 0xff, 0xe0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffe0 977 (by decide +kernel) rfl fun s239 h239 => ?_
  refine h239.push hc (pc := 0x18fd) [0x1f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f 980 (by decide +kernel) rfl fun s240 h240 => ?_
  refine h240.dup hc 2 (v := 0x2) rfl (pc := 0x18ff) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 983 rfl fun s241 h241 => ?_
  refine h241.bin hc (op := .add) rfl (pc := 0x1900) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x21 (by decide +kernel) 986 rfl fun s242 h242 => ?_
  refine h242.bin hc (op := .and) rfl (pc := 0x1901) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x20 (by decide +kernel) 989 rfl fun s243 h243 => ?_
  refine h243.swap hc 2 (S' := [0x0, 0x2, 0x44, 0x20, 0x240, 0x91dd7346]) rfl (pc := 0x1902)
    (nextAt_trie (by decide +kernel))
    (by omega) 992 rfl fun s244 h244 => ?_
  refine h244.push hc (pc := 0x1903) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 995 (by decide +kernel) rfl fun s245 h245 => ?_
  exact k _ h245

/-- Steps 245 to 268 (pc `0x1905` to `0x1925`, 24 steps, 72 gas): 2 `CALLDATALOAD`. -/
theorem hd4 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h245 : Sh W s [0x60, 0x0, 0x2, 0x44, 0x20, 0x240, 0x91dd7346]
      hm1 G 995)
    (hg : 1067 ≤ G)
    (k : ∀ s', Sh W s' [0x40, 0x40, 0x44, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2, 0x91dd7346]
      hm1 G 1067 → Reach ⟨0x1925, ctx, s'⟩ P) :
    Reach ⟨0x1905, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h245.dup hc 4 (v := 0x20) rfl (pc := 0x1905) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 998 rfl fun s246 h246 => ?_
  refine h246.bin hc (op := .add) rfl (pc := 0x1906) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x80 (by decide +kernel) 1001 rfl fun s247 h247 => ?_
  refine h247.push hc (pc := 0x1907) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 1004 (by decide +kernel) rfl fun s248 h248 => ?_
  refine h248.dup hc 4 (v := 0x44) rfl (pc := 0x1909) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1007 rfl fun s249 h249 => ?_
  refine h249.bin hc (op := .add) rfl (pc := 0x190a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x64 (by decide +kernel) 1010 rfl fun s250 h250 => ?_
  refine h250.calldataload hc (pc := 0x190b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1013 rfl fun s251 h251r => ?_
  have h251 := h251r.top_eq R.w64
  refine h251.bin hc (op := .xor) rfl (pc := 0x190c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1016 rfl fun s252 h252 => ?_
  refine h252.bin hc (op := .or) rfl (pc := 0x190d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1019 rfl fun s253 h253 => ?_
  refine h253.swap hc 2 (S' := [0x20, 0x2, 0x44, 0x0, 0x240, 0x91dd7346]) rfl (pc := 0x190e)
    (nextAt_trie (by decide +kernel))
    (by omega) 1022 rfl fun s254 h254 => ?_
  refine h254.dup hc 2 (v := 0x44) rfl (pc := 0x190f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1025 rfl fun s255 h255 => ?_
  refine h255.bin hc (op := .add) rfl (pc := 0x1910) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x64 (by decide +kernel) 1028 rfl fun s256 h256 => ?_
  refine h256.swap hc 2 (S' := [0x0, 0x2, 0x44, 0x64, 0x240, 0x91dd7346]) rfl (pc := 0x1911)
    (nextAt_trie (by decide +kernel))
    (by omega) 1031 rfl fun s257 h257 => ?_
  refine h257.push hc (pc := 0x1912) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 1034 (by decide +kernel) rfl fun s258 h258 => ?_
  refine h258.dup hc 4 (v := 0x64) rfl (pc := 0x1914) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1037 rfl fun s259 h259 => ?_
  refine h259.bin hc (op := .add) rfl (pc := 0x1915) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xc4 (by decide +kernel) 1040 rfl fun s260 h260 => ?_
  refine h260.calldataload hc (pc := 0x1916) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1043 rfl fun s261 h261r => ?_
  have h261 := h261r.top_eq R.wc4
  refine h261.swap hc 4 (S' := [0x240, 0x0, 0x2, 0x44, 0x64, 0x2, 0x91dd7346]) rfl (pc := 0x1917)
    (nextAt_trie (by decide +kernel))
    (by omega) 1046 rfl fun s262 h262 => ?_
  refine h262.dup hc 3 (v := 0x44) rfl (pc := 0x1918) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1049 rfl fun s263 h263 => ?_
  refine h263.push hc (pc := 0x1919) [0x1f, 0xff, 0xff, 0xff, 0xe0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x1fffffffe0 1052 (by decide +kernel) rfl fun s264 h264 => ?_
  refine h264.dup hc 7 (v := 0x2) rfl (pc := 0x191f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1055 rfl fun s265 h265 => ?_
  refine h265.push hc (pc := 0x1920) [0x05] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x5 1058 (by decide +kernel) rfl fun s266 h266 => ?_
  refine h266.shl hc (pc := 0x1922) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x40 (by decide +kernel) 1061 rfl fun s267 h267 => ?_
  refine h267.bin hc (op := .and) rfl (pc := 0x1923) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x40 (by decide +kernel) 1064 rfl fun s268 h268 => ?_
  refine h268.dup hc 0 (v := 0x40) rfl (pc := 0x1924) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1067 rfl fun s269 h269 => ?_
  exact k _ h269

/-- Steps 269 to 292 (pc `0x1925` to `0x1985`, 24 steps, 73 gas). -/
theorem hd5 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h269 : Sh W s [0x40, 0x40, 0x44, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2, 0x91dd7346]
      hm1 G 1067)
    (hg : 1140 ≤ G)
    (k : ∀ s', Sh W s' [0x64, 0x80, 0x80, 0x1f, 0xffffffe0, 0x40, 0x20, 0x20, 0x40, 0x0, 0x240,
      0x0, 0x2, 0x44, 0x64, 0x2, 0x91dd7346]
      hm1 G 1140 → Reach ⟨0x1985, ctx, s'⟩ P) :
    Reach ⟨0x1925, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h269.push0 hc (pc := 0x1925) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 1069 rfl fun s270 h270 => ?_
  refine h270.swap hc 0 (S' := [0x40, 0x0, 0x40, 0x44, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2,
    0x91dd7346]) rfl (pc := 0x1926) (nextAt_trie (by decide +kernel))
    (by omega) 1072 rfl fun s271 h271 => ?_
  refine h271.jumpdest hc (pc := 0x1927) (jumpAt_trie (by decide +kernel)) (by omega) 1073 rfl fun
    s272 h272 => ?_
  refine h272.dup hc 8 (v := 0x64) rfl (pc := 0x1928) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1076 rfl fun s273 h273 => ?_
  refine h273.dup hc 1 (v := 0x40) rfl (pc := 0x1929) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1079 rfl fun s274 h274 => ?_
  refine h274.dup hc 3 (v := 0x0) rfl (pc := 0x192a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1082 rfl fun s275 h275 => ?_
  refine h275.bin hc (op := .lt) rfl (pc := 0x192b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 1085 rfl fun s276 h276 => ?_
  refine h276.push hc (pc := 0x192c) [0x19, 0x6f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x196f 1088 (by decide +kernel) rfl fun s277 h277 => ?_
  refine h277.jumpi_taken hc (pc := 0x192f) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd196f (by omega) 0x196f 1098
    (by decide +kernel) rfl fun s278 h278 => ?_
  refine h278.jumpdest hc (pc := 0x196f) (jumpAt_trie (by decide +kernel)) (by omega) 1099 rfl fun
    s279 h279 => ?_
  refine h279.dup hc 2 (v := 0x0) rfl (pc := 0x1970) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1102 rfl fun s280 h280 => ?_
  refine h280.swap hc 4 (S' := [0x44, 0x64, 0x40, 0x0, 0x40, 0x0, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2,
    0x91dd7346]) rfl (pc := 0x1971) (nextAt_trie (by decide +kernel))
    (by omega) 1105 rfl fun s281 h281 => ?_
  refine h281.pop hc (pc := 0x1972) (nextAt_trie (by decide +kernel)) (by omega) 1107 rfl fun s282
    h282 => ?_
  refine h282.swap hc 2 (S' := [0x40, 0x40, 0x0, 0x64, 0x0, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2,
    0x91dd7346]) rfl (pc := 0x1973) (nextAt_trie (by decide +kernel))
    (by omega) 1110 rfl fun s283 h283 => ?_
  refine h283.push hc (pc := 0x1974) [0xff, 0xff, 0xff, 0xe0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffe0 1113 (by decide +kernel) rfl fun s284 h284 => ?_
  refine h284.push hc (pc := 0x1979) [0x1f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f 1116 (by decide +kernel) rfl fun s285 h285 => ?_
  refine h285.push hc (pc := 0x197b) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 1119 (by decide +kernel) rfl fun s286 h286 => ?_
  refine h286.dup hc 0 (v := 0x80) rfl (pc := 0x197d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1122 rfl fun s287 h287 => ?_
  refine h287.push hc (pc := 0x197e) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 1125 (by decide +kernel) rfl fun s288 h288 => ?_
  refine h288.swap hc 6 (S' := [0x0, 0x80, 0x80, 0x1f, 0xffffffe0, 0x40, 0x40, 0x20, 0x64, 0x0,
    0x240, 0x0, 0x2, 0x44, 0x64, 0x2, 0x91dd7346]) rfl (pc := 0x1980)
    (nextAt_trie (by decide +kernel))
    (by omega) 1128 rfl fun s289 h289 => ?_
  refine h289.dup hc 7 (v := 0x20) rfl (pc := 0x1981) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1131 rfl fun s290 h290 => ?_
  refine h290.swap hc 6 (S' := [0x40, 0x0, 0x80, 0x80, 0x1f, 0xffffffe0, 0x40, 0x20, 0x20, 0x64,
    0x0, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2, 0x91dd7346]) rfl (pc := 0x1982)
    (nextAt_trie (by decide +kernel))
    (by omega) 1134 rfl fun s291 h291 => ?_
  refine h291.swap hc 8 (S' := [0x64, 0x0, 0x80, 0x80, 0x1f, 0xffffffe0, 0x40, 0x20, 0x20, 0x40,
    0x0, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2, 0x91dd7346]) rfl (pc := 0x1983)
    (nextAt_trie (by decide +kernel))
    (by omega) 1137 rfl fun s292 h292 => ?_
  refine h292.bin hc (op := .add) rfl (pc := 0x1984) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x64 (by decide +kernel) 1140 rfl fun s293 h293 => ?_
  exact k _ h293

/-- Steps 293 to 316 (pc `0x1985` to `0x1928`, 24 steps, 75 gas): 2 `CALLDATALOAD`. -/
theorem hd6 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h293 : Sh W s [0x64, 0x80, 0x80, 0x1f, 0xffffffe0, 0x40, 0x20, 0x20, 0x40, 0x0, 0x240, 0x0,
      0x2, 0x44, 0x64, 0x2, 0x91dd7346]
      hm1 G 1140)
    (hg : 1215 ≤ G)
    (k : ∀ s', Sh W s' [0x40, 0x20, 0x120, 0x44, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2, 0x91dd7346]
      hm1 G 1215 → Reach ⟨0x1928, ctx, s'⟩ P) :
    Reach ⟨0x1985, ctx, s⟩ P := by
  have hc := R.code
  refine h293.bin hc (op := .add) rfl (pc := 0x1985) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xe4 (by decide +kernel) 1143 rfl fun s294 h294 => ?_
  refine h294.calldataload hc (pc := 0x1986) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1146 rfl fun s295 h295r => ?_
  have h295 := h295r.top_eq R.we4
  refine h295.swap hc 9 (S' := [0x0, 0x80, 0x1f, 0xffffffe0, 0x40, 0x20, 0x20, 0x40, 0x0, 0x240,
    0x40, 0x2, 0x44, 0x64, 0x2, 0x91dd7346]) rfl (pc := 0x1987) (nextAt_trie (by decide +kernel))
    (by omega) 1149 rfl fun s296 h296 => ?_
  refine h296.dup hc 4 (v := 0x40) rfl (pc := 0x1988) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1152 rfl fun s297 h297 => ?_
  refine h297.dup hc 11 (v := 0x40) rfl (pc := 0x1989) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1155 rfl fun s298 h298 => ?_
  refine h298.bin hc (op := .xor) rfl (pc := 0x198a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1158 rfl fun s299 h299 => ?_
  refine h299.bin hc (op := .or) rfl (pc := 0x198b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1161 rfl fun s300 h300 => ?_
  refine h300.swap hc 9 (S' := [0x40, 0x80, 0x1f, 0xffffffe0, 0x40, 0x20, 0x20, 0x40, 0x0, 0x240,
    0x0, 0x2, 0x44, 0x64, 0x2, 0x91dd7346]) rfl (pc := 0x198c) (nextAt_trie (by decide +kernel))
    (by omega) 1164 rfl fun s301 h301 => ?_
  refine h301.dup hc 13 (v := 0x64) rfl (pc := 0x198d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1167 rfl fun s302 h302 => ?_
  refine h302.bin hc (op := .add) rfl (pc := 0x198e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa4 (by decide +kernel) 1170 rfl fun s303 h303 => ?_
  refine h303.bin hc (op := .add) rfl (pc := 0x198f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x124 (by decide +kernel) 1173 rfl fun s304 h304 => ?_
  refine h304.calldataload hc (pc := 0x1990) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1176 rfl fun s305 h305r => ?_
  have h305 := h305r.top_eq R.w124
  refine h305.bin hc (op := .add) rfl (pc := 0x1991) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xdf (by decide +kernel) 1179 rfl fun s306 h306 => ?_
  refine h306.bin hc (op := .and) rfl (pc := 0x1992) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xc0 (by decide +kernel) 1182 rfl fun s307 h307 => ?_
  refine h307.bin hc (op := .add) rfl (pc := 0x1993) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x100 (by decide +kernel) 1185 rfl fun s308 h308 => ?_
  refine h308.bin hc (op := .add) rfl (pc := 0x1994) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x120 (by decide +kernel) 1188 rfl fun s309 h309 => ?_
  refine h309.swap hc 2 (S' := [0x0, 0x20, 0x40, 0x120, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2,
    0x91dd7346]) rfl (pc := 0x1995) (nextAt_trie (by decide +kernel))
    (by omega) 1191 rfl fun s310 h310 => ?_
  refine h310.bin hc (op := .add) rfl (pc := 0x1996) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x20 (by decide +kernel) 1194 rfl fun s311 h311 => ?_
  refine h311.dup hc 6 (v := 0x44) rfl (pc := 0x1997) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1197 rfl fun s312 h312 => ?_
  refine h312.swap hc 2 (S' := [0x120, 0x20, 0x40, 0x44, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2,
    0x91dd7346]) rfl (pc := 0x1998) (nextAt_trie (by decide +kernel))
    (by omega) 1200 rfl fun s313 h313 => ?_
  refine h313.swap hc 1 (S' := [0x40, 0x20, 0x120, 0x44, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2,
    0x91dd7346]) rfl (pc := 0x1999) (nextAt_trie (by decide +kernel))
    (by omega) 1203 rfl fun s314 h314 => ?_
  refine h314.push hc (pc := 0x199a) [0x19, 0x27] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1927 1206 (by decide +kernel) rfl fun s315 h315 => ?_
  refine h315.jump hc (pc := 0x199d) (jumpAt_trie (by decide +kernel)) jd1927 (by omega) 0x1927
    1214 (by decide +kernel) rfl fun s316 h316 => ?_
  refine h316.jumpdest hc (pc := 0x1927) (jumpAt_trie (by decide +kernel)) (by omega) 1215 rfl fun
    s317 h317 => ?_
  exact k _ h317

/-- Steps 317 to 340 (pc `0x1928` to `0x1988`, 24 steps, 76 gas): `CALLDATALOAD`. -/
theorem hd7 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h317 : Sh W s [0x40, 0x20, 0x120, 0x44, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2, 0x91dd7346]
      hm1 G 1215)
    (hg : 1291 ≤ G)
    (k : ∀ s', Sh W s' [0x0, 0x80, 0x1f, 0xffffffe0, 0x120, 0x20, 0x20, 0x40, 0x20, 0x240, 0x120,
      0x2, 0x44, 0x64, 0x2, 0x91dd7346]
      hm1 G 1291 → Reach ⟨0x1988, ctx, s'⟩ P) :
    Reach ⟨0x1928, ctx, s⟩ P := by
  have hc := R.code
  refine h317.dup hc 8 (v := 0x64) rfl (pc := 0x1928) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1218 rfl fun s318 h318 => ?_
  refine h318.dup hc 1 (v := 0x40) rfl (pc := 0x1929) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1221 rfl fun s319 h319 => ?_
  refine h319.dup hc 3 (v := 0x20) rfl (pc := 0x192a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1224 rfl fun s320 h320 => ?_
  refine h320.bin hc (op := .lt) rfl (pc := 0x192b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 1227 rfl fun s321 h321 => ?_
  refine h321.push hc (pc := 0x192c) [0x19, 0x6f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x196f 1230 (by decide +kernel) rfl fun s322 h322 => ?_
  refine h322.jumpi_taken hc (pc := 0x192f) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd196f (by omega) 0x196f 1240
    (by decide +kernel) rfl fun s323 h323 => ?_
  refine h323.jumpdest hc (pc := 0x196f) (jumpAt_trie (by decide +kernel)) (by omega) 1241 rfl fun
    s324 h324 => ?_
  refine h324.dup hc 2 (v := 0x20) rfl (pc := 0x1970) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1244 rfl fun s325 h325 => ?_
  refine h325.swap hc 4 (S' := [0x44, 0x64, 0x40, 0x20, 0x120, 0x20, 0x240, 0x0, 0x2, 0x44, 0x64,
    0x2, 0x91dd7346]) rfl (pc := 0x1971) (nextAt_trie (by decide +kernel))
    (by omega) 1247 rfl fun s326 h326 => ?_
  refine h326.pop hc (pc := 0x1972) (nextAt_trie (by decide +kernel)) (by omega) 1249 rfl fun s327
    h327 => ?_
  refine h327.swap hc 2 (S' := [0x120, 0x40, 0x20, 0x64, 0x20, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2,
    0x91dd7346]) rfl (pc := 0x1973) (nextAt_trie (by decide +kernel))
    (by omega) 1252 rfl fun s328 h328 => ?_
  refine h328.push hc (pc := 0x1974) [0xff, 0xff, 0xff, 0xe0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffe0 1255 (by decide +kernel) rfl fun s329 h329 => ?_
  refine h329.push hc (pc := 0x1979) [0x1f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f 1258 (by decide +kernel) rfl fun s330 h330 => ?_
  refine h330.push hc (pc := 0x197b) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 1261 (by decide +kernel) rfl fun s331 h331 => ?_
  refine h331.dup hc 0 (v := 0x80) rfl (pc := 0x197d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1264 rfl fun s332 h332 => ?_
  refine h332.push hc (pc := 0x197e) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 1267 (by decide +kernel) rfl fun s333 h333 => ?_
  refine h333.swap hc 6 (S' := [0x20, 0x80, 0x80, 0x1f, 0xffffffe0, 0x120, 0x40, 0x20, 0x64, 0x20,
    0x240, 0x0, 0x2, 0x44, 0x64, 0x2, 0x91dd7346]) rfl (pc := 0x1980)
    (nextAt_trie (by decide +kernel))
    (by omega) 1270 rfl fun s334 h334 => ?_
  refine h334.dup hc 7 (v := 0x20) rfl (pc := 0x1981) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1273 rfl fun s335 h335 => ?_
  refine h335.swap hc 6 (S' := [0x40, 0x20, 0x80, 0x80, 0x1f, 0xffffffe0, 0x120, 0x20, 0x20, 0x64,
    0x20, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2, 0x91dd7346]) rfl (pc := 0x1982)
    (nextAt_trie (by decide +kernel))
    (by omega) 1276 rfl fun s336 h336 => ?_
  refine h336.swap hc 8 (S' := [0x64, 0x20, 0x80, 0x80, 0x1f, 0xffffffe0, 0x120, 0x20, 0x20, 0x40,
    0x20, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2, 0x91dd7346]) rfl (pc := 0x1983)
    (nextAt_trie (by decide +kernel))
    (by omega) 1279 rfl fun s337 h337 => ?_
  refine h337.bin hc (op := .add) rfl (pc := 0x1984) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x84 (by decide +kernel) 1282 rfl fun s338 h338 => ?_
  refine h338.bin hc (op := .add) rfl (pc := 0x1985) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x104 (by decide +kernel) 1285 rfl fun s339 h339 => ?_
  refine h339.calldataload hc (pc := 0x1986) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1288 rfl fun s340 h340r => ?_
  have h340 := h340r.top_eq R.w104
  refine h340.swap hc 9 (S' := [0x0, 0x80, 0x1f, 0xffffffe0, 0x120, 0x20, 0x20, 0x40, 0x20, 0x240,
    0x120, 0x2, 0x44, 0x64, 0x2, 0x91dd7346]) rfl (pc := 0x1987) (nextAt_trie (by decide +kernel))
    (by omega) 1291 rfl fun s341 h341 => ?_
  exact k _ h341

/-- Steps 341 to 364 (pc `0x1988` to `0x192b`, 24 steps, 75 gas): `CALLDATALOAD`. -/
theorem hd8 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h341 : Sh W s [0x0, 0x80, 0x1f, 0xffffffe0, 0x120, 0x20, 0x20, 0x40, 0x20, 0x240, 0x120, 0x2,
      0x44, 0x64, 0x2, 0x91dd7346]
      hm1 G 1291)
    (hg : 1366 ≤ G)
    (k : ∀ s', Sh W s' [0x40, 0x40, 0x64, 0x40, 0x40, 0x1a0, 0x44, 0x240, 0x0, 0x2, 0x44, 0x64,
      0x2, 0x91dd7346]
      hm1 G 1366 → Reach ⟨0x192b, ctx, s'⟩ P) :
    Reach ⟨0x1988, ctx, s⟩ P := by
  have hc := R.code
  refine h341.dup hc 4 (v := 0x120) rfl (pc := 0x1988) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1294 rfl fun s342 h342 => ?_
  refine h342.dup hc 11 (v := 0x120) rfl (pc := 0x1989) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 1297 rfl fun s343 h343 => ?_
  refine h343.bin hc (op := .xor) rfl (pc := 0x198a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1300 rfl fun s344 h344 => ?_
  refine h344.bin hc (op := .or) rfl (pc := 0x198b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1303 rfl fun s345 h345 => ?_
  refine h345.swap hc 9 (S' := [0x120, 0x80, 0x1f, 0xffffffe0, 0x120, 0x20, 0x20, 0x40, 0x20,
    0x240, 0x0, 0x2, 0x44, 0x64, 0x2, 0x91dd7346]) rfl (pc := 0x198c)
    (nextAt_trie (by decide +kernel))
    (by omega) 1306 rfl fun s346 h346 => ?_
  refine h346.dup hc 13 (v := 0x64) rfl (pc := 0x198d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1309 rfl fun s347 h347 => ?_
  refine h347.bin hc (op := .add) rfl (pc := 0x198e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x184 (by decide +kernel) 1312 rfl fun s348 h348 => ?_
  refine h348.bin hc (op := .add) rfl (pc := 0x198f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x204 (by decide +kernel) 1315 rfl fun s349 h349 => ?_
  refine h349.calldataload hc (pc := 0x1990) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1318 rfl fun s350 h350r => ?_
  have h350 := h350r.top_eq R.w204
  refine h350.bin hc (op := .add) rfl (pc := 0x1991) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x7f (by decide +kernel) 1321 rfl fun s351 h351 => ?_
  refine h351.bin hc (op := .and) rfl (pc := 0x1992) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x60 (by decide +kernel) 1324 rfl fun s352 h352 => ?_
  refine h352.bin hc (op := .add) rfl (pc := 0x1993) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x180 (by decide +kernel) 1327 rfl fun s353 h353 => ?_
  refine h353.bin hc (op := .add) rfl (pc := 0x1994) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1a0 (by decide +kernel) 1330 rfl fun s354 h354 => ?_
  refine h354.swap hc 2 (S' := [0x20, 0x20, 0x40, 0x1a0, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2,
    0x91dd7346]) rfl (pc := 0x1995) (nextAt_trie (by decide +kernel))
    (by omega) 1333 rfl fun s355 h355 => ?_
  refine h355.bin hc (op := .add) rfl (pc := 0x1996) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x40 (by decide +kernel) 1336 rfl fun s356 h356 => ?_
  refine h356.dup hc 6 (v := 0x44) rfl (pc := 0x1997) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1339 rfl fun s357 h357 => ?_
  refine h357.swap hc 2 (S' := [0x1a0, 0x40, 0x40, 0x44, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2,
    0x91dd7346]) rfl (pc := 0x1998) (nextAt_trie (by decide +kernel))
    (by omega) 1342 rfl fun s358 h358 => ?_
  refine h358.swap hc 1 (S' := [0x40, 0x40, 0x1a0, 0x44, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2,
    0x91dd7346]) rfl (pc := 0x1999) (nextAt_trie (by decide +kernel))
    (by omega) 1345 rfl fun s359 h359 => ?_
  refine h359.push hc (pc := 0x199a) [0x19, 0x27] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1927 1348 (by decide +kernel) rfl fun s360 h360 => ?_
  refine h360.jump hc (pc := 0x199d) (jumpAt_trie (by decide +kernel)) jd1927 (by omega) 0x1927
    1356 (by decide +kernel) rfl fun s361 h361 => ?_
  refine h361.jumpdest hc (pc := 0x1927) (jumpAt_trie (by decide +kernel)) (by omega) 1357 rfl fun
    s362 h362 => ?_
  refine h362.dup hc 8 (v := 0x64) rfl (pc := 0x1928) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1360 rfl fun s363 h363 => ?_
  refine h363.dup hc 1 (v := 0x40) rfl (pc := 0x1929) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1363 rfl fun s364 h364 => ?_
  refine h364.dup hc 3 (v := 0x40) rfl (pc := 0x192a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1366 rfl fun s365 h365 => ?_
  exact k _ h365

/-- Steps 365 to 388 (pc `0x192b` to `0x1950`, 24 steps, 84 gas). -/
theorem hd9 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h365 : Sh W s [0x40, 0x40, 0x64, 0x40, 0x40, 0x1a0, 0x44, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2,
      0x91dd7346]
      hm1 G 1366)
    (hg : 1450 ≤ G)
    (k : ∀ s', Sh W s' [0x64, 0x80, 0x60, 0x2, 0x44, 0x2, 0x1957, 0x91dd7346]
      hm1 G 1450 → Reach ⟨0x1950, ctx, s'⟩ P) :
    Reach ⟨0x192b, ctx, s⟩ P := by
  have hc := R.code
  refine h365.bin hc (op := .lt) rfl (pc := 0x192b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1369 rfl fun s366 h366 => ?_
  refine h366.push hc (pc := 0x192c) [0x19, 0x6f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x196f 1372 (by decide +kernel) rfl fun s367 h367 => ?_
  refine h367.jumpi_fall hc (pc := 0x192f) (jumpAt_trie (by decide +kernel)) (by omega) 1382 rfl
    fun s368 h368 => ?_
  refine h368.swap hc 0 (S' := [0x40, 0x64, 0x40, 0x1a0, 0x44, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2,
    0x91dd7346]) rfl (pc := 0x1930) (nextAt_trie (by decide +kernel))
    (by omega) 1385 rfl fun s369 h369 => ?_
  refine h369.pop hc (pc := 0x1931) (nextAt_trie (by decide +kernel)) (by omega) 1387 rfl fun s370
    h370 => ?_
  refine h370.push hc (pc := 0x1932) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 1390 (by decide +kernel) rfl fun s371 h371 => ?_
  refine h371.swap hc 2 (S' := [0x1a0, 0x64, 0x40, 0x80, 0x44, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2,
    0x91dd7346]) rfl (pc := 0x1934) (nextAt_trie (by decide +kernel))
    (by omega) 1393 rfl fun s372 h372 => ?_
  refine h372.swap hc 1 (S' := [0x40, 0x64, 0x1a0, 0x80, 0x44, 0x240, 0x0, 0x2, 0x44, 0x64, 0x2,
    0x91dd7346]) rfl (pc := 0x1935) (nextAt_trie (by decide +kernel))
    (by omega) 1396 rfl fun s373 h373 => ?_
  refine h373.pop hc (pc := 0x1936) (nextAt_trie (by decide +kernel)) (by omega) 1398 rfl fun s374
    h374 => ?_
  refine h374.bin hc (op := .add) rfl (pc := 0x1937) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x204 (by decide +kernel) 1401 rfl fun s375 h375 => ?_
  refine h375.bin hc (op := .add) rfl (pc := 0x1938) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x284 (by decide +kernel) 1404 rfl fun s376 h376 => ?_
  refine h376.swap hc 1 (S' := [0x240, 0x44, 0x284, 0x0, 0x2, 0x44, 0x64, 0x2, 0x91dd7346]) rfl
    (pc := 0x1939) (nextAt_trie (by decide +kernel))
    (by omega) 1407 rfl fun s377 h377 => ?_
  refine h377.bin hc (op := .add) rfl (pc := 0x193a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x284 (by decide +kernel) 1410 rfl fun s378 h378 => ?_
  refine h378.bin hc (op := .lt) rfl (pc := 0x193b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1413 rfl fun s379 h379 => ?_
  refine h379.bin hc (op := .or) rfl (pc := 0x193c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1416 rfl fun s380 h380 => ?_
  refine h380.push hc (pc := 0x193d) [0x19, 0x62] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1962 1419 (by decide +kernel) rfl fun s381 h381 => ?_
  refine h381.jumpi_fall hc (pc := 0x1940) (jumpAt_trie (by decide +kernel)) (by omega) 1429 rfl
    fun s382 h382 => ?_
  refine h382.push hc (pc := 0x1941) [0x60] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x60 1432 (by decide +kernel) rfl fun s383 h383 => ?_
  refine h383.push hc (pc := 0x1943) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x80 1435 (by decide +kernel) rfl fun s384 h384 => ?_
  refine h384.push hc (pc := 0x1945) [0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffff 1438 (by decide +kernel) rfl fun s385 h385 => ?_
  refine h385.push hc (pc := 0x194a) [0x19, 0x57] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1957 1441 (by decide +kernel) rfl fun s386 h386 => ?_
  refine h386.swap hc 6 (S' := [0x2, 0xffffffff, 0x80, 0x60, 0x2, 0x44, 0x64, 0x1957, 0x91dd7346])
    rfl (pc := 0x194d) (nextAt_trie (by decide +kernel))
    (by omega) 1444 rfl fun s387 h387 => ?_
  refine h387.bin hc (op := .and) rfl (pc := 0x194e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2 (by decide +kernel) 1447 rfl fun s388 h388 => ?_
  refine h388.swap hc 4 (S' := [0x64, 0x80, 0x60, 0x2, 0x44, 0x2, 0x1957, 0x91dd7346]) rfl
    (pc := 0x194f) (nextAt_trie (by decide +kernel))
    (by omega) 1450 rfl fun s389 h389 => ?_
  exact k _ h389

/-- Steps 389 to 412 (pc `0x1950` to `0x3783`, 24 steps, 86 gas). -/
theorem hd10 {s : Frame.State} {G : Nat} (R : Req ctx v)
    (h389 : Sh W s [0x64, 0x80, 0x60, 0x2, 0x44, 0x2, 0x1957, 0x91dd7346]
      hm1 G 1450)
    (hg : 1536 ≤ G)
    (k : ∀ s', Sh W s' [0x1, 0x0, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]
      hm1 G 1536 → Reach ⟨0x3783, ctx, s'⟩ P) :
    Reach ⟨0x1950, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h389.bin hc (op := .add) rfl (pc := 0x1950) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xe4 (by decide +kernel) 1453 rfl fun s390 h390 => ?_
  refine h390.swap hc 2 (S' := [0x44, 0x60, 0x2, 0xe4, 0x2, 0x1957, 0x91dd7346]) rfl (pc := 0x1951)
    (nextAt_trie (by decide +kernel))
    (by omega) 1456 rfl fun s391 h391 => ?_
  refine h391.bin hc (op := .add) rfl (pc := 0x1952) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa4 (by decide +kernel) 1459 rfl fun s392 h392 => ?_
  refine h392.push hc (pc := 0x1953) [0x37, 0x6b] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x376b 1462 (by decide +kernel) rfl fun s393 h393 => ?_
  refine h393.jump hc (pc := 0x1956) (jumpAt_trie (by decide +kernel)) jd376b (by omega) 0x376b
    1470 (by decide +kernel) rfl fun s394 h394 => ?_
  refine h394.jumpdest hc (pc := 0x376b) (jumpAt_trie (by decide +kernel)) (by omega) 1471 rfl fun
    s395 h395 => ?_
  refine h395.swap hc 0 (S' := [0x2, 0xa4, 0xe4, 0x2, 0x1957, 0x91dd7346]) rfl (pc := 0x376c)
    (nextAt_trie (by decide +kernel))
    (by omega) 1474 rfl fun s396 h396 => ?_
  refine h396.swap hc 2 (S' := [0x2, 0xa4, 0xe4, 0x2, 0x1957, 0x91dd7346]) rfl (pc := 0x376d)
    (nextAt_trie (by decide +kernel))
    (by omega) 1477 rfl fun s397 h397 => ?_
  refine h397.swap hc 1 (S' := [0xe4, 0xa4, 0x2, 0x2, 0x1957, 0x91dd7346]) rfl (pc := 0x376e)
    (nextAt_trie (by decide +kernel))
    (by omega) 1480 rfl fun s398 h398 => ?_
  refine h398.swap hc 3 (S' := [0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl (pc := 0x376f)
    (nextAt_trie (by decide +kernel))
    (by omega) 1483 rfl fun s399 h399 => ?_
  refine h399.dup hc 2 (v := 0x2) rfl (pc := 0x3770) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1486 rfl fun s400 h400 => ?_
  refine h400.dup hc 4 (v := 0x2) rfl (pc := 0x3771) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1489 rfl fun s401 h401 => ?_
  refine h401.bin hc (op := .sub) rfl (pc := 0x3772) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1492 rfl fun s402 h402 => ?_
  refine h402.push hc (pc := 0x3773) [0x37, 0xac] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x37ac 1495 (by decide +kernel) rfl fun s403 h403 => ?_
  refine h403.jumpi_fall hc (pc := 0x3776) (jumpAt_trie (by decide +kernel)) (by omega) 1505 rfl
    fun s404 h404 => ?_
  refine h404.push0 hc (pc := 0x3777) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 1507 rfl fun s405 h405 => ?_
  refine h405.jumpdest hc (pc := 0x3778) (jumpAt_trie (by decide +kernel)) (by omega) 1508 rfl fun
    s406 h406 => ?_
  refine h406.dup hc 4 (v := 0x2) rfl (pc := 0x3779) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1511 rfl fun s407 h407 => ?_
  refine h407.dup hc 1 (v := 0x0) rfl (pc := 0x377a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1514 rfl fun s408 h408 => ?_
  refine h408.bin hc (op := .lt) rfl (pc := 0x377b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 1517 rfl fun s409 h409 => ?_
  refine h409.un hc (op := .iszero) rfl (pc := 0x377c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1520 rfl fun s410 h410 => ?_
  refine h410.push hc (pc := 0x377d) [0x37, 0xa4] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x37a4 1523 (by decide +kernel) rfl fun s411 h411 => ?_
  refine h411.jumpi_fall hc (pc := 0x3780) (jumpAt_trie (by decide +kernel)) (by omega) 1533 rfl
    fun s412 h412 => ?_
  refine h412.push hc (pc := 0x3781) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 1536 (by decide +kernel) rfl fun s413 h413 => ?_
  exact k _ h413

end Blanc.Lift.UniswapV4.PositionManager.GasCallback
