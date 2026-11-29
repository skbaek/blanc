import Blanc.Lift.UniswapV4.PoolManager.CallSites
import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice

/-!
# The ERC-20 `transfer` site (`0x3341`): its message is `Sent.transfer`

Goal `blanc-uniswap-line-v1`, unit F6 (`RuleBook.CallFacts.classifies`), at frame level, for every
run of a manager frame (finished, reverted, halted or faulted). `CurrencyLibrary.transfer`'s ERC-20
branch, entered at `0x32ea` only from the `JUMPI` at `0x3218` on `token & mask160 ≠ 0`
(`transferBranch_pred`, taken here as the premise `hin`), runs 30 straight-line instructions to its `CALL` at `0x3341`:

    mstore(fmp, 0xa9059cbb << 224); mstore(fmp + 4, to & mask160); mstore(fmp + 0x24, amount)
    call(gas(), token, 0, fmp, 0x44, 0, 0x20)

`managerFrame_transfer_input` reads the run backwards from the `CALL` node to the branch's
`JUMPDEST` (`spine_backT` over `transferTable`) and on to the comparison block at `0x31fc`, then
forwards through the steps: the target is the token word whose mask is the nonzero condition, the
value is the pushed `0`, and the calldata is the selector, the masked recipient word and the
amount. The free pointer is below `2 ^ 63`, so `fmp + 4` and `fmp + 0x24` do not wrap: the node
after the first `MSTORE` has memory covering `fmp + 32`, and its memory potential is below `2 ^ 63`
(the premise `hpot`, which `Jaune.Frame.Run.visits_memoryPotential_le` gives for the visits of a
run whose root is entered, on a fork without state gas).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-! ### Memory facts -/

/-- A nonempty write covers its bytes. -/
theorem memory_size_write_ge (m : Memory) (index : Nat) {bs : Bytes} (h : bs ≠ []) :
    index + bs.length ≤ (m.write index bs).size := by
  cases bs with
  | nil => exact absurd rfl h
  | cons b bs =>
    simp only [Memory.write]
    split
    · split <;> assumption
    · simp only [ceil32]
      split <;> omega

/-- Memory whose price is below `2 ^ 63` is shorter than `2 ^ 63` bytes. -/
theorem memory_size_lt_of_potential {m : Machine} (h : Machine.memoryPotential m < 2 ^ 63) :
    m.memory.size < 2 ^ 63 := by
  have hc : calculateMemoryGasCost m.memory.size < 2 ^ 63 := by
    unfold Machine.memoryPotential at h
    omega
  by_contra hn
  have hm := calculateMemoryGasCost_mono (Nat.le_of_not_gt hn)
  have hlarge : 2 ^ 63 ≤ calculateMemoryGasCost (2 ^ 63) := by decide
  omega

/-- Three words written at `fmp`, `fmp + 4` and `fmp + 0x24` read back from `fmp` as the first
word's four leading bytes, then the other two words. -/
theorem read_three_writes (m : Memory) (fmp : Nat) (sel w amt : U256) :
    ((((m.write fmp sel.toBytes).write (fmp + 4) w.toBytes).write (fmp + 0x24) amt.toBytes).read
      fmp 0x44).1 = sel.toBytes.take 4 ++ w.toBytes ++ amt.toBytes := by
  have hl : ∀ x : U256, x.toBytes.length = 32 := fun x => U256.length_toBytes x
  have h04 : (((m.write fmp sel.toBytes).write (fmp + 4) w.toBytes).write (fmp + 0x24)
      amt.toBytes).AgreeOn fmp (fmp + 4) (m.write fmp sel.toBytes) := by
    intro j hj1 hj2
    exact (Memory.agreeOn_write_of_disjoint _ (fmp + 0x24) fmp (fmp + 4) amt.toBytes
      (.inr (by omega)) j hj1 hj2).trans
      (Memory.agreeOn_write_of_disjoint _ (fmp + 4) fmp (fmp + 4) w.toBytes (.inr (by omega)) j hj1 hj2)
  have hsel : ((((m.write fmp sel.toBytes).write (fmp + 4) w.toBytes).write (fmp + 0x24)
      amt.toBytes).read fmp 4).1 = sel.toBytes.take 4 := by
    rw [Memory.read_eq_of_agreeOn h04]
    have hm1 : ((m.write fmp sel.toBytes).read fmp 32).1 = sel.toBytes := by
      rw [← hl sel]; exact Memory.read_write_exact m fmp sel.toBytes
    rw [show (32 : Nat) = 4 + 28 from rfl, Memory.read_append] at hm1
    have htake := congrArg (List.take 4) hm1
    rw [List.take_append_of_le_length (by rw [Memory.read_length]),
      List.take_of_length_le (by rw [Memory.read_length])] at htake
    exact htake
  have hw : ((((m.write fmp sel.toBytes).write (fmp + 4) w.toBytes).write (fmp + 0x24)
      amt.toBytes).read (fmp + 4) 32).1 = w.toBytes := by
    rw [Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ (fmp + 0x24) (fmp + 4)
      (fmp + 4 + 32) amt.toBytes (.inr (by omega))), ← hl w]
    exact Memory.read_write_exact _ (fmp + 4) w.toBytes
  have ha : ((((m.write fmp sel.toBytes).write (fmp + 4) w.toBytes).write (fmp + 0x24)
      amt.toBytes).read (fmp + 0x24) 32).1 = amt.toBytes := by
    rw [← hl amt]
    exact Memory.read_write_exact _ (fmp + 0x24) amt.toBytes
  rw [show (0x44 : Nat) = 4 + (32 + 32) from rfl, Memory.read_append, Memory.read_append, hsel, hw,
    show fmp + 4 + 32 = fmp + 0x24 by omega, ha, List.append_assoc]

/-- A `SWAP` that ran found the word it swaps with. -/
theorem swap_run_getElem {ctx : CallContext} {s s' : Frame.State} {i : Fin 16}
    (run : NextOp.Run ctx s (.plain (.swap i)) s') : ∃ y, s.stack[i.val + 1]? = some y := by
  obtain ⟨x, xs, y, hs, hy⟩ := swap_run_words run
  exact ⟨y, by rw [hs, List.getElem?_cons_succ]; exact hy⟩

/-! ### Positions -/

/-- `transfer`'s selector word and the address mask, as the code pushes them. -/
abbrev selW : U256 := Bytes.toU256 [0xa9, 0x05, 0x9c, 0xbb, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
  0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

abbrev maskW : U256 := Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]

/-- The straight-line predecessors on the way to `0x3341`, from `0x32ea` and from `0x31fc`. -/
def transferTable : List (Nat × Nat) :=
  [(0x3341, 0x3340),
   (0x3340, 0x333f),
   (0x333f, 0x333e),
   (0x333e, 0x333d),
   (0x333d, 0x333b),
   (0x333b, 0x333a),
   (0x333a, 0x3339),
   (0x3339, 0x3338),
   (0x3338, 0x3336),
   (0x3336, 0x3335),
   (0x3335, 0x3334),
   (0x3334, 0x3333),
   (0x3333, 0x3312),
   (0x3312, 0x3311),
   (0x3311, 0x3310),
   (0x3310, 0x330f),
   (0x330f, 0x330e),
   (0x330e, 0x330d),
   (0x330d, 0x330c),
   (0x330c, 0x32f7),
   (0x32f7, 0x32f6),
   (0x32f6, 0x32f4),
   (0x32f4, 0x32f3),
   (0x32f3, 0x32f2),
   (0x32f2, 0x32f1),
   (0x32f1, 0x32f0),
   (0x32f0, 0x32ee),
   (0x32ee, 0x32ed),
   (0x32ed, 0x32eb),
   (0x32eb, 0x32ea),
   (0x3218, 0x3215),
   (0x3215, 0x3214),
   (0x3214, 0x3213),
   (0x3213, 0x3212),
   (0x3212, 0x3211),
   (0x3211, 0x31fc)]

theorem code_predTransfer :
    startsAllAt (predOkT transferTable) 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

theorem back_t (q p0 : Nat) (h1 : transferTable.lookup q = some p0)
    (h2 : jumpable code q = false) : transferTable.lookup q = some p0 ∧ jumpable code q = false :=
  ⟨h1, h2⟩

theorem getOp_managerCode_jump {p : Nat} {j : JumpOp} (h : jumpAtD decT p j = true) :
    Blanc.V4.managerCode.getOp p = some (.jump j) := by
  rw [← code_eq_managerCode]; exact op_jump h

theorem selTransfer_bytes : (wordOf selTransfer).drop 28 = selW.toBytes.take 4 := by
  decide +kernel

/-! ### Position facts -/

theorem tb_3218 : transferTable.lookup 0x3218 = some 0x3215 ∧ jumpable code 0x3218 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3215 : transferTable.lookup 0x3215 = some 0x3214 ∧ jumpable code 0x3215 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3214 : transferTable.lookup 0x3214 = some 0x3213 ∧ jumpable code 0x3214 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3213 : transferTable.lookup 0x3213 = some 0x3212 ∧ jumpable code 0x3213 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3212 : transferTable.lookup 0x3212 = some 0x3211 ∧ jumpable code 0x3212 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3211 : transferTable.lookup 0x3211 = some 0x31fc ∧ jumpable code 0x3211 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem to_31fc : nextAtD decT 0x31fc (.push [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)) = true := by decide +kernel

theorem to_3211 : nextAtD decT 0x3211 (.plain (.dup 1)) = true := by decide +kernel

theorem to_3212 : nextAtD decT 0x3212 (.plain .and) = true := by decide +kernel

theorem to_3213 : nextAtD decT 0x3213 (.plain (.swap 0)) = true := by decide +kernel

theorem to_3214 : nextAtD decT 0x3214 (.plain (.dup 1)) = true := by decide +kernel

theorem to_3215 : nextAtD decT 0x3215 (.push [0x32, 0xea] (by decide)) = true := by decide +kernel

theorem tb_330f : transferTable.lookup 0x330f = some 0x330e ∧ jumpable code 0x330f = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_330e : transferTable.lookup 0x330e = some 0x330d ∧ jumpable code 0x330e = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_330d : transferTable.lookup 0x330d = some 0x330c ∧ jumpable code 0x330d = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_330c : transferTable.lookup 0x330c = some 0x32f7 ∧ jumpable code 0x330c = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_32f7 : transferTable.lookup 0x32f7 = some 0x32f6 ∧ jumpable code 0x32f7 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_32f6 : transferTable.lookup 0x32f6 = some 0x32f4 ∧ jumpable code 0x32f6 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_32f4 : transferTable.lookup 0x32f4 = some 0x32f3 ∧ jumpable code 0x32f4 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_32f3 : transferTable.lookup 0x32f3 = some 0x32f2 ∧ jumpable code 0x32f3 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_32f2 : transferTable.lookup 0x32f2 = some 0x32f1 ∧ jumpable code 0x32f2 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_32f1 : transferTable.lookup 0x32f1 = some 0x32f0 ∧ jumpable code 0x32f1 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_32f0 : transferTable.lookup 0x32f0 = some 0x32ee ∧ jumpable code 0x32f0 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_32ee : transferTable.lookup 0x32ee = some 0x32ed ∧ jumpable code 0x32ee = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_32ed : transferTable.lookup 0x32ed = some 0x32eb ∧ jumpable code 0x32ed = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_32eb : transferTable.lookup 0x32eb = some 0x32ea ∧ jumpable code 0x32eb = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem op_32ea : Blanc.V4.managerCode.getOp 0x32ea = some (.jump .jumpdest) :=
  getOp_managerCode_jump (by decide +kernel)

theorem to_32eb : nextAtD decT 0x32eb (.push [0x20] (by decide)) = true := by decide +kernel

theorem to_32ed : nextAtD decT 0x32ed (.push [] (by decide)) = true := by decide +kernel

theorem to_32ee : nextAtD decT 0x32ee (.push [0x44] (by decide)) = true := by decide +kernel

theorem to_32f0 : nextAtD decT 0x32f0 (.plain (.dup 1)) = true := by decide +kernel

theorem to_32f1 : nextAtD decT 0x32f1 (.plain (.swap 4)) = true := by decide +kernel

theorem to_32f2 : nextAtD decT 0x32f2 (.plain (.swap 6)) = true := by decide +kernel

theorem to_32f3 : nextAtD decT 0x32f3 (.plain (.dup 2)) = true := by decide +kernel

theorem to_32f4 : nextAtD decT 0x32f4 (.push [0x40] (by decide)) = true := by decide +kernel

theorem to_32f6 : nextAtD decT 0x32f6 (.plain (.swap 5)) = true := by decide +kernel

theorem to_32f7 : nextAtD decT 0x32f7 (.push [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)) = true := by decide +kernel

theorem to_330c : nextAtD decT 0x330c (.plain (.swap 8)) = true := by decide +kernel

theorem to_330d : nextAtD decT 0x330d (.plain (.dup 7)) = true := by decide +kernel

theorem to_330e : nextAtD decT 0x330e (.plain .mload) = true := by decide +kernel

theorem tb_3341 : transferTable.lookup 0x3341 = some 0x3340 ∧ jumpable code 0x3341 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3340 : transferTable.lookup 0x3340 = some 0x333f ∧ jumpable code 0x3340 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_333f : transferTable.lookup 0x333f = some 0x333e ∧ jumpable code 0x333f = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_333e : transferTable.lookup 0x333e = some 0x333d ∧ jumpable code 0x333e = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_333d : transferTable.lookup 0x333d = some 0x333b ∧ jumpable code 0x333d = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_333b : transferTable.lookup 0x333b = some 0x333a ∧ jumpable code 0x333b = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_333a : transferTable.lookup 0x333a = some 0x3339 ∧ jumpable code 0x333a = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3339 : transferTable.lookup 0x3339 = some 0x3338 ∧ jumpable code 0x3339 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3338 : transferTable.lookup 0x3338 = some 0x3336 ∧ jumpable code 0x3338 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3336 : transferTable.lookup 0x3336 = some 0x3335 ∧ jumpable code 0x3336 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3335 : transferTable.lookup 0x3335 = some 0x3334 ∧ jumpable code 0x3335 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3334 : transferTable.lookup 0x3334 = some 0x3333 ∧ jumpable code 0x3334 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3333 : transferTable.lookup 0x3333 = some 0x3312 ∧ jumpable code 0x3333 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3312 : transferTable.lookup 0x3312 = some 0x3311 ∧ jumpable code 0x3312 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3311 : transferTable.lookup 0x3311 = some 0x3310 ∧ jumpable code 0x3311 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3310 : transferTable.lookup 0x3310 = some 0x330f ∧ jumpable code 0x3310 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem to_330f : nextAtD decT 0x330f (.plain (.swap 9)) = true := by decide +kernel

theorem to_3310 : nextAtD decT 0x3310 (.plain (.dup 10)) = true := by decide +kernel

theorem to_3311 : nextAtD decT 0x3311 (.plain (.swap 4)) = true := by decide +kernel

theorem to_3312 : nextAtD decT 0x3312 (.push [0xa9, 0x05, 0x9c, 0xbb, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) = true := by decide +kernel

theorem to_3333 : nextAtD decT 0x3333 (.plain (.dup 6)) = true := by decide +kernel

theorem to_3334 : nextAtD decT 0x3334 (.plain .mstore) = true := by decide +kernel

theorem to_3335 : nextAtD decT 0x3335 (.plain .and) = true := by decide +kernel

theorem to_3336 : nextAtD decT 0x3336 (.push [0x04] (by decide)) = true := by decide +kernel

theorem to_3338 : nextAtD decT 0x3338 (.plain (.dup 5)) = true := by decide +kernel

theorem to_3339 : nextAtD decT 0x3339 (.plain .add) = true := by decide +kernel

theorem to_333a : nextAtD decT 0x333a (.plain .mstore) = true := by decide +kernel

theorem to_333b : nextAtD decT 0x333b (.push [0x24] (by decide)) = true := by decide +kernel

theorem to_333d : nextAtD decT 0x333d (.plain (.dup 4)) = true := by decide +kernel

theorem to_333e : nextAtD decT 0x333e (.plain .add) = true := by decide +kernel

theorem to_333f : nextAtD decT 0x333f (.plain .mstore) = true := by decide +kernel

theorem to_3340 : nextAtD decT 0x3340 (.plain .gas) = true := by decide +kernel

theorem op_3218 : Blanc.V4.managerCode.getOp 0x3218 = some (.jump .jumpi) :=
  getOp_managerCode_jump (by decide +kernel)

/-! ### The way to the site -/

/-- **The comparison block** (`0x31fc`..`0x3218`): after the `JUMPI` at `0x3218` is taken, the
stack is the token word over its mask, and the mask is nonzero. -/
theorem transfer_branch_word {F y z : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hy : y ∈ Frame.Run.spine F.run) (hyp : y.start.pc = 0x3218) (hya : y.parentNext = some z)
    {t w : U256} {rest : List U256} (hyst : y.start.state.stack = t :: w :: rest) (hw : w ≠ 0) :
    ∃ A S0, z.start.state.stack = A :: U256.and A maskW :: S0 ∧ U256.and A maskW ≠ 0 := by
  obtain ⟨b5, bs5, be5, bp5, bc5⟩ := spine_backT code_predTransfer hcode hpc hy hyp (by decide) tb_3218
  obtain ⟨b4, bs4, be4, bp4, bc4⟩ := spine_backT code_predTransfer hcode hpc bs5 bp5 (by decide) tb_3215
  obtain ⟨b3, bs3, be3, bp3, bc3⟩ := spine_backT code_predTransfer hcode hpc bs4 bp4 (by decide) tb_3214
  obtain ⟨b2, bs2, be2, bp2, bc2⟩ := spine_backT code_predTransfer hcode hpc bs3 bp3 (by decide) tb_3213
  obtain ⟨b1, bs1, be1, bp1, bc1⟩ := spine_backT code_predTransfer hcode hpc bs2 bp2 (by decide) tb_3212
  obtain ⟨b0, bs0, be0, bp0, bc0⟩ := spine_backT code_predTransfer hcode hpc bs1 bp1 (by decide) tb_3211
  generalize bh0' : b0.start.state.stack = S0
  have bh0 : b0.start.state.stack = S0 := bh0'
  have br0 := run_of_parentNext be0 bc0 (n := .push [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)) (by rw [bp0]; exact to_31fc)
  have bt0 := step_push br0
  have bh1 : b1.start.state.stack = maskW :: S0 := by rw [bt0.1, bh0]
  have br1 := run_of_parentNext be1 bc1 (n := .plain (.dup 1)) (by rw [bp1]; exact to_3211)
  obtain ⟨v1, hv1⟩ := dup_run_word br1
  rw [bh1] at hv1
  rcases S0 with _ | ⟨A, S0⟩
  · nomatch hv1
  have bt1 := step_dup (by rw [bh1]; rfl) br1
  have bh2 : b2.start.state.stack = A :: maskW :: A :: S0 := by rw [bt1.1, bh1]
  have br2 := run_of_parentNext be2 bc2 (n := .plain .and) (by rw [bp2]; exact to_3212)
  have bt2 := step_binary (op := .and) rfl bh2 br2
  have bh3 : b3.start.state.stack = (U256.and A maskW) :: A :: S0 := bt2.1
  have br3 := run_of_parentNext be3 bc3 (n := .plain (.swap 0)) (by rw [bp3]; exact to_3213)
  have bt3 := step_swap (y := A) bh3 rfl br3
  have bh4 : b4.start.state.stack = A :: (U256.and A maskW) :: S0 := bt3.1
  have br4 := run_of_parentNext be4 bc4 (n := .plain (.dup 1)) (by rw [bp4]; exact to_3214)
  have bt4 := step_dup (by rw [bh4]; rfl) br4
  have bh5 : b5.start.state.stack = (U256.and A maskW) :: A :: (U256.and A maskW) :: S0 := by rw [bt4.1, bh4]
  have br5 := run_of_parentNext be5 bc5 (n := .push [0x32, 0xea] (by decide)) (by rw [bp5]; exact to_3215)
  have bt5 := step_push br5
  have bh6 : y.start.state.stack = Bytes.toU256 [0x32, 0xea] :: (U256.and A maskW) :: A :: (U256.and A maskW) :: S0 := by rw [bt5.1, bh5]
  obtain ⟨jr, jh, jp, js⟩ := parentNext_jumpOp (by rw [spine_context_of_mem hy, hcode, hyp]; exact op_3218) hya
  have hpb := (jumpi_run bh6 jh).2.2.stack_eq
  rw [js, bh6] at hpb
  simp only [List.cons_append, List.nil_append, List.cons.injEq] at hpb
  rw [bh6] at hyst
  simp only [List.cons.injEq] at hyst
  refine ⟨A, S0, hpb.2.2.symm, ?_⟩
  rw [hyst.2.1]
  exact hw

/-- **The branch head** (`0x32ea`..`0x330e`): from the branch's `JUMPDEST` to the free pointer's
`MLOAD`, the words of the call are laid out. -/
theorem transfer_seg1 {F u : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hu : u ∈ Frame.Run.spine F.run) (hup : u.start.pc = 0x330f) :
    ∃ a0 ∈ Frame.Run.spine F.run, a0.start.pc = 0x32ea ∧ ∀ (A T : U256) (R : List U256),
      a0.start.state.stack = A :: T :: R → ∃ (x2 x3 fmp : U256) (R : List U256),
        u.start.state.stack = fmp :: x2 :: A :: Bytes.toU256 [] :: x3 :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: maskW :: T :: R := by
  obtain ⟨a13, as13, ae13, ap13, ac13⟩ := spine_backT code_predTransfer hcode hpc hu hup (by decide) tb_330f
  obtain ⟨a12, as12, ae12, ap12, ac12⟩ := spine_backT code_predTransfer hcode hpc as13 ap13 (by decide) tb_330e
  obtain ⟨a11, as11, ae11, ap11, ac11⟩ := spine_backT code_predTransfer hcode hpc as12 ap12 (by decide) tb_330d
  obtain ⟨a10, as10, ae10, ap10, ac10⟩ := spine_backT code_predTransfer hcode hpc as11 ap11 (by decide) tb_330c
  obtain ⟨a9, as9, ae9, ap9, ac9⟩ := spine_backT code_predTransfer hcode hpc as10 ap10 (by decide) tb_32f7
  obtain ⟨a8, as8, ae8, ap8, ac8⟩ := spine_backT code_predTransfer hcode hpc as9 ap9 (by decide) tb_32f6
  obtain ⟨a7, as7, ae7, ap7, ac7⟩ := spine_backT code_predTransfer hcode hpc as8 ap8 (by decide) tb_32f4
  obtain ⟨a6, as6, ae6, ap6, ac6⟩ := spine_backT code_predTransfer hcode hpc as7 ap7 (by decide) tb_32f3
  obtain ⟨a5, as5, ae5, ap5, ac5⟩ := spine_backT code_predTransfer hcode hpc as6 ap6 (by decide) tb_32f2
  obtain ⟨a4, as4, ae4, ap4, ac4⟩ := spine_backT code_predTransfer hcode hpc as5 ap5 (by decide) tb_32f1
  obtain ⟨a3, as3, ae3, ap3, ac3⟩ := spine_backT code_predTransfer hcode hpc as4 ap4 (by decide) tb_32f0
  obtain ⟨a2, as2, ae2, ap2, ac2⟩ := spine_backT code_predTransfer hcode hpc as3 ap3 (by decide) tb_32ee
  obtain ⟨a1, as1, ae1, ap1, ac1⟩ := spine_backT code_predTransfer hcode hpc as2 ap2 (by decide) tb_32ed
  obtain ⟨a0, as0, ae0, ap0, ac0⟩ := spine_backT code_predTransfer hcode hpc as1 ap1 (by decide) tb_32eb
  refine ⟨a0, as0, ap0, ?_⟩
  intro A T R ah0
  obtain ⟨jr0, jh0, jp0, js0⟩ := parentNext_jumpOp (by rw [ac0, ap0]; exact op_32ea) ae0
  have ah1 : a1.start.state.stack = A :: T :: R := by
    rw [← js0, (jumpdest_run jh0).2.2.stack_eq, ah0]
  have ar1 := run_of_parentNext ae1 ac1 (n := .push [0x20] (by decide)) (by rw [ap1]; exact to_32eb)
  have at1 := step_push ar1
  have ah2 : a2.start.state.stack = Bytes.toU256 [0x20] :: A :: T :: R := by rw [at1.1, ah1]
  have ar2 := run_of_parentNext ae2 ac2 (n := .push [] (by decide)) (by rw [ap2]; exact to_32ed)
  have at2 := step_push ar2
  have ah3 : a3.start.state.stack = Bytes.toU256 [] :: Bytes.toU256 [0x20] :: A :: T :: R := by rw [at2.1, ah2]
  have ar3 := run_of_parentNext ae3 ac3 (n := .push [0x44] (by decide)) (by rw [ap3]; exact to_32ee)
  have at3 := step_push ar3
  have ah4 : a4.start.state.stack = Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: A :: T :: R := by rw [at3.1, ah3]
  have ar4 := run_of_parentNext ae4 ac4 (n := .plain (.dup 1)) (by rw [ap4]; exact to_32f0)
  have at4 := step_dup (by rw [ah4]; rfl) ar4
  have ah5 : a5.start.state.stack = Bytes.toU256 [] :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: A :: T :: R := by rw [at4.1, ah4]
  have ar5 := run_of_parentNext ae5 ac5 (n := .plain (.swap 4)) (by rw [ap5]; exact to_32f1)
  have at5 := step_swap (y := T) ah5 rfl ar5
  have ah6 : a6.start.state.stack = T :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: A :: Bytes.toU256 [] :: R := at5.1
  have ar6 := run_of_parentNext ae6 ac6 (n := .plain (.swap 6)) (by rw [ap6]; exact to_32f2)
  obtain ⟨v6, hv6⟩ := swap_run_getElem ar6
  rw [ah6] at hv6
  rcases R with _ | ⟨x2, R⟩
  · nomatch hv6
  rcases R with _ | ⟨x3, R⟩
  · nomatch hv6
  have at6 := step_swap (y := x3) ah6 rfl ar6
  have ah7 : a7.start.state.stack = x3 :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: A :: Bytes.toU256 [] :: x2 :: T :: R := at6.1
  have ar7 := run_of_parentNext ae7 ac7 (n := .plain (.dup 2)) (by rw [ap7]; exact to_32f3)
  have at7 := step_dup (by rw [ah7]; rfl) ar7
  have ah8 : a8.start.state.stack = Bytes.toU256 [] :: x3 :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: A :: Bytes.toU256 [] :: x2 :: T :: R := by rw [at7.1, ah7]
  have ar8 := run_of_parentNext ae8 ac8 (n := .push [0x40] (by decide)) (by rw [ap8]; exact to_32f4)
  have at8 := step_push ar8
  have ah9 : a9.start.state.stack = Bytes.toU256 [0x40] :: Bytes.toU256 [] :: x3 :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: A :: Bytes.toU256 [] :: x2 :: T :: R := by rw [at8.1, ah8]
  have ar9 := run_of_parentNext ae9 ac9 (n := .plain (.swap 5)) (by rw [ap9]; exact to_32f6)
  have at9 := step_swap (y := A) ah9 rfl ar9
  have ah10 : a10.start.state.stack = A :: Bytes.toU256 [] :: x3 :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: x2 :: T :: R := at9.1
  have ar10 := run_of_parentNext ae10 ac10 (n := .push [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)) (by rw [ap10]; exact to_32f7)
  have at10 := step_push ar10
  have ah11 : a11.start.state.stack = maskW :: A :: Bytes.toU256 [] :: x3 :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: x2 :: T :: R := by rw [at10.1, ah10]
  have ar11 := run_of_parentNext ae11 ac11 (n := .plain (.swap 8)) (by rw [ap11]; exact to_330c)
  have at11 := step_swap (y := x2) ah11 rfl ar11
  have ah12 : a12.start.state.stack = x2 :: A :: Bytes.toU256 [] :: x3 :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: maskW :: T :: R := at11.1
  have ar12 := run_of_parentNext ae12 ac12 (n := .plain (.dup 7)) (by rw [ap12]; exact to_330d)
  have at12 := step_dup (by rw [ah12]; rfl) ar12
  have ah13 : a13.start.state.stack = Bytes.toU256 [0x40] :: x2 :: A :: Bytes.toU256 [] :: x3 :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: maskW :: T :: R := by rw [at12.1, ah12]
  have ar13 := run_of_parentNext ae13 ac13 (n := .plain .mload) (by rw [ap13]; exact to_330e)
  have at13 := step_mload ah13 ar13
  have ah14 := at13.1
  generalize a13.start.state.memory.wordAt (Bytes.toU256 [0x40]).toNat = fmp at ah14
  have am14 : u.start.state.memory = u.start.state.memory := rfl
  exact ⟨x2, x3, fmp, R, ah14⟩

/-- **The branch tail** (`0x330f`..`0x3341`): the three `MSTORE`s and the `CALL`'s stack. -/
theorem transfer_seg2 {F x : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hp : x.start.pc = 0x3341) :
    ∃ u ∈ Frame.Run.spine F.run, u.start.pc = 0x330f ∧ ∀ (fmp x2 A x3 T : U256) (R : List U256),
      u.start.state.stack = fmp :: x2 :: A :: Bytes.toU256 [] :: x3 :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: maskW :: T :: R →
      (∃ g rest, x.start.state.stack =
        g :: A :: Bytes.toU256 [] :: fmp :: Bytes.toU256 [0x44] :: rest) ∧
      x.start.state.memory = ((((((u.start.state.memory).write (fmp).toNat (selW).toBytes)).write ((fmp + Bytes.toU256 [0x04])).toNat ((U256.and x3 maskW)).toBytes)).write ((fmp + Bytes.toU256 [0x24])).toNat (x2).toBytes) ∧
      ∃ z ∈ Frame.Run.spine F.run,
        z.start.state.memory = (u.start.state.memory).write fmp.toNat selW.toBytes := by
  obtain ⟨c15, cs15, ce15, cp15, cc15⟩ := spine_backT code_predTransfer hcode hpc hx hp (by decide) tb_3341
  obtain ⟨c14, cs14, ce14, cp14, cc14⟩ := spine_backT code_predTransfer hcode hpc cs15 cp15 (by decide) tb_3340
  obtain ⟨c13, cs13, ce13, cp13, cc13⟩ := spine_backT code_predTransfer hcode hpc cs14 cp14 (by decide) tb_333f
  obtain ⟨c12, cs12, ce12, cp12, cc12⟩ := spine_backT code_predTransfer hcode hpc cs13 cp13 (by decide) tb_333e
  obtain ⟨c11, cs11, ce11, cp11, cc11⟩ := spine_backT code_predTransfer hcode hpc cs12 cp12 (by decide) tb_333d
  obtain ⟨c10, cs10, ce10, cp10, cc10⟩ := spine_backT code_predTransfer hcode hpc cs11 cp11 (by decide) tb_333b
  obtain ⟨c9, cs9, ce9, cp9, cc9⟩ := spine_backT code_predTransfer hcode hpc cs10 cp10 (by decide) tb_333a
  obtain ⟨c8, cs8, ce8, cp8, cc8⟩ := spine_backT code_predTransfer hcode hpc cs9 cp9 (by decide) tb_3339
  obtain ⟨c7, cs7, ce7, cp7, cc7⟩ := spine_backT code_predTransfer hcode hpc cs8 cp8 (by decide) tb_3338
  obtain ⟨c6, cs6, ce6, cp6, cc6⟩ := spine_backT code_predTransfer hcode hpc cs7 cp7 (by decide) tb_3336
  obtain ⟨c5, cs5, ce5, cp5, cc5⟩ := spine_backT code_predTransfer hcode hpc cs6 cp6 (by decide) tb_3335
  obtain ⟨c4, cs4, ce4, cp4, cc4⟩ := spine_backT code_predTransfer hcode hpc cs5 cp5 (by decide) tb_3334
  obtain ⟨c3, cs3, ce3, cp3, cc3⟩ := spine_backT code_predTransfer hcode hpc cs4 cp4 (by decide) tb_3333
  obtain ⟨c2, cs2, ce2, cp2, cc2⟩ := spine_backT code_predTransfer hcode hpc cs3 cp3 (by decide) tb_3312
  obtain ⟨c1, cs1, ce1, cp1, cc1⟩ := spine_backT code_predTransfer hcode hpc cs2 cp2 (by decide) tb_3311
  obtain ⟨c0, cs0, ce0, cp0, cc0⟩ := spine_backT code_predTransfer hcode hpc cs1 cp1 (by decide) tb_3310
  refine ⟨c0, cs0, cp0, ?_⟩
  intro fmp x2 A x3 T R ch0
  have cm0 : c0.start.state.memory = c0.start.state.memory := rfl
  have cr0 := run_of_parentNext ce0 cc0 (n := .plain (.swap 9)) (by rw [cp0]; exact to_330f)
  have ct0 := step_swap (y := maskW) ch0 rfl cr0
  have ch1 : c1.start.state.stack = maskW :: x2 :: A :: Bytes.toU256 [] :: x3 :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: fmp :: T :: R := ct0.1
  have cm1 : c1.start.state.memory = c0.start.state.memory := by rw [ct0.2.1, cm0]
  have cr1 := run_of_parentNext ce1 cc1 (n := .plain (.dup 10)) (by rw [cp1]; exact to_3310)
  have ct1 := step_dup (by rw [ch1]; rfl) cr1
  have ch2 : c2.start.state.stack = fmp :: maskW :: x2 :: A :: Bytes.toU256 [] :: x3 :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: fmp :: T :: R := by rw [ct1.1, ch1]
  have cm2 : c2.start.state.memory = c0.start.state.memory := by rw [ct1.2.1, cm1]
  have cr2 := run_of_parentNext ce2 cc2 (n := .plain (.swap 4)) (by rw [cp2]; exact to_3311)
  have ct2 := step_swap (y := x3) ch2 rfl cr2
  have ch3 : c3.start.state.stack = x3 :: maskW :: x2 :: A :: Bytes.toU256 [] :: fmp :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: fmp :: T :: R := ct2.1
  have cm3 : c3.start.state.memory = c0.start.state.memory := by rw [ct2.2.1, cm2]
  have cr3 := run_of_parentNext ce3 cc3 (n := .push [0xa9, 0x05, 0x9c, 0xbb, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) (by rw [cp3]; exact to_3312)
  have ct3 := step_push cr3
  have ch4 : c4.start.state.stack = selW :: x3 :: maskW :: x2 :: A :: Bytes.toU256 [] :: fmp :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: fmp :: T :: R := by rw [ct3.1, ch3]
  have cm4 : c4.start.state.memory = c0.start.state.memory := by rw [ct3.2.1, cm3]
  have cr4 := run_of_parentNext ce4 cc4 (n := .plain (.dup 6)) (by rw [cp4]; exact to_3333)
  have ct4 := step_dup (by rw [ch4]; rfl) cr4
  have ch5 : c5.start.state.stack = fmp :: selW :: x3 :: maskW :: x2 :: A :: Bytes.toU256 [] :: fmp :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: fmp :: T :: R := by rw [ct4.1, ch4]
  have cm5 : c5.start.state.memory = c0.start.state.memory := by rw [ct4.2.1, cm4]
  have cr5 := run_of_parentNext ce5 cc5 (n := .plain .mstore) (by rw [cp5]; exact to_3334)
  have ct5 := step_mstore ch5 cr5
  have ch6 : c6.start.state.stack = x3 :: maskW :: x2 :: A :: Bytes.toU256 [] :: fmp :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: fmp :: T :: R := ct5.1
  have cm6 : c6.start.state.memory = ((c0.start.state.memory).write (fmp).toNat (selW).toBytes) := by rw [ct5.2.1, cm5]
  have cr6 := run_of_parentNext ce6 cc6 (n := .plain .and) (by rw [cp6]; exact to_3335)
  have ct6 := step_binary (op := .and) rfl ch6 cr6
  have ch7 : c7.start.state.stack = (U256.and x3 maskW) :: x2 :: A :: Bytes.toU256 [] :: fmp :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: fmp :: T :: R := ct6.1
  have cm7 : c7.start.state.memory = ((c0.start.state.memory).write (fmp).toNat (selW).toBytes) := by rw [ct6.2.1, cm6]
  have cr7 := run_of_parentNext ce7 cc7 (n := .push [0x04] (by decide)) (by rw [cp7]; exact to_3336)
  have ct7 := step_push cr7
  have ch8 : c8.start.state.stack = Bytes.toU256 [0x04] :: (U256.and x3 maskW) :: x2 :: A :: Bytes.toU256 [] :: fmp :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: fmp :: T :: R := by rw [ct7.1, ch7]
  have cm8 : c8.start.state.memory = ((c0.start.state.memory).write (fmp).toNat (selW).toBytes) := by rw [ct7.2.1, cm7]
  have cr8 := run_of_parentNext ce8 cc8 (n := .plain (.dup 5)) (by rw [cp8]; exact to_3338)
  have ct8 := step_dup (by rw [ch8]; rfl) cr8
  have ch9 : c9.start.state.stack = fmp :: Bytes.toU256 [0x04] :: (U256.and x3 maskW) :: x2 :: A :: Bytes.toU256 [] :: fmp :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: fmp :: T :: R := by rw [ct8.1, ch8]
  have cm9 : c9.start.state.memory = ((c0.start.state.memory).write (fmp).toNat (selW).toBytes) := by rw [ct8.2.1, cm8]
  have cr9 := run_of_parentNext ce9 cc9 (n := .plain .add) (by rw [cp9]; exact to_3339)
  have ct9 := step_binary (op := .add) rfl ch9 cr9
  have ch10 : c10.start.state.stack = (fmp + Bytes.toU256 [0x04]) :: (U256.and x3 maskW) :: x2 :: A :: Bytes.toU256 [] :: fmp :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: fmp :: T :: R := ct9.1
  have cm10 : c10.start.state.memory = ((c0.start.state.memory).write (fmp).toNat (selW).toBytes) := by rw [ct9.2.1, cm9]
  have cr10 := run_of_parentNext ce10 cc10 (n := .plain .mstore) (by rw [cp10]; exact to_333a)
  have ct10 := step_mstore ch10 cr10
  have ch11 : c11.start.state.stack = x2 :: A :: Bytes.toU256 [] :: fmp :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: fmp :: T :: R := ct10.1
  have cm11 : c11.start.state.memory = ((((c0.start.state.memory).write (fmp).toNat (selW).toBytes)).write ((fmp + Bytes.toU256 [0x04])).toNat ((U256.and x3 maskW)).toBytes) := by rw [ct10.2.1, cm10]
  have cr11 := run_of_parentNext ce11 cc11 (n := .push [0x24] (by decide)) (by rw [cp11]; exact to_333b)
  have ct11 := step_push cr11
  have ch12 : c12.start.state.stack = Bytes.toU256 [0x24] :: x2 :: A :: Bytes.toU256 [] :: fmp :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: fmp :: T :: R := by rw [ct11.1, ch11]
  have cm12 : c12.start.state.memory = ((((c0.start.state.memory).write (fmp).toNat (selW).toBytes)).write ((fmp + Bytes.toU256 [0x04])).toNat ((U256.and x3 maskW)).toBytes) := by rw [ct11.2.1, cm11]
  have cr12 := run_of_parentNext ce12 cc12 (n := .plain (.dup 4)) (by rw [cp12]; exact to_333d)
  have ct12 := step_dup (by rw [ch12]; rfl) cr12
  have ch13 : c13.start.state.stack = fmp :: Bytes.toU256 [0x24] :: x2 :: A :: Bytes.toU256 [] :: fmp :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: fmp :: T :: R := by rw [ct12.1, ch12]
  have cm13 : c13.start.state.memory = ((((c0.start.state.memory).write (fmp).toNat (selW).toBytes)).write ((fmp + Bytes.toU256 [0x04])).toNat ((U256.and x3 maskW)).toBytes) := by rw [ct12.2.1, cm12]
  have cr13 := run_of_parentNext ce13 cc13 (n := .plain .add) (by rw [cp13]; exact to_333e)
  have ct13 := step_binary (op := .add) rfl ch13 cr13
  have ch14 : c14.start.state.stack = (fmp + Bytes.toU256 [0x24]) :: x2 :: A :: Bytes.toU256 [] :: fmp :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: fmp :: T :: R := ct13.1
  have cm14 : c14.start.state.memory = ((((c0.start.state.memory).write (fmp).toNat (selW).toBytes)).write ((fmp + Bytes.toU256 [0x04])).toNat ((U256.and x3 maskW)).toBytes) := by rw [ct13.2.1, cm13]
  have cr14 := run_of_parentNext ce14 cc14 (n := .plain .mstore) (by rw [cp14]; exact to_333f)
  have ct14 := step_mstore ch14 cr14
  have ch15 : c15.start.state.stack = A :: Bytes.toU256 [] :: fmp :: Bytes.toU256 [0x44] :: Bytes.toU256 [] :: Bytes.toU256 [0x20] :: Bytes.toU256 [0x40] :: Bytes.toU256 [] :: fmp :: T :: R := ct14.1
  have cm15 : c15.start.state.memory = ((((((c0.start.state.memory).write (fmp).toNat (selW).toBytes)).write ((fmp + Bytes.toU256 [0x04])).toNat ((U256.and x3 maskW)).toBytes)).write ((fmp + Bytes.toU256 [0x24])).toNat (x2).toBytes) := by rw [ct14.2.1, cm14]
  have cr15 := run_of_parentNext ce15 cc15 (n := .plain .gas) (by rw [cp15]; exact to_3340)
  have ct15 := step_gas cr15
  have ch16 := ct15.1
  rw [ch15] at ch16
  have cm16 : x.start.state.memory = ((((((c0.start.state.memory).write (fmp).toNat (selW).toBytes)).write ((fmp + Bytes.toU256 [0x04])).toNat ((U256.and x3 maskW)).toBytes)).write ((fmp + Bytes.toU256 [0x24])).toNat (x2).toBytes) := by rw [ct15.2.1, cm15]
  exact ⟨⟨_, _, ch16⟩, cm16, c6, cs6, cm6⟩

/-! ### The site -/

/-- **The ERC-20 `transfer` site**: in every run of a manager frame whose visits' memory
potentials are below `2 ^ 63`, given the way into the branch (`hin`, which
`transferBranch_pred` proves), the child of the `CALL` at `0x3341` is a call to a nonzero
address, with value `0`, whose calldata is `transfer(recipient, amount)`. -/
theorem managerFrame_transfer_input {F x : Frame.Run.Node} {sp : Spawn}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hpot : ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63)
    (hin : ∀ z ∈ Frame.Run.spine F.run, z.start.pc = 0x32ea →
      ∃ y ∈ Frame.Run.spine F.run, y.parentNext = some z ∧ y.start.pc = 0x3218 ∧
        ∃ t w rest, y.start.state.stack = t :: w :: rest ∧ t.toNat = 0x32ea ∧ w ≠ 0)
    (hx : x ∈ Frame.Run.spine F.run) (hp : x.start.pc = 0x3341)
    (hn : x.start.context.block.rules.stateGas = none) (hsp : nodeSpawn x = some sp) :
    ∃ (recipient : Address) (amount : U256),
      sp.child.message.kind = .call ∧
      sp.child.message.target = some sp.child.message.context.recipient ∧
      sp.child.message.context.recipient ≠ 0 ∧
      sp.child.message.context.caller = x.start.context.recipient ∧
      sp.child.message.context.value = 0 ∧
      sp.child.message.context.isStatic = x.start.context.isStatic ∧
      sp.child.message.context.calldata =
        (wordOf selTransfer).drop 28 ++ addrWord recipient ++ amount.toBytes := by
  obtain ⟨u, hu, hup, hseg2⟩ := transfer_seg2 hcode hpc hx hp
  obtain ⟨a0, as0, ap0, hseg1⟩ := transfer_seg1 hcode hpc hu hup
  obtain ⟨y, hy, hya, hyp, t, w, rest, hyst, -, hw⟩ := hin a0 as0 ap0
  obtain ⟨A, S0, ha0, hAw⟩ := transfer_branch_word hcode hpc hy hyp hya hyst hw
  obtain ⟨x2, x3, fmp, R, hust⟩ := hseg1 A _ S0 ha0
  obtain ⟨⟨g, rest', hxs⟩, hxm, z, hz, hzm⟩ := hseg2 fmp x2 A x3 _ R hust
  -- the bound: the node after the first `MSTORE` covers `fmp + 32`
  have hsz := memory_size_write_ge u.start.state.memory fmp.toNat (bs := selW.toBytes)
    (by decide)
  rw [← hzm] at hsz
  have hlt := memory_size_lt_of_potential (hpot _ hz)
  have hfmp : fmp.toNat + 0x44 < 2 ^ 256 := by
    have h32 : selW.toBytes.length = 32 := U256.length_toBytes _
    have hlt' : z.start.state.memory.size < 2 ^ 63 := hlt
    omega
  -- the `CALL`
  have hop : x.start.context.code.getOp x.start.pc = some (.next (.message .call)) := by
    rw [spine_context_of_mem hx, hcode, hp]; exact op_3341
  obtain ⟨g, tg, v, i, z, o, os, rest, hs, hk, htg, hrc, hcal, hval, hst, hcd⟩ :=
    call_site_message hop hn hsp
  rw [hxs] at hs
  simp only [List.cons.injEq] at hs
  obtain ⟨-, rfl, rfl, rfl, rfl, -⟩ := hs
  refine ⟨x3.toAddress, x2, hk, by rw [htg, hrc], ?_, hcal, by rw [hval]; rfl, hst, ?_⟩
  · -- the token's mask is the taken condition
    rw [hrc]
    intro h0
    apply hAw
    have hm : U256.and A maskW = A.toAddress.toU256 := mask160_and_toAddress_toU256 A
    rw [hm, h0]
    rfl
  · rw [hcd, hxm, show (Bytes.toU256 [0x44]).toNat = 0x44 by decide,
      show Bytes.toU256 [0x04] = Nat.toU256 4 by decide,
      show Bytes.toU256 [0x24] = Nat.toU256 0x24 by decide,
      U256.toNat_add_toU256_of_lt (x := fmp) (n := 4) (by omega),
      U256.toNat_add_toU256_of_lt (x := fmp) (n := 0x24) (by omega), read_three_writes,
      selTransfer_bytes]
    have hm : U256.and x3 maskW = x3.toAddress.toU256 := mask160_and_toAddress_toU256 x3
    rw [hm]
    rfl

end Blanc.Lift.UniswapV4.PoolManager
