import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice
import Blanc.CL.Model.Export

/-!
# Slice 2 / Hook Boundary (`afterAddLiquidity`): bytecode lift & I1/I2/CL.Model rules

Lifts the Uniswap v4 `PoolManager` `modifyLiquidity` post-write hook boundary (`c21 -> c167 ->
afterAddLiquidity -> c157 -> c22`) over `SFunc.RunP (StepIn T) cert.prog` from `PoolManager.lift`:

1. **Part A**: `RunP` steppers for `log 3`, `calldatacopy`, and `returnData`-preserving memory
   operations (`mload`, `mstore`, `returndatacopy`), selector & rounding/prefix facts
   (`V4.selAfterAdd`, `toNat_round32_local`), signed `BalanceDelta` 128-bit arithmetic lemmas,
   and the `Blanc.CL.Model.Store V4KeyW` projection (`worldPoolStore`) preserving `Refines`,
   `WellFormed`, `Model.Inv`, and `claims_le_potential` across storage-preserving world steps.
2. **Part B**: Internal callee specs for `c160` (`toInt128`), `c174` (`BalanceDelta` subtraction),
   `c44` / `c206` / `c204` / `c198` (`afterAddLiquidity` ABI encoder), `c138` (`allocDynamic`
   tracking `mem[0x40]`), `c62` / `c52`, `c139` (`callHook` selector verification & revert propagation),
   `c199` (`callHookWithReturnDelta`), `c167` (`Hooks.afterAddLiquidity`), and `c157`
   (`_accountPoolBalanceDelta`).
3. **Part C**: Top-level `c21`/`c22` `afterAddLiquidity` bytecode lifting (`c21_afterAdd_bytecode_spec`),
   accounting + `Blanc.CL.Model` invariant preservation (`c21_afterAdd_hook_boundary_preserves_inv`),
   and concrete composition with `sync`, `settle`, rollback on hook revert, and J1 conservation
   (`afterAdd_composed_with_sync_settle_rollback_j1`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain Blanc.V4

/-! ### Part A: `RunP` steppers, selector/prefix helpers, `BalanceDelta` math, `CL.Model` bridge -/

private theorem step_mem_returnData {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {row : MemoryRow} (hf : PlainOp.family op = .memory row)
    (run : NextOp.Run ctx s (.plain op) s') :
    s'.machine.returnData = s.machine.returnData := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.run, PlainOp.runCore, Family.run] at h
  rw [hf] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  exact (MemoryRow.step_ok hm).2.choose_spec.choose_spec.choose_spec.2.2.2.2.2

theorem runp_log3 {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {off sz t0 t1 t2 : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain (.log 3)) f) o)
    (hst : s.stack = off :: sz :: t0 :: t1 :: t2 :: rest) (hmem : s.memory.ByteEq mem)
    (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = rest →
      s'.memory.ByteEq mem → s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    have hst' : s.stack = off :: sz :: [t0, t1, t2] ++ rest := by
      rw [hst]
      rfl
    obtain ⟨hstf, hm', hw'⟩ := step_log hst' rfl hstep.run
    exact k _ hs' hstf (fun j => (hm' j).trans (hmem j)) (hw'.trans hw)

theorem runp_calldatacopy {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {d off sz : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .calldatacopy) f) o)
    (hst : s.stack = d :: off :: sz :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = rest →
      s'.memory.ByteEq (mem.write d.toNat (ctx.calldata.sliceD off.toNat sz.toNat 0)) →
      s'.world = w0 → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_calldatacopy hst hstep.run
    exact k _ hs' hst'
      (fun j => (congrArg (fun m => m.byteAt j) hm').trans
        (Memory.byteEq_write_congr hmem d.toNat (ctx.calldata.sliceD off.toNat sz.toNat 0) j))
      (hw'.trans hw)

theorem runp_mload_rd {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {i : U256} {rest : List U256} {mem : Memory} {w0 : World} {rdOut : Bytes}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .mload) f) o)
    (hst : s.stack = i :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (hrd : s.machine.returnData = rdOut)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o →
      s'.stack = mem.wordAt i.toNat :: rest → s'.memory.ByteEq mem →
      s'.world = w0 → s'.machine.returnData = rdOut → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_mload hst hstep.run
    rw [Memory.wordAt_eq_of_byteEq hmem] at hst'
    have hfm : PlainOp.family .mload = .memory _ := rfl
    exact k _ hs' hst' (fun j => (hm' j).trans (hmem j)) (hw'.trans hw)
      ((step_mem_returnData hfm hstep.run).trans hrd)

theorem runp_mstore_rd {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {i x : U256} {rest : List U256} {mem : Memory} {w0 : World} {rdOut : Bytes}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .mstore) f) o)
    (hst : s.stack = i :: x :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (hrd : s.machine.returnData = rdOut)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = rest →
      s'.memory.ByteEq (mem.write i.toNat x.toBytes) →
      s'.world = w0 → s'.machine.returnData = rdOut → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_mstore hst hstep.run
    have hfm : PlainOp.family .mstore = .memory _ := rfl
    exact k _ hs' hst'
      (fun j => (congrArg (fun m => m.byteAt j) hm').trans
        (Memory.byteEq_write_congr hmem i.toNat x.toBytes j))
      (hw'.trans hw) ((step_mem_returnData hfm hstep.run).trans hrd)

theorem runp_returndatacopy_rd {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {d off sz : U256} {rest : List U256} {mem : Memory} {w0 : World}
    {rdOut : Bytes} {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain .returndatacopy) f) o)
    (hst : s.stack = d :: off :: sz :: rest) (hmem : s.memory.ByteEq mem) (hw : s.world = w0)
    (hrd : s.machine.returnData = rdOut)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = rest →
      s'.memory.ByteEq (mem.write d.toNat (rdOut.sliceD off.toNat sz.toNat 0)) →
      s'.world = w0 → s'.machine.returnData = rdOut → Q o) :
    Q o := by
  cases hs with
  | next hstep hs' =>
    obtain ⟨hst', hm', hw'⟩ := step_returndatacopy hst hstep.run
    have hfm : PlainOp.family .returndatacopy = .memory _ := rfl
    rw [hrd] at hm'
    exact k _ hs' hst'
      (fun j => (congrArg (fun m => m.byteAt j) hm').trans
        (Memory.byteEq_write_congr hmem d.toNat (rdOut.sliceD off.toNat sz.toNat 0) j))
      (hw'.trans hw) ((step_mem_returnData hfm hstep.run).trans hrd)

syntax "step_hook" : tactic

open Lean in
macro_rules
  | `(tactic| step_hook) => do
    let hs := mkIdent `hs
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let s := mkIdent `s
    `(tactic|
      first
      | step_runp
      | (apply runp_log3 $hs $hst $hm $hw; intro $s $hs $hst $hm $hw)
      | (apply runp_calldatacopy $hs $hst $hm $hw; intro $s $hs $hst $hm $hw))

macro "step_hook_all" : tactic => `(tactic| repeat step_hook)

syntax "step_hook_rd" : tactic

open Lean in
macro_rules
  | `(tactic| step_hook_rd) => do
    let hs := mkIdent `hs
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let hrd := mkIdent `hrd
    let s := mkIdent `s
    `(tactic|
      first
      | step_runp_rd
      | (apply runp_mload_rd $hs $hst $hm $hw $hrd; intro $s $hs $hst $hm $hw $hrd)
      | (apply runp_mstore_rd $hs $hst $hm $hw $hrd; intro $s $hs $hst $hm $hw $hrd)
      | (apply runp_returndatacopy_rd $hs $hst $hm $hw $hrd; intro $s $hs $hst $hm $hw $hrd))

macro "step_hook_rd_all" : tactic => `(tactic| repeat step_hook_rd)

private theorem ReturnsPred.imp {P Q : Frame.State → Prop} {o : Outcome}
    (h : ReturnsPred P o) (f : ∀ s, P s → Q s) : ReturnsPred Q o := by
  cases o with
  | returned s => exact f s h
  | halted e =>
    cases e with
    | finished _ _ => exact h
    | reverted _ _ => trivial
    | halted _ _ => trivial

private theorem u256_and_eq (a b : U256) : a.and b = a &&& b := rfl
private theorem u256_or_eq (a b : U256) : a.or b = a ||| b := rfl
private theorem u256_shl_eq (a : U256) (n : Nat) : a.shiftLeft n = a <<< n := rfl

private theorem u64_and_comm (a b : UInt64) : a &&& b = b &&& a := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_and, Nat.and_comm]

private theorem u128_and_comm (a b : U128) : a &&& b = b &&& a := by
  rcases a with ⟨a1, a0⟩
  rcases b with ⟨b1, b0⟩
  exact Prod.ext (u64_and_comm a1 b1) (u64_and_comm a0 b0)

private theorem u256_and_comm (a b : U256) : a &&& b = b &&& a := by
  rcases a with ⟨a1, a0⟩
  rcases b with ⟨b1, b0⟩
  exact Prod.ext (u128_and_comm a1 b1) (u128_and_comm a0 b0)

/-! #### Selector, rounding, and `BalanceDelta` 128-bit helpers -/

theorem selAfterAdd_eq : V4.selAfterAdd = 0x9f063efc := by
  decide +kernel

theorem mask160_def :
    Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 :=
  rfl

private def selAfterAddWord : U256 :=
  Bytes.toU256 [0x9f, 0x06, 0x3e, 0xfc, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00]

private def selMaskWord : U256 :=
  Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00]

private def mask128Word : U256 :=
  Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff]

private theorem selAfterAdd_calldataSelector {cd : Bytes} (_hlen : 4 ≤ cd.length)
    (h4 : cd.take 4 = [0x9f, 0x06, 0x3e, 0xfc]) :
    Blanc.Chain.calldataSelector cd = V4.selAfterAdd := by
  unfold Blanc.Chain.calldataSelector
  rw [selAfterAdd_eq]
  have hsplit : cd = [0x9f, 0x06, 0x3e, 0xfc] ++ cd.drop 4 := by
    rw [← h4, List.take_append_drop]
  rw [hsplit, List.append_assoc, List.take_append_of_le_length (by decide)]
  decide

private theorem mem_read4_after_mstore_selAfterAdd {m₀ m₁ m₂ : Memory} {p : Nat}
    (hm1 : m₁.AgreeOn p (p + 4) (m₀.write p selAfterAddWord.toBytes))
    (hm2 : m₂.AgreeOn p (p + 4) m₁) :
    (m₂.read p 4).1 = [0x9f, 0x06, 0x3e, 0xfc] := by
  rw [Memory.read_eq_of_agreeOn (hm2.trans hm1)]
  have hm32 : ((m₀.write p selAfterAddWord.toBytes).read p 32).1 = selAfterAddWord.toBytes := by
    have hlen32 : selAfterAddWord.toBytes.length = 32 := rfl
    rw [← hlen32]
    exact Memory.read_write_exact m₀ p selAfterAddWord.toBytes
  have h32 : (32 : Nat) = 4 + 28 := rfl
  rw [h32, Memory.read_append] at hm32
  have htake := congrArg (List.take 4) hm32
  rw [List.take_append_of_le_length (by rw [Memory.read_length]),
    List.take_of_length_le (by rw [Memory.read_length])] at htake
  rw [htake]
  decide

private theorem u256_toNat_eq_limbs (x : U256) :
    x.toNat = x.1.toNat * 2 ^ 128 + x.2.toNat := by
  rcases x with ⟨xhi, xlo⟩
  change (xhi.toNat <<< 128 ||| xlo.toNat) = _
  rw [← Nat.shiftLeft_add_eq_or_of_lt (@U128.toNat_lt xlo), Nat.shiftLeft_eq]

private theorem u128_toNat_eq_limbs (a : U128) :
    a.toNat = a.1.toNat * 2 ^ 64 + a.2.toNat := by
  rcases a with ⟨a1, a0⟩
  have ha0 : a0.toNat < 2 ^ 64 := a0.toBitVec.isLt
  change (a1.toNat <<< 64 ||| a0.toNat) = _
  rw [← Nat.shiftLeft_add_eq_or_of_lt ha0, Nat.shiftLeft_eq]

private theorem u128_and_le_left (a b : U128) : (a &&& b).toNat ≤ a.toNat := by
  rcases a with ⟨a1, a2⟩
  rcases b with ⟨b1, b2⟩
  have hL := u128_toNat_eq_limbs ((a1 &&& b1, a2 &&& b2) : U128)
  have hR := u128_toNat_eq_limbs ((a1, a2) : U128)
  change U128.toNat ((a1 &&& b1, a2 &&& b2) : U128) ≤ U128.toNat ((a1, a2) : U128)
  rw [hL, hR]
  dsimp only
  have h1 : (a1 &&& b1).toNat ≤ a1.toNat := by
    rw [UInt64.toNat_and]
    exact Nat.and_le_left
  have h2 : (a2 &&& b2).toNat ≤ a2.toNat := by
    rw [UInt64.toNat_and]
    exact Nat.and_le_left
  exact Nat.add_le_add (Nat.mul_le_mul_right _ h1) h2

private def alignMaskWord : U256 :=
  Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]

private theorem u256_and_le_left (x y : U256) : (x &&& y).toNat ≤ x.toNat := by
  rcases x with ⟨x1, x2⟩
  rcases y with ⟨y1, y2⟩
  have hL := u256_toNat_eq_limbs ((x1 &&& y1, x2 &&& y2) : U256)
  have hR := u256_toNat_eq_limbs ((x1, x2) : U256)
  change U256.toNat ((x1 &&& y1, x2 &&& y2) : U256) ≤ U256.toNat ((x1, x2) : U256)
  rw [hL, hR]
  dsimp only
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (u128_and_le_left x1 y1)) (u128_and_le_left x2 y2)

private theorem toNat_add_and_le {x c y : U256} (hx : x.toNat + c.toNat < 2 ^ 256) :
    ((x + c) &&& y).toNat ≤ x.toNat + c.toNat := by
  have hle := u256_and_le_left (x + c) y
  rw [U256.toNat_add, Nat.lowBits_eq_of_lt hx] at hle
  exact hle

private theorem toNat_round32_local {x : U256} (hx : x.toNat + 64 < 2 ^ 256) :
    ((x + Nat.toU256 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat ≤ x.toNat + 0x1f := by
  have hle := u256_and_le_left (x + Nat.toU256 0x1f) (Nat.toU256 (2 ^ 256 - 32))
  rw [U256.toNat_add_toU256_of_lt (by omega)] at hle
  exact hle

private theorem bits_x_128_128 (x : U256) :
    bits x.toNat 128 128 = x.1.toNat := by
  unfold bits
  rw [u256_toNat_eq_limbs, Nat.add_comm (x.1.toNat * 2 ^ 128),
    Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt (@U128.toNat_lt x.2),
    Nat.zero_add, Nat.mod_eq_of_lt (@U128.toNat_lt x.1)]

private theorem bits_x_0_128 (x : U256) :
    bits x.toNat 0 128 = x.2.toNat := by
  unfold bits
  rw [u256_toNat_eq_limbs, Nat.pow_zero, Nat.div_one, Nat.mul_add_mod_self_right,
    Nat.mod_eq_of_lt (@U128.toNat_lt x.2)]

private theorem u128_max_toNat : U128.max.toNat = 2 ^ 128 - 1 := by
  decide

private theorem u64_or_zero (x : UInt64) : x ||| 0 = x := by
  rw [← UInt64.toNat_inj, UInt64.toNat_or, show (0 : UInt64).toNat = 0 from rfl, Nat.or_zero]

private theorem u64_zero_or (x : UInt64) : 0 ||| x = x := by
  rw [← UInt64.toNat_inj, UInt64.toNat_or, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_or]

private theorem u64_zero_and (x : UInt64) : 0 &&& x = 0 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and, show (0 : UInt64).toNat = 0 from rfl, Nat.zero_and]

private theorem u64_max_and (x : UInt64) : (0xffffffffffffffff : UInt64) &&& x = x := by
  have hx : x.toNat < 2 ^ 64 := x.toBitVec.isLt
  rw [← UInt64.toNat_inj, UInt64.toNat_and, Nat.and_comm,
    show (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact Nat.mod_eq_of_lt hx

private theorem u256_and_alignMask_toNat (x : U256) :
    (x &&& alignMaskWord).toNat = x.toNat - x.toNat % 32 := by
  have hmk32 : alignMaskWord =
      (((0xffffffffffffffff, 0xffffffffffffffff) : U128),
        ((0xffffffffffffffff, 0xffffffffffffffe0) : U128)) := rfl
  have hu64_rmax : ∀ u : UInt64, u &&& 0xffffffffffffffff = u := by
    intro u
    rw [u64_and_comm]
    exact u64_max_and u
  rcases x with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
  rw [hmk32]
  have hL := u256_toNat_eq_limbs
    ((((a1 &&& 0xffffffffffffffff, a2 &&& 0xffffffffffffffff) : U128),
      ((a3 &&& 0xffffffffffffffff, a4 &&& 0xffffffffffffffe0) : U128)) : U256)
  have hR := u256_toNat_eq_limbs ((((a1, a2) : U128), ((a3, a4) : U128)) : U256)
  change U256.toNat ((((a1 &&& 0xffffffffffffffff, a2 &&& 0xffffffffffffffff) : U128),
      ((a3 &&& 0xffffffffffffffff, a4 &&& 0xffffffffffffffe0) : U128)) : U256) =
    U256.toNat ((((a1, a2) : U128), ((a3, a4) : U128)) : U256) -
      U256.toNat ((((a1, a2) : U128), ((a3, a4) : U128)) : U256) % 32
  rw [hL, hR]
  dsimp only
  have h1 := u128_toNat_eq_limbs ((a1 &&& 0xffffffffffffffff, a2 &&& 0xffffffffffffffff) : U128)
  have h2 := u128_toNat_eq_limbs ((a3 &&& 0xffffffffffffffff, a4 &&& 0xffffffffffffffe0) : U128)
  have h3 := u128_toNat_eq_limbs ((a1, a2) : U128)
  have h4 := u128_toNat_eq_limbs ((a3, a4) : U128)
  rw [h1, h2, h3, h4]
  dsimp only
  rw [hu64_rmax, hu64_rmax, hu64_rmax]
  have ha4_mod : (a4 &&& 0xffffffffffffffe0).toNat = a4.toNat - a4.toNat % 32 := by
    rw [UInt64.toNat_and, show (0xffffffffffffffe0 : UInt64).toNat = 2 ^ 64 - 32 from rfl]
    have hdiv64 : a4.toNat = (a4.toNat / 32) * 32 + a4.toNat % 32 :=
      (Nat.div_add_mod' _ _).symm
    have ha4_lt : a4.toNat < 2 ^ 64 := a4.toBitVec.isLt
    have hbits : a4.toNat &&& (2 ^ 64 - 32) = (a4.toNat / 32) * 32 := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_and]
      by_cases hi5 : i < 5
      · have hm5 : (2 ^ 64 - 32).testBit i = false := by
          rw [show 2 ^ 64 - 32 = (2 ^ 59 - 1) <<< 5 by decide, Nat.testBit_shiftLeft]
          simp only [show ¬ (5 ≤ i) from by omega, decide_false, Bool.false_and]
        have hr5 : ((a4.toNat / 32) * 32).testBit i = false := by
          rw [show (a4.toNat / 32) * 32 = (a4.toNat / 32) <<< 5 from (Nat.shiftLeft_eq _ 5).symm,
            Nat.testBit_shiftLeft]
          simp only [show ¬ (5 ≤ i) from by omega, decide_false, Bool.false_and]
        rw [hm5, hr5, Bool.and_false]
      · by_cases hi64 : i < 64
        · have hm_true : (2 ^ 64 - 32).testBit i = true := by
            rw [show 2 ^ 64 - 32 = (2 ^ 59 - 1) <<< 5 by decide, Nat.testBit_shiftLeft,
              Nat.testBit_two_pow_sub_one]
            simp only [show 5 ≤ i from by omega, show i - 5 < 59 from by omega,
              decide_true, Bool.and_self]
          have hr_eq : ((a4.toNat / 32) * 32).testBit i = a4.toNat.testBit i := by
            rw [show (a4.toNat / 32) * 32 = (a4.toNat / 2 ^ 5) <<< 5 from (Nat.shiftLeft_eq _ 5).symm,
              Nat.testBit_shiftLeft, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
              decide_eq_true (show i ≥ 5 from by omega), Bool.true_and,
              show 5 + (i - 5) = i from by omega]
          rw [hm_true, hr_eq, Bool.and_true]
        · have ha0 : a4.toNat.testBit i = false :=
            Nat.testBit_lt_two_pow
              (lt_of_lt_of_le ha4_lt (Nat.pow_le_pow_right (by decide) (by omega)))
          have hr0 : ((a4.toNat / 32) * 32).testBit i = false :=
            Nat.testBit_lt_two_pow
              (lt_of_lt_of_le (lt_of_le_of_lt (Nat.div_mul_le_self _ _) ha4_lt)
                (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [ha0, hr0, Bool.false_and]
    omega
  rw [ha4_mod]
  have hmod_le : a4.toNat % 32 ≤ a4.toNat := Nat.mod_le _ _
  omega

private theorem u64_max_or (x : UInt64) :
    (0xffffffffffffffff : UInt64) ||| x = 0xffffffffffffffff := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_or]
  have hx := x.toBitVec.isLt
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, show (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 from rfl]
  by_cases hi : i < 64
  · rw [Nat.testBit_two_pow_sub_one]
    simp only [hi, decide_true, Bool.true_or]
  · have hx0 : x.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hx0, Bool.or_false]

private theorem u128_or_zero (a : U128) : a ||| 0 = a := by
  rcases a with ⟨a1, a0⟩
  exact Prod.ext (u64_or_zero a1) (u64_or_zero a0)

private theorem u128_zero_or (a : U128) : 0 ||| a = a := by
  rcases a with ⟨a1, a0⟩
  exact Prod.ext (u64_zero_or a1) (u64_zero_or a0)

private theorem u128_and_max (a : U128) : U128.max &&& a = a := by
  rcases a with ⟨a1, a0⟩
  exact Prod.ext (u64_max_and a1) (u64_max_and a0)

private theorem u128_zero_and (a : U128) : 0 &&& a = 0 := by
  rcases a with ⟨a1, a0⟩
  exact Prod.ext (u64_zero_and a1) (u64_zero_and a0)

private theorem u128_max_or (a : U128) : U128.max ||| a = U128.max := by
  rcases a with ⟨a1, a0⟩
  exact Prod.ext (u64_max_or a1) (u64_max_or a0)

private theorem u256_shiftRight_128 (x : U256) : x >>> 128 = (0, x.1) := by
  rcases x with ⟨⟨x1h, x1l⟩, x2⟩
  change U256.shiftRight ((x1h, x1l), x2) 128 = (0, (x1h, x1l))
  unfold U256.shiftRight
  change (0, U128.shiftRight (x1h, x1l) 0) = (0, (x1h, x1l))
  unfold U128.shiftRight
  rfl

private theorem u256_shiftLeft_128 (x : U256) : x <<< 128 = (x.2, 0) := by
  rcases x with ⟨x1, ⟨x2h, x2l⟩⟩
  change U256.shiftLeft (x1, (x2h, x2l)) 128 = ((x2h, x2l), 0)
  unfold U256.shiftLeft
  change (U128.shiftLeft (x2h, x2l) 0, 0) = ((x2h, x2l), 0)
  unfold U128.shiftLeft
  rfl

private theorem u256_max_shiftRight_128 : U256.max >>> 128 = (0, U128.max) :=
  u256_shiftRight_128 U256.max

private theorem u256_max_shiftLeft_128 : U256.max <<< 128 = (U128.max, 0) :=
  u256_shiftLeft_128 U256.max

private theorem nat_and_two_pow_eq_zero_iff {x k : Nat} (hx : x < 2 ^ (k + 1)) :
    x &&& 2 ^ k = 0 ↔ x < 2 ^ k := by
  constructor
  · intro h
    by_contra hge
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hdiv : x / 2 ^ k = 1 := by
      have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
      have h1 : 1 ≤ x / 2 ^ k := (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have h2 : x / 2 ^ k < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega
    have htb := congrArg (fun n => Nat.testBit n k) h
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit,
      Nat.testBit_eq_decide_div_mod_eq, hdiv] at htb
    simp only [Nat.one_mod, decide_true, Bool.true_eq_false] at htb
  · intro hlt
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    by_cases hi : i < k
    · rw [Nat.testBit_two_pow_of_ne (by omega), Bool.and_false]
    · have hxi : x.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [hxi, Bool.false_and]

private theorem u8_highBit_iff (u : UInt8) :
    (u.highBit = true ↔ 128 ≤ u.toNat) ∧ (u.highBit = false ↔ u.toNat < 128) := by
  have heq : (u &&& 0x80) = 0 ↔ u.toNat < 128 := by
    rw [← UInt8.toNat_inj, UInt8.toNat_and, show (0 : UInt8).toNat = 0 from rfl,
      show (0x80 : UInt8).toNat = 2 ^ 7 from rfl]
    exact nat_and_two_pow_eq_zero_iff u.toBitVec.isLt
  unfold UInt8.highBit
  have hpos : (u &&& 0x80 != 0) = true ↔ u &&& 0x80 ≠ 0 := bne_iff_ne
  have hneg : (u &&& 0x80 != 0) = false ↔ u &&& 0x80 = 0 := by
    rw [← Bool.not_eq_true, hpos, Classical.not_not]
  rw [hpos, hneg, ne_eq, heq]
  exact ⟨⟨fun h => by omega, fun h hlt => by omega⟩, Iff.rfl⟩

private theorem u64_highBit_iff (u : UInt64) :
    (u.highBit = true ↔ 2 ^ 63 ≤ u.toNat) ∧ (u.highBit = false ↔ u.toNat < 2 ^ 63) := by
  have heq : (u &&& 0x8000000000000000) = 0 ↔ u.toNat < 2 ^ 63 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_and, show (0 : UInt64).toNat = 0 from rfl,
      show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl]
    exact nat_and_two_pow_eq_zero_iff u.toBitVec.isLt
  unfold UInt64.highBit
  have hpos : (u &&& 0x8000000000000000 != 0) = true ↔ u &&& 0x8000000000000000 ≠ 0 := bne_iff_ne
  have hneg : (u &&& 0x8000000000000000 != 0) = false ↔ u &&& 0x8000000000000000 = 0 := by
    rw [← Bool.not_eq_true, hpos, Classical.not_not]
  rw [hpos, hneg, ne_eq, heq]
  exact ⟨⟨fun h => by omega, fun h hlt => by omega⟩, Iff.rfl⟩

private theorem u128_pack16_highBit (a : U128) (xhi : U128) :
    let y : U256 := ⟨xhi, a⟩
    let b := (Bytes.pack y.toBytes 32)[16]'(by rw [Bytes.pack, List.length_takeRightD]; omega)
    (b.highBit = true ↔ 2 ^ 127 ≤ a.toNat) ∧ (b.highBit = false ↔ a.toNat < 2 ^ 127) := by
  rcases a with ⟨a1, a0⟩
  have ha1 : a1.toNat < 2 ^ 64 := a1.toBitVec.isLt
  have ha0 : a0.toNat < 2 ^ 64 := a0.toBitVec.isLt
  have hlimb : U128.toNat (a1, a0) = a1.toNat * 2 ^ 64 + a0.toNat :=
    u128_toNat_eq_limbs (a1, a0)
  have hb_eq :
      ((Bytes.pack (U256.toBytes ⟨xhi, ⟨a1, a0⟩⟩) 32)[16]'(by
        rw [Bytes.pack, List.length_takeRightD]; omega)).toNat = a1.toNat / 2 ^ 56 := by
    change ((((a1 >>> 32).toUInt32 >>> 16).toUInt16 >>> 8).toUInt8).toNat = a1.toNat / 2 ^ 56
    rw [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight,
      show (8 : UInt16).toNat % 16 = 8 from rfl,
      UInt32.toNat_toUInt16, UInt32.toNat_shiftRight,
      show (16 : UInt32).toNat % 32 = 16 from rfl,
      UInt64.toNat_toUInt32, UInt64.toNat_shiftRight,
      show (32 : UInt64).toNat % 64 = 32 from rfl]
    simp only [Nat.shiftRight_eq_div_pow]
    omega
  have hmain := u8_highBit_iff ((Bytes.pack (U256.toBytes ⟨xhi, ⟨a1, a0⟩⟩) 32)[16]'(by
    rw [Bytes.pack, List.length_takeRightD]; omega))
  dsimp only
  rw [hb_eq] at hmain
  rw [hmain.1, hmain.2]
  change (128 ≤ a1.toNat / 2 ^ 56 ↔ 2 ^ 127 ≤ U128.toNat (a1, a0)) ∧
    (a1.toNat / 2 ^ 56 < 128 ↔ U128.toNat (a1, a0) < 2 ^ 127)
  rw [hlimb]
  constructor <;> constructor <;> intro h <;> omega

/-- `x` is the sign-extension of its low 128 bits (`int128` inside `int256`). -/
def IsSignExt128 (x : U256) : Prop :=
  (x.1 = 0 ∧ x.2.toNat < 2 ^ 127) ∨ (x.1 = U128.max ∧ 2 ^ 127 ≤ x.2.toNat)

private theorem isSignExt128_of_signextend15 {x : U256}
    (hx : (Bytes.toU256 [0x0f]).signextend x = x) : IsSignExt128 x := by
  have h15lt : Bytes.toU256 [0x0f] < (31 : U256) := by decide
  have hidx : 32 - ((Bytes.toU256 [0x0f]).toNat + 1) = 16 := by decide
  have hshl : 8 * ((Bytes.toU256 [0x0f]).toNat + 1) = 128 := by decide
  unfold U256.signextend at hx
  simp only [h15lt, ↓reduceDIte, hidx, hshl] at hx
  rcases x with ⟨x1, x2⟩
  have hhb := u128_pack16_highBit x2 x1
  cases hb : ((Bytes.pack (U256.toBytes ⟨x1, x2⟩) 32)[16]'(by
    rw [Bytes.pack, List.length_takeRightD]; omega)).highBit
  · rw [hb] at hx
    dsimp only [cond] at hx
    rw [u256_max_shiftRight_128] at hx
    have h1 : (0 &&& x1) = x1 := (Prod.ext_iff.mp hx).1
    rw [u128_zero_and] at h1
    exact Or.inl ⟨h1.symm, hhb.2.mp hb⟩
  · rw [hb] at hx
    dsimp only [cond] at hx
    rw [u256_max_shiftLeft_128] at hx
    have h1 : (U128.max ||| x1) = x1 := (Prod.ext_iff.mp hx).1
    rw [u128_max_or] at h1
    exact Or.inr ⟨h1.symm, hhb.1.mp hb⟩

private theorem isSignExt128_signextend15 (x : U256) :
    IsSignExt128 ((Bytes.toU256 [0x0f]).signextend x) ∧
      ((Bytes.toU256 [0x0f]).signextend x).2 = x.2 := by
  have h15lt : Bytes.toU256 [0x0f] < (31 : U256) := by decide
  have hidx : 32 - ((Bytes.toU256 [0x0f]).toNat + 1) = 16 := by decide
  have hshl : 8 * ((Bytes.toU256 [0x0f]).toNat + 1) = 128 := by decide
  unfold U256.signextend
  simp only [h15lt, ↓reduceDIte, hidx, hshl]
  rcases x with ⟨x1, x2⟩
  have hhb := u128_pack16_highBit x2 x1
  cases hb : ((Bytes.pack (U256.toBytes ⟨x1, x2⟩) 32)[16]'(by
    rw [Bytes.pack, List.length_takeRightD]; omega)).highBit
  · dsimp only [cond]
    rw [u256_max_shiftRight_128]
    change IsSignExt128 ⟨0 &&& x1, U128.max &&& x2⟩ ∧ (U128.max &&& x2) = x2
    rw [u128_zero_and, u128_and_max]
    exact ⟨Or.inl ⟨rfl, hhb.2.mp hb⟩, rfl⟩
  · dsimp only [cond]
    rw [u256_max_shiftLeft_128]
    change IsSignExt128 ⟨U128.max ||| x1, 0 ||| x2⟩ ∧ (0 ||| x2) = x2
    rw [u128_max_or, u128_zero_or]
    exact ⟨Or.inr ⟨rfl, hhb.1.mp hb⟩, rfl⟩

private theorem isSignExt128_sar128 (x : U256) :
    IsSignExt128 (x.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat) ∧
      (x.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat).2 = x.1 := by
  have h128 : (Bytes.toU256 [0x80]).toNat = 128 := by decide
  have h128_sub : 256 - 128 = 128 := by decide
  rw [h128]
  unfold U256.arithmeticShiftRight U256.isNegative U256.highBit
  rw [u256_shiftRight_128, h128_sub, u256_max_shiftLeft_128]
  rcases x with ⟨x1, x2⟩
  dsimp only [U128.highBit]
  have hx1_limb : x1.toNat = x1.1.toNat * 2 ^ 64 + x1.2.toNat :=
    u128_toNat_eq_limbs x1
  have hx1l : x1.2.toNat < 2 ^ 64 := x1.2.toBitVec.isLt
  have hx1hb := u64_highBit_iff x1.1
  by_cases h : x1.1.highBit = true
  · simp only [h, ↓reduceIte]
    change IsSignExt128 (0 ||| U128.max, x1 ||| 0) ∧ (x1 ||| 0) = x1
    rw [u128_zero_or, u128_or_zero]
    exact ⟨Or.inr ⟨rfl, by rw [hx1_limb]; have := hx1hb.1.mp h; omega⟩, rfl⟩
  · have hfalse : x1.1.highBit = false := Bool.eq_false_iff.mpr h
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    exact ⟨Or.inl ⟨rfl, by rw [hx1_limb]; have := hx1hb.2.mp hfalse; omega⟩, trivial⟩

private theorem signextend15_of_isSignExt128 {x : U256} (hx : IsSignExt128 x) :
    (Bytes.toU256 [0x0f]).signextend x = x := by
  have h15lt : Bytes.toU256 [0x0f] < (31 : U256) := by decide
  have hidx : 32 - ((Bytes.toU256 [0x0f]).toNat + 1) = 16 := by decide
  have hshl : 8 * ((Bytes.toU256 [0x0f]).toNat + 1) = 128 := by decide
  unfold U256.signextend
  simp only [h15lt, ↓reduceDIte, hidx, hshl]
  rcases x with ⟨y1, y2⟩
  rcases hx with ⟨hhi, hlo⟩ | ⟨hhi, hlo⟩
  · rw [(u128_pack16_highBit y2 y1).2.mpr hlo]
    dsimp only [cond]
    rw [u256_max_shiftRight_128]
    exact Prod.ext (by change (0 &&& y1) = y1; rw [u128_zero_and]; exact hhi.symm) (u128_and_max y2)
  · rw [(u128_pack16_highBit y2 y1).1.mpr hlo]
    dsimp only [cond]
    rw [u256_max_shiftLeft_128]
    exact Prod.ext (by change (U128.max ||| y1) = y1; rw [u128_max_or]; exact hhi.symm) (u128_zero_or y2)

private theorem isSignExt128_toNat {x : U256} (hx : IsSignExt128 x) :
    ((x.toNat : Int) = if x.2.toNat < 2 ^ 127 then (x.2.toNat : Int)
      else (2 ^ 256 - 2 ^ 128 + x.2.toNat : Int)) := by
  rw [u256_toNat_eq_limbs]
  rcases hx with ⟨hhi, hlo⟩ | ⟨hhi, hlo⟩
  · rw [hhi, show (0 : U128).toNat = 0 from rfl, Nat.zero_mul, Nat.zero_add]
    simp only [hlo, ↓reduceIte]
  · have hnot : ¬ x.2.toNat < 2 ^ 127 := by omega
    rw [hhi, u128_max_toNat]
    simp only [hnot, ↓reduceIte]
    push_cast
    ring

private theorem wrapI128_of_lt {n : Nat} (hn : n < 2 ^ 128) :
    Blanc.CL.wrapI 128 n = if (n : Int) < 2 ^ 127 then (n : Int) else (n : Int) - 2 ^ 128 := by
  unfold Blanc.CL.wrapI
  have hmod : (n : Int) % (2 ^ 128 : Int) = (n : Int) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg n) (by exact_mod_cast hn)
  rw [hmod, show (128 - 1 : Nat) = 127 from rfl]

private theorem isSignExt128_sub_wrapI {u v c : U256} (hu : IsSignExt128 u)
    (hv : IsSignExt128 v) (hc : IsSignExt128 c) (hsub : c = u - v) :
    Blanc.CL.wrapI 128 v.2.toNat + Blanc.CL.wrapI 128 c.2.toNat = Blanc.CL.wrapI 128 u.2.toNat := by
  have hrem : ∀ x : U256, IsSignExt128 x →
      ∃ k : Int, (x.toNat : Int) = Blanc.CL.wrapI 128 x.2.toNat + k * 2 ^ 256 ∧
        -(2 ^ 127 : Int) ≤ Blanc.CL.wrapI 128 x.2.toNat ∧
        Blanc.CL.wrapI 128 x.2.toNat < 2 ^ 127 := by
    intro x hx
    have hx_lt : x.2.toNat < 2 ^ 128 := @U128.toNat_lt x.2
    have hwrap := wrapI128_of_lt hx_lt
    have hto := isSignExt128_toNat hx
    by_cases h : x.2.toNat < 2 ^ 127
    · have h' : (x.2.toNat : Int) < 2 ^ 127 := by exact_mod_cast h
      simp only [h', ↓reduceIte] at hwrap
      simp only [h, ↓reduceIte] at hto
      refine ⟨0, ?_, by omega, by omega⟩
      rw [hwrap, hto]; omega
    · have h' : ¬ (x.2.toNat : Int) < 2 ^ 127 := by exact_mod_cast h
      simp only [h', ↓reduceIte] at hwrap
      simp only [h, ↓reduceIte] at hto
      refine ⟨1, ?_, by omega, by omega⟩
      rw [hwrap, hto]; omega
  obtain ⟨ku, hu_eq, hu_lo, hu_hi⟩ := hrem u hu
  obtain ⟨kv, hv_eq, hv_lo, hv_hi⟩ := hrem v hv
  obtain ⟨kc, hc_eq, kc_lo, kc_hi⟩ := hrem c hc
  have hn := congrArg U256.toNat hsub
  rw [U256.toNat_sub, Nat.lowBits] at hn
  have hq := Nat.div_add_mod (2 ^ 256 + u.toNat - v.toNat) (2 ^ 256)
  rw [← hn] at hq
  have hlt_u : u.toNat < 2 ^ 256 := @U256.toNat_lt u
  have hlt_v : v.toNat < 2 ^ 256 := @U256.toNat_lt v
  have hint : (2 ^ 256 : Int) * ((2 ^ 256 + u.toNat - v.toNat) / 2 ^ 256 : Nat) + (c.toNat : Int) =
      2 ^ 256 + (u.toNat : Int) - v.toNat := by
    omega
  rw [hu_eq, hv_eq, hc_eq, Int.mul_comm (2 ^ 256 : Int)] at hint
  set q : Int := ((2 ^ 256 + u.toNat - v.toNat) / 2 ^ 256 : Nat) + kc + kv - ku - 1
  have hmul : q * 2 ^ 256 =
      Blanc.CL.wrapI 128 u.2.toNat - (Blanc.CL.wrapI 128 v.2.toNat + Blanc.CL.wrapI 128 c.2.toNat) := by
    dsimp only [q]
    rw [Int.sub_mul, Int.sub_mul, Int.add_mul, Int.add_mul, Int.one_mul]
    omega
  have hq0 : q = 0 := by
    by_contra hne
    rcases Int.lt_or_gt_of_ne hne with hneg | hpos
    · have : q ≤ -1 := by omega
      have : q * 2 ^ 256 ≤ -(2 ^ 256 : Int) := by nlinarith
      omega
    · have : 1 ≤ q := by omega
      have : (2 ^ 256 : Int) ≤ q * 2 ^ 256 := by nlinarith
      omega
  rw [hq0, Int.zero_mul] at hmul
  omega

private theorem u256_shl128_or_mask128 (c0 c1 : U256) :
    ((c0 <<< (Bytes.toU256 [0x80]).toNat) ||| (c1 &&& mask128Word)) = (c0.2, c1.2) := by
  have h128 : (Bytes.toU256 [0x80]).toNat = 128 := by decide
  have hm128 : mask128Word = (0, U128.max) := rfl
  rw [h128, hm128, u256_shiftLeft_128]
  rcases c0 with ⟨c0h, c0l⟩
  rcases c1 with ⟨c1h, c1l⟩
  dsimp only
  change (c0l ||| (c1h &&& 0), 0 ||| (c1l &&& U128.max)) = (c0l, c1l)
  rw [u128_and_comm c1h 0, u128_zero_and, u128_or_zero, u128_and_comm c1l U128.max,
    u128_and_max, u128_zero_or]

private theorem balanceDelta_sub_parts {a b c0 c1 : U256}
    (hc0_eq : c0 = a.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat -
      b.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat)
    (hc0_se : (Bytes.toU256 [0x0f]).signextend c0 = c0)
    (hc1_eq : c1 = (Bytes.toU256 [0x0f]).signextend a - (Bytes.toU256 [0x0f]).signextend b)
    (hc1_se : (Bytes.toU256 [0x0f]).signextend c1 = c1) :
    let callerDelta := (c0 <<< (Bytes.toU256 [0x80]).toNat) ||| (c1 &&& mask128Word)
    ∀ i : Fin 2, V4.balanceDeltaPart b.toNat i + V4.balanceDeltaPart callerDelta.toNat i =
      V4.balanceDeltaPart a.toNat i := by
  intro callerDelta i
  have hcd_eq : callerDelta = (c0.2, c1.2) := u256_shl128_or_mask128 c0 c1
  unfold V4.balanceDeltaPart
  rcases i with ⟨_ | k, hi⟩
  · simp only [Fin.zero_eta, ↓reduceIte, bits_x_128_128]
    rw [hcd_eq]
    dsimp only
    have ha := isSignExt128_sar128 a
    have hb := isSignExt128_sar128 b
    have hc := isSignExt128_of_signextend15 hc0_se
    have hwrap := isSignExt128_sub_wrapI ha.1 hb.1 hc hc0_eq
    rw [ha.2, hb.2] at hwrap
    exact hwrap
  · have hi1 : (⟨Nat.succ k, hi⟩ : Fin 2) = 1 := by
      apply Fin.ext
      dsimp only at hi ⊢
      omega
    rw [hi1]
    simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, bits_x_0_128]
    rw [hcd_eq]
    dsimp only
    have ha := isSignExt128_signextend15 a
    have hb := isSignExt128_signextend15 b
    have hc := isSignExt128_of_signextend15 hc1_se
    have hwrap := isSignExt128_sub_wrapI ha.1 hb.1 hc hc1_eq
    rw [ha.2, hb.2] at hwrap
    exact hwrap

/-! #### `Blanc.CL.Model` projection and preservation -/

/-- The `Blanc.CL.Model.Store V4KeyW` that `V4.Layout` reads out of EVM world `w` for pool `key`. -/
def worldPoolStore (w : World) (key : V4.PoolKey) : Blanc.CL.Model.Store Blanc.CL.Model.V4KeyW where
  view := V4.poolView w key
  positions := fun k =>
    let p : V4.Pos := ⟨key, k.1.owner.toAddress, ⟨k.1.lower, k.2.2.1⟩, ⟨k.1.upper, k.2.2.2.1⟩, k.1.salt.toU256⟩
    ⟨V4.positionLiquidity w p, V4.positionLast w p 0, V4.positionLast w p 1⟩

theorem worldPoolStore_eq_of_storage_eq {w₁ w₂ : World} (key : V4.PoolKey)
    (hst : (w₁.state.get manager).storage = (w₂.state.get manager).storage) :
    worldPoolStore w₁ key = worldPoolStore w₂ key := by
  unfold worldPoolStore V4.poolView V4.sqrtPrice V4.tick V4.protocolFee V4.lpFee V4.slot0
    V4.feeGrowthGlobal V4.liquidity V4.tickInfo V4.bitmapWord V4.positionLiquidity V4.positionLast
    Blanc.Chain.sload
  simp only [hst]

theorem worldPoolStore_preserves_refines_and_claims {w₁ w₂ : World} (key : V4.PoolKey)
    (hst : (w₁.state.get manager).storage = (w₂.state.get manager).storage)
    {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    (hinv : Blanc.CL.Model.Inv s) (href : Blanc.CL.Model.Refines (worldPoolStore w₁ key) s)
    (i : Fin 2) (keys : List Blanc.CL.Model.V4KeyW) (hnodup : keys.Nodup) :
    Blanc.CL.Model.Refines (worldPoolStore w₂ key) s ∧
      0 ≤ s.potential i ∧
      (((keys.map ((worldPoolStore w₂ key).claim i)).sum : Nat) : ℚ) ≤ s.potential i := by
  have heq := worldPoolStore_eq_of_storage_eq key hst
  rw [heq] at href
  exact ⟨href, Blanc.CL.Model.model_export.nonneg s i hinv,
    Blanc.CL.Model.model_export.bridge (worldPoolStore w₂ key) s i keys hinv href hnodup⟩

/-! ### Part B: Internal callee `RunP` specifications -/

/-- `c160` (`toInt128(int256)`): enforces `(0x0f).signextend x = x` (reverting otherwise),
leaving `mem` and `w0` unchanged and returning `x :: rest`. -/
theorem c160_toInt128_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {x retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3785_c160 o)
    (hst : s.stack = x :: retAddr :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      s'.stack = x :: rest ∧
        s'.memory.ByteEq mem ∧
        s'.world = w0 ∧
        (Bytes.toU256 [0x0f]).signextend x = x) o := by
  dsimp only [t_3785_c160] at hs
  step_hook_all
  norm_stack_runp hst
  apply runp_branch hs hst hm hw
  · intro s hzero hs hst hm hw
    dsimp only [t_3792_c160] at hs
    apply runp_ret hs hst hm hw
    intro sf hstf hmf hwf
    have hse : (Bytes.toU256 [0x0f]).signextend x = x :=
      u256_sub_eq_zero_iff_eq.mp hzero
    rw [hse] at hstf
    exact ⟨hstf, hmf, hwf, hse⟩
  · intro s _ hs hst hm hw
    dsimp only [t_30c8_c160] at hs
    step_hook_all
    exact runp_last_revert_ret hs

/-- `c174` (`sub(BalanceDelta, BalanceDelta)`): subtracts high and low `int128` legs via `c160`,
preserving `mem` and `w0` and guaranteeing exact 128-bit leg addition `b + callerDelta = a`. -/
theorem c174_balanceDelta_sub_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {a b retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_45bf_c174 o)
    (hst : s.stack = a :: b :: retAddr :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      ∃ callerDelta : U256,
        s'.stack = callerDelta :: rest ∧
        s'.memory.ByteEq mem ∧
        s'.world = w0 ∧
        (∀ i : Fin 2, V4.balanceDeltaPart b.toNat i + V4.balanceDeltaPart callerDelta.toNat i =
          V4.balanceDeltaPart a.toNat i)) o := by
  dsimp only [t_45bf_c174] at hs
  step_hook_all
  norm_stack_runp hst
  have hcert160 : cert.prog[160]? = some t_3785_c160 := rfl
  apply runp_callNext_ret hs hst hm hw
  · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
    rw [hcert160] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact c160_toInt128_spec hs₁ hst₁ hm₁ hw₁
  · intro s₁ s₂ _ _ _ ⟨hst, hm, hw, hc0_se⟩ hs
    dsimp only [t_45d4_c174] at hs
    step_hook_all
    norm_stack_runp hst
    apply runp_callNext_ret hs hst hm hw
    · intro s₃ g o_k hg hst₃ hm₃ hw₃ hs₃
      rw [hcert160] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c160_toInt128_spec hs₃ hst₃ hm₃ hw₃
    · intro s₃ s₄ _ _ _ ⟨hst, hm, hw, hc1_se⟩ hs
      dsimp only [t_45e2_c174] at hs
      step_hook_all
      norm_stack_runp hst
      apply runp_ret hs hst hm hw
      intro sf hstf hmf hwf
      have hpart := balanceDelta_sub_parts rfl hc0_se rfl hc1_se
      have hm128_bytes : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask128Word := rfl
      rw [u256_and_eq, hm128_bytes, u256_and_comm mask128Word] at hstf
      exact ⟨_, hstf, hmf, hwf, hpart⟩

/-- `c44` (`copyCalldataBytesAndPad`): ABI-encodes `(bytes)` at `dPtr`, writing only at `≥ dPtr`
and preserving `world`, returning `endPtr` in `[dPtr + 0x20, dPtr + 0x40 + len]`. -/
theorem c44_calldatacopy_abi_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {off len dPtr retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_306c_c44 o)
    (hst : s.stack = off :: len :: dPtr :: retAddr :: rest) (hm : s.memory.ByteEq mem)
    (hw : s.world = w0) (hd_lt : dPtr.toNat + 0x40 + len.toNat < 2 ^ 64) :
    ReturnsPred (fun s' =>
      ∃ endPtr : U256,
        s'.stack = endPtr :: rest ∧
        dPtr.toNat + 0x20 ≤ endPtr.toNat ∧
        endPtr.toNat ≤ dPtr.toNat + 0x40 + len.toNat ∧
        (∀ j, j < dPtr.toNat → s'.memory.byteAt j = mem.byteAt j) ∧
        s'.world = w0) o := by
  dsimp only [t_306c_c44] at hs
  step_hook_all
  norm_stack_runp hst
  apply runp_ret hs hst hm hw
  intro sf hstf hmf hwf
  have h1f : Bytes.toU256 [0x1f] = Nat.toU256 0x1f := by decide
  have h20 : Bytes.toU256 [0x20] = Nat.toU256 0x20 := by decide
  have halign : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] = Nat.toU256 (2 ^ 256 - 32) := by
    decide
  have hpow : (2 : Nat) ^ 64 < 2 ^ 256 := by decide
  have hr : ((len + Nat.toU256 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat ≤ len.toNat + 0x1f :=
    toNat_round32_local (by omega)
  have hlt_add1 : ((len + Nat.toU256 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat + dPtr.toNat < 2 ^ 256 := by
    omega
  have hend :
      ((((len + Nat.toU256 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)) + dPtr) + Nat.toU256 0x20).toNat =
        ((len + Nat.toU256 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat + dPtr.toNat + 0x20 := by
    have h1 : (((len + Nat.toU256 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)) + dPtr).toNat =
        ((len + Nat.toU256 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)).toNat + dPtr.toNat := by
      rw [U256.toNat_add, Nat.lowBits_eq_of_lt hlt_add1]
    rw [U256.toNat_add_toU256_of_lt (by rw [h1]; omega), h1]
  have hd20 : (dPtr + Bytes.toU256 [0x20]).toNat = dPtr.toNat + 0x20 := by
    rw [h20, U256.toNat_add_toU256_of_lt (by omega)]
  have hd20len : ((dPtr + len) + Bytes.toU256 [0x20]).toNat = dPtr.toNat + len.toNat + 0x20 := by
    have hdl : (dPtr + len).toNat = dPtr.toNat + len.toNat := by
      rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
    rw [h20, U256.toNat_add_toU256_of_lt (by rw [hdl]; omega), hdl]
  rw [h1f, h20, halign, u256_and_eq] at hstf
  refine ⟨_, hstf, ?_, ?_, fun j hj => ?_, hwf⟩
  · rw [hend]; omega
  · rw [hend]; omega
  · rw [hmf j]
    exact (Memory.byteAt_write_of_lt (by rw [hd20len]; omega)).trans
      ((Memory.byteAt_write_of_lt (by rw [hd20]; omega)).trans
        (Memory.byteAt_write_of_lt hj))

/-- `c206`: encodes `totalDelta`, `feesAccrued`, offset `offset` (`0x1a0`), and `hookData`
into `[dst + 0x140, endPtr)`, leaving `j < dst` and `world` unchanged. -/
theorem c206_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {totalDelta feesAccrued dst offset hdLen hdOff retAddr : U256} {rest : List U256}
    {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3841_c206 o)
    (hst : s.stack = totalDelta :: feesAccrued :: dst :: offset :: hdLen :: hdOff :: retAddr :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = w0)
    (hoff : offset = Bytes.toU256 [0x01, 0xa0])
    (hd_lt : dst.toNat + 0x1e0 + hdLen.toNat < 2 ^ 64) :
    ReturnsPred (fun s' =>
      ∃ endPtr : U256,
        s'.stack = endPtr :: rest ∧
        dst.toNat + 0x1c0 ≤ endPtr.toNat ∧
        endPtr.toNat ≤ dst.toNat + 0x1e0 + hdLen.toNat ∧
        (∀ j, j < dst.toNat → s'.memory.byteAt j = mem.byteAt j) ∧
        s'.world = w0) o := by
  dsimp only [t_3841_c206] at hs
  step_hook_all
  norm_stack_runp hst
  have hpow : (2 : Nat) ^ 64 < 2 ^ 256 := by decide
  have h140 : (Bytes.toU256 [0x01, 0x40]).toNat = 0x140 := by decide
  have h160 : (Bytes.toU256 [0x01, 0x60]).toNat = 0x160 := by decide
  have h180 : (Bytes.toU256 [0x01, 0x80]).toNat = 0x180 := by decide
  have h1a0 : (Bytes.toU256 [0x01, 0xa0]).toNat = 0x1a0 := by decide
  have hadd1a0 : (dst + offset).toNat = dst.toNat + 0x1a0 := by
    rw [hoff, U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h1a0]; omega), h1a0]
  apply runp_jump hs hst hm hw
  intro s g hg hs hst hm hw
  have hcert44 : cert.prog[44]? = some t_306c_c44 := rfl
  rw [hcert44] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  have hm_refl : s.memory.ByteEq s.memory := Memory.ByteEq.refl _
  have h44 := c44_calldatacopy_abi_spec hs hst hm_refl hw (by rw [hadd1a0]; omega)
  exact h44.imp fun sf ⟨endPtr, hstf, hlo, hhi, hmem, hwf⟩ => by
    have hm_pre : ∀ j, j < dst.toNat → s.memory.byteAt j = mem.byteAt j := by
      intro j hj
      have hle1 : (dst + Bytes.toU256 [0x01, 0x80]).toNat = dst.toNat + 0x180 := by
        rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h180]; omega), h180]
      have hle2 : (dst + Bytes.toU256 [0x01, 0x60]).toNat = dst.toNat + 0x160 := by
        rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h160]; omega), h160]
      have hle3 : (dst + Bytes.toU256 [0x01, 0x40]).toNat = dst.toNat + 0x140 := by
        rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h140]; omega), h140]
      rw [hm j]
      exact (Memory.byteAt_write_of_lt (by rw [hle1]; omega)).trans
        ((Memory.byteAt_write_of_lt (by rw [hle2]; omega)).trans
          (Memory.byteAt_write_of_lt (by rw [hle3]; omega)))
    exact ⟨endPtr, hstf, by rw [hadd1a0] at hlo; omega, by rw [hadd1a0] at hhi; omega,
      fun j hj => (hmem j (by rw [hadd1a0]; omega)).trans (hm_pre j hj), hwf⟩

/-- `c204`: encodes `params` at `[dst + 0xc0, dst + 0x140)` and calls `c206`, returning `endPtr`
and preserving `world` and bytes `j < dst`. -/
theorem c204_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {paramsPtr totalDelta feesAccrued dst hdLen hdOff ret198 : U256} {rest : List U256}
    {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3812_c204 o)
    (hst : s.stack = paramsPtr :: Bytes.toU256 [0x38, 0x41] :: totalDelta :: feesAccrued ::
      dst :: Bytes.toU256 [0x01, 0xa0] :: hdLen :: hdOff :: Bytes.toU256 [0x36, 0x4f] ::
      ret198 :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = w0)
    (hd_lt : dst.toNat + 0x1e0 + hdLen.toNat < 2 ^ 64) :
    ReturnsPred (fun s' =>
      ∃ endPtr : U256,
        s'.stack = endPtr :: rest ∧
        dst.toNat + 0x1c0 ≤ endPtr.toNat ∧
        endPtr.toNat ≤ dst.toNat + 0x1e0 + hdLen.toNat ∧
        (∀ j, j < dst.toNat → s'.memory.byteAt j = mem.byteAt j) ∧
        s'.world = w0) o := by
  dsimp only [t_3812_c204] at hs
  step_hook_all
  have hcert206 : cert.prog[206]? = some t_3841_c206 := rfl
  apply runp_callNext_ret hs hst hm hw
  · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
    rw [hcert206] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    have hm₁_refl : s₁.memory.ByteEq s₁.memory := Memory.ByteEq.refl _
    have h206 := c206_spec hs₁ hst₁ hm₁_refl hw₁ rfl hd_lt
    exact h206.imp (Q := fun sf =>
      ∃ endPtr : U256,
        sf.stack = endPtr :: ret198 :: rest ∧
        dst.toNat + 0x1c0 ≤ endPtr.toNat ∧
        endPtr.toNat ≤ dst.toNat + 0x1e0 + hdLen.toNat ∧
        (∀ j, j < dst.toNat → sf.memory.byteAt j = mem.byteAt j) ∧
        sf.world = w0) fun sf ⟨endPtr, hstf, hlo, hhi, hmem, hwf⟩ => by
      have hpow : (2 : Nat) ^ 64 < 2 ^ 256 := by decide
      have hc0 : (Bytes.toU256 [0xc0]).toNat = 0xc0 := by decide
      have he0 : (Bytes.toU256 [0xe0]).toNat = 0xe0 := by decide
      have h100 : (Bytes.toU256 [0x01, 0x00]).toNat = 0x100 := by decide
      have h120 : (Bytes.toU256 [0x01, 0x20]).toNat = 0x120 := by decide
      have hle1 : (dst + Bytes.toU256 [0x01, 0x20]).toNat = dst.toNat + 0x120 := by
        rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h120]; omega), h120]
      have hle2 : (dst + Bytes.toU256 [0x01, 0x00]).toNat = dst.toNat + 0x100 := by
        rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h100]; omega), h100]
      have hle3 : (dst + Bytes.toU256 [0xe0]).toNat = dst.toNat + 0xe0 := by
        rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [he0]; omega), he0]
      have hle4 : (dst + Bytes.toU256 [0xc0]).toNat = dst.toNat + 0xc0 := by
        rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [hc0]; omega), hc0]
      refine ⟨endPtr, hstf, hlo, hhi, fun j hj => ?_, hwf⟩
      rw [hmem j hj, hm₁ j]
      exact (Memory.byteAt_write_of_lt (by rw [hle1]; omega)).trans
        ((Memory.byteAt_write_of_lt (by rw [hle2]; omega)).trans
          ((Memory.byteAt_write_of_lt (by rw [hle3]; omega)).trans
            (Memory.byteAt_write_of_lt (by rw [hle4]; omega))))
  · intro s₁ s₂ _ _ _ ⟨endPtr, hst, hlo, hhi, hmem, hw⟩ hs
    have hm : s₂.memory.ByteEq s₂.memory := Memory.ByteEq.refl _
    dsimp only [t_364f_c204] at hs
    step_hook_all
    norm_stack_runp hst
    apply runp_ret hs hst hm hw
    intro sf hstf hmf hwf
    exact ⟨endPtr, hstf, hlo, hhi, fun j hj => (hmf j).trans (hmem j hj), hwf⟩

/-- `c198` (`encodeAfterAddLiquidity`): encodes full `afterAddLiquidity(...)` ABI payload at
`dst`, leaving `j < dst` (hence selector at `dst - 4` and `keyPtr`/`paramsPtr` `< dst`) and
`world` untouched, returning `endPtr` in `[dst + 0x1c0, dst + 0x1e0 + hdLen]`. -/
theorem c198_encode_afterAdd_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {dst caller keyPtr paramsPtr totalDelta feesAccrued hdOff hdLen retAddr : U256}
    {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3793_c198 o)
    (hst : s.stack = dst :: caller :: keyPtr :: paramsPtr :: totalDelta :: feesAccrued ::
      hdOff :: hdLen :: retAddr :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = w0)
    (hd_lt : dst.toNat + 0x1e0 + hdLen.toNat < 2 ^ 64) :
    ReturnsPred (fun s' =>
      ∃ endPtr : U256,
        s'.stack = endPtr :: rest ∧
        dst.toNat + 0x1c0 ≤ endPtr.toNat ∧
        endPtr.toNat ≤ dst.toNat + 0x1e0 + hdLen.toNat ∧
        (∀ j, j < dst.toNat → s'.memory.byteAt j = mem.byteAt j) ∧
        s'.world = w0) o := by
  dsimp only [t_3793_c198] at hs
  step_hook_all
  norm_stack_runp hst
  have hpow : (2 : Nat) ^ 64 < 2 ^ 256 := by decide
  have h20 : (Bytes.toU256 [0x20]).toNat = 0x20 := by decide
  have h40 : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
  have h60 : (Bytes.toU256 [0x60]).toNat = 0x60 := by decide
  have h80 : (Bytes.toU256 [0x80]).toNat = 0x80 := by decide
  have hdst20 : (dst + Bytes.toU256 [0x20]).toNat = dst.toNat + 0x20 := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h20]; omega), h20]
  have hdst40 : ((dst + Bytes.toU256 [0x20]) + Bytes.toU256 [0x20]).toNat = dst.toNat + 0x40 := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [hdst20, h20]; omega), hdst20, h20]
  have hdst60 : ((dst + Bytes.toU256 [0x20]) + Bytes.toU256 [0x40]).toNat = dst.toNat + 0x60 := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [hdst20, h40]; omega), hdst20, h40]
  have hdst80 : ((dst + Bytes.toU256 [0x20]) + Bytes.toU256 [0x60]).toNat = dst.toNat + 0x80 := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [hdst20, h60]; omega), hdst20, h60]
  have hdstA0 : ((dst + Bytes.toU256 [0x20]) + Bytes.toU256 [0x80]).toNat = dst.toNat + 0xa0 := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [hdst20, h80]; omega), hdst20, h80]
  apply runp_jump hs hst hm hw
  intro s g hg hs hst hm hw
  have hcert204 : cert.prog[204]? = some t_3812_c204 := rfl
  rw [hcert204] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  have hm_pre : ∀ j, j < dst.toNat → s.memory.byteAt j = mem.byteAt j := by
    intro j hj
    rw [hm j]
    exact (Memory.byteAt_write_of_lt (by rw [hdstA0]; omega)).trans
      ((Memory.byteAt_write_of_lt (by rw [hdst80]; omega)).trans
        ((Memory.byteAt_write_of_lt (by rw [hdst60]; omega)).trans
          ((Memory.byteAt_write_of_lt (by rw [hdst40]; omega)).trans
            ((Memory.byteAt_write_of_lt (by rw [hdst20]; omega)).trans
              (Memory.byteAt_write_of_lt hj)))))
  have hm_refl : s.memory.ByteEq s.memory := Memory.ByteEq.refl _
  have h204 := c204_spec hs hst hm_refl hw hd_lt
  exact h204.imp fun sf ⟨endPtr, hstf, hlo, hhi, hmem, hwf⟩ =>
    ⟨endPtr, hstf, hlo, hhi, fun j hj => (hmem j hj).trans (hm_pre j hj), hwf⟩

/-- `c138` (`allocDynamic`) tracking the updated free memory pointer `mem[0x40]`. -/
theorem c138_world_fmp_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {ptr sz retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2e2e_c138 o)
    (hst : s.stack = ptr :: sz :: retAddr :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      let newFmp := (ptr + ((sz + Bytes.toU256 [0x1f]) &&&
        Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]))
      s'.stack = rest ∧
        (∀ j, (j < 0x40 ∨ 0x60 ≤ j) → s'.memory.byteAt j = mem.byteAt j) ∧
        s'.memory.wordAt 0x40 = newFmp ∧
        ptr.toNat ≤ newFmp.toNat ∧
        newFmp.toNat ≤ 0xffffffffffffffff ∧
        s'.world = w0) o := by
  dsimp only [t_2e2e_c138] at hs
  step_hook_all
  apply runp_branch hs hst hm hw
  · intro s hzero hs hst hm hw
    dsimp only [t_2e6b_c138] at hs
    step_hook_all
    apply runp_ret hs hst hm hw
    intro sf hstf hmf hwf
    have h40 : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
    rw [u256_or_eq, u256_and_eq] at hzero
    rw [u256_and_eq] at hmf
    set newFmp := (ptr + ((sz + Bytes.toU256 [0x1f]) &&&
        Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]))
    have hm40 : sf.memory.wordAt 0x40 = newFmp := by
      have hag : sf.memory.AgreeOn 0x40 (0x40 + 32) (mem.write 0x40 newFmp.toBytes) := by
        intro j _ _
        rw [hmf j, h40]
      exact (Memory.wordAt_eq_of_agreeOn hag).trans (Memory.wordAt_write_self mem 0x40 newFmp)
    have hlt_zero : ∀ a b : U256, (a ||| b) = 0 → a = 0 ∧ b = 0 := by
      intro a b hor
      rcases a with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
      rcases b with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
      have u64_or : ∀ x y : UInt64, (x ||| y) = 0 → x = 0 ∧ y = 0 := by
        intro x y h
        have hn := congrArg UInt64.toNat h
        rw [UInt64.toNat_or, show (0 : UInt64).toNat = 0 from rfl] at hn
        have hb1 : x.toNat = 0 := Nat.eq_of_testBit_eq fun i => by
          have hi := congrArg (fun n => Nat.testBit n i) hn
          rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
          rw [Nat.zero_testBit]
          exact hi.1
        have hb2 : y.toNat = 0 := Nat.eq_of_testBit_eq fun i => by
          have hi := congrArg (fun n => Nat.testBit n i) hn
          rw [Nat.testBit_or, Nat.zero_testBit, Bool.or_eq_false_iff] at hi
          rw [Nat.zero_testBit]
          exact hi.2
        exact ⟨UInt64.toNat_inj.mp hb1, UInt64.toNat_inj.mp hb2⟩
      obtain ⟨h1a, h1b⟩ := u64_or _ _ (congrArg (fun u : U256 => u.1.1) hor)
      obtain ⟨h2a, h2b⟩ := u64_or _ _ (congrArg (fun u : U256 => u.1.2) hor)
      obtain ⟨h3a, h3b⟩ := u64_or _ _ (congrArg (fun u : U256 => u.2.1) hor)
      obtain ⟨h4a, h4b⟩ := u64_or _ _ (congrArg (fun u : U256 => u.2.2) hor)
      exact ⟨Prod.ext (Prod.ext h1a h2a) (Prod.ext h3a h4a),
             Prod.ext (Prod.ext h1b h2b) (Prod.ext h3b h4b)⟩
    obtain ⟨hgt, hlt⟩ := hlt_zero _ _ hzero
    have hnot_lt : ptr.toNat ≤ newFmp.toNat := by
      rw [U256.ltCheck_eq_zero_iff, U256.lt_iff_toNat_lt_toNat] at hlt
      omega
    have hnot_gt : newFmp.toNat ≤ 0xffffffffffffffff := by
      rw [U256.gtCheck_eq_zero_iff, U256.lt_iff_toNat_lt_toNat,
        show (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]).toNat =
          0xffffffffffffffff by decide] at hgt
      omega
    refine ⟨hstf, fun j hj => ?_, hm40, hnot_lt, hnot_gt, hwf⟩
    rw [hmf j, h40]
    rcases hj with hj | hj
    · exact Memory.byteAt_write_of_lt hj
    · exact Memory.byteAt_write_of_ge (by change 0x40 + 32 ≤ j; omega)
  · intro s _ hs hst hm hw
    dsimp only [t_1eb1_c138] at hs
    step_hook_all
    exact runp_last_revert_ret hs

/-- `c62`: requires `cond = 0` (reverting with `InvalidHookResponse` otherwise), returning `rv :: rest`. -/
theorem c62_check_selector_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {a b cond ret rv : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3f87_c62 o)
    (hst : s.stack = a :: b :: cond :: ret :: rv :: rest) (hm : s.memory.ByteEq mem)
    (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      s'.stack = rv :: rest ∧ s'.memory.ByteEq mem ∧ s'.world = w0 ∧ cond = 0) o := by
  dsimp only [t_3f87_c62] at hs
  step_hook_all
  apply runp_branch hs hst hm hw
  · intro s hzero hs hst hm hw
    dsimp only [t_3f8e_c62] at hs
    apply runp_ret hs hst hm hw
    intro sf hstf hmf hwf
    exact ⟨hstf, hmf, hwf, hzero⟩
  · intro s _ hs hst hm hw
    dsimp only [t_3d05_c62] at hs
    step_hook_all
    exact runp_last_revert_ret hs

/-- `c52`: discards `resPtr`, returns `0 :: rest` leaving `mem` and `w0` unchanged. -/
theorem c52_zero_delta_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {resPtr retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3a8d_c52 o)
    (hst : s.stack = resPtr :: retAddr :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      s'.stack = (0 : U256) :: rest ∧ s'.memory.ByteEq mem ∧ s'.world = w0) o := by
  dsimp only [t_3a8d_c52] at hs
  step_hook_all
  exact runp_ret hs hst hm hw (fun _ hstf hmf hwf => ⟨hstf, hmf, hwf⟩)

private theorem list_sliceD_length (xs : List UInt8) (m n : Nat) (d : UInt8) :
    (xs.sliceD m n d).length = n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [List.sliceD_succ, List.length_cons, ih]

private theorem list_sliceD_getElem?_of_lt (xs : List UInt8) (m n k : Nat) (d : UInt8)
    (hk : k < n) : (xs.sliceD m n d)[k]? = some (xs.getD (m + k) d) := by
  induction n generalizing m k with
  | zero => omega
  | succ n ih =>
    rw [List.sliceD_succ]
    cases k with
    | zero => simp only [Nat.add_zero, List.getElem?_cons_zero]
    | succ k =>
      simp only [List.getElem?_cons_succ]
      rw [ih (m + 1) k (by omega), show m + 1 + k = m + (k + 1) by omega]

private theorem list_sliceD_zero_length (xs : List UInt8) (d : UInt8) :
    xs.sliceD 0 xs.length d = xs := by
  apply List.ext_getElem?
  intro k
  by_cases hk : k < xs.length
  · rw [list_sliceD_getElem?_of_lt _ _ _ _ _ hk, Nat.zero_add]
    simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD_some]
  · rw [List.getElem?_eq_none (by rw [list_sliceD_length]; omega),
      List.getElem?_eq_none (by omega)]

private theorem c139_copyReturn_spec {T : Frame.Run.Node} {ctx : CallContext} {s_ok : Frame.State}
    {target dataPtr retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    {c : Frame.Run.Call} {out : Bytes} {gasLeft : Nat} {sg : StateGasMeter} {w' : World}
    {sub : Substate} {trail : Trail}
    (hdata : 0x60 ≤ dataPtr.toNat ∧ dataPtr.toNat + 0x20 + (mem.wordAt dataPtr.toNat).toNat ≤
      (mem.wordAt 0x40).toNat)
    (hdata_len32 : 0x20 ≤ (mem.wordAt dataPtr.toNat).toNat)
    (hfmp : 0x60 ≤ (mem.wordAt 0x40).toNat ∧ (mem.wordAt 0x40).toNat < 2 ^ 63)
    (hout_lt : out.length < 2 ^ 63)
    (hc : c ∈ Frame.Run.calls T.run) (hctx : c.site.node.start.context = ctx)
    (hk : c.child.message.kind = .call)
    (hist : c.child.message.context.isStatic = ctx.isStatic)
    (hcal : c.child.message.context.caller = ctx.recipient)
    (hrec : c.child.message.context.recipient = target.toAddress)
    (hval : c.child.message.context.value = 0)
    (hcd : c.child.message.context.calldata =
      (mem.read (dataPtr + Bytes.toU256 [0x20]).toNat (mem.wordAt dataPtr.toNat).toNat).1)
    (hew : c.child.enteredWorld = w0)
    (hres : c.result = .ok (.success out gasLeft sg w' sub trail))
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s_ok t_3f3d_c139 o)
    (hst : s_ok.stack = dataPtr :: target :: retAddr :: (dataPtr + Bytes.toU256 [0x20]) :: rest)
    (hm : s_ok.memory.ByteEq mem) (hw : s_ok.world = w') (hrd : s_ok.machine.returnData = out) :
    ReturnsPred (fun s' =>
      ∃ c ∈ Frame.Run.calls T.run,
        c.site.node.start.context = ctx ∧
        c.child.message.kind = .call ∧
        c.child.message.context.isStatic = ctx.isStatic ∧
        c.child.message.context.caller = ctx.recipient ∧
        c.child.message.context.recipient = target.toAddress ∧
        c.child.message.context.value = 0 ∧
        c.child.message.context.calldata =
          (mem.read (dataPtr.toNat + 0x20) (mem.wordAt dataPtr.toNat).toNat).1 ∧
        c.child.enteredWorld = w0 ∧
        ∃ out gasLeft sg w' sub trail,
          c.result = .ok (.success out gasLeft sg w' sub trail) ∧
          0x20 ≤ out.length ∧
          (Bytes.toU256 (out.sliceD 0 32 0) &&& selMaskWord) =
            (mem.wordAt (dataPtr.toNat + 0x20) &&& selMaskWord) ∧
          let resPtr := mem.wordAt 0x40
          s'.stack = resPtr :: rest ∧
          s'.world = w' ∧
          (∀ j, 0x60 ≤ j → j < resPtr.toNat → s'.memory.byteAt j = mem.byteAt j) ∧
          0x60 ≤ (s'.memory.wordAt 0x40).toNat ∧
          (s'.memory.wordAt 0x40).toNat < 2 ^ 65 ∧
          s'.memory.wordAt resPtr.toNat = out.length.toU256 ∧
          (0x40 ≤ out.length →
            s'.memory.wordAt (resPtr.toNat + 0x40) = Bytes.toU256 (out.sliceD 0x20 32 0))) o := by
  have hpow : (2 : Nat) ^ 64 < 2 ^ 256 := by decide
  have hpow2 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  have h20 : Bytes.toU256 [0x20] = Nat.toU256 0x20 := by decide
  have h40_n : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
  have h3f_n : (Bytes.toU256 [0x3f]).toNat = 0x3f := by decide
  have hout_nat : out.length.toU256.toNat = out.length :=
    U256.toNat_toU256_of_lt (by omega)
  dsimp only [t_3f3d_c139] at hs
  step_hook_rd_all
  set resPtr := mem.wordAt 0x40
  set fmpNew : U256 := resPtr + ((out.length.toU256 + Bytes.toU256 [0x3f]) &&&
      Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xe0])
  have hres20 : (resPtr + Bytes.toU256 [0x20]).toNat = resPtr.toNat + 0x20 := by
    rw [h20, U256.toNat_add_toU256_of_lt (by omega)]
  have hdata20 : (dataPtr + Bytes.toU256 [0x20]).toNat = dataPtr.toNat + 0x20 := by
    rw [h20, U256.toNat_add_toU256_of_lt (by omega)]
  have h0_n : (Bytes.toU256 []).toNat = 0 := by decide
  rw [h40_n, h0_n, u256_and_eq, hres20] at hst hm
  have hres20_eq : ((mem.write 0x40 fmpNew.toBytes).wordAt 0x40) = fmpNew :=
    Memory.wordAt_write_self mem 0x40 fmpNew
  have hmem_s_ok : s.memory.ByteEq
      (((mem.write 0x40 fmpNew.toBytes).write resPtr.toNat out.length.toU256.toBytes).write
        (resPtr.toNat + 0x20) (out.sliceD 0 out.length.toU256.toNat 0)) := hm
  have hcd_mem : c.child.message.context.calldata =
      (mem.read (dataPtr.toNat + 0x20) (mem.wordAt dataPtr.toNat).toNat).1 := by
    rw [hcd, hdata20]
  have hmem_res_len :
      ((((mem.write 0x40 fmpNew.toBytes).write resPtr.toNat out.length.toU256.toBytes).write
        (resPtr.toNat + 0x20) (out.sliceD 0 out.length.toU256.toNat 0)).wordAt resPtr.toNat) =
          out.length.toU256 := by
    have hdisj : resPtr.toNat + 32 ≤ resPtr.toNat + 0x20 := by omega
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr hdisj), Memory.wordAt_write_self]
  have hfmpNew_bounds : resPtr.toNat ≤ fmpNew.toNat ∧ fmpNew.toNat < 2 ^ 65 := by
    have hr : ((out.length.toU256 + Bytes.toU256 [0x3f]) &&& alignMaskWord).toNat ≤
        out.length.toU256.toNat + (Bytes.toU256 [0x3f]).toNat :=
      toNat_add_and_le (by rw [hout_nat, h3f_n]; omega)
    have hadd : fmpNew.toNat =
        resPtr.toNat + ((out.length.toU256 + Bytes.toU256 [0x3f]) &&& alignMaskWord).toNat := by
      change (resPtr + ((out.length.toU256 + Bytes.toU256 [0x3f]) &&& alignMaskWord)).toNat = _
      rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [hout_nat, h3f_n] at hr; omega)]
    rw [hadd]
    rw [hout_nat, h3f_n] at hr
    exact ⟨by omega, by omega⟩
  have hm_final_ag : ∀ s_f : Frame.State, s_f.memory.ByteEq
      (((mem.write 0x40 fmpNew.toBytes).write resPtr.toNat out.length.toU256.toBytes).write
        (resPtr.toNat + 0x20) (out.sliceD 0 out.length.toU256.toNat 0)) →
      (∀ j, 0x60 ≤ j → j < resPtr.toNat → s_f.memory.byteAt j = mem.byteAt j) ∧
      0x60 ≤ (s_f.memory.wordAt 0x40).toNat ∧ (s_f.memory.wordAt 0x40).toNat < 2 ^ 65 ∧
      s_f.memory.wordAt resPtr.toNat = out.length.toU256 ∧
      s_f.memory.wordAt (dataPtr.toNat + 0x20) = mem.wordAt (dataPtr.toNat + 0x20) ∧
      (0x20 ≤ out.length →
        s_f.memory.wordAt (resPtr.toNat + 0x20) = Bytes.toU256 (out.sliceD 0 32 0)) ∧
      (0x40 ≤ out.length →
        s_f.memory.wordAt (resPtr.toNat + 0x40) = Bytes.toU256 (out.sliceD 0x20 32 0)) := by
    intro s_f hsf_eq
    have hlt_ag : ∀ j, 0x60 ≤ j → j < resPtr.toNat → s_f.memory.byteAt j = mem.byteAt j := by
      intro j hjlo hjhi
      rw [hsf_eq j]
      exact (Memory.byteAt_write_of_lt (by omega)).trans
        ((Memory.byteAt_write_of_lt hjhi).trans
          (Memory.byteAt_write_of_ge (by change 0x40 + 32 ≤ j; omega)))
    have h40_m3 : s_f.memory.wordAt 0x40 = fmpNew := by
      rw [Memory.wordAt_eq_of_byteEq hsf_eq]
      have hdisj3 : 0x40 + 32 ≤ resPtr.toNat + 0x20 := by omega
      have hdisj2 : 0x40 + 32 ≤ resPtr.toNat := by omega
      rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr hdisj3),
        Memory.wordAt_write_disjoint _ _ _ _ (Or.inr hdisj2), hres20_eq]
    have hres_m3 : s_f.memory.wordAt resPtr.toNat = out.length.toU256 := by
      rw [Memory.wordAt_eq_of_byteEq hsf_eq]
      exact hmem_res_len
    have hdat_m3 : s_f.memory.wordAt (dataPtr.toNat + 0x20) = mem.wordAt (dataPtr.toNat + 0x20) := by
      rw [Memory.wordAt_eq_of_byteEq hsf_eq]
      have hdisj3 : dataPtr.toNat + 0x20 + 32 ≤ resPtr.toNat + 0x20 := by omega
      have hdisj2 : dataPtr.toNat + 0x20 + 32 ≤ resPtr.toNat := by omega
      have hdisj1 : 0x40 + 32 ≤ dataPtr.toNat + 0x20 := by omega
      rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inr hdisj3),
        Memory.wordAt_write_disjoint _ _ _ _ (Or.inr hdisj2),
        Memory.wordAt_write_disjoint _ _ _ _ (Or.inl hdisj1)]
    have hslice_eq : out.sliceD 0 out.length.toU256.toNat 0 = out := by
      rw [hout_nat]
      exact list_sliceD_zero_length out 0
    have hw_20 : 0x20 ≤ out.length →
        s_f.memory.wordAt (resPtr.toNat + 0x20) = Bytes.toU256 (out.sliceD 0 32 0) := by
      intro hlen
      rw [Memory.wordAt_eq_of_byteEq hsf_eq, hslice_eq]
      unfold Memory.wordAt
      congr 1
      rw [Memory.read_eq_map]
      apply List.ext_getElem?
      intro k
      by_cases hk : k < 32
      · have hk_out : k < out.length := by omega
        have hin := Memory.byteAt_write_in
          (m := (mem.write 0x40 fmpNew.toBytes).write resPtr.toNat out.length.toU256.toBytes)
          (index := resPtr.toNat + 0x20) (bs := out) (j := resPtr.toNat + 0x20 + k)
          (by omega) (by omega)
        rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, hin,
          show resPtr.toNat + 0x20 + k - (resPtr.toNat + 0x20) = k by omega,
          list_sliceD_getElem?_of_lt _ _ _ _ _ hk, Nat.zero_add]
      · rw [List.getElem?_map, List.getElem?_eq_none (by rw [List.length_range]; omega),
          Option.map_none, List.getElem?_eq_none (by rw [list_sliceD_length]; omega)]
    have hw_40 : 0x40 ≤ out.length →
        s_f.memory.wordAt (resPtr.toNat + 0x40) = Bytes.toU256 (out.sliceD 0x20 32 0) := by
      intro hlen
      rw [Memory.wordAt_eq_of_byteEq hsf_eq, hslice_eq]
      unfold Memory.wordAt
      congr 1
      rw [Memory.read_eq_map]
      apply List.ext_getElem?
      intro k
      by_cases hk : k < 32
      · have hk_out : 0x20 + k < out.length := by omega
        have hin := Memory.byteAt_write_in
          (m := (mem.write 0x40 fmpNew.toBytes).write resPtr.toNat out.length.toU256.toBytes)
          (index := resPtr.toNat + 0x20) (bs := out) (j := resPtr.toNat + 0x40 + k)
          (by omega) (by omega)
        rw [List.getElem?_map, List.getElem?_range hk, Option.map_some, hin,
          show resPtr.toNat + 0x40 + k - (resPtr.toNat + 0x20) = 0x20 + k by omega,
          list_sliceD_getElem?_of_lt _ _ _ _ _ hk]
      · rw [List.getElem?_map, List.getElem?_eq_none (by rw [List.length_range]; omega),
          Option.map_none, List.getElem?_eq_none (by rw [list_sliceD_length]; omega)]
    exact ⟨hlt_ag, by rw [h40_m3]; omega, by rw [h40_m3]; exact hfmpNew_bounds.2,
      hres_m3, hdat_m3, hw_20, hw_40⟩
  rw [hmem_res_len] at hst
  apply runp_branch hs hst hmem_s_ok hw
  · intro s_short hlt_zero hs hst hm hw
    have hlt_one : (out.length.toU256.ltCheck (Bytes.toU256 [0x20])) = 1 := by
      unfold U256.ltCheck at hlt_zero ⊢
      by_cases hlt : out.length.toU256 < Bytes.toU256 [0x20]
      · simp only [hlt, ↓reduceIte]
      · simp only [hlt, ↓reduceIte] at hlt_zero
        exact absurd hlt_zero (by decide)
    have hm_r : s_short.memory.ByteEq s_short.memory := Memory.ByteEq.refl _
    have h62 := c62_check_selector_spec (by dsimp only [t_3f87_c62]; exact hs) hst hm_r hw
    exact h62.imp fun sf ⟨_, _, _, hzero⟩ => by
      rw [hlt_one] at hzero
      exact False.elim (U256.one_ne_zero hzero)
  · intro s_long hge_nz hs hst hm hw
    have hlen_ge : 0x20 ≤ out.length := by
      by_contra hlt_out
      have hlt20 : out.length.toU256 < Bytes.toU256 [0x20] := by
        rw [U256.lt_iff_toNat_lt_toNat]
        rw [hout_nat, show (Bytes.toU256 [0x20]).toNat = 0x20 by decide]
        omega
      have hltc : (out.length.toU256.ltCheck (Bytes.toU256 [0x20])) = 1 := by
        unfold U256.ltCheck
        split
        · rfl
        · exact absurd hlt20 ‹_›
      have h01 : (1 : U256).eqCheck 0 = 0 := by decide
      rw [hltc] at hge_nz
      exact hge_nz h01
    dsimp only [t_3f8f_c139] at hs
    step_hook_all
    norm_stack_runp hst
    apply runp_jump hs hst hm hw
    intro s_j g hg hs hst hm hw
    have hcert62 : cert.prog[62]? = some t_3f87_c62 := rfl
    rw [hcert62] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    have hm_r : s_j.memory.ByteEq s_j.memory := Memory.ByteEq.refl _
    have h62 := c62_check_selector_spec hs hst hm_r hw
    exact h62.imp fun sf ⟨hstf, hmf, hwf, hcond0⟩ => by
      have hmf3 : sf.memory.ByteEq
          (((mem.write 0x40 fmpNew.toBytes).write resPtr.toNat out.length.toU256.toBytes).write
            (resPtr.toNat + 0x20) (out.sliceD 0 out.length.toU256.toNat 0)) := by
        intro j
        rw [hmf j, hm j]
      obtain ⟨hlt_ag, hfmp_lo, hfmp_hi, hres_m3, _, _, hw_40⟩ :=
        hm_final_ag sf hmf3
      have hsel_eq :
          (Bytes.toU256 (out.sliceD 0 32 0) &&& selMaskWord) =
            (mem.wordAt (dataPtr.toNat + 0x20) &&& selMaskWord) := by
        have hres20_eq' :
            (((mem.write 0x40 fmpNew.toBytes).write resPtr.toNat out.length.toU256.toBytes).write
              (resPtr.toNat + 0x20) (out.sliceD 0 out.length.toU256.toNat 0)).wordAt
              (resPtr.toNat + 0x20) = Bytes.toU256 (out.sliceD 0 32 0) := by
          rw [← Memory.wordAt_eq_of_byteEq hm]
          exact (hm_final_ag s_j hm).2.2.2.2.2.1 hlen_ge
        have hdat20_eq' :
            (((mem.write 0x40 fmpNew.toBytes).write resPtr.toNat out.length.toU256.toBytes).write
              (resPtr.toNat + 0x20) (out.sliceD 0 out.length.toU256.toNat 0)).wordAt
              (dataPtr.toNat + 0x20) = mem.wordAt (dataPtr.toNat + 0x20) := by
          rw [← Memory.wordAt_eq_of_byteEq hm]
          exact (hm_final_ag s_j hm).2.2.2.2.1
        have hsel_m : selMaskWord = Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] := rfl
        rw [hdata20, u256_and_eq, u256_and_eq, ← hsel_m] at hcond0
        unfold U256.eqCheck at hcond0
        split at hcond0
        · rename_i heq
          have heq' := heq.symm
          rw [u256_and_comm selMaskWord, u256_and_comm selMaskWord,
            hres20, hres20_eq', hdat20_eq'] at heq'
          exact heq'
        · exact absurd hcond0 (by decide)
      exact ⟨c, hc, hctx, hk, hist, hcal, hrec, hval, hcd_mem, hew,
        out, gasLeft, sg, w', sub, trail, hres, hlen_ge, hsel_eq, hstf, hwf,
        hlt_ag, hfmp_lo, hfmp_hi, hres_m3, hw_40⟩

/-- `c139` (`Hooks.callHook`): executes `CALL(target, dataPtr + 0x20, mem[dataPtr])`.
Any hook failure (`flag = 0`) reverts via `c195`; on success (`flag = 1`), enforces `0x20 ≤ out.length`
and 4-byte selector match, writes `out.length` at `resPtr` (`mem[0x40]`) and `out` at `resPtr + 0x20`,
updates `mem[0x40]`, preserves `mem[0x60..resPtr)` and sets `s'.world = w'`. -/
theorem c139_callHook_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {target dataPtr retAddr : U256} {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hn : ctx.block.rules.stateGas = none)
    (hdata : 0x60 ≤ dataPtr.toNat ∧ dataPtr.toNat + 0x20 + (mem.wordAt dataPtr.toNat).toNat ≤
      (mem.wordAt 0x40).toNat)
    (hdata_len32 : 0x20 ≤ (mem.wordAt dataPtr.toNat).toNat)
    (hfmp : 0x60 ≤ (mem.wordAt 0x40).toNat ∧ (mem.wordAt 0x40).toNat < 2 ^ 63)
    (hout_lt : ∀ c ∈ Frame.Run.calls T.run, ∀ out gasLeft sg w' sub trail,
      c.result = .ok (.success out gasLeft sg w' sub trail) → out.length < 2 ^ 63)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3f25_c139 o)
    (hst : s.stack = target :: dataPtr :: retAddr :: rest) (hm : s.memory.ByteEq mem)
    (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      ∃ c ∈ Frame.Run.calls T.run,
        c.site.node.start.context = ctx ∧
        c.child.message.kind = .call ∧
        c.child.message.context.isStatic = ctx.isStatic ∧
        c.child.message.context.caller = ctx.recipient ∧
        c.child.message.context.recipient = target.toAddress ∧
        c.child.message.context.value = 0 ∧
        c.child.message.context.calldata =
          (mem.read (dataPtr.toNat + 0x20) (mem.wordAt dataPtr.toNat).toNat).1 ∧
        c.child.enteredWorld = w0 ∧
        ∃ out gasLeft sg w' sub trail,
          c.result = .ok (.success out gasLeft sg w' sub trail) ∧
          0x20 ≤ out.length ∧
          (Bytes.toU256 (out.sliceD 0 32 0) &&& selMaskWord) =
            (mem.wordAt (dataPtr.toNat + 0x20) &&& selMaskWord) ∧
          let resPtr := mem.wordAt 0x40
          s'.stack = resPtr :: rest ∧
          s'.world = w' ∧
          (∀ j, 0x60 ≤ j → j < resPtr.toNat → s'.memory.byteAt j = mem.byteAt j) ∧
          0x60 ≤ (s'.memory.wordAt 0x40).toNat ∧
          (s'.memory.wordAt 0x40).toNat < 2 ^ 65 ∧
          s'.memory.wordAt resPtr.toNat = out.length.toU256 ∧
          (0x40 ≤ out.length →
            s'.memory.wordAt (resPtr.toNat + 0x40) = Bytes.toU256 (out.sliceD 0x20 32 0))) o := by
  have hpow : (2 : Nat) ^ 64 < 2 ^ 256 := by decide
  have hpow2 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  have h20 : Bytes.toU256 [0x20] = Nat.toU256 0x20 := by decide
  have h40_n : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
  have h3f_w : Bytes.toU256 [0x3f] = Nat.toU256 0x3f := by decide
  have halign : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] = Nat.toU256 (2 ^ 256 - 32) := by
    decide
  dsimp only [t_3f25_c139] at hs
  step_hook_all
  norm_stack_runp hst
  apply runp_gas hs hst hm hw
  intro s_g g hs hst hm_pre hw
  apply runp_call hs hst hm_pre hn
  · intro s_fail hs hst _
    have hm : s_fail.memory.ByteEq s_fail.memory := Memory.ByteEq.refl _
    have hw : s_fail.world = s_fail.world := rfl
    step_hook_all
    apply runp_branch hs hst hm hw
    · intro _ hfalse _ _ _ _
      have h01 : (0 : U256).eqCheck 0 = 1 := by decide
      change (0 : U256).eqCheck 0 = 0 at hfalse
      rw [h01] at hfalse
      exact absurd hfalse U256.one_ne_zero
    · intro s_c _ hs hst hm hw
      dsimp only [t_3fc3_c139] at hs
      step_hook_all
      norm_stack_runp hst
      apply runp_branch hs hst hm hw
      · intro s_1 _ hs _ _ _
        exact runp_revertOnly_ret (by decide) hs
      · intro s_2 _ hs hst hm hw
        dsimp only [t_40d7_c139] at hs
        step_hook_all
        apply runp_jump hs hst hm hw
        intro s_3 g hg hs _ _ _
        have hcert195 : cert.prog[195]? = some t_3ff3_c195 := rfl
        rw [hcert195] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact runp_revertOnly_ret (by decide) hs
  · intro s_c c out gasLeft sg w' sub trail hs hc hctx hk hist hcal hrec hval hcd hew
      hres hst hw_c hrd hmem_c
    have hm_s_c_eq : s_c.memory.ByteEq mem := by
      intro j
      rw [hmem_c]
      have h0 : (Bytes.toU256 []).toNat = 0 := by decide
      rw [h0, List.take_zero]
      exact (Memory.byteAt_write_of_ge (by simp only [List.length_nil, Nat.add_zero]; omega)).trans
        ((Memory.byteAt_extends _ _ j).trans (hm_pre j))
    have hm : s_c.memory.ByteEq mem := hm_s_c_eq
    rw [hw] at hew
    have hw : s_c.world = w' := hw_c
    step_hook_rd_all
    apply runp_branch_rd hs hst hm hw hrd
    · intro s_ok _ hs hst hm hw hrd
      exact c139_copyReturn_spec hdata hdata_len32 hfmp (hout_lt c hc out gasLeft sg w' sub trail hres)
        hc hctx hk hist hcal hrec hval hcd hew hres hs hst hm hw hrd
    · intro _ h10 _ _ _ _ _
      have h01 : (1 : U256).eqCheck 0 = 0 := by decide
      exact absurd h01 h10

/-- `c199` (`Hooks.callHookWithReturnDelta`): invokes `c139`. When `flag = 0` returns `0`; when
`flag ≠ 0` enforces `out.length = 0x40` and returns `hookDelta = word(out[0x20..0x40))`. -/
theorem c199_callHookWithReturnDelta_spec {T : Frame.Run.Node} {ctx : CallContext}
    {s : Frame.State} {target dataPtr flag retAddr : U256} {rest : List U256}
    {mem : Memory} {w0 : World} {o : Outcome}
    (hn : ctx.block.rules.stateGas = none)
    (hdata : 0x60 ≤ dataPtr.toNat ∧ dataPtr.toNat + 0x20 + (mem.wordAt dataPtr.toNat).toNat ≤
      (mem.wordAt 0x40).toNat)
    (hdata_len32 : 0x20 ≤ (mem.wordAt dataPtr.toNat).toNat)
    (hfmp : 0x60 ≤ (mem.wordAt 0x40).toNat ∧ (mem.wordAt 0x40).toNat < 2 ^ 63)
    (hout_lt : ∀ c ∈ Frame.Run.calls T.run, ∀ out gasLeft sg w' sub trail,
      c.result = .ok (.success out gasLeft sg w' sub trail) → out.length < 2 ^ 63)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_459f_c199 o)
    (hst : s.stack = target :: dataPtr :: flag :: retAddr :: rest) (hm : s.memory.ByteEq mem)
    (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      ∃ c ∈ Frame.Run.calls T.run,
        c.site.node.start.context = ctx ∧
        c.child.message.kind = .call ∧
        c.child.message.context.isStatic = ctx.isStatic ∧
        c.child.message.context.caller = ctx.recipient ∧
        c.child.message.context.recipient = target.toAddress ∧
        c.child.message.context.value = 0 ∧
        c.child.message.context.calldata =
          (mem.read (dataPtr.toNat + 0x20) (mem.wordAt dataPtr.toNat).toNat).1 ∧
        c.child.enteredWorld = w0 ∧
        ∃ out gasLeft sg w' sub trail,
          c.result = .ok (.success out gasLeft sg w' sub trail) ∧
          0x20 ≤ out.length ∧
          (Bytes.toU256 (out.sliceD 0 32 0) &&& selMaskWord) =
            (mem.wordAt (dataPtr.toNat + 0x20) &&& selMaskWord) ∧
          ∃ hookDelta : U256,
            (flag = 0 → hookDelta = 0) ∧
            (flag ≠ 0 → out.length = 0x40 ∧ hookDelta = Bytes.toU256 (out.sliceD 0x20 32 0)) ∧
            s'.stack = hookDelta :: rest ∧
            s'.world = w' ∧
            (∀ j, 0x60 ≤ j → j < (mem.wordAt 0x40).toNat → s'.memory.byteAt j = mem.byteAt j) ∧
            0x60 ≤ (s'.memory.wordAt 0x40).toNat ∧
            (s'.memory.wordAt 0x40).toNat < 2 ^ 65) o := by
  dsimp only [t_459f_c199] at hs
  step_hook_all
  norm_stack_runp hst
  have hcert139 : cert.prog[139]? = some t_3f25_c139 := rfl
  apply runp_callNext_ret hs hst hm hw
  · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
    rw [hcert139] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact c139_callHook_spec hn hdata hdata_len32 hfmp hout_lt hs₁ hst₁ hm₁ hw₁
  · intro s₁ s₂ _ _ _ ⟨c, hc, hctx, hk, hist, hcal, hrec, hval, hcd, hew,
        out, gasLeft, sg, w', sub, trail, hres, hlen20, hsel, hst, hw,
        hlt_ag, hfmp_lo, hfmp_hi, hres_len, hw_40⟩ hs
    have hm : s₂.memory.ByteEq s₂.memory := Memory.ByteEq.refl _
    dsimp only [t_45a9_c199] at hs
    step_hook_all
    apply runp_branchTo hs hst hm hw
    · intro s hz hs hst hm hw
      have hflag_nz : flag ≠ 0 := by
        intro hf
        rw [hf] at hz
        have h01 : (0 : U256).eqCheck 0 = 1 := by decide
        rw [h01] at hz
        exact absurd hz U256.one_ne_zero
      dsimp only [t_45b0_c199] at hs
      step_hook_all
      apply runp_branch hs hst hm hw
      · intro s hsub0 hs hst hm hw
        have hlen40_u256 : out.length.toU256 = Bytes.toU256 [0x40] := by
          rw [hres_len] at hsub0
          exact u256_sub_eq_zero_iff_eq.mp hsub0
        have hout_63 : out.length < 2 ^ 63 := hout_lt c hc out gasLeft sg w' sub trail hres
        have hpow63 : (2 : Nat) ^ 63 < 2 ^ 256 := by decide
        have hlen40 : out.length = 0x40 := by
          have hn := congrArg U256.toNat hlen40_u256
          rw [U256.toNat_toU256_of_lt (by omega), show (Bytes.toU256 [0x40]).toNat = 0x40 by decide] at hn
          exact hn
        dsimp only [t_45b9_c199] at hs
        step_hook_all
        apply runp_ret hs hst hm hw
        intro sf hstf hmf hwf'
        have hw40' : s₂.memory.wordAt ((Bytes.toU256 [0x40] + mem.wordAt 0x40).toNat) =
            Bytes.toU256 (out.sliceD 0x20 32 0) := by
          have hadd : (Bytes.toU256 [0x40] + mem.wordAt 0x40).toNat = (mem.wordAt 0x40).toNat + 0x40 := by
            rw [U256.add_comm, U256.toNat_add, Nat.lowBits_eq_of_lt (by
              rw [show (Bytes.toU256 [0x40]).toNat = 0x40 by decide]; omega),
              show (Bytes.toU256 [0x40]).toNat = 0x40 by decide]
          rw [hadd]
          exact hw_40 (by omega)
        rw [hw40'] at hstf
        exact ⟨c, hc, hctx, hk, hist, hcal, hrec, hval, hcd, hew, out, gasLeft, sg, w', sub, trail,
          hres, hlen20, hsel, Bytes.toU256 (out.sliceD 0x20 32 0), fun hf => absurd hf hflag_nz,
          fun _ => ⟨hlen40, rfl⟩, hstf, hwf',
          fun j hj1 hj2 => (hmf j).trans (hlt_ag j hj1 hj2),
          by rw [Memory.wordAt_eq_of_byteEq hmf]; exact hfmp_lo,
          by rw [Memory.wordAt_eq_of_byteEq hmf]; exact hfmp_hi⟩
      · intro s _ hs _ _ _
        exact runp_revertOnly_ret (by decide) hs
    · intro s g hnz hg hs hst hm hw
      have hflag0 : flag = 0 := by
        by_contra hf
        have hz : flag.eqCheck 0 = 0 := by
          unfold U256.eqCheck
          simp only [hf, ↓reduceIte]
        exact hnz hz
      have hcert52 : cert.prog[52]? = some t_3a8d_c52 := rfl
      rw [hcert52] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      have h52 := c52_zero_delta_spec hs hst hm hw
      exact h52.imp fun sf ⟨hstf, hmf, hwf'⟩ =>
        ⟨c, hc, hctx, hk, hist, hcal, hrec, hval, hcd, hew, out, gasLeft, sg, w', sub, trail,
          hres, hlen20, hsel, 0, fun _ => rfl, fun hf => absurd hflag0 hf, hstf,
          hwf', fun j hj1 hj2 => (hmf j).trans (hlt_ag j hj1 hj2),
          by rw [Memory.wordAt_eq_of_byteEq hmf]; exact hfmp_lo,
          by rw [Memory.wordAt_eq_of_byteEq hmf]; exact hfmp_hi⟩

/-- `c167` (`Hooks.afterAddLiquidity`): under `ctx.caller ≠ hooks.toAddress`,
`0 <s params.liquidityDelta`, and `(hooks &&& 0x0400) ≠ 0`, ABI-encodes `afterAddLiquidity`,
invokes the child `CALL` to `hooks.toAddress` (`calldataSelector = V4.selAfterAdd`), decodes
`hookDelta` via `c199`, computes `callerDelta = totalDelta - hookDelta` via `c174`, and returns
`hookDelta :: callerDelta :: rest` with exact 128-bit leg conservation and `s'.world = w'`. -/
theorem c167_afterAdd_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {hooks keyPtr paramsPtr totalDelta feesAccrued hdOff hdLen retAddr : U256}
    {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hcaller : ctx.caller ≠ hooks.toAddress)
    (hliq : (mem.wordAt (paramsPtr.toNat + 0x40)).SignedGt 0)
    (hperm : hooks &&& Bytes.toU256 [0x04, 0x00] ≠ 0)
    (hn : ctx.block.rules.stateGas = none)
    (hkey : 0x60 ≤ keyPtr.toNat ∧ keyPtr.toNat + 0xa0 ≤ (mem.wordAt 0x40).toNat)
    (hpar : 0x60 ≤ paramsPtr.toNat ∧ paramsPtr.toNat + 0x80 ≤ (mem.wordAt 0x40).toNat)
    (hfmp : 0x60 ≤ (mem.wordAt 0x40).toNat ∧
      (mem.wordAt 0x40).toNat + 0x260 + hdLen.toNat < 2 ^ 63)
    (hout_lt : ∀ c ∈ Frame.Run.calls T.run, ∀ out gasLeft sg w' sub trail,
      c.result = .ok (.success out gasLeft sg w' sub trail) → out.length < 2 ^ 63)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_385b_c167 o)
    (hst : s.stack = hooks :: keyPtr :: paramsPtr :: totalDelta :: feesAccrued ::
      hdOff :: hdLen :: retAddr :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      ∃ c ∈ Frame.Run.calls T.run,
        c.site.node.start.context = ctx ∧
        c.child.message.kind = .call ∧
        c.child.message.context.isStatic = ctx.isStatic ∧
        c.child.message.context.caller = ctx.recipient ∧
        c.child.message.context.recipient = hooks.toAddress ∧
        c.child.message.context.value = 0 ∧
        4 ≤ c.child.message.context.calldata.length ∧
        Blanc.Chain.calldataSelector c.child.message.context.calldata = V4.selAfterAdd ∧
        c.child.enteredWorld = w0 ∧
        ∃ out gasLeft sg w' sub trail,
          c.result = .ok (.success out gasLeft sg w' sub trail) ∧
          0x20 ≤ out.length ∧
          ∃ hookDelta callerDelta : U256,
            (hooks &&& Bytes.toU256 [0x02] = 0 → hookDelta = 0) ∧
            (hooks &&& Bytes.toU256 [0x02] ≠ 0 →
              out.length = 0x40 ∧ hookDelta = Bytes.toU256 (out.sliceD 0x20 32 0)) ∧
            (∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i +
              V4.balanceDeltaPart callerDelta.toNat i = V4.balanceDeltaPart totalDelta.toNat i) ∧
            s'.stack = hookDelta :: callerDelta :: rest ∧
            s'.world = w' ∧
            (∀ j, 0x60 ≤ j → j < (mem.wordAt 0x40).toNat → s'.memory.byteAt j = mem.byteAt j) ∧
            0x60 ≤ (s'.memory.wordAt 0x40).toNat ∧
            (s'.memory.wordAt 0x40).toNat < 2 ^ 65) o := by
  have hpow63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  have hpow64 : (2 : Nat) ^ 64 < 2 ^ 256 := by decide
  have h20 : Bytes.toU256 [0x20] = Nat.toU256 0x20 := by decide
  have h24 : Bytes.toU256 [0x24] = Nat.toU256 0x24 := by decide
  have h40_n : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
  set fmp0 := mem.wordAt 0x40
  dsimp only [t_385b_c167] at hs
  step_hook_all
  norm_stack_runp hst
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    step_hook_all
    have hpar40 : (paramsPtr + Bytes.toU256 [0x40]).toNat = paramsPtr.toNat + 0x40 := by
      rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h40_n]; omega), h40_n]
    rw [hpar40] at hst
    have h0_b : (Bytes.toU256 [] : U256) = 0 := rfl
    have hsgt1 : ((mem.wordAt (paramsPtr.toNat + 0x40)).sgtCheck (Bytes.toU256 [])) = 1 := by
      unfold U256.sgtCheck
      rw [h0_b]
      split
      · rfl
      · exact absurd hliq ‹_›
    have hzero_sgt :
        ((Bytes.toU256 []).eqCheck ((mem.wordAt (paramsPtr.toNat + 0x40)).sgtCheck (Bytes.toU256 []))) = 0 := by
      rw [hsgt1, h0_b]
      decide
    rw [hzero_sgt] at hst
    apply runp_branch hs hst hm hw
    · intro s _ hs hst hm hw
      step_hook_all
      apply runp_branch hs hst hm hw
      · intro _ hperm0 _ _ _ _
        rw [u256_and_eq] at hperm0
        exact absurd hperm0 hperm
      · intro s _ hs hst hm hw
        dsimp only [t_38a2_c167] at hs
        step_hook_all
        norm_stack_runp hst
        rw [h40_n] at hst hm
        have hdst_eq : (fmp0 + Bytes.toU256 [0x24]).toNat = fmp0.toNat + 0x24 := by
          rw [h24, U256.toNat_add_toU256_of_lt (by omega)]
        have hfmp20_eq : (fmp0 + Bytes.toU256 [0x20]).toNat = fmp0.toNat + 0x20 := by
          rw [h20, U256.toNat_add_toU256_of_lt (by omega)]
        have hcert198 : cert.prog[198]? = some t_3793_c198 := rfl
        apply runp_callNext_ret hs hst hm hw
        · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
          rw [hcert198] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          have hm₁_refl : s₁.memory.ByteEq s₁.memory := Memory.ByteEq.refl _
          have h198 := c198_encode_afterAdd_spec hs₁ hst₁ hm₁_refl hw₁ (by rw [hdst_eq]; omega)
          exact h198.imp (Q := fun sf =>
            ∃ endPtr : U256,
              sf.stack = endPtr :: fmp0 :: Bytes.toU256 [0x39, 0x1b] :: fmp0 :: hooks ::
                Bytes.toU256 [0x39, 0x27] :: Bytes.toU256 [0x39, 0x2e] :: totalDelta :: retAddr :: rest ∧
              (fmp0 + Bytes.toU256 [0x24]).toNat + 0x1c0 ≤ endPtr.toNat ∧
              endPtr.toNat ≤ (fmp0 + Bytes.toU256 [0x24]).toNat + 0x1e0 + hdLen.toNat ∧
              (∀ j, j < (fmp0 + Bytes.toU256 [0x24]).toNat →
                sf.memory.byteAt j =
                  (mem.write (fmp0 + Bytes.toU256 [0x20]).toNat selAfterAddWord.toBytes).byteAt j) ∧
              sf.world = w0) fun sf ⟨endPtr, hstf, hlo, hhi, hmem_f, hwf⟩ =>
            ⟨endPtr, hstf, hlo, hhi, fun j hj => (hmem_f j hj).trans (hm₁ j), hwf⟩
        · intro s₁ s₂ _ _ _ ⟨endPtr, hst, hlo, hhi, hmem_198, hw⟩ hs
          have hm : s₂.memory.ByteEq s₂.memory := Memory.ByteEq.refl _
          dsimp only [t_38ef_c167] at hs
          step_hook_all
          have hend_fmp : fmp0.toNat + 0x1e4 ≤ endPtr.toNat ∧
              endPtr.toNat ≤ fmp0.toNat + 0x204 + hdLen.toNat := by
            rw [hdst_eq] at hlo hhi
            exact ⟨hlo, hhi⟩
          have hsub_len : (endPtr - fmp0).toNat = endPtr.toNat - fmp0.toNat :=
            U256.toNat_sub_eq_of_le endPtr fmp0 (U256.le_iff_toNat_le_toNat.mpr (by omega))
          have hdata_len :
              ((endPtr - fmp0) + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]).toNat =
                endPtr.toNat - fmp0.toNat - 0x20 := by
            have hm20 : (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]).toNat = 2 ^ 256 - 0x20 := by
              decide
            rw [U256.toNat_add, hm20, hsub_len, Nat.lowBits]
            have hle : 0x20 ≤ endPtr.toNat - fmp0.toNat := by omega
            have hlt : endPtr.toNat - fmp0.toNat < 2 ^ 256 := by omega
            rw [show endPtr.toNat - fmp0.toNat + (2 ^ 256 - 0x20) =
                2 ^ 256 + (endPtr.toNat - fmp0.toNat - 0x20) by omega, Nat.add_mod_left]
            exact Nat.mod_eq_of_lt (by omega)
          have hcert138 : cert.prog[138]? = some t_2e2e_c138 := rfl
          apply runp_callNext_ret hs hst hm hw
          · intro s₃ g o_k hg hst₃ hm₃ hw₃ hs₃
            rw [hcert138] at hg
            obtain ⟨rfl⟩ := Option.some.inj hg
            exact c138_world_fmp_spec hs₃ hst₃ hm₃ hw₃
          · intro s₃ s₄ _ _ _ ⟨hst, hmem_138, hfmp40_new, _, hfmp64_new, hw⟩ hs
            have hm : s₄.memory.ByteEq s₄.memory := Memory.ByteEq.refl _
            have h4_pre : (s₄.memory.read (fmp0.toNat + 0x20) 4).1 = [0x9f, 0x06, 0x3e, 0xfc] := by
              have hag3 : s₄.memory.AgreeOn (fmp0.toNat + 0x20) (fmp0.toNat + 0x24)
                  (s₂.memory.write fmp0.toNat ((endPtr - fmp0) + Bytes.toU256 [0xff, 0xff, 0xff, 0xff,
                    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                    0xff, 0xe0]).toBytes) := by
                intro j hj1 _
                exact hmem_138 j (Or.inr (by omega))
              have hag_mstore : (s₂.memory.write fmp0.toNat ((endPtr - fmp0) + Bytes.toU256 [0xff, 0xff,
                    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                    0xff, 0xff, 0xff, 0xe0]).toBytes).AgreeOn
                  (fmp0.toNat + 0x20) (fmp0.toNat + 0x24) s₂.memory := by
                intro j hj1 _
                exact Memory.byteAt_write_of_ge (by change fmp0.toNat + 32 ≤ j; omega)
              have hag_198 : s₂.memory.AgreeOn (fmp0.toNat + 0x20) (fmp0.toNat + 0x24)
                  (mem.write (fmp0.toNat + 0x20) selAfterAddWord.toBytes) := by
                intro j _ hj2
                have h2 := hmem_198 j (by rw [hdst_eq]; exact hj2)
                rw [hfmp20_eq] at h2
                exact h2
              exact mem_read4_after_mstore_selAfterAdd (fun _ _ _ => rfl)
                (hag3.trans (hag_mstore.trans hag_198))
            have hm_word_dataLen : s₄.memory.wordAt fmp0.toNat =
                (endPtr - fmp0) + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                  0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] := by
              apply Memory.wordAt_eq_of_agreeOn (m₂ := s₂.memory.write fmp0.toNat _)
                (fun j hj1 _ => hmem_138 j (Or.inr (by omega))) |>.trans
              exact Memory.wordAt_write_self _ _ _
            have hnewFmp_bounds : endPtr.toNat ≤ (s₄.memory.wordAt 0x40).toNat ∧
                (s₄.memory.wordAt 0x40).toNat < 2 ^ 63 := by
              rw [hfmp40_new]
              have h1f_n : (Bytes.toU256 [0x1f]).toNat = 0x1f := by decide
              have hr : ((endPtr - fmp0 + Bytes.toU256 [0x1f]) &&& alignMaskWord).toNat ≤
                  (endPtr - fmp0).toNat + (Bytes.toU256 [0x1f]).toNat :=
                toNat_add_and_le (by rw [hsub_len, h1f_n]; omega)
              have hle_sub : endPtr.toNat - fmp0.toNat ≤
                  ((endPtr - fmp0 + Bytes.toU256 [0x1f]) &&& alignMaskWord).toNat := by
                rw [u256_and_alignMask_toNat, U256.toNat_add,
                  Nat.lowBits_eq_of_lt (by rw [hsub_len, h1f_n]; omega), hsub_len, h1f_n]
                omega
              have hsum_nat :
                  (fmp0 + ((endPtr - fmp0 + Bytes.toU256 [0x1f]) &&& alignMaskWord)).toNat =
                    fmp0.toNat + ((endPtr - fmp0 + Bytes.toU256 [0x1f]) &&& alignMaskWord).toNat := by
                rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [hsub_len, h1f_n] at hr; omega)]
              change endPtr.toNat ≤ (fmp0 + ((endPtr - fmp0 + Bytes.toU256 [0x1f]) &&& alignMaskWord)).toNat ∧
                (fmp0 + ((endPtr - fmp0 + Bytes.toU256 [0x1f]) &&& alignMaskWord)).toNat < 2 ^ 63
              rw [hsum_nat]
              rw [hsub_len, h1f_n] at hr
              exact ⟨by omega, by omega⟩
            have hs4_ag : ∀ j, 0x60 ≤ j → j < fmp0.toNat → s₄.memory.byteAt j = mem.byteAt j := by
              intro j hj1 hj2
              rw [hmem_138 j (Or.inr (by omega))]
              exact (Memory.byteAt_write_of_lt hj2).trans
                ((hmem_198 j (by rw [hdst_eq]; omega)).trans
                  (Memory.byteAt_write_of_lt (by rw [hfmp20_eq]; omega)))
            dsimp only [t_391b_c167] at hs
            step_hook_all
            norm_stack_runp hst
            rw [u256_and_eq] at hst
            have hcert199 : cert.prog[199]? = some t_459f_c199 := rfl
            apply runp_callNext_ret hs hst hm hw
            · intro s₅ g o_k hg hst₅ hm₅ hw₅ hs₅
              rw [hcert199] at hg
              obtain ⟨rfl⟩ := Option.some.inj hg
              exact c199_callHookWithReturnDelta_spec hn
                ⟨by omega, by rw [hm_word_dataLen, hdata_len]; omega⟩
                (by rw [hm_word_dataLen, hdata_len]; omega)
                ⟨by omega, hnewFmp_bounds.2⟩ hout_lt hs₅ hst₅ hm₅ hw₅
            · intro s₅ s₆ _ _ _ ⟨c, hc, hctx, hk, hist, hcal, hrec, hval, hcd_199, hew,
                  out, gasLeft, sg, w', sub, trail, hres, hlen20, _, hookDelta,
                  hd_zero, hd_nz, hst, hw, hmem_199, hfmp_lo', hfmp_hi'⟩ hs
              have hm : s₆.memory.ByteEq s₆.memory := Memory.ByteEq.refl _
              have h4_len : 4 ≤ c.child.message.context.calldata.length := by
                rw [hcd_199, Memory.read_length, hm_word_dataLen, hdata_len]
                omega
              have h4_sel : Blanc.Chain.calldataSelector c.child.message.context.calldata = V4.selAfterAdd := by
                apply selAfterAdd_calldataSelector h4_len
                rw [hcd_199, hm_word_dataLen, hdata_len]
                have hsplit : endPtr.toNat - fmp0.toNat - 0x20 =
                    4 + (endPtr.toNat - fmp0.toNat - 0x24) := by omega
                rw [hsplit, Memory.read_append, List.take_append_of_le_length (by rw [Memory.read_length]),
                  List.take_of_length_le (by rw [Memory.read_length]), h4_pre]
              dsimp only [t_3927_c167] at hs
              step_hook_all
              norm_stack_runp hst
              have hcert174 : cert.prog[174]? = some t_45bf_c174 := rfl
              apply runp_callNext_ret hs hst hm hw
              · intro s₇ g o_k hg hst₇ hm₇ hw₇ hs₇
                rw [hcert174] at hg
                obtain ⟨rfl⟩ := Option.some.inj hg
                exact c174_balanceDelta_sub_spec hs₇ hst₇ hm₇ hw₇
              · intro s₇ s₈ _ _ _ ⟨callerDelta, hst, hm, hw, hsub_parts⟩ hs
                dsimp only [t_392e_c167] at hs
                step_hook_all
                norm_stack_runp hst
                apply runp_jump hs hst hm hw
                intro s₉ g hg hs hst hm hw
                have hcert46 : cert.prog[46]? = some t_3899_c46 := rfl
                rw [hcert46] at hg
                obtain ⟨rfl⟩ := Option.some.inj hg
                dsimp only [t_3899_c46] at hs
                step_hook_all
                apply runp_ret hs hst hm hw
                intro sf hstf hmf hwf
                have hflag_iff :
                    ((hooks &&& Bytes.toU256 [0x02]).eqCheck 0).eqCheck 0 = 0 ↔
                      hooks &&& Bytes.toU256 [0x02] = 0 := by
                  have hzero_b : ∀ x : U256, (x.eqCheck 0).eqCheck 0 = 0 ↔ x = 0 := by
                    intro x
                    unfold U256.eqCheck
                    split
                    · rename_i hx; exact ⟨fun _ => hx, fun _ => by decide⟩
                    · rename_i hne; exact ⟨fun h => absurd h (by decide), fun hx => absurd hx hne⟩
                  exact hzero_b _
                refine ⟨c, hc, hctx, hk, hist, hcal, hrec, hval, h4_len, h4_sel, hew,
                  out, gasLeft, sg, w', sub, trail, hres, hlen20, hookDelta, callerDelta,
                  fun h0 => hd_zero (hflag_iff.mpr h0),
                  fun hnz => hd_nz (fun h => hnz (hflag_iff.mp h)),
                  hsub_parts, hstf, hwf, fun j hj1 hj2 => ?_,
                  by rw [Memory.wordAt_eq_of_byteEq hmf]; exact hfmp_lo',
                  by rw [Memory.wordAt_eq_of_byteEq hmf]; exact hfmp_hi'⟩
                rw [hmf j]
                exact (hmem_199 j hj1 (by omega)).trans (hs4_ag j hj1 hj2)
    · intro _ hliq_false _ _ _ _
      exact absurd rfl hliq_false
  · intro _ hcaller_nz _ _ _ _
    have hto : hooks.toAddress = ctx.caller := by
      have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
      rw [hmask, u256_and_eq] at hcaller_nz
      have h1 : ctx.caller.toU256 = hooks &&& mask160 := by
        unfold U256.eqCheck at hcaller_nz
        split at hcaller_nz
        · assumption
        · exact absurd rfl hcaller_nz
      have ha := congrArg U256.toAddress h1
      rw [toAddress_toU256, mask160_and_toAddress] at ha
      exact ha.symm
    exact absurd hto.symm hcaller

private theorem u256_and_assoc (a b c : U256) : (a &&& b) &&& c = a &&& (b &&& c) := by
  rcases a with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
  rcases b with ⟨⟨b1, b2⟩, ⟨b3, b4⟩⟩
  rcases c with ⟨⟨c1, c2⟩, ⟨c3, c4⟩⟩
  have h64 : ∀ x y z : UInt64, (x &&& y) &&& z = x &&& (y &&& z) := fun x y z => by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_and, UInt64.toNat_and, Nat.and_assoc]
  exact Prod.ext (Prod.ext (h64 a1 b1 c1) (h64 a2 b2 c2))
    (Prod.ext (h64 a3 b3 c3) (h64 a4 b4 c4))

private theorem u256_and_mask160_idem (x : U256) : (x &&& mask160) &&& mask160 = x &&& mask160 := by
  rw [u256_and_assoc]
  have hm : mask160 &&& mask160 = mask160 := by decide
  rw [hm]

/-- `c157` (`_accountPoolBalanceDelta`): applies `c129` to `(currency0, delta >>> 128)` and
`(currency1, signextend 15 delta)` sequentially, preserving `world.state`, memory `j ≥ 0x40`,
all external transient accounts, and all transient keys outside `{deltaSlot(target, c0),
deltaSlot(target, c1), countSlot}`. -/
theorem c157_accountPoolBalanceDelta_spec {T : Frame.Run.Node} {ctx : CallContext}
    {s : Frame.State} {keyPtr delta target retAddr : U256} {rest : List U256}
    {mem : Memory} {w0 : World} {o : Outcome}
    (hkey40 : 0x40 ≤ keyPtr.toNat ∧ keyPtr.toNat + 0x40 < 2 ^ 64)
    (hslot0_cnt : deltaSlotU256 target (mem.wordAt keyPtr.toNat) ≠ countSlotU256)
    (hslot1_cnt : deltaSlotU256 target (mem.wordAt (keyPtr.toNat + 0x20)) ≠ countSlotU256)
    (hslot01 : deltaSlotU256 target (mem.wordAt keyPtr.toNat) ≠
      deltaSlotU256 target (mem.wordAt (keyPtr.toNat + 0x20)))
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_3652_c157 o)
    (hst : s.stack = keyPtr :: delta :: target :: retAddr :: rest) (hm : s.memory.ByteEq mem)
    (hw : s.world = w0) :
    ReturnsPred (fun s' =>
      let c0 := mem.wordAt keyPtr.toNat
      let c1 := mem.wordAt (keyPtr.toNat + 0x20)
      s'.stack = rest ∧
        (∀ j, 0x40 ≤ j → s'.memory.byteAt j = mem.byteAt j) ∧
        s'.world.state = w0.state ∧
        (∀ a, a ≠ ctx.recipient → s'.world.transientStorage.getD a .empty =
          w0.transientStorage.getD a .empty) ∧
        (s'.world.transientStorage.getD ctx.recipient .empty).get (deltaSlotU256 target c0) =
          (w0.transientStorage.getD ctx.recipient .empty).get (deltaSlotU256 target c0) +
            delta.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat ∧
        (s'.world.transientStorage.getD ctx.recipient .empty).get (deltaSlotU256 target c1) =
          (w0.transientStorage.getD ctx.recipient .empty).get (deltaSlotU256 target c1) +
            (Bytes.toU256 [0x0f]).signextend delta ∧
        ∀ k, k ≠ deltaSlotU256 target c0 → k ≠ deltaSlotU256 target c1 → k ≠ countSlotU256 →
          (s'.world.transientStorage.getD ctx.recipient .empty).get k =
            (w0.transientStorage.getD ctx.recipient .empty).get k) o := by
  have hpow64 : (2 : Nat) ^ 64 < 2 ^ 256 := by decide
  have h20_n : (Bytes.toU256 [0x20]).toNat = 0x20 := by decide
  have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
  have hslot0_mask :
      deltaSlotU256 target (mem.wordAt keyPtr.toNat &&& mask160) =
        deltaSlotU256 target (mem.wordAt keyPtr.toNat) := by
    unfold deltaSlotU256
    rw [u256_and_mask160_idem]
  have hslot1_mask :
      deltaSlotU256 target (mem.wordAt (keyPtr.toNat + 0x20) &&& mask160) =
        deltaSlotU256 target (mem.wordAt (keyPtr.toNat + 0x20)) := by
    unfold deltaSlotU256
    rw [u256_and_mask160_idem]
  have hse_sar :
      (Bytes.toU256 [0x0f]).signextend (delta.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat) =
        delta.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat :=
    signextend15_of_isSignExt128 (isSignExt128_sar128 delta).1
  have hse_se :
      (Bytes.toU256 [0x0f]).signextend ((Bytes.toU256 [0x0f]).signextend delta) =
        (Bytes.toU256 [0x0f]).signextend delta :=
    signextend15_of_isSignExt128 (isSignExt128_signextend15 delta).1
  dsimp only [t_3652_c157] at hs
  step_hook_all
  norm_stack_runp hst
  rw [hmask, u256_and_eq] at hst
  have hcert129 : cert.prog[129]? = some t_30f0_c129 := rfl
  apply runp_callNext_ret hs hst hm hw
  · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
    rw [hcert129] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact c129_accountDelta_spec (by rw [hslot0_mask]; exact hslot0_cnt) hs₁ hst₁ hm₁ hw₁
  · intro s₁ s₂ _ _ _ ⟨hst, hmem₁, hwst₁, hothera₁, hself₁, hotherk₁⟩ hs
    have hm : s₂.memory.ByteEq s₂.memory := Memory.ByteEq.refl _
    have hw : s₂.world = s₂.world := rfl
    dsimp only [t_3681_c157] at hs
    step_hook_all
    norm_stack_runp hst
    have hkey20_nat : (keyPtr + Bytes.toU256 [0x20]).toNat = keyPtr.toNat + 0x20 := by
      rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h20_n]; omega), h20_n]
    have hk20_eq : s₂.memory.wordAt (keyPtr.toNat + 0x20) = mem.wordAt (keyPtr.toNat + 0x20) :=
      Memory.wordAt_eq_of_agreeOn (fun j hj1 _ => hmem₁ j (by omega))
    rw [hkey20_nat, hk20_eq, u256_and_eq] at hst
    apply runp_callNext_ret hs hst hm hw
    · intro s₃ g o_k hg hst₃ hm₃ hw₃ hs₃
      rw [hcert129] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c129_accountDelta_spec (by rw [hslot1_mask]; exact hslot1_cnt) hs₃ hst₃ hm₃ hw₃
    · intro s₃ s₄ _ _ _ ⟨hst, hmem₂, hwst₂, hothera₂, hself₂, hotherk₂⟩ hs
      have hm : s₄.memory.ByteEq s₄.memory := Memory.ByteEq.refl _
      have hw : s₄.world = s₄.world := rfl
      dsimp only [t_31a1_c157] at hs
      apply runp_dest hs hst hm hw
      intro s₅ hs hst hm hw
      apply runp_ret hs hst hm hw
      intro sf hstf hmf hwf
      rw [hwf]
      rw [hslot0_mask] at hself₁ hotherk₁
      rw [hse_sar] at hself₁
      rw [hslot1_mask] at hself₂ hotherk₂
      rw [hse_se] at hself₂
      refine ⟨hstf, fun j hj => (hmf j).trans ((hmem₂ j hj).trans (hmem₁ j hj)),
        hwst₂.trans hwst₁, fun a ha => (hothera₂ a ha).trans (hothera₁ a ha),
        ?_, hself₂.trans (by rw [hotherk₁ _ hslot01.symm hslot1_cnt]),
        fun k hk0 hk1 hk_cnt => (hotherk₂ k hk1 hk_cnt).trans (hotherk₁ k hk0 hk_cnt)⟩
      rw [hotherk₂ _ hslot01 hslot0_cnt]
      exact hself₁

/-! ### Part C: Top-level `c21`/`c22` `afterAddLiquidity` lift & composition -/

/-- World after a child call returns or rolls back on failure. -/
def callResultWorld (c : Frame.Run.Call) : World :=
  match c.result with
  | .ok (.success _ _ _ w' _ _) => w'
  | _ => c.child.enteredWorld

/-- Full bytecode lift of `t_179e_c21` (`modifyLiquidity` after-add event + `Hooks.afterAddLiquidity` +
transient delta posting for hook and caller + `RETURN(callerDelta, feesRet)`). -/
theorem c21_afterAdd_bytecode_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {x0 x1 x2 feeDelta paramsPtr poolId principalDelta hdOff hdLen feesRet keyPtr ret0 : U256}
    {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hcaller : ctx.caller ≠ (mem.wordAt (keyPtr.toNat + 0x80)).toAddress)
    (hliq : (mem.wordAt (paramsPtr.toNat + 0x40)).SignedGt 0)
    (hperm : mem.wordAt (keyPtr.toNat + 0x80) &&& mask160 &&& Bytes.toU256 [0x04, 0x00] ≠ 0)
    (hn : ctx.block.rules.stateGas = none)
    (hkey : 0x60 ≤ keyPtr.toNat ∧ keyPtr.toNat + 0xa0 ≤ (mem.wordAt 0x40).toNat)
    (hpar : 0x60 ≤ paramsPtr.toNat ∧ paramsPtr.toNat + 0x80 ≤ (mem.wordAt 0x40).toNat)
    (hfmp : 0x60 ≤ (mem.wordAt 0x40).toNat ∧
      (mem.wordAt 0x40).toNat + 0x260 + hdLen.toNat < 2 ^ 63)
    (hslot_h0 : deltaSlotU256 (mem.wordAt (keyPtr.toNat + 0x80) &&& mask160)
      (mem.wordAt keyPtr.toNat) ≠ countSlotU256)
    (hslot_h1 : deltaSlotU256 (mem.wordAt (keyPtr.toNat + 0x80) &&& mask160)
      (mem.wordAt (keyPtr.toNat + 0x20)) ≠ countSlotU256)
    (hslot_h01 : deltaSlotU256 (mem.wordAt (keyPtr.toNat + 0x80) &&& mask160)
      (mem.wordAt keyPtr.toNat) ≠
      deltaSlotU256 (mem.wordAt (keyPtr.toNat + 0x80) &&& mask160)
        (mem.wordAt (keyPtr.toNat + 0x20)))
    (hslot_c0 : deltaSlotU256 ctx.caller.toU256 (mem.wordAt keyPtr.toNat) ≠ countSlotU256)
    (hslot_c1 : deltaSlotU256 ctx.caller.toU256 (mem.wordAt (keyPtr.toNat + 0x20)) ≠ countSlotU256)
    (hslot_c01 : deltaSlotU256 ctx.caller.toU256 (mem.wordAt keyPtr.toNat) ≠
      deltaSlotU256 ctx.caller.toU256 (mem.wordAt (keyPtr.toNat + 0x20)))
    (hout_lt : ∀ c ∈ Frame.Run.calls T.run, ∀ out gasLeft sg w' sub trail,
      c.result = .ok (.success out gasLeft sg w' sub trail) → out.length < 2 ^ 63)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_179e_c21 o)
    (hst : s.stack = x0 :: x1 :: x2 :: feeDelta :: paramsPtr :: poolId :: principalDelta ::
      hdOff :: hdLen :: Bytes.toU256 [0x18, 0x4e] :: Bytes.toU256 [0x18, 0x60] ::
      feesRet :: keyPtr :: Bytes.toU256 [0x40] :: ret0 :: rest)
    (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    FinishedPred (fun out sf =>
      ∃ c ∈ Frame.Run.calls T.run,
        c.site.node.start.context = ctx ∧
        c.child.message.kind = .call ∧
        c.child.message.context.isStatic = ctx.isStatic ∧
        c.child.message.context.caller = ctx.recipient ∧
        c.child.message.context.recipient = (mem.wordAt (keyPtr.toNat + 0x80)).toAddress ∧
        c.child.message.context.value = 0 ∧
        4 ≤ c.child.message.context.calldata.length ∧
        Blanc.Chain.calldataSelector c.child.message.context.calldata = V4.selAfterAdd ∧
        c.child.enteredWorld = w0 ∧
        ∃ c_out gasLeft sg w' sub trail,
          c.result = .ok (.success c_out gasLeft sg w' sub trail) ∧
          0x20 ≤ c_out.length ∧
          ∃ totalDelta hookDelta callerDelta : U256,
            (∀ i : Fin 2, V4.balanceDeltaPart feeDelta.toNat i +
              V4.balanceDeltaPart principalDelta.toNat i = V4.balanceDeltaPart totalDelta.toNat i) ∧
            (∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i +
              V4.balanceDeltaPart callerDelta.toNat i = V4.balanceDeltaPart totalDelta.toNat i) ∧
            sf.world.state = w'.state ∧
            (∀ a, a ≠ ctx.recipient → sf.world.transientStorage.getD a .empty =
              w'.transientStorage.getD a .empty) ∧
            out = callerDelta.toBytes ++ feesRet.toBytes) o := by
  have hpow63 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  have hpow64 : (2 : Nat) ^ 64 < 2 ^ 256 := by decide
  have h40_w : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
  have h80_w : (Bytes.toU256 [0x80]).toNat = 0x80 := by decide
  have h20_w : (Bytes.toU256 [0x20]).toNat = 0x20 := by decide
  have h60_w : (Bytes.toU256 [0x60]).toNat = 0x60 := by decide
  have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
  have hm128 : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff] = mask128Word := rfl
  dsimp only [t_179e_c21] at hs
  step_hook_all
  have hcert160 : cert.prog[160]? = some t_3785_c160 := rfl
  apply runp_callNext_fin hs hst hm hw
  · intro s₁ g o_k hg hst₁ hm₁ hw₁ hs₁
    rw [hcert160] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact c160_toInt128_spec hs₁ hst₁ hm₁ hw₁
  · intro s₁ s₂ _ _ _ ⟨hst, hm, hw, hc0_se⟩ hs
    dsimp only [t_17b5_c21] at hs
    step_hook_all
    norm_stack_runp hst
    apply runp_callNext_fin hs hst hm hw
    · intro s₃ g o_k hg hst₃ hm₃ hw₃ hs₃
      rw [hcert160] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c160_toInt128_spec hs₃ hst₃ hm₃ hw₃
    · intro s₃ s₄ _ _ _ ⟨hst, hm, hw, hc1_se⟩ hs
      dsimp only [t_17c4_c21] at hs
      step_hook_all
      norm_stack_runp hst
      set fmp0 := mem.wordAt 0x40
      have hkey80 : (keyPtr + Bytes.toU256 [0x80]).toNat = keyPtr.toNat + 0x80 := by
        rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h80_w]; omega), h80_w]
      have hfmp40_w : (fmp0 + Bytes.toU256 [0x40]).toNat = fmp0.toNat + 0x40 := by
        rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h40_w]; omega), h40_w]
      have hfmp60_w : (fmp0 + Bytes.toU256 [0x60]).toNat = fmp0.toNat + 0x60 := by
        rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h60_w]; omega), h60_w]
      have hfmp20_w : (fmp0 + Bytes.toU256 [0x20]).toNat = fmp0.toNat + 0x20 := by
        rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h20_w]; omega), h20_w]
      rw [h40_w] at hst
      set totalDelta :=
        (((feeDelta.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat +
            principalDelta.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat) <<<
            (Bytes.toU256 [0x80]).toNat) |||
          (((Bytes.toU256 [0x0f]).signextend feeDelta +
            (Bytes.toU256 [0x0f]).signextend principalDelta) &&& mask128Word))
      have htot_eq :
          (((feeDelta.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat +
              principalDelta.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat) <<<
              (Bytes.toU256 [0x80]).toNat) |||
            (((Bytes.toU256 [0x0f]).signextend feeDelta +
              (Bytes.toU256 [0x0f]).signextend principalDelta) &&&
              Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
                0xff, 0xff, 0xff, 0xff, 0xff])) = totalDelta := rfl
      have htot_parts :
          ∀ i : Fin 2, V4.balanceDeltaPart feeDelta.toNat i +
            V4.balanceDeltaPart principalDelta.toNat i = V4.balanceDeltaPart totalDelta.toNat i := by
        intro i
        have hc0 := isSignExt128_of_signextend15 hc0_se
        have hc1 := isSignExt128_of_signextend15 hc1_se
        have ha0 := isSignExt128_sar128 feeDelta
        have hb0 := isSignExt128_sar128 principalDelta
        have ha1 := isSignExt128_signextend15 feeDelta
        have hb1 := isSignExt128_signextend15 principalDelta
        have htd : totalDelta = ((feeDelta.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat +
            principalDelta.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat).2,
            ((Bytes.toU256 [0x0f]).signextend feeDelta +
            (Bytes.toU256 [0x0f]).signextend principalDelta).2) :=
          u256_shl128_or_mask128 _ _
        have htd1 : totalDelta.1 = (feeDelta.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat +
            principalDelta.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat).2 := by
          rw [htd]
        have htd2 : totalDelta.2 = ((Bytes.toU256 [0x0f]).signextend feeDelta +
            (Bytes.toU256 [0x0f]).signextend principalDelta).2 := by
          rw [htd]
        unfold V4.balanceDeltaPart
        rcases i with ⟨_ | k, hi⟩
        · simp only [Fin.zero_eta, ↓reduceIte, bits_x_128_128]
          rw [htd1]
          have hsub : principalDelta.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat =
              (feeDelta.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat +
                principalDelta.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat) -
              feeDelta.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat := by
            apply U256.toNat_inj
            rw [U256.toNat_sub, U256.toNat_add, Nat.lowBits, Nat.lowBits]
            have h1 := @U256.toNat_lt (feeDelta.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat)
            have h2 := @U256.toNat_lt (principalDelta.arithmeticShiftRight (Bytes.toU256 [0x80]).toNat)
            omega
          have hwrap := isSignExt128_sub_wrapI hc0 ha0.1 hb0.1 hsub
          rw [ha0.2, hb0.2] at hwrap
          exact hwrap
        · have hi1 : (⟨Nat.succ k, hi⟩ : Fin 2) = 1 := by
            apply Fin.ext
            dsimp only at hi ⊢
            omega
          rw [hi1]
          simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, bits_x_0_128]
          rw [htd2]
          have hsub : (Bytes.toU256 [0x0f]).signextend principalDelta =
              ((Bytes.toU256 [0x0f]).signextend feeDelta +
                (Bytes.toU256 [0x0f]).signextend principalDelta) -
              (Bytes.toU256 [0x0f]).signextend feeDelta := by
            apply U256.toNat_inj
            rw [U256.toNat_sub, U256.toNat_add, Nat.lowBits, Nat.lowBits]
            have h1 := @U256.toNat_lt ((Bytes.toU256 [0x0f]).signextend feeDelta)
            have h2 := @U256.toNat_lt ((Bytes.toU256 [0x0f]).signextend principalDelta)
            omega
          have hwrap := isSignExt128_sub_wrapI hc1 ha1.1 hb1.1 hsub
          rw [ha1.2, hb1.2] at hwrap
          exact hwrap
      have hm_below :
          ((((mem.write fmp0.toNat
                  ((Bytes.toU256 [0x02]).signextend (mem.wordAt paramsPtr.toNat)).toBytes).write
                (fmp0 + Bytes.toU256 [0x20]).toNat
                ((Bytes.toU256 [0x02]).signextend
                  (mem.wordAt (paramsPtr + Bytes.toU256 [0x20]).toNat)).toBytes).write
              (fmp0 + Bytes.toU256 [0x40]).toNat
              (mem.wordAt (paramsPtr + Bytes.toU256 [0x40]).toNat).toBytes).write
            (fmp0 + Bytes.toU256 [0x60]).toNat
            (mem.wordAt (paramsPtr + Bytes.toU256 [0x60]).toNat).toBytes).AgreeOn
            0 fmp0.toNat mem := by
        intro j _ hj
        have hf2 : fmp0.toNat ≤ (fmp0 + Bytes.toU256 [0x20]).toNat := by rw [hfmp20_w]; omega
        have hf3 : fmp0.toNat ≤ (fmp0 + Bytes.toU256 [0x40]).toNat := by rw [hfmp40_w]; omega
        have hf4 : fmp0.toNat ≤ (fmp0 + Bytes.toU256 [0x60]).toNat := by rw [hfmp60_w]; omega
        exact (Memory.byteAt_write_of_lt (lt_of_lt_of_le hj hf4)).trans
          ((Memory.byteAt_write_of_lt (lt_of_lt_of_le hj hf3)).trans
            ((Memory.byteAt_write_of_lt (lt_of_lt_of_le hj hf2)).trans
              (Memory.byteAt_write_of_lt hj)))
      have h_hooks_pre :
          ((((mem.write fmp0.toNat
                  ((Bytes.toU256 [0x02]).signextend (mem.wordAt paramsPtr.toNat)).toBytes).write
                (fmp0 + Bytes.toU256 [0x20]).toNat
                ((Bytes.toU256 [0x02]).signextend
                  (mem.wordAt (paramsPtr + Bytes.toU256 [0x20]).toNat)).toBytes).write
              (fmp0 + Bytes.toU256 [0x40]).toNat
              (mem.wordAt (paramsPtr + Bytes.toU256 [0x40]).toNat).toBytes).write
            (fmp0 + Bytes.toU256 [0x60]).toNat
            (mem.wordAt (paramsPtr + Bytes.toU256 [0x60]).toNat).toBytes).wordAt
            (keyPtr.toNat + 0x80) =
          mem.wordAt (keyPtr.toNat + 0x80) :=
        Memory.wordAt_eq_of_agreeOn (hm_below.mono (by omega) hkey.2)
      rw [hkey80, h_hooks_pre, hmask, u256_or_eq, u256_and_eq, hm128, u256_and_eq,
        u256_and_comm mask128Word, ← hm128, htot_eq] at hst
      have hcert167 : cert.prog[167]? = some t_385b_c167 := rfl
      apply runp_callNext_fin hs hst hm hw
      · intro s₅ g o_k hg hst₅ hm₅ hw₅ hs₅
        rw [hcert167] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        have hm₅_below : s₅.memory.AgreeOn 0 fmp0.toNat mem :=
          fun j hj1 hj2 => (hm₅ j).trans (hm_below j hj1 hj2)
        have hm₅_refl : s₅.memory.ByteEq s₅.memory := Memory.ByteEq.refl _
        have h_fmp_s5 : s₅.memory.wordAt 0x40 = fmp0 :=
          Memory.wordAt_eq_of_agreeOn (hm₅_below.mono (by omega) (by omega))
        have h_par40_s5 : s₅.memory.wordAt (paramsPtr.toNat + 0x40) =
            mem.wordAt (paramsPtr.toNat + 0x40) :=
          Memory.wordAt_eq_of_agreeOn (hm₅_below.mono (by omega) (by omega))
        have h167 := c167_afterAdd_spec
          (mem := s₅.memory) (w0 := w0)
          (by rw [mask160_and_toAddress]; exact hcaller)
          (by rw [h_par40_s5]; exact hliq)
          hperm
          hn
          ⟨hkey.1, by rw [h_fmp_s5]; exact hkey.2⟩
          ⟨hpar.1, by rw [h_fmp_s5]; exact hpar.2⟩
          ⟨by rw [h_fmp_s5]; exact hfmp.1, by rw [h_fmp_s5]; exact hfmp.2⟩
          hout_lt hs₅ hst₅ hm₅_refl hw₅
        exact h167.imp (Q := fun sf =>
          ∃ c ∈ Frame.Run.calls T.run,
            c.site.node.start.context = ctx ∧
            c.child.message.kind = .call ∧
            c.child.message.context.isStatic = ctx.isStatic ∧
            c.child.message.context.caller = ctx.recipient ∧
            c.child.message.context.recipient = (mem.wordAt (keyPtr.toNat + 0x80)).toAddress ∧
            c.child.message.context.value = 0 ∧
            4 ≤ c.child.message.context.calldata.length ∧
            Blanc.Chain.calldataSelector c.child.message.context.calldata = V4.selAfterAdd ∧
            c.child.enteredWorld = w0 ∧
            ∃ c_out gasLeft sg w' sub trail,
              c.result = .ok (.success c_out gasLeft sg w' sub trail) ∧
              0x20 ≤ c_out.length ∧
              ∃ hookDelta callerDelta : U256,
                (mem.wordAt (keyPtr.toNat + 0x80) &&& mask160 &&& Bytes.toU256 [0x02] = 0 → hookDelta = 0) ∧
                (mem.wordAt (keyPtr.toNat + 0x80) &&& mask160 &&& Bytes.toU256 [0x02] ≠ 0 →
                  c_out.length = 0x40 ∧ hookDelta = Bytes.toU256 (c_out.sliceD 0x20 32 0)) ∧
                (∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i +
                  V4.balanceDeltaPart callerDelta.toNat i = V4.balanceDeltaPart totalDelta.toNat i) ∧
                sf.stack = hookDelta :: callerDelta :: Bytes.toU256 [0x18, 0x60] ::
                  feesRet :: keyPtr :: Bytes.toU256 [0x40] :: ret0 :: rest ∧
                sf.world = w' ∧
                (∀ j, 0x60 ≤ j → j < fmp0.toNat → sf.memory.byteAt j = mem.byteAt j) ∧
                0x60 ≤ (sf.memory.wordAt 0x40).toNat ∧
                (sf.memory.wordAt 0x40).toNat < 2 ^ 65) fun sf
            ⟨c, hc, hctx, hk, hist, hcal, hrec, hval, h4len, h4sel, hew,
              c_out, gasLeft, sg, w', sub, trail, hres, hlen20, hookDelta, callerDelta,
              hz, hnz, hsub, hstf, hwf, hag, hfmp_lo, hfmp_hi⟩ => by
          rw [mask160_and_toAddress] at hrec
          rw [h_fmp_s5] at hag
          exact ⟨c, hc, hctx, hk, hist, hcal, hrec, hval, h4len, h4sel, hew,
            c_out, gasLeft, sg, w', sub, trail, hres, hlen20, hookDelta, callerDelta,
            hz, hnz, hsub, hstf, hwf, fun j hj1 hj2 => (hag j hj1 hj2).trans (hm₅_below j (by omega) hj2),
            hfmp_lo, hfmp_hi⟩
      · intro s₅ s₆ _ _ _ ⟨c, hc, hctx, hk, hist, hcal, hrec, hval, h4len, h4sel, hew,
            c_out, gasLeft, sg, w', sub, trail, hres, hlen20, hookDelta, callerDelta,
            _, _, hsub_cd, hst, hw, hmem_167, hfmp_lo, hfmp_hi⟩ hs
        have hm : s₆.memory.ByteEq s₆.memory := Memory.ByteEq.refl _
        dsimp only [t_184e_c21] at hs
        step_hook_all
        have h_c22_finish :
            ∀ {topWord : U256} {s_in : Frame.State} {w_in : World}
              (hw_st : w_in.state = w'.state)
              (hw_other : ∀ a, a ≠ ctx.recipient → w_in.transientStorage.getD a .empty =
                w'.transientStorage.getD a .empty)
              (hm_in : s_in.memory.AgreeOn 0x60 fmp0.toNat mem)
              (hfmp_in : 0x60 ≤ (s_in.memory.wordAt 0x40).toNat ∧
                (s_in.memory.wordAt 0x40).toNat < 2 ^ 65)
              (hs_in : SFunc.RunP (StepIn T) cert.prog ctx s_in t_1857_c22 o)
              (hst_in : s_in.stack = topWord :: keyPtr :: Bytes.toU256 [0x18, 0x60] ::
                feesRet :: callerDelta :: Bytes.toU256 [0x40] :: ret0 :: rest)
              (hw_in : s_in.world = w_in),
              FinishedPred (fun out sf =>
                ∃ c ∈ Frame.Run.calls T.run,
                  c.site.node.start.context = ctx ∧
                  c.child.message.kind = .call ∧
                  c.child.message.context.isStatic = ctx.isStatic ∧
                  c.child.message.context.caller = ctx.recipient ∧
                  c.child.message.context.recipient = (mem.wordAt (keyPtr.toNat + 0x80)).toAddress ∧
                  c.child.message.context.value = 0 ∧
                  4 ≤ c.child.message.context.calldata.length ∧
                  Blanc.Chain.calldataSelector c.child.message.context.calldata = V4.selAfterAdd ∧
                  c.child.enteredWorld = w0 ∧
                  ∃ c_out gasLeft sg w' sub trail,
                    c.result = .ok (.success c_out gasLeft sg w' sub trail) ∧
                    0x20 ≤ c_out.length ∧
                    ∃ totalDelta hookDelta callerDelta : U256,
                      (∀ i : Fin 2, V4.balanceDeltaPart feeDelta.toNat i +
                        V4.balanceDeltaPart principalDelta.toNat i =
                        V4.balanceDeltaPart totalDelta.toNat i) ∧
                      (∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i +
                        V4.balanceDeltaPart callerDelta.toNat i =
                        V4.balanceDeltaPart totalDelta.toNat i) ∧
                      sf.world.state = w'.state ∧
                      (∀ a, a ≠ ctx.recipient → sf.world.transientStorage.getD a .empty =
                        w'.transientStorage.getD a .empty) ∧
                      out = callerDelta.toBytes ++ feesRet.toBytes) o := by
          intro _ s_in w_in hw_st hw_other hm_in hfmp_in hs hst hw
          have hm : s_in.memory.ByteEq s_in.memory := Memory.ByteEq.refl _
          dsimp only [t_1857_c22] at hs
          step_hook_all
          have hk0_eq : s_in.memory.wordAt keyPtr.toNat = mem.wordAt keyPtr.toNat :=
            Memory.wordAt_eq_of_agreeOn (hm_in.mono hkey.1 (by omega))
          have hk20_eq : s_in.memory.wordAt (keyPtr.toNat + 0x20) =
              mem.wordAt (keyPtr.toNat + 0x20) :=
            Memory.wordAt_eq_of_agreeOn (hm_in.mono (by omega) (by omega))
          have hcert157 : cert.prog[157]? = some t_3652_c157 := rfl
          apply runp_callNext_fin hs hst hm hw
          · intro s₇ g o_k hg hst₇ hm₇ hw₇ hs₇
            rw [hcert157] at hg
            obtain ⟨rfl⟩ := Option.some.inj hg
            have hm₇_refl : s₇.memory.ByteEq s₇.memory := Memory.ByteEq.refl _
            exact c157_accountPoolBalanceDelta_spec (mem := s₇.memory) (w0 := w_in)
              ⟨by omega, by omega⟩
              (by rw [Memory.wordAt_eq_of_byteEq hm₇, hk0_eq]; exact hslot_c0)
              (by rw [Memory.wordAt_eq_of_byteEq hm₇, hk20_eq]; exact hslot_c1)
              (by rw [Memory.wordAt_eq_of_byteEq hm₇, Memory.wordAt_eq_of_byteEq hm₇, hk0_eq, hk20_eq]; exact hslot_c01)
              hs₇ hst₇ hm₇_refl hw₇
          · intro s₇ s₈ _ hm₇ _ ⟨hst, hmem_157, hwst_157, hother_157, _, _, _⟩ hs
            have hm : s₈.memory.ByteEq s₈.memory := Memory.ByteEq.refl _
            have hw : s₈.world = s₈.world := rfl
            dsimp only [t_1860_c22] at hs
            step_hook_all
            norm_stack_runp hst
            have h40_eq_8 : s₈.memory.wordAt 0x40 = s_in.memory.wordAt 0x40 :=
              Memory.wordAt_eq_of_agreeOn (fun j hj1 _ => (hmem_157 j hj1).trans (hm₇ j))
            set retPtr := s_in.memory.wordAt 0x40
            rw [h40_w, h40_eq_8] at hst hm
            have hret20 : (retPtr + Bytes.toU256 [0x20]).toNat = retPtr.toNat + 0x20 := by
              rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by rw [h20_w]; omega), h20_w]
            refine runp_last_return_fin (fun sf hwf => ?_) hs hst hm hw
            have hout_bytes :
                ((s₈.memory.write retPtr.toNat callerDelta.toBytes |>.write
                    (retPtr + Bytes.toU256 [0x20]).toNat feesRet.toBytes).read
                    retPtr.toNat (Bytes.toU256 [0x40]).toNat).1 =
                  callerDelta.toBytes ++ feesRet.toBytes := by
              rw [hret20, show (Bytes.toU256 [0x40]).toNat = 0x40 from by decide,
                show (0x40 : Nat) = 32 + 32 by decide, Memory.read_append]
              have hr1 : ((s₈.memory.write retPtr.toNat callerDelta.toBytes |>.write
                  (retPtr.toNat + 0x20) feesRet.toBytes).read retPtr.toNat 32).1 =
                  callerDelta.toBytes := by
                have hag :
                    (s₈.memory.write retPtr.toNat callerDelta.toBytes |>.write
                      (retPtr.toNat + 0x20) feesRet.toBytes).AgreeOn
                      retPtr.toNat (retPtr.toNat + 32)
                      (s₈.memory.write retPtr.toNat callerDelta.toBytes) :=
                  Memory.agreeOn_write_of_disjoint _ _ _ _ _ (Or.inr (le_refl _))
                rw [Memory.read_eq_of_agreeOn hag, show (32 : Nat) = callerDelta.toBytes.length from rfl,
                  Memory.read_write_exact]
              have hr2 : ((s₈.memory.write retPtr.toNat callerDelta.toBytes |>.write
                  (retPtr.toNat + 0x20) feesRet.toBytes).read (retPtr.toNat + 32) 32).1 =
                  feesRet.toBytes := by
                rw [show retPtr.toNat + 32 = retPtr.toNat + 0x20 from rfl,
                  show (32 : Nat) = feesRet.toBytes.length from rfl, Memory.read_write_exact]
              rw [hr1, hr2]
            rw [hout_bytes]
            exact ⟨c, hc, hctx, hk, hist, hcal, hrec, hval, h4len, h4sel, hew,
              c_out, gasLeft, sg, w', sub, trail, hres, hlen20, totalDelta, hookDelta, callerDelta,
              htot_parts, hsub_cd, (congrArg World.state hwf).trans (hwst_157.trans hw_st),
              fun a ha => by rw [hwf]; exact (hother_157 a ha).trans (hw_other a ha), rfl⟩
        apply runp_branch hs hst hm hw
        · intro s_0 _ hs hst hm hw
          exact h_c22_finish rfl (fun _ _ => rfl)
            (fun j hj1 hj2 => (hm j).trans (hmem_167 j hj1 hj2))
            ⟨by rw [Memory.wordAt_eq_of_byteEq hm]; exact hfmp_lo,
             by rw [Memory.wordAt_eq_of_byteEq hm]; exact hfmp_hi⟩
            hs hst hw
        · intro s_nz _ hs hst hm hw
          dsimp only [t_186c_c21] at hs
          step_hook_all
          norm_stack_runp hst
          have hmem_s6 : s₆.memory.AgreeOn 0x60 fmp0.toNat mem := hmem_167
          have h_hooks_s6 : s₆.memory.wordAt (keyPtr + Bytes.toU256 [0x80]).toNat =
              mem.wordAt (keyPtr.toNat + 0x80) := by
            rw [hkey80]
            exact Memory.wordAt_eq_of_agreeOn (hmem_s6.mono (by omega) hkey.2)
          have hk0_s6 : s₆.memory.wordAt keyPtr.toNat = mem.wordAt keyPtr.toNat :=
            Memory.wordAt_eq_of_agreeOn (hmem_s6.mono hkey.1 (by omega))
          have hk20_s6 : s₆.memory.wordAt (keyPtr.toNat + 0x20) =
              mem.wordAt (keyPtr.toNat + 0x20) :=
            Memory.wordAt_eq_of_agreeOn (hmem_s6.mono (by omega) (by omega))
          rw [h_hooks_s6, hmask, u256_and_eq] at hst
          have hcert157 : cert.prog[157]? = some t_3652_c157 := rfl
          apply runp_callNext_fin hs hst hm hw
          · intro s₇ g o_k hg hst₇ hm₇ hw₇ hs₇
            rw [hcert157] at hg
            obtain ⟨rfl⟩ := Option.some.inj hg
            have hm₇_refl : s₇.memory.ByteEq s₇.memory := Memory.ByteEq.refl _
            exact c157_accountPoolBalanceDelta_spec (mem := s₇.memory) (w0 := w')
              ⟨by omega, by omega⟩
              (by rw [Memory.wordAt_eq_of_byteEq hm₇, hk0_s6]; exact hslot_h0)
              (by rw [Memory.wordAt_eq_of_byteEq hm₇, hk20_s6]; exact hslot_h1)
              (by rw [Memory.wordAt_eq_of_byteEq hm₇, Memory.wordAt_eq_of_byteEq hm₇, hk0_s6, hk20_s6]; exact hslot_h01)
              hs₇ hst₇ hm₇_refl hw₇
          · intro s₇ s₈ _ hm₇ _ ⟨hst, hmem_157, hwst_157, hother_157, _, _, _⟩ hs
            have hm : s₈.memory.ByteEq s₈.memory := Memory.ByteEq.refl _
            have hw : s₈.world = s₈.world := rfl
            dsimp only [t_1892_c21] at hs
            step_hook_all
            apply runp_jump hs hst hm hw
            intro s₉ g hg hs hst hm hw
            have hcert22 : cert.prog[22]? = some t_1857_c22 := rfl
            rw [hcert22] at hg
            obtain ⟨rfl⟩ := Option.some.inj hg
            have hmem_s9 : s₉.memory.AgreeOn 0x60 fmp0.toNat mem :=
              fun j hj1 hj2 => (hm j).trans ((hmem_157 j (by omega)).trans ((hm₇ j).trans (hmem_s6 j hj1 hj2)))
            have h40_s9 : s₉.memory.wordAt 0x40 = s₆.memory.wordAt 0x40 :=
              Memory.wordAt_eq_of_agreeOn (fun j hj1 _ => (hm j).trans ((hmem_157 j hj1).trans (hm₇ j)))
            exact h_c22_finish hwst_157 hother_157 hmem_s9
              ⟨by rw [h40_s9]; exact hfmp_lo,
               by rw [h40_s9]; exact hfmp_hi⟩
              hs hst hw

/-- **After-add hook boundary accounting & `CL.Model` preservation theorem (`c21`/`c22`)**:
Given a stopping `SFunc.RunP` trace from `t_179e_c21` whose pool position modification satisfies
`modifyLiquidity`, whose child hook call (`afterAddLiquidity`) satisfies `ChildAccountingRule`
and preserves pool state refinement, both:
1. `SliceLedger.Inv` is preserved across suspension (`L_pre`), the hook call (`L_after`), and the
   post-hook split `hookDelta + callerDelta = totalDelta = -c_mod.amount i` (`L_post`); and
2. `Blanc.CL.Model.Refines` and `claims_le_potential` hold for `worldPoolStore` on `sf.world`. -/
theorem c21_afterAdd_hook_boundary_preserves_inv {T : Frame.Run.Node} {ctx : CallContext}
    {s : Frame.State} {out : Bytes} {sf : Frame.State}
    {K : Type} [Blanc.CL.Model.PositionKey K] [DecidableEq K]
    {mPool mPool' : Blanc.CL.Model.Pool K} {k : K} {d : Int} {c_mod : Blanc.CL.Model.Charge}
    (wf : Blanc.CL.Model.WellFormed mPool)
    (hmod : Blanc.CL.Model.modifyLiquidity mPool k d = some (mPool', c_mod))
    (i : Fin 2) {tok : Address} {R : Token.Reader tok}
    {w_in : World} {L : SliceLedger} {O_rest : ℚ}
    (hO : L.O = O_rest + mPool.potential i)
    (hinv : L.Inv tok R w_in)
    (hbal_pre : R.bal s.world manager = R.bal w_in manager)
    (hsync_pre : syncedCurrency s.world = tok →
      syncedCurrency w_in = tok ∧ syncedReserve s.world = syncedReserve w_in)
    {x0 x1 x2 feeDelta paramsPtr poolId principalDelta hdOff hdLen feesRet keyPtr ret0 : U256}
    {rest : List U256} {mem : Memory}
    (hcaller : ctx.caller ≠ (mem.wordAt (keyPtr.toNat + 0x80)).toAddress)
    (hliq : (mem.wordAt (paramsPtr.toNat + 0x40)).SignedGt 0)
    (hperm : mem.wordAt (keyPtr.toNat + 0x80) &&& mask160 &&& Bytes.toU256 [0x04, 0x00] ≠ 0)
    (hn : ctx.block.rules.stateGas = none)
    (hkey : 0x60 ≤ keyPtr.toNat ∧ keyPtr.toNat + 0xa0 ≤ (mem.wordAt 0x40).toNat)
    (hpar : 0x60 ≤ paramsPtr.toNat ∧ paramsPtr.toNat + 0x80 ≤ (mem.wordAt 0x40).toNat)
    (hfmp : 0x60 ≤ (mem.wordAt 0x40).toNat ∧
      (mem.wordAt 0x40).toNat + 0x260 + hdLen.toNat < 2 ^ 63)
    (hslot_h0 : deltaSlotU256 (mem.wordAt (keyPtr.toNat + 0x80) &&& mask160)
      (mem.wordAt keyPtr.toNat) ≠ countSlotU256)
    (hslot_h1 : deltaSlotU256 (mem.wordAt (keyPtr.toNat + 0x80) &&& mask160)
      (mem.wordAt (keyPtr.toNat + 0x20)) ≠ countSlotU256)
    (hslot_h01 : deltaSlotU256 (mem.wordAt (keyPtr.toNat + 0x80) &&& mask160)
      (mem.wordAt keyPtr.toNat) ≠
      deltaSlotU256 (mem.wordAt (keyPtr.toNat + 0x80) &&& mask160)
        (mem.wordAt (keyPtr.toNat + 0x20)))
    (hslot_c0 : deltaSlotU256 ctx.caller.toU256 (mem.wordAt keyPtr.toNat) ≠ countSlotU256)
    (hslot_c1 : deltaSlotU256 ctx.caller.toU256 (mem.wordAt (keyPtr.toNat + 0x20)) ≠ countSlotU256)
    (hslot_c01 : deltaSlotU256 ctx.caller.toU256 (mem.wordAt keyPtr.toNat) ≠
      deltaSlotU256 ctx.caller.toU256 (mem.wordAt (keyPtr.toNat + 0x20)))
    (hout_lt : ∀ c ∈ Frame.Run.calls T.run, ∀ c_out gasLeft sg w' sub trail,
      c.result = .ok (.success c_out gasLeft sg w' sub trail) → c_out.length < 2 ^ 63)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_179e_c21 (.halted (.finished out sf)))
    (hst : s.stack = x0 :: x1 :: x2 :: feeDelta :: paramsPtr :: poolId :: principalDelta ::
      hdOff :: hdLen :: Bytes.toU256 [0x18, 0x4e] :: Bytes.toU256 [0x18, 0x60] ::
      feesRet :: keyPtr :: Bytes.toU256 [0x40] :: ret0 :: rest)
    (hm : s.memory.ByteEq mem)
    (hcharge_tot : V4.balanceDeltaPart feeDelta.toNat i +
      V4.balanceDeltaPart principalDelta.toNat i = -c_mod.amount i)
    (hchild : ∀ c ∈ Frame.Run.calls T.run,
      c.child.message.context.caller = ctx.recipient →
      c.child.message.context.recipient = (mem.wordAt (keyPtr.toNat + 0x80)).toAddress →
      Blanc.Chain.calldataSelector c.child.message.context.calldata = V4.selAfterAdd →
      c.child.enteredWorld = s.world →
      ∃ L_after,
        ChildAccountingRule tok R s.world
          { L with O := O_rest + mPool'.potential i, U := L.U - c_mod.amount i }
          c.result (callResultWorld c) L_after ∧
        (syncedCurrency sf.world = tok →
          syncedCurrency (callResultWorld c) = tok ∧
          syncedReserve sf.world = syncedReserve (callResultWorld c)))
    (hmPool_key : V4.PoolKey)
    {sV4 : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    (hsV4_ref : ∀ w',
      (∃ c ∈ Frame.Run.calls T.run, callResultWorld c = w') →
      Blanc.CL.Model.Refines (worldPoolStore w' hmPool_key) sV4) :
    ∃ c ∈ Frame.Run.calls T.run,
      ∃ hookDelta callerDelta : Int,
        ∃ L_after : SliceLedger,
          let L_pre := { L with O := O_rest + mPool'.potential i, U := L.U - c_mod.amount i }
          let L_post := { L_after with
            D := L_after.D + hookDelta + callerDelta
            U := L_after.U + c_mod.amount i }
          L_pre.Inv tok R s.world ∧
          L_after.Inv tok R (callResultWorld c) ∧
          L_post.Inv tok R sf.world ∧
          L_post.U = L.U ∧
          Blanc.CL.Model.Refines (worldPoolStore sf.world hmPool_key) sV4 := by
  have hfin := c21_afterAdd_bytecode_spec hcaller hliq hperm hn hkey hpar hfmp
    hslot_h0 hslot_h1 hslot_h01 hslot_c0 hslot_c1 hslot_c01 hout_lt hs hst hm rfl
  obtain ⟨c, hc, _, _, _, hcal, hrec, _, _, h4sel, hew,
      c_out, gasLeft, sg, w', sub, trail, hres, _, totalDelta, hookDelta, callerDelta,
      htot, hsub, hwf_st, _, _⟩ := hfin
  obtain ⟨L_after, hchild_rule, hsync_post⟩ := hchild c hc hcal hrec h4sel hew
  have hres_world : callResultWorld c = w' := by
    unfold callResultWorld
    rw [hres]
  rw [hres_world] at hchild_rule hsync_post
  have hres_ok : ∃ r : Frame.Result, c.result = .ok r :=
    ⟨.success c_out gasLeft sg w' sub trail, hres⟩
  have hsum_delta : V4.balanceDeltaPart hookDelta.toNat i +
      V4.balanceDeltaPart callerDelta.toNat i = -c_mod.amount i := by
    rw [hsub i, ← htot i]
    exact hcharge_tot
  have hbal_post : R.bal sf.world manager = R.bal w' manager :=
    congrFun (R.loc sf.world w' (fun _ _ _ => by rw [hwf_st])) manager
  obtain ⟨hpre, hafter, _, hpost, hUpost⟩ :=
    afterAdd_hook_boundary_preserves_inv wf hmod i hO hinv hbal_pre hsync_pre
      hres_ok hchild_rule (V4.balanceDeltaPart hookDelta.toNat i)
      (V4.balanceDeltaPart callerDelta.toNat i) hsum_delta hbal_post hsync_post
  have href_w' := hsV4_ref w' ⟨c, hc, hres_world⟩
  have href_sf : Blanc.CL.Model.Refines (worldPoolStore sf.world hmPool_key) sV4 := by
    rw [worldPoolStore_eq_of_storage_eq hmPool_key (congrArg (fun st => (st.get manager).storage) hwf_st)]
    exact href_w'
  refine ⟨c, hc, V4.balanceDeltaPart hookDelta.toNat i,
    V4.balanceDeltaPart callerDelta.toNat i, L_after, hpre, ?_, hpost, hUpost, href_sf⟩
  rw [hres_world]
  exact hafter

/-- **Concrete multi-step composition (`afterAdd` + ERC-20 `sync` + ERC-20 `settle` + rollback + J1)**:
Combines:
1. Hook commit & resumption (`c21_afterAdd_hook_boundary_preserves_inv`): updates ledger `O`,
   suspends & restores `U = L.U`, posts `hookDelta + callerDelta = -c_mod.amount i` preserving I1 & I2
   and `Blanc.CL.Model.Refines` (while any hook revert reverts `c21` via `c139`/`c195`).
2. Subsequent ERC-20 `sync` (`frame_sync_erc20_preserves_inv`) and ERC-20 `settle`
   (`frame_settle_erc20_preserves_inv`), preserving I1 & I2 all the way through final settlement
   with J1 delta conservation `L_final.D = L_afterAdd.D + ((R.bal w_settle manager : Int) - syncedReserve)`. -/
theorem afterAdd_composed_with_sync_settle_rollback_j1
    {K : Type} [Blanc.CL.Model.PositionKey K] [DecidableEq K]
    {mPool mPool' : Blanc.CL.Model.Pool K} {k : K} {d : Int} {c_mod : Blanc.CL.Model.Charge}
    (wf : Blanc.CL.Model.WellFormed mPool)
    (hmod : Blanc.CL.Model.modifyLiquidity mPool k d = some (mPool', c_mod))
    (i : Fin 2) {tok : Address} {R : Token.Reader tok}
    {w_in : World} {L : SliceLedger} {O_rest : ℚ}
    (hO : L.O = O_rest + mPool.potential i)
    (hinv : L.Inv tok R w_in)
    {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State} {out : Bytes} {sf : Frame.State}
    (hbal_pre : R.bal s.world manager = R.bal w_in manager)
    (hsync_pre : syncedCurrency s.world = tok →
      syncedCurrency w_in = tok ∧ syncedReserve s.world = syncedReserve w_in)
    {x0 x1 x2 feeDelta paramsPtr poolId principalDelta hdOff hdLen feesRet keyPtr ret0 : U256}
    {rest : List U256} {mem : Memory}
    (hcaller : ctx.caller ≠ (mem.wordAt (keyPtr.toNat + 0x80)).toAddress)
    (hliq : (mem.wordAt (paramsPtr.toNat + 0x40)).SignedGt 0)
    (hperm : mem.wordAt (keyPtr.toNat + 0x80) &&& mask160 &&& Bytes.toU256 [0x04, 0x00] ≠ 0)
    (hn : ctx.block.rules.stateGas = none)
    (hkey : 0x60 ≤ keyPtr.toNat ∧ keyPtr.toNat + 0xa0 ≤ (mem.wordAt 0x40).toNat)
    (hpar : 0x60 ≤ paramsPtr.toNat ∧ paramsPtr.toNat + 0x80 ≤ (mem.wordAt 0x40).toNat)
    (hfmp : 0x60 ≤ (mem.wordAt 0x40).toNat ∧
      (mem.wordAt 0x40).toNat + 0x260 + hdLen.toNat < 2 ^ 63)
    (hslot_h0 : deltaSlotU256 (mem.wordAt (keyPtr.toNat + 0x80) &&& mask160)
      (mem.wordAt keyPtr.toNat) ≠ countSlotU256)
    (hslot_h1 : deltaSlotU256 (mem.wordAt (keyPtr.toNat + 0x80) &&& mask160)
      (mem.wordAt (keyPtr.toNat + 0x20)) ≠ countSlotU256)
    (hslot_h01 : deltaSlotU256 (mem.wordAt (keyPtr.toNat + 0x80) &&& mask160)
      (mem.wordAt keyPtr.toNat) ≠
      deltaSlotU256 (mem.wordAt (keyPtr.toNat + 0x80) &&& mask160)
        (mem.wordAt (keyPtr.toNat + 0x20)))
    (hslot_c0 : deltaSlotU256 ctx.caller.toU256 (mem.wordAt keyPtr.toNat) ≠ countSlotU256)
    (hslot_c1 : deltaSlotU256 ctx.caller.toU256 (mem.wordAt (keyPtr.toNat + 0x20)) ≠ countSlotU256)
    (hslot_c01 : deltaSlotU256 ctx.caller.toU256 (mem.wordAt keyPtr.toNat) ≠
      deltaSlotU256 ctx.caller.toU256 (mem.wordAt (keyPtr.toNat + 0x20)))
    (hout_lt : ∀ c ∈ Frame.Run.calls T.run, ∀ c_out gasLeft sg w' sub trail,
      c.result = .ok (.success c_out gasLeft sg w' sub trail) → c_out.length < 2 ^ 63)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_179e_c21 (.halted (.finished out sf)))
    (hst : s.stack = x0 :: x1 :: x2 :: feeDelta :: paramsPtr :: poolId :: principalDelta ::
      hdOff :: hdLen :: Bytes.toU256 [0x18, 0x4e] :: Bytes.toU256 [0x18, 0x60] ::
      feesRet :: keyPtr :: Bytes.toU256 [0x40] :: ret0 :: rest)
    (hm : s.memory.ByteEq mem)
    (hcharge_tot : V4.balanceDeltaPart feeDelta.toNat i +
      V4.balanceDeltaPart principalDelta.toNat i = -c_mod.amount i)
    (hchild : ∀ c ∈ Frame.Run.calls T.run,
      c.child.message.context.caller = ctx.recipient →
      c.child.message.context.recipient = (mem.wordAt (keyPtr.toNat + 0x80)).toAddress →
      Blanc.Chain.calldataSelector c.child.message.context.calldata = V4.selAfterAdd →
      c.child.enteredWorld = s.world →
      ∃ L_after,
        ChildAccountingRule tok R s.world
          { L with O := O_rest + mPool'.potential i, U := L.U - c_mod.amount i }
          c.result (callResultWorld c) L_after ∧
        (syncedCurrency sf.world = tok →
          syncedCurrency (callResultWorld c) = tok ∧
          syncedReserve sf.world = syncedReserve (callResultWorld c)))
    (hmPool_key : V4.PoolKey)
    {sV4 : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    (hsV4_ref : ∀ w',
      (∃ c ∈ Frame.Run.calls T.run, callResultWorld c = w') →
      Blanc.CL.Model.Refines (worldPoolStore w' hmPool_key) sV4)
    {r_sync r_settle : Frame.Running} {out_sync out_settle : Bytes} {sf_sync sf_settle : Frame.State}
    (t_sync : Frame.Run r_sync (.exit (.ok (.finished out_sync sf_sync))))
    (hcode_sync : r_sync.context.code = code) (hpc_sync : r_sync.pc = 0)
    (hw_sync_in : r_sync.state.world = sf.world)
    (htok_sync : (Bytes.toU256 (r_sync.context.calldata.sliceD 0x04 32 0)).toAddress = tok)
    (hctx_sync : r_sync.context.recipient = manager) (hn_sync : r_sync.context.block.rules.stateGas = none)
    (hall_sync : AllStaticWorldPreserved ⟨r_sync, .ok (.finished out_sync sf_sync), t_sync⟩)
    (hcd_sync : 0x24 ≤ r_sync.context.calldata.length ∧ r_sync.context.calldata.length < 2 ^ 128)
    (hsel_sync :
      (Bytes.toU256 (r_sync.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) =
        Bytes.toU256 [0xa5, 0x84, 0x11, 0x94])
    (htok_sync_nz : Bytes.toU256 (r_sync.context.calldata.sliceD 0x04 32 0) &&& mask160 ≠ 0)
    (hst_sync : r_sync.state.stack = []) (hm_sync : r_sync.state.memory.ByteEq Memory.empty)
    (hq_sync : ∀ c ∈ Frame.Run.calls t_sync,
      c.child.message.context.isStatic = true →
      c.child.message.context.recipient =
        (Bytes.toU256 (r_sync.context.calldata.sliceD 0x04 32 0)).toAddress →
      Blanc.Chain.calldataSelector c.child.message.context.calldata = Blanc.Chain.selBalanceOf →
      Blanc.Chain.calldataWord c.child.message.context.calldata 0 = manager.toU256.toNat →
      c.child.enteredWorld = r_sync.state.world →
      ∀ bal : U256, Blanc.Chain.decodedWord? c.result = some bal.toNat →
        bal.toNat = R.bal r_sync.state.world manager)
    (t_settle : Frame.Run r_settle (.exit (.ok (.finished out_settle sf_settle))))
    (hcode_settle : r_settle.context.code = code) (hpc_settle : r_settle.pc = 0)
    (hw_settle_in : r_settle.state.world = sf_sync.world)
    (htok_settle : ((r_settle.state.world.transientStorage.getD manager .empty).get
      syncedCurrencySlotU256).toAddress = tok)
    (hctx_settle : r_settle.context.recipient = manager)
    (hn_settle : r_settle.context.block.rules.stateGas = none)
    (hall_settle : AllStaticWorldPreserved ⟨r_settle, .ok (.finished out_settle sf_settle), t_settle⟩)
    (hcd_settle : 4 ≤ r_settle.context.calldata.length ∧ r_settle.context.calldata.length < 2 ^ 128)
    (hsel_settle :
      (Bytes.toU256 (r_settle.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat) =
        Bytes.toU256 [0x11, 0xda, 0x60, 0xb4])
    (hunl_settle : V4.Unlocked r_settle.state.world)
    (htok_settle_nz :
      ((r_settle.state.world.transientStorage.getD manager .empty).get syncedCurrencySlotU256) &&&
        mask160 ≠ 0)
    (hslot_cnt :
      deltaSlotU256 r_settle.context.caller.toU256
          ((r_settle.state.world.transientStorage.getD manager .empty).get syncedCurrencySlotU256) ≠
        countSlotU256)
    (hslot_sc :
      deltaSlotU256 r_settle.context.caller.toU256
          ((r_settle.state.world.transientStorage.getD manager .empty).get syncedCurrencySlotU256) ≠
        syncedCurrencySlotU256)
    (hst_settle : r_settle.state.stack = []) (hm_settle : r_settle.state.memory.ByteEq Memory.empty)
    (hq_settle : ∀ c ∈ Frame.Run.calls t_settle,
      c.child.message.context.isStatic = true →
      c.child.message.context.recipient =
        ((r_settle.state.world.transientStorage.getD manager .empty).get
          syncedCurrencySlotU256).toAddress →
      Blanc.Chain.calldataSelector c.child.message.context.calldata = Blanc.Chain.selBalanceOf →
      Blanc.Chain.calldataWord c.child.message.context.calldata 0 = manager.toU256.toNat →
      c.child.enteredWorld = r_settle.state.world →
      ∀ bal : U256, Blanc.Chain.decodedWord? c.result = some bal.toNat →
        bal.toNat = R.bal r_settle.state.world manager) :
    ∃ hookDelta callerDelta : Int,
      ∃ L_after : SliceLedger,
        let L_post := { L_after with
          D := L_after.D + hookDelta + callerDelta
          U := L_after.U + c_mod.amount i }
        L_post.Inv tok R sf.world ∧
        L_post.Inv tok R sf_sync.world ∧
        { L_post with D := L_post.D +
          ((R.bal sf_sync.world manager : Int) - (V4.syncedReserve sf_sync.world : Int)) }.Inv
          tok R sf_settle.world ∧
        Blanc.CL.Model.Refines (worldPoolStore sf.world hmPool_key) sV4 := by
  obtain ⟨_, _, hookDelta, callerDelta, L_after, _, _, hpost, _, href⟩ :=
    c21_afterAdd_hook_boundary_preserves_inv wf hmod i hO hinv hbal_pre hsync_pre
      hcaller hliq hperm hn hkey hpar hfmp hslot_h0 hslot_h1 hslot_h01
      hslot_c0 hslot_c1 hslot_c01 hout_lt hs hst hm hcharge_tot hchild
      hmPool_key hsV4_ref
  subst htok_sync
  have hsync_inv :
      { L_after with
        D := L_after.D + hookDelta + callerDelta
        U := L_after.U + c_mod.amount i }.Inv
      (Bytes.toU256 (r_sync.context.calldata.sliceD 0x04 32 0)).toAddress R sf_sync.world :=
    frame_sync_erc20_preserves_inv t_sync hcode_sync hpc_sync (by rw [hw_sync_in]; exact hpost)
      hctx_sync hn_sync hall_sync hcd_sync hsel_sync htok_sync_nz hst_sync hm_sync hq_sync
  have hsettle_inv :
      { L_after with
        D := L_after.D + hookDelta + callerDelta +
          ((R.bal sf_sync.world manager : Int) - (V4.syncedReserve sf_sync.world : Int)),
        U := L_after.U + c_mod.amount i }.Inv
        (Bytes.toU256 (r_sync.context.calldata.sliceD 0x04 32 0)).toAddress R sf_settle.world := by
    have hstep :
        ∀ (a : Address) (Ra : Token.Reader a),
          ((r_settle.state.world.transientStorage.getD manager .empty).get
            syncedCurrencySlotU256).toAddress = a →
          { L_after with
            D := L_after.D + hookDelta + callerDelta,
            U := L_after.U + c_mod.amount i }.Inv a Ra r_settle.state.world →
          (∀ c ∈ Frame.Run.calls t_settle,
            c.child.message.context.isStatic = true →
            c.child.message.context.recipient = a →
            Blanc.Chain.calldataSelector c.child.message.context.calldata = Blanc.Chain.selBalanceOf →
            Blanc.Chain.calldataWord c.child.message.context.calldata 0 = manager.toU256.toNat →
            c.child.enteredWorld = r_settle.state.world →
            ∀ bal : U256, Blanc.Chain.decodedWord? c.result = some bal.toNat →
              bal.toNat = Ra.bal r_settle.state.world manager) →
          { L_after with
            D := L_after.D + hookDelta + callerDelta +
              ((Ra.bal r_settle.state.world manager : Int) - (V4.syncedReserve r_settle.state.world : Int)),
            U := L_after.U + c_mod.amount i }.Inv a Ra sf_settle.world := by
      rintro _ Ra rfl hinv_a hq_a
      exact frame_settle_erc20_preserves_inv t_settle hcode_settle hpc_settle hinv_a
        hctx_settle hn_settle hall_settle hcd_settle hsel_settle hunl_settle htok_settle_nz
        hslot_cnt hslot_sc hst_settle hm_settle hq_a
    have hres := hstep _ R htok_settle (by rw [hw_settle_in]; exact hsync_inv)
      (by rw [htok_settle] at hq_settle; exact hq_settle)
    rw [hw_settle_in] at hres
    exact hres
  exact ⟨hookDelta, callerDelta, L_after, hpost, hsync_inv, hsettle_inv, href⟩

end Blanc.Lift.UniswapV4.PoolManager
