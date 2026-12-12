import Blanc.Composition.Uniswap.V4.Withdrawal
import Blanc.Uniswap.V4.CreationCodeEq
import Blanc.Lift.UniswapV4.PositionManager.GasToCall
import Blanc.Lift.BytesWindow
import Jaune.WordFacts
import Jaune.WordBits

/-!
# W12: a withdrawal request reaches the manager's `unlock` with a bounded grant

The position manager entered with the withdrawal request `Lp.withdrawal w t x r`
(`Blanc/Uniswap/V4/Withdrawal.lean`) and at least `4258` gas reaches its first `CALL`, the
manager's `unlock(bytes)`, after exactly `1658` gas of its own code, and opens the child with at
least `except64th (G − 4258)` (`Lp.withdrawal_opens_unlock`). The walk is
`GasToCall.to_unlock_call`; this module discharges what it asks of the frame from the request's
concrete shape:

* the call data is 676 bytes, its selector is `modifyLiquidities`', its `bytes` argument starts at
  offset `0x40` and is `0x240` bytes long, and its deadline word is `2^256 − 1`, which no
  timestamp exceeds (`Lp.withdrawal_req`): each word is read off the request's first hundred
  bytes (`Lp.withdrawalHead`), which do not depend on the token, the amount or the recipient;
* the 644 bytes the position manager writes at `0x80` are `unlock(bytes)` on the request's two
  actions (`Lp.unlock_calldata`);
* `Lp.NoRequest` is the lock test the bytecode makes at pc `0x211f` (`Lp.lockClear_of_noRequest`):
  the same slot, the same 160-bit mask;
* the manager's deployed runtime is not a delegation designator (`managerCode_not_designator`).

The figures are bounded from above only at the `CALL`'s account access (`2600`, the cold price);
the own-code cost `1658` is exact.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasEntry (SelectorIs selML)
open Blanc.Lift.UniswapV4.PositionManager.GasToCall

/-! ### The request's shape -/

theorem selModifyLiquidities_eq : selModifyLiquidities = 0xdd46508f := by decide +kernel

theorem Lp.abiBytes_length (b : Bytes) :
    (Lp.abiBytes b).length = 32 + b.length + (32 - b.length % 32) % 32 := by
  unfold Lp.abiBytes
  rw [List.length_append, List.length_append, List.length_replicate,
    show (wordOf b.length).length = 32 from U256.length_toBytes _]

/-- The two actions' data is 576 bytes, whatever the token, the amount, the currencies and the
recipient. -/
theorem Lp.unlockData_length (t : U256) (x : Nat) (c0 c1 r : Address) {min0 min1 : Nat} :
    (Lp.unlockDataWith t x min0 min1 c0 c1 r).length = 576 := by
  have hw : ∀ n, (wordOf n).length = 32 := fun n => U256.length_toBytes _
  have ha : ∀ a, (addrWord a).length = 32 := fun a => U256.length_toBytes _
  have hd : (Lp.decreaseParamsWith t x min0 min1).length = 192 := by
    unfold Lp.decreaseParamsWith
    simp only [List.length_append, hw, U256.length_toBytes]
  have hp : (Lp.takePairParams c0 c1 r).length = 96 := by
    unfold Lp.takePairParams
    simp only [List.length_append, ha]
  unfold Lp.unlockDataWith
  simp only [List.length_append, Lp.abiBytes_length, hw, hd, hp, Lp.actions, List.length_cons,
    List.length_nil]

/-- **The request's first hundred bytes**: the selector, the offset `0x40` of the `bytes`
argument, the deadline `2^256 − 1`, and the length `0x240` of the argument. -/
def Lp.withdrawalHead : Bytes :=
  (wordOf 0xdd46508f).drop 28 ++ wordOf 64 ++ wordOf (2 ^ 256 - 1) ++ wordOf 576

theorem Lp.withdrawalHead_length : Lp.withdrawalHead.length = 100 := by decide +kernel

/-- The request is its head followed by the two actions' data. -/
theorem Lp.withdrawal_eq (w : World) (t : U256) (x : Nat) (r : Address) :
    Lp.withdrawal w t x r =
      Lp.withdrawalHead ++ Lp.unlockData t x (Lp.currency w t 0) (Lp.currency w t 1) r := by
  unfold Lp.withdrawal Lp.abiBytes Lp.withdrawalHead
  rw [← Lp.unlockDataWith_zero, Lp.unlockData_length, selModifyLiquidities_eq,
    show List.replicate ((32 - 576 % 32) % 32) (0 : UInt8) = [] from rfl, List.append_nil]
  simp only [List.append_assoc]

theorem Lp.withdrawal_length (w : World) (t : U256) (x : Nat) (r : Address) :
    (Lp.withdrawal w t x r).length = 676 := by
  rw [Lp.withdrawal_eq, List.length_append, ← Lp.unlockDataWith_zero, Lp.unlockData_length, Lp.withdrawalHead_length]

/-- A window inside the first of two lists reads the first alone (`Blanc.Lift.bytes_window_left`). -/
theorem sliceD_append_left {A B : Bytes} {m n : Nat} (h : m + n ≤ A.length) (d : UInt8) :
    (A ++ B).sliceD m n d = A.sliceD m n d :=
  Blanc.Lift.bytes_window_left h d

/-- The window just after the first of two lists, as long as the second, reads the second. -/
theorem sliceD_append_right {A B : Bytes} {m n : Nat} (hA : A.length = m) (hB : B.length = n)
    (d : UInt8) : (A ++ B).sliceD m n d = B := by
  subst hB
  unfold List.sliceD
  rw [List.drop_left' hA, List.takeD_eq_take d (Nat.le_refl _), List.take_length]

/-- A word of the request read inside its first hundred bytes is a word of the head. -/
theorem Lp.withdrawal_word (w : World) (t : U256) (x : Nat) (r : Address) {m : Nat}
    (h : m + 32 ≤ 100) :
    (Lp.withdrawal w t x r).sliceD m 32 0 = Lp.withdrawalHead.sliceD m 32 0 := by
  rw [Lp.withdrawal_eq]
  exact sliceD_append_left (by rw [Lp.withdrawalHead_length]; exact h) 0

/-- The 576 bytes after the request's head are the two actions' data: what the body copies into
the `unlock` call data. -/
theorem Lp.withdrawal_data (w : World) (t : U256) (x : Nat) (r : Address) :
    (Lp.withdrawal w t x r).sliceD (U256.toNat 0x64) (U256.toNat 0x240) 0 =
      Lp.unlockData t x (Lp.currency w t 0) (Lp.currency w t 1) r := by
  rw [Lp.withdrawal_eq]
  exact sliceD_append_right (Lp.withdrawalHead_length.trans (by decide +kernel))
    ((Lp.unlockData_length t x (Lp.currency w t 0) (Lp.currency w t 1) r).trans
      (by decide +kernel)) 0

/-- `unlock(bytes)`. -/
def selUnlock : Nat := selector "unlock(bytes)"

/-- **The call data of the manager's `unlock` for a withdrawal**: the selector, the offset word
of the `bytes` argument, and the two actions' data as `bytes`. -/
def Lp.unlockCalldata (t : U256) (x min0 min1 : Nat) (c0 c1 r : Address) : Bytes :=
  (wordOf selUnlock).drop 28 ++ wordOf 32 ++ Lp.abiBytes (Lp.unlockDataWith t x min0 min1 c0 c1 r)

/-- **What the position manager writes at `0x80` is the `unlock` call data** of the request: the
644 bytes of the memory at the `CALL` (`GasToCall.mem5`). -/
theorem Lp.unlock_calldata (w : World) (t : U256) (x : Nat) (r : Address) :
    Array.sliceD (mem5 (Lp.withdrawal w t x r)).data (U256.toNat 0x80) (U256.toNat 0x284) 0 =
      Lp.unlockCalldata t x 0 0 (Lp.currency w t 0) (Lp.currency w t 1) r := by
  rw [mem5_unlock_calldata, Lp.withdrawal_data]
  unfold Lp.unlockCalldata Lp.abiBytes
  rw [Lp.unlockData_length,
    show List.replicate ((32 - 576 % 32) % 32) (0 : UInt8) = [] from rfl, List.append_nil,
    show ([0x48, 0xc8, 0x94, 0x91] : Bytes) = (wordOf selUnlock).drop 28 from by decide +kernel]
  simp only [List.append_assoc]
  rfl

/-- **The manager's forks have the rules the gas walks use** (`WalkRules`): each of Cancun
through BPO2, decided. -/
theorem managerForks_walkRules {f : Fork} (hf : f ∈ managerForks) : WalkRules f := by
  have rules : ∀ f ∈ managerForks,
      (Fork.ruleSet f).gas = pragueGasSchedule ∧ (Fork.ruleSet f).stateGas = none ∧
      (Fork.ruleSet f).opcodes.push0 = true ∧ (Fork.ruleSet f).opcodes.shifts = true ∧
      (Fork.ruleSet f).opcodes.transient = true ∧ (Fork.ruleSet f).opcodes.mcopy = true ∧
      (Fork.ruleSet f).access = .eip2929 ∧ (Fork.ruleSet f).sstore = istanbulSstore ∧
      ∀ a ∈ (Fork.ruleSet f).precompiles, a.toNat ≤ 0x100 := by
    decide +kernel
  obtain ⟨gas, noStateGas, push0, shifts, transient, mcopy, access, sstore, low⟩ := rules f hf
  exact ⟨gas, noStateGas, push0, shifts, transient, mcopy, access, sstore, low⟩

/-- **The request is what the body's walk reads** (`GasToCall.Req`), with the deadline word
`2^256 − 1`: a frame of the position manager's code under a covered fork, not static, whose call
data is the withdrawal request. -/
theorem Lp.withdrawal_req {ctx : CallContext} (w : World) (t : U256) (x : Nat) (r : Address)
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawal w t x r) (hstatic : ctx.isStatic = false) :
    Req ctx 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  refine ⟨hcode, managerForks_walkRules hfork, ?_, ?_, ?_, ?_, ?_, ?_, hstatic⟩
  · rw [hcd]
    exact Lp.withdrawal_length w t x r
  · unfold SelectorIs
    rw [hcd, Lp.withdrawal_word w t x r (by decide +kernel)]
    decide +kernel
  · rw [hcd, Lp.withdrawal_word w t x r (by decide +kernel)]
    decide +kernel
  · rw [hcd, Lp.withdrawal_word w t x r (by decide +kernel)]
    decide +kernel
  · rw [hcd, Lp.withdrawal_word w t x r (by decide +kernel)]
    decide +kernel
  · refine U256.gtCheck_eq_zero_of_toNat_le ?_
    have hlt := U256.toNat_lt ctx.block.timestamp
    rw [show (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff : U256).toNat =
      2 ^ 256 - 1 from by decide +kernel]
    omega

/-! ### A request with any deadline

The walk reads the deadline word only in its `live` test (`GasToCall.Req`): the request with
deadline `deadline` is read exactly as the one with `2^256 − 1`, given that the block's timestamp
is not past it. `Lp.withdrawal` is the instance `deadline = 2^256 − 1`
(`Lp.withdrawal_eq_until`). -/

/-- **The withdrawal request with a deadline**: `modifyLiquidities` with the two actions and the
deadline `deadline`. -/
def Lp.withdrawalUntil (w : World) (t : U256) (x : Nat) (r : Address) (deadline : Nat) : Bytes :=
  Lp.withdrawalWith w t x deadline 0 0 r

/-- The request of `Withdrawal.lean` is the one with the largest deadline. -/
theorem Lp.withdrawal_eq_until (w : World) (t : U256) (x : Nat) (r : Address) :
    Lp.withdrawal w t x r = Lp.withdrawalUntil w t x r (2 ^ 256 - 1) := rfl

/-- The first hundred bytes of the request with deadline `deadline`. -/
def Lp.withdrawalHeadUntil (deadline : Nat) : Bytes :=
  (wordOf 0xdd46508f).drop 28 ++ wordOf 64 ++ wordOf deadline ++ wordOf 576

/-- The selector and the offset word, the 36 bytes before the deadline word. -/
def Lp.withdrawalSelOff : Bytes := (wordOf 0xdd46508f).drop 28 ++ wordOf 64

theorem Lp.withdrawalSelOff_length : Lp.withdrawalSelOff.length = 36 := by decide +kernel

theorem Lp.withdrawalHeadUntil_length (deadline : Nat) :
    (Lp.withdrawalHeadUntil deadline).length = 100 := by
  have hw : ∀ n, (wordOf n).length = 32 := fun n => U256.length_toBytes _
  show (Lp.withdrawalSelOff ++ wordOf deadline ++ wordOf 576).length = 100
  rw [List.length_append, List.length_append, Lp.withdrawalSelOff_length, hw, hw]

theorem Lp.withdrawalUntil_eq (w : World) (t : U256) (x : Nat) (r : Address) (deadline : Nat) {min0 min1 : Nat} :
    Lp.withdrawalWith w t x deadline min0 min1 r =
      Lp.withdrawalHeadUntil deadline ++
        Lp.unlockDataWith t x min0 min1 (Lp.currency w t 0) (Lp.currency w t 1) r := by
  unfold Lp.withdrawalWith Lp.abiBytes Lp.withdrawalHeadUntil
  rw [Lp.unlockData_length, selModifyLiquidities_eq,
    show List.replicate ((32 - 576 % 32) % 32) (0 : UInt8) = [] from rfl, List.append_nil]
  simp only [List.append_assoc]

theorem Lp.withdrawalUntil_length (w : World) (t : U256) (x : Nat) (r : Address)
    (deadline : Nat) {min0 min1 : Nat} : (Lp.withdrawalWith w t x deadline min0 min1 r).length = 676 := by
  rw [Lp.withdrawalUntil_eq, List.length_append, Lp.unlockData_length,
    Lp.withdrawalHeadUntil_length]

/-- A word read inside the selector and the offset does not see the deadline. -/
theorem Lp.withdrawalUntil_word_low (w : World) (t : U256) (x : Nat) (r : Address)
    (deadline : Nat) {min0 min1 : Nat} {m : Nat} (h : m + 32 ≤ 36) :
    (Lp.withdrawalWith w t x deadline min0 min1 r).sliceD m 32 0 = Lp.withdrawalSelOff.sliceD m 32 0 := by
  have hw : ∀ n, (wordOf n).length = 32 := fun n => U256.length_toBytes _
  rw [Lp.withdrawalUntil_eq,
    sliceD_append_left (by rw [Lp.withdrawalHeadUntil_length]; omega)]
  show (Lp.withdrawalSelOff ++ wordOf deadline ++ wordOf 576).sliceD m 32 0 = _
  rw [sliceD_append_left (by rw [List.length_append, Lp.withdrawalSelOff_length, hw]; omega),
    sliceD_append_left (by rw [Lp.withdrawalSelOff_length]; omega)]

/-- The deadline word. -/
theorem Lp.withdrawalUntil_word_deadline (w : World) (t : U256) (x : Nat) (r : Address)
    (deadline : Nat) {min0 min1 : Nat} :
    (Lp.withdrawalWith w t x deadline min0 min1 r).sliceD 36 32 0 = wordOf deadline := by
  have hw : ∀ n, (wordOf n).length = 32 := fun n => U256.length_toBytes _
  rw [Lp.withdrawalUntil_eq,
    sliceD_append_left (by rw [Lp.withdrawalHeadUntil_length]; omega)]
  show (Lp.withdrawalSelOff ++ wordOf deadline ++ wordOf 576).sliceD 36 32 0 = _
  rw [sliceD_append_left (by rw [List.length_append, Lp.withdrawalSelOff_length, hw])]
  exact sliceD_append_right Lp.withdrawalSelOff_length (hw _) 0

/-- The length word of the `bytes` argument. -/
theorem Lp.withdrawalUntil_word_length (w : World) (t : U256) (x : Nat) (r : Address)
    (deadline : Nat) {min0 min1 : Nat} :
    (Lp.withdrawalWith w t x deadline min0 min1 r).sliceD 68 32 0 = wordOf 576 := by
  have hw : ∀ n, (wordOf n).length = 32 := fun n => U256.length_toBytes _
  rw [Lp.withdrawalUntil_eq,
    sliceD_append_left (by rw [Lp.withdrawalHeadUntil_length])]
  show (Lp.withdrawalSelOff ++ wordOf deadline ++ wordOf 576).sliceD 68 32 0 = _
  exact sliceD_append_right (by rw [List.length_append, Lp.withdrawalSelOff_length, hw]) (hw _) 0

/-- The 576 bytes after the request's head are the two actions' data, whatever the deadline. -/
theorem Lp.withdrawalUntil_data (w : World) (t : U256) (x : Nat) (r : Address) (deadline : Nat) {min0 min1 : Nat} :
    (Lp.withdrawalWith w t x deadline min0 min1 r).sliceD (U256.toNat 0x64) (U256.toNat 0x240) 0 =
      Lp.unlockDataWith t x min0 min1 (Lp.currency w t 0) (Lp.currency w t 1) r := by
  rw [Lp.withdrawalUntil_eq]
  exact sliceD_append_right ((Lp.withdrawalHeadUntil_length deadline).trans (by decide +kernel))
    ((Lp.unlockData_length t x (Lp.currency w t 0) (Lp.currency w t 1) r).trans
      (by decide +kernel)) 0

/-- What the position manager writes at `0x80` is the `unlock` call data, whatever the deadline. -/
theorem Lp.unlock_calldata_until (w : World) (t : U256) (x : Nat) (r : Address) (deadline : Nat) {min0 min1 : Nat} :
    Array.sliceD (mem5 (Lp.withdrawalWith w t x deadline min0 min1 r)).data (U256.toNat 0x80)
        (U256.toNat 0x284) 0 =
      Lp.unlockCalldata t x min0 min1 (Lp.currency w t 0) (Lp.currency w t 1) r := by
  rw [mem5_unlock_calldata, Lp.withdrawalUntil_data]
  unfold Lp.unlockCalldata Lp.abiBytes
  rw [Lp.unlockData_length,
    show List.replicate ((32 - 576 % 32) % 32) (0 : UInt8) = [] from rfl, List.append_nil,
    show ([0x48, 0xc8, 0x94, 0x91] : Bytes) = (wordOf selUnlock).drop 28 from by decide +kernel]
  simp only [List.append_assoc]
  rfl

/-- **The request with a deadline is what the body's walk reads** (`GasToCall.Req`), with the
deadline word `deadline`: a frame of the position manager's code under a covered fork, not static,
whose call data is the request, in a block whose timestamp is not past the deadline. -/
theorem Lp.withdrawalUntil_req {ctx : CallContext} (w : World) (t : U256) (x : Nat) (r : Address)
    (deadline : Nat) {min0 min1 : Nat} (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalWith w t x deadline min0 min1 r)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false) :
    Req ctx (Nat.toU256 deadline) := by
  refine ⟨hcode, managerForks_walkRules hfork, ?_, ?_, ?_, ?_, ?_, ?_, hstatic⟩
  · rw [hcd]
    exact Lp.withdrawalUntil_length w t x r deadline
  · unfold SelectorIs
    rw [hcd, Lp.withdrawalUntil_word_low w t x r deadline (by decide +kernel)]
    decide +kernel
  · rw [hcd, Lp.withdrawalUntil_word_low w t x r deadline (by decide +kernel)]
    decide +kernel
  · rw [hcd, show U256.toNat 0x44 = 68 from by decide +kernel,
      Lp.withdrawalUntil_word_length]
    decide +kernel
  · rw [hcd, show U256.toNat 0x24 = 36 from by decide +kernel,
      Lp.withdrawalUntil_word_deadline]
    exact U256.toU256_toBytes _
  · refine U256.gtCheck_eq_zero_of_toNat_le ?_
    rw [U256.toNat_toU256_of_lt hdl]
    exact hlive

/-- The largest deadline, as the word the walk carries. -/
theorem Lp.maxDeadline_word :
    Nat.toU256 (2 ^ 256 - 1) = 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff :=
  by decide +kernel

/-- No timestamp is past the largest deadline. -/
theorem Lp.live_maxDeadline (ctx : CallContext) : ctx.block.timestamp.toNat ≤ 2 ^ 256 - 1 := by
  have := U256.toNat_lt ctx.block.timestamp
  omega

/-! ### The lock and the manager -/

/-- The lock's slot, as the word the bytecode pushes. -/
theorem lockSlot_word : Nat.toU256 Posm.lockSlot = lockKey := by decide +kernel

/-- **`Lp.NoRequest` is the bytecode's lock test** at pc `0x211f`: for a frame running as the
position manager, the lock word's low 160 bits are zero. -/
theorem Lp.lockClear_of_noRequest {ctx : CallContext} {W : World}
    (hrec : ctx.recipient = Posm.addr) (h : Lp.NoRequest W) : LockClear W ctx := by
  unfold Lp.NoRequest bits tload at h
  unfold LockClear lockWord
  rw [hrec, ← lockSlot_word]
  apply U256.toNat_inj
  rw [U256.toNat_and,
    show (0xffffffffffffffffffffffffffffffffffffffff : U256).toNat = 2 ^ 160 - 1 from by
      decide +kernel,
    Nat.and_two_pow_sub_one_eq_mod, U256.toNat_zero]
  simpa only [Nat.pow_zero, Nat.div_one] using h

/-- The `PUSH32` operand at pc `0x2197` is the manager. -/
theorem managerWord_toAddress : managerWord.toAddress = manager := by decide +kernel

/-- Code that is not 23 bytes long is not a delegation designator (EIP-7702). -/
theorem not_designator_of_size {code : ByteArray} (hsize : code.size ≠ 23) :
    getDelegatedCodeAddress code = none := by
  unfold getDelegatedCodeAddress
  rw [ite_eq_right fun h => hsize h.1]

/-- The manager's deployed runtime is not a delegation designator (EIP-7702): it is longer than
23 bytes. -/
theorem managerCode_not_designator : getDelegatedCodeAddress managerCode = none := by
  refine not_designator_of_size ?_
  rw [managerCode_eq_returned]
  show returnedRuntime.length ≠ 23
  unfold returnedRuntime
  rw [List.length_append, List.length_append,
    show (addrWord manager).length = 32 from U256.length_toBytes _]
  omega

/-! ### The headline of this slice -/

/-- **The walk's own conclusion for a withdrawal request**: under the premises of
`Lp.withdrawalUntil_opens_unlock`, the frame reaches pc `0x21ba` in the walk's state (`Sh`: the stack
of the `CALL`'s operands, the memory `mem5`, the world `lockedWorld W ctx`, exactly `G − 1658`
gas), and its next step opens the child `unlockChild` for an access price `acc ≤ 2600`. The child
is named, so that what follows it (its entry, its own walk) can be composed. -/
theorem Lp.withdrawalUntil_unlock_child {ctx : CallContext} {s : Frame.State} {G : Nat}
    {W : World} (w : World) (t : U256) (x : Nat) (r : Address) (deadline : Nat) {min0 min1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalWith w t x deadline min0 min1 r)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : ctx.depthLeft ≠ 0) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hmgr : W.state.getCode manager = managerCode)
    (hfresh : Sh W s [] Memory.empty G 0) (hg : 4258 ≤ G) (hG : G < 2 ^ 256) :
    Reach ⟨0, ctx, s⟩ fun q => q.pc = 0x21ba ∧ q.context = ctx ∧
      Sh (lockedWorld W ctx) q.state
        [(G - 1658).toU256, managerWord, 0x0, 0x80, 0x284, 0x80, 0x0, 0x80,
          Nat.toU256 deadline, 0x240, 0x64, selML]
        (mem5 ctx.calldata) G 1658 ∧
      ∃ acc, acc ≤ 2600 ∧ step q = .ok (.spawn
        (unlockChild ctx W q.state G (Nat.toU256 deadline) acc)
        ⟨.call (U256.toNat 0x80) (U256.toNat 0x0), false⟩ 0x21bb) := by
  have R := Lp.withdrawalUntil_req w t x r deadline hcode hfork hcd hlive hdl hstatic
  have hnd : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none := by
    rw [managerWord_toAddress, show (W.state.get manager).code = managerCode from hmgr]
    exact managerCode_not_designator
  exact to_unlock_call R (Lp.lockClear_of_noRequest hrec hlock) hnd hdepth hfresh hg hG

/-- The walk's own conclusion for the request with the largest deadline
(`Lp.withdrawalUntil_unlock_child` at `2^256 − 1`). -/
theorem Lp.withdrawal_unlock_child {ctx : CallContext} {s : Frame.State} {G : Nat} {W : World}
    (w : World) (t : U256) (x : Nat) (r : Address)
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawal w t x r) (hstatic : ctx.isStatic = false)
    (hdepth : ctx.depthLeft ≠ 0) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hmgr : W.state.getCode manager = managerCode)
    (hfresh : Sh W s [] Memory.empty G 0) (hg : 4258 ≤ G) (hG : G < 2 ^ 256) :
    Reach ⟨0, ctx, s⟩ fun q => q.pc = 0x21ba ∧ q.context = ctx ∧
      Sh (lockedWorld W ctx) q.state
        [(G - 1658).toU256, managerWord, 0x0, 0x80, 0x284, 0x80, 0x0, 0x80,
          0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0x240, 0x64, selML]
        (mem5 ctx.calldata) G 1658 ∧
      ∃ acc, acc ≤ 2600 ∧ step q = .ok (.spawn
        (unlockChild ctx W q.state G
          0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff acc)
        ⟨.call (U256.toNat 0x80) (U256.toNat 0x0), false⟩ 0x21bb) := by
  have h := Lp.withdrawalUntil_unlock_child w t x r (2 ^ 256 - 1) hcode hfork
    (hcd.trans (Lp.withdrawal_eq_until w t x r)) (Lp.live_maxDeadline ctx) (by decide) hstatic
    hdepth hrec hlock hmgr hfresh hg hG
  rwa [Lp.maxDeadline_word] at h

/-- **A withdrawal request reaches the manager's `unlock` with a bounded grant.** A fresh frame
(empty stack and memory, `G` gas, world `W`) running the position manager's code as the position
manager, under a covered fork, not static, with depth left, whose call data is the withdrawal
request `Lp.withdrawalWith w t x deadline min0 min1 r` with its deadline not past the block's timestamp
(`timestamp ≤ deadline < 2^256`); no request in progress in `W` (`Lp.NoRequest`) and the manager's
code at its address; and `4258 ≤ G < 2^256`. Then the frame's run reaches pc `0x21ba` with
exactly `G − 1658` gas left (338 own steps, 1658 gas), and its next step is the `CALL` that opens
a child: a call of the manager's code as the manager, from the position manager, with no value,
not static, one level deeper, on the call data of `unlock` for the request's two actions
(`Lp.unlockCalldata`), entered from the world in which the caller is written into the lock; and
the child's gas is at least
`except64th (G − 4258)`: all but one sixty-fourth of what is left after the own code and the
account access, priced at most cold (`2600`). -/
theorem Lp.withdrawalUntil_opens_unlock {ctx : CallContext} {s : Frame.State} {G : Nat}
    {W : World} (w : World) (t : U256) (x : Nat) (r : Address) (deadline : Nat) {min0 min1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalWith w t x deadline min0 min1 r)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : ctx.depthLeft ≠ 0) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hmgr : W.state.getCode manager = managerCode)
    (hfresh : Sh W s [] Memory.empty G 0) (hg : 4258 ≤ G) (hG : G < 2 ^ 256) :
    Reach ⟨0, ctx, s⟩ fun q => q.pc = 0x21ba ∧ q.context = ctx ∧ q.state.gasLeft = G - 1658 ∧
      ∃ child pending, step q = .ok (.spawn child pending 0x21bb) ∧
        except64th (G - 4258) ≤ child.message.gas ∧
        child.message.kind = .call ∧
        child.message.context.caller = Posm.addr ∧
        child.message.context.recipient = manager ∧
        child.message.context.code = managerCode ∧
        child.message.context.value = 0 ∧
        child.message.context.isStatic = false ∧
        child.message.context.depthLeft = ctx.depthLeft - 1 ∧
        child.message.context.calldata =
          Lp.unlockCalldata t x min0 min1 (Lp.currency w t 0) (Lp.currency w t 1) r ∧
        child.checkpoint.world = lockedWorld W ctx := by
  refine (Lp.withdrawalUntil_unlock_child w t x r deadline hcode hfork hcd hlive hdl hstatic hdepth
    hrec hlock hmgr hfresh hg hG).mono ?_
  rintro q ⟨hpc, hctx, hsh, acc, hacc, hstep⟩
  refine ⟨hpc, hctx, hsh.gas, _, _, hstep, unlockChild_gas_ge hacc, rfl, hrec,
    managerWord_toAddress, ?_, rfl, ?_, rfl, ?_, hsh.world⟩
  · show (W.state.get managerWord.toAddress).code = managerCode
    rw [managerWord_toAddress]
    exact hmgr
  · show (false || ctx.isStatic) = false
    rw [hstatic]
    rfl
  · dsimp only [unlockChild, callMessage]
    rw [hcd]
    exact Lp.unlock_calldata_until w t x r deadline

/-- `Lp.withdrawalUntil_opens_unlock` for the request with the largest deadline. -/
theorem Lp.withdrawal_opens_unlock {ctx : CallContext} {s : Frame.State} {G : Nat} {W : World}
    (w : World) (t : U256) (x : Nat) (r : Address)
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawal w t x r) (hstatic : ctx.isStatic = false)
    (hdepth : ctx.depthLeft ≠ 0) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hmgr : W.state.getCode manager = managerCode)
    (hfresh : Sh W s [] Memory.empty G 0) (hg : 4258 ≤ G) (hG : G < 2 ^ 256) :
    Reach ⟨0, ctx, s⟩ fun q => q.pc = 0x21ba ∧ q.context = ctx ∧ q.state.gasLeft = G - 1658 ∧
      ∃ child pending, step q = .ok (.spawn child pending 0x21bb) ∧
        except64th (G - 4258) ≤ child.message.gas ∧
        child.message.kind = .call ∧
        child.message.context.caller = Posm.addr ∧
        child.message.context.recipient = manager ∧
        child.message.context.code = managerCode ∧
        child.message.context.value = 0 ∧
        child.message.context.isStatic = false ∧
        child.message.context.depthLeft = ctx.depthLeft - 1 ∧
        child.message.context.calldata =
          Lp.unlockCalldata t x 0 0 (Lp.currency w t 0) (Lp.currency w t 1) r ∧
        child.checkpoint.world = lockedWorld W ctx :=
  Lp.withdrawalUntil_opens_unlock w t x r (2 ^ 256 - 1) hcode hfork
    (hcd.trans (Lp.withdrawal_eq_until w t x r)) (Lp.live_maxDeadline ctx) (by decide) hstatic
    hdepth hrec hlock hmgr hfresh hg hG

end Blanc.V4
