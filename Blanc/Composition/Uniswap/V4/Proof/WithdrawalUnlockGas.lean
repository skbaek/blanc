import Blanc.Composition.Uniswap.V4.Proof.WithdrawalEntryGas
import Blanc.Lift.UniswapV4.PoolManager.GasUnlock
import Blanc.Lift.UniswapV4.PoolManager.LockFlag
import Blanc.Chain.FrameFacts

/-!
# W12: a withdrawal request reaches the position manager's `unlockCallback` with a bounded grant

The second frame of a withdrawal. The manager entered with the call data of `unlock(bytes)` on
the request's two actions (`Lp.unlockCalldata`, what `Lp.withdrawal_opens_unlock`'s child
carries), from the position manager, with no value, while locked, the position manager warm, and
at least `1190` gas, reaches its `CALL` back into the position manager at pc `0x234b` after
exactly `1090` gas of its own code, and opens the `unlockCallback(bytes)` child with exactly
`except64th (g − 1190)` (`Lp.unlock_opens_callback`; `1190 = 1090 + 100`, the access priced warm:
the position manager is the transaction's recipient, which preparing the transaction warms). The
walk is `PoolManager.GasUnlock.to_callback_call_warm`; this module discharges what it asks of the
frame from the call data's concrete shape:

* the call data is 644 bytes, its selector is `unlock(bytes)`', and its `bytes` argument starts at
  offset `0x20` and is `0x240` bytes long (`Lp.unlock_req`): each word is read off the first
  sixty-eight bytes (`Lp.unlockHead`), which do not depend on the token, the amount or the
  recipient;
* the 644 bytes the manager writes at `0xa0` are `unlockCallback(bytes)` on the same two actions
  (`Lp.callback_calldata`);
* `Locked` is the lock test the bytecode makes at pc `0x22df` (`Lp.flagClear_of_locked`);
* the position manager's deployed runtime is not a delegation designator
  (`Posm.code_not_designator`), and neither contract's address is a precompile under a covered
  fork (`forks_notPrecompile`), so each child enters its code as a fresh frame.

Address warmth down the calls (EIP-2929): a warm address at a frame's start is warm where a child
it spawns after a same-frame stretch starts (`warm_at_child_entry`); the manager is warm where its
`unlock` frame starts (the position manager's `CALL` warmed it,
`Lp.manager_warm_at_unlock_entry`) and so where the position manager's `unlockCallback` frame
starts (`Lp.manager_warm_at_callback_entry`).
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PositionManager.GasToCall

/-! ### The `unlock` call data's shape -/

theorem selUnlock_eq : selUnlock = 0x48c89491 := by decide +kernel

/-- **The first sixty-eight bytes of the `unlock` call data**: the selector, the offset `0x20` of
the `bytes` argument, and its length `0x240`. -/
def Lp.unlockHead : Bytes := (wordOf 0x48c89491).drop 28 ++ wordOf 32 ++ wordOf 576

theorem Lp.unlockHead_length : Lp.unlockHead.length = 68 := by decide +kernel

/-- The call data is its head followed by the two actions' data. -/
theorem Lp.unlockCalldata_eq (t : U256) (x min0 min1 : Nat) (c0 c1 r : Address) :
    Lp.unlockCalldata t x min0 min1 c0 c1 r = Lp.unlockHead ++ Lp.unlockDataWith t x min0 min1 c0 c1 r := by
  unfold Lp.unlockCalldata Lp.abiBytes Lp.unlockHead
  rw [Lp.unlockData_length, selUnlock_eq,
    show List.replicate ((32 - 576 % 32) % 32) (0 : UInt8) = [] from rfl, List.append_nil]
  simp only [List.append_assoc]

theorem Lp.unlockCalldata_length (t : U256) (x min0 min1 : Nat) (c0 c1 r : Address) :
    (Lp.unlockCalldata t x min0 min1 c0 c1 r).length = 644 := by
  rw [Lp.unlockCalldata_eq, List.length_append, Lp.unlockData_length, Lp.unlockHead_length]

/-- A word of the call data read inside its first sixty-eight bytes is a word of the head. -/
theorem Lp.unlockCalldata_word (t : U256) (x min0 min1 : Nat) (c0 c1 r : Address) {m : Nat}
    (h : m + 32 ≤ 68) :
    (Lp.unlockCalldata t x min0 min1 c0 c1 r).sliceD m 32 0 = Lp.unlockHead.sliceD m 32 0 := by
  rw [Lp.unlockCalldata_eq]
  exact sliceD_append_left (by rw [Lp.unlockHead_length]; exact h) 0

/-- The 576 bytes after the head are the two actions' data: what the manager copies into the
callback's call data. -/
theorem Lp.unlockCalldata_data (t : U256) (x min0 min1 : Nat) (c0 c1 r : Address) :
    (Lp.unlockCalldata t x min0 min1 c0 c1 r).sliceD (U256.toNat 0x44) (U256.toNat 0x240) 0 =
      Lp.unlockDataWith t x min0 min1 c0 c1 r := by
  rw [Lp.unlockCalldata_eq]
  exact sliceD_append_right (Lp.unlockHead_length.trans (by decide +kernel))
    ((Lp.unlockData_length t x c0 c1 r).trans (by decide +kernel)) 0

/-- `unlockCallback(bytes)`. -/
def selUnlockCallback : Nat := selector "unlockCallback(bytes)"

/-- **The call data of the position manager's `unlockCallback` for a withdrawal**: the selector,
the offset word of the `bytes` argument, and the two actions' data as `bytes`, the decrease
carrying the least principals `min0`, `min1`. -/
def Lp.callbackCalldataWith (t : U256) (x min0 min1 : Nat) (c0 c1 r : Address) : Bytes :=
  (wordOf selUnlockCallback).drop 28 ++ wordOf 32 ++ Lp.abiBytes (Lp.unlockDataWith t x min0 min1 c0 c1 r)

/-- The callback's call data with no minima. -/
def Lp.callbackCalldata (t : U256) (x : Nat) (c0 c1 r : Address) : Bytes :=
  Lp.callbackCalldataWith t x 0 0 c0 c1 r

/-- With no minima, the call data is `Lp.callbackCalldata`. -/
theorem Lp.callbackCalldataWith_zero (t : U256) (x : Nat) (c0 c1 r : Address) :
    Lp.callbackCalldataWith t x 0 0 c0 c1 r = Lp.callbackCalldata t x c0 c1 r := rfl

/-- **What the manager writes at `0xa0` is the `unlockCallback` call data** of the request: the
644 bytes of the memory at the `CALL` (`PoolManager.GasUnlock.mem5`). -/
theorem Lp.callback_calldata (t : U256) (x min0 min1 : Nat) (c0 c1 r : Address) :
    Array.sliceD (PoolManager.GasUnlock.mem5 (Lp.unlockCalldata t x min0 min1 c0 c1 r)).data
        (U256.toNat 0xa0) (U256.toNat 0x284) 0 = Lp.callbackCalldataWith t x min0 min1 c0 c1 r := by
  rw [PoolManager.GasUnlock.mem5_callback_calldata, Lp.unlockCalldata_data]
  unfold Lp.callbackCalldataWith Lp.abiBytes
  rw [Lp.unlockData_length,
    show List.replicate ((32 - 576 % 32) % 32) (0 : UInt8) = [] from rfl, List.append_nil,
    show ([0x91, 0xdd, 0x73, 0x46] : Bytes) = (wordOf selUnlockCallback).drop 28 from by
      decide +kernel]
  simp only [List.append_assoc]
  rfl

/-- **The `unlock` call data is what the manager's walk reads** (`PoolManager.GasUnlock.Req`): a
frame of the manager's code under a covered fork, with no value, not static, whose call data is
`unlock(bytes)` on the request's two actions. -/
theorem Lp.unlock_req {ctx : CallContext} (t : U256) (x min0 min1 : Nat) (c0 c1 r : Address)
    (hcode : ctx.code = managerCode) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.unlockCalldata t x min0 min1 c0 c1 r) (hvalue : ctx.value = 0)
    (hstatic : ctx.isStatic = false) : PoolManager.GasUnlock.Req ctx := by
  refine ⟨hcode.trans PoolManager.code_eq_managerCode.symm, managerForks_walkRules hfork,
    ?_, ?_, ?_, ?_, hvalue, hstatic⟩
  · rw [hcd]
    exact Lp.unlockCalldata_length t x min0 min1 c0 c1 r
  · rw [hcd, Lp.unlockCalldata_word t x min0 min1 c0 c1 r (by decide +kernel)]
    decide +kernel
  · rw [hcd, Lp.unlockCalldata_word t x min0 min1 c0 c1 r (by decide +kernel)]
    decide +kernel
  · rw [hcd, Lp.unlockCalldata_word t x min0 min1 c0 c1 r (by decide +kernel)]
    decide +kernel

/-! ### The manager's lock, the position manager's code, and the two entries -/

/-- The lock flag's slot, as the word the bytecode pushes. -/
theorem unlockKey_word : PoolManager.GasUnlock.unlockKey = PoolManager.unlockedSlotU256 := by
  decide +kernel

/-- **`Locked` is the bytecode's lock test** at pc `0x22df`: for a frame running as the manager,
the lock flag's word is zero. -/
theorem Lp.flagClear_of_locked {ctx : CallContext} {W : World} (hrec : ctx.recipient = manager)
    (h : Locked W) : PoolManager.GasUnlock.FlagClear W ctx := by
  unfold PoolManager.GasUnlock.FlagClear PoolManager.GasUnlock.lockFlag
  rw [hrec, unlockKey_word]
  exact (PoolManager.v4_locked_iff_flag W).mp h

/-- Writing the position manager's lock leaves the manager locked: the two accounts differ. -/
theorem Lp.locked_lockedWorld {ctx : CallContext} {W : World} (hrec : ctx.recipient = Posm.addr)
    (h : Locked W) : Locked (lockedWorld W ctx) := by
  have hne : Posm.addr ≠ manager := by decide +kernel
  unfold Locked tload at h ⊢
  unfold lockedWorld tstoreWorld
  dsimp only
  rw [hrec, TransientStorage.getD_setStorageValue_ne _ hne]
  exact h

/-- The position manager's deployed runtime is not a delegation designator (EIP-7702): it is
longer than 23 bytes. -/
theorem Posm.code_not_designator : getDelegatedCodeAddress Posm.code = none :=
  not_designator_of_size (by decide +kernel)

/-- Neither contract's address is a precompile under a covered fork. -/
theorem forks_notPrecompile : ∀ f ∈ managerForks,
    manager ∉ (Fork.ruleSet f).precompiles ∧ Posm.addr ∉ (Fork.ruleSet f).precompiles := by
  decide +kernel

/-- The world the manager's `unlock` hands its callback: `1` in the manager's lock flag. -/
def Lp.unlockedWorld (W : World) : World :=
  tstoreWorld W manager PoolManager.GasUnlock.unlockKey 1

theorem Lp.unlockedWorld_eq {ctx : CallContext} (W : World) (hrec : ctx.recipient = manager) :
    PoolManager.GasUnlock.unlockedWorld W ctx = Lp.unlockedWorld W := by
  unfold PoolManager.GasUnlock.unlockedWorld Lp.unlockedWorld
  rw [hrec]

/-- **The world at callback entry.** The manager's caller `o` (by default the position manager)
has stored the sender `a` in its lock. The manager's lock flag is `1`. All accounts are unchanged. -/
def Lp.callbackWorld (W : World) (a : Address) (o : Address := Posm.addr) : World :=
  Lp.unlockedWorld (tstoreWorld W o lockKey a.toU256)

theorem Lp.callbackWorld_state (W : World) (a : Address) (o : Address := Posm.addr) :
    (Lp.callbackWorld W a o).state = W.state := rfl

/-! ### Address warmth down the calls -/

/-- **A warm address is warm where a spawned child starts**: warm at the start of a same-frame
stretch `path`, it is warm at its end (`Frame.Run.Prefix.warm`), and the spawning step hands it to
the child it enters (`step_spawn_child_warm`). -/
theorem warm_at_child_entry {r q cr : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    {a : Address} (path : Frame.Run.Prefix r q) (hstep : step q = .ok (.spawn child p pc))
    (hent : enter child = .run cr) (ha : a ∈ r.state.accessedAddresses) :
    a ∈ cr.state.accessedAddresses :=
  step_spawn_child_warm hstep hent (path.warm ha)

/-- **The manager is warm where its `unlock` frame starts**: the position manager's `CALL` of
`unlock` (`unlockChild`) warms its callee in its checkpoint, and entering the child keeps it. -/
theorem Lp.manager_warm_at_unlock_entry {ctx : CallContext} {W : World} {s : Frame.State}
    {G : Nat} {d : U256} {acc : Nat} {cr : Frame.Running}
    (hent : enter (unlockChild ctx W s G d acc) = .run cr) :
    manager ∈ cr.state.accessedAddresses := by
  rw [Frame.enter_run_accessedAddresses hent, ← managerWord_toAddress]
  exact callCheckpoint_callee_warm

/-- **The manager is warm where the position manager's `unlockCallback` frame starts**: warm
where its `unlock` frame `cr` starts (`Lp.manager_warm_at_unlock_entry`), kept along the frame's
stretch `path` to the `CALL` of the callback, and handed to the child the `CALL` enters. -/
theorem Lp.manager_warm_at_callback_entry {ctx : CallContext} {W : World} {s : Frame.State}
    {G : Nat} {d : U256} {acc : Nat} {cr q cr' : Frame.Running} {child : Frame} {p : Pending}
    {pc : Nat} (hent : enter (unlockChild ctx W s G d acc) = .run cr)
    (path : Frame.Run.Prefix cr q) (hstep : step q = .ok (.spawn child p pc))
    (hent' : enter child = .run cr') :
    manager ∈ cr'.state.accessedAddresses :=
  warm_at_child_entry path hstep hent' (Lp.manager_warm_at_unlock_entry hent)

/-- The manager's warmth at the callback's entry in the form `to_modify_call_paid_warm` takes. -/
theorem Lp.managerWord_warm_at_callback_entry {ctx : CallContext} {W : World} {s : Frame.State}
    {G : Nat} {d : U256} {acc : Nat} {cr q cr' : Frame.Running} {child : Frame} {p : Pending}
    {pc : Nat} (hent : enter (unlockChild ctx W s G d acc) = .run cr)
    (path : Frame.Run.Prefix cr q) (hstep : step q = .ok (.spawn child p pc))
    (hent' : enter child = .run cr') :
    managerWord.toAddress ∈ cr'.state.accessedAddresses := by
  rw [managerWord_toAddress]
  exact Lp.manager_warm_at_callback_entry hent path hstep hent'

/-! ### The manager's frame -/

/-- **The manager's `unlock` reaches the position manager's `unlockCallback` with a bounded
grant.** A fresh frame (empty stack and memory, `g` gas, world `W`) running the manager's code as
the manager, called by the position manager with no value, under a covered fork, not static, with
depth left, whose call data is `unlock(bytes)` on the request's two actions
(`Lp.unlockCalldata`); the manager locked in `W` (`Locked`) and the position manager's code at
its address; the position manager warm where the frame starts; and `1190 ≤ g < 2^256`. Then the
frame's run reaches pc `0x234b` with exactly
`g − 1090` gas left (205 own steps, 1090 gas), and its next step is the `CALL` that opens a
child: a call of the position manager's code as the position manager, from the manager, with no
value, not static, one level deeper, in the same block, on the call data of `unlockCallback` for
the same two actions (`Lp.callbackCalldata`), entered from the world in which the manager's lock
flag is
raised (`Lp.unlockedWorld`); the child's gas is at least `except64th (g − 1190)` (all but one
sixty-fourth of what is left after the own code and the account access, priced warm, `100`) and
at most `g`; and the child enters its code as a fresh frame `cr` with that gas. -/
theorem Lp.unlock_opens_callback {ctx : CallContext} {s : Frame.State} {g : Nat} {W : World}
    (t : U256) (x min0 min1 : Nat) (c0 c1 r : Address)
    (hcode : ctx.code = managerCode) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.unlockCalldata t x min0 min1 c0 c1 r) (hvalue : ctx.value = 0)
    (hstatic : ctx.isStatic = false) (hdepth : ctx.depthLeft ≠ 0)
    (hrec : ctx.recipient = manager) (hcaller : ctx.caller = Posm.addr)
    (hlock : Locked W) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hfresh : Sh W s [] Memory.empty g 0) (warm : Posm.addr ∈ s.accessedAddresses)
    (hg : 1190 ≤ g) (hG : g < 2 ^ 256) :
    Reach ⟨0, ctx, s⟩ fun q => q.pc = 0x234b ∧ q.context = ctx ∧ q.state.gasLeft = g - 1090 ∧
      ∃ child pending cr, step q = .ok (.spawn child pending 0x234c) ∧
        except64th (g - 1190) ≤ child.message.gas ∧
        child.message.gas ≤ g ∧
        child.message.kind = .call ∧
        child.message.context.caller = manager ∧
        child.message.context.recipient = Posm.addr ∧
        child.message.context.code = Posm.code ∧
        child.message.context.value = 0 ∧
        child.message.context.isStatic = false ∧
        child.message.context.depthLeft = ctx.depthLeft - 1 ∧
        child.message.context.block = ctx.block ∧
        child.message.context.calldata = Lp.callbackCalldataWith t x min0 min1 c0 c1 r ∧
        child.checkpoint.world = Lp.unlockedWorld W ∧
        enter child = .run cr ∧ cr.pc = 0 ∧ cr.context = child.message.context ∧
        Sh (Lp.unlockedWorld W) cr.state [] Memory.empty child.message.gas 0 := by
  have R := Lp.unlock_req t x min0 min1 c0 c1 r hcode hfork hcd hvalue hstatic
  have hnd : getDelegatedCodeAddress (W.state.get ctx.caller).code = none := by
    rw [hcaller, show (W.state.get Posm.addr).code = Posm.code from hposm]
    exact Posm.code_not_designator
  refine (PoolManager.GasUnlock.to_callback_call_warm R (Lp.flagClear_of_locked hrec hlock) hnd
    hdepth hfresh (by rw [hcaller]; exact warm) hg hG).mono ?_
  rintro q ⟨hpc, hctx, hsh, hstep⟩
  have hw : (PoolManager.GasUnlock.callbackChild ctx W q.state g 100).checkpoint.world =
      Lp.unlockedWorld W := hsh.world.trans (Lp.unlockedWorld_eq W hrec)
  have hpre : ¬ (PoolManager.GasUnlock.callbackChild ctx W q.state g
      100).message.context.block.rules.isPrecompile ctx.caller := by
    show ctx.caller ∉ ctx.block.rules.precompiles
    rw [hcaller]
    exact (forks_notPrecompile _ hfork).2
  obtain ⟨cr, hent, hpc0, hctx0, hsh0⟩ := enter_call_fresh
    (f := PoolManager.GasUnlock.callbackChild ctx W q.state g 100) (a := ctx.caller) rfl rfl rfl
    hpre
  rw [hw] at hsh0
  refine ⟨hpc, hctx, hsh.gas, _, _, cr, hstep, PoolManager.GasUnlock.callbackChild_gas_ge_warm,
    PoolManager.GasUnlock.callbackChild_gas_le, rfl, hrec, hcaller, ?_, rfl, ?_, rfl, rfl, ?_,
    hw, hent, hpc0, hctx0, hsh0⟩
  · show (W.state.get ctx.caller).code = Posm.code
    rw [hcaller]
    exact hposm
  · show (false || ctx.isStatic) = false
    rw [hstatic]
    rfl
  · dsimp only [PoolManager.GasUnlock.callbackChild, callMessage]
    rw [hcd]
    exact Lp.callback_calldata t x min0 min1 c0 c1 r

end Blanc.V4
