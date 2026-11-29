import Blanc.Lift.UniswapV4.PoolManager.QuietWorld
import Blanc.Lift.UniswapV4.PoolManager.ClearDispatchSpine
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers
import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice
import Blanc.Lift.UniswapV4.PoolManager.DispatchCoverage
import Blanc.Lift.CallBoundary
import Blanc.Uniswap.V4.Layout

/-!
# `PoolManager.unlock(bytes)` spine walk (`0x48c89491`)

Lifts `unlock(bytes)` (`cert.prog[218] = t_226a_c218`, post-callback `cert.prog[36] = t_2359_c36`):
1. `unlock_spineHist`: establishes `SpineHist (unlockOb F.start.context F.start.state.world) [] F`
   for any finished PoolManager frame selecting `unlock(bytes)`.
2. `unlock_spineData`: extracts the unique `CALL` spine node `callNode` in `F.run.spine`,
   the entry lock check (`tload unlockedSlot = 0`), pre-call state & transient store
   (`unlockedSlot := 1`, persistent storage unchanged), the outgoing `unlockCallback(bytes)` call
   spawn (`value = 0`), zero hashes throughout (`segPreN = []`), and the post-callback relock
   (`tload countSlot = 0` at `nx`, `unlockedSlot := 0` at every finishing node).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain Blanc.V4

/-- Selector constant for `unlock(bytes)`. -/
def selUnlock : Nat := selector "unlock(bytes)"

theorem selUnlock_eq : selUnlock = 0x48c89491 := by decide +kernel

/-- Selector constant for `unlockCallback(bytes)`. -/
def selUnlockCallback : Nat := selector "unlockCallback(bytes)"

theorem selUnlockCallback_eq : selUnlockCallback = 0x91dd7346 := by decide +kernel

/-- Every node on the post-callback unlock spine carries zero `SSTORE`s, zero `CALL`s,
zero `.message` ops, zero `KECCAK256`s, and relocks `unlockedSlot := 0` before any finish. -/
def UnlockPost (ctx0 : CallContext) (nx : Frame.Run.Node) : Prop :=
  (∀ w ∈ Frame.Run.spine nx.run,
    ¬ IsSStoreNode w ∧ IsCallNode w = false ∧ ¬ IsMessageOp w ∧ nodeHash w = []) ∧
  tload ctx0.recipient nx.start.state.world countSlot = 0 ∧
  ∀ m ∈ Frame.Run.spine nx.run, IsFinishNode m = true →
    m.start.state.world.state = nx.start.state.world.state ∧
    (m.start.state.world.transientStorage.getD ctx0.recipient .empty).get unlockedSlotU256 = 0 ∧
    (∀ k, k ≠ unlockedSlotU256 →
      (m.start.state.world.transientStorage.getD ctx0.recipient .empty).get k =
        (nx.start.state.world.transientStorage.getD ctx0.recipient .empty).get k) ∧
    (∀ a, a ≠ ctx0.recipient →
      m.start.state.world.transientStorage.getD a .empty =
        nx.start.state.world.transientStorage.getD a .empty)

/-- Node observer for `unlock(bytes)`. -/
def unlockOb (ctx0 : CallContext) (w0 : World) : NodeOb where
  sstore := fun _ _ => False
  tstore := fun H w =>
    H = [] ∧
    TStoreKey w = unlockedSlotU256 ∧
    (∀ nx, w.parentNext = some nx →
      nx.start.state.world.state = w.start.state.world.state ∧
      (∀ a' k', (nx.start.state.world.transientStorage.getD a' .empty).get k' =
        if a' = w.start.context.recipient ∧ k' = unlockedSlotU256 then TStoreVal w
        else (w.start.state.world.transientStorage.getD a' .empty).get k'))
  call := fun H w =>
    H = [] ∧
    w.start.context = ctx0 ∧
    tload ctx0.recipient w0 unlockedSlot = 0 ∧
    w.start.state.world.state = w0.state ∧
    (∀ a' k', (w.start.state.world.transientStorage.getD a' .empty).get k' =
      if a' = ctx0.recipient ∧ k' = unlockedSlotU256 then 1
      else (w0.transientStorage.getD a' .empty).get k') ∧
    (∃ sp, nodeSpawn w = some sp ∧
      sp.child.message.kind = .call ∧
      sp.child.message.context.isStatic = ctx0.isStatic ∧
      sp.child.message.context.caller = ctx0.recipient ∧
      sp.child.message.context.recipient = ctx0.caller ∧
      sp.child.message.context.value = 0 ∧
      calldataSelector sp.child.message.context.calldata = selUnlockCallback) ∧
    (∀ out sf nx, w.exit = .ok (.finished out sf) → w.parentNext = some nx →
      UnlockPost ctx0 nx)
  finish := fun H _ => H = []

/-- Structured spine summary for a finished `unlock(bytes)` frame. -/
structure UnlockSpineData (F : Frame.Run.Node) where
  callNode : Frame.Run.Node
  callMem : callNode ∈ Frame.Run.spine F.run
  isCall : IsCallNode callNode = true
  uniqueCall : ∀ w ∈ Frame.Run.spine F.run, IsCallNode w = true → w = callNode
  lockedStart : tload F.start.context.recipient F.start.state.world unlockedSlot = 0
  noSStore : ∀ w ∈ Frame.Run.spine F.run, ¬ IsSStoreNode w
  noHash : ∀ w ∈ Frame.Run.spine F.run, nodeHash w = []
  callState : callNode.start.state.world.state = F.start.state.world.state
  callTransient :
    (callNode.start.state.world.transientStorage.getD F.start.context.recipient .empty).get
        unlockedSlotU256 = 1 ∧
      (∀ k, k ≠ unlockedSlotU256 →
        (callNode.start.state.world.transientStorage.getD F.start.context.recipient .empty).get k =
          (F.start.state.world.transientStorage.getD F.start.context.recipient .empty).get k) ∧
      (∀ a, a ≠ F.start.context.recipient →
        callNode.start.state.world.transientStorage.getD a .empty =
          F.start.state.world.transientStorage.getD a .empty)
  spawn : ∃ sp, nodeSpawn callNode = some sp ∧
    sp.child.message.kind = .call ∧
    sp.child.message.context.isStatic = F.start.context.isStatic ∧
    sp.child.message.context.caller = F.start.context.recipient ∧
    sp.child.message.context.recipient = F.start.context.caller ∧
    sp.child.message.context.value = 0 ∧
    calldataSelector sp.child.message.context.calldata = selUnlockCallback
  post : ∀ nx, callNode.parentNext = some nx → UnlockPost F.start.context nx

/-! ### World-threading CPS helpers for `SFunc.RunSpine` -/

section UnlockCPS

private theorem byteEq_of_eq_l {m₁ m₂ m₃ : Memory} (h : m₁ = m₂) (h' : m₂.ByteEq m₃) :
    m₁.ByteEq m₃ := fun j => (congrArg (fun m => m.byteAt j) h).trans (h' j)

private theorem parentNext_quiet_of_opQuietH {nd nx : Frame.Run.Node}
    (hpn : nd.parentNext = some nx)
    (hq : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true) :
    nx.start.state.world.state = nd.start.state.world.state ∧
    nx.start.state.world.transientStorage = nd.start.state.world.transientStorage := by
  have hns : nd.start.context.code.getOp nd.start.pc ≠ some (.next (.plain .sstore)) :=
    fun h => by rw [h] at hq; cases hq
  have hnt : nd.start.context.code.getOp nd.start.pc ≠ some (.next (.plain .tstore)) :=
    fun h => by rw [h] at hq; cases hq
  have hnomsg : ∀ m, nd.start.context.code.getOp nd.start.pc ≠ some (.next (.message m)) :=
    fun m h => by rw [h] at hq; cases hq
  rcases nd with ⟨r, ex, run⟩
  cases run with
  | next hst _ =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
    subst nx
    have hw := step_next_world_words_of_noMsg hst hnomsg
    exact ⟨hw.1 hns, hw.2 hnt⟩
  | callDone hs _ _ _ =>
    exfalso
    unfold step at hs
    cases hgo : r.getOp with
    | none => rw [hgo] at hs; cases hs
    | some op =>
      rw [hgo] at hs
      cases op with
      | halt _ => simp only [Except.map] at hs; split at hs <;> cases hs
      | jump _ => have hs' := Except.ok.inj hs; unfold Step.ofJump at hs'; split at hs' <;> cases hs'
      | next n =>
        cases n with
        | message m => exact hnomsg m hgo
        | _ =>
          have hs' := Except.ok.inj hs; dsimp only [NextOp.step] at hs'
          unfold Step.ofHalt at hs'; split at hs' <;> cases hs'
  | callRan hs _ _ _ _ =>
    exfalso
    unfold step at hs
    cases hgo : r.getOp with
    | none => rw [hgo] at hs; cases hs
    | some op =>
      rw [hgo] at hs
      cases op with
      | halt _ => simp only [Except.map] at hs; split at hs <;> cases hs
      | jump _ => have hs' := Except.ok.inj hs; unfold Step.ofJump at hs'; split at hs' <;> cases hs'
      | next n =>
        cases n with
        | message m => exact hnomsg m hgo
        | _ =>
          have hs' := Except.ok.inj hs; dsimp only [NextOp.step] at hs'
          unfold Step.ofHalt at hs'; split at hs' <;> cases hs'
  | halt | callDoneEnd | callRanEnd => cases hpn

private theorem cpsU_next {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem mem' : Memory} {st' : List U256}
    {nd : Frame.Run.Node} {n : NextOp} {f : SFunc} {endN : Option Frame.Run.Node}
    (hq : OpQuietH (some (.next n)) = true)
    (hs : SFunc.RunSpine cert nd (.next n f) endN)
    (hc : nd.start.context = ctx)
    (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (hstep : ∀ nx, NextOp.At nd.start.context.code nd.start.pc n →
      NextOp.Run nd.start.context nd.start.state n nx.start.state →
      nx.start.state.stack = st' ∧ nx.start.state.memory.ByteEq mem')
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = st' → nx.start.state.memory.ByteEq mem' →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    have hq_nd : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; exact hq
    have hw_nx := parentNext_quiet_of_opQuietH hpn hq_nd
    obtain ⟨hst', hm'⟩ := hstep _ hop hrun
    exact SpineSegH.step_quiet hq_nd hpn (k _ hs'
      ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst' hm'
      ⟨hw_nx.1.trans hw.1, hw_nx.2.trans hw.2⟩)

private theorem cpsU_push {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {bs : Bytes} {hb : bs.length ≤ 32} {st : List U256}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.next (.push bs hb) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = bs.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN :=
  cpsU_next rfl hs hc hm hw (fun _ _ hrun => by
    obtain ⟨hst', hm', _⟩ := step_push hrun
    rw [hst] at hst'
    exact ⟨hst', byteEq_of_eq_l hm' hm⟩) k

private theorem cpsU_dup {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {i : Fin 16} {v : U256} {st : List U256}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.dup i)) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hv : st[i.val]? = some v) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN :=
  cpsU_next rfl hs hc hm hw (fun _ _ hrun => by
    have hv' : nd.start.state.stack[i.val]? = some v := by rw [hst]; exact hv
    obtain ⟨hst', hm', _⟩ := step_dup hv' hrun
    rw [hst] at hst'
    exact ⟨hst', byteEq_of_eq_l hm' hm⟩) k

private theorem cpsU_swap {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {i : Fin 16} {x y : U256} {xs : List U256}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.swap i)) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = x :: xs)
    (hy : xs[i.val]? = some y) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = y :: xs.set i.val x → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN :=
  cpsU_next rfl hs hc hm hw (fun _ _ hrun => by
    obtain ⟨hst', hm', _⟩ := step_swap hst hy hrun
    exact ⟨hst', byteEq_of_eq_l hm' hm⟩) k

private theorem cpsU_pop {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {x : U256} {rest : List U256}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.next (.plain .pop) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = x :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN :=
  cpsU_next rfl hs hc hm hw (fun _ _ hrun => by
    obtain ⟨hst', hm', _⟩ := step_pop hst hrun
    exact ⟨hst', byteEq_of_eq_l hm' hm⟩) k

private theorem cpsU_unary {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {op : PlainOp} {fn : U256 → U256} {cost : Nat} {x : U256} {rest : List U256}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word (.unary fn cost))
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = x :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN :=
  cpsU_next hq hs hc hm hw (fun _ _ hrun => by
    obtain ⟨hst', hm', _⟩ := step_unary hf hst hrun
    exact ⟨hst', byteEq_of_eq_l hm' hm⟩) k

private theorem cpsU_binary {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat} {x y : U256}
    {rest : List U256} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word (.binary fn cost))
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = x :: y :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN :=
  cpsU_next hq hs hc hm hw (fun _ _ hrun => by
    obtain ⟨hst', hm', _⟩ := step_binary hf hst hrun
    exact ⟨hst', byteEq_of_eq_l hm' hm⟩) k

private theorem cpsU_binary_shift {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat} {x y : U256}
    {rest : List U256} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word { WordRow.binary fn cost with available := OpcodeRules.shifts })
    (hs : SFunc.RunSpine cert nd (.next (.plain op) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = x :: y :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN :=
  cpsU_next hq hs hc hm hw (fun _ _ hrun => by
    obtain ⟨hst', hm', _⟩ := step_binary_shift hf hst hrun
    exact ⟨hst', byteEq_of_eq_l hm' hm⟩) k

private theorem cpsU_mload {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {i : U256} {rest : List U256}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.next (.plain .mload) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = i :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = mem.wordAt i.toNat :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN :=
  cpsU_next rfl hs hc hm hw (fun _ _ hrun => by
    obtain ⟨hst', hm', _⟩ := step_mload hst hrun
    rw [Memory.wordAt_eq_of_agreeOn (hm.agreeOn _ _)] at hst'
    exact ⟨hst', byteEq_of_eq_l hm' hm⟩) k

private theorem cpsU_mstore {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {i x : U256} {rest : List U256}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.next (.plain .mstore) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = i :: x :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq (mem.write i.toNat x.toBytes) →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN :=
  cpsU_next rfl hs hc hm hw (fun _ _ hrun => by
    obtain ⟨hst', hm', _⟩ := step_mstore hst hrun
    exact ⟨hst', byteEq_of_eq_l hm' (byteEq_write hm i.toNat x.toBytes)⟩) k

private theorem cpsU_calldataload {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {x : U256} {rest : List U256}
    {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.next (.plain .calldataload) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = x :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = calldataWord ctx.calldata x.toNat :: rest →
      nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN :=
  cpsU_next rfl hs hc hm hw (fun _ _ hrun => by
    obtain ⟨hst', hm', _⟩ := step_calldataload hst hrun
    rw [hc] at hst'
    exact ⟨hst', byteEq_of_eq_l hm' hm⟩) k

private theorem cpsU_calldatasize {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {st : List U256} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.next (.plain .calldatasize) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.calldata.length.toU256 :: st →
      nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN :=
  cpsU_next rfl hs hc hm hw (fun _ _ hrun => by
    obtain ⟨hst', hm', _⟩ := step_calldatasize hrun
    rw [hst, hc] at hst'
    exact ⟨hst', byteEq_of_eq_l hm' hm⟩) k

private theorem cpsU_callvalue {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {st : List U256} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.next (.plain .callvalue) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.value :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN :=
  cpsU_next rfl hs hc hm hw (fun _ _ hrun => by
    obtain ⟨hst', hm', _⟩ := step_callvalue hrun
    rw [hst, hc] at hst'
    exact ⟨hst', byteEq_of_eq_l hm' hm⟩) k

private theorem cpsU_caller {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {st : List U256} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.next (.plain .caller) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.caller.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN :=
  cpsU_next rfl hs hc hm hw (fun _ _ hrun => by
    obtain ⟨hst', hm', _⟩ := step_caller hrun
    rw [hst, hc] at hst'
    exact ⟨hst', byteEq_of_eq_l hm' hm⟩) k

private theorem cpsU_gas {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {st : List U256} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.next (.plain .gas) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (k : ∀ nx (g : U256), SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = g :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hm', _⟩ := step_gas hrun
    have hq' : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl
    have hw_nx := parentNext_quiet_of_opQuietH hpn hq'
    exact SpineSegH.step_quiet hq' hpn (k _ _ hs'
      ((Blanc.Lift.parentNext_context hpn).1.trans hc) (hst ▸ hst')
      (byteEq_of_eq_l hm' hm) ⟨hw_nx.1.trans hw.1, hw_nx.2.trans hw.2⟩)

private theorem cpsU_dest {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {st : List U256} {nd : Frame.Run.Node} {f : SFunc}
    {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.dest f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = st)
    (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN := by
  cases hs with
  | dest hop hpn hb hs' =>
    have hq := quietH_jump hop
    have hw_nx := parentNext_quiet_of_opQuietH hpn hq
    exact SpineSegH.step_quiet hq hpn (k _ hs'
      ((Blanc.Lift.parentNext_context hpn).1.trans hc)
      ((Burn.stack_eq hb).trans hst) (byteEq_of_eq_l (Burn.memory_eq hb) hm)
      ⟨hw_nx.1.trans hw.1, hw_nx.2.trans hw.2⟩)

private theorem cpsU_branch {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {d w : U256} {rest : List U256} {nd : Frame.Run.Node} {f g : SFunc}
    {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.branch f g) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = d :: w :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (kf : ∀ nx, w = 0 → SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN)
    (kg : ∀ nx, w ≠ 0 → SFunc.RunSpine cert nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN := by
  cases hs with
  | zero d' hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hw0, hst'⟩ := List.cons.inj hpb |> fun ⟨h1, h2⟩ =>
      ⟨h1, (List.cons.inj h2).1, (List.cons.inj h2).2⟩
    have hq := quietH_jump hop
    have hw_nx := parentNext_quiet_of_opQuietH hpn hq
    exact SpineSegH.step_quiet hq hpn (kf _ hw0.symm hs'
      ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst'.symm
      (byteEq_of_eq_l pb.memory_eq hm) ⟨hw_nx.1.trans hw.1, hw_nx.2.trans hw.2⟩)
  | succ d' w' hwnz hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hweq, hst'⟩ := List.cons.inj hpb |> fun ⟨h1, h2⟩ =>
      ⟨h1, (List.cons.inj h2).1, (List.cons.inj h2).2⟩
    have hq := quietH_jump hop
    have hw_nx := parentNext_quiet_of_opQuietH hpn hq
    exact SpineSegH.step_quiet hq hpn (kg _ (hweq ▸ hwnz) hs'
      ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst'.symm
      (byteEq_of_eq_l pb.memory_eq hm) ⟨hw_nx.1.trans hw.1, hw_nx.2.trans hw.2⟩)

private theorem cpsU_branchTo {w0 : World} {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {d w : U256} {rest : List U256} {nd : Frame.Run.Node} {f : SFunc} {jIdx : Nat}
    {endN : Option Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd (.branchTo f jIdx) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = d :: w :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (kf : ∀ nx, w = 0 → SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN)
    (kg : ∀ nx g, w ≠ 0 → cert.prog[jIdx]? = some g → SFunc.RunSpine cert nx g endN →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) H nx endN) :
    SpineSegH O (fun _ _ => False) H nd endN := by
  cases hs with
  | toZero d' hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hw0, hst'⟩ := List.cons.inj hpb |> fun ⟨h1, h2⟩ =>
      ⟨h1, (List.cons.inj h2).1, (List.cons.inj h2).2⟩
    have hq := quietH_jump hop
    have hw_nx := parentNext_quiet_of_opQuietH hpn hq
    exact SpineSegH.step_quiet hq hpn (kf _ hw0.symm hs'
      ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst'.symm
      (byteEq_of_eq_l pb.memory_eq hm) ⟨hw_nx.1.trans hw.1, hw_nx.2.trans hw.2⟩)
  | toSucc d' w' hwnz hg hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hweq, hst'⟩ := List.cons.inj hpb |> fun ⟨h1, h2⟩ =>
      ⟨h1, (List.cons.inj h2).1, (List.cons.inj h2).2⟩
    have hq := quietH_jump hop
    have hw_nx := parentNext_quiet_of_opQuietH hpn hq
    exact SpineSegH.step_quiet hq hpn (kg _ _ (hweq ▸ hwnz) hg hs'
      ((Blanc.Lift.parentNext_context hpn).1.trans hc) hst'.symm
      (byteEq_of_eq_l pb.memory_eq hm) ⟨hw_nx.1.trans hw.1, hw_nx.2.trans hw.2⟩)

syntax "step_u" : tactic

open Lean in
macro_rules
  | `(tactic| step_u) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let nx := mkIdent `nx
    `(tactic|
      first
      | (apply cpsU_dest $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsU_push $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsU_dup $hs $hc $hst rfl $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsU_swap $hs $hc $hst rfl $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsU_pop $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsU_unary (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsU_binary (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsU_binary_shift (by decide) rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsU_mload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsU_mstore $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsU_calldataload $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsU_calldatasize $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsU_callvalue $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsU_caller $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsU_gas $hs $hc $hst $hm $hw; intro $nx _ $hs $hc $hst $hm $hw))

macro "step_u_all" : tactic => `(tactic| repeat step_u)

end UnlockCPS

/-! ### Post-callback clean checkers and `c36` walk -/

private def straightLineReturn : SFunc → Bool
  | .next n f => OpQuietH (some (.next n)) && straightLineReturn f
  | .last .return_ => true
  | _ => false

private def reaches36 (mask : List Bool) : SFunc → Bool
  | .next n f => OpQuietH (some (.next n)) && reaches36 mask f
  | .pcAt _ f => reaches36 mask f
  | .dest f => reaches36 mask f
  | .branch f g => reaches36 mask f && reaches36 mask g
  | .branchTo f k => reaches36 mask f && mask.getD k false
  | .jump k => (k == 36) || mask.getD k false
  | .callNext k f => mask.getD k false && reaches36 mask f
  | .last .revert => true
  | _ => false

private theorem entriesNoMessage_quietMask : entriesNoMessage cert.prog quietMask = true := by
  unfold entriesNoMessage
  simp only [Bool.and_eq_true]
  refine ⟨by decide +kernel, ?_⟩
  rw [List.all_eq_true]
  intro k hk
  have hent := entriesQuietH_ok
  unfold entriesQuietH at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  rcases hent.2 k (List.mem_range.mp hk) with hf | hok
  · exact Bool.or_eq_true _ _ |>.mpr (Or.inl hf)
  · refine Bool.or_eq_true _ _ |>.mpr (Or.inr ?_)
    cases hg : cert.prog[k]? with
    | none => rw [hg] at hok; cases hok
    | some g =>
      rw [hg, Option.elim_some] at hok ⊢
      exact quietH_implies_noMessage quietMask g hok

private theorem false_of_revertOnly_sp {nd : Frame.Run.Node} {f : SFunc} {out : Bytes}
    {sf : Frame.State} (hfin : nd.exit = .ok (.finished out sf))
    (hrev : sfuncIsRevertOnly f = true) (hs : SFunc.RunSpine cert nd f none) : False :=
  runp_revertOnly_fin (P := fun _ _ => False) hrev
    (hs.toRunP (ex := .finished out sf) (VisitOf.self nd.run) (fun _ => hfin))

private theorem exists_finish_of_exit_fin :
    ∀ {r : Frame.Running} {ex : Except Fault Frame.Exit} (t : Frame.Run r (.exit ex))
      {out : Bytes} {sf : Frame.State},
      ex = .ok (.finished out sf) →
      ∃ m ∈ Frame.Run.spine t, IsFinishNode m = true
  | r, _, .halt hhalt, out, sf, hfin => by
    subst hfin
    exact ⟨⟨r, .ok (.finished out sf), .halt hhalt⟩, List.mem_singleton.mpr rfl, rfl⟩
  | _, _, .next _ rest, _, _, hfin => by
    obtain ⟨m, hm, hfm⟩ := exists_finish_of_exit_fin rest hfin
    exact ⟨m, by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hm, hfm⟩
  | _, _, .callDone _ _ _ rest, _, _, hfin => by
    obtain ⟨m, hm, hfm⟩ := exists_finish_of_exit_fin rest hfin
    exact ⟨m, by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hm, hfm⟩
  | _, _, .callRan _ _ _ _ rest, _, _, hfin => by
    obtain ⟨m, hm, hfm⟩ := exists_finish_of_exit_fin rest hfin
    exact ⟨m, by rw [Frame.Run.spine]; exact List.mem_cons_of_mem _ hm, hfm⟩
  | _, _, .callDoneEnd _ _ _, _, _, hfin => by subst hfin; simp_all only [reduceCtorEq]
  | _, _, .callRanEnd _ _ _ _, _, _, hfin => by subst hfin; simp_all only [reduceCtorEq]

private theorem false_of_quietH_fin {nd : Frame.Run.Node} {f : SFunc} {out : Bytes}
    {sf : Frame.State} (hfin : nd.exit = .ok (.finished out sf))
    (hq : f.quietH quietMask = true) (hs : SFunc.RunSpine cert nd f none) : False := by
  have hhist := hs.hist_of_quiet (O := ⟨fun _ _ => True, fun _ _ => True, fun _ _ => True,
    fun _ _ => False⟩) (H := []) entriesQuietH_ok hq (fun _ h => by cases h)
  obtain ⟨m, hm, hfm⟩ := exists_finish_of_exit_fin nd.run hfin
  obtain ⟨_, _, at_m⟩ := hhist.mem hm
  exact at_m.2.2.2 hfm

private theorem postStep_of_opQuietH {w : Frame.Run.Node}
    (hq : OpQuietH (w.start.context.code.getOp w.start.pc) = true) :
    ¬ IsSStoreNode w ∧ ¬ IsTStoreNode w ∧ IsCallNode w = false ∧
      ¬ IsMessageOp w ∧ nodeHash w = [] := by
  have hns : ¬ IsSStoreNode w := fun hs => by
    rw [show w.start.context.code.getOp w.start.pc = _ from hs.1] at hq; cases hq
  have hnt : ¬ IsTStoreNode w := fun ht => by
    rw [show w.start.context.code.getOp w.start.pc = _ from ht] at hq; cases hq
  have hnc : IsCallNode w = false := by
    cases hc : IsCallNode w
    · rfl
    · obtain ⟨_, hm⟩ := isCallNode_getOp hc; rw [hm] at hq; cases hq
  have hnomsg : ¬ IsMessageOp w := fun ⟨m, hm⟩ => by rw [hm] at hq; cases hq
  have hnh : nodeHash w = [] := nodeHash_of_ne fun h => by rw [h] at hq; cases hq
  exact ⟨hns, hnt, hnc, hnomsg, hnh⟩

private theorem straightLineReturn_props {nd : Frame.Run.Node} {f : SFunc}
    (hf : straightLineReturn f = true) (hs : SFunc.RunSpine cert nd f none) :
    (∀ w ∈ Frame.Run.spine nd.run,
      ¬ IsSStoreNode w ∧ ¬ IsTStoreNode w ∧ IsCallNode w = false ∧
      ¬ IsMessageOp w ∧ nodeHash w = []) ∧
    (∀ m ∈ Frame.Run.spine nd.run, IsFinishNode m = true →
      m.start.state.world.state = nd.start.state.world.state ∧
      m.start.state.world.transientStorage = nd.start.state.world.transientStorage) := by
  induction hs with
  | @next nd nx n f' _ hAt hrun hpn hstep hs' ih =>
    simp only [straightLineReturn, Bool.and_eq_true] at hf
    have hq : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hAt]; exact hf.1
    have hps := postStep_of_opQuietH hq
    have hw := parentNext_quiet_of_opQuietH hpn hq
    obtain ⟨ih1, ih2⟩ := ih hf.2
    refine ⟨fun w hw_mem => ?_, fun m hm_mem hm_fin => ?_⟩
    · rw [spine_of_parentNext_some hpn, List.mem_cons] at hw_mem
      rcases hw_mem with rfl | hw_mem
      · exact hps
      · exact ih1 w hw_mem
    · rw [spine_of_parentNext_some hpn, List.mem_cons] at hm_mem
      rcases hm_mem with rfl | hm_mem
      · exfalso; obtain ⟨hnone, _⟩ := isFinishNode_end hm_fin; rw [hpn] at hnone; cases hnone
      · obtain ⟨hs1, ht1⟩ := ih2 m hm_mem hm_fin
        exact ⟨hs1.trans hw.1, ht1.trans hw.2⟩
  | @last nd l ex hop hrun hpn hex =>
    simp only [straightLineReturn] at hf
    have hl : l = .return_ := by
      cases l <;> first | exact rfl | cases hf
    subst hl
    have hc : nd.start.context.code.getOp nd.start.pc = some (.halt .return_) := hop
    refine ⟨fun w hw_mem => ?_, fun m hm_mem _ => ?_⟩
    · rw [spine_of_parentNext_none hpn, List.mem_singleton] at hw_mem
      subst hw_mem
      refine ⟨fun h => by rw [hc] at h; cases h, fun h => by rw [hc] at h; cases h, ?_, ?_, ?_⟩
      · cases hc0 : IsCallNode nd
        · rfl
        · obtain ⟨_, hm⟩ := isCallNode_getOp hc0; rw [hc] at hm; cases hm
      · rintro ⟨m, hm⟩; rw [hc] at hm; cases hm
      · exact nodeHash_of_ne (by rw [hc]; intro h; cases h)
    · rw [spine_of_parentNext_none hpn, List.mem_singleton] at hm_mem
      subst hm_mem
      exact ⟨rfl, rfl⟩
  | zero => cases hf
  | succ => cases hf
  | toZero => cases hf
  | toSucc => cases hf
  | dest => cases hf
  | jump => cases hf
  | callHalt => cases hf
  | pcAt => cases hf

private theorem spineSegH_of_straightLine {O : NodeOb} {nd : Frame.Run.Node} {f : SFunc}
    (hf : straightLineReturn f = true) (hs : SFunc.RunSpine cert nd f none)
    (hfinOb : ∀ m, O.finish [] m) :
    SpineSegH O (fun _ _ => False) [] nd none := by
  induction hs with
  | @next nd nx n f' _ hAt _ hpn _ _ ih =>
    simp only [straightLineReturn, Bool.and_eq_true] at hf
    have hq : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hAt]; exact hf.1
    exact SpineSegH.step_quiet hq hpn (ih hf.2)
  | @last nd l ex hop hrun hpn hex =>
    simp only [straightLineReturn] at hf
    have hl : l = .return_ := by
      cases l <;> first | exact rfl | cases hf
    subst hl
    have hc : nd.start.context.code.getOp nd.start.pc = some (.halt .return_) := hop
    refine ⟨[], fun _ => ?_, fun _ h => by cases h⟩
    unfold SpineHist
    rw [spine_of_parentNext_none hpn]
    refine ⟨⟨fun h => by rw [hc] at h; cases h, fun h => by rw [hc] at h; cases h, ?_, ?_⟩, trivial⟩
    · intro hcl; obtain ⟨_, hm⟩ := isCallNode_getOp hcl; rw [hc] at hm; cases hm
    · intro _; exact hfinOb nd
  | zero => cases hf
  | succ => cases hf
  | toZero => cases hf
  | toSucc => cases hf
  | dest => cases hf
  | jump => cases hf
  | callHalt => cases hf
  | pcAt => cases hf

private theorem t_2381_relock {ctx0 : CallContext} {w0 : World} {nd : Frame.Run.Node}
    (hs : SFunc.RunSpine cert nd t_2381_c36 none) (hc : nd.start.context = ctx0) :
    SpineSegH (unlockOb ctx0 w0) (fun _ _ => False) [] nd none ∧
      (∀ w ∈ Frame.Run.spine nd.run,
        ¬ IsSStoreNode w ∧ IsCallNode w = false ∧ ¬ IsMessageOp w ∧ nodeHash w = []) ∧
      ∀ m ∈ Frame.Run.spine nd.run, IsFinishNode m = true →
        m.start.state.world.state = nd.start.state.world.state ∧
        (m.start.state.world.transientStorage.getD ctx0.recipient .empty).get unlockedSlotU256 = 0 ∧
        (∀ k, k ≠ unlockedSlotU256 →
          (m.start.state.world.transientStorage.getD ctx0.recipient .empty).get k =
            (nd.start.state.world.transientStorage.getD ctx0.recipient .empty).get k) ∧
        (∀ a, a ≠ ctx0.recipient →
          m.start.state.world.transientStorage.getD a .empty =
            nd.start.state.world.transientStorage.getD a .empty) := by
  dsimp only [t_2381_c36] at hs
  cases hs with | next hop1 hrun1 hpn1 _ hs =>
  have hw1 := parentNext_quiet_of_opQuietH hpn1 (by rw [show _ = Op.next (.push _ _) from hop1]; rfl)
  have hps1 := postStep_of_opQuietH (by rw [show _ = Op.next (.push _ _) from hop1]; rfl)
  have hc1 := (Blanc.Lift.parentNext_context hpn1).1.trans hc
  cases hs with | next hop2 hrun2 hpn2 _ hs =>
  have hw2 := parentNext_quiet_of_opQuietH hpn2 (by rw [show _ = Op.next (.push _ _) from hop2]; rfl)
  have hps2 := postStep_of_opQuietH (by rw [show _ = Op.next (.push _ _) from hop2]; rfl)
  have hc2 := (Blanc.Lift.parentNext_context hpn2).1.trans hc1
  cases hs with | next hop3 hrun3 hpn3 _ hs =>
  have hw3 := parentNext_quiet_of_opQuietH hpn3 (by rw [show _ = Op.next (.plain (.swap 1)) from hop3]; rfl)
  have hps3 := postStep_of_opQuietH (by rw [show _ = Op.next (.plain (.swap 1)) from hop3]; rfl)
  have hc3 := (Blanc.Lift.parentNext_context hpn3).1.trans hc2
  cases hs with | next hop4 hrun4 hpn4 _ hs =>
  obtain ⟨hst4, _, _⟩ := step_push hrun4
  have hw4 := parentNext_quiet_of_opQuietH hpn4 (by rw [show _ = Op.next (.push _ _) from hop4]; rfl)
  have hps4 := postStep_of_opQuietH (by rw [show _ = Op.next (.push _ _) from hop4]; rfl)
  have hc4 := (Blanc.Lift.parentNext_context hpn4).1.trans hc3
  cases hs with | next hop5 hrun5 hpn5 _ hs =>
  obtain ⟨hst5, _, _⟩ := step_push hrun5
  have hw5 := parentNext_quiet_of_opQuietH hpn5 (by rw [show _ = Op.next (.push _ _) from hop5]; rfl)
  have hps5 := postStep_of_opQuietH (by rw [show _ = Op.next (.push _ _) from hop5]; rfl)
  have hc5 := (Blanc.Lift.parentNext_context hpn5).1.trans hc4
  cases hs with | next hop6 hrun6 hpn6 _ hs =>
  have hpre_tr : _ = nd.start.state.world.transientStorage :=
    hw5.2.trans (hw4.2.trans (hw3.2.trans (hw2.2.trans hw1.2)))
  have hpre_st : _ = nd.start.state.world.state :=
    hw5.1.trans (hw4.1.trans (hw3.1.trans (hw2.1.trans hw1.1)))
  have hstk6 : ∃ rest6, _ = unlockedSlotU256 :: 0 :: rest6 := by
    refine ⟨_, ?_⟩
    rw [hst5, hst4]
    rfl
  obtain ⟨rest6, hstk6⟩ := hstk6
  obtain ⟨_, _, htr_st, htr_self, htr_ne, htr_other⟩ := step_tstore_world hstk6 hrun6
  have hc6 := (Blanc.Lift.parentNext_context hpn6).1.trans hc5
  have hps6_hop : _ = some (Op.next (.plain .tstore)) := hop6
  have hnh6 : nodeHash _ = [] := nodeHash_of_ne (by rw [hps6_hop]; intro h; cases h)
  have hnc6 : IsCallNode _ = false := by
    cases hc0 : IsCallNode _
    · rfl
    · obtain ⟨_, hm⟩ := isCallNode_getOp hc0; rw [hps6_hop] at hm; cases hm
  have hnm6 : ¬ IsMessageOp _ := fun ⟨m, hm⟩ => by rw [hps6_hop] at hm; cases hm
  have hns6 : ¬ IsSStoreNode _ := fun ⟨h, _⟩ => by rw [hps6_hop] at h; cases h
  obtain ⟨htail_nodes, htail_fin⟩ := straightLineReturn_props (by decide +kernel) hs
  have htail_seg : SpineSegH (unlockOb ctx0 w0) (fun _ _ => False) [] _ none :=
    spineSegH_of_straightLine (by decide +kernel) hs (fun _ => rfl)
  have hat6 : (unlockOb ctx0 w0).At [] _ := by
    refine ⟨fun h => False.elim (hns6 h), fun _ => ?_, fun hcl => ?_, fun _ => rfl⟩
    · refine ⟨rfl, ?_, fun nx' hnx' => ?_⟩
      · unfold TStoreKey; rw [hstk6]; rfl
      · rw [hpn6] at hnx'; obtain ⟨rfl⟩ := Option.some.inj hnx'
        refine ⟨htr_st, fun a' k' => ?_⟩
        by_cases ha : a' = _
        · subst ha
          rw [if_pos ⟨rfl, _⟩]
          split
          · rename_i heq
            rw [heq.2, htr_self]
            unfold TStoreVal; rw [hstk6]; rfl
          · rename_i hne
            have hk_ne : k' ≠ unlockedSlotU256 := fun hk => hne ⟨rfl, hk⟩
            rw [htr_ne k' hk_ne]
        · rw [if_neg (fun ⟨h, _⟩ => ha h)]
          rw [htr_other a' (fun h => ha h.symm)]
    · rw [hnc6] at hcl; cases hcl
  refine ⟨?_, ?_, ?_⟩
  · refine SpineSegH.step_quiet (by rw [show _ = Op.next (.push _ _) from hop1]; rfl) hpn1
      (SpineSegH.step_quiet (by rw [show _ = Op.next (.push _ _) from hop2]; rfl) hpn2
      (SpineSegH.step_quiet (by rw [show _ = Op.next (.plain (.swap 1)) from hop3]; rfl) hpn3
      (SpineSegH.step_quiet (by rw [show _ = Op.next (.push _ _) from hop4]; rfl) hpn4
      (SpineSegH.step_quiet (by rw [show _ = Op.next (.push _ _) from hop5]; rfl) hpn5
      (SpineSegH.cons hpn6 hat6 (by rw [hnh6, List.append_nil]; exact htail_seg))))))
  · intro w hw_mem
    rw [spine_of_parentNext_some hpn1, List.mem_cons] at hw_mem
    rcases hw_mem with rfl | hw_mem; · exact ⟨hps1.1, hps1.2.2.1, hps1.2.2.2.1, hps1.2.2.2.2⟩
    rw [spine_of_parentNext_some hpn2, List.mem_cons] at hw_mem
    rcases hw_mem with rfl | hw_mem; · exact ⟨hps2.1, hps2.2.1, hps2.2.2.1, hps2.2.2.2⟩
    rw [spine_of_parentNext_some hpn3, List.mem_cons] at hw_mem
    rcases hw_mem with rfl | hw_mem; · exact ⟨hps3.1, hps3.2.2.1, hps3.2.2.2.1, hps3.2.2.2.2⟩
    rw [spine_of_parentNext_some hpn4, List.mem_cons] at hw_mem
    rcases hw_mem with rfl | hw_mem; · exact ⟨hps4.1, hps4.2.2.1, hps4.2.2.2.1, hps4.2.2.2.2⟩
    rw [spine_of_parentNext_some hpn5, List.mem_cons] at hw_mem
    rcases hw_mem with rfl | hw_mem; · exact ⟨hps5.1, hps5.2.2.1, hps5.2.2.2.1, hps5.2.2.2.2⟩
    rw [spine_of_parentNext_some hpn6, List.mem_cons] at hw_mem
    rcases hw_mem with rfl | hw_mem; · exact ⟨hns6, hnc6, hnm6, hnh6⟩
    have ht := htail_nodes w hw_mem
    exact ⟨ht.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2⟩
  · intro m hm_mem hm_fin
    obtain ⟨hnone, _⟩ := isFinishNode_end hm_fin
    rw [spine_of_parentNext_some hpn1, List.mem_cons] at hm_mem
    rcases hm_mem with rfl | hm_mem; · rw [hpn1] at hnone; cases hnone
    rw [spine_of_parentNext_some hpn2, List.mem_cons] at hm_mem
    rcases hm_mem with rfl | hm_mem; · rw [hpn2] at hnone; cases hnone
    rw [spine_of_parentNext_some hpn3, List.mem_cons] at hm_mem
    rcases hm_mem with rfl | hm_mem; · rw [hpn3] at hnone; cases hnone
    rw [spine_of_parentNext_some hpn4, List.mem_cons] at hm_mem
    rcases hm_mem with rfl | hm_mem; · rw [hpn4] at hnone; cases hnone
    rw [spine_of_parentNext_some hpn5, List.mem_cons] at hm_mem
    rcases hm_mem with rfl | hm_mem; · rw [hpn5] at hnone; cases hnone
    rw [spine_of_parentNext_some hpn6, List.mem_cons] at hm_mem
    rcases hm_mem with rfl | hm_mem; · rw [hpn6] at hnone; cases hnone
    obtain ⟨hm_st, hm_tr⟩ := htail_fin m hm_mem hm_fin
    rw [hc5] at htr_self htr_ne htr_other
    refine ⟨hm_st.trans (htr_st.trans hpre_st), ?_, fun k hk => ?_, fun a ha => ?_⟩
    · rw [hm_tr]; exact htr_self
    · rw [hm_tr, htr_ne k hk, hpre_tr]
    · rw [hm_tr, htr_other a ha, hpre_tr]

private theorem c36_unlock_tail {ctx0 : CallContext} {w0 : World} {nd : Frame.Run.Node}
    {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nd t_2359_c36 none) (hc : nd.start.context = ctx0)
    (hfin : nd.exit = .ok (.finished out sf)) :
    SpineSegH (unlockOb ctx0 w0) (fun _ _ => False) [] nd none ∧ UnlockPost ctx0 nd := by
  dsimp only [t_2359_c36] at hs
  cases hs with | dest hop0 hpn0 hb0 hs =>
  have hq0 := quietH_jump hop0
  have hw0 := parentNext_quiet_of_opQuietH hpn0 hq0
  have hps0 := postStep_of_opQuietH hq0
  have hc0 := (Blanc.Lift.parentNext_context hpn0).1.trans hc
  have hfin0 := (Blanc.Lift.parentNext_context hpn0).2.trans hfin
  cases hs with | next hop1 hrun1 hpn1 _ hs =>
  have hq1 : OpQuietH _ = true := by rw [show _ = Op.next (.plain .pop) from hop1]; rfl
  have hw1 := parentNext_quiet_of_opQuietH hpn1 hq1
  have hps1 := postStep_of_opQuietH hq1
  have hc1 := (Blanc.Lift.parentNext_context hpn1).1.trans hc0
  have hfin1 := (Blanc.Lift.parentNext_context hpn1).2.trans hfin0
  cases hs with | next hop2 hrun2 hpn2 _ hs =>
  obtain ⟨hst2, _, _⟩ := step_push hrun2
  have hq2 : OpQuietH _ = true := by rw [show _ = Op.next (.push _ _) from hop2]; rfl
  have hw2 := parentNext_quiet_of_opQuietH hpn2 hq2
  have hps2 := postStep_of_opQuietH hq2
  have hc2 := (Blanc.Lift.parentNext_context hpn2).1.trans hc1
  have hfin2 := (Blanc.Lift.parentNext_context hpn2).2.trans hfin1
  cases hs with | next hop3 hrun3 hpn3 _ hs =>
  obtain ⟨hst3, _, hw3_eq⟩ := step_tload hst2 hrun3
  have hq3 : OpQuietH _ = true := by rw [show _ = Op.next (.plain .tload) from hop3]; rfl
  have hw3 := parentNext_quiet_of_opQuietH hpn3 hq3
  have hps3 := postStep_of_opQuietH hq3
  have hc3 := (Blanc.Lift.parentNext_context hpn3).1.trans hc2
  have hfin3 := (Blanc.Lift.parentNext_context hpn3).2.trans hfin2
  cases hs with | next hop4 hrun4 hpn4 _ hs =>
  obtain ⟨hst4, _, _⟩ := step_push hrun4
  have hq4 : OpQuietH _ = true := by rw [show _ = Op.next (.push _ _) from hop4]; rfl
  have hw4 := parentNext_quiet_of_opQuietH hpn4 hq4
  have hps4 := postStep_of_opQuietH hq4
  have hc4 := (Blanc.Lift.parentNext_context hpn4).1.trans hc3
  have hfin4 := (Blanc.Lift.parentNext_context hpn4).2.trans hfin3
  cases hs with
  | succ _ _ _ _ hpn5 _ hs_rev =>
    exact False.elim (false_of_revertOnly_sp
      ((Blanc.Lift.parentNext_context hpn5).2.trans hfin4) (by decide +kernel) hs_rev)
  | zero _ hop5 hpn5 pb5 hs =>
    have hq5 := quietH_jump hop5
    have hw5 := parentNext_quiet_of_opQuietH hpn5 hq5
    have hps5 := postStep_of_opQuietH hq5
    have hc5 := (Blanc.Lift.parentNext_context hpn5).1.trans hc4
    have hcount : tload ctx0.recipient nd.start.state.world countSlot = 0 := by
      have hpb := pb5.stack_eq
      rw [hst4, hst3, hc2] at hpb
      have hval := (List.cons.inj (List.cons.inj hpb).2).1
      have hpre : _ = nd.start.state.world.transientStorage := hw2.2.trans (hw1.2.trans hw0.2)
      unfold tload
      rw [← countSlotU256_eq, ← hpre]
      exact congrArg U256.toNat hval.symm
    obtain ⟨hseg, hnodes, hfins⟩ := t_2381_relock hs hc5
    have hst_all : _ = nd.start.state.world.state :=
      hw5.1.trans (hw4.1.trans (hw3.1.trans (hw2.1.trans (hw1.1.trans hw0.1))))
    have htr_all : _ = nd.start.state.world.transientStorage :=
      hw5.2.trans (hw4.2.trans (hw3.2.trans (hw2.2.trans (hw1.2.trans hw0.2))))
    refine ⟨SpineSegH.step_quiet hq0 hpn0 (SpineSegH.step_quiet hq1 hpn1
      (SpineSegH.step_quiet hq2 hpn2 (SpineSegH.step_quiet hq3 hpn3
      (SpineSegH.step_quiet hq4 hpn4 (SpineSegH.step_quiet hq5 hpn5 hseg))))), ?_, hcount, ?_⟩
    · intro w hw_mem
      rw [spine_of_parentNext_some hpn0, List.mem_cons] at hw_mem
      rcases hw_mem with rfl | hw_mem; · exact ⟨hps0.1, hps0.2.2.1, hps0.2.2.2.1, hps0.2.2.2.2⟩
      rw [spine_of_parentNext_some hpn1, List.mem_cons] at hw_mem
      rcases hw_mem with rfl | hw_mem; · exact ⟨hps1.1, hps1.2.2.1, hps1.2.2.2.1, hps1.2.2.2.2⟩
      rw [spine_of_parentNext_some hpn2, List.mem_cons] at hw_mem
      rcases hw_mem with rfl | hw_mem; · exact ⟨hps2.1, hps2.2.2.1, hps2.2.2.2.1, hps2.2.2.2.2⟩
      rw [spine_of_parentNext_some hpn3, List.mem_cons] at hw_mem
      rcases hw_mem with rfl | hw_mem; · exact ⟨hps3.1, hps3.2.2.1, hps3.2.2.2.1, hps3.2.2.2.2⟩
      rw [spine_of_parentNext_some hpn4, List.mem_cons] at hw_mem
      rcases hw_mem with rfl | hw_mem; · exact ⟨hps4.1, hps4.2.2.1, hps4.2.2.2.1, hps4.2.2.2.2⟩
      rw [spine_of_parentNext_some hpn5, List.mem_cons] at hw_mem
      rcases hw_mem with rfl | hw_mem; · exact ⟨hps5.1, hps5.2.2.1, hps5.2.2.2.1, hps5.2.2.2.2⟩
      exact hnodes w hw_mem
    · intro m hm_mem hm_fin
      obtain ⟨hnone, _⟩ := isFinishNode_end hm_fin
      rw [spine_of_parentNext_some hpn0, List.mem_cons] at hm_mem
      rcases hm_mem with rfl | hm_mem; · rw [hpn0] at hnone; cases hnone
      rw [spine_of_parentNext_some hpn1, List.mem_cons] at hm_mem
      rcases hm_mem with rfl | hm_mem; · rw [hpn1] at hnone; cases hnone
      rw [spine_of_parentNext_some hpn2, List.mem_cons] at hm_mem
      rcases hm_mem with rfl | hm_mem; · rw [hpn2] at hnone; cases hnone
      rw [spine_of_parentNext_some hpn3, List.mem_cons] at hm_mem
      rcases hm_mem with rfl | hm_mem; · rw [hpn3] at hnone; cases hnone
      rw [spine_of_parentNext_some hpn4, List.mem_cons] at hm_mem
      rcases hm_mem with rfl | hm_mem; · rw [hpn4] at hnone; cases hnone
      rw [spine_of_parentNext_some hpn5, List.mem_cons] at hm_mem
      rcases hm_mem with rfl | hm_mem; · rw [hpn5] at hnone; cases hnone
      obtain ⟨hm_st, hm_u0, hm_ne, hm_a⟩ := hfins m hm_mem hm_fin
      exact ⟨hm_st.trans hst_all, hm_u0, fun k hk => (hm_ne k hk).trans (by rw [htr_all]),
        fun a ha => (hm_a a ha).trans (by rw [htr_all])⟩

private theorem mem_end_of_parentNext_none {c : Cert} :
    ∀ {nd : Frame.Run.Node} {f : SFunc} {mid : Frame.Run.Node},
      SFunc.RunSpine c nd f (some mid) →
      ∀ m ∈ Frame.Run.spine nd.run, m.parentNext = none → m ∈ Frame.Run.spine mid.run := by
  intro nd f mid hs
  induction hs with
  | zero _ _ hpn _ _ ih =>
    intro m hm hnone
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hm
    rcases hm with rfl | hm; · rw [hpn] at hnone; cases hnone
    exact ih m hm hnone
  | succ _ _ _ _ hpn _ _ ih =>
    intro m hm hnone
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hm
    rcases hm with rfl | hm; · rw [hpn] at hnone; cases hnone
    exact ih m hm hnone
  | toZero _ _ hpn _ _ ih =>
    intro m hm hnone
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hm
    rcases hm with rfl | hm; · rw [hpn] at hnone; cases hnone
    exact ih m hm hnone
  | toSucc _ _ _ _ _ hpn _ _ ih =>
    intro m hm hnone
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hm
    rcases hm with rfl | hm; · rw [hpn] at hnone; cases hnone
    exact ih m hm hnone
  | last _ _ hpn _ => exact fun _ _ _ => by cases hpn
  | next _ _ hpn _ _ ih =>
    intro m hm hnone
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hm
    rcases hm with rfl | hm; · rw [hpn] at hnone; cases hnone
    exact ih m hm hnone
  | dest _ hpn _ _ ih =>
    intro m hm hnone
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hm
    rcases hm with rfl | hm; · rw [hpn] at hnone; cases hnone
    exact ih m hm hnone
  | jump _ _ _ hpn _ _ ih =>
    intro m hm hnone
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hm
    rcases hm with rfl | hm; · rw [hpn] at hnone; cases hnone
    exact ih m hm hnone
  | ret _ _ hpn _ =>
    intro m hm hnone
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hm
    rcases hm with rfl | hm; · rw [hpn] at hnone; cases hnone
    exact hm
  | callHalt => exact fun _ _ _ => by contradiction
  | callRet _ _ _ _ hpn _ _ _ _ ih1 ih2 =>
    intro m hm hnone
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hm
    rcases hm with rfl | hm; · rw [hpn] at hnone; cases hnone
    exact ih2 m (ih1 m hm hnone) hnone
  | pcAt _ _ hpn _ _ _ ih =>
    intro m hm hnone
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hm
    rcases hm with rfl | hm; · rw [hpn] at hnone; cases hnone
    exact ih m hm hnone

private theorem quietH_nodes_noHash_aux {c : Cert} {mask : List Bool}
    (hm_ent : entriesQuietH c.prog mask = true) :
    ∀ {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node},
      SFunc.RunSpine c nd f endN → f.quietH mask = true →
      (∀ mid w, endN = some mid → w ∈ Frame.Run.spine mid.run → nodeHash w = []) →
      ∀ w ∈ Frame.Run.spine nd.run, nodeHash w = [] := by
  intro nd f endN hs hf hend w hw
  induction hs generalizing w with
  | zero _ hop hpn _ _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact nodeHash_of_ne (by rw [hop]; intro h; cases h)
    · exact ih hf.1 hend w hw
  | succ _ _ _ hop hpn _ _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact nodeHash_of_ne (by rw [hop]; intro h; cases h)
    · exact ih hf.2 hend w hw
  | toZero _ hop hpn _ _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact nodeHash_of_ne (by rw [hop]; intro h; cases h)
    · exact ih hf.1 hend w hw
  | toSucc _ _ _ hg hop hpn _ _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact nodeHash_of_ne (by rw [hop]; intro h; cases h)
    · exact ih (entry_quietH_of_mask hm_ent hf.2 hg) hend w hw
  | last hop _ hpn _ =>
    rw [spine_of_parentNext_none hpn, List.mem_singleton] at hw
    subst hw
    exact nodeHash_of_ne (by rw [show _ = some (Op.halt _) from hop]; intro h; cases h)
  | @next nd nx n f' endN' hAt _ hpn _ _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · refine nodeHash_of_ne fun h => ?_
      rw [show w.start.context.code.getOp w.start.pc = some (.next n) from hAt] at h
      cases h
      simp only [OpQuietH] at hf; cases hf.1
    · exact ih hf.2 hend w hw
  | dest hop hpn _ _ ih =>
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact nodeHash_of_ne (by rw [hop]; intro h; cases h)
    · exact ih hf hend w hw
  | jump _ hg hop hpn _ _ ih =>
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact nodeHash_of_ne (by rw [hop]; intro h; cases h)
    · exact ih (entry_quietH_of_mask hm_ent hf hg) hend w hw
  | ret _ hop hpn _ =>
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact nodeHash_of_ne (by rw [hop]; intro h; cases h)
    · exact hend _ w rfl hw
  | callHalt _ hg hop hpn _ _ ih =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact nodeHash_of_ne (by rw [hop]; intro h; cases h)
    · exact ih (entry_quietH_of_mask hm_ent hf.1 hg) (fun _ _ hc => by cases hc) w hw
  | callRet _ _ hg hop hpn _ _ _ _ ih1 ih2 =>
    simp only [SFunc.quietH, Bool.and_eq_true] at hf
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact nodeHash_of_ne (by rw [hop]; intro h; cases h)
    · exact ih1 (entry_quietH_of_mask hm_ent hf.1 hg)
        (fun _ u he => by cases he; exact ih2 hf.2 hend u) w hw
  | pcAt hAt _ hpn _ _ _ ih =>
    rw [spine_of_parentNext_some hpn, List.mem_cons] at hw
    rcases hw with rfl | hw
    · exact nodeHash_of_ne (by rw [show _ = some (.next (.plain .pc)) from hAt]; intro h; cases h)
    · exact ih hf hend w hw

private theorem reaches36_run {ctx0 : CallContext} {w0 : World} {nd : Frame.Run.Node}
    {f : SFunc} {out : Bytes} {sf : Frame.State}
    (hr : reaches36 quietMask f = true) (hs : SFunc.RunSpine cert nd f none)
    (hc : nd.start.context = ctx0) (hfin : nd.exit = .ok (.finished out sf)) :
    SpineSegH (unlockOb ctx0 w0) (fun _ _ => False) [] nd none ∧ UnlockPost ctx0 nd := by
  induction hs with
  | @zero nd nx f g _ _ hop hpn _ _ ih =>
    simp only [reaches36, Bool.and_eq_true] at hr
    have hq := quietH_jump hop
    have hps := postStep_of_opQuietH hq
    have hw := parentNext_quiet_of_opQuietH hpn hq
    obtain ⟨hseg, hnodes, hcnt, hfins⟩ := ih hr.1
      ((Blanc.Lift.parentNext_context hpn).1.trans hc) ((Blanc.Lift.parentNext_context hpn).2.trans hfin)
    refine ⟨SpineSegH.step_quiet hq hpn hseg, fun w hw_mem => ?_, ?_, fun m hm_mem hm_fin => ?_⟩
    · rw [spine_of_parentNext_some hpn, List.mem_cons] at hw_mem
      rcases hw_mem with rfl | hw_mem
      · exact ⟨hps.1, hps.2.2.1, hps.2.2.2.1, hps.2.2.2.2⟩
      · exact hnodes w hw_mem
    · unfold tload at hcnt ⊢; rw [← hw.2]; exact hcnt
    · obtain ⟨hnone, _⟩ := isFinishNode_end hm_fin
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hm_mem
      rcases hm_mem with rfl | hm_mem; · rw [hpn] at hnone; cases hnone
      obtain ⟨h1, h2, h3, h4⟩ := hfins m hm_mem hm_fin
      exact ⟨h1.trans hw.1, h2, fun k hk => (h3 k hk).trans (by rw [hw.2]),
        fun a ha => (h4 a ha).trans (by rw [hw.2])⟩
  | @succ nd nx f g _ _ _ _ hop hpn _ _ ih =>
    simp only [reaches36, Bool.and_eq_true] at hr
    have hq := quietH_jump hop
    have hps := postStep_of_opQuietH hq
    have hw := parentNext_quiet_of_opQuietH hpn hq
    obtain ⟨hseg, hnodes, hcnt, hfins⟩ := ih hr.2
      ((Blanc.Lift.parentNext_context hpn).1.trans hc) ((Blanc.Lift.parentNext_context hpn).2.trans hfin)
    refine ⟨SpineSegH.step_quiet hq hpn hseg, fun w hw_mem => ?_, ?_, fun m hm_mem hm_fin => ?_⟩
    · rw [spine_of_parentNext_some hpn, List.mem_cons] at hw_mem
      rcases hw_mem with rfl | hw_mem
      · exact ⟨hps.1, hps.2.2.1, hps.2.2.2.1, hps.2.2.2.2⟩
      · exact hnodes w hw_mem
    · unfold tload at hcnt ⊢; rw [← hw.2]; exact hcnt
    · obtain ⟨hnone, _⟩ := isFinishNode_end hm_fin
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hm_mem
      rcases hm_mem with rfl | hm_mem; · rw [hpn] at hnone; cases hnone
      obtain ⟨h1, h2, h3, h4⟩ := hfins m hm_mem hm_fin
      exact ⟨h1.trans hw.1, h2, fun k hk => (h3 k hk).trans (by rw [hw.2]),
        fun a ha => (h4 a ha).trans (by rw [hw.2])⟩
  | @toZero nd nx f k _ _ hop hpn _ _ ih =>
    simp only [reaches36, Bool.and_eq_true] at hr
    have hq := quietH_jump hop
    have hps := postStep_of_opQuietH hq
    have hw := parentNext_quiet_of_opQuietH hpn hq
    obtain ⟨hseg, hnodes, hcnt, hfins⟩ := ih hr.1
      ((Blanc.Lift.parentNext_context hpn).1.trans hc) ((Blanc.Lift.parentNext_context hpn).2.trans hfin)
    refine ⟨SpineSegH.step_quiet hq hpn hseg, fun w hw_mem => ?_, ?_, fun m hm_mem hm_fin => ?_⟩
    · rw [spine_of_parentNext_some hpn, List.mem_cons] at hw_mem
      rcases hw_mem with rfl | hw_mem
      · exact ⟨hps.1, hps.2.2.1, hps.2.2.2.1, hps.2.2.2.2⟩
      · exact hnodes w hw_mem
    · unfold tload at hcnt ⊢; rw [← hw.2]; exact hcnt
    · obtain ⟨hnone, _⟩ := isFinishNode_end hm_fin
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hm_mem
      rcases hm_mem with rfl | hm_mem; · rw [hpn] at hnone; cases hnone
      obtain ⟨h1, h2, h3, h4⟩ := hfins m hm_mem hm_fin
      exact ⟨h1.trans hw.1, h2, fun k hk => (h3 k hk).trans (by rw [hw.2]),
        fun a ha => (h4 a ha).trans (by rw [hw.2])⟩
  | @toSucc nd nx f g k _ _ _ _ hg hop hpn _ hs' _ =>
    simp only [reaches36, Bool.and_eq_true] at hr
    exact False.elim (false_of_quietH_fin ((Blanc.Lift.parentNext_context hpn).2.trans hfin)
      (entry_quietH_of_mask entriesQuietH_ok hr.2 hg) hs')
  | @last nd l ex hop hrun hpn hex =>
    cases l with
    | revert => exact False.elim (false_of_revertOnly_sp hfin rfl (.last hop hrun hpn hex))
    | stop | return_ | selfdestruct => cases hr
  | @next nd nx n f' _ hAt hrun hpn hstep hs' ih =>
    simp only [reaches36, Bool.and_eq_true] at hr
    have hq : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hAt]; exact hr.1
    have hps := postStep_of_opQuietH hq
    have hw := parentNext_quiet_of_opQuietH hpn hq
    obtain ⟨hseg, hnodes, hcnt, hfins⟩ := ih hr.2
      ((Blanc.Lift.parentNext_context hpn).1.trans hc) ((Blanc.Lift.parentNext_context hpn).2.trans hfin)
    refine ⟨SpineSegH.step_quiet hq hpn hseg, fun w hw_mem => ?_, ?_, fun m hm_mem hm_fin => ?_⟩
    · rw [spine_of_parentNext_some hpn, List.mem_cons] at hw_mem
      rcases hw_mem with rfl | hw_mem
      · exact ⟨hps.1, hps.2.2.1, hps.2.2.2.1, hps.2.2.2.2⟩
      · exact hnodes w hw_mem
    · unfold tload at hcnt ⊢; rw [← hw.2]; exact hcnt
    · obtain ⟨hnone, _⟩ := isFinishNode_end hm_fin
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hm_mem
      rcases hm_mem with rfl | hm_mem; · rw [hpn] at hnone; cases hnone
      obtain ⟨h1, h2, h3, h4⟩ := hfins m hm_mem hm_fin
      exact ⟨h1.trans hw.1, h2, fun k hk => (h3 k hk).trans (by rw [hw.2]),
        fun a ha => (h4 a ha).trans (by rw [hw.2])⟩
  | @dest nd nx f' _ hop hpn _ _ ih =>
    have hq := quietH_jump hop
    have hps := postStep_of_opQuietH hq
    have hw := parentNext_quiet_of_opQuietH hpn hq
    obtain ⟨hseg, hnodes, hcnt, hfins⟩ := ih hr
      ((Blanc.Lift.parentNext_context hpn).1.trans hc) ((Blanc.Lift.parentNext_context hpn).2.trans hfin)
    refine ⟨SpineSegH.step_quiet hq hpn hseg, fun w hw_mem => ?_, ?_, fun m hm_mem hm_fin => ?_⟩
    · rw [spine_of_parentNext_some hpn, List.mem_cons] at hw_mem
      rcases hw_mem with rfl | hw_mem
      · exact ⟨hps.1, hps.2.2.1, hps.2.2.2.1, hps.2.2.2.2⟩
      · exact hnodes w hw_mem
    · unfold tload at hcnt ⊢; rw [← hw.2]; exact hcnt
    · obtain ⟨hnone, _⟩ := isFinishNode_end hm_fin
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hm_mem
      rcases hm_mem with rfl | hm_mem; · rw [hpn] at hnone; cases hnone
      obtain ⟨h1, h2, h3, h4⟩ := hfins m hm_mem hm_fin
      exact ⟨h1.trans hw.1, h2, fun k hk => (h3 k hk).trans (by rw [hw.2]),
        fun a ha => (h4 a ha).trans (by rw [hw.2])⟩
  | @jump nd nx k f' _ _ hg hop hpn _ hs' _ =>
    have hq := quietH_jump hop
    have hps := postStep_of_opQuietH hq
    have hw := parentNext_quiet_of_opQuietH hpn hq
    by_cases hk : k = 36
    · subst hk
      rw [show cert.prog[36]? = some t_2359_c36 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      obtain ⟨hseg, hnodes, hcnt, hfins⟩ := c36_unlock_tail hs'
        ((Blanc.Lift.parentNext_context hpn).1.trans hc) ((Blanc.Lift.parentNext_context hpn).2.trans hfin)
      refine ⟨SpineSegH.step_quiet hq hpn hseg, fun w hw_mem => ?_, ?_, fun m hm_mem hm_fin => ?_⟩
      · rw [spine_of_parentNext_some hpn, List.mem_cons] at hw_mem
        rcases hw_mem with rfl | hw_mem
        · exact ⟨hps.1, hps.2.2.1, hps.2.2.2.1, hps.2.2.2.2⟩
        · exact hnodes w hw_mem
      · unfold tload at hcnt ⊢; rw [← hw.2]; exact hcnt
      · obtain ⟨hnone, _⟩ := isFinishNode_end hm_fin
        rw [spine_of_parentNext_some hpn, List.mem_cons] at hm_mem
        rcases hm_mem with rfl | hm_mem; · rw [hpn] at hnone; cases hnone
        obtain ⟨h1, h2, h3, h4⟩ := hfins m hm_mem hm_fin
        exact ⟨h1.trans hw.1, h2, fun k' hk' => (h3 k' hk').trans (by rw [hw.2]),
          fun a ha => (h4 a ha).trans (by rw [hw.2])⟩
    · simp only [reaches36, Bool.or_eq_true, beq_iff_eq, hk, false_or] at hr
      exact False.elim (false_of_quietH_fin ((Blanc.Lift.parentNext_context hpn).2.trans hfin)
        (entry_quietH_of_mask entriesQuietH_ok hr hg) hs')
  | @callHalt nd nx k f' g _ _ hg hop hpn _ hs' _ =>
    simp only [reaches36, Bool.and_eq_true] at hr
    exact False.elim (false_of_quietH_fin ((Blanc.Lift.parentNext_context hpn).2.trans hfin)
      (entry_quietH_of_mask entriesQuietH_ok hr.1 hg) hs')
  | @callRet nd nx mid k e f' g _ _ _ he hg hop hpn _ hs1 _ hs2 _ ih2 =>
    simp only [reaches36, Bool.and_eq_true] at hr
    have hq := quietH_jump hop
    have hps := postStep_of_opQuietH hq
    have hw_nx := parentNext_quiet_of_opQuietH hpn hq
    have hg_q := entry_quietH_of_mask entriesQuietH_ok hr.1 hg
    have hw_1 := quietH_runSpine_words entriesQuietH_ok hg_q hs1
    have hc_mid := (hs1.end_context.1).trans (Blanc.Lift.parentNext_context hpn).1 |>.trans hc
    have hfin_mid := (hs1.end_context.2).trans ((Blanc.Lift.parentNext_context hpn).2.trans hfin)
    obtain ⟨hseg2, hnodes2, hcnt2, hfins2⟩ := ih2 hr.2 hc_mid hfin_mid
    have hhist1 : SpineHist (unlockOb ctx0 w0) [] nx :=
      hs1.hist_of_quiet entriesQuietH_ok hg_q fun m hm => by
        obtain ⟨rfl⟩ := Option.some.inj hm
        exact hseg2.spineHist
    have hnom1 : ∀ w ∈ Frame.Run.spine nx.run, ¬ IsMessageOp w :=
      hs1.noMessage_spine entriesNoMessage_quietMask (quietH_implies_noMessage quietMask g hg_q)
        fun m w hm hw => by obtain ⟨rfl⟩ := Option.some.inj hm; exact (hnodes2 w hw).2.2.1
    have hseg_all : SpineSegH (unlockOb ctx0 w0) (fun _ _ => False) [] nd none := by
      refine ⟨[], fun _ => spineHist_cons_quiet hpn hq hhist1, fun _ h => by cases h⟩
    refine ⟨hseg_all, fun w hw_mem => ?_, ?_, fun m hm_mem hm_fin => ?_⟩
    · rw [spine_of_parentNext_some hpn, List.mem_cons] at hw_mem
      rcases hw_mem with rfl | hw_mem
      · exact ⟨hps.1, hps.2.2.1, hps.2.2.2.1, hps.2.2.2.2⟩
      · obtain ⟨j, hj, hat⟩ := hhist1.mem hw_mem
        rw [List.nil_append] at hat
        have hns : ¬ IsSStoreNode w := hat.1
        have hnc : IsCallNode w = false := Bool.eq_false_iff.mpr hat.2.2.1
        have hnm : ¬ IsMessageOp w := hnom1 w hw_mem
        have hnh : nodeHash w = [] :=
          quietH_nodes_noHash_aux entriesQuietH_ok hs1 hg_q
            (fun _ u hu hw_u => by cases hu; exact (hnodes2 u hw_u).2.2.2) w hw_mem
        exact ⟨hns, hnc, hnm, hnh⟩
    · unfold tload at hcnt2 ⊢; rw [← hw_nx.2, ← hw_1.2]; exact hcnt2
    · obtain ⟨hnone, _⟩ := isFinishNode_end hm_fin
      rw [spine_of_parentNext_some hpn, List.mem_cons] at hm_mem
      rcases hm_mem with rfl | hm_mem; · rw [hpn] at hnone; cases hnone
      obtain ⟨h1, h2, h3, h4⟩ := hfins2 m (mem_end_of_parentNext_none hs1 m hm_mem hnone) hm_fin
      exact ⟨h1.trans (hw_1.1.trans hw_nx.1), h2,
        fun k' hk' => (h3 k' hk').trans (by rw [hw_1.2, hw_nx.2]),
        fun a ha => (h4 a ha).trans (by rw [hw_1.2, hw_nx.2])⟩
  | pcAt => cases hr

/-! ### Quiet `callNext`, `CALL` node handler, and `c218` entry walk -/

private theorem cpsU_callNext_quiet {w0 : World} {O : NodeOb} {ctx : CallContext}
    {nd : Frame.Run.Node} {k : Nat} {g f : SFunc} {out : Bytes} {sf : Frame.State}
    {d : U256} {rest : List U256} {mem : Memory} {Q : Frame.Run.Node → Prop}
    (hg : cert.prog[k]? = some g) (hq : quietMask.getD k false = true)
    (hs : SFunc.RunSpine cert nd (.callNext k f) none)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = d :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hfin : nd.exit = .ok (.finished out sf))
    (hw : nd.start.state.world.state = w0.state ∧
      nd.start.state.world.transientStorage = w0.transientStorage)
    (hs_mid : ∀ nx mid e, cert.entries[k]? = some e →
      SFunc.RunSpine cert nx g (some mid) →
      nx.start.context = ctx → nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq mem →
      nx.start.state.world.state = w0.state ∧
      nx.start.state.world.transientStorage = w0.transientStorage →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ nx.start.state.stack.drop e.frame.length) →
      Q mid)
    (kcont : ∀ mid, Q mid → SFunc.RunSpine cert mid f none → mid.start.context = ctx →
      mid.exit = .ok (.finished out sf) →
      mid.start.state.world.state = w0.state ∧
      mid.start.state.world.transientStorage = w0.transientStorage →
      SpineSegH O (fun _ _ => False) [] mid none) :
    SpineSegH O (fun _ _ => False) [] nd none := by
  cases hs with
  | callHalt d' hg' hop hpn pb hs' =>
    have hg_q := entry_quietH_of_mask entriesQuietH_ok hq hg'
    exact False.elim (false_of_quietH_fin ((Blanc.Lift.parentNext_context hpn).2.trans hfin) hg_q hs')
  | callRet d' he hg' hop hpn pb hs1 hstk hs2 =>
    rw [hg] at hg'
    obtain ⟨rfl⟩ := Option.some.inj hg'
    have hq_nd := quietH_jump hop
    have hw_nx := parentNext_quiet_of_opQuietH hpn hq_nd
    have hg_q := entry_quietH_of_mask entriesQuietH_ok hq hg
    have hw_1 := quietH_runSpine_words entriesQuietH_ok hg_q hs1
    have hpb_stk : nx.start.state.stack = rest := by
      have hpb := pb.stack_eq; rw [hst] at hpb; exact (List.cons.inj hpb).2.symm
    have hc_nx := (Blanc.Lift.parentNext_context hpn).1.trans hc
    have hfin_nx := (Blanc.Lift.parentNext_context hpn).2.trans hfin
    have hmid_Q := hs_mid nx mid e he hs1 hc_nx hpb_stk (byteEq_of_eq_l pb.memory_eq hm)
      ⟨hw_nx.1.trans hw.1, hw_nx.2.trans hw.2⟩ hstk
    have hc_mid := hs1.end_context.1.trans hc_nx
    have hfin_mid := hs1.end_context.2.trans hfin_nx
    have hw_mid : mid.start.state.world.state = w0.state ∧
        mid.start.state.world.transientStorage = w0.transientStorage :=
      ⟨hw_1.1.trans (hw_nx.1.trans hw.1), hw_1.2.trans (hw_nx.2.trans hw.2)⟩
    have hseg2 := kcont mid hmid_Q hs2 hc_mid hfin_mid hw_mid
    have hhist1 : SpineHist O [] nx :=
      hs1.hist_of_quiet entriesQuietH_ok hg_q fun _ hm' => by
        obtain ⟨rfl⟩ := Option.some.inj hm'
        exact hseg2.spineHist
    exact ⟨[], fun _ => spineHist_cons_quiet hpn hq_nd hhist1, fun _ h => by cases h⟩

private theorem callsFrom_eq_nil_of_noCall_u :
    ∀ {r : Frame.Running} {ex : Except Fault Frame.Exit} (t : Frame.Run r (.exit ex))
      (acc : List Frame.Run.Call) (allowTail : Bool) (c : Bool) (l : List Frame.Run.Call) (n : Nat),
      (∀ w ∈ Frame.Run.spine t, IsCallNode w = false) →
      Frame.Run.callsFrom t acc allowTail c l n = []
  | r, ex, .halt h, acc, allowTail, c, l, n, hsp => by
    have hc := hsp ⟨r, ex, .halt h⟩ (spine_self_mem ⟨r, ex, .halt h⟩)
    rw [Frame.Run.callsFrom]
  | _, _, .callDoneEnd _ _ _, _, _, _, _, _, hsp => by
    have hc := hsp _ (spine_self_mem _); cases hc
  | _, _, .callRanEnd _ _ _ _ _, _, _, _, _, _, hsp => by
    have hc := hsp _ (spine_self_mem _); cases hc
  | _, _, .next _ rest, acc, allowTail, c, l, n, hsp => by
    rw [Frame.Run.callsFrom]
    exact callsFrom_eq_nil_of_noCall_u rest acc allowTail c l n fun w hw =>
      hsp w (by simp only [Frame.Run.spine, List.mem_cons]; exact Or.inr hw)
  | _, _, .callDone _ _ _ _, _, _, _, _, _, hsp => by
    have hc := hsp _ (spine_self_mem _); cases hc
  | _, _, .callRan _ _ _ _ _, _, _, _, _, _, hsp => by
    have hc := hsp _ (spine_self_mem _); cases hc

private theorem unlockCallback_selector_of_agree {mem mem0 : Memory} {size : U256}
    (hsz : 4 ≤ size.toNat)
    (hag : mem.AgreeOn 0 0xc4 mem0)
    (hm0 : mem0.ByteEq
      (((Memory.empty.write 0x40 (Bytes.toU256 [0xa0]).toBytes).write 0xa0
          (Bytes.toU256 [0x91, 0xdd, 0x73, 0x46, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]).toBytes).write 0xa4
        (0x20 : U256).toBytes)) :
    calldataSelector (mem.read 0xa0 size.toNat).1 = selUnlockCallback := by
  have hsplit : size.toNat = 4 + (size.toNat - 4) := by omega
  rw [hsplit, Memory.read_append]
  have h4 : (mem.read 0xa0 4).1 = [0x91, 0xdd, 0x73, 0x46] := by
    have hag4 : (mem.read 0xa0 4).1 = (mem0.read 0xa0 4).1 :=
      Memory.read_eq_of_agreeOn (hag.mono (by omega) (by omega))
    rw [hag4, Memory.read_eq_map]
    refine List.ext_getElem? fun k => ?_
    rcases Nat.lt_trichotomy k 4 with hk | rfl | hk
    · have hk4 : k < 4 := hk
      rw [List.getElem?_map, List.getElem?_range hk4, Option.map_some]
      have h0 : (mem0.read 0xa0 4).1.length = 4 := Memory.read_length _ _ _
      have hb := hm0 (0xa0 + k)
      rw [Memory.byteAt_write_of_lt (by omega), Memory.byteAt_write_in (by omega) (by omega)] at hb
      have hk32 : k < (Bytes.toU256 [0x91, 0xdd, 0x73, 0x46, 0x00, 0x00, 0x00, 0x00,
          0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
          0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]).toBytes.length := by
        rw [U256.length_toBytes]; omega
      have hidx : 0xa0 + k - 0xa0 = k := by omega
      rw [hidx] at hb
      rw [hb]
      have hbytes : (Bytes.toU256 [0x91, 0xdd, 0x73, 0x46, 0x00, 0x00, 0x00, 0x00,
          0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
          0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]).toBytes.take 4 =
          [0x91, 0xdd, 0x73, 0x46] := by decide
      interval_cases k <;> simp_all only [List.getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some, List.take_succ_cons] <;> decide
    · simp only [List.getElem?_map, List.getElem?_range, List.length_cons, List.length_nil]
      rfl
    · rw [List.getElem?_map, List.getElem?_eq_none (by rw [List.length_range]; omega), Option.map_none,
        List.getElem?_eq_none (by simp only [List.length_cons, List.length_nil]; omega)]
  rw [h4]
  unfold calldataSelector
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.take_succ_cons, List.take_zero]
  rw [selUnlockCallback_eq]
  decide

private theorem t_2345_post_run {ctx0 : CallContext} {w0 : World} {nd : Frame.Run.Node}
    {endPtr : U256} {rest : List U256} {memPre : Memory}
    {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert nd t_2345_c218 none) (hc : nd.start.context = ctx0)
    (hfin : nd.exit = .ok (.finished out sf))
    (hst : nd.start.state.stack = endPtr :: (0xa0 : U256) :: (0xa0 : U256) :: (0 : U256) :: (0xa0 : U256) :: rest)
    (hendPtr : 0xc4 ≤ endPtr.toNat ∧ endPtr.toNat < 2 ^ 100)
    (hm_ag : nd.start.state.memory.AgreeOn 0 0xc4 memPre)
    (hm_pre : memPre.ByteEq
      (((Memory.empty.write 0x40 (Bytes.toU256 [0xa0]).toBytes).write 0xa0
          (Bytes.toU256 [0x91, 0xdd, 0x73, 0x46, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]).toBytes).write 0xa4
        (0x20 : U256).toBytes))
    (hlocked : tload ctx0.recipient w0 unlockedSlot = 0)
    (hw_st : nd.start.state.world.state = w0.state)
    (hw_tr : ∀ a' k', (nd.start.state.world.transientStorage.getD a' .empty).get k' =
      if a' = ctx0.recipient ∧ k' = unlockedSlotU256 then 1
      else (w0.transientStorage.getD a' .empty).get k')
    (hn : ctx0.block.rules.stateGas = none) :
    SpineSegH (unlockOb ctx0 w0) (fun _ _ => False) [] nd none ∧
      ∃ callNode ∈ Frame.Run.spine nd.run,
        IsCallNode callNode = true ∧
        callNode.start.context = ctx0 ∧
        callNode.start.state.world.state = w0.state ∧
        (∀ a' k', (callNode.start.state.world.transientStorage.getD a' .empty).get k' =
          if a' = ctx0.recipient ∧ k' = unlockedSlotU256 then 1
          else (w0.transientStorage.getD a' .empty).get k') ∧
        (∃ sp, nodeSpawn callNode = some sp ∧
          sp.child.message.kind = .call ∧
          sp.child.message.context.isStatic = ctx0.isStatic ∧
          sp.child.message.context.caller = ctx0.recipient ∧
          sp.child.message.context.recipient = ctx0.caller ∧
          sp.child.message.context.value = 0 ∧
          calldataSelector sp.child.message.context.calldata = selUnlockCallback) ∧
        ∀ nx, callNode.parentNext = some nx → UnlockPost ctx0 nx := by
  dsimp only [t_2345_c218] at hs
  cases hs with | dest hop0 hpn0 hb0 hs =>
  have hq0 := quietH_jump hop0
  have hw0 := parentNext_quiet_of_opQuietH hpn0 hq0
  have hc0 := (Blanc.Lift.parentNext_context hpn0).1.trans hc
  have hfin0 := (Blanc.Lift.parentNext_context hpn0).2.trans hfin
  have hm0 := (Burn.memory_eq hb0).symm
  cases hs with | next hop1 hrun1 hpn1 _ hs =>
  have hq1 : OpQuietH _ = true := by rw [show _ = Op.next (.plain .sub) from hop1]; rfl
  have hw1 := parentNext_quiet_of_opQuietH hpn1 hq1
  have hc1 := (Blanc.Lift.parentNext_context hpn1).1.trans hc0
  have hfin1 := (Blanc.Lift.parentNext_context hpn1).2.trans hfin0
  have hst1_in : _ = endPtr :: (0xa0 : U256) :: (0xa0 : U256) :: (0 : U256) :: (0xa0 : U256) :: rest :=
    (Burn.stack_eq hb0).trans hst
  obtain ⟨hst1, hmem1, _⟩ := step_binary rfl hst1_in hrun1
  cases hs with | next hop2 hrun2 hpn2 _ hs =>
  have hq2 : OpQuietH _ = true := by rw [show _ = Op.next (.plain (.dup 1)) from hop2]; rfl
  have hw2 := parentNext_quiet_of_opQuietH hpn2 hq2
  have hc2 := (Blanc.Lift.parentNext_context hpn2).1.trans hc1
  have hfin2 := (Blanc.Lift.parentNext_context hpn2).2.trans hfin1
  have hdup2 : _[(1 : Nat)]? = some (0xa0 : U256) := by rw [hst1]; rfl
  obtain ⟨hst2, hmem2, _⟩ := step_dup hdup2 hrun2
  rw [hst1] at hst2
  cases hs with | next hop3 hrun3 hpn3 _ hs =>
  have hq3 : OpQuietH _ = true := by rw [show _ = Op.next (.plain (.dup 3)) from hop3]; rfl
  have hw3 := parentNext_quiet_of_opQuietH hpn3 hq3
  have hc3 := (Blanc.Lift.parentNext_context hpn3).1.trans hc2
  have hfin3 := (Blanc.Lift.parentNext_context hpn3).2.trans hfin2
  have hdup3 : _[(3 : Nat)]? = some (0 : U256) := by rw [hst2]; rfl
  obtain ⟨hst3, hmem3, _⟩ := step_dup hdup3 hrun3
  rw [hst2] at hst3
  cases hs with | next hop4 hrun4 hpn4 _ hs =>
  have hq4 : OpQuietH _ = true := by rw [show _ = Op.next (.plain .caller) from hop4]; rfl
  have hw4 := parentNext_quiet_of_opQuietH hpn4 hq4
  have hc4 := (Blanc.Lift.parentNext_context hpn4).1.trans hc3
  have hfin4 := (Blanc.Lift.parentNext_context hpn4).2.trans hfin3
  obtain ⟨hst4, hmem4, _⟩ := step_caller hrun4
  rw [hst3, hc3] at hst4
  cases hs with | next hop5 hrun5 hpn5 _ hs =>
  have hq5 : OpQuietH _ = true := by rw [show _ = Op.next (.plain .gas) from hop5]; rfl
  have hw5 := parentNext_quiet_of_opQuietH hpn5 hq5
  have hc5 := (Blanc.Lift.parentNext_context hpn5).1.trans hc4
  have hfin5 := (Blanc.Lift.parentNext_context hpn5).2.trans hfin4
  obtain ⟨hst5, hmem5, _⟩ := step_gas hrun5
  rw [hst4] at hst5
  -- Now we are at the `.message .call` node `callNd`!
  cases hs with | @next callNd nx_post _ f_post _ hop6 hrun6 hpn6 hstep6 hs6 =>
  have hst6 := hst5
  have hmem_all : callNd.start.state.memory.AgreeOn 0 0xc4 memPre := by
    intro j hj1 hj2
    rw [hmem5, hmem4, hmem3, hmem2, hmem1, ← hm0]
    exact hm_ag j hj1 hj2
  have hworld_st6 : callNd.start.state.world.state = w0.state :=
    (hw5.1.trans (hw4.1.trans (hw3.1.trans (hw2.1.trans (hw1.1.trans hw0.1))))).trans hw_st
  have hworld_tr6 : ∀ a' k', (callNd.start.state.world.transientStorage.getD a' .empty).get k' =
      if a' = ctx0.recipient ∧ k' = unlockedSlotU256 then 1
      else (w0.transientStorage.getD a' .empty).get k' := by
    intro a' k'
    rw [hw5.2, hw4.2, hw3.2, hw2.2, hw1.2, hw0.2]
    exact hw_tr a' k'
  have hsz_ge : 4 ≤ (endPtr - (0xa0 : U256)).toNat := by
    have ha0 : (0xa0 : U256).toNat = 0xa0 := by decide
    have hsub : (endPtr - (0xa0 : U256)).toNat = endPtr.toNat - 0xa0 := by
      rw [U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr (by rw [ha0]; omega)), ha0]
    omega
  have hpost_spec : ∀ sx, SFunc.RunSpine cert sx
      (.next (.plain (.swap 0)) (.next (.plain (.dup 1)) (.next (.plain .iszero)
        (.next (.push [0x24, 0xc2] (by decide)) (.branch t_2353_c218 t_24c2_c218))))) none →
      sx.start.context = ctx0 → sx.exit = .ok (.finished out sf) →
      (∀ fl : U256, sx.start.state.stack = fl :: (0xa0 : U256) :: rest → fl = 0 → False) ∧
      (SpineSegH (unlockOb ctx0 w0) (fun _ _ => False) [] sx none ∧ UnlockPost ctx0 sx) := by
    intro sx hs_sx hc_sx hfin_sx
    cases hs_sx with | next hop_a hrun_a hpn_a _ hs_a =>
    have hq_a : OpQuietH _ = true := by rw [show _ = Op.next (.plain (.swap 0)) from hop_a]; rfl
    have hw_a := parentNext_quiet_of_opQuietH hpn_a hq_a
    have hps_a := postStep_of_opQuietH hq_a
    have hc_a := (Blanc.Lift.parentNext_context hpn_a).1.trans hc_sx
    have hfin_a := (Blanc.Lift.parentNext_context hpn_a).2.trans hfin_sx
    cases hs_a with | next hop_b hrun_b hpn_b _ hs_b =>
    have hq_b : OpQuietH _ = true := by rw [show _ = Op.next (.plain (.dup 1)) from hop_b]; rfl
    have hw_b := parentNext_quiet_of_opQuietH hpn_b hq_b
    have hps_b := postStep_of_opQuietH hq_b
    have hc_b := (Blanc.Lift.parentNext_context hpn_b).1.trans hc_a
    have hfin_b := (Blanc.Lift.parentNext_context hpn_b).2.trans hfin_a
    cases hs_b with | next hop_c hrun_c hpn_c _ hs_c =>
    have hq_c : OpQuietH _ = true := by rw [show _ = Op.next (.plain .iszero) from hop_c]; rfl
    have hw_c := parentNext_quiet_of_opQuietH hpn_c hq_c
    have hps_c := postStep_of_opQuietH hq_c
    have hc_c := (Blanc.Lift.parentNext_context hpn_c).1.trans hc_b
    have hfin_c := (Blanc.Lift.parentNext_context hpn_c).2.trans hfin_b
    cases hs_c with | next hop_d hrun_d hpn_d _ hs_d =>
    have hq_d : OpQuietH _ = true := by rw [show _ = Op.next (.push _ _) from hop_d]; rfl
    have hw_d := parentNext_quiet_of_opQuietH hpn_d hq_d
    have hps_d := postStep_of_opQuietH hq_d
    have hc_d := (Blanc.Lift.parentNext_context hpn_d).1.trans hc_c
    have hfin_d := (Blanc.Lift.parentNext_context hpn_d).2.trans hfin_c
    have htail_post : SpineSegH (unlockOb ctx0 w0) (fun _ _ => False) [] _ none ∧ UnlockPost ctx0 _ := by
      cases hs_d with
      | succ _ _ _ _ hpn_e hs_rev =>
        exact False.elim (false_of_revertOnly_sp
          ((Blanc.Lift.parentNext_context hpn_e).2.trans hfin_d) (by decide +kernel) hs_rev)
      | zero _ hop_e hpn_e _ hs_e =>
        have hq_e := quietH_jump hop_e
        have hw_e := parentNext_quiet_of_opQuietH hpn_e hq_e
        have hps_e := postStep_of_opQuietH hq_e
        have hc_e := (Blanc.Lift.parentNext_context hpn_e).1.trans hc_d
        have hfin_e := (Blanc.Lift.parentNext_context hpn_e).2.trans hfin_d
        dsimp only [t_2353_c218] at hs_e
        cases hs_e with | next hop_f hrun_f hpn_f _ hs_f =>
        have hq_f : OpQuietH _ = true := by rw [show _ = Op.next (.push _ _) from hop_f]; rfl
        have hw_f := parentNext_quiet_of_opQuietH hpn_f hq_f
        have hps_f := postStep_of_opQuietH hq_f
        have hc_f := (Blanc.Lift.parentNext_context hpn_f).1.trans hc_e
        have hfin_f := (Blanc.Lift.parentNext_context hpn_f).2.trans hfin_e
        cases hs_f with | next hop_g hrun_g hpn_g _ hs_g =>
        have hq_g : OpQuietH _ = true := by rw [show _ = Op.next (.plain (.swap 1)) from hop_g]; rfl
        have hw_g := parentNext_quiet_of_opQuietH hpn_g hq_g
        have hps_g := postStep_of_opQuietH hq_g
        have hc_g := (Blanc.Lift.parentNext_context hpn_g).1.trans hc_f
        have hfin_g := (Blanc.Lift.parentNext_context hpn_g).2.trans hfin_f
        cases hs_g with | next hop_h hrun_h hpn_h _ hs_h =>
        have hq_h : OpQuietH _ = true := by rw [show _ = Op.next (.push _ _) from hop_h]; rfl
        have hw_h := parentNext_quiet_of_opQuietH hpn_h hq_h
        have hps_h := postStep_of_opQuietH hq_h
        have hc_h := (Blanc.Lift.parentNext_context hpn_h).1.trans hc_g
        have hfin_h := (Blanc.Lift.parentNext_context hpn_h).2.trans hfin_g
        have hbr : SpineSegH (unlockOb ctx0 w0) (fun _ _ => False) [] _ none ∧ UnlockPost ctx0 _ := by
          cases hs_h with
          | zero _ hop_i hpn_i _ hs_i =>
            have hq_i := quietH_jump hop_i
            have hw_i := parentNext_quiet_of_opQuietH hpn_i hq_i
            have hps_i := postStep_of_opQuietH hq_i
            obtain ⟨hseg_i, hnd_i, hcnt_i, hfin_i⟩ := c36_unlock_tail hs_i
              ((Blanc.Lift.parentNext_context hpn_i).1.trans hc_h)
              ((Blanc.Lift.parentNext_context hpn_i).2.trans hfin_h)
            refine ⟨SpineSegH.step_quiet hq_i hpn_i hseg_i, fun w hw_m => ?_, ?_, fun m hm_m hm_f => ?_⟩
            · rw [spine_of_parentNext_some hpn_i, List.mem_cons] at hw_m
              rcases hw_m with rfl | hw_m
              · exact ⟨hps_i.1, hps_i.2.2.1, hps_i.2.2.2.1, hps_i.2.2.2.2⟩
              · exact hnd_i w hw_m
            · unfold tload at hcnt_i ⊢; rw [← hw_i.2]; exact hcnt_i
            · obtain ⟨hnone, _⟩ := isFinishNode_end hm_f
              rw [spine_of_parentNext_some hpn_i, List.mem_cons] at hm_m
              rcases hm_m with rfl | hm_m; · rw [hpn_i] at hnone; cases hnone
              obtain ⟨h1, h2, h3, h4⟩ := hfin_i m hm_m hm_f
              exact ⟨h1.trans hw_i.1, h2, fun k hk => (h3 k hk).trans (by rw [hw_i.2]),
                fun a ha => (h4 a ha).trans (by rw [hw_i.2])⟩
          | succ _ _ _ hop_i hpn_i _ hs_i =>
            have hq_i := quietH_jump hop_i
            have hw_i := parentNext_quiet_of_opQuietH hpn_i hq_i
            have hps_i := postStep_of_opQuietH hq_i
            obtain ⟨hseg_i, hnd_i, hcnt_i, hfin_i⟩ := reaches36_run (by decide +kernel) hs_i
              ((Blanc.Lift.parentNext_context hpn_i).1.trans hc_h)
              ((Blanc.Lift.parentNext_context hpn_i).2.trans hfin_h)
            refine ⟨SpineSegH.step_quiet hq_i hpn_i hseg_i, fun w hw_m => ?_, ?_, fun m hm_m hm_f => ?_⟩
            · rw [spine_of_parentNext_some hpn_i, List.mem_cons] at hw_m
              rcases hw_m with rfl | hw_m
              · exact ⟨hps_i.1, hps_i.2.2.1, hps_i.2.2.2.1, hps_i.2.2.2.2⟩
              · exact hnd_i w hw_m
            · unfold tload at hcnt_i ⊢; rw [← hw_i.2]; exact hcnt_i
            · obtain ⟨hnone, _⟩ := isFinishNode_end hm_f
              rw [spine_of_parentNext_some hpn_i, List.mem_cons] at hm_m
              rcases hm_m with rfl | hm_m; · rw [hpn_i] at hnone; cases hnone
              obtain ⟨h1, h2, h3, h4⟩ := hfin_i m hm_m hm_f
              exact ⟨h1.trans hw_i.1, h2, fun k hk => (h3 k hk).trans (by rw [hw_i.2]),
                fun a ha => (h4 a ha).trans (by rw [hw_i.2])⟩
        obtain ⟨hseg_e, hnd_e, hcnt_e, hfin_e'⟩ := hbr
        have hst_e := hw_h.1.trans (hw_g.1.trans (hw_f.1.trans hw_e.1))
        have htr_e := hw_h.2.trans (hw_g.2.trans (hw_f.2.trans hw_e.2))
        refine ⟨SpineSegH.step_quiet hq_e hpn_e (SpineSegH.step_quiet hq_f hpn_f
          (SpineSegH.step_quiet hq_g hpn_g (SpineSegH.step_quiet hq_h hpn_h hseg_e))),
          fun w hw_m => ?_, ?_, fun m hm_m hm_f => ?_⟩
        · rw [spine_of_parentNext_some hpn_e, List.mem_cons] at hw_m
          rcases hw_m with rfl | hw_m; · exact ⟨hps_e.1, hps_e.2.2.1, hps_e.2.2.2.1, hps_e.2.2.2.2⟩
          rw [spine_of_parentNext_some hpn_f, List.mem_cons] at hw_m
          rcases hw_m with rfl | hw_m; · exact ⟨hps_f.1, hps_f.2.2.1, hps_f.2.2.2.1, hps_f.2.2.2.2⟩
          rw [spine_of_parentNext_some hpn_g, List.mem_cons] at hw_m
          rcases hw_m with rfl | hw_m; · exact ⟨hps_g.1, hps_g.2.2.1, hps_g.2.2.2.1, hps_g.2.2.2.2⟩
          rw [spine_of_parentNext_some hpn_h, List.mem_cons] at hw_m
          rcases hw_m with rfl | hw_m; · exact ⟨hps_h.1, hps_h.2.2.1, hps_h.2.2.2.1, hps_h.2.2.2.2⟩
          exact hnd_e w hw_m
        · unfold tload at hcnt_e ⊢; rw [← htr_e]; exact hcnt_e
        · obtain ⟨hnone, _⟩ := isFinishNode_end hm_f
          rw [spine_of_parentNext_some hpn_e, List.mem_cons] at hm_m
          rcases hm_m with rfl | hm_m; · rw [hpn_e] at hnone; cases hnone
          rw [spine_of_parentNext_some hpn_f, List.mem_cons] at hm_m
          rcases hm_m with rfl | hm_m; · rw [hpn_f] at hnone; cases hnone
          rw [spine_of_parentNext_some hpn_g, List.mem_cons] at hm_m
          rcases hm_m with rfl | hm_m; · rw [hpn_g] at hnone; cases hnone
          rw [spine_of_parentNext_some hpn_h, List.mem_cons] at hm_m
          rcases hm_m with rfl | hm_m; · rw [hpn_h] at hnone; cases hnone
          obtain ⟨h1, h2, h3, h4⟩ := hfin_e' m hm_m hm_f
          exact ⟨h1.trans hst_e, h2, fun k hk => (h3 k hk).trans (by rw [htr_e]),
            fun a ha => (h4 a ha).trans (by rw [htr_e])⟩
    obtain ⟨hseg_d, hnd_d, hcnt_d, hfin_d'⟩ := htail_post
    have hst_all := hw_d.1.trans (hw_c.1.trans (hw_b.1.trans hw_a.1))
    have htr_all := hw_d.2.trans (hw_c.2.trans (hw_b.2.trans hw_a.2))
    refine ⟨fun fl hstk hfl => ?_, ?_⟩
    · subst hfl
      obtain ⟨hst_a, _, _⟩ := step_swap hstk rfl hrun_a
      obtain ⟨hst_b, _, _⟩ := step_dup (by rw [hst_a]; rfl) hrun_b
      rw [hst_a] at hst_b
      obtain ⟨hst_c, _, _⟩ := step_unary rfl hst_b hrun_c
      obtain ⟨hst_d, _, _⟩ := step_push hrun_d
      rw [hst_c] at hst_d
      cases hs_d with
      | succ _ _ _ _ hpn_e hs_rev =>
        exact false_of_revertOnly_sp
          ((Blanc.Lift.parentNext_context hpn_e).2.trans hfin_d) (by decide +kernel) hs_rev
      | zero d' _ _ pb _ =>
        have hpb := pb.stack_eq
        rw [hst_d] at hpb
        have hiz := (List.cons.inj (List.cons.inj hpb).2).1
        have hiz1 : (PlainOp.iszero.unaryOp 0 : U256) = (1 : U256) := by decide
        rw [hiz1] at hiz
        exact (by decide : (0 : U256) ≠ 1) hiz
    · refine ⟨SpineSegH.step_quiet hq_a hpn_a (SpineSegH.step_quiet hq_b hpn_b
        (SpineSegH.step_quiet hq_c hpn_c (SpineSegH.step_quiet hq_d hpn_d hseg_d))),
        fun w hw_m => ?_, ?_, fun m hm_m hm_f => ?_⟩
      · rw [spine_of_parentNext_some hpn_a, List.mem_cons] at hw_m
        rcases hw_m with rfl | hw_m; · exact ⟨hps_a.1, hps_a.2.2.1, hps_a.2.2.2.1, hps_a.2.2.2.2⟩
        rw [spine_of_parentNext_some hpn_b, List.mem_cons] at hw_m
        rcases hw_m with rfl | hw_m; · exact ⟨hps_b.1, hps_b.2.2.1, hps_b.2.2.2.1, hps_b.2.2.2.2⟩
        rw [spine_of_parentNext_some hpn_c, List.mem_cons] at hw_m
        rcases hw_m with rfl | hw_m; · exact ⟨hps_c.1, hps_c.2.2.1, hps_c.2.2.2.1, hps_c.2.2.2.2⟩
        rw [spine_of_parentNext_some hpn_d, List.mem_cons] at hw_m
        rcases hw_m with rfl | hw_m; · exact ⟨hps_d.1, hps_d.2.2.1, hps_d.2.2.2.1, hps_d.2.2.2.2⟩
        exact hnd_d w hw_m
      · unfold tload at hcnt_d ⊢; rw [← htr_all]; exact hcnt_d
      · obtain ⟨hnone, _⟩ := isFinishNode_end hm_f
        rw [spine_of_parentNext_some hpn_a, List.mem_cons] at hm_m
        rcases hm_m with rfl | hm_m; · rw [hpn_a] at hnone; cases hnone
        rw [spine_of_parentNext_some hpn_b, List.mem_cons] at hm_m
        rcases hm_m with rfl | hm_m; · rw [hpn_b] at hnone; cases hnone
        rw [spine_of_parentNext_some hpn_c, List.mem_cons] at hm_m
        rcases hm_m with rfl | hm_m; · rw [hpn_c] at hnone; cases hnone
        rw [spine_of_parentNext_some hpn_d, List.mem_cons] at hm_m
        rcases hm_m with rfl | hm_m; · rw [hpn_d] at hnone; cases hnone
        obtain ⟨h1, h2, h3, h4⟩ := hfin_d' m hm_m hm_f
        exact ⟨h1.trans hst_all, h2, fun k hk => (h3 k hk).trans (by rw [htr_all]),
          fun a ha => (h4 a ha).trans (by rw [htr_all])⟩
  -- Analyse `callNd.run`: must be `callDone` or `callRan`, never `next`!
  have hop6' : callNd.start.context.code.getOp callNd.start.pc = some (.next (.message .call)) := hop6
  have hcall_data :
      IsCallNode callNd = true ∧
      (∃ sp, nodeSpawn callNd = some sp ∧
        sp.child.message.kind = .call ∧
        sp.child.message.context.isStatic = ctx0.isStatic ∧
        sp.child.message.context.caller = ctx0.recipient ∧
        sp.child.message.context.recipient = ctx0.caller ∧
        sp.child.message.context.value = 0 ∧
        calldataSelector sp.child.message.context.calldata = selUnlockCallback) ∧
      (∀ nx, callNd.parentNext = some nx → SpineSegH (unlockOb ctx0 w0) (fun _ _ => False) [] nx none ∧ UnlockPost ctx0 nx) := by
    have hc6 := hc5
    have hfin6 := hfin5
    rcases callNd with ⟨r_c, ex_c, t_c⟩
    have hc_nx : nx_post.start.context = ctx0 := (Blanc.Lift.parentNext_context hpn6).1.trans hc6
    have hfin_nx : nx_post.exit = .ok (.finished out sf) := (Blanc.Lift.parentNext_context hpn6).2.trans hfin6
    obtain ⟨hfail_nx, hseg_nx, hup_nx⟩ := hpost_spec nx_post hs6 hc_nx hfin_nx
    have hpost_fn : ∀ nx', (⟨r_c, ex_c, t_c⟩ : Frame.Run.Node).parentNext = some nx' →
        SpineSegH (unlockOb ctx0 w0) (fun _ _ => False) [] nx' none ∧ UnlockPost ctx0 nx' := by
      intro nx' hpn'
      rw [hpn6] at hpn'; obtain ⟨rfl⟩ := Option.some.inj hpn'
      exact ⟨hseg_nx, hup_nx⟩
    cases t_c with
    | halt => cases hpn6
    | next hst_c tr_c =>
      exfalso
      obtain ⟨rfl⟩ := Option.some.inj hpn6
      have hnc : ∀ w ∈ Frame.Run.spine tr_c, IsCallNode w = false := fun w hw => (hup_nx.1 w hw).2.1
      have hsin : StepIn ⟨r_c, ex_c, .next hst_c tr_c⟩ ctx0 r_c.state (.message .call) _ :=
        ⟨hc6 ▸ hrun6, ⟨r_c, ex_c, .next hst_c tr_c⟩, VisitOf.self _, hc6, rfl, hstep6, _, rfl, rfl⟩
      rcases stepIn_call_spawn_or_refuse hst6 hn hsin with ⟨hst_bad, _⟩ | ⟨c, hc_mem, _⟩
      · exact hfail_nx 0 hst_bad rfl
      · have hnil : Frame.Run.calls (.next hst_c tr_c) = [] := by
          unfold Frame.Run.calls; rw [Frame.Run.callsFrom]
          exact callsFrom_eq_nil_of_noCall_u tr_c [] true false [] 0 hnc
        rw [hnil] at hc_mem; cases hc_mem
    | @callDone _ f_sp _ _ v_sp _ _ hsp_s _ _ _ =>
      let sp : Spawn := ⟨f_sp, v_sp, true, false⟩
      have hsp_eq : nodeSpawn ⟨r_c, ex_c, _⟩ = some sp := rfl
      have hstep_sp : ∃ pending pc', step r_c = .ok (.spawn sp.child pending pc') := ⟨_, _, hsp_s⟩
      obtain ⟨pending, pc', hstep_sp⟩ := hstep_sp
      rw [step_of_next hop6] at hstep_sp
      have hout := Except.ok.inj hstep_sp; dsimp only [NextOp.step] at hout
      have hcall_msg : MessageOp.step r_c.context r_c.state .call = .spawn sp.child pending := by
        cases hm0 : MessageOp.step r_c.context r_c.state .call with
        | done ex => rw [hm0] at hout; cases ex <;> cases hout
        | spawn ch p => rw [hm0] at hout; cases hout; rfl
      obtain ⟨hk, hist, hcal, hrec, hval, hcd, _, _, _, _, _⟩ :=
        message_step_spawn_eq_of_call hst6 (by rw [hc6]; exact hn) hcall_msg
      rw [hc6] at hist hcal
      have hsel := unlockCallback_selector_of_agree hsz_ge hmem_all hm_pre
      have hrec_eq : sp.child.message.context.recipient = ctx0.caller := by
        rw [hrec, U256.toAddress_toU256]
      exact ⟨rfl, ⟨sp, hsp_eq, hk, hist, hcal, hrec_eq, hval, by rw [hcd]; exact hsel⟩, hpost_fn⟩
    | @callRan _ f_sp _ _ _ raw_sp _ _ hsp_s _ _ _ _ =>
      let sp : Spawn := ⟨f_sp, raw_sp >>= settle f_sp, false, Frame.settlementCommits f_sp raw_sp⟩
      have hsp_eq : nodeSpawn ⟨r_c, ex_c, _⟩ = some sp := rfl
      have hstep_sp : ∃ pending pc', step r_c = .ok (.spawn sp.child pending pc') := ⟨_, _, hsp_s⟩
      obtain ⟨pending, pc', hstep_sp⟩ := hstep_sp
      rw [step_of_next hop6] at hstep_sp
      have hout := Except.ok.inj hstep_sp; dsimp only [NextOp.step] at hout
      have hcall_msg : MessageOp.step r_c.context r_c.state .call = .spawn sp.child pending := by
        cases hm0 : MessageOp.step r_c.context r_c.state .call with
        | done ex => rw [hm0] at hout; cases ex <;> cases hout
        | spawn ch p => rw [hm0] at hout; cases hout; rfl
      obtain ⟨hk, hist, hcal, hrec, hval, hcd, _, _, _, _, _⟩ :=
        message_step_spawn_eq_of_call hst6 (by rw [hc6]; exact hn) hcall_msg
      rw [hc6] at hist hcal
      have hsel := unlockCallback_selector_of_agree hsz_ge hmem_all hm_pre
      have hrec_eq : sp.child.message.context.recipient = ctx0.caller := by
        rw [hrec, U256.toAddress_toU256]
      exact ⟨rfl, ⟨sp, hsp_eq, hk, hist, hcal, hrec_eq, hval, by rw [hcd]; exact hsel⟩, hpost_fn⟩
    | callDoneEnd => cases hpn6
    | callRanEnd => cases hpn6
  obtain ⟨hcall_is, hsp_call, hpost_call⟩ := hcall_data
  obtain ⟨hseg_nx, _⟩ := hpost_call nx_post hpn6
  have hns6 : ¬ IsSStoreNode callNd := fun hs_n => by rw [hs_n.1] at hop6'; cases hop6'
  have hnt6 : ¬ IsTStoreNode callNd := fun ht_n => by rw [show _ = some (.next (.plain .tstore)) from ht_n] at hop6'; cases hop6'
  have hnh6 : nodeHash callNd = [] := nodeHash_of_ne fun hh => by rw [hh] at hop6'; cases hop6'
  have hat6 : (unlockOb ctx0 w0).At [] callNd := by
    refine ⟨fun h => False.elim (hns6 h), fun h => False.elim (hnt6 h), fun _ => ?_, fun hfn => ?_⟩
    · refine ⟨rfl, hc5, hlocked, hworld_st6, hworld_tr6, hsp_call, fun _ _ nx' _ hpn' => (hpost_call nx' hpn').2⟩
    · obtain ⟨l, hl⟩ := isFinishNode_getOp hfn; rw [hl] at hop6'; cases hop6'
  have hseg_6 : SpineSegH (unlockOb ctx0 w0) (fun _ _ => False) [] callNd none :=
    SpineSegH.cons hpn6 hat6 (by rw [hnh6, List.append_nil]; exact hseg_nx)
  have hseg_nd : SpineSegH (unlockOb ctx0 w0) (fun _ _ => False) [] nd none :=
    SpineSegH.step_quiet hq0 hpn0 (SpineSegH.step_quiet hq1 hpn1 (SpineSegH.step_quiet hq2 hpn2
      (SpineSegH.step_quiet hq3 hpn3 (SpineSegH.step_quiet hq4 hpn_a_dummy))))
  exact sorry

end Blanc.Lift.UniswapV4.PoolManager
