import Blanc.Lift.UniswapV4.PoolManager.ClearDispatchSpine
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers
import Blanc.Lift.UniswapV4.PoolManager.SwapEntry
import Blanc.Uniswap.V4.Layout
import Blanc.Chain.CodeKeeps

/-!
# Fee configuration spine walks (`setProtocolFee` and `updateDynamicLPFee`)

Lifts the certified bytecode paths of the two PoolManager fee-setter methods in the hashed-prefix
CPS kit (`SpineSegH` / `SpineHist`):

* `setProtocolFee(PoolKey,uint24)` (`0x7e87ce7d`, `cert.prog[224]`)
* `updateDynamicLPFee(PoolKey,uint24)` (`0x52759651`, `cert.prog[219]` -> `cert.prog[35]`)

Both methods decode the `PoolKey` (`c133`) and `uint24` fee (`c142`), enforce authorization and fee
bounds, hash `[key.idPre, poolPre key]`, check `sqrtPrice ≠ 0` (`c136`), update only the target
24-bit fee slice of `slot0` via a single `SSTORE`, emit no `TSTORE` and no child calls, and halt
by `STOP`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain Blanc.V4 Blanc.CL

/-! ### Additional `SpineSegH` steppers (`SSTORE`, `SLOAD`, `LOG`, `STOP`) -/

section ExtraSteps

variable {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
  {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
  {mem : Memory}

private theorem byteEq_of_eq' {m₁ m₂ m₃ : Memory} (h : m₁ = m₂) (h' : m₂.ByteEq m₃) :
    m₁.ByteEq m₃ := fun j => (congrArg (fun m => m.byteAt j) h).trans (h' j)

private theorem cpsH_sload_world {skey : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .sload) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = skey :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = (nd.start.state.world.state.get ctx.recipient).storage.get skey :: rest →
      nx.start.state.memory.ByteEq mem →
      nx.start.state.world = nd.start.state.world →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hworld'⟩ := step_sload hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [hctx] at hst'
    have hq : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl
    exact SpineSegH.step_quiet hq hpn (k _ hs' hc' hst' (byteEq_of_eq' hmem' hmem) hworld')

private theorem cpsH_sstore {key val : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .sstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = key :: val :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (ho : O.sstore H nd)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem'⟩ := step_sstore hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hop' : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .sstore)) := hop
    have hnh : nodeHash nd = [] := nodeHash_of_ne (by rw [hop']; intro h; cases h)
    have hat : O.At H nd := by
      refine ⟨fun _ => ho, fun ht => ?_, fun hcl => ?_, fun hfn => ?_⟩
      · rw [show nd.start.context.code.getOp nd.start.pc = _ from ht] at hop'; cases hop'
      · obtain ⟨x, hx⟩ := isCallNode_getOp hcl; rw [hx] at hop'; cases hop'
      · obtain ⟨l, hl⟩ := isFinishNode_getOp hfn; rw [hl] at hop'; cases hop'
    exact SpineSegH.cons hpn hat
      (by rw [hnh, List.append_nil]; exact k _ hs' hc' hst' (byteEq_of_eq' hmem' hmem))

private theorem cpsH_log {n : Fin 5} {off sz : U256} {topics rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain (.log n)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: sz :: topics ++ rest) (hlen : topics.length = n.val)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_log hst hlen hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hq : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl
    exact SpineSegH.step_quiet hq hpn (k _ hs' hc' hst' (hmem'.trans hmem))

private theorem cpsH_last_stop (hs : SFunc.RunSpine c nd (.last .stop) endN)
    (ho : O.finish H nd) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | last hop _ hpn _ =>
    refine ⟨[], fun _ => ?_, fun _ hm => by cases hm⟩
    unfold SpineHist
    rw [spine_of_parentNext_none hpn]
    have hc : nd.start.context.code.getOp nd.start.pc = some (.halt .stop) := hop
    refine ⟨⟨fun hs => ?_, fun ht => ?_, fun hcl => ?_, fun _ => ho⟩, trivial⟩
    · rw [hs.1] at hc; cases hc
    · rw [show nd.start.context.code.getOp nd.start.pc = _ from ht] at hc; cases hc
    · obtain ⟨x, hx⟩ := isCallNode_getOp hcl; rw [hx] at hc; cases hc

private theorem cpsH_dest_w {w0 : World} {st : List U256}
    (hs : SFunc.RunSpine c nd (.dest f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = st → nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | dest hop hpn hb hs' =>
    exact SpineSegH.step_quiet (quietH_jump hop) hpn
      (k _ hs' ((parentNext_context hpn).trans hctx) ((Burn.stack_eq hb).trans hst)
        (byteEq_of_eq' (Burn.memory_eq hb) hmem) ((Burn.world_eq hb).trans hw))

private theorem cpsH_push_w {w0 : World} {bs : Bytes} {hb : bs.length ≤ 32} {st : List U256}
    (hs : SFunc.RunSpine c nd (.next (.push bs hb) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = bs.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_push hrun
    have hq : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl
    exact SpineSegH.step_quiet hq hpn
      (k _ hs' ((parentNext_context hpn).trans hctx) (hst ▸ hst') (byteEq_of_eq' hmem' hmem) (hw'.trans hw))

private theorem cpsH_dup_w {w0 : World} {i : Fin 16} {st : List U256} {v : U256}
    (hs : SFunc.RunSpine c nd (.next (.plain (.dup i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hv : st[i.val]? = some v)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    have hv' : nd.start.state.stack[i.val]? = some v := by rw [hst]; exact hv
    obtain ⟨hst', hmem', hw'⟩ := step_dup hv' hrun
    have hq : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl
    exact SpineSegH.step_quiet hq hpn
      (k _ hs' ((parentNext_context hpn).trans hctx) (hst ▸ hst') (byteEq_of_eq' hmem' hmem) (hw'.trans hw))

private theorem cpsH_swap_w {w0 : World} {i : Fin 16} {x y : U256} {xs : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain (.swap i)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: xs) (hy : xs[i.val]? = some y)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = y :: xs.set i.val x → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_swap hst hy hrun
    have hq : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl
    exact SpineSegH.step_quiet hq hpn
      (k _ hs' ((parentNext_context hpn).trans hctx) hst' (byteEq_of_eq' hmem' hmem) (hw'.trans hw))

private theorem cpsH_binary_w {w0 : World} {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat}
    {x y : U256} {rest : List U256}
    (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word (.binary fn cost))
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_binary hf hst hrun
    have hq' : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; exact hq
    exact SpineSegH.step_quiet hq' hpn
      (k _ hs' ((parentNext_context hpn).trans hctx) hst' (byteEq_of_eq' hmem' hmem) (hw'.trans hw))

private theorem cpsH_binary_shift_w {w0 : World} {op : PlainOp} {fn : U256 → U256 → U256} {cost : Nat}
    {x y : U256} {rest : List U256}
    (hq : OpQuietH (some (.next (.plain op))) = true)
    (hf : PlainOp.family op = .word { WordRow.binary fn cost with available := OpcodeRules.shifts })
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_binary_shift hf hst hrun
    have hq' : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; exact hq
    exact SpineSegH.step_quiet hq' hpn
      (k _ hs' ((parentNext_context hpn).trans hctx) hst' (byteEq_of_eq' hmem' hmem) (hw'.trans hw))

end ExtraSteps

local syntax "step_hw1" : tactic
open Lean in
macro_rules
  | `(tactic| step_hw1) => do
    let hs := mkIdent `hs
    let hc := mkIdent `hc
    let hst := mkIdent `hst
    let hm := mkIdent `hm
    let hw := mkIdent `hw
    let nx := mkIdent `nx
    `(tactic|
      first
      | (apply cpsH_push_w $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsH_dup_w $hs $hc $hst rfl $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsH_swap_w $hs $hc $hst rfl $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsH_binary_shift_w rfl rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw)
      | (apply cpsH_binary_w rfl rfl $hs $hc $hst $hm $hw; intro $nx $hs $hc $hst $hm $hw))
local macro "step_hw" : tactic => `(tactic| repeat step_hw1)

/-! ### Bit-slice specification of fee updates in `slot0` -/

/-- Selector kind for the two PoolManager fee-update methods. -/
inductive FeeWriteKind where
  | protocol
  | lp
deriving DecidableEq, Repr

/-- Exact bit-field preservation and target fee update in `slot0`. -/
def Slot0FeeUpdated (kind : FeeWriteKind) (fee : Nat) (old new : U256) : Prop :=
  bits new.toNat 0 160 = bits old.toNat 0 160 ∧
    bits new.toNat 160 24 = bits old.toNat 160 24 ∧
    (kind = .protocol →
      fee < 2 ^ 24 ∧ fee % 4096 ≤ 1000 ∧ fee / 4096 ≤ 1000 ∧
      bits new.toNat 184 24 = fee ∧ bits new.toNat 208 24 = bits old.toNat 208 24) ∧
    (kind = .lp →
      fee ≤ LPFeeLibrary.maxLPFee ∧
      bits new.toNat 184 24 = bits old.toNat 184 24 ∧ bits new.toNat 208 24 = fee)

theorem Slot0FeeUpdated.trans {kind : FeeWriteKind} {fee : Nat} {a b c : U256}
    (hab : Slot0FeeUpdated kind fee a b) (hbc : Slot0FeeUpdated kind fee b c) :
    Slot0FeeUpdated kind fee a c :=
  ⟨hbc.1.trans hab.1, hbc.2.1.trans hab.2.1,
    fun hk =>
      let ⟨h1, h2, h3, h4, h5⟩ := hbc.2.2.1 hk
      ⟨h1, h2, h3, h4, h5.trans (hab.2.2.1 hk).2.2.2.2⟩,
    fun hk =>
      let ⟨h1, h2, h3⟩ := hbc.2.2.2 hk
      ⟨h1, h2.trans (hab.2.2.2 hk).2.1, h3⟩⟩

private theorem bits_eq_shift_of_testBit {a b lo1 lo2 len : Nat}
    (h : ∀ k < len, a.testBit (lo1 + k) = b.testBit (lo2 + k)) :
    bits a lo1 len = bits b lo2 len := by
  unfold bits
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < len
  · simp only [Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]
    rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    exact h k hk
  · simp only [Nat.testBit_mod_two_pow, decide_eq_false hk, Bool.false_and]

private theorem bits_eq_of_testBit {a b lo len : Nat}
    (h : ∀ k < len, a.testBit (lo + k) = b.testBit (lo + k)) :
    bits a lo len = bits b lo len :=
  bits_eq_shift_of_testBit h

private theorem bits_self_of_lt {x len : Nat} (hx : x < 2 ^ len) :
    bits x 0 len = x := by
  unfold bits
  rw [Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt hx]

private theorem slot0_masked_testBit {old feeW clearMask keepMask : U256} {shift : Nat}
    (hclear : ∀ i < 256, clearMask.toNat.testBit i = !(decide (shift ≤ i ∧ i < shift + 24)))
    (hkeep : ∀ i < 256, keepMask.toNat.testBit i = decide (shift ≤ i ∧ i < shift + 24))
    {i : Nat} (hi : i < 256) :
    ((old &&& clearMask) ||| ((feeW <<< shift) &&& keepMask)).toNat.testBit i =
      if shift ≤ i ∧ i < shift + 24 then feeW.toNat.testBit (i - shift) else old.toNat.testBit i := by
  change (U256.or (U256.and old clearMask) (U256.and (feeW <<< shift) keepMask)).toNat.testBit i = _
  have hshl : (feeW <<< shift).toNat = (feeW.toNat <<< shift) % 2 ^ 256 := U256.toNat_shiftLeft feeW shift
  rw [U256.toNat_or, Nat.testBit_or, U256.toNat_and, Nat.testBit_and,
    U256.toNat_and, Nat.testBit_and, hshl,
    Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
    Nat.testBit_shiftLeft, hclear i hi, hkeep i hi]
  by_cases hwin : shift ≤ i ∧ i < shift + 24
  · rw [decide_eq_true hwin, decide_eq_true hwin.1, ite_eq_left hwin]
    simp only [Bool.not_true, Bool.and_false, Bool.false_or, Bool.true_and, Bool.and_true]
  · rw [decide_eq_false hwin, ite_eq_right hwin]
    simp only [Bool.not_false, Bool.and_true, Bool.and_false, Bool.or_false]

private def protocolClearMask : U256 :=
  Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff]

private def protocolKeepMask : U256 :=
  Bytes.toU256 [0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

private def lpClearMask : U256 :=
  Bytes.toU256 [0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff]

private def lpKeepMask : U256 :=
  Bytes.toU256 [0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00]

private theorem protocolClearMask_bits :
    (List.range 256).all (fun i => protocolClearMask.toNat.testBit i == !(decide (184 ≤ i ∧ i < 208))) = true := by
  decide +kernel

private theorem protocolKeepMask_bits :
    (List.range 256).all (fun i => protocolKeepMask.toNat.testBit i == decide (184 ≤ i ∧ i < 208)) = true := by
  decide +kernel

private theorem lpClearMask_bits :
    (List.range 256).all (fun i => lpClearMask.toNat.testBit i == !(decide (208 ≤ i ∧ i < 232))) = true := by
  decide +kernel

private theorem lpKeepMask_bits :
    (List.range 256).all (fun i => lpKeepMask.toNat.testBit i == decide (208 ≤ i ∧ i < 232)) = true := by
  decide +kernel

private theorem slot0FeeUpdated_protocol {old feeW : U256}
    (h24 : feeW.toNat < 2 ^ 24) (hm0 : feeW.toNat % 4096 ≤ 1000) (hm1 : feeW.toNat / 4096 ≤ 1000) :
    Slot0FeeUpdated .protocol feeW.toNat old
      ((protocolClearMask &&& old) ||| ((feeW <<< (Bytes.toU256 [0xb8]).toNat) &&& protocolKeepMask)) := by
  have hcomm (i : Nat) :
      ((protocolClearMask &&& old) ||| ((feeW <<< (Bytes.toU256 [0xb8]).toNat) &&& protocolKeepMask)).toNat.testBit i =
        ((old &&& protocolClearMask) ||| ((feeW <<< (Bytes.toU256 [0xb8]).toNat) &&& protocolKeepMask)).toNat.testBit i := by
    change (U256.or (U256.and protocolClearMask old) _).toNat.testBit i =
      (U256.or (U256.and old protocolClearMask) _).toNat.testBit i
    rw [U256.toNat_or, U256.toNat_or, U256.toNat_and protocolClearMask old, U256.toNat_and old protocolClearMask,
      Nat.land_comm protocolClearMask.toNat old.toNat]
  have hc : ∀ i < 256, protocolClearMask.toNat.testBit i = !(decide (184 ≤ i ∧ i < 184 + 24)) := fun i hi => by
    simpa only [beq_iff_eq] using List.all_eq_true.mp protocolClearMask_bits i (List.mem_range.mpr hi)
  have hk : ∀ i < 256, protocolKeepMask.toNat.testBit i = decide (184 ≤ i ∧ i < 184 + 24) := fun i hi => by
    simpa only [beq_iff_eq] using List.all_eq_true.mp protocolKeepMask_bits i (List.mem_range.mpr hi)
  have hsh : (Bytes.toU256 [0xb8]).toNat = 184 := by decide
  refine ⟨?_, ?_, fun _ => ⟨h24, hm0, hm1, ?_, ?_⟩, fun h => absurd h (by decide)⟩
  · exact bits_eq_of_testBit fun k hk_len => by
      rw [hcomm, hsh, slot0_masked_testBit hc hk (i := 0 + k) (by omega), ite_eq_right (by omega)]
  · exact bits_eq_of_testBit fun k hk_len => by
      rw [hcomm, hsh, slot0_masked_testBit hc hk (i := 160 + k) (by omega), ite_eq_right (by omega)]
  · rw [← bits_self_of_lt h24]
    exact bits_eq_shift_of_testBit fun k hk_len => by
      rw [hcomm, hsh, slot0_masked_testBit hc hk (i := 184 + k) (by omega), ite_eq_left (by omega),
        Nat.add_sub_cancel_left, Nat.zero_add]
  · exact bits_eq_of_testBit fun k hk_len => by
      rw [hcomm, hsh, slot0_masked_testBit hc hk (i := 208 + k) (by omega), ite_eq_right (by omega)]

private theorem slot0FeeUpdated_lp {old feeW : U256}
    (hmax : feeW.toNat ≤ LPFeeLibrary.maxLPFee) :
    Slot0FeeUpdated .lp feeW.toNat old
      ((lpKeepMask &&& (feeW <<< (Bytes.toU256 [0xd0]).toNat)) ||| (lpClearMask &&& old)) := by
  have hcomm (i : Nat) :
      ((lpKeepMask &&& (feeW <<< (Bytes.toU256 [0xd0]).toNat)) ||| (lpClearMask &&& old)).toNat.testBit i =
        ((old &&& lpClearMask) ||| ((feeW <<< (Bytes.toU256 [0xd0]).toNat) &&& lpKeepMask)).toNat.testBit i := by
    change (U256.or (U256.and lpKeepMask _) (U256.and lpClearMask old)).toNat.testBit i =
      (U256.or (U256.and old lpClearMask) (U256.and _ lpKeepMask)).toNat.testBit i
    rw [U256.toNat_or, U256.toNat_or, Nat.lor_comm,
      U256.toNat_and lpClearMask old, U256.toNat_and old lpClearMask, Nat.land_comm lpClearMask.toNat old.toNat,
      U256.toNat_and lpKeepMask _, U256.toNat_and _ lpKeepMask, Nat.land_comm lpKeepMask.toNat _]
  have hc : ∀ i < 256, lpClearMask.toNat.testBit i = !(decide (208 ≤ i ∧ i < 208 + 24)) := fun i hi => by
    simpa only [beq_iff_eq] using List.all_eq_true.mp lpClearMask_bits i (List.mem_range.mpr hi)
  have hk : ∀ i < 256, lpKeepMask.toNat.testBit i = decide (208 ≤ i ∧ i < 208 + 24) := fun i hi => by
    simpa only [beq_iff_eq] using List.all_eq_true.mp lpKeepMask_bits i (List.mem_range.mpr hi)
  have hsh : (Bytes.toU256 [0xd0]).toNat = 208 := by decide
  have h24 : feeW.toNat < 2 ^ 24 := Nat.lt_of_le_of_lt hmax (by unfold LPFeeLibrary.maxLPFee; decide)
  refine ⟨?_, ?_, fun h => absurd h (by decide), fun _ => ⟨hmax, ?_, ?_⟩⟩
  · exact bits_eq_of_testBit fun k hk_len => by
      rw [hcomm, hsh, slot0_masked_testBit hc hk (i := 0 + k) (by omega), ite_eq_right (by omega)]
  · exact bits_eq_of_testBit fun k hk_len => by
      rw [hcomm, hsh, slot0_masked_testBit hc hk (i := 160 + k) (by omega), ite_eq_right (by omega)]
  · exact bits_eq_of_testBit fun k hk_len => by
      rw [hcomm, hsh, slot0_masked_testBit hc hk (i := 184 + k) (by omega), ite_eq_right (by omega)]
  · rw [← bits_self_of_lt h24]
    exact bits_eq_shift_of_testBit fun k hk_len => by
      rw [hcomm, hsh, slot0_masked_testBit hc hk (i := 208 + k) (by omega), ite_eq_left (by omega),
        Nat.add_sub_cancel_left, Nat.zero_add]

/-! ### Internal callee specifications (`c142`, `c136`) -/

private theorem c142_spec {nd mid : Frame.Run.Node}
    {ctx : CallContext} {retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_2e6f_c142 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = retAddr :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    let feeW := calldataWord ctx.calldata 0xa4
    feeW &&& Nat.toU256 0xffffff = feeW ∧
      mid.start.state.stack = feeW :: rest ∧
      mid.start.state.memory.ByteEq mem := by
  have hseg : SpineSegH (NodeOb.mk (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True))
      (fun _ mid' =>
        let feeW := calldataWord ctx.calldata 0xa4
        feeW &&& Nat.toU256 0xffffff = feeW ∧
          mid'.start.state.stack = feeW :: rest ∧
          mid'.start.state.memory.ByteEq mem) [] nd (some mid) := by
    dsimp only [t_2e6f_c142] at hs
    step_h_all
    apply cpsH_branch hs hc hst hm
    · intro nx hsub hs hc hst hm
      dsimp only [t_2e80_c142] at hs
      apply cpsH_ret hs hst hm
      intro mid' _ _ hst' hm'
      refine ⟨?_, hst', hm'⟩
      have h1 := (c133_spec_u256_sub_eq_zero hsub).symm
      rw [show Bytes.toU256 [0xff, 0xff, 0xff] = Nat.toU256 0xffffff from by decide,
        show (Bytes.toU256 [0xa4]).toNat = 0xa4 from rfl] at h1
      exact h1
    · intro nx _ hs _ _ _
      exfalso
      dsimp only [t_0330_c142] at hs
      cases hs with
      | dest _ _ _ hs1 => cases hs1 with
      | next _ _ _ _ hs2 => cases hs2 with
      | next _ _ _ _ hs3 => cases hs3
  exact hseg.choose_spec.2 mid rfl

private theorem c136_worldMask_checked :
    t_3576_c136.noWorldWrite (List.replicate cert.prog.length false) = true := by
  decide +kernel

private theorem emptyNoWorldWrite_checked :
    entriesNoWorldWrite cert.prog (List.replicate cert.prog.length false) = true := by
  decide +kernel

private theorem c136_spec {nd mid : Frame.Run.Node}
    {ctx : CallContext} {slotVal retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_3576_c136 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = slotVal :: retAddr :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    bits ((nd.start.state.world.state.get ctx.recipient).storage.get slotVal).toNat 0 160 ≠ 0 ∧
      mid.start.state.stack = rest ∧
      mid.start.state.memory.ByteEq mem := by
  have hseg : SpineSegH (NodeOb.mk (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True))
      (fun _ mid' =>
        bits ((nd.start.state.world.state.get ctx.recipient).storage.get slotVal).toNat 0 160 ≠ 0 ∧
          mid'.start.state.stack = rest ∧
          mid'.start.state.memory.ByteEq mem) [] nd (some mid) := by
    dsimp only [t_3576_c136] at hs
    cases hs with
    | dest hop hpn hb hs' =>
      have hc' := (parentNext_context hpn).trans hc
      have hst' := (Burn.stack_eq hb).trans hst
      have hm' := byteEq_of_eq' (Burn.memory_eq hb) hm
      have hw_dest : _ := Burn.world_eq hb
      refine SpineSegH.step_quiet (quietH_jump hop) hpn ?_
      refine cpsH_sload_world hs' hc' hst' hm' fun nx hs hc hst hm _ => ?_
      step_h_all
      apply cpsH_branch hs hc hst hm
      · intro nx' hiz hs' hc' hst' hm'
        dsimp only [t_3593_c136] at hs'
        apply cpsH_ret hs' hst' hm'
        intro mid' _ _ hst'' hm''
        refine ⟨?_, hst'', hm''⟩
        have hmask : (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]).toNat = 2 ^ 160 - 1 := by
          decide
        intro hz
        change bits ((nd.start.state.world.state.get ctx.recipient).storage.get slotVal).toNat 0 160 = 0 at hz
        unfold bits at hz
        rw [Nat.pow_zero, Nat.div_one] at hz
        have hand0 : (U256.and (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff])
            ((nd.start.state.world.state.get ctx.recipient).storage.get slotVal)).toNat = 0 := by
          rw [U256.toNat_and, hmask, Nat.land_comm, Nat.and_two_pow_sub_one_eq_mod, hz]
        have hu0 : U256.and (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff])
            ((nd.start.state.world.state.get ctx.recipient).storage.get slotVal) = 0 := by
          apply U256.toNat_inj
          exact hand0
        change U256.eqCheck (U256.and _ _) 0 = 0 at hiz
        rw [hw_dest, hu0] at hiz
        exact absurd (by decide : U256.eqCheck 0 0 = 1) (by rw [hiz]; decide)
      · intro nx' _ hs' _ _ _
        exfalso
        dsimp only [t_3594_c136] at hs'
        cases hs' with
        | dest _ _ _ hs1 => cases hs1 with
        | next _ _ _ _ hs2 => cases hs2 with
        | next _ _ _ _ hs3 => cases hs3 with
        | next _ _ _ _ hs4 => cases hs4 with
        | next _ _ _ _ hs5 => cases hs5 with
        | next _ _ _ _ hs6 => cases hs6
  exact hseg.choose_spec.2 mid rfl

/-! ### Spine obligations and world outcome -/

/-- Node obligations for `setProtocolFee` and `updateDynamicLPFee`:
no child calls, no `TSTORE`, hashes `[key.idPre, poolPre key]` strictly before any `SSTORE`
or finish, and writes only `slot0` of `key` with the checked fee slice. -/
def feeConfigOb (key : V4.PoolKey) (kind : FeeWriteKind) (fee : Nat) : NodeOb where
  sstore := fun H w =>
    H = [key.idPre, poolPre key] ∧
      SStoreKey w = (poolBase key).toU256 ∧
      sqrtPrice w.start.state.world key ≠ 0 ∧
      Slot0FeeUpdated kind fee
        ((w.start.state.world.state.get w.start.context.recipient).storage.get (poolBase key).toU256)
        (SStoreVal w)
  tstore := fun _ _ => False
  call := fun _ _ => False
  finish := fun H _ => H = [key.idPre, poolPre key]

/-- Storage and transient-storage relation from `w0` to `w1` along a fee-config spine. -/
def FeeConfigWorldRel (key : V4.PoolKey) (kind : FeeWriteKind) (fee : Nat) (w0 w1 : World) : Prop :=
  (∀ k, tload manager w1 k = tload manager w0 k) ∧
    (∀ k < 2 ^ 256, k ≠ poolBase key → sload manager w1 k = sload manager w0 k) ∧
    (sload manager w1 (poolBase key) = sload manager w0 (poolBase key) ∨
      (sqrtPrice w0 key ≠ 0 ∧
        Slot0FeeUpdated kind fee (slot0 w0 key).toU256 (slot0 w1 key).toU256))

private theorem sload_eq_toNat_storage_get (w : World) (k : Nat) :
    (sload manager w k).toU256 = (w.state.get manager).storage.get k.toU256 := by
  unfold sload
  exact toU256_toNat _

private theorem toU256_slot0 (w : World) (key : V4.PoolKey) :
    (slot0 w key).toU256 = (w.state.get manager).storage.get (poolBase key).toU256 :=
  sload_eq_toNat_storage_get w (poolBase key)

private theorem toNat_toU256_slot0 (w : World) (key : V4.PoolKey) :
    ((slot0 w key).toU256).toNat = slot0 w key := by
  rw [toU256_slot0]
  rfl

private theorem step_nonstore_sload_tload {r : Frame.Running} {pc' : Nat} {s' : Frame.State}
    (hstep : step r = .ok (.next pc' s'))
    (hnss : r.context.code.getOp r.pc ≠ some (.next (.plain .sstore)))
    (hnts : r.context.code.getOp r.pc ≠ some (.next (.plain .tstore)))
    (hcode : (r.state.world.state.get manager).code.size ≠ 0) :
    (∀ k, sload manager s'.world k = sload manager r.state.world k) ∧
      (∀ k, tload manager s'.world k = tload manager r.state.world k) ∧
      (s'.world.state.get manager).code.size ≠ 0 := by
  have hsc : (s'.world.state.get manager).code.size ≠ 0 := by
    have h := step_code hcode hstep
    dsimp only [StepCode] at h
    rw [h]; exact hcode
  suffices hworld : (∀ k, sload manager s'.world k = sload manager r.state.world k) ∧
      (∀ k, tload manager s'.world k = tload manager r.state.world k) from
    ⟨hworld.1, hworld.2, hsc⟩
  unfold step at hstep
  cases hgo : r.getOp with
  | none => rw [hgo] at hstep; cases hstep
  | some op =>
    rw [hgo] at hstep
    cases op with
    | halt l => simp only [Except.map] at hstep; split at hstep <;> cases hstep
    | jump j =>
      have hj := JumpOp.runCore_wk
        (R := fun st τ => st = r.state.world.state ∧ τ = r.state.world.transientStorage)
        r.pc r.context ⟨rfl, rfl⟩ j
      simp only [JumpOp.run] at hstep
      split at hstep
      · cases hstep
      · rename_i pc1 s1 he1
        rw [he1] at hj
        cases hstep
        obtain ⟨hst, htr⟩ := hj
        exact ⟨fun k => by unfold sload; rw [hst], fun k => by unfold tload; rw [htr]⟩
    | next n =>
      have hsnext := Except.ok.inj hstep
      cases n with
      | push | dupn | swapn | exchange =>
        simp only [NextOp.step] at hsnext
        obtain ⟨hok, -⟩ := ofHalt_next hsnext
        obtain ⟨m, -, rfl⟩ := liftMachine_ok hok
        exact ⟨fun _ => rfl, fun _ => rfl⟩
      | message m =>
        have hwk := MessageOp.Outcome.toStep_wk (pc := r.pc + (NextOp.message m).size)
          (MessageOp.step_wkn r.context (restoreRel_closed _ _ _ rfl) r.state
            ⟨rfl, fun _ _ => rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩ m)
        change StepWK _ (NextOp.step r (.message m)) at hwk
        rw [hsnext] at hwk
        obtain ⟨htr, hother, hown⟩ := hwk
        refine ⟨fun k => ?_, fun k => by unfold tload; rw [htr]⟩
        unfold sload
        by_cases had : manager = r.context.recipient
        · rw [had] at hcode ⊢; rw [(hown hcode).1]
        · rw [hother manager had]
      | plain op =>
        simp only [NextOp.step] at hsnext
        obtain ⟨hok, -⟩ := ofHalt_next hsnext
        simp only [PlainOp.run, PlainOp.runCore] at hok
        cases hfam : PlainOp.family op with
        | word | shuffle | memory =>
          rw [hfam] at hok; obtain ⟨m, -, rfl⟩ := liftMachine_ok hok
          exact ⟨fun _ => rfl, fun _ => rfl⟩
        | log row =>
          rw [hfam] at hok
          have hk := Frame.State.liftLog_keeps r.state (row.step r.context r.state.machine)
          change r.state.liftLog (row.step r.context r.state.machine) = .ok s' at hok
          rw [hok] at hk
          exact ⟨fun k => by rw [hk.1], fun k => by rw [hk.1]⟩
        | read row =>
          rw [hfam] at hok
          have hk := Frame.State.liftRead_keeps r.context.block.rules
            (row.step r.context.block.rules r.context r.state.readView) r.state
          change r.state.liftRead r.context.block.rules
            (row.step r.context.block.rules r.context r.state.readView) = .ok s' at hok
          rw [hok] at hk
          exact ⟨fun k => by rw [hk.1], fun k => by rw [hk.1]⟩
        | store kind =>
          have hgo' : r.context.code.getOp r.pc = some (.next (.plain op)) := hgo
          cases op <;> simp only [PlainOp.family, reduceCtorEq] at hfam
          all_goals first | exact absurd hgo' hnss | exact absurd hgo' hnts

private theorem feeConfig_step_rel {key : V4.PoolKey} {kind : FeeWriteKind} {fee : Nat}
    {H : List Bytes} {w0 : World} {w nx : Frame.Run.Node}
    (hat : (feeConfigOb key kind fee).At H w) (hpn : w.parentNext = some nx)
    (hrec : w.start.context.recipient = manager)
    (hcode : (w.start.state.world.state.get manager).code.size ≠ 0)
    (hrel : FeeConfigWorldRel key kind fee w0 w.start.state.world) :
    FeeConfigWorldRel key kind fee w0 nx.start.state.world ∧
      nx.start.context.recipient = manager ∧
      (nx.start.state.world.state.get manager).code.size ≠ 0 := by
  have hnc : IsCallNode w = false := Bool.eq_false_iff.mpr hat.2.2.1
  have hnt : ¬ IsTStoreNode w := hat.2.1
  have hrec_nx : nx.start.context.recipient = manager := by
    rw [parentNext_context hpn, hrec]
  by_cases hss : IsSStoreNode w
  · obtain ⟨-, hskey, hnz, hupd⟩ := hat.1 hss
    rcases w with ⟨st, ex, run⟩
    cases run with
    | halt => cases hpn
    | callDone => simp only [IsCallNode, Frame.Run.Node.head] at hnc; cases hnc
    | callRan => simp only [IsCallNode, Frame.Run.Node.head] at hnc; cases hnc
    | callDoneEnd => cases hpn
    | callRanEnd => cases hpn
    | next hstep rest =>
      rename_i pcNext stNext
      simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
      subst nx
      have hss_op : st.context.code.getOp st.pc = some (.next (.plain .sstore)) := hss.1
      have hstep' := hstep
      unfold step at hstep
      rw [show st.getOp = some (.next (.plain .sstore)) from hss_op] at hstep
      dsimp only at hstep
      have hsnext := Except.ok.inj hstep
      obtain ⟨hrun, _⟩ := ofHalt_next hsnext
      obtain ⟨val, rest', hstk⟩ : ∃ val rest', st.state.stack = (poolBase key).toU256 :: val :: rest' := by
        have hk : SStoreKey ⟨st, ex, .next hstep' rest⟩ = (poolBase key).toU256 := hskey
        unfold SStoreKey at hk
        cases hst0 : st.state.stack with
        | nil =>
          simp only [PlainOp.run, PlainOp.runCore, PlainOp.family, Family.run, Frame.State.liftStore] at hrun
          split at hrun
          · cases hrun
          · rename_i m t hm
            obtain ⟨k', v', r', -, hs0, -⟩ := SstoreRow.step_ok hm
            change st.state.stack = _ at hs0
            rw [hst0] at hs0; cases hs0
        | cons x xs =>
          cases xs with
          | nil =>
            simp only [PlainOp.run, PlainOp.runCore, PlainOp.family, Family.run, Frame.State.liftStore] at hrun
            split at hrun
            · cases hrun
            · rename_i m t hm
              obtain ⟨k', v', r', -, hs0, -⟩ := SstoreRow.step_ok hm
              change st.state.stack = _ at hs0
              rw [hst0] at hs0; cases hs0
          | cons y ys =>
            rw [hst0, List.headD_cons] at hk
            exact ⟨y, ys, by rw [hk]⟩
      have hval_eq : SStoreVal ⟨st, ex, .next hstep' rest⟩ = val := by
        unfold SStoreVal; rw [hstk, List.tail_cons, List.headD_cons]
      rw [hval_eq, hrec] at hupd
      have hrun_op : NextOp.Run st.context st.state (.plain .sstore) stNext := ⟨st.pc, _, .inl hsnext⟩
      obtain ⟨_, -, htr, hsl_self, hsl_ne, -, -⟩ := step_sstore_world hstk hrun_op
      have hsc : (stNext.world.state.get manager).code.size ≠ 0 := by
        have h := step_code hcode hstep'
        dsimp only [StepCode] at h
        rw [h]; exact hcode
      have hbase_lt : poolBase key < 2 ^ 256 := by
        unfold poolBase hashSlot
        exact Nat.mod_lt _ (by decide)
      have htload_nx : ∀ k, tload manager stNext.world k = tload manager w0 k := fun k => by
        unfold tload; rw [htr]; exact hrel.1 k
      have hsload_ne : ∀ k < 2 ^ 256, k ≠ poolBase key →
          sload manager stNext.world k = sload manager w0 k := fun k hk hne => by
        unfold sload
        rw [hrec] at hsl_ne
        rw [hsl_ne k.toU256 fun he => hne (by
          have := congrArg U256.toNat he
          rwa [U256.toNat_toU256_of_lt hk, U256.toNat_toU256_of_lt hbase_lt] at this)]
        exact hrel.2.1 k hk hne
      have hsl_nx : (stNext.world.state.get manager).storage.get (poolBase key).toU256 = val := by
        rw [← hrec]; exact hsl_self
      have hslot0_nx : (slot0 stNext.world key).toU256 = val := by
        rw [toU256_slot0, hsl_nx]
      have hupd' : Slot0FeeUpdated kind fee ((st.state.world.state.get manager).storage.get (poolBase key).toU256)
          (slot0 stNext.world key).toU256 := by
        rw [hslot0_nx]; exact hupd
      rw [← toU256_slot0 st.state.world key] at hupd'
      refine ⟨⟨htload_nx, hsload_ne, Or.inr ?_⟩, hrec_nx, hsc⟩
      rcases hrel.2.2 with hsame | ⟨hnz0, hupd0⟩
      · have hslot_same : (slot0 st.state.world key).toU256 = (slot0 w0 key).toU256 := by
          unfold slot0; rw [hsame]
        refine ⟨?_, ?_⟩
        · unfold sqrtPrice slot0 at hnz ⊢; rw [← hsame]; exact hnz
        · rwa [hslot_same] at hupd'
      · exact ⟨hnz0, hupd0.trans hupd'⟩
  · rcases w with ⟨st, ex, run⟩
    cases run with
    | halt => cases hpn
    | callDone => simp only [IsCallNode, Frame.Run.Node.head] at hnc; cases hnc
    | callRan => simp only [IsCallNode, Frame.Run.Node.head] at hnc; cases hnc
    | callDoneEnd => cases hpn
    | callRanEnd => cases hpn
    | next hstep rest =>
      rename_i pcNext stNext
      simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hpn
      subst nx
      have hnss : st.context.code.getOp st.pc ≠ some (.next (.plain .sstore)) := fun hop =>
        hss ⟨hop, _, _, rfl⟩
      obtain ⟨hsload, htload, hsc⟩ := step_nonstore_sload_tload hstep hnss hnt hcode
      refine ⟨⟨fun k => (htload k).trans (hrel.1 k),
        fun k hk hne => (hsload k).trans (hrel.2.1 k hk hne), ?_⟩, hrec_nx, hsc⟩
      rcases hrel.2.2 with hsame | ⟨hnz0, hupd0⟩
      · exact Or.inl ((hsload _).trans hsame)
      · refine Or.inr ⟨hnz0, ?_⟩
        have hsl : (slot0 stNext.world key).toU256 = (slot0 st.state.world key).toU256 := by
          unfold slot0; rw [hsload]
        rwa [hsl]

/-- **Spine outcome for `feeConfigOb`**: every spine node is non-call, and at `m`
`FeeConfigWorldRel` holds relative to `F`. -/
theorem feeConfig_spine_outcome {F m : Frame.Run.Node} {key : V4.PoolKey} {kind : FeeWriteKind}
    {fee : Nat} (hist : SpineHist (feeConfigOb key kind fee) [] F)
    (hrec : F.start.context.recipient = manager)
    (hcode : (F.start.state.world.state.get manager).code.size ≠ 0)
    (hm : m ∈ Frame.Run.spine F.run) :
    (∀ w ∈ Frame.Run.spine F.run, IsCallNode w = false) ∧
      FeeConfigWorldRel key kind fee F.start.state.world m.start.state.world := by
  have noCalls : ∀ w ∈ Frame.Run.spine F.run, IsCallNode w = false := fun w hw =>
    Bool.eq_false_iff.mpr (hist.mem hw).choose_spec.2.2.2.1
  have atIndex : ∀ (i : Nat) (n : Frame.Run.Node), (Frame.Run.spine F.run)[i]? = some n →
      FeeConfigWorldRel key kind fee F.start.state.world n.start.state.world ∧
        n.start.context.recipient = manager ∧
        (n.start.state.world.state.get manager).code.size ≠ 0 := by
    intro i
    induction i with
    | zero =>
      intro n hn
      rcases F with ⟨r, out, run⟩
      rw [spine_zero run, Option.some.injEq] at hn
      cases hn
      exact ⟨⟨fun _ => rfl, fun _ _ _ => rfl, Or.inl rfl⟩, hrec, hcode⟩
    | succ i ih =>
      intro n hn
      cases hprev : (Frame.Run.spine F.run)[i]? with
      | none =>
        have hlt := (List.getElem?_eq_some_iff.mp hn).1
        rw [List.getElem?_eq_none_iff] at hprev
        omega
      | some prev =>
        obtain ⟨hrel, hrec_p, hcode_p⟩ := ih prev hprev
        exact feeConfig_step_rel (HistOk.getElem hist hprev) (spine_next F.run i prev n hprev hn)
          hrec_p hcode_p hrel
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hm
  exact ⟨noCalls, (atIndex i m hi).1⟩

/-! ### Top-level bytecode proofs for `setProtocolFee` (`c224`) and `updateDynamicLPFee` (`c219`) -/

private theorem keccak_poolPre_eq_poolBase (key : V4.PoolKey) :
    keccakBytes (poolPre key) = (poolBase key).toU256 := by
  unfold poolBase hashSlot
  rw [show keccakN (poolPre key) = (keccakBytes (poolPre key)).toNat from rfl,
    Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt (keccakBytes (poolPre key)))]
  exact (toU256_toNat _).symm

private theorem poolPre_of_keccak_eq (key : V4.PoolKey) :
    (keccakBytes key.idPre).toBytes ++ (Bytes.toU256 [0x06]).toBytes = poolPre key := by
  unfold poolPre PoolKey.id mapPre wordOf
  rw [show keccakN key.idPre = (keccakBytes key.idPre).toNat from rfl, toU256_toNat,
    show (6 : Nat) = (Bytes.toU256 [0x06]).toNat from rfl, toU256_toNat]

private theorem protocolFee_bounds_of_lt {feeW : U256}
    (h24 : feeW &&& Nat.toU256 0xffffff = feeW)
    (hlt0 : U256.ltCheck (feeW &&& Bytes.toU256 [0x0f, 0xff]) (Bytes.toU256 [0x03, 0xe9]) &&&
      U256.ltCheck (feeW &&& Bytes.toU256 [0xff, 0xf0, 0x00]) (Bytes.toU256 [0x3e, 0x90, 0x00]) ≠ 0) :
    feeW.toNat < 2 ^ 24 ∧ feeW.toNat % 4096 ≤ 1000 ∧ feeW.toNat / 4096 ≤ 1000 := by
  have hf24 : feeW.toNat < 2 ^ 24 := by
    rw [← h24, show (feeW &&& Nat.toU256 0xffffff) = U256.and feeW (Nat.toU256 0xffffff) from rfl,
      U256.toNat_and, show (Nat.toU256 0xffffff).toNat = 2 ^ 24 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have h1 : (feeW &&& Bytes.toU256 [0x0f, 0xff]).toNat < 1001 := by
    by_contra hge
    have hlt_eq : U256.ltCheck (feeW &&& Bytes.toU256 [0x0f, 0xff]) (Bytes.toU256 [0x03, 0xe9]) = 0 := by
      unfold U256.ltCheck
      rw [ite_eq_right (by rw [U256.lt_iff_toNat_lt_toNat]; exact fun h => hge (by simpa only [show (Bytes.toU256 [0x03, 0xe9]).toNat = 1001 by decide] using h))]
    rw [hlt_eq, show (0 : U256) &&& _ = 0 from by
      apply U256.toNat_inj
      change (U256.and 0 _).toNat = (0 : U256).toNat
      rw [U256.toNat_and, show (0 : U256).toNat = 0 from rfl, Nat.zero_and]] at hlt0
    exact hlt0 rfl
  have h2 : (feeW &&& Bytes.toU256 [0xff, 0xf0, 0x00]).toNat < 1001 * 4096 := by
    by_contra hge
    have hlt_eq : U256.ltCheck (feeW &&& Bytes.toU256 [0xff, 0xf0, 0x00]) (Bytes.toU256 [0x3e, 0x90, 0x00]) = 0 := by
      unfold U256.ltCheck
      rw [ite_eq_right (by rw [U256.lt_iff_toNat_lt_toNat]; exact fun h => hge (by simpa only [show (Bytes.toU256 [0x3e, 0x90, 0x00]).toNat = 1001 * 4096 by decide] using h))]
    rw [hlt_eq, show _ &&& (0 : U256) = 0 from by
      apply U256.toNat_inj
      change (U256.and _ 0).toNat = (0 : U256).toNat
      rw [U256.toNat_and, show (0 : U256).toNat = 0 from rfl, Nat.and_zero]] at hlt0
    exact hlt0 rfl
  have hm0 : (feeW &&& Bytes.toU256 [0x0f, 0xff]).toNat = feeW.toNat % 4096 := by
    change (U256.and feeW (Bytes.toU256 [0x0f, 0xff])).toNat = _
    rw [U256.toNat_and, show (Bytes.toU256 [0x0f, 0xff]).toNat = 2 ^ 12 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
  have hm1 : (feeW &&& Bytes.toU256 [0xff, 0xf0, 0x00]).toNat = (feeW.toNat / 4096) * 4096 := by
    change (U256.and feeW (Bytes.toU256 [0xff, 0xf0, 0x00])).toNat = _
    rw [U256.toNat_and, show (Bytes.toU256 [0xff, 0xf0, 0x00]).toNat = (2 ^ 12 - 1) * 2 ^ 12 by decide]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : 12 ≤ i ∧ i < 24
    · have hmask : ((2 ^ 12 - 1) * 2 ^ 12).testBit i = true := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, decide_eq_true hi.1, Bool.true_and,
          Nat.testBit_two_pow_sub_one]
        exact decide_eq_true (by omega)
      have hdiv : ((feeW.toNat / 4096) * 4096).testBit i = feeW.toNat.testBit i := by
        rw [show 4096 = 2 ^ 12 by decide, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft,
          decide_eq_true hi.1, Bool.true_and, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
          show 12 + (i - 12) = i by omega]
      rw [hmask, Bool.and_true, hdiv]
    · by_cases hlt12 : i < 12
      · have hmask : ((2 ^ 12 - 1) * 2 ^ 12).testBit i = false := by
          rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]
        have hdiv : ((feeW.toNat / 4096) * 4096).testBit i = false := by
          rw [show 4096 = 2 ^ 12 by decide, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft,
            decide_eq_false (by omega), Bool.false_and]
        rw [hmask, Bool.and_false, hdiv]
      · have hdiv_lt : (feeW.toNat / 4096) * 4096 < 2 ^ 24 :=
          Nat.lt_of_le_of_lt (Nat.div_mul_le_self _ _) hf24
        have hf0 : feeW.toNat.testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hf24 (Nat.pow_le_pow_right (by decide) (by omega)))
        have hd0 : ((feeW.toNat / 4096) * 4096).testBit i = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hdiv_lt (Nat.pow_le_pow_right (by decide) (by omega)))
        rw [hf0, Bool.false_and, hd0]
  omega

private theorem c224_setProtocolFee_spine {nd : Frame.Run.Node} {ctx : CallContext} {sel : U256}
    {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_0e59_c224 none) (hc : nd.start.context = ctx)
    (hrec : ctx.recipient = manager)
    (hst : nd.start.state.stack = [sel])
    (hm : nd.start.state.memory.ByteEq (mem.write 0x40 (Bytes.toU256 [0xa0]).toBytes)) :
    SpineSegH (feeConfigOb (V4.calldataKey ctx.calldata 0) .protocol (calldataWord ctx.calldata 0xa4).toNat)
      (fun _ _ => False) [] nd none := by
  have hfmp0 : (mem.write 0x40 (Bytes.toU256 [0xa0]).toBytes).wordAt 0x40 = Nat.toU256 0xa0 := by
    rw [Memory.wordAt_write_self]; decide
  dsimp only [t_0e59_c224] at hs
  step_h_all
  apply cpsH_branch hs hc hst hm
  swap
  · intro nx _ hs _ _ _; exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
  intro nx _ hs hc hst hm
  dsimp only [t_0e5f_c224] at hs
  step_h_all
  apply cpsH_branch hs hc hst hm
  swap
  · intro nx _ hs _ _ _; exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
  intro nx _ hs hc hst hm
  dsimp only [t_0e89_c224] at hs
  step_h_all
  refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
    (fun nx' g' mid hg' hs' hc' hst' hm' => by
      rw [show cert.prog[133]? = some t_2e81_c133 from rfl] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact (c133_spec (P := fun _ => True) hs' hc' hst' hm' (by rw [hfmp0]; decide)).2 _ rfl)
    fun nx' mid _ _ _ _ _ _ hmctx hq hs2 => ?_
  obtain ⟨hst133, hm133, _, _, hw0, hw1, hw2, hw3, hw4⟩ := hq
  rw [hfmp0] at hst133 hm133
  obtain ⟨hk0, hk1, hk2, hk3, hk4, _⟩ := c133_words hm133
  clear hm133
  have hs := hs2
  have hc := hmctx
  have hst := hst133
  have hm := Memory.byteEq_refl mid.start.state.memory
  dsimp only [t_0e91_c224] at hs
  step_h_all
  refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
    (fun nx' g' mid2 hg' hs' hc' hst' hm' => by
      rw [show cert.prog[142]? = some t_2e6f_c142 from rfl] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact c142_spec hs' hc' hst' hm')
    fun nx' mid2 _ _ _ _ _ _ hmctx2 hq2 hs3 => ?_
  obtain ⟨hfee24, hst142, hm142⟩ := hq2
  have hs := hs3
  have hc := hmctx2
  have hst := hst142
  have hm := hm142
  dsimp only [t_0e99_c224] at hs
  step_h_all
  apply cpsH_branch hs hc hst hm
  swap
  · intro nx _ hs _ _ _; exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
  intro nx _ hs hc hst hm
  dsimp only [t_0eba_c224] at hs
  step_h_all
  apply cpsH_branch hs hc hst hm
  swap
  · intro nx _ hs _ _ _; exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
  intro nx hlt_iszero hs hc hst hm
  have hlt0 : U256.ltCheck (calldataWord ctx.calldata 0xa4 &&& Bytes.toU256 [0x0f, 0xff])
      (Bytes.toU256 [0x03, 0xe9]) &&&
      U256.ltCheck (calldataWord ctx.calldata 0xa4 &&& Bytes.toU256 [0xff, 0xf0, 0x00])
        (Bytes.toU256 [0x3e, 0x90, 0x00]) ≠ 0 := by
    intro h0
    change (U256.and _ _).eqCheck 0 = 0 at hlt_iszero
    change U256.and (U256.ltCheck (U256.and _ _) _) (U256.ltCheck (U256.and _ _) _) = 0 at h0
    rw [h0] at hlt_iszero
    exact absurd (by decide : U256.eqCheck 0 0 = 1) (by rw [hlt_iszero]; decide)
  obtain ⟨hf24, hfm0, hfm1⟩ := protocolFee_bounds_of_lt hfee24 hlt0
  dsimp only [t_0ed4_c224] at hs
  step_h_all
  -- Rewrite the first `KECCAK256` memory read `[0xa0, 0x140)` to `(calldataKey ctx.calldata 0).idPre`.
  set mem0 := mid.start.state.memory
  have hread1 : (mem0.read (Nat.toU256 0xa0).toNat (Bytes.toU256 [0xa0]).toNat).1 =
      (V4.calldataKey ctx.calldata 0).idPre := by
    rw [show (Nat.toU256 0xa0).toNat = 0xa0 from rfl,
      show (Bytes.toU256 [0xa0]).toNat = 0xa0 from rfl,
      Memory.read_five_words_eq _ 0xa0 hk0 hk1 hk2 hk3 hk4]
    exact idPre_of_words hw0 hw1 hw2 hw3 hw4
  rw [hread1] at hst hm ⊢
  have hread2 : (((mem0.write (Bytes.toU256 []).toNat
      (keccakBytes (V4.calldataKey ctx.calldata 0).idPre).toBytes).write
      (Bytes.toU256 [0x20]).toNat (Bytes.toU256 [0x06]).toBytes).read
      (Bytes.toU256 []).toNat (Bytes.toU256 [0x40]).toNat).1 =
      poolPre (V4.calldataKey ctx.calldata 0) := by
    rw [show (Bytes.toU256 []).toNat = 0 from rfl,
      show (Bytes.toU256 [0x20]).toNat = 0x20 from rfl,
      show (Bytes.toU256 [0x40]).toNat = 0x40 from rfl]
    rw [show (0x40 : Nat) = 32 + 32 from rfl, Memory.read_append]
    have hhi : (((mem0.write 0 (keccakBytes (V4.calldataKey ctx.calldata 0).idPre).toBytes).write
        0x20 (Bytes.toU256 [0x06]).toBytes).read 0x20 32).1 = (Bytes.toU256 [0x06]).toBytes := by
      have h := Memory.read_write_exact
        (mem0.write 0 (keccakBytes (V4.calldataKey ctx.calldata 0).idPre).toBytes)
        0x20 (Bytes.toU256 [0x06]).toBytes
      rwa [U256.length_toBytes] at h
    have hlo : (((mem0.write 0 (keccakBytes (V4.calldataKey ctx.calldata 0).idPre).toBytes).write
        0x20 (Bytes.toU256 [0x06]).toBytes).read 0 32).1 =
        (keccakBytes (V4.calldataKey ctx.calldata 0).idPre).toBytes := by
      rw [Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ 0x20 0 32 _ (.inr (by omega)))]
      have h := Memory.read_write_exact mem0 0 (keccakBytes (V4.calldataKey ctx.calldata 0).idPre).toBytes
      rwa [U256.length_toBytes] at h
    rw [show (0 + 32 : Nat) = 0x20 from rfl, hlo, hhi]
    exact poolPre_of_keccak_eq _
  rw [hread2] at hst ⊢
  rw [keccak_poolPre_eq_poolBase] at hst
  refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
    (fun nx' g' mid3 hg' hs' hc' hst' hm' => by
      rw [show cert.prog[136]? = some t_3576_c136 from rfl] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact And.intro (c136_spec hs' hc' hst' hm')
        (hs'.world_eq_of_tree emptyNoWorldWrite_checked c136_worldMask_checked))
    fun nx' mid3 _ _ _ _ _ _ hmctx3 hq3 hs4 => ?_
  obtain ⟨⟨hsqrt_nz, hst136, hm136⟩, hworld136⟩ := hq3
  have hsqrt_mid : sqrtPrice mid3.start.state.world (V4.calldataKey ctx.calldata 0) ≠ 0 := by
    unfold sqrtPrice slot0 sload
    rw [hworld136, ← hrec]
    exact hsqrt_nz
  have hs := hs4
  have hc := hmctx3
  have hst := hst136
  have hm := hm136
  dsimp only [t_0f0f_c224] at hs
  have hw0 : mid3.start.state.world = mid3.start.state.world := rfl
  refine cpsH_dest_w hs hc hst hm hw0 fun nx hs hc hst hm hw => ?_
  refine cpsH_dup_w hs hc hst rfl hm hw fun nx hs hc hst hm hw => ?_
  have hw_pre := hw
  refine cpsH_sload_world hs hc hst hm fun nx hs hc hst hm hw_sl => ?_
  have hw := hw_sl.trans hw
  step_hw
  refine cpsH_sstore hs hc hst hm ?_ fun nx hs hc hst hm => ?_
  · refine ⟨rfl, by unfold SStoreKey; rw [hst]; rfl, ?_, ?_⟩
    · rw [hw]; exact hsqrt_mid
    · unfold SStoreVal; rw [hst]
      dsimp only [List.tail_cons, List.set, List.headD]
      rw [hw, hw_pre, hc]
      exact slot0FeeUpdated_protocol hf24 hfm0 hfm1
  · step_h_all
    refine cpsH_log (n := 2) (topics := [_, _]) hs hc hst rfl hm fun nx hs hc hst hm => ?_
    exact cpsH_last_stop hs rfl

private theorem c172_spec' {nd mid : Frame.Run.Node}
    {ctx : CallContext} {fee retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_368e_c172 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = fee :: retAddr :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    (fee &&& Nat.toU256 0xffffff).toNat ≤ LPFeeLibrary.maxLPFee ∧
      mid.start.state.stack = rest ∧
      mid.start.state.memory.ByteEq mem := by
  have hseg : SpineSegH (NodeOb.mk (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True))
      (fun _ mid' =>
        (fee &&& Nat.toU256 0xffffff).toNat ≤ LPFeeLibrary.maxLPFee ∧
          mid'.start.state.stack = rest ∧
          mid'.start.state.memory.ByteEq mem) [] nd (some mid) := by
    dsimp only [t_368e_c172] at hs
    step_h_all
    apply cpsH_branch hs hc hst hm
    · intro nx hgt hs hc hst hm
      dsimp only [t_369e_c172] at hs
      step_h_all
      apply cpsH_ret hs hst hm
      intro mid' _ _ hst'' hm''
      refine ⟨?_, hst'', hm''⟩
      change U256.gtCheck (U256.and (Bytes.toU256 [0xff, 0xff, 0xff]) fee)
        (Bytes.toU256 [0x0f, 0x42, 0x40]) = 0 at hgt
      have hmask : Bytes.toU256 [0xff, 0xff, 0xff] = Nat.toU256 0xffffff := by decide
      have hmax : Bytes.toU256 [0x0f, 0x42, 0x40] = Nat.toU256 LPFeeLibrary.maxLPFee := by
        unfold LPFeeLibrary.maxLPFee; decide
      rw [hmask, hmax] at hgt
      change (U256.gtCheck (Nat.toU256 0xffffff &&& fee)) (Nat.toU256 LPFeeLibrary.maxLPFee) = 0 at hgt
      have hle : (Nat.toU256 0xffffff &&& fee).toNat ≤ LPFeeLibrary.maxLPFee := by
        unfold U256.gtCheck at hgt
        by_contra hgt'
        have hlt : LPFeeLibrary.maxLPFee < (Nat.toU256 0xffffff &&& fee).toNat := Nat.lt_of_not_le hgt'
        have hltU : (Nat.toU256 0xffffff &&& fee) > Nat.toU256 LPFeeLibrary.maxLPFee := by
          change Nat.toU256 LPFeeLibrary.maxLPFee < (Nat.toU256 0xffffff &&& fee)
          rw [U256.lt_iff_toNat_lt_toNat,
            show (Nat.toU256 LPFeeLibrary.maxLPFee).toNat = LPFeeLibrary.maxLPFee by
              unfold LPFeeLibrary.maxLPFee; decide]
          exact hlt
        rw [ite_eq_left hltU] at hgt
        cases hgt
      rw [show (fee &&& Nat.toU256 0xffffff) = U256.and fee (Nat.toU256 0xffffff) from rfl,
        U256.toNat_and, Nat.land_comm, ← U256.toNat_and]
      exact hle
    · intro nx _ hs' _ _ _
      exfalso
      dsimp only [t_36a0_c172] at hs'
      cases hs' with
      | dest _ _ _ hs1 =>
        cases hs1 with
        | next _ _ _ _ hs2 => cases hs2 with
        | next _ _ _ _ hs3 => cases hs3 with
        | next _ _ _ _ hs4 => cases hs4 with
        | next _ _ _ _ hs5 => cases hs5 with
        | next _ _ _ _ hs6 => cases hs6 with
        | next _ _ _ _ hs7 => cases hs7 with
        | next _ _ _ _ hs8 => cases hs8
  exact hseg.choose_spec.2 mid rfl

private theorem c219_updateDynamicLPFee_spine {nd : Frame.Run.Node} {ctx : CallContext} {sel : U256}
    {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_2152_c219 none) (hc : nd.start.context = ctx)
    (hrec : ctx.recipient = manager)
    (hst : nd.start.state.stack = [sel])
    (hm : nd.start.state.memory.ByteEq (mem.write 0x40 (Bytes.toU256 [0xa0]).toBytes)) :
    SpineSegH (feeConfigOb (V4.calldataKey ctx.calldata 0) .lp (calldataWord ctx.calldata 0xa4).toNat)
      (fun _ _ => False) [] nd none := by
  have hfmp0 : (mem.write 0x40 (Bytes.toU256 [0xa0]).toBytes).wordAt 0x40 = Nat.toU256 0xa0 := by
    rw [Memory.wordAt_write_self]; decide
  dsimp only [t_2152_c219] at hs
  step_h_all
  apply cpsH_branch hs hc hst hm
  swap
  · intro nx _ hs _ _ _; exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
  intro nx _ hs hc hst hm
  dsimp only [t_2158_c219] at hs
  step_h_all
  apply cpsH_branch hs hc hst hm
  swap
  · intro nx _ hs _ _ _; exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
  intro nx _ hs hc hst hm
  dsimp only [t_2182_c219] at hs
  step_h_all
  refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
    (fun nx' g' mid hg' hs' hc' hst' hm' => by
      rw [show cert.prog[133]? = some t_2e81_c133 from rfl] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact (c133_spec (P := fun _ => True) hs' hc' hst' hm' (by rw [hfmp0]; decide)).2 _ rfl)
    fun nx' mid _ _ _ _ _ _ hmctx hq hs2 => ?_
  obtain ⟨hst133, hm133, _, _, hw0, hw1, hw2, hw3, hw4⟩ := hq
  rw [hfmp0] at hst133 hm133
  obtain ⟨hk0, hk1, hk2, hk3, hk4, _⟩ := c133_words hm133
  clear hm133
  have hs := hs2
  have hc := hmctx
  have hst := hst133
  have hm := Memory.byteEq_refl mid.start.state.memory
  dsimp only [t_218a_c219] at hs
  step_h_all
  refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
    (fun nx' g' mid2 hg' hs' hc' hst' hm' => by
      rw [show cert.prog[142]? = some t_2e6f_c142 from rfl] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact c142_spec hs' hc' hst' hm')
    fun nx' mid2 _ _ _ _ _ _ hmctx2 hq2 hs3 => ?_
  obtain ⟨hfee24, hst142, hm142⟩ := hq2
  have hs := hs3
  have hc := hmctx2
  have hst := hst142
  have hm := hm142
  dsimp only [t_2192_c219] at hs
  step_h_all
  apply cpsH_branch hs hc hst hm
  · intro nx hiszero hs hc hst hm
    dsimp only [t_21aa_c35] at hs
    step_h_all
    apply cpsH_branch hs hc hst hm
    · intro _ hz _ _ _ _
      change U256.eqCheck _ 0 = 0 at hz
      rw [hiszero] at hz
      exact absurd (by decide : U256.eqCheck 0 0 = 1) (by rw [hz]; decide)
    · intro nx _ hs _ _ _; exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
  intro nx _ hs hc hst hm
  dsimp only [t_2246_c219] at hs
  step_h_all
  apply cpsH_jump hs hc hst hm
  intro nx g hg hs hc hst hm
  rw [show cert.prog[35]? = some t_21aa_c35 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  dsimp only [t_21aa_c35] at hs
  step_h_all
  apply cpsH_branch hs hc hst hm
  swap
  · intro nx _ hs _ _ _; exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
  intro nx _ hs hc hst hm
  dsimp only [t_21af_c35] at hs
  step_h_all
  refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
    (fun nx' g' mid3 hg' hs' hc' hst' hm' => by
      rw [show cert.prog[172]? = some t_368e_c172 from rfl] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact c172_spec' hs' hc' hst' hm')
    fun nx' mid3 _ _ _ _ _ _ hmctx3 hq3 hs4 => ?_
  obtain ⟨hmax, hst172, hm172⟩ := hq3
  have hfee_le : (calldataWord ctx.calldata 0xa4).toNat ≤ LPFeeLibrary.maxLPFee := by
    rwa [hfee24] at hmax
  have hs := hs4
  have hc := hmctx3
  have hst := hst172
  have hm := hm172
  dsimp only [t_21ba_c35] at hs
  step_h_all
  set mem0 := mid.start.state.memory
  have hread1 : (mem0.read (Nat.toU256 0xa0).toNat (Bytes.toU256 [0xa0]).toNat).1 =
      (V4.calldataKey ctx.calldata 0).idPre := by
    rw [show (Nat.toU256 0xa0).toNat = 0xa0 from rfl,
      show (Bytes.toU256 [0xa0]).toNat = 0xa0 from rfl,
      Memory.read_five_words_eq _ 0xa0 hk0 hk1 hk2 hk3 hk4]
    exact idPre_of_words hw0 hw1 hw2 hw3 hw4
  rw [hread1] at hst hm ⊢
  have hread2 : (((mem0.write (Bytes.toU256 []).toNat
      (keccakBytes (V4.calldataKey ctx.calldata 0).idPre).toBytes).write
      (Bytes.toU256 [0x20]).toNat (Bytes.toU256 [0x06]).toBytes).read
      (Bytes.toU256 []).toNat (Bytes.toU256 [0x40]).toNat).1 =
      poolPre (V4.calldataKey ctx.calldata 0) := by
    rw [show (Bytes.toU256 []).toNat = 0 from rfl,
      show (Bytes.toU256 [0x20]).toNat = 0x20 from rfl,
      show (Bytes.toU256 [0x40]).toNat = 0x40 from rfl]
    rw [show (0x40 : Nat) = 32 + 32 from rfl, Memory.read_append]
    have hhi : (((mem0.write 0 (keccakBytes (V4.calldataKey ctx.calldata 0).idPre).toBytes).write
        0x20 (Bytes.toU256 [0x06]).toBytes).read 0x20 32).1 = (Bytes.toU256 [0x06]).toBytes := by
      have h := Memory.read_write_exact
        (mem0.write 0 (keccakBytes (V4.calldataKey ctx.calldata 0).idPre).toBytes)
        0x20 (Bytes.toU256 [0x06]).toBytes
      rwa [U256.length_toBytes] at h
    have hlo : (((mem0.write 0 (keccakBytes (V4.calldataKey ctx.calldata 0).idPre).toBytes).write
        0x20 (Bytes.toU256 [0x06]).toBytes).read 0 32).1 =
        (keccakBytes (V4.calldataKey ctx.calldata 0).idPre).toBytes := by
      rw [Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ 0x20 0 32 _ (.inr (by omega)))]
      have h := Memory.read_write_exact mem0 0 (keccakBytes (V4.calldataKey ctx.calldata 0).idPre).toBytes
      rwa [U256.length_toBytes] at h
    rw [show (0 + 32 : Nat) = 0x20 from rfl, hlo, hhi]
    exact poolPre_of_keccak_eq _
  rw [hread2] at hst ⊢
  rw [keccak_poolPre_eq_poolBase] at hst
  refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
    (fun nx' g' mid4 hg' hs' hc' hst' hm' => by
      rw [show cert.prog[136]? = some t_3576_c136 from rfl] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact And.intro (c136_spec hs' hc' hst' hm')
        (hs'.world_eq_of_tree emptyNoWorldWrite_checked c136_worldMask_checked))
    fun nx' mid4 _ _ _ _ _ _ hmctx4 hq4 hs5 => ?_
  obtain ⟨⟨hsqrt_nz, hst136, hm136⟩, hworld136⟩ := hq4
  have hsqrt_mid : sqrtPrice mid4.start.state.world (V4.calldataKey ctx.calldata 0) ≠ 0 := by
    unfold sqrtPrice slot0 sload
    rw [hworld136, ← hrec]
    exact hsqrt_nz
  have hs := hs5
  have hc := hmctx4
  have hst := hst136
  have hm := hm136
  dsimp only [t_21d0_c35] at hs
  have hw0 : mid4.start.state.world = mid4.start.state.world := rfl
  refine cpsH_dest_w hs hc hst hm hw0 fun nx hs hc hst hm hw => ?_
  refine cpsH_dup_w hs hc hst rfl hm hw fun nx hs hc hst hm hw => ?_
  have hw_pre := hw
  refine cpsH_sload_world hs hc hst hm fun nx hs hc hst hm hw_sl => ?_
  have hw := hw_sl.trans hw
  step_hw
  refine cpsH_sstore hs hc hst hm ?_ fun nx hs hc hst hm => ?_
  · refine ⟨rfl, by unfold SStoreKey; rw [hst]; rfl, ?_, ?_⟩
    · rw [hw]; exact hsqrt_mid
    · unfold SStoreVal; rw [hst]
      dsimp only [List.tail_cons, List.set, List.headD]
      rw [hw, hw_pre, hc]
      exact slot0FeeUpdated_lp hfee_le
  · exact cpsH_last_stop hs rfl

/-- Selector constant for `setProtocolFee(PoolKey,uint24)`. -/
def selSetProtocolFee : Nat := selector ("setProtocolFee(" ++ keySig ++ ",uint24)")

/-- Selector constant for `updateDynamicLPFee(PoolKey,uint24)`. -/
def selUpdateDynamicLPFee : Nat := selector ("updateDynamicLPFee(" ++ keySig ++ ",uint24)")

theorem selSetProtocolFee_eq : selSetProtocolFee = 0x7e87ce7d := by decide +kernel
theorem selUpdateDynamicLPFee_eq : selUpdateDynamicLPFee = 0x52759651 := by decide +kernel

/-- **Exported spine theorem for `setProtocolFee`**. -/
theorem setProtocolFee_spineHist {F : Frame.Run.Node} {ex : Frame.Exit}
    (codeEq : F.start.context.code = managerCode) (entered : F.start.Entered)
    (hrec : F.start.context.recipient = manager)
    (exitEq : F.exit = .ok ex) (stops : Stops ex)
    (hsel : calldataSelector F.start.context.calldata = selSetProtocolFee) :
    SpineHist
      (feeConfigOb (V4.calldataKey F.start.context.calldata 0) .protocol
        (calldataWord F.start.context.calldata 0xa4).toNat) [] F := by
  rcases F with ⟨r, out, run⟩
  obtain rfl : out = .ok ex := exitEq
  obtain ⟨f, found, spine⟩ := lift_sound_spine cert_check (cert_law _)
    (codeEq.trans code_eq_managerCode.symm) entered.pc stops run
  rw [show cert.prog[0]? = some t_0000_c0 from rfl, Option.some.injEq] at found
  subst f
  have hword := calldataWord_shr_of_selector (hsel.trans selSetProtocolFee_eq) (by decide)
  refine (manager_dispatch_spine hword (by decide)
    (show (findSelector (Nat.toU256 0x7e87ce7d) 32 c0_dispatch_head).map Subtype.val = some 224 by
      decide +kernel)
    spine rfl entered.stack (Memory.ByteEq.refl _)
    fun _ _ found run hc hst hm => ?_).spineHist
  rw [show cert.prog[224]? = some t_0e59_c224 from rfl, Option.some.injEq] at found
  subst found
  exact c224_setProtocolFee_spine run hc hrec hst hm

/-- **Exported spine theorem for `updateDynamicLPFee`**. -/
theorem updateDynamicLPFee_spineHist {F : Frame.Run.Node} {ex : Frame.Exit}
    (codeEq : F.start.context.code = managerCode) (entered : F.start.Entered)
    (hrec : F.start.context.recipient = manager)
    (exitEq : F.exit = .ok ex) (stops : Stops ex)
    (hsel : calldataSelector F.start.context.calldata = selUpdateDynamicLPFee) :
    SpineHist
      (feeConfigOb (V4.calldataKey F.start.context.calldata 0) .lp
        (calldataWord F.start.context.calldata 0xa4).toNat) [] F := by
  rcases F with ⟨r, out, run⟩
  obtain rfl : out = .ok ex := exitEq
  obtain ⟨f, found, spine⟩ := lift_sound_spine cert_check (cert_law _)
    (codeEq.trans code_eq_managerCode.symm) entered.pc stops run
  rw [show cert.prog[0]? = some t_0000_c0 from rfl, Option.some.injEq] at found
  subst f
  have hword := calldataWord_shr_of_selector (hsel.trans selUpdateDynamicLPFee_eq) (by decide)
  refine (manager_dispatch_spine hword (by decide)
    (show (findSelector (Nat.toU256 0x52759651) 32 c0_dispatch_head).map Subtype.val = some 219 by
      decide +kernel)
    spine rfl entered.stack (Memory.ByteEq.refl _)
    fun _ _ found run hc hst hm => ?_).spineHist
  rw [show cert.prog[219]? = some t_2152_c219 from rfl, Option.some.injEq] at found
  subst found
  exact c219_updateDynamicLPFee_spine run hc hrec hst hm

end Blanc.Lift.UniswapV4.PoolManager

