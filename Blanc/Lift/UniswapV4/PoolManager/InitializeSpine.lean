import Blanc.Lift.UniswapV4.PoolManager.ClearDispatchSpine
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityHelpers
import Blanc.Lift.UniswapV4.PoolManager.SwapTickAtPrice
import Blanc.Lift.UniswapV4.PoolManager.DonateHookSite
import Blanc.Lift.UniswapV4.PoolManager.SwapEntry
import Blanc.Lift.UniswapV4.PoolManager.SwapWorldKit
import Blanc.Uniswap.V4.Layout
import Blanc.Uniswap.V4.RuleBookCalls
import Blanc.Chain.CodeKeeps
import Blanc.CL.Model.OpsWF

/-!
# PoolManager `initialize(PoolKey,uint160)` spine walk (`0x6276cbbe`)

Lifts the certified bytecode execution of `PoolManager.initialize` (`cert.prog[223]`, `0x0f96`)
in the hashed-prefix CPS kit (`SpineSegH` / `SpineHist`):

* Dispatches `0x6276cbbe`, validates `callvalue = 0`, `calldatasize ≥ 0xc4`, decodes `PoolKey`
  (`c133`), validates `sqrtPriceX96 < 2^160`, checks `noDelegateCall` (`c135`), validates
  `tickSpacing ∈ [1, 32767]`, `currency0 < currency1`, hook permissions (`c144`), and LP fee
  (`c145` / `c172`).
* Optionally invokes `beforeInitialize` (`c146` -> `c138` -> `c139`) with zero value and
  `beforeInitialize` selector before hashing `[key.idPre, poolPre key]`.
* In `c12` (`t_10c4_c12`): hashes `[key.idPre, poolPre key]`, checks `sqrtPrice = 0` at `sload`,
  computes `getTickAtSqrtPrice` (`c158`), writes the initialized `slot0` (`SSTORE` at `poolBase key`),
  emits `Initialize` (`LOG4`), optionally invokes `afterInitialize` (`c159` -> `c138` -> `c139`)
  with zero value and `afterInitialize` selector, and returns `tick` (`RETURN`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain Blanc.V4 Blanc.CL

/-! ### Selectors and world-preservation mask -/

/-- `initialize(PoolKey,uint160)` ABI selector. -/
def selInitialize : Nat :=
  Chain.selector ("initialize(" ++ V4.keySig ++ ",uint160)")

theorem selInitialize_eq : selInitialize = 0x6276cbbe := by
  decide +kernel

theorem selBeforeInit_eq : V4.HookCallback.beforeInitialize.selector = 0xdc98354e := by
  decide +kernel

theorem selAfterInit_eq : V4.HookCallback.afterInitialize.selector = 0x6fe7e6eb := by
  decide +kernel

/-- Entries closed under calls and jumps that make no storage or transient writes and emit no
hashes or external calls. -/
def initNoWorldWriteEntries : List Nat :=
  [13, 14, 47, 48, 49, 50, 51, 52, 62,
   63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82,
   83, 144, 145, 158, 164, 172, 176, 195]

def initNoWorldWriteMask : List Bool :=
  maskOfList cert.prog.length initNoWorldWriteEntries

theorem initNoWorldWrite_ok : entriesNoWorldWrite cert.prog initNoWorldWriteMask = true := by
  decide +kernel

/-- Entries reached quietly by `initialize` (including `c158` pure arithmetic and guard/hook
helpers). -/
def initQuietEntries : List Nat :=
  [47, 48, 49, 50, 51, 52, 62,
   63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82,
   83, 144, 145, 158, 164, 172, 176, 195]

def initQuietMask : List Bool :=
  maskOfList cert.prog.length initQuietEntries

theorem initQuiet_ok : entriesQuietH cert.prog initQuietMask = true := by
  decide +kernel

/-! ### Packed `slot0` initialization relation -/

/-- The `SSTORE` value written by `c12` initializes `Blanc.CL.Model.initPool` with `protocolFee = 0`
and matching `sqrtPrice`, `tick`, and `lpFee` bit slices. -/
def Slot0Initialized (keyFee : Nat) (tickSpacing : Int) (new : U256) : Prop :=
  let sqrtP := bits new.toNat 0 160
  let tk := Blanc.CL.wrapI 24 (bits new.toNat 160 24)
  let pf := bits new.toNat 184 24
  let lp := bits new.toNat 208 24
  ∃ pool : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW,
    Blanc.CL.Model.initPool keyFee tickSpacing sqrtP = some pool ∧
      pool.sqrtPrice = sqrtP ∧ pool.tick = tk ∧ pool.protocolFee = pf ∧
      pf = 0 ∧ pool.lpFee = lp

private theorem mask24_testBit_lt {j : Nat} (hj : j < 24) :
    (2 ^ 24 - 1 : Nat).testBit j = true := by
  revert j hj; decide

private theorem mask24_testBit_ge {j : Nat} (hj : 24 ≤ j) (hj2 : j < 96) :
    (2 ^ 24 - 1 : Nat).testBit j = false := by
  revert j hj hj2; decide

private theorem bits_packed_slot0 {sqrtP tk lpFee : U256}
    (hs : sqrtP.toNat < 2 ^ 160) (hlp : lpFee.toNat < 2 ^ 24) :
    let packed :=
      U256.or (U256.or sqrtP (U256.and (tk <<< 160) (Nat.toU256 (2 ^ 24 - 1) <<< 160)))
        (lpFee <<< 208)
    bits packed.toNat 0 160 = sqrtP.toNat ∧
      bits packed.toNat 160 24 = tk.toNat % 2 ^ 24 ∧
      bits packed.toNat 184 24 = 0 ∧
      bits packed.toNat 208 24 = lpFee.toNat := by
  intro packed
  have htest : ∀ i < 256, packed.toNat.testBit i =
      if i < 160 then sqrtP.toNat.testBit i
      else if i < 184 then tk.toNat.testBit (i - 160)
      else if i < 208 then false
      else if i < 232 then lpFee.toNat.testBit (i - 208)
      else false := by
    intro i hi
    unfold packed
    rw [U256.toNat_or, U256.toNat_or, U256.toNat_and, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_and, U256.toNat_shiftLeft, U256.toNat_shiftLeft, U256.toNat_shiftLeft,
      Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
      Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
      Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
      U256.toNat_toU256_of_lt (by decide)]
    by_cases h160 : i < 160
    · rw [ite_eq_left h160, decide_eq_false (by omega), decide_eq_false (by omega)]
      simp only [Bool.false_and, Bool.and_false, Bool.or_false]
    · have hge160 : 160 ≤ i := by omega
      have hs_false : sqrtP.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) hge160))
      rw [ite_eq_right h160, hs_false, Bool.false_or, decide_eq_true hge160, Bool.true_and]
      by_cases h184 : i < 184
      · rw [ite_eq_left h184, mask24_testBit_lt (by omega), Bool.and_true,
          decide_eq_false (by omega), Bool.false_and, Bool.or_false]
        exact Bool.and_true _
      · have hge184 : 184 ≤ i := by omega
        rw [ite_eq_right h184, mask24_testBit_ge (by omega) (by omega), Bool.and_false,
          Bool.and_false, Bool.false_or]
        by_cases h208 : i < 208
        · rw [ite_eq_left h208, decide_eq_false (by omega), Bool.false_and]
        · have hge208 : 208 ≤ i := by omega
          rw [ite_eq_right h208, decide_eq_true hge208, Bool.true_and]
          by_cases h232 : i < 232
          · rw [ite_eq_left h232]
          · rw [ite_eq_right h232]
            exact Nat.testBit_lt_two_pow
              (Nat.lt_of_lt_of_le hlp (Nat.pow_le_pow_right (by decide) (by omega)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold bits
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.pow_zero, Nat.div_one, Nat.testBit_mod_two_pow]
    by_cases hk : k < 160
    · rw [decide_eq_true hk, Bool.true_and, htest k (by omega), ite_eq_left hk]
    · rw [decide_eq_false hk, Bool.false_and]
      exact (Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hs (Nat.pow_le_pow_right (by decide) (by omega)))).symm
  · unfold bits
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    by_cases hk : k < 24
    · have hi : 160 + k < 256 := by omega
      rw [decide_eq_true hk, Bool.true_and, ← Nat.shiftRight_eq_div_pow,
        Nat.testBit_shiftRight, htest (160 + k) hi,
        ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
      exact (Bool.true_and _).symm
    · rw [decide_eq_false hk, Bool.false_and]
      exact (Bool.false_and _).symm
  · unfold bits
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hk : k < 24
    · have hi : 184 + k < 256 := by omega
      rw [decide_eq_true hk, Bool.true_and, ← Nat.shiftRight_eq_div_pow,
        Nat.testBit_shiftRight, htest (184 + k) hi,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
    · rw [decide_eq_false hk, Bool.false_and]
  · unfold bits
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_mod_two_pow]
    by_cases hk : k < 24
    · have hi : 208 + k < 256 := by omega
      rw [decide_eq_true hk, Bool.true_and, ← Nat.shiftRight_eq_div_pow,
        Nat.testBit_shiftRight, htest (208 + k) hi,
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_left (by omega), Nat.add_sub_cancel_left]
    · rw [decide_eq_false hk, Bool.false_and]
      exact (Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le hlp (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem slot0Initialized_of_packed {keyFee : Nat} {spacing : Int}
    {sqrtP tk lpFee : U256}
    (hsp : 1 ≤ spacing ∧ spacing ≤ 32767)
    (hfee : (keyFee = 0x800000 ∧ lpFee = 0) ∨
      (keyFee ≠ 0x800000 ∧ keyFee ≤ LPFeeLibrary.maxLPFee ∧ lpFee.toNat = keyFee))
    (hsqrt : sqrtP.toNat < 2 ^ 160)
    (htick : Blanc.CL.TickMath.getTickAtSqrtPrice sqrtP.toNat = some ((tk.toInt).bmod (2 ^ 24))) :
    Slot0Initialized keyFee spacing
      (U256.or (U256.or sqrtP (U256.and (tk <<< 160) (Nat.toU256 (2 ^ 24 - 1) <<< 160)))
        (lpFee <<< 208)) := by
  have hlp24 : lpFee.toNat < 2 ^ 24 := by
    rcases hfee with ⟨_, rfl⟩ | ⟨_, hmax, hlp⟩
    · decide
    · unfold LPFeeLibrary.maxLPFee at hmax; omega
  obtain ⟨h0, h1, h2, h3⟩ := bits_packed_slot0 hsqrt hlp24
  have htick_eq : Blanc.CL.wrapI 24 ((tk.toNat % 2 ^ 24 : Nat) : Int) = (tk.toInt).bmod (2 ^ 24) := by
    unfold Blanc.CL.wrapI Int.bmod
    have hmod_lt : tk.toNat % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by decide)
    have hmod_int : tk.toInt % ((2 ^ 24 : Nat) : Int) = ((tk.toNat % 2 ^ 24 : Nat) : Int) := by
      rw [show ((2 ^ 24 : Nat) : Int) = 2 ^ 24 by decide]
      unfold U256.toInt
      by_cases hlt : tk.toNat < 2 ^ 255
      · rw [ite_eq_left hlt]
        exact_mod_cast (by omega : (tk.toNat : Int) % 2 ^ 24 = (tk.toNat % 2 ^ 24 : Nat))
      · rw [ite_eq_right hlt]
        have hsub : ((tk.toNat : Int) - 2 ^ 256) % 2 ^ 24 = (tk.toNat : Int) % 2 ^ 24 := by
          omega
        rw [hsub]
        exact_mod_cast (by omega : (tk.toNat : Int) % 2 ^ 24 = (tk.toNat % 2 ^ 24 : Nat))
    dsimp only
    rw [hmod_int, show ((2 ^ 24 : Nat) : Int) = 2 ^ 24 by decide]
    by_cases hc : ((tk.toNat % 2 ^ 24 : Nat) : Int) < 2 ^ (24 - 1)
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      omega
  have hlp_opt :
      (if LPFeeLibrary.isDynamicFee keyFee then some 0
       else if keyFee ≤ LPFeeLibrary.maxLPFee then some keyFee else none) = some lpFee.toNat := by
    unfold LPFeeLibrary.isDynamicFee
    rcases hfee with ⟨hk, rfl⟩ | ⟨hk, hmax, hlp⟩
    · rw [hk]; simp only [beq_self_eq_true, ↓reduceIte, U256.toNat_zero]
    · have hne : (keyFee == 0x800000) = false := beq_false_of_ne hk
      rw [ite_eq_right (by rw [hne]; exact Bool.false_ne_true), ite_eq_left hmax, hlp]
  let pool : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW :=
    { sqrtPrice := sqrtP.toNat
      tick := (tk.toInt).bmod (2 ^ 24)
      protocolFee := 0
      lpFee := lpFee.toNat
      tickSpacing := spacing
      liquidity := 0
      global0 := 0
      global1 := 0
      ticks := fun _ => default
      live := ∅
      pos := fun _ => default }
  refine ⟨pool, ?_, ?_, ?_, ?_, h2, ?_⟩
  · unfold Blanc.CL.Model.initPool
    rw [ite_eq_right (by omega), hlp_opt, h0, htick]
  · exact h0.symm
  · rw [h1, htick_eq]
  · exact h2.symm
  · exact h3.symm

/-! ### Observer and spine helpers -/

/-- Node observer for `initialize(PoolKey,uint160)`. -/
def initializeOb (key : V4.PoolKey) : NodeOb where
  sstore H w :=
    H = [key.idPre, poolPre key] ∧
      SStoreKey w = Nat.toU256 (poolBase key) ∧
      sqrtPrice w.start.state.world key = 0 ∧
      Slot0Initialized key.fee.toNat key.tickSpacing.val (SStoreVal w)
  tstore _ _ := False
  call H w :=
    (H = [] ∧ ∃ sp, nodeSpawn w = some sp ∧ sp.child.message.context.value = 0 ∧
      calldataSelector sp.child.message.context.calldata =
        V4.HookCallback.beforeInitialize.selector) ∨
    (H = [key.idPre, poolPre key] ∧ ∃ sp, nodeSpawn w = some sp ∧
      sp.child.message.context.value = 0 ∧
      calldataSelector sp.child.message.context.calldata =
        V4.HookCallback.afterInitialize.selector)
  finish H _ := H = [key.idPre, poolPre key]

section Helpers

private theorem byteEq_of_eq' {m₁ m₂ m₃ : Memory} (h : m₁ = m₂) (h' : m₂.ByteEq m₃) :
    m₁.ByteEq m₃ := fun j => (congrArg (fun m => m.byteAt j) h).trans (h' j)

private theorem cpsH_last_return {c : Cert} {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    (hs : SFunc.RunSpine c nd (.last .return_) endN) (ho : O.finish H nd) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | last hop _ hpn _ =>
    refine ⟨[], fun _ => ?_, fun _ hm => by cases hm⟩
    unfold SpineHist
    rw [spine_of_parentNext_none hpn]
    have hc : nd.start.context.code.getOp nd.start.pc = some (.halt .return_) := hop
    refine ⟨⟨fun hs => ?_, fun ht => ?_, fun hcl => ?_, fun _ => ho⟩, trivial⟩
    · rw [hs.1] at hc; cases hc
    · rw [show nd.start.context.code.getOp nd.start.pc = _ from ht] at hc; cases hc
    · obtain ⟨x, hx⟩ := isCallNode_getOp hcl; rw [hx] at hc; cases hc

private theorem cpsH_sload_w {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {skey : U256} {rest : List U256} {w0 : World}
    (hs : SFunc.RunSpine c nd (.next (.plain .sload) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = skey :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = (w0.state.get ctx.recipient).storage.get skey :: rest →
      nx.start.state.memory.ByteEq mem → nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_sload hst hrun
    have hc' := (parentNext_context hpn).trans hctx
    rw [hctx, hw] at hst'
    have hq : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl
    exact SpineSegH.step_quiet hq hpn
      (k _ hs' hc' hst' (byteEq_of_eq' hmem' hmem) (hw'.trans hw))

private theorem cpsH_sstore_node {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {key val : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain .sstore) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = key :: val :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (ho : O.sstore H nd)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → SpineSegH O Q H nx endN) :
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

private theorem cpsH_log4 {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {mem : Memory} {off sz t0 t1 t2 t3 : U256} {rest : List U256}
    (hs : SFunc.RunSpine c nd (.next (.plain (.log 4)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: sz :: t0 :: t1 :: t2 :: t3 :: rest)
    (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    have hst4 : nd.start.state.stack = off :: sz :: [t0, t1, t2, t3] ++ rest := by
      rw [hst]; rfl
    obtain ⟨hst', hmem', _⟩ := step_log hst4 rfl hrun
    have hc' := (parentNext_context hpn).trans hctx
    have hq : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl
    exact SpineSegH.step_quiet hq hpn (k _ hs' hc' hst' (hmem'.trans hmem))

/-! ### Internal callee specs (`c144`, `c145`, `c139`, `c12`) -/

private theorem c144_spec {nd mid : Frame.Run.Node}
    {ctx : CallContext} {hooks fee retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_39b7_c144 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = hooks :: fee :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem) :
    (∃ rv : U256, mid.start.state.stack = rv :: rest) ∧
      mid.start.state.memory.ByteEq mem := by
  let Ob : NodeOb := NodeOb.mk (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
  let P : List Bytes → Frame.Run.Node → Prop :=
    fun _ mid' => (∃ rv : U256, mid'.start.state.stack = rv :: rest) ∧
      mid'.start.state.memory.ByteEq mem
  have h50 : ∀ nx : Frame.Run.Node, ∀ (b hooks' fee' : U256),
      SFunc.RunSpine cert nx t_39f1_c50 (some mid) → nx.start.context = ctx →
      nx.start.state.stack = b :: hooks' :: fee' :: retAddr :: rest →
      nx.start.state.memory.ByteEq mem →
      SpineSegH Ob P [] nx (some mid) := by
    intro nx b hooks' fee' hs hc hst hm
    dsimp only [t_39f1_c50] at hs
    step_h_all
    apply cpsH_branchTo hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_39f6_c50] at hs
      step_h_all
      apply cpsH_branch hs hc hst hm
      · intro nx _ hs hc hst hm
        dsimp only [t_3a11_c50] at hs
        step_h_all
        apply cpsH_ret hs hst hm
        intro mid' _ _ hst' hm'
        exact ⟨⟨_, hst'⟩, hm'⟩
      · intro nx _ hs hc hst hm
        dsimp only [t_3a1f_c50] at hs
        step_h_all
        apply cpsH_branch hs hc hst hm
        · intro nx _ hs hc hst hm
          dsimp only [t_3a2d_c50] at hs
          step_h_all
          apply cpsH_ret hs hst hm
          intro mid' _ _ hst' hm'
          exact ⟨⟨_, hst'⟩, hm'⟩
        · intro nx _ hs hc hst hm
          dsimp only [t_3a30_c50] at hs
          step_h_all
          apply cpsH_ret hs hst hm
          intro mid' _ _ hst' hm'
          exact ⟨⟨_, hst'⟩, hm'⟩
    · intro nx g _ hg hs hc hst hm
      rw [show cert.prog[51]? = some t_3a3f_c51 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      dsimp only [t_3a3f_c51] at hs
      step_h_all
      apply cpsH_ret hs hst hm
      intro mid' _ _ hst' hm'
      exact ⟨⟨_, hst'⟩, hm'⟩
  have h49 : ∀ nx : Frame.Run.Node, ∀ (b hooks' fee' : U256),
      SFunc.RunSpine cert nx t_39e1_c49 (some mid) → nx.start.context = ctx →
      nx.start.state.stack = b :: hooks' :: fee' :: retAddr :: rest →
      nx.start.state.memory.ByteEq mem →
      SpineSegH Ob P [] nx (some mid) := by
    intro nx b hooks' fee' hs hc hst hm
    dsimp only [t_39e1_c49] at hs
    step_h_all
    apply cpsH_branchTo hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_39e6_c49] at hs
      step_h_all
      apply cpsH_branch hs hc hst hm
      · intro nx _ hs hc hst hm
        exact h50 nx _ _ _ hs hc hst hm
      · intro nx _ hs hc hst hm
        dsimp only [t_3a45_c49] at hs
        step_h_all
        apply cpsH_jump hs hc hst hm
        intro nx g hg hs hc hst hm
        rw [show cert.prog[50]? = some t_39f1_c50 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact h50 nx _ _ _ hs hc hst hm
    · intro nx g _ hg hs hc hst hm
      rw [show cert.prog[51]? = some t_3a3f_c51 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      dsimp only [t_3a3f_c51] at hs
      step_h_all
      apply cpsH_ret hs hst hm
      intro mid' _ _ hst' hm'
      exact ⟨⟨_, hst'⟩, hm'⟩
  have h48 : ∀ nx : Frame.Run.Node, ∀ (b hooks' fee' : U256),
      SFunc.RunSpine cert nx t_39d1_c48 (some mid) → nx.start.context = ctx →
      nx.start.state.stack = b :: hooks' :: fee' :: retAddr :: rest →
      nx.start.state.memory.ByteEq mem →
      SpineSegH Ob P [] nx (some mid) := by
    intro nx b hooks' fee' hs hc hst hm
    dsimp only [t_39d1_c48] at hs
    step_h_all
    apply cpsH_branchTo hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_39d6_c48] at hs
      step_h_all
      apply cpsH_branch hs hc hst hm
      · intro nx _ hs hc hst hm
        exact h49 nx _ _ _ hs hc hst hm
      · intro nx _ hs hc hst hm
        dsimp only [t_3a51_c48] at hs
        step_h_all
        apply cpsH_jump hs hc hst hm
        intro nx g hg hs hc hst hm
        rw [show cert.prog[49]? = some t_39e1_c49 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact h49 nx _ _ _ hs hc hst hm
    · intro nx g _ hg hs hc hst hm
      rw [show cert.prog[51]? = some t_3a3f_c51 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      dsimp only [t_3a3f_c51] at hs
      step_h_all
      apply cpsH_ret hs hst hm
      intro mid' _ _ hst' hm'
      exact ⟨⟨_, hst'⟩, hm'⟩
  have h47 : ∀ nx : Frame.Run.Node, ∀ (b hooks' fee' : U256),
      SFunc.RunSpine cert nx t_39c2_c47 (some mid) → nx.start.context = ctx →
      nx.start.state.stack = b :: hooks' :: fee' :: retAddr :: rest →
      nx.start.state.memory.ByteEq mem →
      SpineSegH Ob P [] nx (some mid) := by
    intro nx b hooks' fee' hs hc hst hm
    dsimp only [t_39c2_c47] at hs
    step_h_all
    apply cpsH_branchTo hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_39c7_c47] at hs
      step_h_all
      apply cpsH_branch hs hc hst hm
      · intro nx _ hs hc hst hm
        exact h48 nx _ _ _ hs hc hst hm
      · intro nx _ hs hc hst hm
        dsimp only [t_3a5d_c47] at hs
        step_h_all
        apply cpsH_jump hs hc hst hm
        intro nx g hg hs hc hst hm
        rw [show cert.prog[48]? = some t_39d1_c48 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact h48 nx _ _ _ hs hc hst hm
    · intro nx g _ hg hs hc hst hm
      rw [show cert.prog[51]? = some t_3a3f_c51 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      dsimp only [t_3a3f_c51] at hs
      step_h_all
      apply cpsH_ret hs hst hm
      intro mid' _ _ hst' hm'
      exact ⟨⟨_, hst'⟩, hm'⟩
  have hseg : SpineSegH Ob P [] nd (some mid) := by
    dsimp only [t_39b7_c144] at hs
    step_h_all
    apply cpsH_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      exact h47 nx _ _ _ hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_3a69_c144] at hs
      step_h_all
      apply cpsH_jump hs hc hst hm
      intro nx g hg hs hc hst hm
      rw [show cert.prog[47]? = some t_39c2_c47 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact h47 nx _ _ _ hs hc hst hm
  exact hseg.choose_spec.2 mid rfl

private theorem c172_ret_spec {nd mid : Frame.Run.Node}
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
      intro mid' _ _ hst' hm'
      refine ⟨?_, hst', hm'⟩
      change U256.gtCheck (U256.and (Bytes.toU256 [0xff, 0xff, 0xff]) fee)
        (Bytes.toU256 [0x0f, 0x42, 0x40]) = 0 at hgt
      have hmask : Bytes.toU256 [0xff, 0xff, 0xff] = Nat.toU256 0xffffff := by decide
      have hmax : Bytes.toU256 [0x0f, 0x42, 0x40] = Nat.toU256 LPFeeLibrary.maxLPFee := by
        unfold LPFeeLibrary.maxLPFee; decide
      rw [hmask, hmax] at hgt
      have hnot : (Nat.toU256 0xffffff &&& fee).toNat ≤ LPFeeLibrary.maxLPFee := by
        by_contra hgt'
        have hlt : LPFeeLibrary.maxLPFee < (Nat.toU256 0xffffff &&& fee).toNat := Nat.lt_of_not_le hgt'
        rw [show LPFeeLibrary.maxLPFee = (Nat.toU256 LPFeeLibrary.maxLPFee).toNat by
          unfold LPFeeLibrary.maxLPFee; decide] at hlt
        exact U256.gtCheck_ne_zero_of_toNat_lt hlt hgt
      rw [show fee &&& Nat.toU256 0xffffff = U256.and (Nat.toU256 0xffffff) fee from by
        change U256.and fee (Nat.toU256 0xffffff) = _
        apply U256.toNat_inj
        rw [U256.toNat_and, U256.toNat_and, Nat.and_comm]]
      exact hnot
    · intro nx _ hs _ _ _
      dsimp only [t_36a0_c172] at hs
      cases hs with
      | dest _ _ _ hs1 => cases hs1 with
      | next _ _ _ _ hs2 => cases hs2 with
      | next _ _ _ _ hs3 => cases hs3 with
      | next _ _ _ _ hs4 => cases hs4 with
      | next _ _ _ _ hs5 => cases hs5 with
      | next _ _ _ _ hs6 => cases hs6 with
      | next _ _ _ _ hs7 => cases hs7 with
      | next _ _ _ _ hs8 => cases hs8
  exact hseg.choose_spec.2 mid rfl

private theorem c145_spec {nd mid : Frame.Run.Node}
    {ctx : CallContext} {fee retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_3a75_c145 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = fee :: retAddr :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hfee24 : fee &&& Nat.toU256 0xffffff = fee) :
    let fee24 := fee &&& Nat.toU256 0xffffff
    ∃ lpFee : U256, mid.start.state.stack = lpFee :: rest ∧ mid.start.state.memory.ByteEq mem ∧
      ((fee24.toNat = 0x800000 ∧ lpFee = 0) ∨
        (fee24.toNat ≠ 0x800000 ∧ fee24.toNat ≤ LPFeeLibrary.maxLPFee ∧ lpFee = fee24)) := by
  let Ob : NodeOb := NodeOb.mk (fun _ _ => True) (fun _ _ => True) (fun _ _ => True) (fun _ _ => True)
  let P : List Bytes → Frame.Run.Node → Prop :=
    fun _ mid' =>
      let fee24 := fee &&& Nat.toU256 0xffffff
      ∃ lpFee : U256, mid'.start.state.stack = lpFee :: rest ∧ mid'.start.state.memory.ByteEq mem ∧
        ((fee24.toNat = 0x800000 ∧ lpFee = 0) ∨
          (fee24.toNat ≠ 0x800000 ∧ fee24.toNat ≤ LPFeeLibrary.maxLPFee ∧ lpFee = fee24))
  have hseg : SpineSegH Ob P [] nd (some mid) := by
    dsimp only [t_3a75_c145] at hs
    step_h_all
    apply cpsH_branchTo hs hc hst hm
    · intro nx heq0 hs hc hst hm
      have hne : (fee &&& Nat.toU256 0xffffff).toNat ≠ 0x800000 := by
        change U256.eqCheck (U256.and fee (Bytes.toU256 [0xff, 0xff, 0xff]))
          (Bytes.toU256 [0x80, 0x00, 0x00]) = 0 at heq0
        intro h8
        have hEq : U256.and fee (Bytes.toU256 [0xff, 0xff, 0xff]) = Bytes.toU256 [0x80, 0x00, 0x00] := by
          apply U256.toNat_inj
          rw [show Bytes.toU256 [0x80, 0x00, 0x00] = Nat.toU256 0x800000 from by decide,
            U256.toNat_toU256_of_lt (by decide),
            show Bytes.toU256 [0xff, 0xff, 0xff] = Nat.toU256 0xffffff from by decide]
          exact h8
        rw [hEq, show (Bytes.toU256 [0x80, 0x00, 0x00]).eqCheck (Bytes.toU256 [0x80, 0x00, 0x00]) = 1
          from by decide] at heq0
        cases heq0
      dsimp only [t_3a85_c145] at hs
      step_h_all
      refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
        (fun nx g mid' hg hs hc hst hm => by
          rw [show cert.prog[172]? = some t_368e_c172 from rfl] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          exact c172_ret_spec hs hc hst hm)
        fun nx mid' _ _ _ _ _ _ hmctx hq hs => ?_
      obtain ⟨hmax, hst, hm⟩ := hq
      have hc := hmctx
      dsimp only [t_364f_c145] at hs
      step_h_all
      apply cpsH_ret hs hst hm
      intro mid'' _ _ hst' hm'
      dsimp only [List.set, Fin.val_zero] at hst'
      exact ⟨fee &&& Nat.toU256 0xffffff, by rw [hst', hfee24], hm', Or.inr ⟨hne, hmax, rfl⟩⟩
    · intro nx g hne0 hg hs hc hst hm
      have heq8 : (fee &&& Nat.toU256 0xffffff).toNat = 0x800000 := by
        change U256.eqCheck (U256.and fee (Bytes.toU256 [0xff, 0xff, 0xff]))
          (Bytes.toU256 [0x80, 0x00, 0x00]) ≠ 0 at hne0
        have he := U256.eqCheck_ne_zero_iff.mp hne0
        have h := congrArg U256.toNat he
        rw [show Bytes.toU256 [0x80, 0x00, 0x00] = Nat.toU256 0x800000 from by decide,
          U256.toNat_toU256_of_lt (by decide),
          show Bytes.toU256 [0xff, 0xff, 0xff] = Nat.toU256 0xffffff from by decide] at h
        exact h
      rw [show cert.prog[52]? = some t_3a8d_c52 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      dsimp only [t_3a8d_c52] at hs
      step_h_all
      apply cpsH_ret hs hst hm
      intro mid'' _ _ hst' hm'
      exact ⟨0, hst', hm', Or.inl ⟨heq8, rfl⟩⟩
  exact hseg.choose_spec.2 mid rfl

private theorem cpsH_gas {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {st : List U256} {mem : Memory}
    (hs : SFunc.RunSpine c nd (.next (.plain .gas) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx (g : U256), SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = g :: st → nx.start.state.memory.ByteEq mem →
      SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', _⟩ := step_gas hrun
    have hq : OpQuietH (nd.start.context.code.getOp nd.start.pc) = true := by
      rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl
    exact SpineSegH.step_quiet hq hpn
      (k _ _ hs' ((parentNext_context hpn).trans hctx) (hst ▸ hst') (byteEq_of_eq' hmem' hmem))

private theorem c139_fmp_lt_2_161 {nd mid : Frame.Run.Node} {ctx : CallContext}
    {target dataPtr retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_3f25_c139 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = target :: dataPtr :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hno : ctx.block.rules.stateGas = none)
    (hsz_hi : (mem.wordAt dataPtr.toNat).toNat < 2 ^ 160)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat)
    (hfmp_lt65 : (mem.wordAt 0x40).toNat < 2 ^ 65) :
    (mid.start.state.memory.wordAt 0x40).toNat < 2 ^ 161 := by
  have hret_mask : entriesNoMemWriteOnRet cert.prog (maskOfList cert.prog.length [62]) = true := by
    decide +kernel
  have hseg : SpineSeg (fun _ => True)
      (fun mid' => (mid'.start.state.memory.wordAt 0x40).toNat < 2 ^ 161) nd (some mid) := by
    dsimp only [t_3f25_c139] at hs
    step_cps_all
    apply cps_gas hs hc hst hm
    intro nx _ hs hc hst hm
    apply cps_call hs hc hst hm hno hsz_hi
    intro nx flag hs hc hst _ hmem_call hrd_lt
    have hm : nx.start.state.memory.ByteEq mem := fun j => hmem_call j (Nat.zero_le _)
    apply cps_unary_rd (hne := by decide) (op := .iszero) (fn := fun x => x.eqCheck 0) rfl hs hc hst hm
    intro nx hs hc hst hm hrd1
    apply cps_push_rd hs hc hst hm
    intro nx hs hc hst hm hrd2
    apply cps_branch_rd hs hc hst hm
    swap
    · intro nx _ hs hc hst hm _
      dsimp only [t_3fc3_c139] at hs
      step_cps_all
      apply cps_branch hs hc hst hm
      · intro nx _ hs _ _ _
        dsimp only [t_3ff3_c139] at hs
        exact spineSeg_noSStore_alwaysHalts (by decide) rfl hs
      · intro nx _ hs hc hst hm
        dsimp only [t_40d7_c139] at hs
        step_cps_all
        apply cps_jump hs hc hst hm
        intro nx g hg hs _ _ _
        rw [show cert.prog[195]? = some t_3ff3_c195 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact spineSeg_noSStore_alwaysHalts (by decide) rfl hs
    intro nx _ hs hc hst hm hrd3
    have hrd_lt3 : nx.start.state.machine.returnData.length < 2 ^ 160 := by
      rw [hrd3, hrd2, hrd1]; exact hrd_lt
    dsimp only [t_3f3d_c139] at hs
    apply cps_pop_rd hs hc hst hm; intro nx hs hc hst hm hrd5
    apply cps_pop_rd hs hc hst hm; intro nx hs hc hst hm hrd6
    apply cps_push_rd hs hc hst hm; intro nx hs hc hst hm hrd7
    apply cps_mload_rd hs hc hst hm; intro nx hs hc hst hm hrd8
    apply cps_swap_rd hs hc hst rfl hm; intro nx hs hc hst hm hrd9
    apply cps_push_rd hs hc hst hm; intro nx hs hc hst hm hrd10
    apply cps_push_rd hs hc hst hm; intro nx hs hc hst hm hrd11
    apply cps_returndatasize hs hc hst hm; intro nx_rd hs hc hst hm hrd12
    have hrd_lt_s : nx_rd.start.state.machine.returnData.length < 2 ^ 160 := by
      rw [hrd12, hrd11, hrd10, hrd9, hrd8, hrd7, hrd6, hrd5]; exact hrd_lt3
    step_cps_all
    apply cps_returndatasize hs hc hst hm; intro nx hs hc hst hm _
    step_cps_all
    apply cps_returndatasize hs hc hst hm; intro nx hs hc hst hm _
    step_cps_all
    apply cps_returndatacopy hs hc hst hm; intro nx hs hc hst hm _
    have h40_lt : ((mem.wordAt 0x40 +
        (((nx_rd.start.state.machine.returnData.length.toU256 + Bytes.toU256 [0x3f]) &&&
          Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]))) : U256).toNat < 2 ^ 161 := by
      have h3f_add : (nx_rd.start.state.machine.returnData.length.toU256 + Bytes.toU256 [0x3f]).toNat =
          nx_rd.start.state.machine.returnData.length + 0x3f := by
        rw [show Bytes.toU256 [0x3f] = Nat.toU256 0x3f by decide,
          U256.toNat_add, U256.toNat_toU256_of_lt (by omega),
          U256.toNat_toU256_of_lt (by decide), Nat.lowBits_eq_of_lt (by omega)]
      have hand_le : ((nx_rd.start.state.machine.returnData.length.toU256 + Bytes.toU256 [0x3f]) &&&
          Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]).toNat ≤
          nx_rd.start.state.machine.returnData.length + 0x3f := by
        change (U256.and _ _).toNat ≤ _
        rw [U256.toNat_and, h3f_add]
        exact Nat.and_le_left
      rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
      omega
    have h40_nx : (nx.start.state.memory.wordAt 0x40).toNat < 2 ^ 161 := by
      let w40 := mem.wordAt 0x40 +
        (((nx_rd.start.state.machine.returnData.length.toU256 + Bytes.toU256 [0x3f]) &&&
          Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]))
      have hm40 : nx.start.state.memory.wordAt 0x40 = w40 := by
        have hlen40 : (Bytes.toU256 [0x40]).toNat = 0x40 := by decide
        have hfmp20 : (mem.wordAt 0x40 + Bytes.toU256 [0x20]).toNat = (mem.wordAt 0x40).toNat + 0x20 := by
          rw [show Bytes.toU256 [0x20] = Nat.toU256 0x20 by decide,
            U256.toNat_add, U256.toNat_toU256_of_lt (by decide), Nat.lowBits_eq_of_lt (by omega)]
        rw [hlen40] at hm
        have hag0 : Memory.AgreeOn 0x40 0x60 nx.start.state.memory (mem.write 0x40 w40.toBytes) := by
          intro j hj1 hj2
          rw [hm j, Memory.byteAt_write_of_lt (by omega), Memory.byteAt_write_of_lt (by omega),
            ← hrd12]
          rfl
        rw [Memory.wordAt_eq_of_agreeOn_off hag0 (le_refl _) (by decide)]
        exact Memory.wordAt_write_self mem 0x40 w40
      rw [hm40]
      exact h40_lt
    have htail_mem : mid.start.state.memory.ByteEq nx.start.state.memory := by
      have hs_tail : SFunc.RunSpine cert nx
          (.next (.push [0x20] (by decide)) (.next (.plain (.dup 4)) (.next (.plain .mload)
            (.next (.plain .lt) (.next (.plain (.swap 1)) (.next (.plain (.dup 2))
            (.next (.plain .iszero) (.next (.push [0x3f, 0x8f] (by decide))
            (.branch t_3f87_c62 t_3f8f_c139))))))))) (some mid) := hs
      exact hs_tail.noMemWriteOnRet_of_tree hret_mask (by decide +kernel)
    have hns : SpineSeg (fun _ => True) (fun _ => True) nx (some mid) :=
      ⟨fun h => hs.noSStore_of_tree entriesNoSStore_ok (by decide +kernel) h,
        fun _ _ => trivial⟩
    refine ⟨hns.1, fun mid' hm' => ?_⟩
    cases hm'
    rw [Memory.wordAt_eq_of_byteEq htail_mem 0x40]
    exact h40_nx
  exact hseg.2 mid rfl

private theorem c139_hook_at_call {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {target dataPtr retAddr : U256} {rest : List U256} {mem : Memory} {selBytes : Bytes}
    (hs : SFunc.RunSpine cert nd t_3f25_c139 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = target :: dataPtr :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hno : ctx.block.rules.stateGas = none)
    (hsz_lo : 4 ≤ (mem.wordAt dataPtr.toNat).toNat)
    (hp : (mem.read (dataPtr + Bytes.toU256 [0x20]).toNat 4).1 = selBytes)
    (hcall : ∀ nx sp, nodeSpawn nx = some sp →
      sp.child.message.context.value = 0 →
      calldataSelector sp.child.message.context.calldata = (Bytes.toU256 selBytes).toNat →
      O.call H nx)
    (hq : ∀ mid', endN = some mid' → Q H mid') :
    SpineSegH O Q H nd endN := by
  dsimp only [t_3f25_c139] at hs
  step_h_all
  refine cpsH_gas hs hc hst hm fun nx gas hs' hc' hst' hm' => ?_
  cases hs' with
  | next hop hrun hpn hstep hs'' =>
    have hget : nx.start.context.code.getOp nx.start.pc = some (.next (.message .call)) := hop
    have hat : O.At H nx := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hs_st
        have hh := hs_st.1.symm.trans hget
        cases hh
      · intro ht
        have hh := (show nx.start.context.code.getOp nx.start.pc = _ from ht).symm.trans hget
        cases hh
      · intro hcl
        rcases nx with ⟨r, out, run⟩
        have hsp : ∃ sp, nodeSpawn ⟨r, out, run⟩ = some sp := by
          cases run <;> simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?,
            Option.isSome_none, Bool.false_eq_true] at hcl
          all_goals exact ⟨_, rfl⟩
        obtain ⟨sp, hsp⟩ := hsp
        obtain ⟨_, hval, hcd, _⟩ := donate_hook_child hop hst' hm' (by rw [hc']; exact hno) hsp
        exact hcall _ sp hsp hval (by rw [hcd]; exact donate_hook_packet_selector hsz_lo hp)
      · intro hfn
        obtain ⟨l, hl⟩ := isFinishNode_getOp hfn
        have hh := hl.symm.trans hget
        cases hh
    have hnh : nodeHash nx = [] := nodeHash_of_ne (by rw [hget]; intro h; cases h)
    refine SpineSegH.cons hpn hat ?_
    rw [hnh, List.append_nil]
    exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs'' hq

private theorem c139_hook_halt_spineH {nd : Frame.Run.Node}
    {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {target dataPtr retAddr : U256} {rest : List U256} {mem : Memory} {selBytes : Bytes}
    (hs : SFunc.RunSpine cert nd t_3f25_c139 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = target :: dataPtr :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hno : ctx.block.rules.stateGas = none)
    (hsz_lo : 4 ≤ (mem.wordAt dataPtr.toNat).toNat)
    (hp : (mem.read (dataPtr + Bytes.toU256 [0x20]).toNat 4).1 = selBytes)
    (hcall : ∀ nx sp, nodeSpawn nx = some sp →
      sp.child.message.context.value = 0 →
      calldataSelector sp.child.message.context.calldata = (Bytes.toU256 selBytes).toNat →
      O.call H nx) :
    SpineSegH O (fun _ _ => False) H nd none :=
  c139_hook_at_call hs hc hst hm hno hsz_lo hp hcall (fun _ hm => by cases hm)

private theorem c139_hook_spineH {nd mid : Frame.Run.Node}
    {O : NodeOb} {H : List Bytes} {ctx : CallContext}
    {target dataPtr retAddr : U256} {rest : List U256} {mem : Memory} {selBytes : Bytes}
    (hs : SFunc.RunSpine cert nd t_3f25_c139 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = target :: dataPtr :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hno : ctx.block.rules.stateGas = none)
    (hsz_lo : 4 ≤ (mem.wordAt dataPtr.toNat).toNat)
    (hsz_hi : (mem.wordAt dataPtr.toNat).toNat < 2 ^ 160)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat)
    (hfmp_hi : (mem.wordAt 0x40).toNat < 2 ^ 200)
    (hp : (mem.read (dataPtr + Bytes.toU256 [0x20]).toNat 4).1 = selBytes)
    (hcall : ∀ nx sp, nodeSpawn nx = some sp →
      sp.child.message.context.value = 0 →
      calldataSelector sp.child.message.context.calldata = (Bytes.toU256 selBytes).toNat →
      O.call H nx) :
    SpineSegH O
      (fun H' mid' =>
        H' = H ∧
        (∃ rv : U256, mid'.start.state.stack = rv :: rest) ∧
        mid'.start.state.memory.AgreeOn 0x80 0x1c0 mem ∧
        0x1c0 ≤ (mid'.start.state.memory.wordAt 0x40).toNat ∧
        ((mem.wordAt 0x40).toNat < 2 ^ 65 → (mid'.start.state.memory.wordAt 0x40).toNat < 2 ^ 161))
      H nd (some mid) := by
  have h139 := (c139_spec (P := fun _ => True) hs hc hst hm hno hsz_hi hfmp_lo hfmp_hi).2 mid rfl
  obtain ⟨⟨rv, hrv⟩, hag, h40⟩ := h139
  have hfmp_lt_fn : (mem.wordAt 0x40).toNat < 2 ^ 65 →
      (mid.start.state.memory.wordAt 0x40).toNat < 2 ^ 161 :=
    fun hf65 => c139_fmp_lt_2_161 hs hc hst hm hno hsz_hi hfmp_lo hf65
  exact c139_hook_at_call hs hc hst hm hno hsz_lo hp hcall (fun mid' hm_eq => by
    cases hm_eq
    exact ⟨rfl, ⟨rv, hrv⟩, hag, h40, hfmp_lt_fn⟩)

private theorem cpsH_call139 {nd : Frame.Run.Node} {f : SFunc} {O : NodeOb} {H : List Bytes}
    {ctx : CallContext} {target dataPtr retAddr : U256} {rest : List U256} {mem : Memory}
    {selBytes : Bytes}
    (hs : SFunc.RunSpine cert nd (.callNext 139 f) none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = Bytes.toU256 [0x3f, 0x25] :: target :: dataPtr :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hno : ctx.block.rules.stateGas = none)
    (hsz_lo : 4 ≤ (mem.wordAt dataPtr.toNat).toNat)
    (hsz_hi : (mem.wordAt dataPtr.toNat).toNat < 2 ^ 160)
    (hfmp_lo : 0x1c0 ≤ (mem.wordAt 0x40).toNat)
    (hfmp_hi : (mem.wordAt 0x40).toNat < 2 ^ 200)
    (hp : (mem.read (dataPtr + Bytes.toU256 [0x20]).toNat 4).1 = selBytes)
    (hcall : ∀ nx sp, nodeSpawn nx = some sp →
      sp.child.message.context.value = 0 →
      calldataSelector sp.child.message.context.calldata = (Bytes.toU256 selBytes).toNat →
      O.call H nx)
    (hcont : ∀ mid rv,
      SFunc.RunSpine cert mid f none →
      mid.start.context = ctx →
      mid.start.state.stack = rv :: rest →
      mid.start.state.memory.AgreeOn 0x80 0x1c0 mem →
      0x1c0 ≤ (mid.start.state.memory.wordAt 0x40).toNat →
      ((mem.wordAt 0x40).toNat < 2 ^ 65 → (mid.start.state.memory.wordAt 0x40).toNat < 2 ^ 161) →
      SpineSegH O (fun _ _ => False) H mid none) :
    SpineSegH O (fun _ _ => False) H nd none := by
  cases hs with
  | callHalt d' hg hop hpn pb hs' =>
    rw [show cert.prog[139]? = some t_3f25_c139 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    refine ⟨H, fun _ => spineHist_cons_quiet hpn
      (by rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl) ?_,
      fun _ h => by cases h⟩
    exact (c139_hook_at_call (Q := fun _ _ => False) hs' ((parentNext_context hpn).trans hc)
      (List.cons.inj hpb).2.symm (byteEq_of_eq' (PopBurn.memory_eq pb) hm) hno hsz_lo hp hcall
      (fun _ h => by cases h)).spineHist
  | @callRet _ _ mid _ e _ _ _ d' he hg hop hpn pb hs1 hstk hs2 =>
    have he139 : cert.entries[139]? = some ⟨0x3f25, [.unk, .unk, .ret], 1⟩ := rfl
    rw [he139] at he
    obtain ⟨rfl⟩ := Option.some.inj he
    rw [show cert.prog[139]? = some t_3f25_c139 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    have hc1 := (parentNext_context hpn).trans hc
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hst1 := (List.cons.inj hpb).2.symm
    have hm1 := byteEq_of_eq' (PopBurn.memory_eq pb) hm
    have hseg := c139_hook_spineH hs1 hc1 hst1 hm1 hno hsz_lo hsz_hi hfmp_lo hfmp_hi hp hcall
    obtain ⟨H1, hhist1, hq1⟩ := hseg
    obtain ⟨rfl, ⟨rv, hrv⟩, hag, h40, h65⟩ := hq1 mid rfl
    have hmid_ctx := hs1.end_context.1.trans hc1
    obtain ⟨Hm, hhist2, hq2⟩ := hcont mid rv hs2 hmid_ctx hrv hag h40 h65
    exact ⟨Hm, fun hend => spineHist_cons_quiet hpn
      (by rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl)
      (hhist1 fun mid' hm_eq => by cases hm_eq; exact hhist2 hend), hq2⟩

end Helpers

/-! ### `c12` (`initialize` core) and `c223` (`initialize` entry) -/

private theorem keccak_poolPre_eq_poolBase (key : V4.PoolKey) :
    keccakBytes (V4.poolPre key) = Nat.toU256 (V4.poolBase key) := by
  unfold V4.poolBase hashSlot keccakN
  rw [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _), Jaune.toU256_toNat]; rfl

private theorem poolPre_of_keccak_eq (key : V4.PoolKey) :
    (keccakBytes key.idPre).toBytes ++ (Bytes.toU256 [0x06]).toBytes = V4.poolPre key := by
  unfold V4.poolPre V4.PoolKey.id mapPre wordOf
  rw [show keccakN key.idPre = (keccakBytes key.idPre).toNat from rfl,
    Jaune.toU256_toNat, show Bytes.toU256 [0x06] = Nat.toU256 6 by decide]

private theorem packed_slot0_comm {sqrtP tk lpFee : U256} (hlp : lpFee.toNat < 2 ^ 24) :
    let m160 := Bytes.toU256 [0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
    let m208 := Bytes.toU256 [0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00]
    U256.or (U256.or (U256.and (tk <<< (Bytes.toU256 [0xa0]).toNat) m160) sqrtP)
      (U256.and (lpFee <<< (Bytes.toU256 [0xd0]).toNat) m208) =
    U256.or (U256.or sqrtP (U256.and (tk <<< 160) (Nat.toU256 (2 ^ 24 - 1) <<< 160)))
      (lpFee <<< 208) := by
  intro m160 m208
  have hm160 : m160 = Nat.toU256 (2 ^ 24 - 1) <<< 160 := by decide
  have hm208 : (lpFee <<< (Bytes.toU256 [0xd0]).toNat) &&& m208 = lpFee <<< 208 := by
    apply U256.toNat_inj
    change (U256.and (lpFee <<< (Bytes.toU256 [0xd0]).toNat) m208).toNat = (lpFee <<< 208).toNat
    have hm208' : m208 = Nat.toU256 (2 ^ 24 - 1) <<< 208 := by decide
    rw [show (Bytes.toU256 [0xd0]).toNat = 208 by decide, hm208', U256.toNat_and]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 256
    · rw [Nat.testBit_and, U256.toNat_shiftLeft, U256.toNat_shiftLeft,
        Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
        Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and,
        Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, U256.toNat_toU256_of_lt (by decide)]
      by_cases h208 : 208 ≤ i
      · rw [decide_eq_true h208, Bool.true_and]
        by_cases h232 : i < 232
        · rw [mask24_testBit_lt (by omega)]; exact Bool.and_true _
        · have hfalse : lpFee.toNat.testBit (i - 208) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlp (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [hfalse, Bool.false_and]
      · rw [decide_eq_false h208, Bool.false_and, Bool.false_and]
    · rw [Nat.testBit_and,
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (U256.toNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega))),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (U256.toNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega))),
        Bool.false_and]
  apply U256.toNat_inj
  rw [hm160, show (Bytes.toU256 [0xa0]).toNat = 160 by decide]
  change (U256.or (U256.or (U256.and (tk <<< 160) (Nat.toU256 (2 ^ 24 - 1) <<< 160)) sqrtP)
    ((lpFee <<< (Bytes.toU256 [0xd0]).toNat) &&& m208)).toNat = _
  rw [hm208]
  simp only [U256.toNat_or]
  rw [Nat.or_comm _ sqrtP.toNat]

private theorem cpsH_dest_w {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {st : List U256} {mem : Memory} {w0 : World}
    (hs : SFunc.RunSpine c nd (.dest f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | dest hop hpn hb hs' =>
    exact SpineSegH.step_quiet (by rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hctx) ((Burn.stack_eq hb).trans hst)
        (byteEq_of_eq' (Burn.memory_eq hb) hmem) ((Burn.world_eq hb).trans hw))

private theorem cpsH_push_w {c : Cert} {nd : Frame.Run.Node} {bs : Bytes} {hb : bs.length ≤ 32}
    {f : SFunc} {endN : Option Frame.Run.Node} {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop}
    {H : List Bytes} {ctx : CallContext} {st : List U256} {mem : Memory} {w0 : World}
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
    rw [hst] at hst'
    exact SpineSegH.step_quiet (by rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hctx) hst' (byteEq_of_eq' hmem' hmem) (hw'.trans hw))

private theorem cpsH_dup_w {c : Cert} {nd : Frame.Run.Node} {i : Fin 16} {f : SFunc}
    {endN : Option Frame.Run.Node} {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop}
    {H : List Bytes} {ctx : CallContext} {st : List U256} {v : U256} {mem : Memory} {w0 : World}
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
    rw [hst] at hst'
    exact SpineSegH.step_quiet (by rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hctx) hst' (byteEq_of_eq' hmem' hmem) (hw'.trans hw))

private theorem cpsH_swap_w {c : Cert} {nd : Frame.Run.Node} {i : Fin 16} {f : SFunc}
    {endN : Option Frame.Run.Node} {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop}
    {H : List Bytes} {ctx : CallContext} {x y : U256} {xs : List U256} {mem : Memory} {w0 : World}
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
    exact SpineSegH.step_quiet (by rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl) hpn
      (k _ hs' ((parentNext_context hpn).trans hctx) hst' (byteEq_of_eq' hmem' hmem) (hw'.trans hw))

private theorem cpsH_binary_w {c : Cert} {nd : Frame.Run.Node} {op : PlainOp}
    {fn : U256 → U256 → U256} {cost : Nat} {f : SFunc} {endN : Option Frame.Run.Node}
    {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {ctx : CallContext} {x y : U256} {rest : List U256} {mem : Memory} {w0 : World}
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

private theorem cpsH_binary_shift_w {c : Cert} {nd : Frame.Run.Node} {op : PlainOp}
    {fn : U256 → U256 → U256} {cost : Nat} {f : SFunc} {endN : Option Frame.Run.Node}
    {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes}
    {ctx : CallContext} {x y : U256} {rest : List U256} {mem : Memory} {w0 : World}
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

private theorem cpsH_branch_w {c : Cert} {nd : Frame.Run.Node} {f g : SFunc}
    {endN : Option Frame.Run.Node} {O : NodeOb} {Q : List Bytes → Frame.Run.Node → Prop}
    {H : List Bytes} {ctx : CallContext} {d w : U256} {rest : List U256}
    {mem : Memory} {w0 : World}
    (hs : SFunc.RunSpine c nd (.branch f g) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: w :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (kz : ∀ nx, w = 0 → SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN)
    (knz : ∀ nx, w ≠ 0 → SFunc.RunSpine c nx g endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 → SpineSegH O Q H nx endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | zero d' hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hwz, hst'⟩ := List.cons.inj hwr
    exact SpineSegH.step_quiet (by rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl) hpn
      (kz _ hwz hs' ((parentNext_context hpn).trans hctx)
        hst'.symm (byteEq_of_eq' (PopBurn.memory_eq pb) hmem)
        ((PopBurn.world_eq pb).trans hw))
  | succ d' w' hnz hop hpn pb hs' =>
    have hpb := pb.stack_eq
    rw [hst] at hpb
    obtain ⟨_, hwr⟩ := List.cons.inj hpb
    obtain ⟨hweq, hst'⟩ := List.cons.inj hwr
    exact SpineSegH.step_quiet (by rw [show nd.start.context.code.getOp nd.start.pc = _ from hop]; rfl) hpn
      (knz _ (hweq ▸ hnz) hs' ((parentNext_context hpn).trans hctx)
        hst'.symm (byteEq_of_eq' (PopBurn.memory_eq pb) hmem)
        ((PopBurn.world_eq pb).trans hw))

macro "step_hw_one" hs:ident hc:ident hst:ident hm:ident hw:ident : tactic => `(tactic|
  first
  | (apply cpsH_dest_w $hs $hc $hst $hm $hw; intro nx $hs $hc $hst $hm $hw)
  | (apply cpsH_push_w $hs $hc $hst $hm $hw; intro nx $hs $hc $hst $hm $hw)
  | (apply cpsH_dup_w $hs $hc $hst rfl $hm $hw; intro nx $hs $hc $hst $hm $hw)
  | (apply cpsH_swap_w $hs $hc $hst rfl $hm $hw; intro nx $hs $hc $hst $hm $hw)
  | (apply cpsH_binary_shift_w rfl rfl $hs $hc $hst $hm $hw; intro nx $hs $hc $hst $hm $hw)
  | (apply cpsH_binary_w rfl rfl $hs $hc $hst $hm $hw; intro nx $hs $hc $hst $hm $hw))

macro "step_hw_all" hs:ident hc:ident hst:ident hm:ident hw:ident : tactic => `(tactic|
  repeat step_hw_one $hs $hc $hst $hm $hw)

private theorem cpsH_callNext_w {c : Cert} {nd : Frame.Run.Node} {mask : List Bool} {kIdx : Nat}
    {f : SFunc} {endN : Option Frame.Run.Node} {O : NodeOb}
    {Q : List Bytes → Frame.Run.Node → Prop} {H : List Bytes} {ctx : CallContext}
    {Qk : Frame.Run.Node → Frame.Run.Node → Prop} {d : U256} {rest : List U256}
    {mem : Memory} {w0 : World}
    (hent : entriesQuietH c.prog mask = true) (hmk : mask.getD kIdx false = true)
    (hs : SFunc.RunSpine c nd (.callNext kIdx f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = w0)
    (hcallee : ∀ nx g mid, c.prog[kIdx]? = some g → SFunc.RunSpine c nx g (some mid) →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      Qk nx mid)
    (hcont : ∀ nx mid e, c.entries[kIdx]? = some e →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w0 →
      (∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length) →
      mid.start.context = ctx → Qk nx mid →
      SFunc.RunSpine c mid f endN → SpineSegH O Q H mid endN) :
    SpineSegH O Q H nd endN := by
  cases hs with
  | callHalt d' hg hop hpn pb hs' =>
    refine ⟨H, fun _ => spineHist_cons_quiet hpn (quietH_jump hop)
      (hs'.hist_of_quiet hent (entry_quietH_of_mask hent hmk hg) fun _ hm => by cases hm),
      fun _ hm => by cases hm⟩
  | @callRet _ _ mid _ e _ _ _ d' he hg hop hpn pb hs1 hstk hs2 =>
    have hc' := (parentNext_context hpn).trans hctx
    have hpb := pb.stack_eq
    rw [hst, List.singleton_append] at hpb
    have hst1 : _ := (List.cons.inj hpb).2.symm
    have hm1 := byteEq_of_eq' (PopBurn.memory_eq pb) hmem
    have hw1 := (PopBurn.world_eq pb).trans hw
    have hstk' : ∃ S1, S1.length = e.rets ∧ mid.start.state.stack = S1 ++ rest.drop e.frame.length := by
      rw [hst1] at hstk
      exact hstk
    have hmctx := hs1.end_context.1.trans hc'
    obtain ⟨Hm, h1, h2⟩ :=
      hcont _ mid e he hc' hst1 hm1 hw1 hstk' hmctx (hcallee _ _ _ hg hs1 hc' hst1 hm1) hs2
    exact ⟨Hm, fun hend => spineHist_cons_quiet hpn (quietH_jump hop)
      (hs1.hist_of_quiet hent (entry_quietH_of_mask hent hmk hg) fun m hm => by
        cases hm; exact h1 hend), h2⟩

private theorem c14_ret_spineH {nd : Frame.Run.Node} {O : NodeOb} {H : List Bytes}
    {ctx : CallContext} {a b c d e : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_11fd_c14 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: b :: c :: d :: e :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hfin : ∀ nx, O.finish H nx) :
    SpineSegH O (fun _ _ => False) H nd none := by
  dsimp only [t_11fd_c14] at hs
  step_h_all
  apply cpsH_jump hs hc hst hm
  intro nx g hg hs hc hst hm
  rw [show cert.prog[13]? = some t_11ea_c13 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  dsimp only [t_11ea_c13] at hs
  step_h_all
  exact cpsH_last_return hs (hfin _)

private theorem agreeOn_write_u256 {m : Memory} {lo hi i : Nat} {x : U256}
    (hdisj : i + 32 ≤ lo ∨ hi ≤ i) :
    (m.write i x.toBytes).AgreeOn lo hi m := by
  rcases hdisj with hlt | hge
  · exact Memory.agreeOn_write_of_lt _ lo hi i _ (by rw [U256.length_toBytes]; exact hlt)
  · exact Memory.agreeOn_write_of_ge _ lo hi i _ hge

private theorem read_write_prefix4 (m : Memory) (p : Nat) (w : U256) :
    ((m.write p w.toBytes).read p 4).1 = w.toBytes.take 4 := by
  have hr : ((m.write p w.toBytes).read p (w.toBytes.length)).1 = w.toBytes :=
    Memory.read_write_exact m p w.toBytes
  rw [U256.length_toBytes, show (32 : Nat) = 4 + 28 from rfl, Memory.read_append] at hr
  have ht := congrArg (List.take 4) hr
  rwa [List.take_append_of_le_length (by rw [Memory.read_length])] at ht

private theorem u256_add_small_toNat {fmp : U256} {d : Nat}
    (hfmp_hi : fmp.toNat < 2 ^ 161) (hd : d < 2 ^ 16) :
    (fmp + Nat.toU256 d).toNat = fmp.toNat + d := by
  rw [U256.toNat_add, U256.toNat_toU256_of_lt (by omega), Nat.lowBits_eq_of_lt (by omega)]

private theorem packet9_mem_props {mBase mOut : Memory} {fmp : U256}
    {w20 w24 w44 w64 w84 wa4 wc4 we4 w0 : U256}
    (hfmp_lo : 0x140 ≤ fmp.toNat) (hfmp_hi : fmp.toNat < 2 ^ 161)
    (hm : mOut.ByteEq (((((((((mBase.write (fmp + Bytes.toU256 [0x20]).toNat w20.toBytes).write
      (fmp + Bytes.toU256 [0x24]).toNat w24.toBytes).write
      (fmp + Bytes.toU256 [0x44]).toNat w44.toBytes).write
      (fmp + Bytes.toU256 [0x64]).toNat w64.toBytes).write
      (fmp + Bytes.toU256 [0x84]).toNat w84.toBytes).write
      (fmp + Bytes.toU256 [0xa4]).toNat wa4.toBytes).write
      (fmp + Bytes.toU256 [0xc4]).toNat wc4.toBytes).write
      (fmp + Bytes.toU256 [0xe4]).toNat we4.toBytes).write
      fmp.toNat w0.toBytes)) :
    mOut.wordAt fmp.toNat = w0 ∧
      (mOut.read (fmp + Bytes.toU256 [0x20]).toNat 4).1 = w20.toBytes.take 4 ∧
      mOut.AgreeOn 0x40 0x140 mBase := by
  have ha20 : (fmp + Bytes.toU256 [0x20]).toNat = fmp.toNat + 0x20 := by
    rw [show Bytes.toU256 [0x20] = Nat.toU256 0x20 by decide]
    exact u256_add_small_toNat hfmp_hi (by decide)
  have ha24 : (fmp + Bytes.toU256 [0x24]).toNat = fmp.toNat + 0x24 := by
    rw [show Bytes.toU256 [0x24] = Nat.toU256 0x24 by decide]
    exact u256_add_small_toNat hfmp_hi (by decide)
  have ha44 : (fmp + Bytes.toU256 [0x44]).toNat = fmp.toNat + 0x44 := by
    rw [show Bytes.toU256 [0x44] = Nat.toU256 0x44 by decide]
    exact u256_add_small_toNat hfmp_hi (by decide)
  have ha64 : (fmp + Bytes.toU256 [0x64]).toNat = fmp.toNat + 0x64 := by
    rw [show Bytes.toU256 [0x64] = Nat.toU256 0x64 by decide]
    exact u256_add_small_toNat hfmp_hi (by decide)
  have ha84 : (fmp + Bytes.toU256 [0x84]).toNat = fmp.toNat + 0x84 := by
    rw [show Bytes.toU256 [0x84] = Nat.toU256 0x84 by decide]
    exact u256_add_small_toNat hfmp_hi (by decide)
  have haa4 : (fmp + Bytes.toU256 [0xa4]).toNat = fmp.toNat + 0xa4 := by
    rw [show Bytes.toU256 [0xa4] = Nat.toU256 0xa4 by decide]
    exact u256_add_small_toNat hfmp_hi (by decide)
  have hac4 : (fmp + Bytes.toU256 [0xc4]).toNat = fmp.toNat + 0xc4 := by
    rw [show Bytes.toU256 [0xc4] = Nat.toU256 0xc4 by decide]
    exact u256_add_small_toNat hfmp_hi (by decide)
  have hae4 : (fmp + Bytes.toU256 [0xe4]).toNat = fmp.toNat + 0xe4 := by
    rw [show Bytes.toU256 [0xe4] = Nat.toU256 0xe4 by decide]
    exact u256_add_small_toNat hfmp_hi (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [Memory.wordAt_eq_of_byteEq hm, Memory.wordAt_write_self]
  · have hag : mOut.AgreeOn (fmp + Bytes.toU256 [0x20]).toNat
        ((fmp + Bytes.toU256 [0x20]).toNat + 4)
        (mBase.write (fmp + Bytes.toU256 [0x20]).toNat w20.toBytes) := by
      intro j hj1 hj2
      rw [ha20] at hj1 hj2
      rw [hm j,
        Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega),
        Memory.byteAt_write_of_lt (by rw [hae4]; omega),
        Memory.byteAt_write_of_lt (by rw [hac4]; omega),
        Memory.byteAt_write_of_lt (by rw [haa4]; omega),
        Memory.byteAt_write_of_lt (by rw [ha84]; omega),
        Memory.byteAt_write_of_lt (by rw [ha64]; omega),
        Memory.byteAt_write_of_lt (by rw [ha44]; omega),
        Memory.byteAt_write_of_lt (by rw [ha24]; omega)]
    rw [Memory.read_eq_of_agreeOn hag, read_write_prefix4]
  · intro j hj1 hj2
    rw [hm j,
      Memory.byteAt_write_of_lt (by omega),
      Memory.byteAt_write_of_lt (by rw [hae4]; omega),
      Memory.byteAt_write_of_lt (by rw [hac4]; omega),
      Memory.byteAt_write_of_lt (by rw [haa4]; omega),
      Memory.byteAt_write_of_lt (by rw [ha84]; omega),
      Memory.byteAt_write_of_lt (by rw [ha64]; omega),
      Memory.byteAt_write_of_lt (by rw [ha44]; omega),
      Memory.byteAt_write_of_lt (by rw [ha24]; omega),
      Memory.byteAt_write_of_lt (by rw [ha20]; omega)]

private theorem packet10_mem_props {mBase mOut : Memory} {fmp : U256}
    {w20 w24 w44 w64 w84 wa4 wc4 we4 w104 w0 : U256}
    (hfmp_lo : 0x140 ≤ fmp.toNat) (hfmp_hi : fmp.toNat < 2 ^ 161)
    (hm : mOut.ByteEq ((((((((((mBase.write (fmp + Bytes.toU256 [0x20]).toNat w20.toBytes).write
      (fmp + Bytes.toU256 [0x24]).toNat w24.toBytes).write
      (fmp + Bytes.toU256 [0x44]).toNat w44.toBytes).write
      (fmp + Bytes.toU256 [0x64]).toNat w64.toBytes).write
      (fmp + Bytes.toU256 [0x84]).toNat w84.toBytes).write
      (fmp + Bytes.toU256 [0xa4]).toNat wa4.toBytes).write
      (fmp + Bytes.toU256 [0xc4]).toNat wc4.toBytes).write
      (fmp + Bytes.toU256 [0xe4]).toNat we4.toBytes).write
      (fmp + Bytes.toU256 [0x01, 0x04]).toNat w104.toBytes).write
      fmp.toNat w0.toBytes)) :
    mOut.wordAt fmp.toNat = w0 ∧
      (mOut.read (fmp + Bytes.toU256 [0x20]).toNat 4).1 = w20.toBytes.take 4 ∧
      mOut.AgreeOn 0x40 0x140 mBase := by
  have ha20 : (fmp + Bytes.toU256 [0x20]).toNat = fmp.toNat + 0x20 := by
    rw [show Bytes.toU256 [0x20] = Nat.toU256 0x20 by decide]
    exact u256_add_small_toNat hfmp_hi (by decide)
  have ha24 : (fmp + Bytes.toU256 [0x24]).toNat = fmp.toNat + 0x24 := by
    rw [show Bytes.toU256 [0x24] = Nat.toU256 0x24 by decide]
    exact u256_add_small_toNat hfmp_hi (by decide)
  have ha44 : (fmp + Bytes.toU256 [0x44]).toNat = fmp.toNat + 0x44 := by
    rw [show Bytes.toU256 [0x44] = Nat.toU256 0x44 by decide]
    exact u256_add_small_toNat hfmp_hi (by decide)
  have ha64 : (fmp + Bytes.toU256 [0x64]).toNat = fmp.toNat + 0x64 := by
    rw [show Bytes.toU256 [0x64] = Nat.toU256 0x64 by decide]
    exact u256_add_small_toNat hfmp_hi (by decide)
  have ha84 : (fmp + Bytes.toU256 [0x84]).toNat = fmp.toNat + 0x84 := by
    rw [show Bytes.toU256 [0x84] = Nat.toU256 0x84 by decide]
    exact u256_add_small_toNat hfmp_hi (by decide)
  have haa4 : (fmp + Bytes.toU256 [0xa4]).toNat = fmp.toNat + 0xa4 := by
    rw [show Bytes.toU256 [0xa4] = Nat.toU256 0xa4 by decide]
    exact u256_add_small_toNat hfmp_hi (by decide)
  have hac4 : (fmp + Bytes.toU256 [0xc4]).toNat = fmp.toNat + 0xc4 := by
    rw [show Bytes.toU256 [0xc4] = Nat.toU256 0xc4 by decide]
    exact u256_add_small_toNat hfmp_hi (by decide)
  have hae4 : (fmp + Bytes.toU256 [0xe4]).toNat = fmp.toNat + 0xe4 := by
    rw [show Bytes.toU256 [0xe4] = Nat.toU256 0xe4 by decide]
    exact u256_add_small_toNat hfmp_hi (by decide)
  have ha104 : (fmp + Bytes.toU256 [0x01, 0x04]).toNat = fmp.toNat + 0x104 := by
    rw [show Bytes.toU256 [0x01, 0x04] = Nat.toU256 0x104 by decide]
    exact u256_add_small_toNat hfmp_hi (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [Memory.wordAt_eq_of_byteEq hm, Memory.wordAt_write_self]
  · have hag : mOut.AgreeOn (fmp + Bytes.toU256 [0x20]).toNat
        ((fmp + Bytes.toU256 [0x20]).toNat + 4)
        (mBase.write (fmp + Bytes.toU256 [0x20]).toNat w20.toBytes) := by
      intro j hj1 hj2
      rw [ha20] at hj1 hj2
      rw [hm j,
        Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega),
        Memory.byteAt_write_of_lt (by rw [ha104]; omega),
        Memory.byteAt_write_of_lt (by rw [hae4]; omega),
        Memory.byteAt_write_of_lt (by rw [hac4]; omega),
        Memory.byteAt_write_of_lt (by rw [haa4]; omega),
        Memory.byteAt_write_of_lt (by rw [ha84]; omega),
        Memory.byteAt_write_of_lt (by rw [ha64]; omega),
        Memory.byteAt_write_of_lt (by rw [ha44]; omega),
        Memory.byteAt_write_of_lt (by rw [ha24]; omega)]
    rw [Memory.read_eq_of_agreeOn hag, read_write_prefix4]
  · intro j hj1 hj2
    rw [hm j,
      Memory.byteAt_write_of_lt (by omega),
      Memory.byteAt_write_of_lt (by rw [ha104]; omega),
      Memory.byteAt_write_of_lt (by rw [hae4]; omega),
      Memory.byteAt_write_of_lt (by rw [hac4]; omega),
      Memory.byteAt_write_of_lt (by rw [haa4]; omega),
      Memory.byteAt_write_of_lt (by rw [ha84]; omega),
      Memory.byteAt_write_of_lt (by rw [ha64]; omega),
      Memory.byteAt_write_of_lt (by rw [ha44]; omega),
      Memory.byteAt_write_of_lt (by rw [ha24]; omega),
      Memory.byteAt_write_of_lt (by rw [ha20]; omega)]

private theorem calldataKey_tickSpacing_val (cd : Bytes)
    (hw3 : U256.signextend 2 (calldataWord cd 100) = calldataWord cd 100) :
    (V4.calldataKey cd 0).tickSpacing.val = (calldataWord cd 100).toInt := by
  unfold V4.calldataKey V4.TickIndex.ofInt
  dsimp only
  rw [← calldataWord_eq cd 3, bits, Nat.pow_zero, Nat.div_one, Int.natCast_emod]
  have h2 : ((2 ^ 24 : Nat) : Int) = 2 ^ 24 := by decide
  rw [h2, wrapI24_emod, ← toInt_signextend_two, hw3]

private theorem calldataKey_fee_toNat (cd : Bytes) :
    (V4.calldataKey cd 0).fee.toNat = (calldataWord cd 68).toNat % 2 ^ 24 := by
  have h : (V4.calldataKey cd 0).fee.toNat = bits (Blanc.Chain.calldataWord cd 2) 0 24 := rfl
  rw [h, ← calldataWord_eq cd 2, bits, Nat.pow_zero, Nat.div_one]

private theorem c12_afterInit_tail {nd : Frame.Run.Node} {ctx : CallContext}
    {key : V4.PoolKey} {fmp target ret139 u0 u1 u2 : U256} {rest : List U256}
    {mem3 : Memory}
    (hs : SFunc.RunSpine cert nd t_12aa_c159 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = target :: fmp :: ret139 :: u0 :: u1 :: u2 :: rest)
    (hm : nd.start.state.memory.ByteEq (mem3.write 0x40
      (fmp + ((Bytes.toU256 [0x01, 0x24] + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32))).toBytes))
    (hfmp1_lo : 0x140 ≤ fmp.toNat) (hfmp1_hi : fmp.toNat < 2 ^ 161)
    (hsz : (mem3.wordAt fmp.toNat).toNat = 0x0104)
    (hsel : (mem3.read (fmp + Bytes.toU256 [0x20]).toNat 4).1 = [0x6f, 0xe7, 0xe6, 0xeb])
    (ha20 : (fmp + Bytes.toU256 [0x20]).toNat = fmp.toNat + 0x20)
    (hn : ctx.block.rules.stateGas = none) :
    SpineSegH (initializeOb key) (fun _ _ => False) [key.idPre, V4.poolPre key] nd none := by
  dsimp only [t_12aa_c159] at hs
  step_h_all
  set mem4 := mem3.write 0x40
    (fmp + ((Bytes.toU256 [0x01, 0x24] + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32))).toBytes
  have hnew_40 : mem4.wordAt 0x40 =
      fmp + ((Bytes.toU256 [0x01, 0x24] + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)) := by
    dsimp only [mem4]; exact Memory.wordAt_write_self _ _ _
  have hnew_val : ((Bytes.toU256 [0x01, 0x24] + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32)) =
      Nat.toU256 0x140 := by decide
  have hnew_lo : 0x1c0 ≤ (mem4.wordAt 0x40).toNat := by
    rw [hnew_40, hnew_val, u256_add_small_toNat hfmp1_hi (by decide)]
    omega
  have hnew_hi : (mem4.wordAt 0x40).toNat < 2 ^ 200 := by
    rw [hnew_40, hnew_val, u256_add_small_toNat hfmp1_hi (by decide)]
    omega
  have hm4_sz : mem4.wordAt fmp.toNat = mem3.wordAt fmp.toNat := by
    dsimp only [mem4]
    exact Memory.wordAt_write_disjoint _ _ _ _ (by rw [U256.length_toBytes]; omega)
  have hm4_sel : (mem4.read (fmp + Bytes.toU256 [0x20]).toNat 4).1 = [0x6f, 0xe7, 0xe6, 0xeb] := by
    have hag : mem4.AgreeOn (fmp + Bytes.toU256 [0x20]).toNat
        ((fmp + Bytes.toU256 [0x20]).toNat + 4) mem3 := by
      dsimp only [mem4]
      exact Memory.agreeOn_write_of_disjoint _ _ _ _ _
        (Or.inl (by rw [U256.length_toBytes, ha20]; omega))
    rw [Memory.read_eq_of_agreeOn hag, hsel]
  refine cpsH_call139 (selBytes := [0x6f, 0xe7, 0xe6, 0xeb]) hs hc hst hm hn
    (by rw [hm4_sz, hsz]; decide) (by rw [hm4_sz, hsz]; decide)
    hnew_lo hnew_hi hm4_sel
    (fun _ sp hsp hv hsel' => Or.inr ⟨rfl, sp, hsp, hv, by rw [hsel']; exact selAfterInit_eq.symm⟩)
    fun mid rv hs4 hc4 hst4 _ _ _ => ?_
  have hs := hs4
  have hc := hc4
  have hst := hst4
  have hm : mid.start.state.memory.ByteEq mid.start.state.memory := Memory.byteEq_refl _
  dsimp only [t_12af_c159] at hs
  step_h_all
  apply cpsH_jump hs hc hst hm
  intro nx g hg hs hc hst hm
  rw [show cert.prog[14]? = some t_11fd_c14 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  exact c14_ret_spineH hs hc hst hm (fun _ => rfl)

private theorem c12_afterInit_c159 {nd : Frame.Run.Node} {ctx : CallContext}
    {key : V4.PoolKey} {v0 target fmp ret139 s0 s1 s2 : U256} {rest : List U256}
    {memBase : Memory}
    (hs : SFunc.RunSpine cert nd t_128d_c159 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = v0 :: target :: fmp :: ret139 :: s0 :: s1 :: s2 :: rest)
    (hm : nd.start.state.memory.ByteEq memBase)
    (hfmp1_lo : 0x140 ≤ fmp.toNat) (hfmp1_hi : fmp.toNat < 2 ^ 161)
    (hm_sel : (memBase.read (fmp + Bytes.toU256 [0x20]).toNat 4).1 = [0x6f, 0xe7, 0xe6, 0xeb])
    (hm_40 : memBase.wordAt 0x40 = fmp)
    (hn : ctx.block.rules.stateGas = none) :
    SpineSegH (initializeOb key) (fun _ _ => False) [key.idPre, V4.poolPre key] nd none := by
  dsimp only [t_128d_c159] at hs
  step_h_all
  have ha20 : (fmp + Bytes.toU256 [0x20]).toNat = fmp.toNat + 0x20 := by
    rw [show Bytes.toU256 [0x20] = Nat.toU256 0x20 by decide]
    exact u256_add_small_toNat hfmp1_hi (by decide)
  have hae4 : (fmp + Bytes.toU256 [0xe4]).toNat = fmp.toNat + 0xe4 := by
    rw [show Bytes.toU256 [0xe4] = Nat.toU256 0xe4 by decide]
    exact u256_add_small_toNat hfmp1_hi (by decide)
  have ha104 : (fmp + Bytes.toU256 [0x01, 0x04]).toNat = fmp.toNat + 0x104 := by
    rw [show Bytes.toU256 [0x01, 0x04] = Nat.toU256 0x104 by decide]
    exact u256_add_small_toNat hfmp1_hi (by decide)
  have hm3_sz : (nx.start.state.memory.wordAt fmp.toNat).toNat = 0x0104 := by
    rw [Memory.wordAt_eq_of_byteEq hm, Memory.wordAt_write_self]; decide
  have hm3_sel : (nx.start.state.memory.read (fmp + Bytes.toU256 [0x20]).toNat 4).1 =
      [0x6f, 0xe7, 0xe6, 0xeb] := by
    have hag : nx.start.state.memory.AgreeOn (fmp + Bytes.toU256 [0x20]).toNat
        ((fmp + Bytes.toU256 [0x20]).toNat + 4) memBase := by
      intro j hj1 hj2
      rw [ha20] at hj1 hj2
      rw [hm j,
        Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega),
        Memory.byteAt_write_of_lt (by rw [ha104]; omega),
        Memory.byteAt_write_of_lt (by rw [hae4]; omega)]
    rw [Memory.read_eq_of_agreeOn hag, hm_sel]
  have hm3_40 : nx.start.state.memory.wordAt 0x40 = fmp := by
    have hag : nx.start.state.memory.AgreeOn 0x40 (0x40 + 32) memBase := by
      intro j hj1 hj2
      rw [hm j,
        Memory.byteAt_write_of_lt (by omega),
        Memory.byteAt_write_of_lt (by rw [ha104]; omega),
        Memory.byteAt_write_of_lt (by rw [hae4]; omega)]
    rw [Memory.wordAt_eq_of_agreeOn hag, hm_40]
  obtain ⟨mem3, hm3_eq, hmem3_sz, hmem3_sel, hmem3_40⟩ :
      ∃ mem3 : Memory, nx.start.state.memory.ByteEq mem3 ∧
        (mem3.wordAt fmp.toNat).toNat = 0x0104 ∧
        (mem3.read (fmp + Bytes.toU256 [0x20]).toNat 4).1 = [0x6f, 0xe7, 0xe6, 0xeb] ∧
        mem3.wordAt 0x40 = fmp :=
    ⟨nx.start.state.memory, Memory.byteEq_refl _, hm3_sz, hm3_sel, hm3_40⟩
  have hm := hm3_eq
  refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
    (fun nx' g' mid2 hg' hs' hc' hst' hm' => by
      rw [show cert.prog[138]? = some t_2e2e_c138 from rfl] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact (c138_spec (P := fun _ => True) hs' hc' hst' hm').2 mid2 rfl)
    fun nx' mid2 _ _ _ _ _ _ hmctx2 hq2 hs3 => ?_
  obtain ⟨hst138, hm138, _, _⟩ := hq2
  exact c12_afterInit_tail hs3 hmctx2 hst138 hm138 hfmp1_lo hfmp1_hi hmem3_sz hmem3_sel ha20 hn

private theorem c12_afterInit_hook {nd : Frame.Run.Node} {ctx : CallContext}
    {key : V4.PoolKey} {u0 u1 u2 u3 u5 : U256} {rest : List U256} {mem2 : Memory} {fmp : U256}
    (hs : SFunc.RunSpine cert nd t_1203_c12 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = u0 :: u1 :: u2 :: u3 :: Bytes.toU256 [0x20] :: u5 :: rest)
    (hm : nd.start.state.memory.ByteEq mem2)
    (hm2_40 : mem2.wordAt 0x40 = fmp)
    (hfmp1_lo : 0x140 ≤ fmp.toNat) (hfmp1_hi : fmp.toNat < 2 ^ 161)
    (hn : ctx.block.rules.stateGas = none) :
    SpineSegH (initializeOb key) (fun _ _ => False) [key.idPre, V4.poolPre key] nd none := by
  dsimp only [t_1203_c12] at hs
  step_h_all
  dsimp only [List.set] at hst
  apply cpsH_jump hs hc hst hm
  intro nx g hg hs hc hst hm
  rw [show cert.prog[159]? = some t_128d_c159 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  rw [show (Bytes.toU256 [0x40]).toNat = 0x40 from by decide] at hst hm
  rw [hm2_40] at hst hm
  have ha20 : (fmp + Bytes.toU256 [0x20]).toNat = fmp.toNat + 0x20 := by
    rw [show Bytes.toU256 [0x20] = Nat.toU256 0x20 by decide]
    exact u256_add_small_toNat hfmp1_hi (by decide)
  have ha24 : (fmp + Bytes.toU256 [0x24]).toNat = fmp.toNat + 0x24 := by
    rw [show Bytes.toU256 [0x24] = Nat.toU256 0x24 by decide]
    exact u256_add_small_toNat hfmp1_hi (by decide)
  have ha44 : (fmp + Bytes.toU256 [0x44]).toNat = fmp.toNat + 0x44 := by
    rw [show Bytes.toU256 [0x44] = Nat.toU256 0x44 by decide]
    exact u256_add_small_toNat hfmp1_hi (by decide)
  have hfmp44_hi : (fmp + Bytes.toU256 [0x44]).toNat < 2 ^ 162 := by rw [ha44]; omega
  have ha64 : (fmp + Bytes.toU256 [0x44] + Bytes.toU256 [0x20]).toNat = fmp.toNat + 0x64 := by
    rw [show Bytes.toU256 [0x20] = Nat.toU256 0x20 by decide,
      U256.toNat_add, U256.toNat_toU256_of_lt (by decide), Nat.lowBits_eq_of_lt (by omega), ha44]
  have ha84 : (fmp + Bytes.toU256 [0x44] + Bytes.toU256 [0x40]).toNat = fmp.toNat + 0x84 := by
    rw [show Bytes.toU256 [0x40] = Nat.toU256 0x40 by decide,
      U256.toNat_add, U256.toNat_toU256_of_lt (by decide), Nat.lowBits_eq_of_lt (by omega), ha44]
  have haa4 : (fmp + Bytes.toU256 [0x44] + Bytes.toU256 [0x60]).toNat = fmp.toNat + 0xa4 := by
    rw [show Bytes.toU256 [0x60] = Nat.toU256 0x60 by decide,
      U256.toNat_add, U256.toNat_toU256_of_lt (by decide), Nat.lowBits_eq_of_lt (by omega), ha44]
  have hac4 : (fmp + Bytes.toU256 [0x44] + Bytes.toU256 [0x80]).toNat = fmp.toNat + 0xc4 := by
    rw [show Bytes.toU256 [0x80] = Nat.toU256 0x80 by decide,
      U256.toNat_add, U256.toNat_toU256_of_lt (by decide), Nat.lowBits_eq_of_lt (by omega), ha44]
  have hm_sel : (nx.start.state.memory.read (fmp + Bytes.toU256 [0x20]).toNat 4).1 =
      [0x6f, 0xe7, 0xe6, 0xeb] := by
    have hag : nx.start.state.memory.AgreeOn (fmp + Bytes.toU256 [0x20]).toNat
        ((fmp + Bytes.toU256 [0x20]).toNat + 4)
        (mem2.write (fmp + Bytes.toU256 [0x20]).toNat (Bytes.toU256
          [0x6f, 0xe7, 0xe6, 0xeb, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
           0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]).toBytes) := by
      intro j hj1 hj2
      rw [ha20] at hj1 hj2
      rw [hm j,
        Memory.byteAt_write_of_lt (by rw [hac4]; omega),
        Memory.byteAt_write_of_lt (by rw [haa4]; omega),
        Memory.byteAt_write_of_lt (by rw [ha84]; omega),
        Memory.byteAt_write_of_lt (by rw [ha64]; omega),
        Memory.byteAt_write_of_lt (by rw [ha44]; omega),
        Memory.byteAt_write_of_lt (by rw [ha24]; omega)]
    rw [Memory.read_eq_of_agreeOn hag, read_write_prefix4]; decide
  have hm_40 : nx.start.state.memory.wordAt 0x40 = fmp := by
    have hag : nx.start.state.memory.AgreeOn 0x40 (0x40 + 32) mem2 := by
      intro j hj1 hj2
      rw [hm j,
        Memory.byteAt_write_of_lt (by rw [hac4]; omega),
        Memory.byteAt_write_of_lt (by rw [haa4]; omega),
        Memory.byteAt_write_of_lt (by rw [ha84]; omega),
        Memory.byteAt_write_of_lt (by rw [ha64]; omega),
        Memory.byteAt_write_of_lt (by rw [ha44]; omega),
        Memory.byteAt_write_of_lt (by rw [ha24]; omega),
        Memory.byteAt_write_of_lt (by rw [ha20]; omega)]
    rw [Memory.wordAt_eq_of_agreeOn hag, hm2_40]
  obtain ⟨memB, hmB_eq, hmB_sel, hmB_40⟩ :
      ∃ memB : Memory, nx.start.state.memory.ByteEq memB ∧
        (memB.read (fmp + Bytes.toU256 [0x20]).toNat 4).1 = [0x6f, 0xe7, 0xe6, 0xeb] ∧
        memB.wordAt 0x40 = fmp :=
    ⟨nx.start.state.memory, Memory.byteEq_refl _, hm_sel, hm_40⟩
  exact c12_afterInit_c159 hs hc hst hmB_eq hfmp1_lo hfmp1_hi hmB_sel hmB_40 hn

private theorem c12_post_sstore_spine {nd : Frame.Run.Node} {ctx : CallContext}
    {key : V4.PoolKey} {sqrt160 tk u10 : U256} {rest : List U256} {mem1 : Memory}
    (hs : SFunc.RunSpine cert nd
      (.next (.push [0xff, 0xff, 0xff] (by decide))
      (.next (.push [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff] (by decide))
      (.next (.plain (.dup 0)) (.next (.plain (.dup 10)) (.next (.plain .mload)
      (.next (.plain .and) (.next (.plain (.swap 6)) (.next (.plain .mload)
      (.next (.plain .and) (.next (.plain (.swap 6)) (.next (.plain .mload)
      (.next (.plain .and) (.next (.plain (.swap 9)) (.next (.plain .mload)
      (.next (.push [0x02] (by decide)) (.next (.plain .signextend)
      (.next (.push [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff] (by decide))
      (.next (.plain (.dup 8)) (.next (.plain .mload) (.next (.plain .and)
      (.next (.plain (.swap 0)) (.next (.push [0x40] (by decide)) (.next (.plain .mload)
      (.next (.plain (.swap 11)) (.next (.plain (.dup 12)) (.next (.plain .mstore)
      (.next (.plain (.dup 12)) (.next (.plain (.dup 12)) (.next (.plain .add)
      (.next (.plain .mstore) (.next (.push [0x40] (by decide)) (.next (.plain (.dup 11))
      (.next (.plain .add) (.next (.plain .mstore) (.next (.plain (.dup 8))
      (.next (.push [0x60] (by decide)) (.next (.plain (.dup 11)) (.next (.plain .add)
      (.next (.plain .mstore) (.next (.push [0x02] (by decide)) (.next (.plain .signextend)
      (.next (.plain (.swap 8)) (.next (.plain (.dup 9)) (.next (.push [0x80] (by decide))
      (.next (.plain (.dup 2)) (.next (.plain .add) (.next (.plain .mstore)
      (.next (.plain (.log 4)) (.next (.plain .mload)
      (.next (.push [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff] (by decide))
      (.next (.plain (.dup 1)) (.next (.plain .and) (.next (.plain (.swap 0))
      (.next (.plain (.dup 1)) (.next (.plain .caller) (.next (.plain .sub)
      (.next (.push [0x11, 0xf4] (by decide)) (.branch t_11ea_c13 t_11f4_c12))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
      none)
    (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = tk :: Bytes.toU256 [0xa0] ::
      Bytes.toU256 [0xdd, 0x46, 0x6e, 0x67, 0x4e, 0xa5, 0x57, 0xf5, 0x62, 0x95, 0xe2, 0xd0, 0x21,
        0x8a, 0x12, 0x5e, 0xa4, 0xb4, 0xf0, 0xf6, 0xf3, 0x30, 0x7b, 0x95, 0xf8, 0x5e, 0x61, 0x10,
        0x83, 0x8d, 0x64, 0x38] ::
      keccakBytes key.idPre ::
      (Nat.toU256 0xa0 + Bytes.toU256 [0x20]) ::
      (Nat.toU256 0xa0 + Bytes.toU256 [0x40]) ::
      (Nat.toU256 0xa0 + Bytes.toU256 [0x80]) ::
      Nat.toU256 0xa0 :: sqrt160 ::
      (Nat.toU256 0xa0 + Bytes.toU256 [0x60]) ::
      Bytes.toU256 [0x20] :: u10 :: rest)
    (hm : nd.start.state.memory.ByteEq mem1)
    (hfmp1_lo : 0x140 ≤ (mem1.wordAt 0x40).toNat)
    (hfmp1_hi : (mem1.wordAt 0x40).toNat < 2 ^ 161)
    (hn : ctx.block.rules.stateGas = none) :
    SpineSegH (initializeOb key) (fun _ _ => False) [key.idPre, V4.poolPre key] nd none := by
  step_h_all
  set fmp := mem1.wordAt 0x40
  refine cpsH_log4 hs hc hst hm fun nx hs hc hst hm => ?_
  have ha20 : (fmp + Bytes.toU256 [0x20]).toNat = fmp.toNat + 0x20 := by
    rw [show Bytes.toU256 [0x20] = Nat.toU256 0x20 by decide]
    exact u256_add_small_toNat hfmp1_hi (by decide)
  have ha40 : (fmp + Bytes.toU256 [0x40]).toNat = fmp.toNat + 0x40 := by
    rw [show Bytes.toU256 [0x40] = Nat.toU256 0x40 by decide]
    exact u256_add_small_toNat hfmp1_hi (by decide)
  have ha60 : (fmp + Bytes.toU256 [0x60]).toNat = fmp.toNat + 0x60 := by
    rw [show Bytes.toU256 [0x60] = Nat.toU256 0x60 by decide]
    exact u256_add_small_toNat hfmp1_hi (by decide)
  have ha80 : (fmp + Bytes.toU256 [0x80]).toNat = fmp.toNat + 0x80 := by
    rw [show Bytes.toU256 [0x80] = Nat.toU256 0x80 by decide]
    exact u256_add_small_toNat hfmp1_hi (by decide)
  have hm2_40 : nx.start.state.memory.AgreeOn 0x40 0x140 mem1 := by
    have ha80' : 0x140 ≤ (fmp + Bytes.toU256 [0x80]).toNat := by
      rw [ha80]; exact Nat.le_trans hfmp1_lo (Nat.le_add_right _ _)
    have ha60' : 0x140 ≤ (fmp + Bytes.toU256 [0x60]).toNat := by
      rw [ha60]; exact Nat.le_trans hfmp1_lo (Nat.le_add_right _ _)
    have ha40' : 0x140 ≤ (fmp + Bytes.toU256 [0x40]).toNat := by
      rw [ha40]; exact Nat.le_trans hfmp1_lo (Nat.le_add_right _ _)
    have ha20' : 0x140 ≤ (fmp + Bytes.toU256 [0x20]).toNat := by
      rw [ha20]; exact Nat.le_trans hfmp1_lo (Nat.le_add_right _ _)
    have hm' := hm
    rw [show (Bytes.toU256 [0x40]).toNat = 0x40 from by decide] at hm'
    intro j hj1 hj2
    rw [hm' j,
      Memory.byteAt_write_of_lt (lt_of_lt_of_le hj2 ha80'),
      Memory.byteAt_write_of_lt (lt_of_lt_of_le hj2 ha60'),
      Memory.byteAt_write_of_lt (lt_of_lt_of_le hj2 ha40'),
      Memory.byteAt_write_of_lt (lt_of_lt_of_le hj2 ha20'),
      Memory.byteAt_write_of_lt (lt_of_lt_of_le hj2 hfmp1_lo)]
  obtain ⟨mem2, hm2_eq, hm2_ag40⟩ :
      ∃ mem2 : Memory, nx.start.state.memory.ByteEq mem2 ∧ mem2.AgreeOn 0x40 0x140 mem1 :=
    ⟨nx.start.state.memory, Memory.byteEq_refl _, hm2_40⟩
  have hm2_40_eq : mem2.wordAt 0x40 = fmp :=
    Memory.wordAt_eq_of_agreeOn (hm2_ag40.mono (Nat.le_refl _) (by decide))
  have hm := hm2_eq
  step_h_all
  apply cpsH_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    dsimp only [t_11ea_c13] at hs
    step_h_all
    exact cpsH_last_return hs rfl
  intro nx _ hs hc hst hm
  dsimp only [t_11f4_c12] at hs
  step_h_all
  apply cpsH_branch hs hc hst hm
  · intro nx _ hs hc hst hm
    exact c14_ret_spineH hs hc hst hm (fun _ => rfl)
  intro nx _ hs hc hst hm
  exact c12_afterInit_hook hs hc hst hm hm2_40_eq hfmp1_lo hfmp1_hi hn

private theorem c12_init_spine {nd : Frame.Run.Node} {ctx : CallContext}
    {u0 u1 rawSqrt sqrt160 lpFee u10 : U256} {rest : List U256} {mem0 M1 : Memory}
    (hs : SFunc.RunSpine cert nd t_10c4_c12 none) (hc : nd.start.context = ctx)
    (hrec : ctx.recipient = manager)
    (hst : nd.start.state.stack = u0 :: u1 :: rawSqrt ::
      (Nat.toU256 0xa0 + Bytes.toU256 [0x20]) ::
      (Nat.toU256 0xa0 + Bytes.toU256 [0x40]) ::
      (Nat.toU256 0xa0 + Bytes.toU256 [0x80]) ::
      Nat.toU256 0xa0 :: sqrt160 ::
      (Nat.toU256 0xa0 + Bytes.toU256 [0x60]) :: lpFee :: u10 :: rest)
    (hm : nd.start.state.memory.ByteEq mem0)
    (hag : mem0.AgreeOn 0xa0 0x140 M1)
    (hkid : (M1.read 0xa0 0xa0).1 = (V4.calldataKey ctx.calldata 0).idPre)
    (hfmp_lo : 0x140 ≤ (mem0.wordAt 0x40).toNat)
    (hfmp_hi : (mem0.wordAt 0x40).toNat < 2 ^ 161)
    (hsqrt_eq : rawSqrt = sqrt160) (hsqrt_lt : sqrt160.toNat < 2 ^ 160)
    (hsp : 1 ≤ (V4.calldataKey ctx.calldata 0).tickSpacing.val ∧
      (V4.calldataKey ctx.calldata 0).tickSpacing.val ≤ 32767)
    (hfee : ((V4.calldataKey ctx.calldata 0).fee.toNat = 0x800000 ∧ lpFee = 0) ∨
      ((V4.calldataKey ctx.calldata 0).fee.toNat ≠ 0x800000 ∧
        (V4.calldataKey ctx.calldata 0).fee.toNat ≤ LPFeeLibrary.maxLPFee ∧
        lpFee.toNat = (V4.calldataKey ctx.calldata 0).fee.toNat))
    (hn : ctx.block.rules.stateGas = none) :
    SpineSegH (initializeOb (V4.calldataKey ctx.calldata 0)) (fun _ _ => False) [] nd none := by
  let key := V4.calldataKey ctx.calldata 0
  have hlp24 : lpFee.toNat < 2 ^ 24 := by
    rcases hfee with ⟨_, rfl⟩ | ⟨_, hmax, hlp⟩
    · decide
    · unfold LPFeeLibrary.maxLPFee at hmax; omega
  dsimp only [t_10c4_c12] at hs
  refine cpsH_dest hs hc hst hm fun nx hs hc hst hm => ?_
  refine cpsH_pop hs hc hst hm fun nx hs hc hst hm => ?_
  refine cpsH_pop hs hc hst hm fun nx hs hc hst hm => ?_
  refine cpsH_push hs hc hst hm fun nx hs hc hst hm => ?_
  refine cpsH_dup hs hc hst rfl hm fun nx hs hc hst hm => ?_
  apply cpsH_keccak256 hs hc hst hm
  intro nx hs hc hst hm
  rw [show (Nat.toU256 0xa0).toNat = 0xa0 from by decide,
    show (Bytes.toU256 [0xa0]).toNat = 0xa0 from by decide,
    Memory.read_eq_of_agreeOn hag, hkid] at hst ⊢
  refine cpsH_swap hs hc hst rfl hm fun nx hs hc hst hm => ?_
  refine cpsH_dup hs hc hst rfl hm fun nx hs hc hst hm => ?_
  refine cpsH_push hs hc hst hm fun nx hs hc hst hm => ?_
  refine cpsH_mstore hs hc hst hm fun nx hs hc hst hm => ?_
  refine cpsH_push hs hc hst hm fun nx hs hc hst hm => ?_
  refine cpsH_push hs hc hst hm fun nx hs hc hst hm => ?_
  refine cpsH_mstore hs hc hst hm fun nx hs hc hst hm => ?_
  refine cpsH_push hs hc hst hm fun nx hs hc hst hm => ?_
  refine cpsH_push hs hc hst hm fun nx hs hc hst hm => ?_
  apply cpsH_keccak256 hs hc hst hm
  intro nx hs hc hst hm
  rw [show (Bytes.toU256 []).toNat = 0 from rfl,
    show (Bytes.toU256 [0x20]).toNat = 0x20 from rfl,
    show (Bytes.toU256 [0x40]).toNat = 0x40 from rfl] at hst ⊢
  let mem1 := (mem0.write 0 (keccakBytes key.idPre).toBytes).write
    0x20 (Bytes.toU256 [0x06]).toBytes
  rw [show (Bytes.toU256 []).toNat = 0 from rfl,
    show (Bytes.toU256 [0x20]).toNat = 0x20 from rfl] at hm
  have hread2 : (mem1.read 0 0x40).1 = V4.poolPre key := by
    rw [show (0x40 : Nat) = 32 + 32 from rfl, Memory.read_append]
    have hhi : (mem1.read 0x20 32).1 = (Bytes.toU256 [0x06]).toBytes := by
      have h := Memory.read_write_exact
        (mem0.write 0 (keccakBytes key.idPre).toBytes) 0x20 (Bytes.toU256 [0x06]).toBytes
      rwa [U256.length_toBytes] at h
    have hlo : (mem1.read 0 32).1 = (keccakBytes key.idPre).toBytes := by
      rw [Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint _ 0x20 0 32 _ (.inr (by omega)))]
      have h := Memory.read_write_exact mem0 0 (keccakBytes key.idPre).toBytes
      rwa [U256.length_toBytes] at h
    rw [show (0 + 32 : Nat) = 0x20 from rfl, hlo, hhi]
    exact poolPre_of_keccak_eq key
  dsimp only [mem1] at hread2
  rw [hread2] at hst ⊢
  rw [keccak_poolPre_eq_poolBase] at hst
  have hm1_40 : mem1.AgreeOn 0x40 0x140 mem0 := by
    refine (agreeOn_write_u256 (lo := 0x40) (hi := 0x140) (i := 0x20) (.inl (by decide))).trans ?_
    exact agreeOn_write_u256 (.inl (by decide))
  have hm1_ag : mem1.AgreeOn 0xa0 0x140 M1 :=
    (Memory.agreeOn_mono hm1_40 (by decide) (le_refl _)).trans hag
  have hfmp1_lo : 0x140 ≤ (mem1.wordAt 0x40).toNat := by
    rw [Memory.wordAt_eq_of_agreeOn_off hm1_40 (le_refl _) (by decide)]
    exact hfmp_lo
  have hfmp1_hi : (mem1.wordAt 0x40).toNat < 2 ^ 161 := by
    rw [Memory.wordAt_eq_of_agreeOn_off hm1_40 (le_refl _) (by decide)]
    exact hfmp_hi
  let w0 := nx.start.state.world
  have hw : nx.start.state.world = w0 := rfl
  step_hw_all hs hc hst hm hw
  refine cpsH_sload_w hs hc hst hm hw fun nx hs hc hst hm hw => ?_
  step_hw_all hs hc hst hm hw
  refine cpsH_branch_w hs hc hst hm hw ?_ fun nx _ hs _ _ _ _ =>
    cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
  intro nx hz hs hc hst hm hw
  have hsqrt0 : sqrtPrice w0 key = 0 := by
    change U256.and
      (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff])
      ((w0.state.get ctx.recipient).storage.get (Nat.toU256 (V4.poolBase key))) = 0 at hz
    have hzn := congrArg U256.toNat hz
    change (U256.and _ _).toNat = 0 at hzn
    rw [show Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff] = Nat.toU256 (2 ^ 160 - 1) from by decide,
      U256.toNat_and, Nat.and_comm, U256.toNat_toU256_of_lt (by decide)] at hzn
    unfold sqrtPrice slot0 sload
    rw [← hrec]
    have hb : bits ((w0.state.get ctx.recipient).storage.get (Nat.toU256 (V4.poolBase key))).toNat 0 160 =
        ((w0.state.get ctx.recipient).storage.get (Nat.toU256 (V4.poolBase key))).toNat &&&
          (2 ^ 160 - 1) := by
      unfold bits
      rw [Nat.pow_zero, Nat.div_one, Nat.and_two_pow_sub_one_eq_mod]
    exact hb.trans hzn
  dsimp only [t_10f5_c12] at hs
  dsimp only [List.set] at hst
  rw [hsqrt_eq] at hst
  step_hw_all hs hc hst hm hw
  dsimp only [List.set] at hst
  refine cpsH_callNext_w initQuiet_ok (by decide +kernel) hs hc hst hm hw
    (Qk := fun nx' mid =>
      (∃ tk, Blanc.CL.TickMath.getTickAtSqrtPrice sqrt160.toNat = some ((tk.toInt).bmod (2 ^ 24)) ∧
        mid.start.state.stack = tk ::
          (Bytes.toU256 [0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
            0x00, 0x00, 0x00, 0x00, 0x00] ::
          Nat.toU256 (V4.poolBase key) :: lpFee :: Bytes.toU256 [0xa0] ::
          Bytes.toU256 [0xdd, 0x46, 0x6e, 0x67, 0x4e, 0xa5, 0x57, 0xf5, 0x62, 0x95, 0xe2, 0xd0, 0x21,
            0x8a, 0x12, 0x5e, 0xa4, 0xb4, 0xf0, 0xf6, 0xf3, 0x30, 0x7b, 0x95, 0xf8, 0x5e, 0x61, 0x10,
            0x83, 0x8d, 0x64, 0x38] ::
          keccakBytes key.idPre ::
          (Nat.toU256 0xa0 + Bytes.toU256 [0x20]) ::
          (Nat.toU256 0xa0 + Bytes.toU256 [0x40]) ::
          (Nat.toU256 0xa0 + Bytes.toU256 [0x80]) ::
          Nat.toU256 0xa0 :: sqrt160 ::
          (Nat.toU256 0xa0 + Bytes.toU256 [0x60]) ::
          Bytes.toU256 [0x20] :: u10 :: rest) ∧
        mid.start.state.memory.ByteEq mem1) ∧
      mid.start.state.world = nx'.start.state.world)
    (fun nx' g' mid' hg' hs' hc' hst' hm' => by
      rw [show cert.prog[158]? = some t_45fc_c158 from rfl] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact ⟨(c158_spec nx' (some mid') (fun _ => True) sqrt160 (Bytes.toU256 [0x11, 0x42]) _ mem1
        hsqrt_lt hs' hst' hm').2 mid' rfl,
        hs'.world_eq_of_tree initNoWorldWrite_ok (by decide +kernel)⟩)
    fun nx' mid _ _ _ _ _ hw' _ hmctx hq hs2 => ?_
  obtain ⟨⟨tk, htick, hst158, hm158⟩, hw158⟩ := hq
  have hw : mid.start.state.world = w0 := hw158.trans hw'
  have hs := hs2
  have hc := hmctx
  have hst := hst158
  have hm := hm158
  dsimp only [t_1142_c12] at hs
  step_hw_all hs hc hst hm hw
  dsimp only [List.set] at hst
  refine cpsH_sstore_node hs hc hst hm ?_ fun nx hs hc hst hm => ?_
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · unfold SStoreKey; rw [hst]; rfl
    · rw [hw]; exact hsqrt0
    · unfold SStoreVal; rw [hst]
      dsimp only [List.tail_cons, List.headD]
      rw [packed_slot0_comm hlp24]
      exact slot0Initialized_of_packed hsp hfee hsqrt_lt htick
  · exact c12_post_sstore_spine hs hc hst hm hfmp1_lo hfmp1_hi hn

private theorem c223_beforeInit_spine {nd : Frame.Run.Node} {ctx : CallContext}
    {u1 rawSqrt sqrt160 lpFee u8 : U256} {rest : List U256} {M1 : Memory}
    (hs : SFunc.RunSpine cert nd t_12ef_c223 none) (hc : nd.start.context = ctx)
    (hrec : ctx.recipient = manager)
    (hst : nd.start.state.stack = u1 :: rawSqrt ::
      (Nat.toU256 0xa0 + Bytes.toU256 [0x20]) ::
      (Nat.toU256 0xa0 + Bytes.toU256 [0x40]) ::
      (Nat.toU256 0xa0 + Bytes.toU256 [0x80]) ::
      Nat.toU256 0xa0 :: sqrt160 ::
      (Nat.toU256 0xa0 + Bytes.toU256 [0x60]) :: lpFee :: u8 :: rest)
    (hm : nd.start.state.memory.ByteEq M1)
    (hfree1 : M1.wordAt 0x40 = Nat.toU256 0x140)
    (hkid : (M1.read 0xa0 0xa0).1 = (V4.calldataKey ctx.calldata 0).idPre)
    (hsqrt_eq : rawSqrt = sqrt160) (hsqrt_lt : sqrt160.toNat < 2 ^ 160)
    (hsp : 1 ≤ (V4.calldataKey ctx.calldata 0).tickSpacing.val ∧
      (V4.calldataKey ctx.calldata 0).tickSpacing.val ≤ 32767)
    (hfee : ((V4.calldataKey ctx.calldata 0).fee.toNat = 0x800000 ∧ lpFee = 0) ∨
      ((V4.calldataKey ctx.calldata 0).fee.toNat ≠ 0x800000 ∧
        (V4.calldataKey ctx.calldata 0).fee.toNat ≤ LPFeeLibrary.maxLPFee ∧
        lpFee.toNat = (V4.calldataKey ctx.calldata 0).fee.toNat))
    (hn : ctx.block.rules.stateGas = none) :
    SpineSegH (initializeOb (V4.calldataKey ctx.calldata 0)) (fun _ _ => False) [] nd none := by
  dsimp only [t_12ef_c223] at hs
  step_h_all
  apply cpsH_jump hs hc hst hm
  intro nx g hg hs hc hst hm
  rw [show cert.prog[146]? = some t_137a_c146 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  dsimp only [t_137a_c146] at hs
  step_h_all
  have hM1_40 : M1.wordAt (Bytes.toU256 [0x40]).toNat = Nat.toU256 0x140 := by
    rw [show (Bytes.toU256 [0x40]).toNat = 0x40 from by decide]; exact hfree1
  rw [hM1_40] at hst hm
  obtain ⟨hm2_w0, hm2_w20, hm2_ag⟩ := packet9_mem_props (by decide) (by decide) hm
  have hm2_sz : (nx.start.state.memory.wordAt 0x140).toNat = 0xe4 := by
    rw [show (0x140 : Nat) = (Nat.toU256 0x140).toNat from by decide, hm2_w0]; decide
  have hm2_sel : (nx.start.state.memory.read 0x160 4).1 = [0xdc, 0x98, 0x35, 0x4e] := by
    rw [show (0x160 : Nat) = (Nat.toU256 0x140 + Bytes.toU256 [0x20]).toNat from by decide, hm2_w20]
    decide
  obtain ⟨mem2, hm2_eq, hmem2_sz, hmem2_sel, hmem2_ag⟩ :
      ∃ mem2 : Memory, nx.start.state.memory.ByteEq mem2 ∧
        (mem2.wordAt 0x140).toNat = 0xe4 ∧
        (mem2.read 0x160 4).1 = [0xdc, 0x98, 0x35, 0x4e] ∧
        mem2.AgreeOn 0xa0 0x140 M1 :=
    ⟨nx.start.state.memory, Memory.byteEq_refl _, hm2_sz, hm2_sel,
      hm2_ag.mono (by decide) (Nat.le_refl _)⟩
  have hm := hm2_eq
  refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
    (fun nx' g' mid5 hg' hs' hc' hst' hm' => by
      rw [show cert.prog[138]? = some t_2e2e_c138 from rfl] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact (c138_spec (P := fun _ => True) hs' hc' hst' hm').2 mid5 rfl)
    fun nx' mid5 _ _ _ _ _ _ hmctx5 hq5 hs6 => ?_
  obtain ⟨hst138, hm138, _, _⟩ := hq5
  have hs := hs6
  have hc := hmctx5
  have hst := hst138
  have hm := hm138
  dsimp only [t_12aa_c146] at hs
  step_h_all
  dsimp only [List.set] at hst
  set mem3 := mem2.write 0x40
    (Nat.toU256 0x140 + ((Bytes.toU256 [0x01, 0x04] + 0x1f) &&& Nat.toU256 (2 ^ 256 - 32))).toBytes
  have hm3_40_val : mem3.wordAt 0x40 = Nat.toU256 0x260 := by
    dsimp only [mem3]; rw [Memory.wordAt_write_self]; decide
  have hm3_sz : (mem3.wordAt 0x140).toNat = 0xe4 := by
    dsimp only [mem3]
    rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega)), hmem2_sz]
  have hm3_sel : (mem3.read 0x160 4).1 = [0xdc, 0x98, 0x35, 0x4e] := by
    have hag3 : mem3.AgreeOn 0x160 0x164 mem2 := by
      dsimp only [mem3]
      exact Memory.agreeOn_write_of_disjoint _ _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega))
    rw [Memory.read_eq_of_agreeOn hag3, hmem2_sel]
  have hm3_ag : mem3.AgreeOn 0xa0 0x140 M1 := by
    have hag3 : mem3.AgreeOn 0xa0 0x140 mem2 := by
      dsimp only [mem3]
      exact Memory.agreeOn_write_of_disjoint _ _ _ _ _ (Or.inl (by rw [U256.length_toBytes]; omega))
    exact hag3.trans hmem2_ag
  refine cpsH_call139 (selBytes := [0xdc, 0x98, 0x35, 0x4e]) hs hc hst hm hn
    (by rw [show (Nat.toU256 0x140).toNat = 0x140 from by decide, hm3_sz]; decide)
    (by rw [show (Nat.toU256 0x140).toNat = 0x140 from by decide, hm3_sz]; decide)
    (by rw [hm3_40_val]; decide) (by rw [hm3_40_val]; decide)
    (by rw [show (Nat.toU256 0x140 + Bytes.toU256 [0x20]).toNat = 0x160 from by decide]; exact hm3_sel)
    (fun _ sp hsp hv hsel => Or.inl ⟨rfl, sp, hsp, hv, by rw [hsel]; exact selBeforeInit_eq.symm⟩)
    fun mid6 rv hs7 hc7 hst7 hag7 h40_7 h65_7 => ?_
  have hlt65 : (mem3.wordAt 0x40).toNat < 2 ^ 65 := by rw [hm3_40_val]; decide
  have hlt161 := h65_7 hlt65
  have hs := hs7
  have hc := hc7
  have hst := hst7
  have hm : mid6.start.state.memory.ByteEq mid6.start.state.memory := Memory.byteEq_refl _
  dsimp only [t_1390_c146] at hs
  step_h_all
  apply cpsH_jump hs hc hst hm
  intro nx g hg hs hc hst hm
  rw [show cert.prog[15]? = some t_12e9_c15 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  dsimp only [t_12e9_c15] at hs
  step_h_all
  apply cpsH_jump hs hc hst hm
  intro nx g hg hs hc hst hm
  rw [show cert.prog[12]? = some t_10c4_c12 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  exact c12_init_spine hs hc hrec hst hm
    ((hag7.mono (by decide) (by decide)).trans hm3_ag)
    hkid (Nat.le_trans (by decide) h40_7) hlt161
    hsqrt_eq hsqrt_lt hsp hfee hn

private theorem c223_init_spine {nd : Frame.Run.Node} {ctx : CallContext} {sel : U256}
    {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_0f96_c223 none) (hc : nd.start.context = ctx)
    (hrec : ctx.recipient = manager)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq mem)
    (hfmp0 : mem.wordAt 0x40 = Nat.toU256 0xa0)
    (hn : ctx.block.rules.stateGas = none) :
    SpineSegH (initializeOb (V4.calldataKey ctx.calldata 0)) (fun _ _ => False) [] nd none := by
  let key := V4.calldataKey ctx.calldata 0
  dsimp only [t_0f96_c223] at hs
  step_h_all
  apply cpsH_branch hs hc hst hm
  swap
  · intro nx _ hs _ _ _
    exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
  intro nx _ hs hc hst hm
  dsimp only [t_0f9c_c223] at hs
  step_h_all
  apply cpsH_branch hs hc hst hm
  swap
  · intro nx _ hs _ _ _
    exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
  intro nx _ hs hc hst hm
  dsimp only [t_0fc6_c223] at hs
  step_h_all
  refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
    (fun nx' g' mid hg' hs' hc' hst' hm' => by
      rw [show cert.prog[133]? = some t_2e81_c133 from rfl] at hg'
      obtain ⟨rfl⟩ := Option.some.inj hg'
      exact (c133_spec (P := fun _ => True) hs' hc' hst' hm' (by rw [hfmp0]; decide)).2 _ rfl)
    fun nx' mid _ _ _ _ _ _ hmctx hq hs2 => ?_
  obtain ⟨hst133, hm133, _, _, hw0, hw1, hw2, hw3, hw4⟩ := hq
  rw [hfmp0] at hst133 hm133
  obtain ⟨hk0, hk1, hk2, hk3, hk4, hfree1⟩ := c133_words hm133
  clear hm133
  let M1 := mid.start.state.memory
  have hkid : (M1.read 0xa0 0xa0).1 = key.idPre := by
    rw [Memory.read_five_words_eq _ 0xa0 hk0 hk1 hk2 hk3 hk4]
    exact idPre_of_words hw0 hw1 hw2 hw3 hw4
  have hc := hmctx
  have hs := hs2
  have hst := hst133
  have hm : mid.start.state.memory.ByteEq M1 := Memory.byteEq_refl M1
  dsimp only [t_0fce_c223] at hs
  step_h_all
  apply cpsH_branch hs hc hst hm
  · intro nx hsqrt_z hs hc hst hm
    have hsqrt_eq : calldataWord ctx.calldata (Bytes.toU256 [0xa4]).toNat =
        (calldataWord ctx.calldata (Bytes.toU256 [0xa4]).toNat).and
          (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
            0xff, 0xff, 0xff, 0xff]) :=
      c133_spec_u256_sub_eq_zero hsqrt_z
    have hsqrt_lt : ((calldataWord ctx.calldata (Bytes.toU256 [0xa4]).toNat).and
        (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff])).toNat < 2 ^ 160 := by
      rw [U256.toNat_and, show (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff]).toNat = 2 ^ 160 - 1 from by decide]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    dsimp only [t_0ff1_c223] at hs
    step_h_all
    refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
      (fun nx' g' mid2 hg' hs' hc' hst' hm' => by
        rw [show cert.prog[135]? = some t_350f_c135 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact (mem_byteEq_of_noMemWriteOnRetEntry (k := 135) (by decide +kernel) hg' hs').trans hm')
      fun nx' mid2 e he _ _ _ hstk hmctx2 hm135 hs3 => ?_
    have he' : cert.entries[135]? = some ⟨0x350f, [.ret], 0⟩ := rfl
    rw [he'] at he
    obtain ⟨rfl⟩ := Option.some.inj he
    obtain ⟨ws, hws, hst135⟩ := hstk
    rw [List.length_eq_zero_iff.mp hws, List.nil_append] at hst135
    have hs := hs3
    have hc := hmctx2
    have hst := hst135
    have hm := hm135
    dsimp only [t_0ff8_c223] at hs
    step_h_all
    apply cpsH_branch hs hc hst hm
    swap
    · intro nx _ hs _ _ _
      exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
    intro nx hts_hi hs hc hst hm
    dsimp only [t_100c_c223] at hs
    step_h_all
    apply cpsH_branch hs hc hst hm
    swap
    · intro nx _ hs _ _ _
      exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
    intro nx hts_lo hs hc hst hm
    have hts_word : (Bytes.toU256 [2]).signextend
        (M1.wordAt (Nat.toU256 0xa0 + Bytes.toU256 [0x60]).toNat) =
        calldataWord ctx.calldata 100 := by
      rw [show (Nat.toU256 0xa0 + Bytes.toU256 [0x60]).toNat = 0x100 from by decide, hk3]
      change U256.signextend 2 (calldataWord ctx.calldata 100) = calldataWord ctx.calldata 100
      exact hw3
    have hts_le : (calldataWord ctx.calldata 100).toInt ≤ 32767 := by
      rw [hts_word] at hts_hi
      have h := Int.not_lt.mp (U256.sgtCheck_eq_zero_iff.mp hts_hi)
      rwa [show (Bytes.toU256 [0x7f, 0xff]).toInt = 32767 from by decide] at h
    have hts_ge : 1 ≤ (calldataWord ctx.calldata 100).toInt := by
      rw [hts_word] at hts_lo
      have h := Int.not_lt.mp (U256.sltCheck_eq_zero_iff.mp hts_lo)
      rwa [show (Bytes.toU256 [1]).toInt = 1 from by decide] at h
    have hsp : 1 ≤ key.tickSpacing.val ∧ key.tickSpacing.val ≤ 32767 := by
      rw [show key.tickSpacing.val = (calldataWord ctx.calldata 100).toInt from
        calldataKey_tickSpacing_val ctx.calldata hw3]
      exact ⟨hts_ge, hts_le⟩
    dsimp only [t_101a_c223] at hs
    step_h_all
    apply cpsH_branch hs hc hst hm
    swap
    · intro nx _ hs _ _ _
      exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
    intro nx _ hs hc hst hm
    dsimp only [t_1058_c223] at hs
    step_h_all
    refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
      (fun nx' g' mid3 hg' hs' hc' hst' hm' => by
        rw [show cert.prog[144]? = some t_39b7_c144 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact c144_spec hs' hc' hst' hm')
      fun nx' mid3 _ _ _ _ _ _ hmctx3 hq3 hs4 => ?_
    obtain ⟨⟨rv144, hst144⟩, hm144⟩ := hq3
    have hs := hs4
    have hc := hmctx3
    have hst := hst144
    have hm := hm144
    dsimp only [t_108c_c223] at hs
    step_h_all
    apply cpsH_branch hs hc hst hm
    swap
    · intro nx _ hs _ _ _
      exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)
    intro nx _ hs hc hst hm
    dsimp only [t_1092_c223] at hs
    step_h_all
    refine cpsH_callNext entriesQuietH_ok (by decide +kernel) hs hc hst hm
      (fun nx' g' mid4 hg' hs' hc' hst' hm' => by
        rw [show cert.prog[145]? = some t_3a75_c145 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact c145_spec hs' hc' hst' hm' (by
          apply U256.toNat_inj
          change (U256.and (U256.and (M1.wordAt (Nat.toU256 0xa0 + Bytes.toU256 [0x40]).toNat)
            (Bytes.toU256 [0xff, 0xff, 0xff])) (Nat.toU256 0xffffff)).toNat =
            (U256.and (M1.wordAt (Nat.toU256 0xa0 + Bytes.toU256 [0x40]).toNat)
              (Bytes.toU256 [0xff, 0xff, 0xff])).toNat
          rw [show Bytes.toU256 [0xff, 0xff, 0xff] = Nat.toU256 0xffffff from by decide]
          simp only [U256.toNat_and, Nat.and_assoc, Nat.and_self]))
      fun nx' mid4 _ _ _ _ _ _ hmctx4 hq4 hs5 => ?_
    obtain ⟨lpFee, hst145, hm145, hfee_cond⟩ := hq4
    have hfee : (key.fee.toNat = 0x800000 ∧ lpFee = 0) ∨
        (key.fee.toNat ≠ 0x800000 ∧ key.fee.toNat ≤ LPFeeLibrary.maxLPFee ∧
          lpFee.toNat = key.fee.toNat) := by
      have hfword : ((M1.wordAt (Nat.toU256 0xa0 + Bytes.toU256 [0x40]).toNat).and
          (Bytes.toU256 [0xff, 0xff, 0xff])) &&& Nat.toU256 0xffffff =
          Nat.toU256 key.fee.toNat := by
        rw [show (Nat.toU256 0xa0 + Bytes.toU256 [0x40]).toNat = 0xe0 from by decide, hk2]
        apply U256.toNat_inj
        change (U256.and (U256.and (calldataWord ctx.calldata 68) (Bytes.toU256 [0xff, 0xff, 0xff]))
          (Nat.toU256 0xffffff)).toNat = (Nat.toU256 key.fee.toNat).toNat
        rw [U256.toNat_and, U256.toNat_and,
          show (Bytes.toU256 [0xff, 0xff, 0xff]).toNat = 0xffffff from by decide,
          U256.toNat_toU256_of_lt (by decide), Nat.and_assoc, Nat.and_self,
          show (calldataWord ctx.calldata 68).toNat &&& 0xffffff =
            (calldataWord ctx.calldata 68).toNat % 2 ^ 24 from by
              rw [show 0xffffff = 2 ^ 24 - 1 from by decide]
              exact Nat.and_two_pow_sub_one_eq_mod _ 24]
        have hfee_lt256 : key.fee.toNat < 2 ^ 256 := Nat.lt_trans key.fee.isLt (by decide)
        rw [← calldataKey_fee_toNat ctx.calldata, U256.toNat_toU256_of_lt hfee_lt256]
      have hfee_toNat : (Nat.toU256 key.fee.toNat).toNat = key.fee.toNat :=
        U256.toNat_toU256_of_lt (Nat.lt_trans key.fee.isLt (by decide))
      rw [hfword] at hfee_cond
      change (Nat.toU256 key.fee.toNat).toNat = 0x800000 ∧ lpFee = 0 ∨
        (Nat.toU256 key.fee.toNat).toNat ≠ 0x800000 ∧
          (Nat.toU256 key.fee.toNat).toNat ≤ LPFeeLibrary.maxLPFee ∧
          lpFee = Nat.toU256 key.fee.toNat at hfee_cond
      rw [hfee_toNat] at hfee_cond
      rcases hfee_cond with ⟨h0, rfl⟩ | ⟨hne, hmax, rfl⟩
      · exact Or.inl ⟨h0, rfl⟩
      · exact Or.inr ⟨hne, hmax, hfee_toNat⟩
    have hs := hs5
    have hc := hmctx4
    have hst := hst145
    have hm := hm145
    dsimp only [t_10a1_c223] at hs
    dsimp only [List.drop, List.set, List.length] at hst
    step_h_all
    dsimp only [List.set] at hst
    apply cpsH_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      exact c12_init_spine hs hc hrec hst hm ((Memory.byteEq_refl M1).agreeOn 0xa0 0x140) hkid
        (by rw [hfree1]; decide) (by rw [hfree1]; decide)
        hsqrt_eq hsqrt_lt hsp hfee hn
    · intro nx _ hs hc hst hm
      dsimp only [t_12e0_c223] at hs
      step_h_all
      apply cpsH_branch hs hc hst hm
      · intro nx _ hs hc hst hm
        dsimp only [t_12e9_c15] at hs
        step_h_all
        apply cpsH_jump hs hc hst hm
        intro nx g hg hs hc hst hm
        rw [show cert.prog[12]? = some t_10c4_c12 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact c12_init_spine hs hc hrec hst hm ((Memory.byteEq_refl M1).agreeOn 0xa0 0x140) hkid
          (by rw [hfree1]; decide) (by rw [hfree1]; decide)
          hsqrt_eq hsqrt_lt hsp hfee hn
      · intro nx _ hs hc hst hm
        exact c223_beforeInit_spine hs hc hrec hst hm hfree1 hkid hsqrt_eq hsqrt_lt hsp hfee hn
  · intro nx _ hs _ _ _
    exact cpsH_quiet entriesQuietH_ok (by decide +kernel) hs (fun _ h => by cases h)

/-- Any `initialize(PoolKey,uint160)` manager execution obeys `SpineHist (initializeOb key) [] F`. -/
theorem initialize_spineHist {F : Frame.Run.Node} {ex : Frame.Exit}
    (codeEq : F.start.context.code = managerCode) (entered : F.start.Entered)
    (hrec : F.start.context.recipient = manager)
    (hn : F.start.context.block.rules.stateGas = none)
    (exitEq : F.exit = .ok ex) (stops : Stops ex)
    (hsel : calldataSelector F.start.context.calldata = selInitialize) :
    SpineHist (initializeOb (V4.calldataKey F.start.context.calldata 0)) [] F := by
  rcases F with ⟨r, out, run⟩
  obtain rfl : out = .ok ex := exitEq
  obtain ⟨f, found, spine⟩ := lift_sound_spine cert_check (cert_law _)
    (codeEq.trans code_eq_managerCode.symm) entered.pc stops run
  rw [show cert.prog[0]? = some t_0000_c0 from rfl, Option.some.injEq] at found
  subst f
  have hword := calldataWord_shr_of_selector (hsel.trans selInitialize_eq) (by decide)
  refine (manager_dispatch_spine hword (by decide)
    (show (findSelector (Nat.toU256 0x6276cbbe) 32 c0_dispatch_head).map Subtype.val = some 223 by
      decide +kernel)
    spine rfl entered.stack (Memory.ByteEq.refl _)
    fun _ _ found hs hc hst hm => ?_).spineHist
  rw [show cert.prog[223]? = some t_0f96_c223 from rfl, Option.some.injEq] at found
  subst found
  exact c223_init_spine hs hc hrec hst hm
    (by rw [Memory.wordAt_write_self]; decide) hn

end Blanc.Lift.UniswapV4.PoolManager
