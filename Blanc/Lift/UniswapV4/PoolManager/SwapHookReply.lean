import Blanc.Chain.AddrWords
import Blanc.Lift.UniswapV4.PoolManager.SwapBeforeHook

/-! # The signed amount returned by the beforeSwap hook decoder -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.CL Blanc.Lift.WordBits

private theorem replyReturn {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext}
    {M : Memory} {x ret fee delta amount : U256} {rest : List U256} {P Q : Frame.Run.Node → Prop}
    (hs : SFunc.RunSpine cert nd t_3c8b_c56 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: ret :: fee :: delta :: amount :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid, endN = some mid → mid.start.state.stack = fee :: delta :: amount :: rest →
      mid.start.state.memory.ByteEq M → Q mid) : SpineSeg P Q nd endN := by
  dsimp only [t_3c8b_c56] at hs
  step_cps_all
  refine cps_jump hs hc hst hm ?_
  intro nx g hg hs hc hst hm
  rw [show cert.prog[54]? = some t_3b77_c54 from rfl] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  dsimp only [t_3b77_c54] at hs
  step_cps_all
  exact cps_ret hs hst hm (fun mid he _ st mem => k mid he st mem)

private theorem replyGuard {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext}
    {M : Memory} {bad ret fee delta amount : U256} {rest : List U256} {P Q : Frame.Run.Node → Prop}
    (hs : SFunc.RunSpine cert nd t_3cbf_c57 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = bad :: ret :: fee :: delta :: amount :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid, endN = some mid → bad = 0 → mid.start.state.stack = fee :: delta :: amount :: rest →
      mid.start.state.memory.ByteEq M → Q mid) : SpineSeg P Q nd endN := by
  dsimp only [t_3cbf_c57] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx good hs hc hst hm
    dsimp only [t_3cc4_c57] at hs
    step_cps_all
    refine cps_jump hs hc hst hm ?_
    intro nx g hg hs hc hst hm
    rw [show cert.prog[56]? = some t_3c8b_c56 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact replyReturn hs hc hst hm fun mid he st mem => k mid he good st mem
  · intro nx _ hs hc hst hm
    dsimp only [t_3cc9_c57] at hs
    step_cps_all
    cases endN with
    | none => exact cps_last hs
    | some _ => exact (cps_last_some_false hs).elim

/-- A nonzero specified delta is added with the checked signed operation. On either
swap direction the return guard rules out a change of sign across zero. -/
theorem beforeSwap_adjusted_amount {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext}
    {M : Memory} {specified ret fee delta amount : U256} {rest : List U256} {P : Frame.Run.Node → Prop}
    (hs : SFunc.RunSpine cert nd t_3ca9_c55 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = specified :: ret :: fee :: delta :: amount :: rest)
    (hm : nd.start.state.memory.ByteEq M) (nz : specified.toInt ≠ 0) :
    SpineSeg P (fun mid => ∃ adjusted : U256, beforeSwapAmount amount.toInt specified.toInt = some adjusted.toInt ∧
      mid.start.state.stack = fee :: delta :: adjusted :: rest ∧ mid.start.state.memory.ByteEq M) nd endN := by
  dsimp only [t_3ca9_c55] at hs
  step_cps_all
  norm_stack hst
  refine cps_callNext hs hc hst hm (fun nx g ek hg run hc stack mem => by
    rw [show cert.prog[173]? = some t_3b29_c173 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact c173_spec run hc stack mem) ?_
  intro nx mid e he _ _ _ _ hc post hs
  obtain ⟨adjusted, addOk, hst, hm⟩ := post
  dsimp only [t_3cb5_c55] at hs
  step_cps_all
  norm_stack hst
  apply cps_branch hs hc hst hm
  · intro nx neg hs hc hst hm
    dsimp only [t_3cbc_c55] at hs
    iterate 3 step_cps
    refine replyGuard hs hc hst hm ?_
    intro mid _ same st mem
    have orig := U256.sltCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp neg)
    have adj := U256.sgtCheck_eq_zero_iff.mp same
    rw [toInt_zero] at orig adj
    refine ⟨adjusted, ?_, st, mem⟩
    simp only [beforeSwapAmount, ite_eq_right nz, addOk, ite_eq_left orig, ite_eq_right adj]
  · intro nx nonneg hs hc hst hm
    dsimp only [t_3cf1_c55] at hs
    step_cps_all
    refine cps_jump hs hc hst hm ?_
    intro nx g hg hs hc hst hm
    rw [show cert.prog[57]? = some t_3cbf_c57 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    refine replyGuard hs hc hst hm ?_
    intro mid _ same st mem
    have orig := U256.sltCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp nonneg)
    have adj := U256.sltCheck_eq_zero_iff.mp same
    rw [toInt_zero] at orig adj
    refine ⟨adjusted, ?_, st, mem⟩
    simp only [beforeSwapAmount, ite_eq_right nz, addOk, ite_eq_right orig,
      ite_eq_right adj]


private def replySpecifiedWord (x : U256) : U256 :=
  U256.signextend (Bytes.toU256 [15]) (x.arithmeticShiftRight (Bytes.toU256 [128]).toNat)

private theorem replySpecified_value (x : U256) :
    (replySpecifiedWord x).toInt = wrapI 128 (Blanc.Chain.bits x.toNat 128 128) := by
  obtain ⟨lo, hi⟩ := toInt_sar128_bounds x
  rw [replySpecifiedWord, toInt_sx15, bmod_eq_self (k := 128) (by decide) lo hi, wrapI128_high]
  rfl

/-- The returns-delta permission selects the second reply word. Its high signed half is
the only change to the specified amount, and the full delta word is preserved for the caller. -/
theorem beforeSwap_returnDelta {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext}
    {M : Memory} {hook reply ret fee amount : U256} {rest : List U256} {P : Frame.Run.Node → Prop}
    (hs : SFunc.RunSpine cert nd t_3c83_c55 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = hook :: reply :: ret :: fee :: 0 :: amount :: rest)
    (hm : nd.start.state.memory.ByteEq M) :
    let raw := M.wordAt (Bytes.toU256 [64] + reply).toNat
    let off := (Bytes.toU256 [8]).and hook = 0
    let expected := if off then some amount.toInt else beforeSwapAmount amount.toInt
      (wrapI 128 (Blanc.Chain.bits raw.toNat 128 128))
    let delta := if off then 0 else raw
    SpineSeg P (fun mid => ∃ adjusted : U256, expected = some adjusted.toInt ∧
      mid.start.state.stack = fee :: delta :: adjusted :: rest ∧ mid.start.state.memory.ByteEq M) nd endN := by
  intro raw off expected delta
  dsimp only [t_3c83_c55] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx disabled hs hc hst hm
    refine replyReturn hs hc hst hm ?_
    intro mid _ st mem
    exact ⟨amount, ite_eq_left disabled, by simpa only [delta, off, ite_eq_left disabled] using st, mem⟩
  · intro nx enabled hs hc hst hm
    dsimp only [t_3c94_c55] at hs
    step_cps_all
    norm_stack hst
    apply cps_branchTo hs hc hst hm
    · intro nx nz hs hc hst hm
      have ne : (replySpecifiedWord raw).toInt ≠ 0 :=
        fun e => (U256.eqCheck_eq_zero_iff.mp nz) (U256.toInt_inj e)
      obtain ⟨stores, post⟩ := beforeSwap_adjusted_amount (P := P) hs hc hst hm ne
      refine ⟨stores, fun mid he => ?_⟩
      obtain ⟨a, model, st, mem⟩ := post mid he
      refine ⟨a, ?_, by simpa only [delta, off, ite_eq_right enabled] using st, mem⟩
      rw [show expected = _ from ite_eq_right enabled, ← replySpecified_value]
      exact model
    · intro nx g zero hg hs hc hst hm
      rw [show cert.prog[56]? = some t_3c8b_c56 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      have zeroW : replySpecifiedWord raw = 0 := U256.eqCheck_ne_zero_iff.mp zero
      refine replyReturn hs hc hst hm ?_
      intro mid _ st mem
      refine ⟨amount, ?_, by simpa only [delta, off, ite_eq_right enabled] using st, mem⟩
      rw [show expected = _ from ite_eq_right enabled, ← replySpecified_value, zeroW]
      exact ite_eq_left rfl



private theorem dynamicFeeWord (w : U256) :
    Bytes.toU256 [0x80,0,0] = (Bytes.toU256 [255,255,255]).and w ↔ w.toNat % 2^24 = 0x800000 := by
  have masked : ((Bytes.toU256 [255,255,255]).and w).toNat = w.toNat % 2^24 := by
    rw [U256.toNat_and, show (Bytes.toU256 [255,255,255]).toNat = 2^24 - 1 by decide, Nat.and_comm,
      Nat.and_two_pow_sub_one_eq_mod]
  constructor
  · intro h
    rw [← masked, ← h]
    decide
  · intro h
    exact U256.toNat_inj _ _ (by rw [masked, h]; decide)

/-- The callback decoder requires a 96-byte reply. A dynamic-fee pool takes the override
from the third word; every pool decodes the specified amount according to the permission bit. -/
theorem beforeSwap_decodeReply {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext}
    {M : Memory} {reply hook key ret amount : U256} {rest : List U256} {P : Frame.Run.Node → Prop}
    (hs : SFunc.RunSpine cert nd t_3c66_c202 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = reply :: hook :: key :: ret :: 0 :: 0 :: amount :: rest)
    (hm : nd.start.state.memory.ByteEq M) :
    let raw := M.wordAt (Bytes.toU256 [64] + reply).toNat
    let feeWord := M.wordAt (reply + Bytes.toU256 [96]).toNat
    let keyFee := (M.wordAt (Bytes.toU256 [64] + key).toNat).toNat % 2^24
    let off := (Bytes.toU256 [8]).and hook = 0
    let expected := if off then some amount.toInt else beforeSwapAmount amount.toInt
      (wrapI 128 (Blanc.Chain.bits raw.toNat 128 128))
    let delta := if off then 0 else raw
    SpineSeg P (fun mid => (M.wordAt reply.toNat).toNat = 96 ∧ ∃ fee adjusted : U256,
      fee.toNat % 2^24 = beforeSwapFeeOverride keyFee feeWord.toNat ∧ expected = some adjusted.toInt ∧
      mid.start.state.stack = fee :: delta :: adjusted :: rest ∧ mid.start.state.memory.ByteEq M) nd endN := by
  intro raw feeWord keyFee off expected delta
  dsimp only [t_3c66_c202] at hs
  step_cps_all
  norm_stack hst
  apply cps_branch hs hc hst hm
  · intro nx len hs hc hst hm
    have length : (M.wordAt reply.toNat).toNat = 96 := by
      rw [c133_spec_u256_sub_eq_zero len]
      decide
    have finish {node : Frame.Run.Node} {fee : U256} (run : SFunc.RunSpine cert node t_3c83_c55 endN)
        (ctxEq : node.start.context = ctx)
        (stack : node.start.state.stack = hook :: reply :: ret :: fee :: 0 :: amount :: rest)
        (mem : node.start.state.memory.ByteEq M)
        (feeEq : fee.toNat % 2^24 = beforeSwapFeeOverride keyFee feeWord.toNat) :
        SpineSeg P (fun mid => (M.wordAt reply.toNat).toNat = 96 ∧ ∃ fee adjusted : U256,
          fee.toNat % 2^24 = beforeSwapFeeOverride keyFee feeWord.toNat ∧ expected = some adjusted.toInt ∧
          mid.start.state.stack = fee :: delta :: adjusted :: rest ∧ mid.start.state.memory.ByteEq M) node endN := by
      obtain ⟨stores, post⟩ := beforeSwap_returnDelta (P := P) run ctxEq stack mem
      refine ⟨stores, fun mid he => ?_⟩
      obtain ⟨adj, value, st, mem⟩ := post mid he
      exact ⟨length, fee, adj, feeEq, value, st, mem⟩
    dsimp only [t_3c71_c202] at hs
    step_cps_all
    apply cps_branch hs hc hst hm
    · intro nx static hs hc hst hm
      have neq : keyFee ≠ 0x800000 := fun he => (U256.eqCheck_eq_zero_iff.mp static) ((dynamicFeeWord _).2 he)
      exact finish hs hc hst hm (by simp only [beforeSwapFeeOverride, LPFeeLibrary.isDynamicFee,
        beq_iff_eq, ite_eq_right neq]; decide)
    · intro nx dynamic hs hc hst hm
      have eq : keyFee = 0x800000 := (dynamicFeeWord _).1 (U256.eqCheck_ne_zero_iff.mp dynamic)
      dsimp only [t_3cf9_c202] at hs
      step_cps_all
      norm_stack hst
      refine cps_jump hs hc hst hm ?_
      intro nx g hg hs hc hst hm
      rw [show cert.prog[55]? = some t_3c83_c55 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact finish hs hc hst hm (by simp only [beforeSwapFeeOverride, LPFeeLibrary.isDynamicFee,
        beq_iff_eq, ite_eq_left eq]; rfl)
  · intro nx _ hs hc hst hm
    dsimp only [t_3d05_c202] at hs
    step_cps_all
    cases endN with
    | none => exact cps_last hs
    | some _ => exact (cps_last_some_false hs).elim


/-- Each complete word of the recorded reply buffer is the same word read by the
history-level callback specification. -/
theorem HookReplyImage.word {M : Memory} {p : Nat} {out : Bytes} (image : HookReplyImage M p out)
    (i : Nat) (fit : 32 * i + 32 ≤ out.length) :
    (M.wordAt (p + 32 + 32 * i)).toNat = Blanc.Chain.replyWord out i := by
  let base := p + 32
  let off := 32 * i
  let tail := out.length - (off + 32)
  have len : off + (32 + tail) = out.length := by dsimp only [off, tail]; omega
  have split : out = (M.read base off).1 ++ ((M.read (base + off) 32).1 ++
      (M.read (base + off + 32) tail).1) := by
    rw [← Memory.read_append, ← Memory.read_append, len]
    exact image.bytes.symm
  unfold Blanc.Chain.replyWord
  rw [split, List.drop_left' (Memory.read_length M base off), List.append_assoc,
    List.take_left' (Memory.read_length M (base + off) 32)]
  rfl

private theorem hookDeltaBit (a : Address) :
    (Bytes.toU256 [8]).and a.toU256 = 0 ↔ V4.hookHas a V4.beforeSwapReturnsDeltaBit = false := by
  have bit : a.toU256.toNat.testBit 3 = V4.hookHas a V4.beforeSwapReturnsDeltaBit := by
    rw [Blanc.Chain.addressWord_toNat, Nat.testBit_eq_decide_div_mod_eq]
    rfl
  have value : ((Bytes.toU256 [8]).and a.toU256).toNat =
      8 * (V4.hookHas a V4.beforeSwapReturnsDeltaBit).toNat := by
    rw [U256.toNat_and, show (Bytes.toU256 [8]).toNat = 2^3 by decide, Nat.two_pow_and, bit]
    rfl
  constructor
  · intro h
    rw [h, U256.toNat_zero] at value
    cases he : V4.hookHas a V4.beforeSwapReturnsDeltaBit
    · rfl
    · rw [he] at value
      contradiction
  · intro h
    apply U256.toNat_inj
    rw [value, h]
    rfl


/-- After the hook returns, the deployed decoder supplies exactly the swap parameters
computed from that child's reply and the manager's original calldata. -/
theorem beforeSwap_reply_params {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext}
    {M : Memory} {reply keyPtr ret amount : U256} {key : V4.PoolKey} {sp : Blanc.Chain.Spawn}
    {out cd : Bytes} {rest : List U256} {P : Frame.Run.Node → Prop}
    (hs : SFunc.RunSpine cert nd t_3c66_c202 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = reply :: key.hooks.toU256 :: keyPtr :: ret :: 0 :: 0 :: amount :: rest)
    (hm : nd.start.state.memory.ByteEq M) (image : HookReplyImage M reply.toNat out)
    (response : Blanc.Chain.replyBytes? sp.result = some out) (fit : reply.toNat + 96 < 2^256)
    (keyFee : (M.wordAt (Bytes.toU256 [64] + keyPtr).toNat).toNat % 2^24 = key.fee.val)
    (original : amount.toNat = Blanc.Chain.calldataWord cd 6) :
    SpineSeg P (fun mid => out.length = 96 ∧ ∃ fee delta adjusted : U256,
      V4.swapParams cd key (some sp.result) = some ⟨adjusted.toInt, decide (Blanc.Chain.calldataWord cd 5 ≠ 0),
        Blanc.Chain.bits (Blanc.Chain.calldataWord cd 7) 0 160, fee.toNat % 2^24⟩ ∧
      delta.toNat = (if V4.hookHas key.hooks V4.beforeSwapReturnsDeltaBit then Blanc.Chain.replyWord out 1 else 0) ∧
      mid.start.state.stack = fee :: delta :: adjusted :: rest ∧ mid.start.state.memory.ByteEq M) nd endN := by
  obtain ⟨stores, post⟩ := beforeSwap_decodeReply (P := P) hs hc hst hm
  refine ⟨stores, fun mid he => ?_⟩
  obtain ⟨len, fee, adj, feeEq, expected, st, mem⟩ := post mid he
  have size := image.length.symm.trans len
  have w1 := image.word 1 (by omega)
  have w2 := image.word 2 (by omega)
  have r1 : (Bytes.toU256 [64] + reply).toNat = reply.toNat + 32 + 32 * 1 := by
    rw [U256.add_comm, addrB (n := 64) (by decide) (by omega)]
  have r2 : (reply + Bytes.toU256 [96]).toNat = reply.toNat + 32 + 32 * 2 := by
    rw [addrB (n := 96) (by decide) fit]
  have aI : wrapI 256 (Blanc.Chain.calldataWord cd 6) = amount.toInt := by
    rw [← original, wrapI_eq_bmod (by decide), toInt_eq_encode,
      BitVec.toInt_eq_toNat_bmod, Jaune.WordRepresentation.encode_toNat]
  rw [keyFee, r2, w2] at feeEq
  refine ⟨size, fee, _, adj, ?_, ?_, st, mem⟩
  · simp only [V4.swapParams, response, aI, ← feeEq]
    simp only [hookDeltaBit, r1, w1] at expected
    cases flag : V4.hookHas key.hooks V4.beforeSwapReturnsDeltaBit <;>
      simp only [flag, Bool.false_eq_true, Bool.true_eq_false, if_true, if_false] at expected ⊢ <;>
      rw [expected] <;> rfl
  · simp only [hookDeltaBit]
    cases flag : V4.hookHas key.hooks V4.beforeSwapReturnsDeltaBit
    · simp only [if_true, Bool.false_eq_true, if_false, U256.toNat_zero]
    · simpa only [Bool.true_eq_false, if_false, if_true, r1] using w1


end Blanc.Lift.UniswapV4.PoolManager
