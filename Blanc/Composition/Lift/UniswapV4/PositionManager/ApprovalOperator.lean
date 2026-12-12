import Blanc.Composition.Lift.UniswapV4.PositionManager.ApprovalWalk

/-! # The bytes of `setApprovalForAll` hash the actual frame caller -/

namespace Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk

open Jaune Blanc.Lift Blanc.Chain
open ApprovalSites

/-- The key binds the caller and the operator in argument zero. When the call data's
flag (its second argument word, at byte 36) is zero, the word stored has a zero low byte: the
store names no operator. -/
def OperatorWrite (F w : Frame.Run.Node) : Prop :=
  ∃ operator : Address,
    F.start.context.caller.toU256.toBytes ++ (5 : U256).toBytes ∈
      (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)) ∧
    operator.toU256.toBytes ++ (keccakTwoWords F.start.context.caller.toU256 5).toBytes ∈
      (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)) ∧
    SStoreKey w = keccakTwoWords operator.toU256 (keccakTwoWords F.start.context.caller.toU256 5) ∧
    (Bytes.toU256 (F.start.context.calldata.sliceD 36 32 0) = 0 → (SStoreVal w).toNat % 2 ^ 8 = 0) ∧
    operator = (Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0)).toAddress

/-- A cleared flag stores a word whose low byte is zero, whatever the word in place. -/
theorem cleared_lowByte (S : U256) :
    (((((0 : U256).eqCheck 0).eqCheck 0).and (Bytes.toU256 [255])).or
      (S.and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0]))).toNat %
      2 ^ 8 = 0 := by
  rw [show (((0 : U256).eqCheck 0).eqCheck 0) = 0 from by decide, U256.toNat_or, U256.toNat_and,
    U256.toNat_and, show (0 : U256).toNat = 0 from rfl, Nat.zero_and, Nat.zero_or,
    ← Nat.and_two_pow_sub_one_eq_mod, Nat.and_assoc,
    show (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0]).toNat &&&
      (2 ^ 8 - 1) = 0 from by decide, Nat.and_zero]

private theorem operatorBitmap {F w nd : Frame.Run.Node} {mem : Memory} {W : World}
    {endN : Option Frame.Run.Node} {operator flag ret : U256} {rest : List U256}
    (opArg : operator = Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0))
    (flagArg : flag = Bytes.toU256 (F.start.context.calldata.sliceD 36 32 0))
    (hs : SFunc.RunPrefix cert nd t_36b8_c174 endN) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = F.start.context.caller.toU256 :: operator :: flag :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (after : ∀ mid, endN = some mid → SpineSStoreP mid (fun _ => False)) :
    BeforeStore F w (OperatorWrite F w) nd endN := by
  dsimp only [t_36b8_c174] at hs
  iterate 22 step_spine
  apply BeforeStore.mappingHash (F := F) (w := w) (P := OperatorWrite F w) hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw inner
  rw [callerMask] at hst inner
  iterate 13 step_spine
  apply BeforeStore.mappingHash (F := F) (w := w) (P := OperatorWrite F w) hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw outer
  rw [stackAddressMask] at hst outer
  step_spine_all
  refine cpsPre_jump (show cert.prog[237]? = some t_370c_c237 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_370c_c237] at hs
  step_spine_all
  apply BeforeStore.atStore (F := F) (w := w) (P := OperatorWrite F w) storeFree_checked hs (by decide +kernel) after
  intro atTarget
  subst w
  refine ⟨operator.toAddress, inner, outer,
    by rw [SStoreKey, hst, List.headD_cons, show Bytes.toU256 [5] = (5 : U256) from rfl],
    (fun zero => ?_), congrArg U256.toAddress opArg⟩
  rw [← flagArg] at zero
  subst zero
  rw [SStoreVal, hst]
  exact cleared_lowByte _

/-- Every persistent store reached by `setApprovalForAll` is keyed by the frame caller. -/
theorem setApprovalForAll_body {F w nd : Frame.Run.Node} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix cert nd (body .setApprovalForAll) none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [ApprovalEntry.setApprovalForAll.selector])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W) :
    BeforeStore F w (OperatorWrite F w) nd none := by
  dsimp only [body, t_01ff_c360] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[101]? = some t_1a7b_c101 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_1a7b_c101] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_1a81_c101] at hs
    repeat step_spine_input
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ hs hc hst hm hw
      dsimp only [t_1a8d_c101] at hs
      repeat step_spine_input
      apply BeforeStore.addressCheck (F := F) (w := w) (P := OperatorWrite F w)
        hs hc hst hm hw
      intro nx hs hc hst hm hw
      dsimp only [t_1a98_c101] at hs
      repeat step_spine_input
      apply cpsPre_branch hs hc hst hm hw
      · intro nx _ hs hc hst hm hw
        dsimp only [t_1aa5_c101] at hs
        step_spine_all
        apply BeforeStore.enterCall (F := F) (w := w) (P := OperatorWrite F w)
          (show cert.prog[174]? = some t_36b8_c174 from rfl) hs hc hst hm hw
        intro inner endN hs hc hst hm hw tail
        exact operatorBitmap (F := F) (w := w) rfl rfl hs hc hst hm hw (fun mid he => noStore (tail mid he) (by decide +kernel))
      · intro nx _ hs _ _ _ _
        exact BeforeStore.close storeFree_checked hs (by decide +kernel) (fun _ h => by cases h)
    · intro nx _ hs _ _ _ _
      exact BeforeStore.close storeFree_checked hs (by decide +kernel) (fun _ h => by cases h)
  · intro nx _ hs _ _ _ _
    exact BeforeStore.close storeFree_checked hs (by decide +kernel) (fun _ h => by cases h)

end Blanc.Lift.UniswapV4.PositionManager.ApprovalWalk
