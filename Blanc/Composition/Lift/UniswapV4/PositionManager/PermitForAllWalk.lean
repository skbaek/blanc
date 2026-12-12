import Blanc.Composition.Lift.UniswapV4.PositionManager.PermitKit

/-! # One walk of the deployed `permitForAll`

From the entry's body to its end: the operator store is an `OperatorPermitWrite`, the nonce store
a `NonceWrite`, and every spawn a `PermitCall`. -/

namespace Blanc.Lift.UniswapV4.PositionManager.PermitWalk

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk

/-- Masking a word to its low 160 bits on the right gives its address word. -/
theorem maskRightWord (x : U256) :
    x.and (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]) = x.toAddress.toU256 := by
  have h := ApprovalWalk.stackAddressMask x
  change (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]).and x = _ at h
  rw [show x.and (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]) =
      (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]).and x from
      WordBits.U256.and_comm _ _, h]

/-- A cleared flag stores a word whose low byte is zero. -/
theorem flagLowByte (b x : U256) (h : b = 0) :
    ((((b.eqCheck 0).eqCheck 0).and (Bytes.toU256 [255])).or (x.and lowByteClear)).toNat % 256 = 0 := by
  subst h
  have hm : lowByteClear.toNat = (2 ^ 248 - 1) <<< 8 := by decide +kernel
  rw [show ((((0 : U256).eqCheck 0).eqCheck 0).and (Bytes.toU256 [255])) = 0 by decide,
    U256.toNat_or, U256.toNat_and, hm, show (0 : U256).toNat = 0 from rfl, Nat.zero_or,
    show (256 : Nat) = 2 ^ 8 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_shiftLeft, Nat.zero_testBit]
  by_cases hi : i < 8
  · simp only [hi, decide_true, ge_iff_le, show ¬ 8 ≤ i by omega, decide_false,
      Bool.false_and, Bool.and_false]
  · simp only [hi, decide_false, Bool.false_and]

section
variable {F : Frame.Run.Node}

abbrev OWalk (F : Frame.Run.Node) := Ahead F (fun w => NonceWrite F w ∨ OperatorPermitWrite F w) PermitCall

theorem permitForAllBody {nd : Frame.Run.Node} {mem : Memory} {W : World} {sel : U256}
    (hn : F.start.context.block.rules.stateGas = none) (start : W = F.start.state.world)
    (hs : SFunc.RunPrefix cert nd t_024a_c345 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W) : OWalk F nd none := by
  dsimp only [t_024a_c345] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[86]? = some t_1088_c86 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_1088_c86] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := fun n e => OWalk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_1095_c86] at hs
  repeat step_spine_input
  refine aheadAddressCheck hs hc hst hm hw ?_
  intro nx hs hc hst hm hw owner
  dsimp only [t_10a0_c86] at hs
  repeat step_spine_input
  refine aheadAddressCheck hs hc hst hm hw ?_
  intro nx hs hc hst hm hw operator
  dsimp only [t_10ac_c86] at hs
  repeat step_spine_input
  clear * - hs hc hst hm hw hn start owner operator
  refine Ahead.enterCall (show cert.prog[173]? = some t_1079_c173 from rfl) hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  show OWalk F nx ek
  dsimp only [t_1079_c173] at hs
  repeat step_spine_input
  refine cpsPre_branch (R := fun n e => OWalk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_1087_c173] at hs
  refine cpsPre_ret (R := fun n e => OWalk F n e) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont mid same
  show OWalk F mid none
  dsimp only [t_10b4_c86] at hs
  repeat step_spine_input
  clear * - hs hc hst hm hw hn start owner operator
  try simp only [List.set] at hst
  refine cpsPre_branch (R := fun n e => OWalk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_10cf_c86] at hs
  repeat step_spine_input
  refine Ahead.enterCall (show cert.prog[157]? = some t_02b7_c157 from rfl) hs hc hst hm hw ?_
  intro nx ek hs hc hst hm hw cont
  refine aheadDecodeBytes hs hc hst hm hw ?_
  intro mid off len same hc hst hm hw small
  have hs := cont mid same
  dsimp only [t_10dc_c86] at hs
  repeat permit_step
  try simp only [List.set] at hst
  refine cpsPre_branch (R := fun n e => OWalk F n e) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel)
  intro nx _ hs hc hst hm hw
  dsimp only [t_10e7_c86] at hs
  repeat permit_forget
  try simp only [List.set] at hst
  clear * - hs hc hst hm hw hn start owner operator small
  refine Ahead.callQuiet (show cert.prog[158]? = some t_2b2c_c158 from rfl) rfl (by decide +kernel)
    (by decide +kernel)
    hs hc hst hw ?_
  intro nx out hlen hs hc hst hm hw
  obtain ⟨dg, rfl⟩ : ∃ dg, out = [dg] := by
    match out, hlen with
    | [dg], _ => exact ⟨dg, rfl⟩
  dsimp only [t_09b6_c86] at hs
  try simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, List.drop_succ_cons,
    List.drop_zero] at hst
  step_spine_all
  try simp only [List.set] at hst
  refine Ahead.enterCall (show cert.prog[159]? = some t_2be5_c159 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine aheadVerify (hc ▸ hn) small hs hc hst hm hw ?_
  intro mid same hc hst ownerNZ
  rw [start] at ownerNZ
  have hs := cont mid same
  obtain ⟨W1, hw⟩ : ∃ W1, mid.start.state.world = W1 := ⟨_, rfl⟩
  have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
  clear cont same
  dsimp only [t_09bc_c86] at hs
  step_spine_all
  refine Ahead.enterCall (show cert.prog[154]? = some t_2a54_c154 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  refine aheadNonce (fun x h => Or.inl h) hs hc hst hm hw ?_
  intro mid same hc hst
  have hs := cont mid same
  obtain ⟨W1, hw⟩ : ∃ W1, mid.start.state.world = W1 := ⟨_, rfl⟩
  have hm : mid.start.state.memory.ByteEq mid.start.state.memory := fun _ => rfl
  clear cont same
  dsimp only [t_115c_c86] at hs
  step_spine_all
  refine Ahead.enterCall (show cert.prog[174]? = some t_36b8_c174 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  clear * - hs hc hst hm hw owner operator ownerNZ cont
  dsimp only [t_36b8_c174] at hs
  iterate 22 step_spine
  try simp only [List.set] at hst
  apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw inner
  show OWalk F nx ek'
  iterate 13 step_spine
  apply Ahead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw outer
  show OWalk F nx ek'
  step_spine_all
  apply cpsPre_jump (R := fun n e => OWalk F n e)
    (show cert.prog[237]? = some t_370c_c237 from rfl) hs hc hst hm hw
  intro nx hs hc hst hm hw
  dsimp only [t_370c_c237] at hs
  step_spine_all
  try simp only [List.set] at hst
  clear * - hs hc hst hm hw owner operator ownerNZ cont inner outer
  rw [maskRightWord] at inner outer hst
  refine Ahead.storeQuiet hs ?_
    (fun _ q => Or.inr ⟨_, owner, ownerNZ, inner, outer, ?_, ?_, q, ?_⟩) ?_
  · intro nx hs
    exact hs.ahead_of_quiet quiet_checked (by decide +kernel)
      (fun mid same => (cont mid same).ahead_of_quiet quiet_checked (by decide +kernel) (fun _ h => by cases h))
  · rw [SStoreKey, hst, List.headD_cons, show Bytes.toU256 [5] = (5 : U256) from rfl]
    rfl
  · intro h
    rw [SStoreVal, hst, List.tail_cons, List.headD_cons]
    exact flagLowByte _ _ h
  · exact ApprovalWalk.stackAddressMask _
  intro nx hpn run hs
  obtain ⟨hst, hm'⟩ := step_sstore hst run
  have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
  have hm : nx.start.state.memory.ByteEq _ := byteEq_of_eq hm' hm
  obtain ⟨W2, hw⟩ : ∃ W2, nx.start.state.world = W2 := ⟨_, rfl⟩
  show OWalk F nx ek'
  repeat permit_forget
  try simp only [List.set] at hst
  refine Blanc.Lift.cpsPre_log (R := fun n e => OWalk F n e) (topics := [_, _, _]) hs hc hst rfl hm hw ?_
  intro nx hs hc hst hm hw
  refine cpsPre_ret (R := fun n e => OWalk F n e) hs hc hst hm hw ?_
  intro mid same _ _ _ _
  show OWalk F mid none
  exact (cont mid same).ahead_of_closed quiet_checked closed_checked (by decide +kernel)

end

end Blanc.Lift.UniswapV4.PositionManager.PermitWalk
