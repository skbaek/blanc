import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferOwnerKit

/-! # A transfer stores only a nonzero owner: `safeTransferFrom` (no data)

`TransferSafe`'s walk of the four-argument entry, in namespace `Owner` with obligation
`TransferStoreNZ` (`TransferOwnerKit`): the recipient check's flag is carried to the owner store. -/

namespace Blanc.Lift.UniswapV4.PositionManager.TransferWalk.Owner

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk (loadedOwner ApproveAllowed)

/-- **The `onERC721Received` check** (`0x12c8`) of the four-argument `safeTransferFrom`: if the
recipient has code, call it with `onERC721Received`; nothing after stores. -/
theorem received {F g x nd : Frame.Run.Node} {mem : Memory} {W : World}
    {toW tok a b : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_12c8_c15 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = toW :: tok :: a :: b :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W) : Goal F g x nd none := by
  dsimp only [t_12c8_c15] at hs
  repeat xfer_step
  apply cpsPre_extcodesize hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  repeat xfer_step
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs _ _ _ _
    exact AtNode.calm calm_checked hs (by decide +kernel) (fun _ h => by cases h)
  · intro nx _ hs hc hst hm hw
    dsimp only [t_12db_c15] at hs
    obtain ⟨M, hm⟩ : ∃ M, nx.start.state.memory.ByteEq M := ⟨_, hm⟩
    repeat xfer_step
    apply cpsPre_gas hs hc hst hm hw
    intro nx _ hs hc hst hm hw
    apply AtNode.call hs hc rules hst hm
    · intro _ _ s _ _ cd
      refine ⟨?_, Or.inr (hs.noSStore_of_tree storeFree_checked (by decide +kernel)
        (fun _ h => by cases h))⟩
      rw [cd, selector_of_read _ _ (by decide)]
      repeat rw [read4_write_past _ _ _ _ (by decide) (by rw [U256.length_toBytes]; decide)]
      rw [read4_write_self]
      decide +kernel
    · intro nx _ hs _ _
      exact AtNode.calm calm_checked hs (by decide +kernel) (fun _ h => by cases h)

/-- The stores of `safeTransferFrom` (`0x11f3`), behind the check `cond`. -/
theorem safeStores {F g x nd : Frame.Run.Node} {mem : Memory} {W : World}
    {cond fromM toM tok toW toM' fromW : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_11f3_c14 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = cond :: fromM :: toM :: tok :: toW :: tok :: toM' :: fromW :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (gW : g.start.state.world = W) (gF : g ∈ Frame.Run.spine F.run)
    (tokArg : tok = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0))
    (pass : cond ≠ 0 → TransferAllowed F.start.context W tok)
    (toNZ : (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]).and toW ≠ 0)
    (fromOwner : (argWord F.start.context 4).toAddress = loadedOwner F.start.context W tok) : Goal F g x nd none := by
  dsimp only [t_11f3_c14] at hs
  repeat xfer_step
  apply require (i := 120) rfl (fun _ _ h => haltsAt h (by decide +kernel) (by decide +kernel)) hs hc hst hm hw
  intro passed nx hs hc hst hm hw
  have allowed := pass passed
  rw [← gW] at allowed
  clear pass passed
  dsimp only [t_11fc_c14] at hs
  repeat xfer_step
  xfer_hash seen
  repeat xfer_step
  refine cpsPre_jump (show cert.prog[126]? = some t_1217_c126 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_1217_c126] at hs
  repeat xfer_step
  apply AtNode.sstore hs hc hst hm (fun _ _ _ => Or.inl ⟨_, seen, by rw [SStoreKey, hst]; rfl⟩)
  intro nx hs hc hst hm
  obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
  repeat xfer_step
  xfer_hash seen1
  repeat xfer_step
  refine cpsPre_jump (show cert.prog[206]? = some t_1258_c206 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_1258_c206] at hs
  repeat xfer_step
  apply AtNode.sstore hs hc hst hm (fun _ _ _ => Or.inl ⟨_, seen1, by rw [SStoreKey, hst]; rfl⟩)
  intro nx hs hc hst hm
  obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
  repeat xfer_step
  xfer_hash seen2
  repeat xfer_step
  apply AtNode.enterCall (show cert.prog[168]? = some t_0c0e_c168 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_0c0e_c168] at hs
  repeat xfer_step
  apply AtNode.sstore hs hc hst hm (fun inG _ _ => tokenStore gF tokArg allowed seen2
    (by rw [SStoreKey, hst]; rfl) (Or.inl ⟨rfl, ownerVal_addr_ne_zero (by rw [SStoreVal, hst]; rfl) toNZ, by rw [gW]; exact fromOwner⟩) inG)
  intro nx hs hc hst hm
  obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
  apply cpsPre_ret hs hc hst hm hw
  intro nx he hc hst hm hw
  have hs := tail nx he
  change Goal F g x nx none
  clear tail he
  dsimp only [t_1275_c206] at hs
  repeat xfer_step
  xfer_hash seen3
  repeat xfer_step
  apply AtNode.enterCall (show cert.prog[204]? = some t_0c56_c204 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_0c56_c204] at hs
  repeat xfer_step
  apply AtNode.sstore hs hc hst hm (fun inG _ _ => tokenStore gF tokArg allowed seen3
    (by rw [SStoreKey, hst]; rfl) (Or.inr (Or.inl rfl)) inG)
  intro nx hs hc hst hm
  obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
  apply cpsPre_ret hs hc hst hm hw
  intro nx he hc hst hm hw
  have hs := tail nx he
  change Goal F g x nx none
  clear tail he
  dsimp only [t_128a_c206] at hs
  repeat xfer_step
  apply cpsPre_log (topics := [_, _, _, _]) hs hc hst rfl hm hw
  intro nx hs hc hst hm hw
  repeat xfer_step
  xfer_hash seen4
  repeat xfer_step
  apply AtNode.enterCall (show cert.prog[205]? = some t_0cb7_c205 from rfl) hs hc hst hm hw
  intro nx ek hs hc hst hm hw tail
  dsimp only [t_0cb7_c205] at hs
  repeat xfer_step
  apply cpsPre_ret hs hc hst hm hw
  intro nx he hc hst hm hw
  have hs := tail nx he
  change Goal F g x nx none
  clear tail he
  dsimp only [t_12c3_c206] at hs
  repeat xfer_step
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    exact received rules hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_13ce_c206] at hs
    repeat xfer_step
    refine unsubscribe rules hs hc hst hm hw gF tokArg allowed (fun _ h => storeFree h (by decide +kernel)) (fun mid hs hc hst => ?_)
    dsimp only [t_13d7_c206] at hs
    obtain ⟨_, hm⟩ : ∃ m, mid.start.state.memory.ByteEq m := ⟨_, Memory.ByteEq.refl _⟩
    obtain ⟨_, hw⟩ : ∃ w, mid.start.state.world = w := ⟨_, rfl⟩
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[15]? = some t_12c8_c15 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    exact received rules hs hc hst hm hw

/-- The authorisation join of `safeTransferFrom` (`0x11ec`): `cond` is the owner-or-operator
check; when it fails, the approved address is checked. -/
theorem safeAuth {F g x nd : Frame.Run.Node} {mem : Memory} {W : World}
    {cond fromM toM tok toW toM' fromW : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_11ec_c13 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = cond :: fromM :: toM :: tok :: toW :: tok :: toM' :: fromW :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (gW : g.start.state.world = W) (gF : g ∈ Frame.Run.spine F.run)
    (tokArg : tok = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0))
    (pass : cond ≠ 0 → ApproveAllowed F.start.context W tok)
    (toNZ : (Bytes.toU256 [1] <<< (Bytes.toU256 [160]).toNat - Bytes.toU256 [1]).and toW ≠ 0)
    (fromOwner : (argWord F.start.context 4).toAddress = loadedOwner F.start.context W tok) : Goal F g x nd none := by
  dsimp only [t_11ec_c13] at hs
  repeat xfer_step
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    exact safeStores rules hs hc hst hm hw gW gF tokArg (fun h => Or.inl (pass h)) toNZ fromOwner
  · intro nx _ hs hc hst hm hw
    dsimp only [t_13dc_c13] at hs
    repeat xfer_step
    xfer_hash seen0
    repeat xfer_step
    apply readAddressAt hs hc hst hm hw
    intro nx hs hc hst hm hw
    dsimp only [t_0b48_c13] at hs
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[125]? = some t_13f8_c125 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_13f8_c125] at hs
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[14]? = some t_11f3_c14 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    refine safeStores rules hs hc hst hm hw gW gF tokArg (fun passed => Or.inr ?_) toNZ fromOwner
    have h := U256.eqCheck_ne_zero_iff.mp passed
    rw [ApprovalWalk.stackAddressMask, toAddress_toU256] at h
    exact (toAddress_toU256 _).symm.trans ((congrArg U256.toAddress h).trans (toAddress_toU256 _))

/-- The transfer check of `safeTransferFrom` (`0x119d`), after the lock read at `g`. -/
theorem safeGuard {F g x nd : Frame.Run.Node} {mem : Memory} {W : World}
    {fromW toW tok : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_119d_c87 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = tok :: toW :: fromW :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (gW : g.start.state.world = W) (gF : g ∈ Frame.Run.spine F.run)
    (tokArg : tok = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0))
    (fromArg : fromW = argWord F.start.context 4) : Goal F g x nd none := by
  dsimp only [t_119d_c87] at hs
  repeat xfer_step
  xfer_hash seen0
  repeat xfer_step
  apply readAddressAt hs hc hst hm hw
  intro nx hs hc hst hm hw
  dsimp only [t_0b48_c87] at hs
  repeat xfer_step
  refine cpsPre_jump (show cert.prog[175]? = some t_11b4_c175 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_11b4_c175] at hs
  repeat xfer_step
  clear seen0
  apply require (i := 232) rfl (fun _ _ h => haltsAt h (by decide +kernel) (by decide +kernel)) hs hc hst hm hw
  intro fromOk nx hs hc hst hm hw
  dsimp only [t_11ca_c175] at hs
  repeat xfer_step
  apply require (i := 233) rfl (fun _ _ h => haltsAt h (by decide +kernel) (by decide +kernel)) hs hc hst hm hw
  intro toOk nx hs hc hst hm hw
  dsimp only [t_11e2_c175] at hs
  repeat xfer_step
  dsimp only [List.set] at hst
  have owner : fromW.toAddress = loadedOwner F.start.context W tok := by
    have h := U256.eqCheck_ne_zero_iff.mp fromOk
    rw [ApprovalWalk.stackAddressMask, toAddress_toU256, maskRight] at h
    exact (toAddress_toU256 _).symm.trans ((congrArg U256.toAddress h).trans (toAddress_toU256 _))
  apply cpsPre_branch hs hc hst hm hw
  · intro nx zero hs hc hst hm hw
    refine safeAuth rules hs hc hst hm hw gW gF tokArg (fun eq => Or.inl ?_) (toNonzero toOk) (by rw [← fromArg]; exact owner)
    have h := U256.eqCheck_ne_zero_iff.mp eq
    rw [maskRight] at h
    rw [← owner]
    exact (toAddress_toU256 _).symm.trans ((congrArg U256.toAddress h).trans (toAddress_toU256 _))
  · intro nx _ hs hc hst hm hw
    dsimp only [t_1401_c175] at hs
    repeat xfer_step
    xfer_hash seen1
    repeat xfer_step
    apply AtNode.enterCall (show cert.prog[234]? = some t_0d15_c234 from rfl) hs hc hst hm hw
    intro nx ek hs hc hst hm hw tail
    dsimp only [t_0d15_c234] at hs
    repeat xfer_step
    xfer_hash seen2
    repeat xfer_step
    apply cpsPre_ret hs hc hst hm hw
    intro nx he hc hst hm hw
    have hs := tail nx he
    change Goal F g x nx none
    clear tail he seen1 seen2
    dsimp only [t_0cb7_c175] at hs
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[238]? = some t_1424_c238 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_1424_c238] at hs
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[13]? = some t_11ec_c13 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    refine safeAuth rules hs hc hst hm hw gW gF tokArg (fun flag => Or.inr ?_) (toNonzero toOk) (by rw [← fromArg]; exact owner)
    rw [ApprovalWalk.stackAddressMask, toAddress_toU256, ApprovalWalk.stackAddressMask, owner,
      show Bytes.toU256 [5] = (5 : U256) from rfl] at flag
    change (Bytes.toU256 [255]) &&& _ ≠ 0 at flag
    rw [WordBits.U256.and_comm] at flag
    exact flag

/-- **`safeTransferFrom`** (four arguments) from its wrapper (`0x0245`). -/
theorem safeTransferFrom_body {F x nd : Frame.Run.Node} {mem : Memory} {W : World}
    (rules : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_0245_c346 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [TransferEntry.safeTransferFrom.selector])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W) :
    Goal F F x nd none := by
  dsimp only [t_0245_c346] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[87]? = some t_1161_c87 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_1161_c87] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_1167_c87] at hs
    repeat step_spine_input
    apply decode3At hs hc hst hm hw
    intro nx hs hc hst hm hw
    dsimp only [t_116f_c87] at hs
    repeat step_spine_input
    apply lockCheck rules hs hc hst hm hw
    intro nx _ hs hc hst
    obtain ⟨_, hm⟩ : ∃ m, nx.start.state.memory.ByteEq m := ⟨_, Memory.ByteEq.refl _⟩
    obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
    dsimp only [t_1198_c87] at hs
    repeat step_spine_input
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ hs hc hst hm hw
      apply AtNode.from
      intro loc
      exact safeGuard rules hs hc hst hm hw hw (loc.mem (spine_self_mem _)) rfl rfl
    · intro nx _ hs _ _ _ _
      exact haltsAt hs (by decide +kernel) (by decide +kernel)
  · intro nx _ hs _ _ _ _
    exact haltsAt hs (by decide +kernel) (by decide +kernel)

end Blanc.Lift.UniswapV4.PositionManager.TransferWalk.Owner
