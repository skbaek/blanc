import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferKit

/-! # Walking the deployed `safeTransferFrom` (with data)

The five-argument entry (wrapper `0x01f0`, body `0x1c7c`) decodes a `bytes` argument, runs its
own copy of the transfer body, and passes the data on to `onERC721Received`. The data's length is
checked to fit 64 bits, which keeps the encoded call data from wrapping over its selector. -/

namespace Blanc.Lift.UniswapV4.PositionManager.TransferWalk

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk (loadedOwner ApproveAllowed)





/-- The offset of the padding word after `len` bytes of data. -/
theorem padOffset (len : U256) (bound : len.toNat < 2 ^ 64) :
    (Bytes.toU256 [4] + (Bytes.toU256 [128] + (len + Bytes.toU256 [32]))).toNat = len.toNat + 164 := by
  rw [U256.toNat_add, U256.toNat_add, U256.toNat_add, Nat.lowBits_eq, Nat.lowBits_eq, Nat.lowBits_eq,
    show (Bytes.toU256 [4]).toNat = 4 from rfl, show (Bytes.toU256 [128]).toNat = 128 from rfl,
    show (Bytes.toU256 [32]).toNat = 32 from rfl]
  omega

/-- The call data of `onERC721Received` with data spans at least its selector. -/
theorem dataSpan (p len : U256) (bound : len.toNat < 2 ^ 64) :
    4 ≤ ((len + Bytes.toU256 [31]).and (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      224]) + (p + Bytes.toU256 [4] + Bytes.toU256 [128]) + Bytes.toU256 [32] - p).toNat := by
  have rounded := Nat.and_le_left (n := (len + Bytes.toU256 [31]).toNat)
    (m := (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      224]).toNat)
  rw [← U256.toNat_and] at rounded
  generalize (len + Bytes.toU256 [31]).and _ = X at rounded ⊢
  have hp := U256.toNat_lt p
  have hX := U256.toNat_lt X
  rw [U256.toNat_add, Nat.lowBits_eq, show (Bytes.toU256 [31]).toNat = 31 from rfl] at rounded
  rw [U256.toNat_sub, U256.toNat_add, U256.toNat_add, U256.toNat_add, U256.toNat_add, Nat.lowBits_eq,
    Nat.lowBits_eq, Nat.lowBits_eq, Nat.lowBits_eq, Nat.lowBits_eq,
    show (Bytes.toU256 [4]).toNat = 4 from rfl, show (Bytes.toU256 [128]).toNat = 128 from rfl,
    show (Bytes.toU256 [32]).toNat = 32 from rfl]
  omega

/-- **The `onERC721Received` check** (`0x1e25`) of `safeTransferFrom` with data: if the
recipient has code, call it with `onERC721Received`; nothing after stores. -/
theorem receivedData {F g x nd : Frame.Run.Node} {mem : Memory} {W : World}
    {toW tok a ptr fromW len : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (bound : len.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_1e25_c21 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = toW :: tok :: a :: ptr :: fromW :: len :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W) : Goal F g x nd none := by
  dsimp only [t_1e25_c21] at hs
  repeat xfer_step
  apply cpsPre_extcodesize hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  repeat xfer_step
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs _ _ _ _
    exact calmly hs (by decide +kernel) (fun _ h => by cases h)
  · intro nx _ hs hc hst hm hw
    dsimp only [t_1e38_c21] at hs
    obtain ⟨M, hm⟩ : ∃ M, nx.start.state.memory.ByteEq M := ⟨_, hm⟩
    repeat xfer_step
    dsimp only [List.set] at hst
    apply AtNode.enterCall (show cert.prog[134]? = some t_2812_c134 from rfl) hs hc hst hm hw
    intro nx ek hs hc hst hm hw tail
    dsimp only [t_2812_c134] at hs
    repeat xfer_step
    apply AtNode.enterCall (show cert.prog[166]? = some t_23c0_c166 from rfl) hs hc hst hm hw
    intro nx ek' hs hc hst hm hw tail'
    dsimp only [t_23c0_c166] at hs
    repeat step_spine_input
    apply cpsPre_calldatacopy hs hc hst hm hw
    intro nx hs hc hst hm hw
    repeat step_spine_input
    apply cpsPre_ret hs hc hst hm hw
    intro nx he hc hst hm hw
    have hs := tail' nx he
    change Goal F g x nx ek
    clear tail' he
    dsimp only [t_0339_c2] at hs
    repeat step_spine_input
    apply cpsPre_ret hs hc hst hm hw
    intro nx he hc hst hm hw
    have hs := tail nx he
    change Goal F g x nx none
    clear tail he
    dsimp only [t_1e78_c21] at hs
    repeat step_spine_input
    apply cpsPre_gas hs hc hst hm hw
    intro nx _ hs hc hst hm hw
    apply AtNode.call hs hc rules hst hm
    · intro _ _ s _ _ cd
      refine ⟨?_, Or.inr (hs.noSStore_of_tree storeFree_checked (by decide +kernel)
        (fun _ h => by cases h))⟩
      rw [cd, selector_of_read _ _ (dataSpan _ _ bound)]
      simp only [WordBits.U256.add_assoc]
      rw [read4_write_past _ _ _ _ (by rw [padOffset _ bound]; omega)
          (by rw [padOffset _ bound, U256.length_toBytes]; omega),
        read4_write_past _ _ _ _ (by decide) (by
          rw [show (List.sliceD F.start.context.calldata ptr.toNat len.toNat 0).length = len.toNat by
            unfold List.sliceD; exact List.takeD_length _ _ _,
            show (Bytes.toU256 [4] + (Bytes.toU256 [128] + Bytes.toU256 [32])).toNat = 164 from rfl]
          omega)]
      repeat rw [read4_write_past _ _ _ _ (by decide) (by rw [U256.length_toBytes]; decide)]
      rw [read4_write_self]
      decide +kernel
    · intro nx _ hs _ _
      exact calmly hs (by decide +kernel) (fun _ h => by cases h)

/-- The stores of `safeTransferFrom` (`0x1d50`), behind the check `cond`. -/
theorem dataStores {F g x nd : Frame.Run.Node} {mem : Memory} {W : World}
    {cond fromM toM tok toW toM' ptr fromW len : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (bound : len.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_1d50_c20 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = cond :: fromM :: toM :: tok :: toW :: tok :: toM' :: ptr :: fromW :: len :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (gW : g.start.state.world = W) (gF : g ∈ Frame.Run.spine F.run)
    (tokArg : tok = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0))
    (pass : cond ≠ 0 → TransferAllowed F.start.context W tok) : Goal F g x nd none := by
  dsimp only [t_1d50_c20] at hs
  repeat xfer_step
  apply require (i := 120) rfl (by decide +kernel) (by decide +kernel) hs hc hst hm hw
  intro passed nx hs hc hst hm hw
  have allowed := pass passed
  rw [← gW] at allowed
  clear pass passed
  dsimp only [t_1d59_c20] at hs
  repeat xfer_step
  xfer_hash seen
  repeat xfer_step
  refine cpsPre_jump (show cert.prog[133]? = some t_1d74_c133 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_1d74_c133] at hs
  repeat xfer_step
  apply AtNode.sstore hs hc hst hm (fun _ _ _ => Or.inl ⟨_, seen, by rw [SStoreKey, hst]; rfl⟩)
  intro nx hs hc hst hm
  obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
  repeat xfer_step
  xfer_hash seen1
  repeat xfer_step
  refine cpsPre_jump (show cert.prog[207]? = some t_1db5_c207 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_1db5_c207] at hs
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
    (by rw [SStoreKey, hst]; rfl) (Or.inl rfl) inG)
  intro nx hs hc hst hm
  obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
  apply cpsPre_ret hs hc hst hm hw
  intro nx he hc hst hm hw
  have hs := tail nx he
  change Goal F g x nx none
  clear tail he
  dsimp only [t_1dd2_c207] at hs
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
  dsimp only [t_1de7_c207] at hs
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
  dsimp only [t_1e20_c207] at hs
  repeat xfer_step
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    exact receivedData rules bound hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_1efb_c207] at hs
    repeat xfer_step
    refine unsubscribe rules hs hc hst hm hw gF tokArg allowed (by decide +kernel) (fun mid hs hc hst => ?_)
    dsimp only [t_1f04_c207] at hs
    obtain ⟨_, hm⟩ : ∃ m, mid.start.state.memory.ByteEq m := ⟨_, Memory.ByteEq.refl _⟩
    obtain ⟨_, hw⟩ : ∃ w, mid.start.state.world = w := ⟨_, rfl⟩
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[21]? = some t_1e25_c21 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    exact receivedData rules bound hs hc hst hm hw

/-- The authorisation join of `safeTransferFrom` (`0x1d49`): `cond` is the owner-or-operator
check; when it fails, the approved address is checked. -/
theorem dataAuth {F g x nd : Frame.Run.Node} {mem : Memory} {W : World}
    {cond fromM toM tok toW toM' ptr fromW len : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (bound : len.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_1d49_c19 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = cond :: fromM :: toM :: tok :: toW :: tok :: toM' :: ptr :: fromW :: len :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (gW : g.start.state.world = W) (gF : g ∈ Frame.Run.spine F.run)
    (tokArg : tok = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0))
    (pass : cond ≠ 0 → ApproveAllowed F.start.context W tok) : Goal F g x nd none := by
  dsimp only [t_1d49_c19] at hs
  repeat xfer_step
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    exact dataStores rules bound hs hc hst hm hw gW gF tokArg (fun h => Or.inl (pass h))
  · intro nx _ hs hc hst hm hw
    dsimp only [t_1f09_c19] at hs
    repeat xfer_step
    xfer_hash seen0
    repeat xfer_step
    apply readAddress hs hc hst hm hw
    intro nx hs hc hst hm hw
    dsimp only [t_0b48_c19] at hs
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[132]? = some t_1f25_c132 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_1f25_c132] at hs
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[20]? = some t_1d50_c20 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    refine dataStores rules bound hs hc hst hm hw gW gF tokArg (fun passed => Or.inr ?_)
    have h := U256.eqCheck_ne_zero_iff.mp passed
    rw [ApprovalWalk.stackAddressMask, toAddress_toU256] at h
    exact (toAddress_toU256 _).symm.trans ((congrArg U256.toAddress h).trans (toAddress_toU256 _))

/-- The transfer check of `safeTransferFrom` (`0x1cfa`), after the lock read at `g`. -/
theorem dataGuard {F g x nd : Frame.Run.Node} {mem : Memory} {W : World}
    {fromW toW tok ptr len : U256} {rest : List U256}
    (rules : F.start.context.block.rules.stateGas = none)
    (bound : len.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_1cfa_c104 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = tok :: toW :: ptr :: fromW :: len :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (gW : g.start.state.world = W) (gF : g ∈ Frame.Run.spine F.run)
    (tokArg : tok = Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0)) : Goal F g x nd none := by
  dsimp only [t_1cfa_c104] at hs
  repeat xfer_step
  xfer_hash seen0
  repeat xfer_step
  apply readAddress hs hc hst hm hw
  intro nx hs hc hst hm hw
  dsimp only [t_0b48_c104] at hs
  repeat xfer_step
  refine cpsPre_jump (show cert.prog[190]? = some t_1d11_c190 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_1d11_c190] at hs
  repeat xfer_step
  clear seen0
  apply require (i := 232) rfl (by decide +kernel) (by decide +kernel) hs hc hst hm hw
  intro fromOk nx hs hc hst hm hw
  dsimp only [t_1d27_c190] at hs
  repeat xfer_step
  apply require (i := 233) rfl (by decide +kernel) (by decide +kernel) hs hc hst hm hw
  intro _ nx hs hc hst hm hw
  dsimp only [t_1d3f_c190] at hs
  repeat xfer_step
  dsimp only [List.set] at hst
  have owner : fromW.toAddress = loadedOwner F.start.context W tok := by
    have h := U256.eqCheck_ne_zero_iff.mp fromOk
    rw [ApprovalWalk.stackAddressMask, toAddress_toU256, maskRight] at h
    exact (toAddress_toU256 _).symm.trans ((congrArg U256.toAddress h).trans (toAddress_toU256 _))
  apply cpsPre_branch hs hc hst hm hw
  · intro nx zero hs hc hst hm hw
    refine dataAuth rules bound hs hc hst hm hw gW gF tokArg (fun eq => Or.inl ?_)
    have h := U256.eqCheck_ne_zero_iff.mp eq
    rw [maskRight] at h
    rw [← owner]
    exact (toAddress_toU256 _).symm.trans ((congrArg U256.toAddress h).trans (toAddress_toU256 _))
  · intro nx _ hs hc hst hm hw
    dsimp only [t_1f2e_c190] at hs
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
    dsimp only [t_0cb7_c190] at hs
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[247]? = some t_1f51_c247 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_1f51_c247] at hs
    repeat xfer_step
    refine cpsPre_jump (show cert.prog[19]? = some t_1d49_c19 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    refine dataAuth rules bound hs hc hst hm hw gW gF tokArg (fun flag => Or.inr ?_)
    rw [ApprovalWalk.stackAddressMask, toAddress_toU256, ApprovalWalk.stackAddressMask, owner,
      show Bytes.toU256 [5] = (5 : U256) from rfl] at flag
    change (Bytes.toU256 [255]) &&& _ ≠ 0 at flag
    rw [WordBits.U256.and_comm] at flag
    exact flag


/-- **`safeTransferFrom` with data** from its wrapper (`0x01f0`). -/
theorem safeTransferFromData_body {F x nd : Frame.Run.Node} {mem : Memory} {W : World}
    (rules : F.start.context.block.rules.stateGas = none)
    (hs : SFunc.RunPrefix cert nd t_01f0_c363 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [TransferEntry.safeTransferFromData.selector])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W) :
    Goal F F x nd none := by
  dsimp only [t_01f0_c363] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[104]? = some t_1c7c_c104 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_1c7c_c104] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_1c82_c104] at hs
    repeat step_spine_input
    apply cpsPre_branch hs hc hst hm hw
    · intro nx _ hs hc hst hm hw
      dsimp only [t_1c8e_c104] at hs
      repeat step_spine_input
      apply addressCheck hs hc hst hm hw
      intro nx hs hc hst hm hw
      dsimp only [t_1c99_c104] at hs
      repeat step_spine_input
      apply addressCheck hs hc hst hm hw
      intro nx hs hc hst hm hw
      dsimp only [t_1ca6_c104] at hs
      repeat step_spine_input
      apply cpsPre_branch hs hc hst hm hw
      · intro nx _ hs hc hst hm hw
        dsimp only [t_1cbc_c104] at hs
        repeat step_spine_input
        apply AtNode.enterCall (show cert.prog[157]? = some t_02b7_c157 from rfl) hs hc hst hm hw
        intro nx ek hs hc hst hm hw tail
        dsimp only [t_02b7_c157] at hs
        repeat step_spine_input
        apply cpsPre_branch hs hc hst hm hw
        · intro nx _ hs hc hst hm hw
          dsimp only [t_02c4_c157] at hs
          repeat step_spine_input
          apply cpsPre_branch hs hc hst hm hw
          · intro nx small hs hc hst hm hw
            dsimp only [t_02d6_c157] at hs
            repeat step_spine_input
            apply cpsPre_branch hs hc hst hm hw
            · intro nx _ hs hc hst hm hw
              dsimp only [t_02e4_c157] at hs
              apply cpsPre_ret hs hc hst hm hw
              intro nx he hc hst hm hw
              have hs := tail nx he
              change Goal F F x nx none
              clear tail he
              dsimp only [t_1cc9_c104] at hs
              repeat xfer_step
              apply lockCheck rules hs hc hst hm hw
              intro nx _ hs hc hst
              obtain ⟨_, hm⟩ : ∃ m, nx.start.state.memory.ByteEq m := ⟨_, Memory.ByteEq.refl _⟩
              obtain ⟨_, hw⟩ : ∃ w, nx.start.state.world = w := ⟨_, rfl⟩
              dsimp only [t_1cf5_c104] at hs
              repeat step_spine_input
              apply cpsPre_branch hs hc hst hm hw
              · intro nx _ hs hc hst hm hw
                apply AtNode.from
                intro loc
                have bound := U256.gtCheck_eq_zero_iff.mp small
                rw [U256.lt_iff_toNat_lt_toNat,
                  show (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255]).toNat = 2 ^ 64 - 1 from rfl]
                  at bound
                exact dataGuard rules (by omega) hs hc hst hm hw hw (loc.mem (spine_self_mem _)) rfl
              · intro nx _ hs _ _ _ _
                exact halts hs (by decide +kernel) (by decide +kernel)
            · intro nx _ hs _ _ _ _
              exact halts hs (by decide +kernel) (by decide +kernel)
          · intro nx _ hs _ _ _ _
            exact halts hs (by decide +kernel) (by decide +kernel)
        · intro nx _ hs _ _ _ _
          exact halts hs (by decide +kernel) (by decide +kernel)
      · intro nx _ hs _ _ _ _
        exact halts hs (by decide +kernel) (by decide +kernel)
    · intro nx _ hs _ _ _ _
      exact halts hs (by decide +kernel) (by decide +kernel)
  · intro nx _ hs _ _ _ _
    exact halts hs (by decide +kernel) (by decide +kernel)

end Blanc.Lift.UniswapV4.PositionManager.TransferWalk
