import Blanc.Lift.UniswapV4.PoolManager.ClaimTransferStores
import Blanc.Lift.UniswapV4.PoolManager.ClearDelta

/-! Exact successful balance updates in the deployed ERC-6909 transfer and transferFrom arms. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- The full-word claim balance key at the callee, given a padded holder address. -/
def claimKey (holder id : U256) : U256 :=
  keccakTwoWords id (keccakTwoWords holder 4)

/-- The operator permission slot `isOperator[owner][operator]` at the callee. -/
def claimOperatorKey (owner operator : U256) : U256 :=
  keccakTwoWords operator (keccakTwoWords owner 3)

/-- The claim allowance slot `allowance[owner][spender][id]` at the callee. -/
def claimAllowKey (owner spender id : U256) : U256 :=
  keccakTwoWords id (keccakTwoWords spender (keccakTwoWords owner 5))

theorem claim_read_two (m : Memory) (left right : U256) :
    (((m.write (Bytes.toU256 []).toNat left.toBytes).write (Bytes.toU256 [0x20]).toNat right.toBytes).read
      (Bytes.toU256 []).toNat (Bytes.toU256 [0x40]).toNat).1.keccak = keccakTwoWords left right := by
  rw [show (Bytes.toU256 []).toNat = 0 by decide, show (Bytes.toU256 [0x20]).toNat = 32 by decide,
    show (Bytes.toU256 [0x40]).toNat = 64 by decide, clear_delta_preimage]
  rfl

private theorem claim_runp_log4 {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {f : SFunc} {off sz t0 t1 t2 t3 : U256} {rest : List U256} {mem : Memory} {w : World}
    {o : Outcome} {Q : Outcome → Prop}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.next (.plain (.log 4)) f) o)
    (hst : s.stack = off :: sz :: t0 :: t1 :: t2 :: t3 :: rest) (hm : s.memory.ByteEq mem)
    (hw : s.world = w)
    (k : ∀ s', SFunc.RunP (StepIn T) cert.prog ctx s' f o → s'.stack = rest →
      s'.memory.ByteEq mem → s'.world = w → Q o) : Q o := by
  cases hs with
  | next step tail =>
    have stack : s.stack = off :: sz :: [t0, t1, t2, t3] ++ rest := hst
    obtain ⟨hst', hm', hw'⟩ := step_log stack rfl step.run
    exact k _ tail hst' (fun j => (hm' j).trans (hm j)) (hw'.trans hw)

theorem claim_return_world {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {words : List U256} {m : Memory} {w : World} {o : Outcome}
    {x0 x1 x2 x3 x4 x5 x6 : U256}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0279_c125 o)
    (hst : s.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: words)
    (hm : s.memory.ByteEq m) (hw : s.world = w) :
    FinishedPred (fun _ st => st.world = w) o := by
  dsimp only [t_0279_c125] at hs
  step_runp_all
  norm_stack_runp hst
  apply claim_runp_log4 hs hst hm hw
  intro s hs hst hm hw
  step_runp_all
  exact runp_last_return_fin (fun _ h => h) hs hst hm hw

private theorem claim_return_jump {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {words : List U256} {m : Memory} {w : World} {o : Outcome}
    {x0 x1 x2 x3 x4 x5 x6 : U256} {g : SFunc}
    (found : g = t_0279_c125)
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s g o)
    (hst : s.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: x6 :: words)
    (hm : s.memory.ByteEq m) (hw : s.world = w) :
    FinishedPred (fun _ st => st.world = w) o := by
  subst found
  exact claim_return_world hs hst hm hw

private theorem transfer_after_credit {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {credit key amount target id : U256} {rest : List U256} {m : Memory} {w₁ : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2bd9_c208 o)
    (hst : s.stack = credit :: key :: amount :: target :: id :: rest) (hm : s.memory.ByteEq m)
    (hw : s.world = w₁) :
    FinishedPred (fun _ st => ClaimStore ctx key credit w₁ st.world) o := by
  dsimp only [t_2bd9_c208] at hs
  step_runp_all
  apply claim_runp_sstore hs hst hm hw
  intro s hs hst hm write
  have hw : s.world = s.world := rfl
  step_runp_all
  apply runp_jump hs hst hm hw
  intro s g hg hs hst hm hw
  have found : cert.prog[125]? = some t_0279_c125 := rfl
  rw [found] at hg
  have eq := Option.some.inj hg
  subst g
  have ret := claim_return_world hs hst hm hw
  cases o with
  | returned _ => exact ret
  | halted ex => cases ex with
    | finished _ _ => dsimp only [FinishedPred] at ret ⊢; rwa [ret]
    | reverted | halted => trivial

private theorem transfer_after_debit {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {debit key receiver amount id : U256} {rest : List U256} {m : Memory}
    {w : World} {o : Outcome} (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2bb4_c208 o)
    (hst : s.stack = debit :: key :: receiver :: mask160 :: amount :: id :: rest)
    (hm : s.memory.ByteEq m) (hw : s.world = w)
    (less : debit.toNat + amount.toNat = (claimStored ctx w key).toNat) :
    FinishedPred (fun _ st => ClaimMove ctx key (claimKey (receiver &&& mask160) id) w st.world) o := by
  dsimp only [t_2bb4_c208] at hs
  step_runp_all
  apply claim_runp_sstore hs hst hm hw
  intro s hs hst hm write
  have hw : s.world = s.world := rfl
  step_runp_all
  norm_stack_runp hst
  rw [claim_read_two, claim_read_two] at hst
  apply claim_runp_sload hs hst hm hw
  intro s hs hst hm hw
  step_runp_all
  apply runp_callNext_fin hs hst hm hw
  · intro s g oc hg hst hm hw hs
    have found : cert.prog[124]? = some t_2ffa_c124 := rfl
    rw [found] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact claim_credit_run hs hst hm hw
  · intro _ s _ _ _ ⟨more, hst, hm, hw⟩ hs
    have ret := transfer_after_credit hs hst hm hw
    cases o with
    | returned _ => exact ret
    | halted ex => cases ex with
      | finished _ _ => exact ClaimMove.of_stores write ret less more
      | reverted | halted => trivial

/-- The successful deployed transfer balance path debits the caller and credits the decoded
holder, using the full ID word in both hashes. -/
theorem claim_transfer_balance_body {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {receiver amount id : U256} {rest : List U256} {m : Memory} {w : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2b8f_c208 o)
    (hst : s.stack = amount :: id :: receiver :: mask160 :: rest)
    (hm : s.memory.ByteEq m) (hw : s.world = w) :
    FinishedPred (fun _ st => ClaimMove ctx (claimKey ctx.caller.toU256 id)
      (claimKey (receiver &&& mask160) id) w st.world) o := by
  dsimp only [t_2b8f_c208] at hs
  step_runp_all
  norm_stack_runp hst
  rw [claim_read_two, claim_read_two] at hst
  apply claim_runp_sload hs hst hm hw
  intro s hs hst hm hw
  step_runp_all
  apply runp_callNext_fin hs hst hm hw
  · intro s g oc hg hst hm hw hs
    have found : cert.prog[123]? = some t_2fed_c123 := rfl
    rw [found] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact claim_debit_run hs hst hm hw
  · intro _ s _ _ _ ⟨less, hst, hm, hw⟩ hs
    exact transfer_after_debit hs hst hm hw less

private theorem c122_decode_run {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {sz ret : U256} {rest : List U256} {mem : Memory} {w : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2d85_c122 o)
    (hst : s.stack = sz :: ret :: rest) (hm : s.memory.ByteEq mem) (hw : s.world = w) :
    ReturnsPred (fun s' =>
      calldataWord ctx.calldata 4 = calldataWord ctx.calldata 4 &&& mask160 ∧
      s'.stack = calldataWord ctx.calldata 0x44 :: calldataWord ctx.calldata 0x24 ::
        calldataWord ctx.calldata 4 :: rest ∧
      s'.memory.ByteEq mem ∧ s'.world = w) o := by
  dsimp only [t_2d85_c122] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    dsimp only [t_2db0_c122] at hs
    step_runp_all
    apply runp_branch hs hst hm hw
    · intro s ok hs hst hm hw
      have h4 : (Bytes.toU256 [0x04]).toNat = 4 := by decide
      have h24 : (Bytes.toU256 [0x24]).toNat = 0x24 := by decide
      have h44 : (Bytes.toU256 [0x44]).toNat = 0x44 := by decide
      have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
      rw [h4, hmask] at ok
      have clean : calldataWord ctx.calldata 4 = calldataWord ctx.calldata 4 &&& mask160 :=
        u256_sub_eq_zero_iff_eq.mp ok
      dsimp only [t_2dd0_c122] at hs
      step_runp_all
      rw [h4, h24, h44] at hst
      apply runp_ret hs hst hm hw
      intro next hst hm hw'
      exact ⟨clean, hst, hm, hw'⟩
    · intro s _ hs hst hm hw
      dsimp only [t_0330_c122] at hs
      step_runp_all
      exact runp_last_revert_ret hs
  · intro s _ hs hst hm hw
    dsimp only [t_0330_c122] at hs
    step_runp_all
    exact runp_last_revert_ret hs

/-- The deployed `transfer(address,uint256,uint256)` entry (`0x095bcdb6`) decodes the receiver,
id, and amount and moves the caller's claim balance to the receiver. -/
theorem c208_transfer_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_2b6c_c208 o)
    (hst : s.stack = rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    FinishedPred (fun _ st =>
      let receiver := (calldataWord ctx.calldata 4).toAddress
      let id := calldataWord ctx.calldata 0x24
      ClaimMove ctx (claimKey ctx.caller.toU256 id) (claimKey receiver.toU256 id) w0 st.world) o := by
  dsimp only [t_2b6c_c208] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    dsimp only [t_2b72_c208] at hs
    step_runp_all
    apply runp_callNext_fin hs hst hm hw
    · intro s g oc hg hst hm hw hs
      have found : cert.prog[122]? = some t_2d85_c122 := rfl
      rw [found] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c122_decode_run hs hst hm hw
    · intro _ s _ _ _ ⟨_, hst, hm, hw⟩ hs
      have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
      rw [hmask] at hst
      have mv := claim_transfer_balance_body hs hst hm hw
      rwa [mask160_and_toAddress_toU256] at mv
  · intro s _ hs hst hm hw
    dsimp only [t_0330_c208] at hs
    step_runp_all
    exact runp_last_revert_fin hs

private theorem transferFrom_after_credit {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {credit key amount topic sender receiver id : U256} {rest : List U256} {m : Memory}
    {w₁ : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_025f_c2 o)
    (hst : s.stack = credit :: key :: amount :: (Nat.toU256 0x279) :: topic :: sender ::
      receiver :: id :: rest)
    (hm : s.memory.ByteEq m) (hw : s.world = w₁) :
    FinishedPred (fun _ st => ClaimStore ctx key credit w₁ st.world) o := by
  dsimp only [t_025f_c2] at hs
  step_runp_all
  apply claim_runp_sstore hs hst hm hw
  intro s hs hst hm write
  have hw : s.world = s.world := rfl
  step_runp_all
  apply runp_jump hs hst hm hw
  intro s g hg hs hst hm hw
  have found : cert.prog[155]? = some t_0279_c155 := rfl
  rw [found] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  have ret := claim_return_jump rfl hs hst hm hw
  cases o with
  | returned _ => exact ret
  | halted ex => cases ex with
    | finished _ _ => dsimp only [FinishedPred] at ret ⊢; rwa [ret]
    | reverted | halted => trivial

private theorem transferFrom_after_debit {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {debit key receiver topic sender amount id : U256} {rest : List U256} {m : Memory}
    {w : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_023a_c2 o)
    (hst : s.stack = debit :: key :: receiver :: mask160 :: (Nat.toU256 0x279) :: topic ::
      sender :: amount :: id :: rest)
    (hm : s.memory.ByteEq m) (hw : s.world = w)
    (less : debit.toNat + amount.toNat = (claimStored ctx w key).toNat) :
    FinishedPred (fun _ st => ClaimMove ctx key (claimKey (receiver &&& mask160) id) w st.world) o := by
  dsimp only [t_023a_c2] at hs
  step_runp_all
  apply claim_runp_sstore hs hst hm hw
  intro s hs hst hm write
  have hw : s.world = s.world := rfl
  step_runp_all
  norm_stack_runp hst
  rw [claim_read_two, claim_read_two] at hst
  apply claim_runp_sload hs hst hm hw
  intro s hs hst hm hw
  step_runp_all
  apply runp_callNext_fin hs hst hm hw
  · intro s g oc hg hst hm hw hs
    have found : cert.prog[124]? = some t_2ffa_c124 := rfl
    rw [found] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact claim_credit_run hs hst hm hw
  · intro _ s _ _ _ ⟨more, hst, hm, hw⟩ hs
    have ret := transferFrom_after_credit hs hst hm hw
    cases o with
    | returned _ => exact ret
    | halted ex => cases ex with
      | finished _ _ => exact ClaimMove.of_stores write ret less more
      | reverted | halted => trivial

/-- The shared balance-move tail of `transferFrom` (`t_0219_c2` .. `t_0279_c155`) debits `sender`
and credits `receiver`, using the full ID word in both hashes. -/
theorem c2_transferFrom_balance_body {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {receiver topic sender amount id : U256} {rest : List U256} {m : Memory} {w : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0219_c2 o)
    (hst : s.stack = receiver :: mask160 :: (Nat.toU256 0x279) :: topic :: sender :: amount :: id :: rest)
    (hm : s.memory.ByteEq m) (hw : s.world = w) :
    FinishedPred (fun _ st =>
      ClaimMove ctx (claimKey sender id) (claimKey (receiver &&& mask160) id) w st.world) o := by
  dsimp only [t_0219_c2] at hs
  step_runp_all
  rw [claim_read_two, claim_read_two] at hst
  apply claim_runp_sload hs hst hm hw
  intro s hs hst hm hw
  step_runp_all
  apply runp_callNext_fin hs hst hm hw
  · intro s g oc hg hst hm hw hs
    have found : cert.prog[123]? = some t_2fed_c123 := rfl
    rw [found] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact claim_debit_run hs hst hm hw
  · intro _ s _ _ _ ⟨less, hst, hm, hw⟩ hs
    exact transferFrom_after_debit hs hst hm hw less

/-- World effect of a successful `transferFrom`: either a direct balance move (caller is sender,
caller is operator, or allowance is `type(uint256).max`), or a checked allowance debit followed
by the balance move. -/
inductive TransferFromBodyEffect (ctx : CallContext) (sender recipient : Address) (id : U256)
    (w w' : World) : Prop where
  | direct (move : ClaimMove ctx (claimKey sender.toU256 id) (claimKey recipient.toU256 id) w w')
  | withAllow (wMid : World) (val : U256)
      (notSelf : ctx.caller ≠ sender)
      (notOp : (claimStored ctx w (claimOperatorKey sender.toU256 ctx.caller.toU256) &&& 0xff) = 0)
      (notMax : claimStored ctx w (claimAllowKey sender.toU256 ctx.caller.toU256 id) ≠ U256.max)
      (allow : ClaimStore ctx (claimAllowKey sender.toU256 ctx.caller.toU256 id) val w wMid)
      (move : ClaimMove ctx (claimKey sender.toU256 id) (claimKey recipient.toU256 id) wMid w')

private theorem transferFrom_jump_c2 {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {receiver topic sender amount id : U256} {rest : List U256} {m : Memory} {w0 : World}
    {o : Outcome} {jIdx : Nat} {d : U256}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s (.jump jIdx) o)
    (hj : cert.prog[jIdx]? = some t_0219_c2)
    (hst : s.stack = d :: receiver :: mask160 :: (Nat.toU256 0x279) :: topic :: sender ::
      amount :: id :: rest)
    (hm : s.memory.ByteEq m) (hw : s.world = w0)
    (hrec : receiver &&& mask160 = receiver.toAddress.toU256)
    (hsend : sender = sender.toAddress.toU256) :
    FinishedPred (fun _ st =>
      ClaimMove ctx (claimKey sender.toAddress.toU256 id) (claimKey receiver.toAddress.toU256 id)
        w0 st.world) o := by
  apply runp_jump hs hst hm hw
  intro s g hg hs hst hm hw
  rw [hj] at hg
  obtain ⟨rfl⟩ := Option.some.inj hg
  have mv := c2_transferFrom_balance_body hs hst hm hw
  rw [hrec] at mv
  rwa [← hsend]

private theorem transferFrom_c3_to_c2 {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {x0 x1 receiver topic sender amount id : U256} {rest : List U256} {m : Memory} {w0 : World}
    {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_02d3_c3 o)
    (hst : s.stack = x0 :: x1 :: receiver :: mask160 :: (Nat.toU256 0x279) :: topic :: sender ::
      amount :: id :: rest)
    (hm : s.memory.ByteEq m) (hw : s.world = w0)
    (hrec : receiver &&& mask160 = receiver.toAddress.toU256)
    (hsend : sender = sender.toAddress.toU256) :
    FinishedPred (fun _ st =>
      ClaimMove ctx (claimKey sender.toAddress.toU256 id) (claimKey receiver.toAddress.toU256 id)
        w0 st.world) o := by
  dsimp only [t_02d3_c3] at hs
  step_runp_all
  exact transferFrom_jump_c2 hs (show cert.prog[2]? = some t_0219_c2 from rfl) hst hm hw hrec hsend

private theorem transferFrom_c1_branch {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {cond receiver topic sender amount id : U256} {rest : List U256} {m : Memory} {w0 : World}
    {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0214_c1 o)
    (hst : s.stack = cond :: receiver :: mask160 :: (Nat.toU256 0x279) :: topic :: sender ::
      amount :: id :: rest)
    (hm : s.memory.ByteEq m) (hw : s.world = w0)
    (hsend : sender = sender &&& mask160)
    (hcond : cond ≠ 0 → ctx.caller ≠ sender.toAddress ∧
      (claimStored ctx w0 (claimOperatorKey sender.toAddress.toU256 ctx.caller.toU256) &&& 0xff) = 0) :
    FinishedPred (fun _ st =>
      TransferFromBodyEffect ctx sender.toAddress receiver.toAddress id w0 st.world) o := by
  have hsend' : sender = sender.toAddress.toU256 := hsend.trans (mask160_and_toAddress_toU256 sender)
  have hrec' : receiver &&& mask160 = receiver.toAddress.toU256 := mask160_and_toAddress_toU256 _
  dsimp only [t_0214_c1] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    have mv := c2_transferFrom_balance_body hs hst hm hw
    rw [hrec', hsend'] at mv
    cases o with
    | returned _ => exact mv
    | halted ex => cases ex with
      | finished _ _ => exact .direct mv
      | reverted | halted => trivial
  · intro s nz hs hst hm hw
    obtain ⟨notSelf, notOp⟩ := hcond nz
    dsimp only [t_0287_c1] at hs
    step_runp_all
    have hcaller : ctx.caller.toU256.and mask160 = ctx.caller.toU256 :=
      (mask160_and_toAddress_toU256 _).trans (congrArg Address.toU256 (toAddress_toU256 _))
    have h5 : Bytes.toU256 [0x05] = (5 : U256) := by decide
    rw [h5, claim_read_two, hcaller, claim_read_two, claim_read_two] at hst
    apply claim_runp_sload hs hst hm hw
    intro s hs hst hm hw
    step_runp_all
    apply runp_branch hs hst hm hw
    · intro s _ hs hst hm hw
      have mv := transferFrom_c3_to_c2 hs hst hm hw hrec' hsend'
      cases o with
      | returned _ => exact mv
      | halted ex => cases ex with
        | finished _ _ => exact .direct mv
        | reverted | halted => trivial
    · intro s nzMax hs hst hm hw
      have maxEq : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = U256.max := by decide
      have notMax : claimStored ctx w0 (claimAllowKey sender.toAddress.toU256 ctx.caller.toU256 id) ≠
          U256.max := by
        intro eq
        apply nzMax
        unfold claimAllowKey at eq
        rw [maxEq, hsend', eq]
        exact U256.sub_self _
      dsimp only [t_02da_c1] at hs
      step_runp_all
      norm_stack_runp hst
      apply runp_callNext_fin hs hst hm hw
      · intro s g oc hg hst hm hw hs
        have found : cert.prog[123]? = some t_2fed_c123 := rfl
        rw [found] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact claim_debit_run hs hst hm hw
      · intro _ s _ _ _ ⟨_, hst, hm, hw⟩ hs
        dsimp only [t_02e3_c1] at hs
        step_runp_all
        rw [h5, claim_read_two, hcaller, claim_read_two, claim_read_two] at hst
        apply claim_runp_sstore hs hst hm hw
        intro s hs hst hm allowStore
        have hw : s.world = s.world := rfl
        step_runp_all
        apply runp_jump hs hst hm hw
        intro s g hg hs hst hm hw
        have found : cert.prog[3]? = some t_02d3_c3 := rfl
        rw [found] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        have mv := transferFrom_c3_to_c2 hs hst hm hw hrec' hsend'
        cases o with
        | returned _ => exact mv
        | halted ex => cases ex with
          | finished _ _ =>
            rw [hsend'] at allowStore
            exact .withAllow _ _ notSelf notOp notMax allowStore mv
          | reverted | halted => trivial

private theorem transferFrom_c0_after_decode {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {receiver sender : U256} {rest : List U256} {m : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_01c5_c0 o)
    (hst : s.stack = receiver :: sender :: rest) (hm : s.memory.ByteEq m) (hw : s.world = w0)
    (hsend : sender = sender &&& mask160) :
    FinishedPred (fun _ st =>
      TransferFromBodyEffect ctx sender.toAddress receiver.toAddress
        (calldataWord ctx.calldata 0x44) w0 st.world) o := by
  have hsend' : sender = sender.toAddress.toU256 := hsend.trans (mask160_and_toAddress_toU256 sender)
  have hsendAnd : sender.and mask160 = sender := hsend.symm
  dsimp only [t_01c5_c0] at hs
  step_runp_all
  norm_stack_runp hst
  have hmask : Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] = mask160 := rfl
  have h44 : (Bytes.toU256 [0x44]).toNat = 0x44 := by decide
  have h64 : (Bytes.toU256 [0x64]).toNat = 0x64 := by decide
  have h279 : Bytes.toU256 [0x02, 0x79] = Nat.toU256 0x279 := rfl
  rw [hmask, h44, h64, h279, hsendAnd] at hst
  apply runp_branch hs hst hm hw
  · intro s z hs hst hm hw
    exact transferFrom_c1_branch hs hst hm hw hsend (fun hn => (hn z).elim)
  · intro s nz hs hst hm hw
    have notSelf : ctx.caller ≠ sender.toAddress := by
      intro eq
      apply nz
      have eq' : ctx.caller.toU256 = sender := by rw [hsend', eq]
      change (if ctx.caller.toU256.eqCheck sender = 0 then (1 : U256) else 0) = 0
      rw [ite_eq_right (fun z => (U256.eqCheck_eq_zero_iff.mp z) eq')]
    dsimp only [t_030d_c0] at hs
    step_runp_all
    have hcaller : ctx.caller.toU256.and mask160 = ctx.caller.toU256 :=
      (mask160_and_toAddress_toU256 _).trans (congrArg Address.toU256 (toAddress_toU256 _))
    have h3 : Bytes.toU256 [0x03] = (3 : U256) := by decide
    rw [h3, claim_read_two, hcaller, claim_read_two] at hst
    apply claim_runp_sload hs hst hm hw
    intro s hs hst hm hw
    step_runp_all
    apply runp_jump hs hst hm hw
    intro s g hg hs hst hm hw
    have found : cert.prog[1]? = some t_0214_c1 := rfl
    rw [found] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    refine transferFrom_c1_branch hs hst hm hw hsend fun hn => ⟨notSelf, ?_⟩
    have hff : Bytes.toU256 [0xff] = (0xff : U256) := by decide
    rw [hff, hsend'] at hn
    exact U256.eqCheck_ne_zero_iff.mp hn

/-- The deployed `transferFrom(address,address,uint256,uint256)` route (`0xfe99049a` at `t_0186_c0`)
decodes sender, recipient, id, and amount, optionally checks operator status or debits finite
allowance, and moves the sender's claim balance to the recipient. -/
theorem c0_transferFrom_spec {T : Frame.Run.Node} {ctx : CallContext} {s : Frame.State}
    {rest : List U256} {mem : Memory} {w0 : World} {o : Outcome}
    (hs : SFunc.RunP (StepIn T) cert.prog ctx s t_0186_c0 o)
    (hst : s.stack = rest) (hm : s.memory.ByteEq mem) (hw : s.world = w0) :
    FinishedPred (fun _ st =>
      let sender := (calldataWord ctx.calldata 4).toAddress
      let recipient := (calldataWord ctx.calldata 0x24).toAddress
      let id := calldataWord ctx.calldata 0x44
      TransferFromBodyEffect ctx sender recipient id w0 st.world) o := by
  dsimp only [t_0186_c0] at hs
  step_runp_all
  apply runp_branch hs hst hm hw
  · intro s _ hs hst hm hw
    dsimp only [t_018c_c0] at hs
    step_runp_all
    apply runp_branch hs hst hm hw
    · intro s _ hs hst hm hw
      dsimp only [t_01b6_c0] at hs
      step_runp_all
      apply runp_callNext_fin hs hst hm hw
      · intro s g oc hg hst hm hw hs
        have found : cert.prog[126]? = some t_2d3f_c126 := rfl
        rw [found] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact c126_spec hs hst hm hw
      · intro _ s _ _ _ ⟨hsend, hst, hm, hw⟩ hs
        dsimp only [t_01bd_c0] at hs
        step_runp_all
        apply runp_callNext_fin hs hst hm hw
        · intro s g oc hg hst hm hw hs
          have found : cert.prog[127]? = some t_2d62_c127 := rfl
          rw [found] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          exact c127_spec hs hst hm hw
        · intro _ s _ _ _ ⟨_, hst, hm, hw⟩ hs
          exact transferFrom_c0_after_decode hs hst hm hw hsend
    · intro s _ hs hst hm hw
      dsimp only [t_0330_c0] at hs
      step_runp_all
      exact runp_last_revert_fin hs
  · intro s _ hs hst hm hw
    dsimp only [t_0330_c0] at hs
    step_runp_all
    exact runp_last_revert_fin hs

end Blanc.Lift.UniswapV4.PoolManager
