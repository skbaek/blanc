import Blanc.Lift.UniswapV4.PoolManager.CollectFeesSpine
import Blanc.Lift.UniswapV4.PoolManager.ClearDelta
import Blanc.Lift.UniswapV4.PoolManager.SettleEntry

/-! The deployed take entry and debit on its parent frame. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- The actual debit instruction precedes the transfer. The two addresses and the
amount come from the public calldata, and the debited account is the caller. -/
def TakeDebitAt (F : Frame.Run.Node) (sel : U256) : Prop :=
  let ctx := F.start.context
  let tok := Bytes.toU256 (ctx.calldata.sliceD 4 32 0)
  let toWord := Bytes.toU256 (ctx.calldata.sliceD 36 32 0)
  let amount := Bytes.toU256 (ctx.calldata.sliceD 68 32 0)
  ctx.value = 0 ∧ V4.Unlocked F.start.state.world ∧ amount.toNat < 2^127 ∧
    tok = tok &&& mask160 ∧ toWord = toWord &&& mask160 ∧
    ∃ call, QuietPrefix F call ∧ SFunc.RunSpine cert call (.callNext 129 t_2b67_c209) none ∧
      call.start.context = ctx ∧ call.start.state.world = F.start.state.world ∧
      call.start.state.memory.ByteEq c0InitMem ∧
      call.start.state.stack = [Bytes.toU256 [0x30,0xf0], tok, 0 - amount, ctx.caller.toU256,
        Bytes.toU256 [0x2b,0x67], tok, toWord, amount, Bytes.toU256 [0x0e,0x2f], sel]

private theorem take_debit {F m nd : Frame.Run.Node} {sel : U256} (frame : V4.Proof.ManagerFrame F)
    (hs : SFunc.RunSpine cert nd t_2ae0_c209 none) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = [sel]) (hm : nd.start.state.memory.ByteEq c0InitMem)
    (hw : nd.start.state.world = F.start.state.world) :
    SwapInputWalk F m (TakeDebitAt F sel) nd none := by
  let tok := Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0)
  let toWord := Bytes.toU256 (F.start.context.calldata.sliceD 36 32 0)
  let amount := Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0)
  dsimp only [t_2ae0_c209] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx value hs hc hst hm hw
  dsimp only [t_2ae6_c209] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx _ hs hc hst hm hw
  dsimp only [t_2b10_c209] at hs
  step_spine_all
  refine WithQuietPrefix.readCall (g := t_2d3f_c126) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (Q := fun mid => tok = tok &&& mask160 ∧ mid.start.state.stack = [tok, sel] ∧ mid.start.state.memory.ByteEq c0InitMem) ?_ ?_
  · intro inner mid run cx st mem world
    have rp := run.toRunP (ex := .reverted [] inner.start.state) (VisitOf.self inner.run) (fun h => by cases h)
    rw [cx] at rp
    obtain ⟨clean, stack, kept, _⟩ := c126_spec rp st mem world
    exact ⟨clean, stack, kept⟩
  intro mid hs hc data hw
  obtain ⟨tokClean, hst, hm⟩ := data
  dsimp only [t_2b17_c209] at hs
  step_spine_all
  refine WithQuietPrefix.readCall (g := t_2d62_c127) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (Q := fun mid => toWord = toWord &&& mask160 ∧ mid.start.state.stack = [toWord, tok, sel] ∧
      mid.start.state.memory.ByteEq c0InitMem) ?_ ?_
  · intro inner mid run cx st mem world
    have rp := run.toRunP (ex := .reverted [] inner.start.state) (VisitOf.self inner.run) (fun h => by cases h)
    rw [cx] at rp
    obtain ⟨clean, stack, kept, _⟩ := c127_spec rp st mem world
    exact ⟨clean, stack, kept⟩
  intro mid hs hc data hw
  obtain ⟨toClean, hst, hm⟩ := data
  dsimp only [t_2b1f_c209] at hs
  repeat step_spine_input
  refine cpsStep_branch hs hc hst hm hw ?_ (fun _ _ run _ _ _ _ => swapInput_reject run (by decide +kernel))
  intro nx openLock hs hc hst hm hw
  have unlocked := (v4_unlocked_eq_tload _).2 ((eq_of_beq frame.runsAs) ▸ U256.eqCheck_eq_zero_iff.mp openLock)
  dsimp only [t_2b4b_c209] at hs
  step_spine_all
  try norm_stack hst
  refine WithQuietPrefix.readCall (g := t_30aa_c128) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (Q := fun mid => amount.toNat < 2^127 ∧ mid.start.state.stack = [amount, Bytes.toU256 [0x2b,0x67],
      tok, toWord, amount, Bytes.toU256 [0x0e,0x2f], sel] ∧ mid.start.state.memory.ByteEq c0InitMem) ?_ ?_
  · intro inner mid run cx st mem world
    have rp := run.toRunP (ex := .reverted [] inner.start.state) (VisitOf.self inner.run) (fun h => by cases h)
    obtain ⟨small, stack, kept, _⟩ := c128_spec rp st mem world
    have sign : U256.signextend 15 amount = amount := signextend_15_of_lt small
    change mid.start.state.stack = (U256.signextend 15 amount) :: _ at stack
    rw [sign] at stack
    exact ⟨small, stack, kept⟩
  intro mid hs hc data hw
  obtain ⟨small, hst, hm⟩ := data
  dsimp only [t_2b5a_c209] at hs
  step_spine_all
  try norm_stack hst
  intro path _ _ _
  refine ⟨value, unlocked, small, tokClean, toClean, _, path, hs, hc, hw, hm, ?_⟩
  change _ = _ :: _ :: U256.signextend 15 (0 - amount) :: _ at hst
  rwa [clear_neg_signextend small] at hst

/-- Every successful public take reaches the debit with the signed negative amount
before making any external call. Both native and token withdrawals use this prefix. -/
theorem manager_take_debit {F : Frame.Run.Node} (frame : V4.Proof.ManagerFrame F)
    (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x0b0d9c09) :
    TakeDebitAt F (managerSelectorWord F.start.context) := by
  obtain ⟨last, atLast, final⟩ := spine_last_finish F.run finish
  have member : last ∈ Frame.Run.spine F.run := List.mem_of_getElem? (by rwa [← List.getLast?_eq_getElem?])
  have bound : (IsCallNode last || IsFinishNode last) = true := by rw [final, Bool.or_true]
  rw [entry]
  exact manager_frame_selectSpine (R := SwapInputWalk F last (TakeDebitAt F (Nat.toU256 0x0b0d9c09))) (idx := 209) (fuel := 32)
    frame finish sized entry (by decide) (by decide +kernel) rfl (fun _ => take_debit frame)
    (.refl F) List.suffix_rfl member bound


/-- The state at the actual transfer instruction, after posting the withdrawal. -/
structure TakeTransferAt (F call : Frame.Run.Node) (tok toWord amount sel : U256) : Prop where
  prefixPath : QuietPrefix F call
  run : SFunc.RunSpine cert call (.callNext 130 t_0e2f_c209) none
  context : call.start.context = F.start.context
  stack : call.start.state.stack = [Bytes.toU256 [0x31,0xf8], tok, toWord, amount, Bytes.toU256 [0x0e,0x2f], sel]
  memory : ∀ j, 64 ≤ j → call.start.state.memory.byteAt j = c0InitMem.byteAt j
  persistent : call.start.state.world.state = F.start.state.world.state
  debit : let a := F.start.context.recipient
    let s := deltaSlotU256 F.start.context.caller.toU256 tok
    (call.start.state.world.transientStorage.getD a .empty).get s =
      (F.start.state.world.transientStorage.getD a .empty).get s + (0 - amount)
  other : ∀ k, k ≠ deltaSlotU256 F.start.context.caller.toU256 tok → k ≠ countSlotU256 →
    (call.start.state.world.transientStorage.getD F.start.context.recipient .empty).get k =
      (F.start.state.world.transientStorage.getD F.start.context.recipient .empty).get k

/-- The withdrawal debits the caller in the selected currency before the first
external transfer. This portion of the frame has the same behavior for ether and tokens. -/
theorem manager_take_transfer {F : Frame.Run.Node} (frame : V4.Proof.ManagerFrame F)
    (finish : Frame.rawFinished F.exit = true) (sized : V4.Proof.FrameSized F)
    (entry : managerSelectorWord F.start.context = Nat.toU256 0x0b0d9c09)
    (distinct : deltaSlotU256 F.start.context.caller.toU256
      (Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0)) ≠ countSlotU256) :
    let tok := Bytes.toU256 (F.start.context.calldata.sliceD 4 32 0)
    let dst := Bytes.toU256 (F.start.context.calldata.sliceD 36 32 0)
    let amount := Bytes.toU256 (F.start.context.calldata.sliceD 68 32 0)
    ∃ call, TakeTransferAt F call tok dst amount (managerSelectorWord F.start.context) := by
  intro tok dst amount
  obtain ⟨_, _, small, _, _, call, pre, run, ctx, world, mem, stack⟩ := manager_take_debit frame finish sized entry
  let entries (i : Nat) := [173, 193].contains i
  have closed := SFunc.returnTree_closed (c := cert) (messages := false) (entry := entries) (by decide +kernel)
  have member := pre.suffix.subset (List.mem_of_getElem? (spine_zero call.run))
  obtain ⟨_, eqExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F call).mpr member
  cases run with
  | callHalt _ found _ hn _ body =>
    cases Option.some.inj (found.symm.trans (show cert.prog[129]? = some t_30f0_c129 from rfl))
    obtain ⟨_, impossible⟩ := body.return_of_finished
      (SFunc.returnTree_closed (entry := entries) (messages := true) (by decide +kernel))
      (by decide +kernel) ((Blanc.Lift.parentNext_context hn).2 ▸ (eqExit ▸ finish))
    cases impossible
  | @callRet _ inner mid _ _ _ _ _ _ _ found op hn pop body _ cont =>
    cases Option.some.inj (found.symm.trans (show cert.prog[129]? = some t_30f0_c129 from rfl))
    have st := pop.stack_eq
    rw [stack, List.singleton_append] at st
    have hc := (Blanc.Lift.parentNext_context hn).1.trans ctx
    have memEq : inner.start.state.memory.ByteEq c0InitMem := fun j =>
      (congrArg (fun m => m.byteAt j) pop.memory_eq).trans (mem j)
    have rp := body.toRunP (ex := .reverted [] inner.start.state) (VisitOf.self inner.run) (fun h => by cases h)
    rw [hc] at rp
    obtain ⟨hst, kept, state, _, debit, other⟩ := c129_accountDelta_spec distinct rp (List.cons.inj st).2.symm memEq
      (pop.world_eq.trans world)
    have sign : (Bytes.toU256 [15]).signextend (0 - amount) = 0 - amount := clear_neg_signextend small
    rw [sign] at debit
    let G := ∃ site, TakeTransferAt F site tok dst amount (managerSelectorWord F.start.context)
    letI : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
    have reach : WithQuietPrefix F (fun _ _ => G) mid none := by
      have hs := cont
      have hc := body.end_context.1.trans hc
      have hm := Memory.ByteEq.refl mid.start.state.memory
      have hw : mid.start.state.world = mid.start.state.world := rfl
      dsimp only [t_2b67_c209] at hs
      step_spine_all
      intro atCall
      refine ⟨_, atCall, hs, hc, hst, fun j hj => (hm j).trans (kept j hj), ?_, ?_, ?_⟩
      · rw [hw]; exact state
      · dsimp only
        rw [hw]; exact debit
      · rw [hw]; exact other
    exact reach ((pre.trans (.step hn ((congrArg OpQuiet op).trans rfl))).trans (body.quietPrefix closed (by decide +kernel)))


/-- The native or token transfer opened by a withdrawal whose debit has been posted. -/
def TakeTransferMessage (F call : Frame.Run.Node) (tok dst amount : U256) : Prop :=
    ∃ site ∈ Frame.Run.spine F.run, IsCallNode site = true ∧ site.start.state.world = call.start.state.world ∧
      ∃ sp, nodeSpawn site = some sp ∧ sp.child.message.kind = .call ∧
        sp.child.message.context.isStatic = F.start.context.isStatic ∧
        sp.child.message.context.caller = F.start.context.recipient ∧
        (tok.toAddress = 0 → sp.child.message.context.recipient = dst.toAddress ∧
          sp.child.message.context.value = amount ∧ sp.child.message.context.calldata = []) ∧
        (tok.toAddress ≠ 0 → sp.child.message.context.recipient = tok.toAddress ∧
          sp.child.message.context.value = 0 ∧ calldataSelector sp.child.message.context.calldata = selTransfer ∧
          calldataWord sp.child.message.context.calldata 0x24 = amount)

/-- The currency, value and amount of the outgoing call in the world reached by the
debit. Native withdrawals call the recipient directly with empty calldata. -/
theorem TakeTransferAt.message {F call : Frame.Run.Node} {tok dst amount sel : U256}
    {out : Bytes} {sf : Frame.State} (atTransfer : TakeTransferAt F call tok dst amount sel)
    (finished : F.exit = .ok (.finished out sf)) (rules : F.start.context.block.rules.stateGas = none) :
    TakeTransferMessage F call tok dst amount := by
  have run := atTransfer.run
  have stack := atTransfer.stack
  have enter {inner : Frame.Run.Node} {ek : Option Frame.Run.Node} {dest : U256}
      (next : call.parentNext = some inner) (pop : PopBurn [dest] call.start.state inner.start.state)
      (body : SFunc.RunSpine cert inner t_31f8_c130 ek) (post : ∀ mid, ek = some mid → PostCallQuiet mid) : TakeTransferMessage F call tok dst amount := by
    have st := pop.stack_eq
    rw [stack, List.singleton_append] at st
    have loc := atTransfer.prefixPath.suffix
    rw [spine_of_parentNext_some next] at loc
    have innerLoc := (List.suffix_cons _ _).trans loc
    have member := innerLoc.subset (List.mem_of_getElem? (spine_zero inner.run))
    obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F inner).mpr member
    have free : call.start.state.memory.wordAt 64 = Bytes.toU256 [0xa0] :=
      (Memory.wordAt_eq_of_agreeOn (show call.start.state.memory.AgreeOn 64 (64+32) c0InitMem from
        fun j lo _ => atTransfer.memory j lo)).trans (Memory.wordAt_write_self _ _ _)
    exact currency_transfer_call body ((Blanc.Lift.parentNext_context next).1.trans atTransfer.context)
      (List.cons.inj st).2.symm (fun j => congrArg (fun m => m.byteAt j) pop.memory_eq) pop.world_eq
      (sameExit.trans finished) innerLoc.subset rules free post
  cases run with
  | callHalt _ found _ hn pop body =>
    cases Option.some.inj (found.symm.trans (show cert.prog[130]? = some t_31f8_c130 from rfl))
    exact enter hn pop body (fun _ h => by cases h)
  | callRet _ _ found _ hn pop body _ cont =>
    cases Option.some.inj (found.symm.trans (show cert.prog[130]? = some t_31f8_c130 from rfl))
    exact enter hn pop body (fun _ h => by cases Option.some.inj h; exact PostCallQuiet.dest_stop cont)

end Blanc.Lift.UniswapV4.PoolManager
