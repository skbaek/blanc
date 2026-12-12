import Blanc.Composition.Uniswap.V4.Proof.AsAskedSpine
import Blanc.Composition.Uniswap.V4.Proof.LiquidityCallRequest
import Blanc.Composition.Uniswap.V4.Proof.RequestSlices
import Blanc.Lift.UniswapV4.PositionManager.EndsTree

/-! # A finished request made its liquidity call (`LiquidityRoundCalls`)

Goal `blanc-uniswap-line-v1`. A frame of the position manager entered with a request
`pay.before ++ a :: pay.after` (as `modifyLiquiditiesWithoutUnlock`, or as `unlockCallback`)
whose payment only settles and whose action `a` is an increase, a decrease or a mint, that
finished, has a node of its spine that sends the manager `modifyLiquidity` with a successful result
(`liquidityRoundCalls`).

The frame is walked from its first instruction in `Ends F (RoundCalled F)` (if the node lies on
`F`'s spine and `F` finished, the call was made), as the relation `RoundRel F n r` of the loop's
round `r` (`n` is the round of `a`), through the generic shells and loop
(`ShellLoop.withoutUnlockFrameG`, `CallbackActions.callbackFrameOkG`). A round before `n` crosses
the dispatcher's call as a helper with no finishing leaf (`Ends.call`): the certificate hands back
the loop's stack. Round `n` walks the dispatcher to `a`'s handler, and the handler to the call
`_modifyLiquidity` (`295`) makes at `0x5791`: the target is the manager word the code pushes, the
data begins with the selector `_modifyLiquidity` stored at the free pointer it reads (`modify295Ends`,
the encoder's later writes all lie above the selector's four bytes). A successful call gives the
conclusion; a failed one reverts. Rounds after `n` are not walked (the relation is vacuous there).
-/

namespace Blanc.V4.Proof.RoundCallsRequest

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager
open HandlerKit HandlerEntry TailKit
open Blanc.V4.Proof.LiquidityCallRequest (RoundOk round_low)
open Blanc.Lift.UniswapV4.PositionManager.CallbackActions (callbackData callbackCount callbackParams)
open Blanc.Lift.UniswapV4.PositionManager.ShellLoop (wuActions wuCount wuParams)

/-- **The liquidity call was made**: a node of `F`'s spine sent the manager `modifyLiquidity`, and
the call succeeded. -/
def RoundCalled (F : Frame.Run.Node) : Prop :=
  ∃ x ∈ Frame.Run.spine F.run, ∃ s, nodeSpawn x = some s ∧
    s.child.message.context.recipient = manager ∧
    calldataSelector s.child.message.context.calldata = selModifyLiquidity ∧
    ∃ out gl sg w sub tr, s.result = .ok (.success out gl sg w sub tr)

/-- **Round `r`'s walk relation** for a request whose liquidity action is round `n`: up to round
`n`, `Ends` of the call. -/
def RoundRel (F : Frame.Run.Node) (n r : Nat) (nd : Frame.Run.Node) (e : Option Frame.Run.Node) : Prop :=
  r ≤ n → Ends F (RoundCalled F) nd e

/-- `Ends` carries the loop's walks: a closed region reverts, a region with no finishing leaf passes
`Ends` back from its return. -/
instance {F : Frame.Run.Node} {Q : Prop} : LoopWalkF (Ends F Q) where
  irr h := Ends.irr h
  closed hq hent hs hf hn := TailWalk.closed hs ⟨⟨_, _, hq, hent, hf⟩, hn⟩
  quiet _ hs _ hn hend := Ends.of_tree fin_checked hs hn hend

instance {F : Frame.Run.Node} {n r : Nat} : LoopWalkF (RoundRel F n r) where
  step hop quiet noStore next k := fun h =>
    SpineStep.step (R := Ends F (RoundCalled F)) hop quiet noStore next (k h)
  cut hop quiet noStore last := fun _ => SpineCut.cut (R := Ends F (RoundCalled F)) hop quiet noStore last
  irr h := fun hr => Ends.irr (h hr)
  closed hq hent hs hf hn := fun _ => LoopWalkF.closed (R := Ends F (RoundCalled F)) hq hent hs hf hn
  quiet hent hs hf hn hend := fun hr =>
    LoopWalkF.quiet (R := Ends F (RoundCalled F)) hent hs hf hn fun mid same => hend mid same hr

/-- **The liquidity round's walk at the dispatcher's call**: from round `n`'s call node of the
dispatcher (`0x3794`), its action passing `RoundOk acts n`, the call is made if the frame finishes.
-/
def RoundNWalk (F : Frame.Run.Node) (acts : List PosmAction) (n : Nat) : Prop :=
  ∀ (nd : Frame.Run.Node) (ek : Option Frame.Run.Node) (M : Memory) (act p q R2 : U256)
    (rest : List U256), RoundOk acts n act p →
    SFunc.RunPrefix cert nd (.callNext 239 t_379e_c240) ek → nd.start.context = F.start.context →
    nd.start.state.stack = Bytes.toU256 [0x37, 0xfc] :: act :: p :: q :: R2 :: rest →
    nd.start.state.memory.ByteEq M → Ends F (RoundCalled F) nd ek

/-- **Every round meets `LoopSpecG` in `RoundRel`**, given round `n`'s walk: a round before `n`
crosses the dispatcher, which finishes nothing (`Ends.call`), the certificate handing back the loop's
stack; round `n` is `walk`; the relation is empty after `n`. -/
theorem roundSpec {F : Frame.Run.Node} {acts : List PosmAction} {n : Nat} (walk : RoundNWalk F acts n) :
    LoopSpecG F (RoundRel F n) (RoundOk acts) (fun _ => True) := by
  intro r nd ek M act p q R2 rest ok _ hs hc hst hm k hr
  rcases Nat.lt_or_eq_of_le hr with lt | rfl
  · refine Ends.call fin_checked (by decide +kernel) (show cert.prog[239]? = some t_37fc_c239 from rfl)
      (show cert.entries[239]? = some ⟨0x37fc, [.unk, .unk, .unk, .ret], 0⟩ from rfl) hs hst ?_
    intro mid mc ⟨S1, len, stack⟩ run
    match S1, len with
    | [], _ =>
    simp only [List.nil_append, List.length_cons, List.length_nil, List.drop_succ_cons,
      List.drop_zero] at stack
    exact k mid _ run (mc.trans hc) stack (Memory.ByteEq.refl _) trivial (by omega)
  · exact walk nd ek M act p q R2 rest ok hs hc hst hm

/-- **`Ends` across a `CALL`, with the data sent**: if the node is on `F`'s spine and its spawn,
sent to the stack's target with the memory window's bytes, succeeded, then `Q`; on the zero flag
the walk goes on. -/
theorem ends_callData {F nd : Frame.Run.Node} {Q : Prop} {c : Cert} {f : SFunc}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {gas target value ii size oi os : U256}
    {rest : List U256} (hn : ctx.block.rules.stateGas = none)
    (run : SFunc.RunPrefix c nd (.next (.message .call) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq M)
    (here : nd ∈ Frame.Run.spine F.run → ∀ sp, nodeSpawn nd = some sp →
      sp.child.message.context.recipient = target.toAddress →
      sp.child.message.context.calldata = (M.read ii.toNat size.toNat).1 →
      (∃ out gl sg w sub tr, sp.result = .ok (.success out gl sg w sub tr)) → Q)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = 0 :: rest → Ends F Q nx endN) :
    Ends F Q nd endN := by
  cases run with
  | cut hop hpn => exact Ends.last hpn (not_finish_of_op hop (fun _ h => by cases h))
  | next hop step hpn _ tail =>
    obtain ⟨⟨flag, stack⟩, -⟩ := NextOp.call_run_effects hst step
    intro loc fin
    by_cases zero : flag = 0
    · subst zero
      exact Ends.cons (e' := endN) hpn (k _ tail ((parentNext_context hpn).1.trans hc) stack) loc fin
    · obtain ⟨sp, spawn, -, -, recipient, -, data, -, gl, sg, sub, tr, result⟩ :=
        callNode_success hop hpn (hc ▸ hn) hst stack zero
      exact here (loc.subset (spine_self_mem nd)) sp spawn recipient
        (data.trans (Memory.read_eq_of_agreeOn (hm.agreeOn _ _))) ⟨_, _, _, _, _, _, result⟩

/-! ### The frames -/

/-- **A finished `modifyLiquiditiesWithoutUnlock` frame made the call**, given the liquidity round's
walk. -/
theorem roundCalled_withoutUnlock {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {acts : List PosmAction} {n : Nat} (walk : RoundNWalk F acts n) (hn : n < acts.length)
    (e : F.start.context.calldata = actionsRequest .withoutUnlock acts)
    (short : F.start.context.calldata.length < 2 ^ 32) (fin : Frame.rawFinished F.exit = true) :
    RoundCalled F := by
  have sel : entrySelector F = 0x4afe393c := by
    unfold entrySelector
    rw [e, actionsRequest,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0x4afe393c : Nat).toU256 =
    Blanc.Lift.UniswapV4.PositionManager.ShellLock.Shell.selector .withoutUnlock by
      decide +kernel] at word
  have four := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x4a, 0xfe, 0x39, 0x3c]) rfl (by decide) (sel.trans (by decide +kernel))
  have ok : ∀ j : U256, j.toNat < (wuCount F.start.context.calldata).toNat →
      RoundOk acts j.toNat (actionCode F.start.context.calldata
        (wuActions F.start.context.calldata) j) (paramOff F.start.context.calldata
          (wuParams F.start.context.calldata) j) := by
    intro j lt
    rw [e] at lt ⊢
    obtain ⟨hj, code, -⟩ := withoutUnlock_slices _ (by rw [← e]; exact short) j lt
    exact ⟨_, List.getElem?_eq_getElem hj, code⟩
  have count : (wuCount F.start.context.calldata).toNat = acts.length := by
    rw [e]
    exact wuCount_request _ (by rw [← e]; exact short)
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  exact ShellLoop.withoutUnlockFrameF (Rs := RoundRel F n) (Inv := fun _ => True) (roundSpec walk)
    (fun _ _ => trivial) ok (fun _ _ _ _ h => absurd h (by omega)) word four sized.1 spine rfl
    frame.entered.stack memory rfl (Nat.zero_le _) List.suffix_rfl fin

/-- **A finished `unlockCallback` frame made the call**, given the liquidity round's walk. -/
theorem roundCalled_callback {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {acts : List PosmAction} {n : Nat} (walk : RoundNWalk F acts n) (hn : n < acts.length)
    (e : F.start.context.calldata = callbackRequest acts)
    (short : F.start.context.calldata.length < 2 ^ 32) (fin : Frame.rawFinished F.exit = true) :
    RoundCalled F := by
  have sel : entrySelector F = 0x91dd7346 := by
    unfold entrySelector
    rw [e, callbackRequest, List.append_assoc,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0x91dd7346 : Nat).toU256 = Bytes.toU256 [0x91, 0xdd, 0x73, 0x46] by
    decide +kernel] at word
  have four := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x91, 0xdd, 0x73, 0x46]) rfl (by decide) (sel.trans (by decide +kernel))
  have ok : ∀ j : U256, j.toNat < (callbackCount F.start.context.calldata).toNat →
      RoundOk acts j.toNat (actionCode F.start.context.calldata
        (callbackData F.start.context.calldata + Bytes.toU256 [96]) j) (paramOff F.start.context.calldata
          (callbackParams F.start.context.calldata) j) := by
    intro j lt
    rw [e] at lt ⊢
    obtain ⟨hj, code, -⟩ := callback_slices _ (by rw [← e]; exact short) j lt
    exact ⟨_, List.getElem?_eq_getElem hj, code⟩
  have count : (callbackCount F.start.context.calldata).toNat = acts.length := by
    rw [e]
    exact callbackCount_request _ (by rw [← e]; exact short)
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  exact CallbackActions.callbackFrameOkF (Rs := RoundRel F n) (Inv := fun _ => True) (roundSpec walk)
    (fun _ _ => trivial) ok (fun _ _ _ _ h => absurd h (by omega)) word four sized.1 spine rfl
    frame.entered.stack memory rfl (Nat.zero_le _) List.suffix_rfl fin

/-- **`LiquidityRoundCalls`, given the liquidity round's walk** for every such frame. -/
theorem liquidityRoundCalls_of
    (walk : ∀ (F : Frame.Run.Node) (pay : Payment) (a : PosmAction), PosmFrame F → pay.Settles →
      a.code.toNat ≤ 0x02 → RoundNWalk F (pay.before ++ a :: pay.after) pay.before.length) :
    LiquidityRoundCalls := by
  intro F pay a frame sized settles low req short fin
  have hn : pay.before.length < (pay.before ++ a :: pay.after).length := by
    simp only [List.length_append, List.length_cons]
    omega
  rcases req with e | e
  · exact roundCalled_withoutUnlock frame sized (walk F pay a frame settles low) hn e short fin
  · exact roundCalled_callback frame sized (walk F pay a frame settles low) hn e short fin

end Blanc.V4.Proof.RoundCallsRequest
