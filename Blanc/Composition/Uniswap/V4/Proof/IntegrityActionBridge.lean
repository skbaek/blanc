import Blanc.Composition.Uniswap.V4.Proof.IntegrityBurnBridge
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerEntryActions

/-!
# Row B2f: the non-handler actions under the handler call rule

Goal `blanc-uniswap-line-v1`, D14, row B2f. The nine non-handler action bodies
(`ActionBodies`) ask of `C` that it hold at every `CALL` or `STATICCALL` whose data is empty or
begins with neither `0x5a` nor `0x48` (`HandlerKit.SendsSafe`), as the handler walks do;
`HandlerCallRule` meets it (`IntegrityBurnBridge.handlerCallRule_sendsSafe`):

* `burnAndPlain_rule`: the action specs for requests of burns and non-handler actions, at
  `S := BurnStore F ∨ BurnSubStore F` and `C := HandlerCallRule F`, from burn's frame facts.

The bodies' walks show the first byte of every spawn's data (the manager's `exttload`, tokens'
`balanceOf`), so they meet the stronger rule `HandlerCallRule F x s ∧ SelectorsApart s`:

* `SelectorsApart.of_head_ne`, `apart_sendsSafe`: that rule is `SendsSafe`;
* `plain_apart`: the action specs for requests of non-handler actions at that rule, so every spawn
  of such a request, static or not, sends neither `modifyLiquidity` nor `unlock`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurn (BurnStore)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurnNotify (BurnSubStore)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (ActionSpecs)
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (SendsSafe)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntryActions (nonHandlerCodes burnAndPlainSpecs plainSpecs)

/-- **A spawn sends neither `modifyLiquidity` nor `unlock`.** -/
def SelectorsApart (s : Spawn) : Prop :=
  calldataSelector s.child.message.context.calldata ≠ selModifyLiquidity ∧
    calldataSelector s.child.message.context.calldata ≠ selUnlockSent

/-- **Data beginning with neither `0x5a` nor `0x48`** carries neither selector (`0x5a6bcfda`,
`0x48c89491`). Empty data qualifies (its first byte reads as `0`). -/
theorem SelectorsApart.of_head_ne {s : Spawn}
    (h5a : s.child.message.context.calldata.headD 0 ≠ 0x5a)
    (h48 : s.child.message.context.calldata.headD 0 ≠ 0x48) : SelectorsApart s :=
  selectors_ne_of_head h5a h48

/-- **Requests of burns and non-handler actions, under the rule**: from burn's frame facts, the
action specs with `S` the burn's stores and `C` the handler call rule. -/
theorem burnAndPlain_rule {F : Frame.Run.Node} (frame : PosmFrame F)
    (reads : LockerIsAtHandlerReads) (entry : entrySelector F ∈ rowB2ef)
    (static : AllStaticProtectedKept F) (sized : FrameSized F)
    (rules : F.start.context.block.rules.stateGas = none) :
    ActionSpecs F (fun x => BurnStore F x ∨ BurnSubStore F x) (HandlerCallRule F)
      (fun a => a = 0x03 ∨ a ∈ nonHandlerCodes) :=
  burnAndPlainSpecs rules (fun _ => Or.inl) (fun _ => Or.inr) handlerCallRule_sendsSafe
    (fun _ => burn_hLiq frame reads entry static sized)
    (fun _ _ _ head => HandlerCallRule.of_head_b1 head)

/-- **The stronger rule is safe for the actions' calls.** -/
theorem apart_sendsSafe {F : Frame.Run.Node} :
    SendsSafe (fun x s => HandlerCallRule F x s ∧ SelectorsApart s) :=
  fun _ _ _ h5a h48 _ => ⟨HandlerCallRule.of_head_ne h5a h48, SelectorsApart.of_head_ne h5a h48⟩

/-- **Requests of non-handler actions send neither selector**, by any spawn, static or not: their
action specs at the stronger rule, any `S`. -/
theorem plain_apart {F : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    (rules : F.start.context.block.rules.stateGas = none) :
    ActionSpecs F S (fun x s => HandlerCallRule F x s ∧ SelectorsApart s) (· ∈ nonHandlerCodes) :=
  plainSpecs rules apart_sendsSafe

end Blanc.V4.Proof
