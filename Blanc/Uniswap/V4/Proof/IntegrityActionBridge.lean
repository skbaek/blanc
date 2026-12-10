import Blanc.Uniswap.V4.Proof.IntegrityBurnBridge
import Blanc.Lift.UniswapV4.PositionManager.HandlerEntryActions

/-!
# Row B2f: the non-handler actions under the handler call rule

Goal `blanc-uniswap-line-v1`, D14, row B2f. The nine non-handler action bodies
(`ActionBodies`) ask of `C` that it hold at every static spawn and at every `CALL` whose data is
empty or begins with neither `0x5a` nor `0x48` (`SendsSafe`). `HandlerCallRule` does:

* `HandlerCallRule.of_head_ne`: a call whose data's first byte is neither `0x5a`
  (`modifyLiquidity`, `0x5a6bcfda`) nor `0x48` (`unlock`, `0x48c89491`) sends neither selector;
* `handlerCallRule_sendsSafe`: so `SendsSafe (HandlerCallRule F)`;
* `burnAndPlain_rule`: the action specs for requests of burns and non-handler actions, at
  `S := BurnStore F ∨ BurnSubStore F` and `C := HandlerCallRule F`, from burn's frame facts.

Static spawns: `liquidityCalls` and `HandlersSendNoUnlock` range over static spawns too, which
`HandlerCallRule`'s static disjunct says nothing about. The bodies' walks show the first byte of every
spawn's data, static ones included (the manager's `exttload`, tokens' `balanceOf`), so they meet the
stronger rule `HandlerCallRule F x s ∧ SelectorsApart s`:

* `SelectorsApart.of_head_ne`, `apart_sendsSafe`: that rule is `SendsSafe`;
* `plain_apart`: the action specs for requests of non-handler actions at that rule, so every spawn
  of such a request, static or not, sends neither `modifyLiquidity` nor `unlock`.

The burn handler's static spawns are not covered: `burnSpec` asks only that `C` hold at static
spawns (`hC`), which the stronger rule does not grant without the burn walk's own head facts.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurn (BurnStore)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurnNotify (BurnSubStore)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (ActionSpecs)
open Blanc.Lift.UniswapV4.PositionManager.ActionKit (SendsSafe)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntryActions (nonHandlerCodes burnAndPlainSpecs plainSpecs)

/-- **A spawn sends neither `modifyLiquidity` nor `unlock`.** -/
def SelectorsApart (s : Spawn) : Prop :=
  calldataSelector s.child.message.context.calldata ≠ selModifyLiquidity ∧
    calldataSelector s.child.message.context.calldata ≠ selUnlockSent

/-- **Data beginning with neither `0x5a` nor `0x48`** carries neither selector (`0x5a6bcfda`,
`0x48c89491`). Empty data qualifies (its first byte reads as `0`). -/
theorem SelectorsApart.of_head_ne {s : Spawn}
    (h5a : s.child.message.context.calldata.headD 0 ≠ 0x5a)
    (h48 : s.child.message.context.calldata.headD 0 ≠ 0x48) : SelectorsApart s := by
  have modify : selModifyLiquidity = (Bytes.toU256 [0x5a, 0x6b, 0xcf, 0xda]).toNat := by decide +kernel
  have unlock : selUnlockSent = (Bytes.toU256 [0x48, 0xc8, 0x94, 0x91]).toNat := by decide +kernel
  exact ⟨by rw [modify]; exact calldataSelector_ne_of_head rfl h5a,
    by rw [unlock]; exact calldataSelector_ne_of_head rfl h48⟩

/-- **A call whose data begins with neither `0x5a` nor `0x48`** meets the rule. -/
theorem HandlerCallRule.of_head_ne {F x : Frame.Run.Node} {s : Spawn}
    (h5a : s.child.message.context.calldata.headD 0 ≠ 0x5a)
    (h48 : s.child.message.context.calldata.headD 0 ≠ 0x48) : HandlerCallRule F x s :=
  have apart := SelectorsApart.of_head_ne h5a h48
  Or.inr ⟨apart.2, fun _ sel => (apart.1 sel).elim⟩

/-- **The rule is safe for the actions' calls** (`ActionKit.SendsSafe`). -/
theorem handlerCallRule_sendsSafe {F : Frame.Run.Node} : SendsSafe (HandlerCallRule F) :=
  fun _ _ _ h5a h48 => HandlerCallRule.of_head_ne h5a h48

/-- **Requests of burns and non-handler actions, under the rule**: from burn's frame facts, the
action specs with `S` the burn's stores and `C` the handler call rule. -/
theorem burnAndPlain_rule {F : Frame.Run.Node} (frame : PosmFrame F)
    (reads : LockerIsAtHandlerReads) (entry : entrySelector F ∈ rowB2ef)
    (static : AllStaticProtectedKept F) (sized : FrameSized F)
    (rules : F.start.context.block.rules.stateGas = none) :
    ActionSpecs F (fun x => BurnStore F x ∨ BurnSubStore F x) (HandlerCallRule F)
      (fun a => a = 0x03 ∨ a ∈ nonHandlerCodes) :=
  burnAndPlainSpecs rules (fun _ => Or.inl) (fun _ => Or.inr) (fun _ _ => HandlerCallRule.static)
    (fun _ => burn_hLiq frame reads entry static sized)
    (fun _ _ _ head => HandlerCallRule.of_head_b1 head) handlerCallRule_sendsSafe

/-- **The stronger rule is safe for the actions' calls.** -/
theorem apart_sendsSafe {F : Frame.Run.Node} :
    SendsSafe (fun x s => HandlerCallRule F x s ∧ SelectorsApart s) :=
  fun _ _ _ h5a h48 => ⟨HandlerCallRule.of_head_ne h5a h48, SelectorsApart.of_head_ne h5a h48⟩

/-- **Requests of non-handler actions send neither selector**, by any spawn, static or not: their
action specs at the stronger rule, any `S`. -/
theorem plain_apart {F : Frame.Run.Node} {S : Frame.Run.Node → Prop}
    (rules : F.start.context.block.rules.stateGas = none) :
    ActionSpecs F S (fun x s => HandlerCallRule F x s ∧ SelectorsApart s) (· ∈ nonHandlerCodes) :=
  plainSpecs rules apart_sendsSafe

end Blanc.V4.Proof
