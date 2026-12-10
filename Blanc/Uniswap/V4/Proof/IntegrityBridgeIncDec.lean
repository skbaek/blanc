import Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec
import Blanc.Uniswap.V4.Proof.IntegrityBurnBridge

/-!
# Row B2f, family (C): from the increase and decrease walks to the interface's clauses

Goal `blanc-uniswap-line-v1`, D14, row B2f. `HandlerIncDec.decreaseWalk` and `increaseWalk` walk the
two handlers for any obligations `S` and `C`, given `C` at the manager's `modifyLiquidity` (the
burn's `hLiq` shape: after the check's node `GuardAt F g x0`, only static calls between, salt `x0`)
and at a call whose data begins with `0xd8` (`notifyModifyLiquidity`). This module gives those two
for the interface's `HandlerCallRule` and states the walks with it:

* `HandlerCallRule.of_head_d8`: a call whose data begins with `0xd8` sends neither
  `modifyLiquidity` nor `unlock`.
* `decrease_rules`, `increase_rules`, `deltas_rules`: per node of the handler run, every spawn
  meets `HandlerCallRule` (so `liquidityCalls`, `HandlersSendNoUnlock`), using the burn's
  `burn_hLiq` (which is the guard's bridge, not the burn's); `increaseLiquidityFromDeltas`'s manager
  reads are static (`HandlerCallRule.static`).
* The stores: the three handlers store nothing, so the walks hold for every `S`; with
  `S := NoStore F` (`False`), `noStore_clauses` gives `BurnStoreClauses` (the stores' clauses of
  `PosmFrameStores`) vacuously.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (StaticPrefix)
open Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk (FmpOk)
open Blanc.Lift.UniswapV4.PositionManager.HandlerIncDec (decreaseWalk increaseWalk)
open Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecDeltas (deltasWalk)

/-- **A call whose data begins with `0xd8`** (the subscriber's `notifyModifyLiquidity`) meets the
rule: it sends neither `modifyLiquidity` nor `unlock`. -/
theorem HandlerCallRule.of_head_d8 {F x : Frame.Run.Node} {s : Spawn}
    (head : s.child.message.context.calldata.headD 0 = 0xd8) : HandlerCallRule F x s := by
  have modify : selModifyLiquidity = (Bytes.toU256 [0x5a, 0x6b, 0xcf, 0xda]).toNat := by decide +kernel
  have unlock : selUnlockSent = (Bytes.toU256 [0x48, 0xc8, 0x94, 0x91]).toNat := by decide +kernel
  refine Or.inr ⟨?_, fun t sel => ?_⟩
  · rw [unlock]
    exact calldataSelector_ne_of_head rfl (by rw [head]; decide)
  · rw [modify] at sel
    exact (calldataSelector_ne_of_head rfl (by rw [head]; decide) sel).elim

/-- **No store**: the store obligation of the increase and decrease walks. -/
def NoStore (_F _x : Frame.Run.Node) : Prop := False

/-- **The stores' clauses, vacuously**: a store meeting `NoStore` meets every clause. -/
theorem noStore_clauses {F w : Frame.Run.Node} {ref : World} {t : U256} {a : Address}
    (store : NoStore F w) : BurnStoreClauses F ref t a w :=
  store.elim

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop}

/-- **The decrease handler's rules** (`0x4a0e` to its return): every spawn ahead meets
`HandlerCallRule`, under the frame rules' antecedents and B2e's `LockerIsAtHandlerReads`; the walk
holds for every store obligation `S` (no node stores). Inputs: the entry's valid free-memory pointer
and the hook data's length bound. -/
theorem decrease_rules (frame : PosmFrame F) (reads : LockerIsAtHandlerReads)
    (entry : entrySelector F ∈ rowB2ef) (static : AllStaticProtectedKept F) (sized : FrameSized F)
    (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 x5 ret : U256} {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {rest : List U256} (fmp : FmpOk M) (len : x5.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix Blanc.Lift.UniswapV4.PositionManager.cert nd
      Blanc.Lift.UniswapV4.PositionManager.t_4a0e_c265 ek)
    (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S (HandlerCallRule F) mid none) :
    Ahead F S (HandlerCallRule F) nd ek :=
  decreaseWalk rules (burn_hLiq frame reads entry static sized)
    (fun _ _ _ head => HandlerCallRule.of_head_d8 head) fmp len hs hc hst hm hw k

/-- **The increase handler's rules** (`0x4b63` to its return), as `decrease_rules`. -/
theorem increase_rules (frame : PosmFrame F) (reads : LockerIsAtHandlerReads)
    (entry : entrySelector F ∈ rowB2ef) (static : AllStaticProtectedKept F) (sized : FrameSized F)
    (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 x5 ret : U256} {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {rest : List U256} (fmp : FmpOk M) (len : x5.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix Blanc.Lift.UniswapV4.PositionManager.cert nd
      Blanc.Lift.UniswapV4.PositionManager.t_4b63_c262 ek)
    (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: x5 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S (HandlerCallRule F) mid none) :
    Ahead F S (HandlerCallRule F) nd ek :=
  increaseWalk rules (burn_hLiq frame reads entry static sized)
    (fun _ _ _ head => HandlerCallRule.of_head_d8 head) fmp len hs hc hst hm hw k

/-- **Row B2f's call rules for `increaseLiquidityFromDeltas`**: as for `increaseLiquidity`; its
manager reads are static calls, which the rule admits. -/
theorem deltas_rules (frame : PosmFrame F) (reads : LockerIsAtHandlerReads)
    (entry : entrySelector F ∈ rowB2ef) (static : AllStaticProtectedKept F) (sized : FrameSized F)
    (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 ret : U256} {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {rest : List U256} (fmp : FmpOk M) (len : x4.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix Blanc.Lift.UniswapV4.PositionManager.cert nd
      Blanc.Lift.UniswapV4.PositionManager.t_4a79_c264 ek)
    (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S (HandlerCallRule F) mid none) :
    Ahead F S (HandlerCallRule F) nd ek :=
  deltasWalk rules (fun _ _ h => HandlerCallRule.static h) (burn_hLiq frame reads entry static sized)
    (fun _ _ _ head => HandlerCallRule.of_head_d8 head) fmp len hs hc hst hm hw k

end

end Blanc.V4.Proof
