import Blanc.Uniswap.V4.Proof.WithdrawalModifyCalldata
import Blanc.Lift.UniswapV4.PositionManager.GasCallbackContinue

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback PoolManager.GasModify

/-- The callback removes liquidity, queries both credits, and takes each nonzero credit.
Each query has an empty call list. The credits are the two signed lanes of the word returned by the removal. Its settlement
world starts the first arm. Each take includes its single transfer in the debited world. -/
def Lp.WithdrawalCallbackCalls (W : World) (a : Address) (t : U256) (x : Nat)
    (recipient : Address) (items : List CallView.Item) : Prop :=
  ∃ (site : Frame.Running) (access : Nat) (after middle : World) (delta fees : U256),
    let C := site.context
    let child := modifyChild C (Lp.callbackWorld W a) site.state (Lp.vals W a t x)
      site.state.machine.gasLeft access
    C.calldata = Lp.callbackCalldata t x (Lp.currency W t 0) (Lp.currency W t 1) recipient ∧
    CallView.CallsAre items ((fun removal inside =>
      ChildCall C child removal inside ∧ removal.ranCode = true ∧
      CallView.CallsAre (CallView.calls inside) [] ∧
      ∃ gas meter sub trail, removal.result =
        .ok (.success (delta.toBytes ++ fees.toBytes) gas meter after sub trail)) ::
      takePairObservedCalls .leaf C (cw C 0x224) (cw C 0x244) (takePairRecipient C after (cw C 0x264))
        (delta.arithmeticShiftRight 128) (U256.signextend 0xf delta) after middle)

/-- The request makes one successful unlock call. The manager makes one successful callback
and the callback's own calls satisfy `Qc` on its recorded run. -/
def Lp.WithdrawalEnvelopeCalls (ctx : CallContext) (Qc : List CallView.Item → Prop)
    (items : List CallView.Item) : Prop :=
  CallView.CallsAre items [fun unlock inside =>
    unlock.caller = some ctx ∧ unlock.ranCode = true ∧ CallView.succeeded unlock.result = true ∧
    CallView.CallsAre (CallView.calls inside) [fun callback nested =>
      callback.ranCode = true ∧ CallView.succeeded callback.result = true ∧
      (∃ cr raw, ∃ run : Frame.Run cr (.exit raw),
        cr.context = callback.message.context ∧ nested = CallView.tried run) ∧
      Qc (CallView.calls nested)]]

/-- The successful request's callback has the exact calls of the unsubscribed removal and
TAKE_PAIR. -/
def Lp.WithdrawalCalls (W : World) (ctx : CallContext) (t : U256) (x : Nat)
    (recipient : Address) (items : List CallView.Item) : Prop :=
  Lp.WithdrawalEnvelopeCalls ctx (Lp.WithdrawalCallbackCalls W ctx.caller t x recipient) items

/-- Identify the removal item in the callback's list with the settled, call-free run. -/
theorem Lp.WithdrawalCallbackCalls.of_settled {W : World} {a : Address} {t : U256}
    {x : Nat} {recipient : Address} (site : Frame.Running) (access : Nat)
    (after middle : World) (delta fees : U256) {items : List CallView.Item}
    (packet : site.context.calldata =
      Lp.callbackCalldata t x (Lp.currency W t 0) (Lp.currency W t 1) recipient) :
    let C := site.context
    let child := modifyChild C (Lp.callbackWorld W a) site.state (Lp.vals W a t x)
      site.state.machine.gasLeft access
    let bytes := delta.toBytes ++ fees.toBytes
    (∃ running out gas meter sub trail, enter child = .run running ∧
      Nonempty (Frame.Run running (.exit (.ok (.finished bytes out)))) ∧
      settle child (.finished bytes out) = .ok (.success bytes gas meter after sub trail)) →
    ChildKeeps child (CallView.CallsAre · []) →
    CallView.CallsAre items (removalObservedCalls .leaf C child (cw C 0x224) (cw C 0x244)
      (takePairRecipient C after (cw C 0x264)) (delta.arithmeticShiftRight 128)
      (U256.signextend 0xf delta) after middle) →
    Lp.WithdrawalCallbackCalls W a t x recipient items := by
  intro C child bytes receipt quiet calls
  obtain ⟨running, out, gas, meter, sub, trail, entered, ⟨run⟩, settled⟩ := receipt
  refine ⟨site, access, after, middle, delta, fees, packet, ?_⟩
  cases items with
  | nil => exact calls.elim
  | cons item rest =>
    cases item with
    | step => exact calls.elim
    | call made inside _ =>
      obtain ⟨first, remaining⟩ := calls
      refine ⟨⟨first, ?_⟩, remaining⟩
      rcases first.2.2 with ⟨_, done, _, _⟩ | ⟨ran, cr, raw, actual, start, _, result, contents⟩
      · rw [entered] at done
        contradiction
      · cases start.symm.trans entered
        cases Frame.Run.exit_unique actual run
        exact ⟨ran, contents ▸ quiet _ start _ actual, gas, meter, sub, trail, result.trans settled⟩

end Blanc.V4
