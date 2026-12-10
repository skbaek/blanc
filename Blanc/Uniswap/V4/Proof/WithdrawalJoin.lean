import Blanc.Uniswap.V4.Proof.WithdrawalRequestReceipts
import Blanc.Uniswap.V4.Proof.WithdrawalFundedRun

/-!
# The withdrawal join: `WithdrawnIn` for the request's call

Composes the request envelope, the singleton committed removal, its resumed world and the two
payments into `WithdrawnIn` for the withdrawal request's call. The three endpoint facts at the
call's final world (fees counted afresh, liquidity lower by the amount, no subscriber) are T3,
owned by WSL; they enter as the one named hypothesis `Lp.WithdrawalEndpoints`, in the shape a T3
lemma would conclude from the removal's own facts.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4

/-- **T3, the three endpoint facts of a withdrawal** (WSL-owned): for the removal and the world
`w'` the request's call returns in, the fees owed count afresh from the removal if liquidity
remains, the position's liquidity at `w'` is lower by exactly the amount than where the removal
starts, and the position has no subscriber at `w'`. -/
def Lp.WithdrawalEndpoints (held : Holding) (ask : Ask) (removal : CallMade) (w' : World) : Prop :=
  (ask.amount < Lp.liquidity removal.call.start held.t → FeesCountAfresh removal held.t) ∧
  Lp.liquidity w' held.t = Lp.liquidity removal.call.start held.t - ask.amount ∧
  Lp.hasSubscriber w' held.t = false

/-- **The withdrawal join, for the request's call.** From the funded envelope of the request's
calls, the removal it opens read exactly, the token's payout rule, the call returning at rest in
`w'` (`returns`), and T3 (`endpoints`, WSL's, taken as the one hypothesis: for the request's only
removal, starting where the callback starts, leaving the position as `Lp.RemovedExactly` says in
the world the callback resumed in, and the call returning in `w'`, the three endpoint facts hold),
the withdrawal is made in that call. -/
theorem withdrawal_join {W : World} {root : CallMade} {books : RuleBooks} {held : Holding} {ask : Ask}
    {seeds : List Bytes} {U : Int} {K g0 d0 gas depth : Nat} {w' : World}
    (posm : Lp.RunsPosm root.call.message.context)
    (native : held.pool.currency0 = 0) (token : held.pool.currency1 = books.forCurrency1.token.addr)
    (pool : Lp.poolKey W held.t = held.pool) (admitted : Lp.Admits ask.recipient)
    (apart : books.forCurrency1.token.addr ≠ manager ∧ books.forCurrency1.token.addr ≠ Posm.addr)
    (recorded : Lp.WithdrawalEnvelopeCalls root.call.message.context
      (Lp.WithdrawalFundedCalls (fun w => TokenState seeds books.forCurrency1.token U w K ∧
        deltaCount w ≤ 1) g0 d0 gas depth W root.call.message.context.caller held.t ask.amount ask.recipient)
      (calls root.inside))
    (opens : Lp.RemovalOpensThen W root.call.message.context held.t ask.amount
      (Lp.currency W held.t 0) (Lp.currency W held.t 1) ask.recipient
      (fun c _ => Lp.RemovalExact W held.t ask.amount c) root.inside)
    (pending : 0 ≤ U) (member : deltaPre Posm.addr books.forCurrency1.token.addr ∈ seeds)
    (pays : TokenPaysOut books.forCurrency1 ask.recipient gas depth root.attempt)
    (returns : ReturnsTo root.call.result w')
    (endpoints : ∀ removal : CallMade, liquidityCallsIn root.kept = [removal] →
      removal.call.start = Lp.callbackWorld W root.call.message.context.caller →
      Lp.RemovedExactly removal.call.start held.t ask.amount removal.after →
      Lp.WithdrawalEndpoints held ask removal w') :
    WithdrawnIn books held ask root.call.result root.kept := by
  obtain ⟨removal, after, _, _, _, only, _, start, _, resumed, removed, paid⟩ :=
    withdrawalRequest_paidAsOwedAt posm native token pool admitted apart recorded opens pending member pays
  rw [← resumed] at removed
  obtain ⟨afresh, lower, unsubscribed⟩ := endpoints removal only start removed
  exact ⟨w', removal, returns, only, paid, afresh, lower, unsubscribed⟩

end Blanc.V4.Headline
