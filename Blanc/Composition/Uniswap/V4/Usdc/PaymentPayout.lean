import Blanc.Composition.Uniswap.V4.Proof.AttemptMembership
import Blanc.Composition.Uniswap.V4.Usdc.PaymentSite

/-! # The gas choice covers every USDC transfer in the attempt

Calls are located in the transaction's full trace, so that pruning the
callee's interior has no bearing on its actual result.
-/

namespace Blanc.V4.Usdc.Payment

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4.Headline

variable {execution : TopLevel.Execution} {c : CallTried} {r : Address} {gas depth : Nat}

structure FundsReady (r : Address) (w : World) : Prop where
  wired : UsdcWired w
  runtime : (w.state.get usdcImpl).code = Blanc.Lift.Usdc.Impl.code
  opened : UsdcOpen w r
  bounds : usdcWord w manager < 2 ^ 127 ∧ usdcWord w r < 2 ^ 127

theorem payout (root : Site (rootNode execution))
    (found : c ∈ ownCall execution :: callsTried [] (tried execution.run))
    (chosen : UsdcPaymentChosen r gas depth c.made.attempt)
    (apart : hashSlot (mapPre (addrWord manager) 9) 0 ≠ hashSlot (mapPre (addrWord r) 9) 0)
    (ready : ∀ pay ∈ contractCalls [c.made.attempt], ∀ x,
      IsManagerCall (.transfer usdc r x) pay.call → FundsReady r pay.call.start) :
    TokenPaysOut usdcBook r gas depth c.made.attempt := by
  intro pay mem x transfer paid deep funds
  have seen := mem
  rw [contractCalls_eq] at seen
  have listed := Proof.mem_everywhere_of_ownCalls _ (Proof.mem_of_callsAmong seen)
  rw [← callsTried_allTried] at found
  have within := (Proof.attempt_within c.made).trans
    (callsWithin_of_mem_everywhere (Proof.mem_everywhere_of_callsTried _ _ found))
  obtain ⟨inside, hit⟩ := within _ _ _ listed
  have sent : SentByManagerCode pay.call := transfer.1
  obtain ⟨ctx, caller, _⟩ := sent
  rw [allTried, everywhere] at hit
  rcases List.mem_cons.mp hit with top | hit
  · have noCaller : pay.call.caller = none := congrArg Call.caller (Item.call.inj top).1
    rw [noCaller] at caller
    cases caller
  rw [everywhere, List.append_nil] at hit
  obtain ⟨f, item, msg, entered, recent, code, big⟩ :=
    root.payment (made := pay.call) (inside := inside) (after := pay.after) (amount := x) hit transfer
  obtain ⟨wired, runtime, opened, bounds⟩ := ready pay mem x transfer
  obtain ⟨_, nonzero, level, price⟩ := chosen
  have priced : usdcTransferGasFresh ≤ gas ∨
      usdcTransferGasHeld ≤ gas ∧ usdcWord pay.call.start r ≠ 0 :=
    price.imp_right fun h => ⟨h.1, h.2 pay mem x transfer⟩
  exact answers (c := ⟨pay.call, inside, pay.after⟩) item msg entered
    (managerForks_walkRules recent) recent code big wired runtime opened bounds apart nonzero level
    priced x transfer paid deep funds

end Blanc.V4.Usdc.Payment
