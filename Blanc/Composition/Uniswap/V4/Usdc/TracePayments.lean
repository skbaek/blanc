import Blanc.Composition.Uniswap.V4.Usdc.PaymentPayout
import Blanc.Composition.Uniswap.V4.Usdc.TraceAttempt

/-! # The manager's USDC payments at their actual call starts

The transaction supplies the code and the actual gas. Availability and
coverage come from the individual call prefixes, even when an enclosing
manager frame later reverts.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline Blanc.V4.Proof

variable {hist : History} {landing : BlockInProgress hist} {root : TopLevel.Execution}
    {freshAt readAt : Nat} {r : Address} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {c : CallTried} {gas depth : Nat}

theorem Live.pays (live : Live landing root freshAt readAt r)
    (entry : FrameEntryFacts (rootNode root)) (created : UsdcFromCreation hist freshAt)
    (tried : TriedOutside usdc landing tx admitted root c)
    (roles : UsdcRolesSilent hist readAt landing c r)
    (chosen : UsdcPaymentChosen r gas depth c.made.attempt) :
    TokenPaysOut usdcBook r gas depth c.made.attempt := by
  have site : Payment.Site (rootNode root) :=
    ⟨entry, triedNextRoot_managerFork tried.1, live.current.routed.codes.proxy⟩
  have apart := balance_ne live.reading.apart (.inr (.inl rfl)) (.inr (.inr rfl)) (Ne.symm chosen.1)
  refine Payment.payout site tried.1.2.2 chosen apart ?_
  intro hit member amount transfer
  obtain ⟨stored, usable⟩ := live.atMember tried roles member
  obtain ⟨child, actual, outside, _, msg, _⟩ :=
    call_of_attempt outside_managers tried.1 tried.2 member
  refine ⟨(ready_iff.mp stored.ready).1, ?_, usable.1, (stored.covered created).bounds usable⟩
  obtain ⟨_, _, _, _, kind⟩ := transfer.1
  rw [msg] at kind ⊢
  exact live.current.implementation (c := child) (tx := tx) (admitted := admitted)
    ⟨actual, outside⟩ kind

end Blanc.V4.Usdc.Trace
