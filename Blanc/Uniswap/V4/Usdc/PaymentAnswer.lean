import Blanc.Uniswap.V4.Usdc.PaymentInput
import Blanc.Lift.CallKeepRun

/-! # Successful USDC replies in the actual call trace

The payment walk starts at the child named by the call item. Uniqueness
identifies the history's result with the walk's exit even for an attempted
withdrawal whose enclosing transaction later reverts.
-/

namespace Blanc.V4.Usdc.Payment

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.Usdc.Proxy.Payment
open Blanc.Lift.Usdc.Impl.Payment (balanceWord budget)

/-- The implementation walk, independent of the proxy's dispatch and settlement. -/
def Implementation : Prop :=
  ∀ {ctx : CallContext} {W : World} {y : Address} {x : U256} {s : Frame.State} {G : Nat},
    Blanc.Lift.Usdc.Impl.Payment.Request ctx W y x → Sh W s [] Memory.empty G 0 →
    budget ctx W y ≤ G →
    ∃ out, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished (U256.toBytes 1) out)))) ∧
      G ≤ out.machine.gasLeft + budget ctx W y ∧
      out.world.transientStorage = W.transientStorage ∧
      (balanceWord ctx out.world y).toNat = (balanceWord ctx W y).toNat + x.toNat

theorem usdc_ordinary : ∀ f ∈ managerForks, ¬ f.ruleSet.isPrecompile usdc := by decide +kernel

theorem accepted : Lp.Accepted (U256.toBytes 1) := by
  exact Or.inr ⟨(U256.length_toBytes _).ge, by decide +kernel⟩

variable {r : Address} {gas depth : Nat} {c : CallMade} {f : Frame}

theorem answers (body : Implementation)
    (item : CallItemOf f c.call c.inside) (msg : f.message = c.call.message)
    (address : f.message.codeAddress = some usdc)
    (fork : WalkRules f.message.context.block.fork) (recent : f.message.context.block.fork ∈ managerForks)
    (code : f.message.context.code = Blanc.Lift.Usdc.Proxy.code)
    (big : f.message.gas + 4000 < 2 ^ 256)
    (wired : UsdcWired c.call.start)
    (runtime : (c.call.start.state.get usdcImpl).code = Blanc.Lift.Usdc.Impl.code)
    (opened : UsdcOpen c.call.start r)
    (bounds : usdcWord c.call.start manager < 2 ^ 127 ∧ usdcWord c.call.start r < 2 ^ 127)
    (separate : hashSlot (mapPre (addrWord manager) 9) 0 ≠ hashSlot (mapPre (addrWord r) 9) 0)
    (receiver : r ≠ 0) (level : 1 ≤ depth)
    (price : usdcTransferGasFresh ≤ gas ∨ (usdcTransferGasHeld ≤ gas ∧ usdcWord c.call.start r ≠ 0)) :
    TransferAnswers usdcBook r gas depth c := by
  intro x managerCall paid deep funds
  obtain ⟨⟨_, _, _, caller, kind⟩, ⟨_, recp⟩, _, mutable, zero, cd⟩ := managerCall
  change c.call.message.context.recipient = usdc at recp
  rw [← msg] at caller kind recp mutable zero cd paid deep
  have enterEq := enter_call kind zero address (usdc_ordinary _ recent)
  rcases item with ⟨_, nope, _⟩ | ⟨_, cr, raw, actual, starts, world, result, _⟩
  · rw [enterEq] at nope
    cases nope
  rw [enterEq] at starts
  cases starts
  have h : Sh c.call.start (f.entered f.startState f.checkpoint.world).state [] Memory.empty f.message.gas 0 := by
    rw [world]
    exact Sh.entered f
  have request := proxy recp caller cd fork recent code wired runtime (level.trans deep)
  have desired : (delegated f.message.context c.call.start).code = Blanc.Lift.Usdc.Impl.code := by
    change (c.call.start.state.get (impl f.message.context c.call.start).toAddress).code = _
    rw [implementation_address recp wired, runtime]
  have implReq := implementation (ctx := delegated f.message.context c.call.start)
    recp caller cd zero mutable fork desired opened bounds funds receiver separate
  obtain ⟨floor, charge⟩ := funded recp price
  let Q := fun W : World => W.transientStorage = c.call.start.transientStorage ∧
    usdcWord W r = usdcWord c.call.start r + x.toNat
  have walk := transfer (Q := Q) (output := U256.toBytes 1) request h paid big floor charge
    (U256.length_toBytes _)
  obtain ⟨out, ⟨ran⟩, ⟨untouched, credited⟩, cost⟩ := walk (by
    intro t g enough _ shape
    obtain ⟨out, run, spent, preserved, added⟩ := body implReq shape enough
    rw [word_eq (ctx := delegated f.message.context c.call.start) recp, word_eq (ctx := delegated f.message.context c.call.start) recp] at added
    exact ⟨out, run, ⟨preserved, added⟩, spent⟩)
  have exits := Frame.Run.exit_unique actual ran
  rw [exits] at result
  change c.call.result = settle f (.finished (U256.toBytes 1) out) at result
  rw [MessageExecution.settle_ok_call _ _ _ kind] at result
  refine ⟨_, out.world, ⟨⟨_, _, _, _, result, ?_⟩, ?_⟩, accepted, ?_⟩
  · rw [← msg]
    exact cost
  · intro a cur
    unfold delta tload
    rw [untouched]
  · change usdcWord out.world r % 2 ^ 255 = usdcWord c.call.start r % 2 ^ 255 + x.toNat
    have le : x.toNat ≤ usdcWord c.call.start manager := funds.trans (Nat.mod_le _ _)
    rw [credited, Nat.mod_eq_of_lt (by omega : usdcWord c.call.start r + x.toNat < 2 ^ 255),
      Nat.mod_eq_of_lt opened.2.2]

end Blanc.V4.Usdc.Payment
