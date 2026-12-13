import Blanc.Composition.Uniswap.V4.Proof.AlmProxyCode
import Blanc.Composition.Uniswap.V4.Proof.AlmProxyRequest
import Blanc.Composition.Uniswap.V4.Proof.CallTriedInside
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallSubscribed
import Blanc.Lift.CallViewTried

/-!
# Withdrawal through the deployed ALMProxy

The deployed proxy forwards a specific request before the currency, conduct and
minimum-payment premises are used. Its sender, funding and readiness allow the
conduct proof to apply at that call. The reply determines how the proxy returns.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.AlmProxy.Walk
open Blanc.V4 Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PositionManager.GasMulticall (bundleResults)

/-- An ordinary call to the proxy cannot be settled at entry. Both its code
address and its recipient are the deployed address. -/
private theorem proxy_enters {m : Message} (kind : m.kind = .call)
    (value : m.context.value = 0) (addr : m.codeAddress = some almProxy)
    {f : Frame} {res : Except Fault Frame.Result} (hf : f.message.context.block.fork ∈ managerForks)
    (hm : f.message = m) : enter f ≠ .done res := by
  subst m
  rw [enter_call kind value addr (almProxy_not_precompile hf)]
  intro bad
  cases bad

/-- The direct child actually attempted by `doCall`. No success is assumed.
The child starts in the same world. Every account other than the proxy that had
no active frame still has none, so a token's exclusion applies to this same child.
At that child the owner's sends suffice for the conduct premise under the call's
certainty conditions. The reply implication accounts for the proxy's own return. -/
theorem almProxy_forward {hist : History} {freshAt posmFreshAt : Nat}
    {held : Holding} {ask : Ask} {depth : Nat} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {c : CallTried}
    (readFor : ReadForCall hist freshAt posmFreshAt held)
    (triedIn : TriedInNext landing tx admitted execution c)
    (asks : AsksAlmProxy almProxyCode Lp.proxyWalkFigure held ask depth c.made.call)
    (ready : ProxyReadyAt c held) :
    ∃ inner : CallTried,
      Item.call inner.made.call inner.made.inside inner.made.after ∈ c.made.inside ∧
      RequestBy c almProxy held ask inner ∧
      TriedInNext landing tx admitted execution inner ∧
      Asks Lp.walkFigure held ask depth inner.made.call ∧
      ReadyAt inner held (sentBy inner.made.call) ∧
      inner.made.call.start = c.made.call.start ∧
      (∀ a, almProxy ≠ a → NoFrameInProgress a c → NoFrameInProgress a inner) ∧
      CallsWithin (inner.before ++ [inner.made.attempt]) (c.before ++ [c.made.attempt]) ∧
      (InsideOutsideCode inner.made.attempt (OwnersSideSendsNothing inner.made.call.start held.t) →
        CertainInside hist posmFreshAt landing held inner →
        KeptAsReadInside hist inner.made.call.start held.t (callHashed landing inner) inner.made.attempt) ∧
      (Lp.WithdrawalReply inner.made.call.result (if held.subscribed then bundleResults else []) →
        succeeded c.made.call.result = true) := by
  obtain ⟨⟨⟨_, recip⟩, _, value, live, kind⟩, addr, code, data, ⟨deadline, limit⟩, budget, deep, fits⟩ := asks
  have outside := ready.2.2.2.2.2
  obtain ⟨f, s, F, start, msg, world, result, trace, gas, facts, _⟩ :=
    triedCall_frame readFor triedIn outside fun _ _ _ fork eq =>
      proxy_enters kind value addr fork eq
  obtain ⟨role, pos, owner, locked, quiet, _⟩ := ready
  unfold HasControllerRole at role
  unfold sentBy at role
  rw [msg] at recip value live kind code data deadline budget deep role
  rw [world] at budget role
  rcases F with ⟨st, ex, run⟩
  dsimp only at start result trace
  subst st
  have entered : (⟨0, f.message.context, s⟩ : Frame.Running).Entered := facts.1.facts.entered
  have fork : f.message.context.block.fork ∈ managerForks := by
    have block : f.message.context.block = landing.block := facts.2.2.2.1
    rw [block]
    exact landing.fork_mem
  have stored : s.world.state.getCode Posm.addr = Posm.code := facts.2.2.1.stored
  obtain ⟨small, roundsOk⟩ := requestOf_bounds held ask
  have R := doCallReq_of data (code.trans almProxy_bytes) (managerForks_walkRules fork) value small
  have target : (tgtW f.message.context).toAddress = Posm.addr := by
    rw [tgtW_doCall data, toAddress_toU256]
  have direct : getDelegatedCodeAddress (s.world.state.get (tgtW f.message.context).toAddress).code =
      none := by
    rw [target]
    change getDelegatedCodeAddress (s.world.state.getCode Posm.addr) = none
    rw [stored]
    exact Blanc.V4.Posm.code_not_designator
  have shape : Sh s.world s [] Memory.empty f.message.gas 0 :=
    ⟨entered.stack, entered.memory, gas, Nat.zero_le _, rfl⟩
  have big : f.message.gas + 2000 < 2 ^ 256 := by
    have lt := entered.gasLeft_lt
    dsimp only at lt
    omega
  rw [Lp.proxyWalkFigure, ← requestOf_length held ask] at budget
  obtain ⟨q, ⟨path⟩, _, _, same, G', acc, more, _, price, spawn, finish⟩ :=
    doCall_finishes R roundsOk (roleBits_of recip role) shape
      (Lp.almProxyFigure_bound budget (Nat.le_refl _) (Nat.le_refl 2600)).1 big direct (by omega)
  obtain ⟨_, grant, left⟩ := Lp.almProxyFigure_bound budget more price
  let child := almChild f.message.context s.world q.state (requestOf held ask).length
    (except64th (G' - preCall (requestOf held ask).length - acc)) acc
  have childAddr : child.message.codeAddress = some Posm.addr := congrArg some target
  have childCode : child.message.context.code = Posm.code := by
    change s.world.state.getCode (tgtW f.message.context).toAddress = Posm.code
    rw [target, stored]
  have childData : child.message.context.calldata = requestOf held ask :=
    (almChild_calldata (ctx := f.message.context) (W := s.world) q.state _ _ small).trans
      (request_doCall data small)
  have runChild := enter_call (f := child) rfl rfl childAddr (posm_not_precompile fork)
  obtain ⟨pre, raw, childRun, after, post, listed⟩ := tried_call_at run path.1 spawn runChild
  let made : CallMade := ⟨⟨some q.context, child.message, true, q.state.world, raw >>= settle child⟩,
    tried childRun, after⟩
  have member : Item.call made.call made.inside made.after ∈ c.made.inside := by
    rw [trace, listed]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have posm : Lp.RunsPosm made.call.message.context := ⟨target, childCode⟩
  obtain ⟨prior, triedHere, covered, steps⟩ :=
    tried_direct (c := made) (before := c.before) member (.inr posm)
  let inner : CallTried := ⟨prior, made⟩
  have clear : ∀ a, almProxy ≠ a → NoFrameInProgress a c → NoFrameInProgress a inner := by
    intro a different priorClear b hb
    rcases steps b hb with inherited | here
    · exact priorClear b inherited
    rw [trace] at here
    rw [tried_step_context run here]
    change (f.message.context.recipient == a) = false
    rw [recip]
    exact Bool.eq_false_iff.mpr (fun eq => different (beq_iff_eq.mp eq))
  have plain : IsPlainCallTo made.call Posm.addr := by
    refine ⟨⟨congrArg some target, target⟩, rfl, rfl, ?_, rfl⟩
    change (false || f.message.context.isStatic) = false
    rw [live]
    rfl
  have req : RequestBy c almProxy held ask inner := ⟨triedHere, recip, plain, posm, childData⟩
  have funded : Asks Lp.walkFigure held ask depth made.call := by
    refine ⟨plain, posm, childData, ⟨deadline, limit⟩, ?_, ?_, fits⟩
    · change Lp.walkFigure f.message.context.block.fork q.state.world held ask ≤ child.message.gas
      rw [same]
      exact grant
    · change depth + 5 ≤ f.message.context.depthLeft - 1
      omega
  have sameStart : inner.made.call.start = c.made.call.start := same.trans world.symm
  have innerReady : ReadyAt inner held (sentBy inner.made.call) := by
    rw [req.2.1]
    unfold ReadyAt
    rw [sameStart]
    exact ⟨pos, owner, locked, quiet, clear manager (by decide +kernel) outside⟩
  have triedInner := triedIn.inside req.1
  refine ⟨inner, member, req, triedInner, funded, innerReady, sameStart, clear,
    covered.trans c.withinAttempt, keptAsReadInside_of_conduct readFor triedInner funded innerReady, ?_⟩
  rintro ⟨g, meter, w, sub, trail, returned, finalCode⟩
  change (raw >>= settle child) = _ at returned
  cases raw with
  | error fault => cases returned
  | ok raw =>
    obtain ⟨bytes, out, ⟨done⟩, _⟩ := finish _ raw g meter w sub trail _ runChild childRun returned
      (supportedReply_of_request data finalCode) (left g)
    rw [result, Frame.Run.exit_unique run done]
    change succeeded (settle f (.finished bytes out)) = true
    rw [MessageExecution.settle_ok_call _ _ _ kind]
    rfl

/-- A controller's direct request at the deployed runtime succeeds and keeps the
position manager's withdrawal, including the subscriber case. -/
theorem v4_withdraws_through_alm_proxy_proved :
    v4_withdraws_through_alm_proxy Lp.proxyWalkFigure := by
  intro hist freshAt posmFreshAt held ask depth landing tx admitted execution c readFor triedIn
    asks ready books kept behave minima certain
  obtain ⟨inner, member, req, tried, funded, innerReady, _, _, _, _, finish⟩ :=
    almProxy_forward readFor triedIn asks ready
  have withdrawal : WithdrawnIn books held ask inner.made.call.result inner.made.kept ∧
      Lp.WithdrawalReply inner.made.call.result (if held.subscribed then bundleResults else []) := by
    cases hs : held.subscribed
    · exact withdrawnIn_call_unsubscribed readFor tried funded innerReady (kept inner req)
        (behave inner req) (minima inner req) (certain inner req) hs
    · exact withdrawnIn_call_subscribed readFor tried funded innerReady (kept inner req)
        (behave inner req) (minima inner req) (certain inner req) hs
  have success : succeeded inner.made.call.result = true := by
    obtain ⟨_, _, _, _, _, returned, _⟩ := withdrawal.2
    rw [returned]
    rfl
  exact ⟨finish withdrawal.2, inner.made.call, _, inner.made.after,
    CallMade.kept_child member success, req.2.1, funded.2.1, withdrawal.1⟩

end Blanc.V4.Headline
