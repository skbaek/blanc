import Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe
import Blanc.Uniswap.V4.Proof.WithdrawalTakeSolvency
import Blanc.Uniswap.V4.Proof.WithdrawalTakeSolvencySites

/-! # Token coverage through the bundled unsubscribe -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe

/-- Clearing the flag and subscriber address leaves the manager's words alone. It also
preserves coverage and allowances for a token whose read accounts exclude the position
manager. This applies before the code-size check, including the branch with no notification. -/
theorem unsubscribe_stores_keep_tokenState {S : List Bytes} {B : RuleBook} {W : World}
    {ctx : CallContext} {v : Vals} {U : Int} {K : Nat} (posm : ctx.recipient = Posm.addr)
    (balances : Posm.addr ∉ B.token.reads) (allowances : Posm.addr ∉ B.allowanceReads)
    (covered : TokenState S B.token U W K) (zero : ∀ spender, B.allowance W manager spender = 0) :
    TokenState S B.token U (world2 W ctx v) K ∧
      ∀ spender, B.allowance (world2 W ctx v) manager spender = 0 := by
  have kept (a : Address) (away : Posm.addr ≠ a) :
      ((world2 W ctx v).state.get a) = W.state.get a := by
    simp only [world2, world1, sstoreWorld, posm, State.setStorageValue_get_ne _ away]
  have words : WordsEq W (world2 W ctx v) := by
    refine ⟨fun k => ?_, fun _ => rfl⟩
    unfold sload
    rw [kept manager (by decide)]
  have bal := B.token.balance_local (world2 W ctx v) W (fun a member k => by
    rw [kept a (fun eq => balances (eq.symm ▸ member))])
  have allow := B.allowance_local (world2 W ctx v) W (fun a member k => by
    rw [kept a (fun eq => allowances (eq.symm ▸ member))])
  exact ⟨covered.of_words words (by rw [bal]) (le_refl K), by rwa [allow]⟩

/-- The bundled unsubscribe notifies the subscriber before removal. Its reverted or halted
call restores the checkpoint. A successful outside notification preserves the token state
by the rules on its actual call item, even when it made nested manager calls. -/
theorem unsubscribe_keeps_tokenState {seeds listed : List Bytes} {B : RuleBook}
    {root : CallMade} {ctx : CallContext} {before : World} {state resumed : Frame.State}
    {v : Vals} {m : Memory} {grant access : Nat} {made : Call} {inside : List Item}
    {U : Int} {K : Nat} (apart : PreApart (seeds ++ listed ++ constantPres))
    (posm : ctx.recipient = Posm.addr) (nonstatic : ctx.isStatic = false) :
    let child := notifyChild ctx before state v m grant access
    made.caller = some ctx → made.message = child.message → CallItemOf child made inside →
    resumeCaller ctx.block.rules child ⟨.call 0xa0 0, false⟩ made.result = .ok resumed →
    Item.call made inside resumed.world ∈ ownCalls root.inside → Lp.Ours root.call.message.context →
    (CallView.succeeded made.result = true → ¬ Lp.Ours made.message.context) →
    KeepsRulesInside B root.attempt → Lp.TransferTracked seeds child →
    TokenState (seeds ++ listed) B.token U state.world K →
    (∀ spender, B.allowance state.world manager spender = 0) →
    TokenState (seeds ++ listed) B.token U resumed.world K ∧
      ∀ spender, B.allowance resumed.world manager spender = 0 := by
  intro child caller message item resumes seen ours external keeps tracked covered zero
  obtain ⟨res, succeeded, world⟩ := resumeCaller_ok_world resumes
  cases res with
  | revert | halt => exact world.symm ▸ ⟨covered, zero⟩
  | success out gas meter w sub trail =>
    change resumed.world = w at world
    rw [world] at seen ⊢
    have success : CallView.succeeded made.result = true := by rw [succeeded]; rfl
    have outside := external success
    have plain : child.message.kind = .call := rfl
    have value : child.message.context.value = 0 := rfl
    have unchanged : child.message.transfer child.checkpoint.world = .ok child.checkpoint.world := by
      simp only [Message.transfer, value, ne_self_iff_false, and_false, ↓reduceIte]
    have notManager : ctx.recipient ≠ manager := by rw [posm]; decide
    rcases item with ⟨_, done, _, _⟩ | ⟨ran, running, raw, run, entered, start, result, rfl⟩
    · rw [succeeded] at done
      have same := Except.ok.inj (unchanged.symm.trans ((enter_call_world plain).2 _ _ _ _ _ _ done))
      exact same ▸ ⟨covered, zero⟩
    obtain ⟨exit, hraw, settled⟩ := Except.bind_eq_ok (result.symm.trans succeeded)
    subst raw
    have finished := settle_success_rawFinished settled
    have listedCall := payment_mem_withdrawalAttempt ours outside seen
    rw [ite_eq_left success] at listedCall
    have rules := keeps _ listedCall outside
    change RulesOver B made.start [.call made (keeping (fun _ => False) (tried run)) w] w at rules
    rw [keeping_never_tried run (fun _ eq => by cases eq; exact finished)] at rules
    have entryWorld := Except.ok.inj (unchanged.symm.trans ((enter_call_world plain).1 running entered))
    have initial : child.checkpoint.world = made.start := entryWorld.trans start.symm
    obtain ⟨facts, hashed⟩ := tracked.2 running exit run entered
    have active : made.message.context.isStatic = false := by rw [message]; exact nonstatic
    have stat : StaticOK running := by
      intro isStatic
      rw [Frame.enter_run_context entered, ← message, active] at isStatic
      cases isStatic
    have callsOK : EveryCallOK B.token.addr [.call made (did run) w] := by
      intro call body after seen
      rw [everywhere] at seen
      rcases List.mem_cons.mp seen with first | deeper
      · cases first
        refine ⟨fun no => ?_, fun absent => ?_, ?_⟩
        · rw [ran] at no
          cases no
        · rw [caller] at absent
          cases absent
        intro actual eq
        cases caller.symm.trans eq
        refine ⟨fun _ => ?_, fun atManager => ?_, fun yes => ?_, ?_⟩
        · rw [message]
          rfl
        · exact (notManager (beq_iff_eq.mp atManager)).elim
        · rw [active] at yes
          cases yes
        · rintro _ ⟨_, _, ⟨⟨sender, origin, recipient, _⟩, _⟩⟩
          cases caller.symm.trans origin
          exact (notManager recipient).elim
      · apply frame_everyCallOK B.token.addr _ facts stat
        simpa only [everywhere, List.append_nil] using deeper
    have other : transferBy? manager B.token.addr made = none := by
      unfold transferBy?
      rw [caller, message, plain]
      apply ite_eq_right
      exact fun h => notManager (beq_iff_eq.mp h.1)
    exact firstPayment_tokenState run apart facts hashed settled plain start other rules callsOK
      (initial ▸ zero) (initial ▸ covered)

/-- At the reached unsubscribe call, recover its actual item from the frame run. The
two position-manager writes and the subscriber's result carry the token state from
entry to the world in which the withdrawal continues. -/
theorem unsubscribe_site_tokenState {seeds listed : List Bytes} {B : RuleBook}
    {root : CallMade} {entry site : Frame.Running} {exit : Except Fault Frame.Exit}
    {W : World} {v : Vals} {m : Memory} {grant access : Nat} {U : Int} {K : Nat}
    (run : Frame.Run entry (.exit exit)) (path : Frame.Run.Prefix entry site)
    (apart : PreApart (seeds ++ listed ++ constantPres)) (posm : site.context.recipient = Posm.addr)
    (nonstatic : site.context.isStatic = false) (balances : Posm.addr ∉ B.token.reads)
    (allowances : Posm.addr ∉ B.allowanceReads) (covered : TokenState (seeds ++ listed) B.token U W K)
    (zero : ∀ spender, B.allowance W manager spender = 0)
    (posted : site.state.world = world2 W site.context v)
    (ours : Lp.Ours root.call.message.context) (keeps : KeepsRulesInside B root.attempt)
    (withinRoot : ∀ item ∈ ownCalls (tried run), item ∈ ownCalls root.inside) :
    let child := notifyChild site.context (world2 W site.context v) site.state v m grant access
    let pending : Pending := ⟨.call 0xa0 0, false⟩
    step site = .ok (.spawn child pending 0x326b) → Lp.TransferTracked seeds child →
    ∃ made inside after, CallItemOf child made inside ∧ Item.call made inside after ∈ ownCalls root.inside ∧
      ∀ resumed, resumeCaller site.context.block.rules child pending made.result = .ok resumed →
        (CallView.succeeded made.result = true → ¬ Lp.Ours child.message.context) →
        TokenState (seeds ++ listed) B.token U resumed.world K ∧
          ∀ spender, B.allowance resumed.world manager spender = 0 := by
  intro child pending spawn tracked
  obtain ⟨made, inside, after, caller, message, item, inRun, agrees⟩ :=
    payment_at_reached_site run path spawn
  have found := withinRoot _ inRun
  obtain ⟨funded, noAllowance⟩ := unsubscribe_stores_keep_tokenState (v := v)
    posm balances allowances covered zero
  refine ⟨made, inside, after, item, found, ?_⟩
  intro resumed resumes outside
  rw [agrees resumed resumes] at found
  exact unsubscribe_keeps_tokenState apart posm nonstatic caller message item resumes found ours
    (fun success => message.symm ▸ outside success) keeps tracked (posted ▸ funded) (posted ▸ noAllowance)

end Blanc.V4.Headline
