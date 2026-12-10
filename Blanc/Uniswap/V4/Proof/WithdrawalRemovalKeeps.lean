import Blanc.Chain.CallFreeKeeps
import Blanc.Uniswap.V4.Proof.WithdrawalLiquidityKept
import Blanc.Uniswap.V4.Proof.WithdrawalRequestReceipts

/-!
# T3 part 2: the removal keeps the position manager's words

Goal `blanc-uniswap-line-v1`, T3, `Lp.WithdrawalKeeps` part 2 (`removalKeeps`). The manager's
`modifyLiquidity` call inside the callback makes no call on the path the callback's rows record
(`Lp.WithdrawalCallbackRows`: `CallsAre (calls inside) []`), runs at the manager, and succeeds.
A callee that makes no call keeps every other account where it settles
(`callFree_frame_keeps_account`), so the position manager's storage, and with it every word
`Lp.RecordFlagKept` reads, is where the removal returns as where it started.

* `Lp.recordFlagKept_of_storage`: equal position-manager storage gives `Lp.RecordFlagKept`.
* `Lp.recordFlagKept_of_callFreeRemoval`: from the removal's own facts (its call item, a call to
  the manager that makes no call, its success, the position manager protected where it starts).
* `Lp.withdrawalCallback_removalKeeps`: from the callback's recorded rows, as the join holds them.
* `Lp.protected_callbackWorld`: the protection, from the position manager's code at `W`.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Blanc.V4 Blanc.V4.Proof

/-- A list whose calls at its own level are exactly none has no call item. -/
theorem CallView.NoCallItems.of_callsAre_nil {items : List Item}
    (quiet : CallView.CallsAre (CallView.calls items) []) : CallView.NoCallItems items := by
  intro made inside after seen
  induction items with
  | nil => exact List.not_mem_nil seen
  | cons item rest ih =>
    cases item with
    | step before =>
      exact ih quiet (by
        rcases List.mem_cons.mp seen with same | later
        · cases same
        · exact later)
    | call m i a => exact quiet.elim

/-- **Equal position-manager storage keeps the position manager's words of every token.** -/
theorem Lp.recordFlagKept_of_storage {ref w : World} (t : U256)
    (same : (w.state.get Posm.addr).storage = (ref.state.get Posm.addr).storage) :
    Lp.RecordFlagKept ref t w := by
  have word (k : Nat) : sload Posm.addr w k = sload Posm.addr ref k := by
    unfold sload; rw [same]
  refine ⟨⟨?_, fun j _ => word _⟩, ?_⟩
  · unfold Posm.info; rw [word]
  · unfold Posm.info; rw [word]

/-- **A call-free removal keeps the position manager's words**: the removal's call item is the
child's, with its code run; its message is the child's and goes to the manager; its calls at its
own level are exactly none; it succeeds where the caller resumes; and the position manager is
protected where its code starts. -/
theorem Lp.recordFlagKept_of_callFreeRemoval {removal : CallMade} {child : Frame} (t : U256)
    {output : Bytes} {gas : Nat} {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (item : CallItemOf child removal.call removal.inside) (ran : removal.call.ranCode = true)
    (message : removal.call.message = child.message)
    (toManager : removal.call.message.context.recipient = manager)
    (quiet : CallView.CallsAre (CallView.calls removal.inside) [])
    (prot : removal.call.start.state.Protected Posm.addr)
    (success : removal.call.result = .ok (.success output gas meter removal.after sub trail)) :
    Lp.RecordFlagKept removal.call.start t removal.after := by
  rcases item with ⟨notRan, _⟩ | ⟨_, cr, raw, c, entered, start, result, inside⟩
  · rw [ran] at notRan; cases notRan
  · have noCalls : CallView.NoCallItems (tried c) := by
      rw [← inside]; exact CallView.NoCallItems.of_callsAre_nil quiet
    have notPosm : child.message.context.recipient ≠ Posm.addr := by
      rw [← message, toManager]; decide +kernel
    rw [start] at prot ⊢
    have kept := callFree_frame_keeps_account entered c noCalls notPosm prot (result.symm.trans success)
    exact Lp.recordFlagKept_of_storage t kept.storage

/-- **T3 part 2, from the callback's rows.** In the callback's run (the position manager's code),
whose recorded calls are the withdrawal's rows, the manager's `modifyLiquidity` call keeps the
position manager's words of every token, from where its code starts to where the callback
resumes, given the position manager is protected where the removal's code starts. -/
theorem Lp.withdrawalCallback_removalKeeps {r : Frame.Running} {e : Frame.Run.End} (run : Frame.Run r e)
    {W : World} {a recipient : Address} {t : U256} {x : Nat} {removal : CallMade} (t' : U256)
    (posm : Lp.RunsPosm r.context)
    (recorded : Lp.WithdrawalCallbackCalls W a t x 0 0 recipient (calls (tried run)))
    (found : Item.call removal.call removal.inside removal.after ∈ calls (tried run))
    (role : ByPosmToManager selModifyLiquidity removal.call)
    (prot : removal.call.start.state.Protected Posm.addr) :
    Lp.RecordFlagKept removal.call.start t' removal.after := by
  have saved := recorded
  obtain ⟨site, access, after, middle, delta, fees, _, rows⟩ := saved
  generalize shape : calls (tried run) = items at rows found
  cases items with
  | nil => exact rows.elim
  | cons item tail =>
    cases item with
    | step => exact rows.elim
    | call c inner resumed =>
      have head : Item.call c inner resumed ∈ calls (tried run) := by
        rw [shape]; exact List.mem_cons_self
      have atManager := rows.1.1.2.1
      have headRole : ByPosmToManager selModifyLiquidity c := by
        refine ⟨⟨r.context, caller_of_mem_calls_tried run head, posm⟩, ?_, ?_⟩
        · rw [atManager]; exact managerWord_toAddress
        · rw [atManager]
          change calldataSelector (PositionManager.GasCallback.modifyCalldata _) = selModifyLiquidity
          simp only [PositionManager.GasCallback.modifyCalldata, List.append_assoc,
            calldataSelector_append_four (by rfl : ([0x5a, 0x6b, 0xcf, 0xda] : Bytes).length = 4)]
          decide +kernel
      have foundRun : Item.call removal.call removal.inside removal.after ∈ calls (tried run) := by
        rw [shape]; exact found
      have same : removal = ⟨c, inner, resumed⟩ :=
        withdrawalCallback_removal_unique recorded foundRun head role headRole
      obtain ⟨⟨_, message, item⟩, ran, quiet, g, meter, sub, trail, result⟩ := rows.1
      subst same
      have back := withdrawalCallback_removal_after run posm recorded foundRun role result
      exact Lp.recordFlagKept_of_callFreeRemoval t' item ran message role.2.1 quiet prot (by rw [back]; exact result)

/-- **The position manager is protected where the callback starts**, from its code at `W`. -/
theorem Lp.protected_callbackWorld {W : World} (a : Address)
    (hposm : W.state.getCode Posm.addr = Posm.code) :
    (Lp.callbackWorld W a).state.Protected Posm.addr := by
  refine .inr ?_
  rw [Lp.callbackWorld_state]
  change (W.state.getCode Posm.addr).size ≠ 0
  rw [hposm]
  decide +kernel

end Blanc.V4.Headline
