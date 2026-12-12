import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCommittedTakes

/-! # The singleton committed removal in the actual ETH/token withdrawal callback -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift.UniswapV4
open PositionManager.GasCallback

/-- The callback's only committed modification is the given raw reached removal, including
its original body, call start, and caller's resumed world. The recipient the takes pay (the
request's word resolved, `paid`), the token and a currency-0 token are outside the two protocol
accounts. Their code
can call back into either protocol account. -/
theorem withdrawalCallback_committedRemoval {min0 min1 : Nat} {running : Frame.Running} {e : Frame.Run.End}
    (run : Frame.Run running e) {W : World} {a rword recipient c0 token : Address} {t : U256} {x : Nat}
    (paid : Lp.RecipientResolves (Lp.LockedForRemovals (calls (tried run))) rword recipient)
    (currency0 : Lp.currency W t 0 = c0) (currency : Lp.currency W t 1 = token)
    (apart0 : c0 ≠ 0 → c0 ≠ manager ∧ c0 ≠ Posm.addr) (erc20 : token ≠ 0) (apart : token ≠ manager ∧ token ≠ Posm.addr)
    (recorded : Lp.WithdrawalCallbackCalls W a t x min0 min1 rword (calls (tried run))) {removal : CallMade}
    (present : Item.call removal.call removal.inside removal.after ∈ calls (tried run))
    (role : ByPosmToManager selModifyLiquidity removal.call) :
    committedBy selModifyLiquidity (tried run) = [removal] := by
  obtain ⟨site, access, after, middle, delta, fees, rows⟩ := recorded
  have posm : Lp.RunsPosm running.context := by
    obtain ⟨ctx, caller, runs⟩ := role.1
    rw [caller_of_mem_calls_tried run present] at caller
    cases caller
    exact runs
  have chosenWord := withdrawalCallback_rowsRecipient run posm rows paid
  obtain ⟨packet, seen⟩ := rows
  let C := site.context
  let w0 := PoolManager.GasModify.cw C 0x224
  let w1 := PoolManager.GasModify.cw C 0x244
  let chosen := takePairRecipient C after (PoolManager.GasModify.cw C 0x264)
  obtain ⟨word0, word1⟩ := withdrawalCallback_currencyWords packet currency0 currency
  change w0 = c0.toU256 at word0
  change w1 = token.toU256 at word1
  change chosen = recipient.toU256 at chosenWord
  refine committedRemoval_of_rows (ctx := C) (cur0 := w0) (cur1 := w1) (selected := chosen)
    (fun _ _ row => row.2.2.1) ?_ ?_ ?_ seen present role
  · intro made inside row
    obtain ⟨gas, meter, sub, trail, result⟩ := row.2.2.2
    rw [result]
    rfl
  · intro cr dest
    rw [word0, toAddress_toU256] at dest
    by_cases ether : c0 = 0
    · rw [ite_eq_left ether, chosenWord, toAddress_toU256] at dest
      exact outside_at paid.1.1 paid.1.2.1 dest
    · rw [ite_eq_right ether] at dest
      exact outside_at (apart0 ether).1 (apart0 ether).2 dest
  · intro cr dest
    rw [word1, toAddress_toU256, ite_eq_right erc20] at dest
    exact outside_at apart.1 apart.2 dest

end Blanc.V4.Headline
