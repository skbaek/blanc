import Blanc.Chain.PlaceCarry
import Blanc.Composition.Uniswap.V4.Usdc.TraceSelectors
import Blanc.Composition.Uniswap.V4.Usdc.TraceSlots

/-! # Classifying individual USDC writes

The caller and input of a delegate frame are those of the use of
the token. Classify the writes with those two fields first, before
putting each change back into its enclosing call.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.BinaryDispatch
open Blanc.V4.Headline

structure Movement (F : Frame.Run.Node) (before after : World) : Prop where
  debit : usdcToken.balance after manager < usdcToken.balance before manager →
    word F.start.context.calldata ∈ debiting ∧
      (F.start.context.caller = manager ∨
        0 < usdcBook.allowance before manager F.start.context.caller)
  grant : ∀ spender, usdcBook.allowance before manager spender < usdcBook.allowance after manager spender →
    word F.start.context.calldata ∈ directApprovalSelectors ∧ F.start.context.caller = manager

variable {F x y : Frame.Run.Node} {before after : World} {made : Call}

theorem Movement.at_call (h : Movement F before after)
    (caller : F.start.context.caller = sentBy made)
    (data : F.start.context.calldata = made.message.context.calldata) :
    MoveOK usdcBook ⟨before, after, some made⟩ := by
  refine ⟨fun fall => ?_, fun spender grow => ?_, ?_, ?_⟩
  · refine ⟨made, rfl, ?_⟩
    have permission := (h.debit fall).2
    rw [caller] at permission
    exact permission
  · exact ⟨made, rfl, caller.symm.trans (h.grant spender grow).2⟩
  · intro c role use request other
    cases Option.some.inj use
    apply Nat.le_of_not_gt
    intro fall
    have op := (h.debit fall).1
    rw [data] at op
    exact (manager_selectors request).2 other op
  · intro c role spender use request
    cases Option.some.inj use
    apply Nat.le_of_not_gt
    intro grow
    have op := (h.grant spender grow).1
    rw [data] at op
    exact (manager_selectors request).1 op

theorem Movement.neutral (balance : usdcToken.balance before manager ≤ usdcToken.balance after manager)
    (allowance : ∀ s, usdcBook.allowance after manager s ≤ usdcBook.allowance before manager s) :
    Movement F before after :=
  ⟨fun fall => (Nat.not_lt_of_ge balance fall).elim,
    fun s grow => (Nat.not_lt_of_ge (allowance s) grow).elim⟩

/-- A change to a watched word identifies the slot of the instruction. -/
theorem key_of_change (store : IsSStoreNode x) (next : x.parentNext = some y)
    (who : x.start.context.recipient = usdc) {k : Nat} (bound : k < 2 ^ 256)
    (diff : sload usdc y.start.state.world k ≠ sload usdc x.start.state.world k) :
    k = (SStoreKey x).toNat := by
  by_contra ne
  apply diff
  refine congrArg U256.toNat ((PlaceCarry.sstore_post_world store next who).2 _ ?_)
  intro hit
  exact ne (by rw [← hit, U256.toNat_toU256_of_lt bound])

theorem Movement.spared (store : IsSStoreNode x) (next : x.parentNext = some y)
    (who : x.start.context.recipient = usdc)
    (balance : v1BalanceSlot manager ≠ (SStoreKey x).toNat)
    (allowance : ∀ s, hashSlot (usdcAllowancePre manager s) 0 ≠ (SStoreKey x).toNat) :
    Movement F x.start.state.world y.start.state.world := by
  apply Movement.neutral
  · have eq : usdcWord y.start.state.world manager = usdcWord x.start.state.world manager :=
      Classical.byContradiction fun ne =>
        balance (key_of_change store next who (Nat.mod_lt _ (by decide)) ne)
    exact (congrArg (· % 2 ^ 255) eq).symm.le
  · intro s
    exact Eq.le (Classical.byContradiction fun ne =>
      allowance s (key_of_change store next who (Nat.mod_lt _ (by decide)) ne))

end Blanc.V4.Usdc.Trace
