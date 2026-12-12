import Blanc.Uniswap.V4.Proof.SolvencyLocalWithin
import Blanc.Composition.Uniswap.V4.Usdc.PackedSites

/-! # The cumulative manager balance fall inside one packed transfer -/

namespace Blanc.V4.Usdc.Packed

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline

/-- The debit charges the transferred amount. The credit consumes no budget, including
when the recipient is the manager and both stores write the same balance slot. -/
theorem directWithin {F : Frame.Run.Node} {fork : Fork} {w : World} {budget : Nat}
    (frame : UsdcFrame mainnetCodes .v22 fork F)
    (selector : word F.start.context.calldata = 0xa9059cbb)
    (caller : F.start.context.caller = manager) (exit : exitWorld? F.exit = some w)
    (ops : LocalOps F none)
    (apart : ∀ b, b ≠ manager → (mapPre (addrWord b) 9, 0) ∈ usdcFrameRefs F →
      v1BalanceSlot manager ≠ v1BalanceSlot b)
    (enough : (BoolFrame.quantity F).toNat ≤ budget) :
    ∃ left last, within manager usdc (fun u => usdcToken.balance u manager) budget
      F.start.state.world (did F.run) = some (left, last) ∧
      (fallTo (fun u => usdcToken.balance u manager) left last w).isSome := by
  classical
  obtain ⟨x, y, sites, covers⟩ := directSites frame selector exit
  rw [caller] at sites
  obtain ⟨mid, debit, credit, debitSite, creditSite, paid, received, debitStore, creditStore⟩ :=
    sites.effect
  let amount := (BoolFrame.quantity F).toNat
  let debitCharge := fun n => if n = x then some amount else none
  let charge := fun n => if isSStore n then debitCharge n else none
  have total : ((Frame.Run.spine F.run).filterMap charge).sum ≤ budget := by
    unfold charge
    rw [← List.filterMap_filter, (covers.filterMap debitCharge).sum_nat]
    simp only [debitCharge, List.filterMap_cons, ite_eq_right sites.distinct.symm,
      List.filterMap_nil]
    exact enough
  obtain ⟨data, s, finished⟩ := rawFinished_form frame.committed
  have finalWorld : s.world = w := by
    rw [finished] at exit
    exact Option.some.inj exit
  have edges : ∀ n ∈ Frame.Run.spine F.run, ∀ nx, n.parentNext = some nx →
      usdcToken.balance n.start.state.world manager -
        usdcToken.balance nx.start.state.world manager ≤ (charge n).getD 0 := by
    intro n member nx next
    by_cases isDebit : n = x
    · subst n
      obtain ⟨after, atAfter, world⟩ := debitSite.post
      cases Option.some.inj (next.symm.trans atAfter)
      rw [debitSite.pre, world, debitStore.balance, ← paid, Nat.add_sub_cancel_left]
      have charged : charge x = some amount := by
        unfold charge debitCharge
        rw [ite_eq_left (isSStore_iff.mpr debitSite.store), ite_eq_left (Eq.refl x)]
      rw [charged]
      exact Nat.le_refl _
    by_cases isCredit : n = y
    · subst n
      obtain ⟨after, atAfter, world⟩ := creditSite.post
      cases Option.some.inj (next.symm.trans atAfter)
      rw [creditSite.pre, world]
      suffices nondecreasing : usdcToken.balance mid manager ≤ usdcToken.balance w manager by
        rw [Nat.sub_eq_zero_of_le nondecreasing]
        exact Nat.zero_le _
      by_cases self : BoolFrame.account F = manager
      · rw [self] at received creditStore
        rw [creditStore.balance, received]
        exact Nat.le_add_right _ _
      · rw [creditStore.other (apart _ self sites.targetSeen)]
    have notStore : ¬ IsSStoreNode n := by
      intro store
      have listed := covers.mem_iff.mp (List.mem_filter.mpr ⟨member, isSStore_iff.mpr store⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      exact listed.elim isDebit isCredit
    have kept := storage_of_local_next (a := usdc) (k := (mapPre (addrWord manager) 9).keccak)
      (ops n member) next (fun store => (notStore store).elim)
    change usdcWord n.start.state.world manager % 2 ^ 255 -
      usdcWord nx.start.state.world manager % 2 ^ 255 ≤ _
    rw [← sload_balance, ← sload_balance, kept, Nat.sub_self]
    exact Nat.zero_le _
  obtain ⟨left, last, walked, endpoint⟩ :=
    within_of_local_spine (holder := manager) (token := usdc)
      (observe := fun st => usdcToken.balance (stateWorld st) manager) ops finished charge edges total
  refine ⟨left, last, walked, ?_⟩
  change usdcToken.balance last manager = usdcToken.balance s.world manager at endpoint
  rw [finalWorld] at endpoint
  rw [fallTo, endpoint, Nat.sub_self, ite_eq_left (Nat.zero_le _)]
  rfl

end Blanc.V4.Usdc.Packed
