import Blanc.Lift.LocalFrameStorage
import Blanc.Uniswap.V4.Proof.TokenBalanceCoverage
import Blanc.Uniswap.V4.Usdc.StoreKinds
import Blanc.Uniswap.V4.Usdc.V1Dispatch

/-! # V1 administrative changes

The V1 runtime makes no calls. A bound on the slot of each administrative write
therefore suffices to preserve every balance and allowance, including on paths
that reach more than one write.
-/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline

variable {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork} {w : World}

private def allV1 := List.replicate cert.prog.length true

private theorem checked : entriesOpsOk localStorageOp cert.prog allV1 = true := by decide +kernel

/-- Even when called in another storage context, V1 cannot start a child or delete an account. -/
theorem v1Local (bytes : F.start.context.code = Blanc.Lift.Usdc.ImplV1.code)
    (entered : F.start.Entered) :
    SpineAll (fun n => localStorageOp n.start.getOp = true) F := by
  obtain ⟨f, found, run⟩ := lift_prefix_node cert_check bytes entered.pc
  exact run.spineAll_of_tree (inv := fun _ => True) checked (fun _ _ ok => ok)
    (fun _ _ _ _ _ => trivial) (entry_opsOk checked (show allV1.getD 0 false = true from rfl) found)
    trivial fun _ eq => by cases eq

theorem v1DelegatesOnly (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code) :
    UsdcDelegatesOnly codes .v1 := by
  intro fork F _ _ bytes entered x member
  have op : localStorageOp x.start.getOp = true := v1Local (F := F) (bytes.trans runtime) entered x member
  constructor
  · intro eq
    rw [eq] at op
    cases op
  · intro m eq
    rw [eq] at op
    cases op

/-- A V1 frame preserves the USDC word at every key missing from its own writes. -/
theorem v1Keeps (frame : UsdcFrame codes .v1 fork F)
    (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code) (exit : exitWorld? F.exit = some w)
    (n : Nat) (spared : SpineSStoreP F (fun x => SStoreKey x ≠ n.toU256)) :
    sload usdc w n = sload usdc F.start.state.world n := by
  obtain ⟨out, s, finished⟩ := rawFinished_form frame.committed
  rw [finished] at exit
  change some s.world = some w at exit
  cases Option.some.inj exit
  exact congrArg U256.toNat (storage_of_local_frame (a := usdc)
    (v1Local (frame.code.trans runtime) frame.entered) spared finished)

/-- Slots 0 through 2 hold roles and the pause flag. -/
def V1RoleWrites (F : Frame.Run.Node) : Prop :=
  SpineSStoreP F (fun x => (SStoreKey x).toNat < 3)

theorem V1RoleWrites.kinds (writes : V1RoleWrites F) : SpineSStoreP F (UsdcStoreKind F) := by
  intro x member store
  have h : (SStoreKey x).toNat < 3 := writes x member store
  refine .plain (lt_trans h (by decide)) (fun eq => by omega) ?_
  intro mem
  simp only [usdcStringSlots, List.mem_cons, List.not_mem_nil, or_false] at mem
  omega

theorem V1RoleWrites.keeps (writes : V1RoleWrites F) (frame : UsdcFrame codes .v1 fork F)
    (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code) (exit : exitWorld? F.exit = some w)
    (n : Nat) (above : 3 ≤ n) (bound : n < 2 ^ 256) :
    sload usdc w n = sload usdc F.start.state.world n := by
  refine v1Keeps frame runtime exit n ?_
  intro x member store eq
  have h : (SStoreKey x).toNat < 3 := writes x member store
  rw [eq, U256.toNat_toU256_of_lt bound] at h
  omega

private theorem aboveRoles {refs : List (Bytes × Nat)} {name : Bytes}
    (apart : UsdcFrameApart F refs) (seen : (name, 0) ∈ refs) : 3 ≤ hashSlot name 0 := by
  by_contra! small
  exact apart.2 _ (List.mem_append_right _ seen) _ (lt_trans small (by decide)) rfl

theorem V1RoleWrites.ledger (writes : V1RoleWrites F) (frame : UsdcFrame codes .v1 fork F)
    (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code) (exit : exitWorld? F.exit = some w)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin (usdcTokenOf .v1) F.start.state.world
      (sload usdc F.start.state.world 11)) :
    BalancesWithin (usdcTokenOf .v1) w (sload usdc w 11) := by
  have keeps := writes.keeps frame runtime exit
  refine covered.of_changed ∅ ?_ ?_
  · intro a _
    exact keeps _ (aboveRoles (apart a) (List.mem_singleton_self _)) (Nat.mod_lt _ (by decide))
  · rw [Finset.sum_empty, Finset.sum_empty, keeps 11 (by decide) (by decide)]

theorem V1RoleWrites.allowance (writes : V1RoleWrites F) (frame : UsdcFrame codes .v1 fork F)
    (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code) (exit : exitWorld? F.exit = some w)
    {owner spender : Address}
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)]) :
    usdcBook.allowance w owner spender = usdcBook.allowance F.start.state.world owner spender :=
  writes.keeps frame runtime exit _ (aboveRoles apart
    (List.Mem.tail _ (List.mem_singleton_self _))) (Nat.mod_lt _ (by decide))

theorem V1RoleWrites.wiring (writes : V1RoleWrites F) (frame : UsdcFrame codes .v1 fork F)
    (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code) (exit : exitWorld? F.exit = some w)
    (formed : UsdcFrameWellFormed F.start.state.world) :
    UsdcFrameWellFormed w ∧
      sload usdc w usdcImplSlot = sload usdc F.start.state.world usdcImplSlot ∧
      sload usdc w usdcAdminSlot = sload usdc F.start.state.world usdcAdminSlot := by
  have keeps := writes.keeps frame runtime exit
  refine ⟨?_, keeps _ (by decide) (by decide), keeps _ (by decide) (by decide)⟩
  unfold UsdcFrameWellFormed at formed ⊢
  rwa [keeps 8 (by decide) (by decide), keeps 4 (by decide) (by decide),
    keeps 5 (by decide) (by decide), keeps 7 (by decide) (by decide)]

end Blanc.V4.Usdc
