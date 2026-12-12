import Blanc.Chain.MappingWords
import Blanc.Lift.LocalFrameStorage
import Blanc.Uniswap.V4.Proof.StoreOrigin
import Blanc.Composition.Uniswap.V4.Proof.TokenBalanceCoverage
import Blanc.Composition.Uniswap.V4.Usdc.StoreKinds
import Blanc.Composition.Uniswap.V4.Usdc.V1Dispatch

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

/-- A frame without external messages preserves every unwritten USDC word. -/
theorem localKeeps {v : UsdcVersion} (frame : UsdcFrame codes v fork F)
    (ops : SpineAll (fun n => localStorageOp n.start.getOp = true) F) (exit : exitWorld? F.exit = some w)
    (n : Nat) (spared : SpineSStoreP F (fun x => SStoreKey x ≠ n.toU256)) :
    sload usdc w n = sload usdc F.start.state.world n := by
  obtain ⟨out, s, finished⟩ := rawFinished_form frame.committed
  rw [finished] at exit
  change some s.world = some w at exit
  cases Option.some.inj exit
  exact congrArg U256.toNat (storage_of_local_frame (a := usdc)
    ops spared finished)

/-- A V1 frame preserves the USDC word at every key missing from its own writes. -/
theorem v1Keeps (frame : UsdcFrame codes .v1 fork F)
    (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code) (exit : exitWorld? F.exit = some w)
    (n : Nat) (spared : SpineSStoreP F (fun x => SStoreKey x ≠ n.toU256)) :
    sload usdc w n = sload usdc F.start.state.world n :=
  localKeeps frame (v1Local (frame.code.trans runtime) frame.entered) exit n spared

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

/-- Administrative stores either address a role word or a mapping outside
the balance and allowance tables. Mapping stores carry the hash seen in the frame. -/
inductive V1AdminKey (F x : Frame.Run.Node) : Prop where
  | plain (below : (SStoreKey x).toNat < 9)
  | mapping (a : U256) (base : Nat) (small : base < usdcPlainSlots) (outside : base ≠ 9)
      (seen : (mapPre a.toBytes base, 0) ∈ usdcFrameRefs F)
      (key : (SStoreKey x).toNat = hashSlot (mapPre a.toBytes base) 0)

def V1AdminWrites (F : Frame.Run.Node) : Prop := SpineSStoreP F (V1AdminKey F)

theorem V1RoleWrites.admin (writes : V1RoleWrites F) : V1AdminWrites F :=
  fun x mem st => .plain (lt_trans (writes x mem st) (by decide))

/-- A write in the original administrative tables or a later plain field
distinct from the supply. The latter includes the V2 rescuer slot. -/
structure AdminFrame (F : Frame.Run.Node) : Prop where
  internal : SpineAll (fun n => localStorageOp n.start.getOp = true) F
  stores : SpineSStoreP F fun x => V1AdminKey F x ∨
    ((SStoreKey x).toNat < usdcPlainSlots ∧ (SStoreKey x).toNat ≠ 11)

private theorem V1AdminWrites.toFrame (writes : V1AdminWrites F)
    (frame : UsdcFrame codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code) :
    AdminFrame F :=
  ⟨v1Local (frame.code.trans runtime) frame.entered, fun x mem st => .inl (writes x mem st)⟩

variable {v : UsdcVersion}

private theorem AdminFrame.supply (writes : AdminFrame F)
    (frame : UsdcFrame codes v fork F)
    (exit : exitWorld? F.exit = some w)
    {refs : List (Bytes × Nat)} (apart : UsdcFrameApart F refs) :
    sload usdc w 11 = sload usdc F.start.state.world 11 := by
  refine localKeeps frame writes.internal exit 11 ?_
  intro x mem st eq
  have same : (SStoreKey x).toNat = 11 := by rw [eq]; rfl
  rcases writes.stores x mem st with key | later
  · cases key with
    | plain below => omega
    | mapping a base small outside seen key =>
      exact apart.2 _ (List.mem_append_left _ seen) 11 (by decide) (key.symm.trans same)
  · exact later.2 same

private theorem AdminFrame.mapping (writes : AdminFrame F)
    (frame : UsdcFrame codes v fork F)
    (exit : exitWorld? F.exit = some w)
    {refs : List (Bytes × Nat)} (apart : UsdcFrameApart F refs)
    {holder : Address} {slot : Nat} (watch : (mapPre (addrWord holder) slot, 0) ∈ refs)
    (bound : slot < 2 ^ 256) (other : ∀ b, b < usdcPlainSlots → b ≠ 9 → slot ≠ b) :
    sload usdc w (hashSlot (mapPre (addrWord holder) slot) 0) =
      sload usdc F.start.state.world (hashSlot (mapPre (addrWord holder) slot) 0) := by
  refine localKeeps frame writes.internal exit _ ?_
  intro x mem st eq
  have same := congrArg U256.toNat eq
  have bounded : hashSlot (mapPre (addrWord holder) slot) 0 < 2 ^ 256 := Nat.mod_lt _ (by decide)
  rw [U256.toNat_toU256_of_lt bounded] at same
  rcases writes.stores x mem st with key | later
  · cases key with
    | plain below =>
      exact apart.2 _ (List.mem_append_right _ watch) _ (lt_trans below (by decide)) same.symm
    | mapping a base small outside seen key =>
      have eqPre := congrArg Prod.fst (apart.1 _ (List.mem_append_right _ watch)
        _ (List.mem_append_left _ seen) (same.symm.trans key))
      exact other base small outside (Blanc.V4.Proof.mapPre_base_eq
        (addrWord_length holder) (U256.length_toBytes a) bound (lt_trans small (by decide)) eqPre)
  · exact apart.2 _ (List.mem_append_right _ watch) _ later.1 same.symm

theorem AdminFrame.ledger (writes : AdminFrame F) (frame : UsdcFrame codes v fork F)
    (exit : exitWorld? F.exit = some w)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin (usdcTokenOf v) F.start.state.world
      (sload usdc F.start.state.world 11)) :
    BalancesWithin (usdcTokenOf v) w (sload usdc w 11) := by
  refine covered.of_changed ∅ ?_ ?_
  · intro a _
    have raw : usdcWord w a = usdcWord F.start.state.world a :=
      writes.mapping frame exit (apart a) (List.mem_singleton_self _)
        (by decide) (fun _ _ ne => Ne.symm ne)
    cases v
    · exact raw
    · exact raw
    · exact raw
    · exact congrArg (fun n => n % 2 ^ 255) raw
  · rw [Finset.sum_empty, Finset.sum_empty, writes.supply frame exit (apart 0)]

theorem AdminFrame.allowance (writes : AdminFrame F) (frame : UsdcFrame codes v fork F)
    (exit : exitWorld? F.exit = some w)
    {owner spender : Address}
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)]) :
    usdcBook.allowance w owner spender = usdcBook.allowance F.start.state.world owner spender :=
  writes.mapping frame exit apart (List.Mem.tail _ (List.mem_singleton_self _))
    (Nat.mod_lt _ (by decide)) (fun b small _ =>
      apart.2 _ (List.mem_append_right _ List.mem_cons_self) b small)

theorem V1AdminWrites.ledger (writes : V1AdminWrites F) (frame : UsdcFrame codes .v1 fork F)
    (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code) (exit : exitWorld? F.exit = some w)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin (usdcTokenOf .v1) F.start.state.world
      (sload usdc F.start.state.world 11)) :
    BalancesWithin (usdcTokenOf .v1) w (sload usdc w 11) :=
  (writes.toFrame frame runtime).ledger frame exit apart covered

theorem V1AdminWrites.allowance (writes : V1AdminWrites F) (frame : UsdcFrame codes .v1 fork F)
    (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code) (exit : exitWorld? F.exit = some w)
    {owner spender : Address}
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)]) :
    usdcBook.allowance w owner spender = usdcBook.allowance F.start.state.world owner spender :=
  (writes.toFrame frame runtime).allowance frame exit apart

theorem V1RoleWrites.ledger (writes : V1RoleWrites F) (frame : UsdcFrame codes .v1 fork F)
    (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code) (exit : exitWorld? F.exit = some w)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin (usdcTokenOf .v1) F.start.state.world
      (sload usdc F.start.state.world 11)) :
    BalancesWithin (usdcTokenOf .v1) w (sload usdc w 11) :=
  writes.admin.ledger frame runtime exit apart covered

theorem V1RoleWrites.allowance (writes : V1RoleWrites F) (frame : UsdcFrame codes .v1 fork F)
    (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code) (exit : exitWorld? F.exit = some w)
    {owner spender : Address}
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)]) :
    usdcBook.allowance w owner spender = usdcBook.allowance F.start.state.world owner spender :=
  writes.admin.allowance frame runtime exit apart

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
