import Blanc.Composition.Uniswap.V4.Usdc.V1Admin
import Blanc.Lift.StorePrefix

/-! # The master minter and initialization byte shared by all USDC implementations -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline

def minterStore (x : Frame.Run.Node) : Prop :=
  (SStoreKey x).toNat = 8 ∧
    (SStoreVal x).toNat / 2 ^ 160 =
      sload x.start.context.recipient x.start.state.world 8 / 2 ^ 160

/-- The master's address may change while every upper byte stays in place. -/
theorem minterStore_classified {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
    {v : UsdcVersion} (frame : UsdcRuns codes v fork F)
    (stores : SpineSStoreP F minterStore) :
    SpineSStoreP F (UsdcStoreKind F) ∧ V1AdminWrites F := by
  constructor
  · intro x mem st
    obtain ⟨key, high⟩ := stores x mem st
    have recipient : F.start.context.recipient = usdc := beq_iff_eq.mp frame.runsAs
    rw [spine_context F.run x mem, recipient] at high
    refine .plain (by rw [key]; decide) ?_ ?_
    · intro _ formed
      rw [high]
      exact formed.1
    · rw [key]
      exact fun bad => (show 8 ∉ usdcStringSlots by decide) bad |>.elim
  · intro x mem st
    exact .plain (by rw [(stores x mem st).1]; decide)

def InitSeen (F x : Frame.Run.Node) : Prop :=
  (⟨some F⟩ : SpineOrigin).At x ∧ sload usdc x.start.state.world 8 / 2 ^ 160 % 2 ^ 8 ≠ 0

theorem initStep {F : Frame.Run.Node} (localOps : SpineAll (fun n =>
    localStorageOp n.start.getOp = true) F) (x y : Frame.Run.Node) (hx : InitSeen F x)
    (next : x.parentNext = some y) (free : ¬ IsSStoreNode x) : InitSeen F y := by
  have op : localStorageOp x.start.getOp = true :=
    localOps x ((hx.1 F rfl).subset (spine_self_mem x))
  have eq : sload usdc y.start.state.world 8 = sload usdc x.start.state.world 8 :=
    congrArg U256.toNat (storage_of_local_next op next (fun st => (free st).elim))
  exact ⟨hx.1.next next, by rw [eq]; exact hx.2⟩

theorem initFlag_zeroTest {v : U256} (flag : v.toNat / 2 ^ 160 % 2 ^ 8 ≠ 0) :
    (U256.and 255 (v / Nat.toU256 (2 ^ 160))).eqCheck 0 = 0 := by
  apply U256.eqCheck_eq_zero_iff.mpr
  intro zero
  have h := congrArg U256.toNat zero
  rw [U256.toNat_and, Nat.and_comm, show (255 : U256).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, U256.toNat_div (by decide)] at h
  exact flag h

end Blanc.V4.Usdc
