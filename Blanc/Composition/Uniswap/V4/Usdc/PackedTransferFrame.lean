import Blanc.Composition.Uniswap.V4.Usdc.PackedTransfer
import Blanc.Composition.Uniswap.V4.Usdc.V2BoolFrame
import Blanc.Composition.Uniswap.V4.Usdc.V2SpendBody

/-! # USDC V2.2 direct and delegated transfers

Both handlers check the packed blacklist independently for every participant.
The delegated transfer returns to the shared allowance subtraction. -/

namespace Blanc.V4.Usdc.Packed

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork} {w : World}

def Direct (F : Frame.Run.Node) (w : World) : Prop :=
  ∃ target amount, Transfer F F.start.state.world w F.start.context.caller target amount

def Delegated (F : Frame.Run.Node) (w : World) : Prop :=
  ∃ source target amount mid left, Transfer F F.start.state.world mid source target amount ∧
    RawSpend.Debit F source F.start.context.caller left mid w ∧
    left + amount = usdcBook.allowance mid source F.start.context.caller

/-- The amount and recipient come from the actual calldata. -/
def DirectResult (F : Frame.Run.Node) (w : World) : Prop :=
  Transfer F F.start.state.world w F.start.context.caller (BoolFrame.account F)
    (BoolFrame.quantity F).toNat

theorem directHandler (asUsdc : F.start.context.recipient = usdc) :
    BoolFrame.Decoded cert 37 F (DirectResult F) := by
  intro x y f d rest got hs hc hst hw loc
  have entry : cert.prog[37]? = some t_2fa6_c37 := rfl
  cases Option.some.inj (got.symm.trans entry)
  let Q := fun r : Frame.Run.Node => (∃ flag, r.start.state.stack = flag :: rest) ∧ DirectResult F r.start.state.world
  suffices h : LocatedReturn F Q x (some y) from h loc y rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_2fa6_c37 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_3033_c37 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ hs hc
  obtain ⟨⟨flag, hst⟩, hw⟩ := query load run stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_303d_c37 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_3093_c37 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ hs hc
  obtain ⟨⟨flag, hst⟩, hw⟩ := query load run stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_309d_c37 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_30f3_c37 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run ctx stack before member hs hc
  obtain ⟨hst, moved⟩ := transfer load run ctx asUsdc stack before member
  have hw : resumed.start.state.world = resumed.start.state.world := rfl
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_30fe_c37 at hs
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro z ended _ out _ world _ last same
  cases Option.some.inj (ended.symm.trans same)
  exact ⟨⟨_, out⟩, world.symm ▸ moved⟩

theorem delegatedHandler (asUsdc : F.start.context.recipient = usdc) :
    BoolFrame.ThreeEffect cert 68 F (Delegated F) := by
  intro x y f a b amount d rest got hs hc hst hw loc
  have entry : cert.prog[68]? = some t_1437_c68 := rfl
  cases Option.some.inj (got.symm.trans entry)
  let Q := fun r : Frame.Run.Node => (∃ flag, r.start.state.stack = flag :: rest) ∧ Delegated F r.start.state.world
  suffices h : LocatedReturn F Q x (some y) from h loc y rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_1437_c68 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_14c4_c68 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ hs hc
  obtain ⟨⟨flag, hst⟩, hw⟩ := query load run stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_14ce_c68 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_1524_c68 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ hs hc
  obtain ⟨⟨flag, hst⟩, hw⟩ := query load run stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_152e_c68 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_1584_c68 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ hs hc
  obtain ⟨⟨flag, hst⟩, hw⟩ := query load run stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_158e_c68 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_15e4_c68 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_166d_c68 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run ctx stack before member hs hc
  obtain ⟨hst, moved⟩ := transfer load run ctx asUsdc stack before member
  intro pos last eq
  obtain ⟨out, left, store, less⟩ :=
    RawSpend.afterPayment (0x16, 0xb3) (0x41, 0x63) v22Arithmetic hs hc asUsdc hst rfl pos last eq
  exact ⟨out, _, _, _, _, left, moved, store, less⟩

theorem directResult (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0xa9059cbb)
    (exit : exitWorld? F.exit = some w) : DirectResult F w := by
  let mask := (List.range cert.prog.length).map fun i => [7, 37, 83, 93, 96, 98, 99, 100].contains i
  refine BoolFrame.twoDecoded v22Routes ⟨(0x04, 0x28), (0x0c, 0xb1), (0x2f, 0xa6), 37⟩
    (mask := mask) frame runtime cert_check selector ?_ (by decide +kernel) (by decide +kernel)
    (directHandler (beq_iff_eq.mp frame.runsAs)) exit
  rfl

theorem direct (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0xa9059cbb)
    (exit : exitWorld? F.exit = some w) : Direct F w := by
  exact ⟨_, _, directResult frame runtime selector exit⟩

theorem delegated (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0x23b872dd)
    (exit : exitWorld? F.exit = some w) : Delegated F w := by
  let mask := (List.range cert.prog.length).map fun i => [7, 68, 83, 93, 96, 98, 99, 100].contains i
  refine BoolFrame.three v22Routes ⟨(0x04, 0x28), (0x04, 0xa1), (0x14, 0x37), 68⟩
    (mask := mask) frame runtime cert_check selector ?_ (by decide +kernel) (by decide +kernel)
    (delegatedHandler (beq_iff_eq.mp frame.runsAs)) exit
  rfl

theorem Delegated.ledger (effect : Delegated F w)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin usdcToken F.start.state.world (sload usdc F.start.state.world 11)) :
    BalancesWithin usdcToken w (sload usdc w 11) := by
  obtain ⟨_, _, _, _, _, moved, stored, _⟩ := effect
  exact stored.ledger (I := .v22) apart (moved.ledger apart covered)

theorem Delegated.allowance {owner spender : Address} (effect : Delegated F w)
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)])
    (zero : usdcBook.allowance F.start.state.world owner spender = 0) :
    usdcBook.allowance w owner spender = 0 := by
  obtain ⟨_, _, _, _, _, moved, stored, less⟩ := effect
  exact stored.keeps_zero apart (Nat.le.intro less) ((moved.allowance apart).trans zero)

end Blanc.V4.Usdc.Packed
