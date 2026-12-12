import Blanc.Composition.Uniswap.V4.Usdc.Migration
import Blanc.Composition.Uniswap.V4.Usdc.PackedTransfer
import Blanc.Composition.Uniswap.V4.Usdc.PackedFlagFrame

/-! # USDC initializeV2_1 with the packed balance reader

The retained migration handler now uses the packed balance helpers and
sets the blacklist bit after the optional transfer. -/

namespace Blanc.V4.Usdc.Migration

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline

variable {F x y : Frame.Run.Node} {target : Address} {amount d : U256}
    {rest : List U256} {w : World} {codes : UsdcCodes} {fork : Fork}

open Blanc.Lift.Usdc.Impl

private theorem packedFinish (prior : Coverage .v22 F w)
    (hs : SFunc.RunSpine cert x t_1883_c64 (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = amount :: target.toU256 :: d :: rest)
    (hw : x.start.state.world = w) :
    LocatedReturn F (fun r => Coverage .v22 F r.start.state.world) x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_1883_c64 at hs
  step_spine_all
  refine cpsStep_contextWord (by decide) (word := fun cx => cx.recipient.toU256)
    step_address hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  rw [asUsdc] at hst
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run ctx stack world pos hs hc
  have entry : cert.prog[86]? = some (Packed.Blacklist.update Packed.Blacklist.add) := rfl
  cases Option.some.inj (got.symm.trans entry)
  obtain ⟨hst, flagged⟩ := Packed.Blacklist.runUpdate Packed.Blacklist.add run ctx asUsdc stack world pos
  have middle : Coverage .v22 F resumed.start.state.world := fun apart covered =>
    flagged.ledger apart (prior apart covered)
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  have hw : resumed.start.state.world = resumed.start.state.world := rfl
  unfold t_188c_c64 at hs
  step_spine_all
  refine LocatedReturn.store hs hc hst hm hw (show (Bytes.toU256 [18]).toNat = 18 from rfl) ?_
  intro nx post hs hc hst hm hw last
  rw [asUsdc] at last
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ out _ world _ node same
  cases Option.some.inj (ended.symm.trans same)
  rw [world]
  exact middle.version last

theorem packedHandler {g : SFunc} (asUsdc : F.start.context.recipient = usdc)
    (got : cert.prog[64]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = target.toU256 :: d :: rest)
    (hw : x.start.state.world = F.start.state.world)
    (loc : (⟨some F⟩ : SpineOrigin).At x) :
    Coverage .v22 F y.start.state.world := by
  have entry : cert.prog[64]? = some t_1853_c64 := rfl
  cases Option.some.inj (got.symm.trans entry)
  let Q := fun r : Frame.Run.Node => Coverage .v22 F r.start.state.world
  suffices h : LocatedReturn F Q x (some y) from h loc y rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_1853_c64 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_1865_c64 at hs
  step_spine_all
  refine cpsStep_contextWord (by decide) (word := fun cx => cx.recipient.toU256)
    step_address hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  rw [asUsdc] at hst
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run ctx stack world _ hs hc
  obtain ⟨value, hst, hw, _⟩ :=
    Packed.read got run ((congrArg CallContext.recipient ctx).trans asUsdc) stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_1870_c64 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_1879_c64 at hs
    step_spine_all
    refine cpsStep_contextWord (by decide) (word := fun cx => cx.recipient.toU256)
      step_address hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    rw [asUsdc] at hst
    step_spine_all
    refine LocatedReturn.call hs hc hst hw ?_
    intro g inner paid got run ctx stack world pos cont back
    obtain ⟨returned, moved⟩ := Packed.transfer got run ctx asUsdc stack world pos
    exact packedFinish (fun apart covered => moved.ledger apart covered) cont back asUsdc returned rfl
  · intro nx _ hs hc hst hm hw
    exact packedFinish (fun _ covered => covered) hs hc asUsdc hst hw

theorem v22 (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0x2fc81e09)
    (exit : exitWorld? F.exit = some w) : Coverage .v22 F w := by
  let mask := (List.range cert.prog.length).map fun i => [7, 10, 64, 83, 86, 93, 96, 98, 99, 100, 109].contains i
  refine BoolFrame.addressOnly v22Routes ⟨(0x04, 0x89), (0x05, 0x17), (0x18, 0x53), 64⟩
    (mask := mask) (P := Coverage .v22 F) frame runtime cert_check selector ?_
    (by decide +kernel) (by decide +kernel) (packedHandler (beq_iff_eq.mp frame.runsAs)) exit
  rfl

end Blanc.V4.Usdc.Migration
