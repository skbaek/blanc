import Blanc.Lift.LocatedWordStore
import Blanc.Composition.Uniswap.V4.Usdc.PackedLedger
import Blanc.Composition.Uniswap.V4.Usdc.V2BurnFrame

/-! # USDC V2.2 burn

The checked subtractions use the same amount for total supply and for
the caller's low 255 bits. The wrapper stops after the two logs. -/

namespace Blanc.V4.Usdc.Packed

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F x y : Frame.Run.Node} {amount d u : U256} {rest : List U256} {w : World}
    {codes : UsdcCodes} {fork : Fork}

/-- In addition to the accounting equation, burning never raises supply. -/
def Burn (F : Frame.Run.Node) (before after : World) : Prop :=
  ∃ mid total balance, LocatedWordStore F usdc 11 total before mid ∧
    Store F F.start.context.caller balance mid after ∧ total ≤ sload usdc before 11 ∧
    (11 ≠ v1BalanceSlot F.start.context.caller →
      balance + sload usdc before 11 = usdcToken.balance before F.start.context.caller + total)

theorem Burn.supply {after : World} (effect : Burn F w after) :
    Supply F F.start.context.caller w after := by
  obtain ⟨_, _, _, written, store, _, accounting⟩ := effect
  exact ⟨_, _, _, written.toWordStore, store, accounting⟩

private theorem burnStores {total bal : U256}
    (hs : SFunc.RunSpine cert x t_24b4_c54 (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = total :: bal :: u :: amount :: d :: rest)
    (hw : x.start.state.world = w)
    (loaded : bal.toNat = usdcToken.balance w F.start.context.caller)
    (decrease : total.toNat + amount.toNat = sload usdc w 11) :
    LocatedReturn F (fun r => Burn F w r.start.state.world) x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_24b4_c54 at hs
  step_spine_all
  refine LocatedReturn.storeAt hs hc hst hm hw (show (Bytes.toU256 [11]).toNat = 11 from rfl) ?_
  intro nx mid hs hc hst hm hw first site
  rw [asUsdc] at first
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run _ stack world _ hs hc
  obtain ⟨less, hst, hw⟩ := v22Arithmetic.sub got run stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_21cf_c54 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner paid got run ctx stack world pos hs hc
  obtain ⟨hst, second⟩ := write got run ctx asUsdc stack world pos
  have hm : paid.start.state.memory.ByteEq paid.start.state.memory := fun _ => rfl
  have hw : paid.start.state.world = paid.start.state.world := rfl
  unfold t_24c5_c54 at hs
  step_spine_all
  refine LocatedReturn.logTopics (topics := [_, _]) hs hc hst rfl hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine LocatedReturn.logThree hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ out _ world _ last same
  cases Option.some.inj (ended.symm.trans same)
  rw [world]
  refine ⟨mid, _, _, ⟨first, _, site⟩, second, by omega, ?_⟩
  intro _
  omega

theorem burnHandlerResult {g : SFunc}
    (asUsdc : F.start.context.recipient = usdc)
    (got : cert.prog[54]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = amount :: d :: rest)
    (hw : x.start.state.world = w) (loc : (⟨some F⟩ : SpineOrigin).At x) :
    Burn F w y.start.state.world := by
  have entry : cert.prog[54]? = some t_2296_c54 := rfl
  cases Option.some.inj (got.symm.trans entry)
  let Q := fun r : Frame.Run.Node => Burn F w r.start.state.world
  suffices h : LocatedReturn F Q x (some y) from h loc y rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_2296_c54 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_2320_c54 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_2388_c54 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ hs hc
  obtain ⟨⟨flag, hst⟩, hw⟩ := query load run stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_2392_c54 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_23e8_c54 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run ctx stack world _ hs hc
  obtain ⟨value, hst, hw, loaded⟩ :=
    read got run ((congrArg CallContext.recipient ctx).trans asUsdc) stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_23f3_c54 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_244e_c54 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_24a7_c54 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run _ stack world _ cont back
  rw [asUsdc] at stack
  obtain ⟨less, returned, kept⟩ := v22Arithmetic.sub got run stack world
  exact burnStores cont back asUsdc returned kept loaded less

theorem burnHandler {g : SFunc}
    (asUsdc : F.start.context.recipient = usdc)
    (got : cert.prog[54]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = amount :: d :: rest)
    (hw : x.start.state.world = w) (loc : (⟨some F⟩ : SpineOrigin).At x) :
    Supply F F.start.context.caller w y.start.state.world :=
  (burnHandlerResult asUsdc got hs hc hst hw loc).supply

theorem burnResult (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0x42966c68)
    (exit : exitWorld? F.exit = some w) :
    Burn F F.start.state.world w := by
  let mask := (List.range cert.prog.length).map fun i => [54, 83, 96, 99, 100].contains i
  refine RawBurnFrame.stop v22Routes ⟨(0x04, 0x89), (0x08, 0x4a), (0x22, 0x96), 54⟩
    (mask := mask) (P := Burn F F.start.state.world)
    frame runtime cert_check selector ?_ (by decide +kernel) (by decide +kernel)
    (burnHandlerResult (beq_iff_eq.mp frame.runsAs)) exit
  rfl

theorem burn (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0x42966c68)
    (exit : exitWorld? F.exit = some w) :
    Supply F F.start.context.caller F.start.state.world w :=
  (burnResult frame runtime selector exit).supply

end Blanc.V4.Usdc.Packed
