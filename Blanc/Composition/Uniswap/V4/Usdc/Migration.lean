import Blanc.Composition.Uniswap.V4.Usdc.V2AddressFrame
import Blanc.Composition.Uniswap.V4.Usdc.V2TransferBody
import Blanc.Composition.Uniswap.V4.Usdc.V1SupplyLedger

/-! # USDC initializeV2_1 with the raw balance reader

A nonzero balance held by the contract is transferred before it
blacklists itself and updates the version field. Either path preserves
coverage. The single-mapping classification separately covers allowances. -/

namespace Blanc.V4.Usdc.Migration

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline

variable {F x y : Frame.Run.Node} {target : Address} {amount d : U256}
    {rest : List U256} {w : World} {codes : UsdcCodes} {fork : Fork}

def Coverage (I : UsdcVersion) (F : Frame.Run.Node) (w : World) : Prop :=
  ∀ (_ : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)]),
    BalancesWithin (usdcTokenOf I) F.start.state.world (sload usdc F.start.state.world 11) →
    BalancesWithin (usdcTokenOf I) w (sload usdc w 11)

theorem Coverage.version {I : UsdcVersion} {post : World} {value : Nat}
    (prior : Coverage I F w) (written : WordStore usdc 18 value w post) : Coverage I F post :=
  fun apart covered => plainLedger written (by decide) (by decide) apart (prior apart covered)

open Blanc.Lift.Usdc.ImplV2_1

private theorem rawFinish (prior : Coverage .v21 F w)
    (hs : SFunc.RunSpine cert x t_1583_c54 (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = amount :: target.toU256 :: d :: rest)
    (hw : x.start.state.world = w) :
    LocatedReturn F (fun r => Coverage .v21 F r.start.state.world) x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_1583_c54 at hs
  step_spine_all
  refine cpsStep_contextWord (by decide) (word := fun cx => cx.recipient.toU256)
    step_address hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  rw [asUsdc] at hst
  step_to_hash
  refine LocatedReturn.hashPair hs hc hst hm hw
    (show _ = mapPre (addrWord usdc) 3 from readMapping x.start.state.memory usdc.toU256 3) ?_
  intro nx hs hc hst hm hw seen
  step_spine_all
  refine LocatedReturn.store hs hc hst hm hw (hashSlot_zero (mapPre (addrWord usdc) 3)).symm ?_
  intro nx mid hs hc hst hm hw first
  rw [asUsdc] at first
  have middle : Coverage .v21 F mid := fun apart covered =>
    mappingLedger first (frameHashSeen (beq_iff_eq.mpr asUsdc) seen) (by decide) (by decide)
      apart (prior apart covered)
  step_spine_all
  refine LocatedReturn.store hs hc hst hm hw (show (Bytes.toU256 [18]).toNat = 18 from rfl) ?_
  intro nx post hs hc hst hm hw last
  rw [asUsdc] at last
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ out _ world _ node same
  cases Option.some.inj (ended.symm.trans same)
  rw [world]
  exact middle.version last

theorem rawHandler {g : SFunc} (asUsdc : F.start.context.recipient = usdc)
    (got : cert.prog[54]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = target.toU256 :: d :: rest)
    (hw : x.start.state.world = F.start.state.world)
    (loc : (⟨some F⟩ : SpineOrigin).At x) :
    Coverage .v21 F y.start.state.world := by
  have entry : cert.prog[54]? = some t_1550_c54 := rfl
  cases Option.some.inj (got.symm.trans entry)
  let Q := fun r : Frame.Run.Node => Coverage .v21 F r.start.state.world
  suffices h : LocatedReturn F Q x (some y) from h loc y rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_1550_c54 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_1562_c54 at hs
  step_spine_all
  refine cpsStep_contextWord (by decide) (word := fun cx => cx.recipient.toU256)
    step_address hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  rw [asUsdc] at hst
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_1579_c54 at hs
    step_spine_all
    refine cpsStep_contextWord (by decide) (word := fun cx => cx.recipient.toU256)
      step_address hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    rw [asUsdc] at hst
    step_spine_all
    refine LocatedReturn.call hs hc hst hw ?_
    intro g inner paid got run ctx stack world pos cont back
    obtain ⟨returned, moved⟩ := RawTransfer.v21Effect got run ctx asUsdc stack world pos
    exact rawFinish (fun apart covered => moved.preserves apart covered) cont back asUsdc returned rfl
  · intro nx _ hs hc hst hm hw
    exact rawFinish (fun _ covered => covered) hs hc asUsdc hst hw

theorem v21 (frame : UsdcFrame codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (selector : word F.start.context.calldata = 0x2fc81e09)
    (exit : exitWorld? F.exit = some w) : Coverage .v21 F w := by
  let mask := (List.range cert.prog.length).map fun i => [6, 54, 73, 75, 76, 86, 91].contains i
  refine BoolFrame.addressOnly v21Routes ⟨(0x04, 0x52), (0x04, 0xe0), (0x15, 0x50), 54⟩
    (mask := mask) (P := Coverage .v21 F) frame runtime cert_check selector ?_
    (by decide +kernel) (by decide +kernel) (rawHandler (beq_iff_eq.mp frame.runsAs)) exit
  rfl

end Blanc.V4.Usdc.Migration
