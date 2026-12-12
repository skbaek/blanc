import Blanc.Uniswap.V4.Usdc.PackedLedger
import Blanc.Uniswap.V4.Usdc.V2MintFrame

/-! # USDC V2.2 mint

The amount credited to supply is added to the recipient's packed balance.
The separate minter quota write uses the same code as V2 and V2.1. -/

namespace Blanc.V4.Usdc.Packed

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F x y : Frame.Run.Node} {amount d u : U256} {rest : List U256} {w : World}
    {codes : UsdcCodes} {fork : Fork}

variable {target : Address} {v p quota : U256}

def Mint (F : Frame.Run.Node) (w : World) : Prop :=
  ∃ target post, Supply F target F.start.state.world post ∧
    V1QuotaEffect F F.start.context.caller post w

private theorem mintStores {total : U256}
    (hs : SFunc.RunSpine cert x t_21b5_c53 (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = total :: quota :: u :: v :: p :: amount :: target.toU256 ::
      d :: rest)
    (hw : x.start.state.world = F.start.state.world)
    (increase : total.toNat = sload usdc F.start.state.world 11 + amount.toNat) :
    LocatedReturn F (fun r => (∃ b, r.start.state.stack = b :: rest) ∧
      Mint F r.start.state.world) x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_21b5_c53 at hs
  step_spine_all
  refine LocatedReturn.store hs hc hst hm hw (show (Bytes.toU256 [11]).toNat = 11 from rfl) ?_
  intro nx mid hs hc hst hm hw first
  rw [asUsdc] at first
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run ctx stack world _ hs hc
  obtain ⟨value, hst, hw, loaded⟩ :=
    read got run ((congrArg CallContext.recipient ctx).trans asUsdc) stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_21c9_c53 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run _ stack world _ hs hc
  obtain ⟨more, hst, hw⟩ := v22Arithmetic.add got run stack world
  rw [loaded] at more
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_21cf_c53 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner paid got run ctx stack world loc hs hc
  obtain ⟨hst, second⟩ := write got run ctx asUsdc stack world loc
  have hm : paid.start.state.memory.ByteEq paid.start.state.memory := fun _ => rfl
  have hw : paid.start.state.world = paid.start.state.world := rfl
  unfold t_21d4_c53 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run _ stack world _ cont back
  obtain ⟨_, returned, kept⟩ := v22Arithmetic.sub got run stack world
  intro loc last eq
  obtain ⟨out, updated⟩ := RawMint.quotaStore cont back asUsdc returned kept loc last eq
  refine ⟨out, target, _, ⟨mid, _, _, first, second, ?_⟩, updated⟩
  intro diff
  have same : usdcWord mid target = usdcWord F.start.state.world target :=
    first.other _ (Nat.mod_lt _ (by decide)) (Ne.symm diff)
  have before : usdcToken.balance mid target = usdcToken.balance F.start.state.world target :=
    congrArg (· % 2 ^ 255) same
  rw [before] at more
  omega

theorem mintHandler (asUsdc : F.start.context.recipient = usdc) :
    BoolFrame.TwoEffect cert 53 F (Mint F) := by
  intro x y f a amount d rest got hs hc hst hw loc
  have entry : cert.prog[53]? = some t_1ec5_c53 := rfl
  cases Option.some.inj (got.symm.trans entry)
  let Q := fun r : Frame.Run.Node => (∃ flag, r.start.state.stack = flag :: rest) ∧ Mint F r.start.state.world
  suffices h : LocatedReturn F Q x (some y) from h loc y rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_1ec5_c53 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_1f52_c53 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_1fba_c53 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ hs hc
  obtain ⟨⟨flag, hst⟩, hw⟩ := query load run stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_1fc4_c53 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_201a_c53 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ hs hc
  obtain ⟨⟨flag, hst⟩, hw⟩ := query load run stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_2024_c53 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_207a_c53 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_20e6_c53 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_213f_c53 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_21a8_c53 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ cont back
  rw [asUsdc] at stack
  obtain ⟨more, returned, kept⟩ := v22Arithmetic.add load run stack world
  exact mintStores cont back asUsdc returned kept more

theorem mint (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0x40c10f19)
    (exit : exitWorld? F.exit = some w) : Mint F w := by
  let mask := (List.range cert.prog.length).map fun i => [7, 53, 83, 96, 98, 99, 100].contains i
  refine BoolFrame.two v22Routes ⟨(0x04, 0x28), (0x08, 0x11), (0x1e, 0xc5), 53⟩
    (mask := mask) frame runtime cert_check selector ?_ (by decide +kernel) (by decide +kernel)
    (mintHandler (beq_iff_eq.mp frame.runsAs)) exit
  rfl

theorem Mint.ledger (effect : Mint F w)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin usdcToken F.start.state.world (sload usdc F.start.state.world 11)) :
    BalancesWithin usdcToken w (sload usdc w 11) := by
  obtain ⟨_, _, writes, quota⟩ := effect
  exact quota.ledger (I := .v22) apart (writes.ledger apart covered)

theorem Mint.allowance {owner spender : Address} (effect : Mint F w)
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)]) :
    usdcBook.allowance w owner spender = usdcBook.allowance F.start.state.world owner spender := by
  obtain ⟨_, _, writes, quota⟩ := effect
  exact (quota.allowance apart).trans (writes.allowance apart)

end Blanc.V4.Usdc.Packed
