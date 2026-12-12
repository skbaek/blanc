import Blanc.Composition.Uniswap.V4.Usdc.V2ReplayLedger

/-! # The signer is the source of a signed V2.2 payment

Both signed transfer routes resume at the same nonce update. The replay
helper consumes copies of the nonce and owner, leaving the original owner,
recipient and amount intact for the ordinary transfer.
-/

namespace Blanc.V4.Usdc.Authorization

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F x y : Frame.Run.Node} {sig nonce stop start value target owner : U256}
    {rest : List U256}

theorem signedTransfer (hs : SFunc.RunSpine cert x t_467d_c90 (some y))
    (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = sig :: nonce :: stop :: start :: value :: target :: owner :: rest)
    (loc : (⟨some F⟩ : SpineOrigin).At x) :
    ∃ marked, Marked F x.start.state.world marked ∧
      Packed.Transfer F marked y.start.state.world owner.toAddress target.toAddress value.toNat := by
  let Q := fun r : Frame.Run.Node => ∃ marked, Marked F x.start.state.world marked ∧
    Packed.Transfer F marked r.start.state.world owner.toAddress target.toAddress value.toNat
  suffices h : LocatedReturn F Q x (some y) from h loc y rfl
  have hc := spine_context F.run x ((loc F rfl).subset (spine_self_mem x))
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_467d_c90 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run ctx stack world atInner hs hc
  have entry : cert.prog[113]? = some Blanc.Lift.Usdc.ImplV2.t_4e5e_c85 := rfl
  cases Option.some.inj (got.symm.trans entry)
  obtain ⟨hst, marked⟩ := replayMarkStack run ctx asUsdc stack atInner
  rw [world] at marked
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  have hw : resumed.start.state.world = resumed.start.state.world := rfl
  change resumed.start.state.stack = sig :: nonce :: stop :: start :: value :: target :: owner :: rest at hst
  unfold t_4687_c90 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run ctx stack world atInner hs hc
  obtain ⟨hst, moved⟩ := Packed.transferWords got run ctx asUsdc stack world atInner
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  have hw : resumed.start.state.world = resumed.start.state.world := rfl
  change resumed.start.state.stack = sig :: nonce :: stop :: start :: value :: target :: owner :: rest at hst
  unfold t_373b_c90 at hs
  step_spine_all
  intro _ last eq
  cases Option.some.inj eq
  unfold Q
  rw [hs.ret_tail.2, hw]
  exact ⟨_, marked, moved⟩

end Blanc.V4.Usdc.Authorization
