import Blanc.Lift.SpineArguments
import Blanc.Composition.Uniswap.V4.Usdc.PackedLedger

/-! # The ordered low-bit transfer in USDC V2.2

Entry 93 calls the balance reader twice for the source. The credit
uses the balance read from the world returned by the first setter. -/

namespace Blanc.V4.Usdc.Packed

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F x y : Frame.Run.Node} {amount : U256}
  {rest : List U256} {w : World}

section Words

variable {source target : U256}

private theorem logged
    (hs : SFunc.RunSpine cert x t_40f9_c93 (some y))
    (hst : x.start.state.stack = amount :: target :: source :: rest) :
    y.start.state.stack = rest.tail ∧ y.start.state.world = x.start.state.world := by
  let Q := fun r : Frame.Run.Node => r.start.state.stack = rest.tail ∧ r.start.state.world = x.start.state.world
  let origin := x
  suffices h : LocatedReturn origin Q x (some y) from h (fun _ he => by cases Option.some.inj he; exact List.suffix_rfl) y rfl
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_40f9_c93 at hs
  step_spine_all
  refine LocatedReturn.logThree hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  intro _ last same
  cases Option.some.inj same
  obtain ⟨out, world⟩ := hs.ret_tail
  rw [hst] at out
  exact ⟨out, world.trans hw⟩

private theorem credit {before : World} {debit : Nat}
    (first : TaggedStore F source.toAddress debit before w 0x40e8)
    (less : debit + amount.toNat = usdcToken.balance before source.toAddress)
    (hs : SFunc.RunSpine cert x t_40e8_c93 (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = amount :: target :: source :: rest)
    (hw : x.start.state.world = w) :
    LocatedReturn F (fun r => r.start.state.stack = rest.tail ∧
      Transfer F before r.start.state.world source.toAddress target.toAddress amount.toNat) x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_40e8_c93 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run ctx stack world _ hs hc
  obtain ⟨value, hst, hw, loaded⟩ :=
    readWord got run ((congrArg CallContext.recipient ctx).trans asUsdc) stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_21c9_c93 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run _ stack world _ hs hc
  obtain ⟨more, hst, hw⟩ := v22Arithmetic.add got run stack world
  rw [loaded] at more
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_21cf_c93_1 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run ctx stack world loc cont _
  obtain ⟨stk, second⟩ := writeWord got run ctx asUsdc stack world loc
  obtain ⟨out, post⟩ := logged cont stk
  intro _ last eq
  cases Option.some.inj eq
  rw [post]
  exact ⟨out, w, _, _, first, second, less, more⟩

private theorem debit
    (hs : SFunc.RunSpine cert x t_40d1_c93 (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = amount :: target :: source :: rest)
    (hw : x.start.state.world = w) :
    LocatedReturn F (fun r => r.start.state.stack = rest.tail ∧
      Transfer F w r.start.state.world source.toAddress target.toAddress amount.toNat) x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_40d1_c93 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run ctx stack world _ hs hc
  obtain ⟨value, hst, hw, loaded⟩ :=
    readWord got run ((congrArg CallContext.recipient ctx).trans asUsdc) stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_40e2_c93 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run _ stack world _ hs hc
  obtain ⟨less, hst, hw⟩ := v22Arithmetic.sub got run stack world
  rw [loaded] at less
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_21cf_c93 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run ctx stack world loc cont back
  obtain ⟨stk, first⟩ := writeWord got run ctx asUsdc stack world loc
  exact credit first less cont back asUsdc stk rfl

theorem transferWords {f : SFunc}
    (found : cert.prog[93]? = some f) (hs : SFunc.RunSpine cert x f (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = amount :: target :: source :: rest)
    (hw : x.start.state.world = w) (loc : (⟨some F⟩ : SpineOrigin).At x) :
    y.start.state.stack = rest.tail ∧ Transfer F w y.start.state.world source.toAddress target.toAddress amount.toNat := by
  have entry : cert.prog[93]? = some t_3f98_c93 := rfl
  cases Option.some.inj (found.symm.trans entry)
  let Q := fun r : Frame.Run.Node => r.start.state.stack = rest.tail ∧
    Transfer F w r.start.state.world source.toAddress target.toAddress amount.toNat
  suffices h : LocatedReturn F Q x (some y) from h loc y rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_3f98_c93 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_4004_c93 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_4070_c93 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run ctx stack world _ hs hc
  obtain ⟨value, hst, hw, _⟩ :=
    readWord got run ((congrArg CallContext.recipient ctx).trans asUsdc) stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_4079_c93 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  exact debit hs hc asUsdc hst hw

end Words

variable {source target : Address} {d : U256}

theorem transfer {f : SFunc}
    (found : cert.prog[93]? = some f) (hs : SFunc.RunSpine cert x f (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = amount :: target.toU256 :: source.toU256 :: d :: rest)
    (hw : x.start.state.world = w) (loc : (⟨some F⟩ : SpineOrigin).At x) :
    y.start.state.stack = rest ∧ Transfer F w y.start.state.world source target amount.toNat := by
  have result := transferWords (source := source.toU256) (target := target.toU256)
    (rest := d :: rest) found hs hc asUsdc hst hw loc
  rw [toAddress_toU256, toAddress_toU256] at result
  exact result

end Blanc.V4.Usdc.Packed
