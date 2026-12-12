import Blanc.Composition.Uniswap.V4.Usdc.V22DomainName

/-! # V2.2 payment validity and replay checks preserve the signed arguments -/

namespace Blanc.V4.Usdc.Authorization.SignedPay22

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl
open Signature Permit22

variable {F x y : Frame.Run.Node} {fork : Fork} {m : Memory}
  {sig ptr raw nonce expiry start value recipient ret : U256} {rest : List U256}

variable {a b d e : U256}

open Blanc.Lift.UniswapV4.PositionManager.PermitWalk (step_timestamp)

private theorem unused {g : SFunc} (got : cert.prog[110]? = some g)
    (hs : SFunc.RunSpine cert x g (some y)) (hst : x.start.state.stack = a :: b :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m) :
    AtReturn (fun z => z.start.state.stack = rest ∧ Saved sig ptr z.start.state.memory) x (some y) := by
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  cases Option.some.inj (got.symm.trans (show cert.prog[110]? = some t_524e_c110 from rfl))
  unfold t_524e_c110 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw ?_ ?_
  · intro _ _ run _ _ _ _
    exact (run.noRet_some_false noReturnTable rfl).elim
  intro z _ hs hc hst hm hw
  unfold t_52d8_c110 at hs
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro n ended _ stack mem _ node eq
  cases Option.some.inj (ended.symm.trans eq)
  refine ⟨stack, Saved.of_eq ?_ mem⟩
  iterate 4 refine Saved.scratch ?_ _ (by decide)
  exact ok

theorem window {g : SFunc} (got : cert.prog[112]? = some g)
    (hs : SFunc.RunSpine cert x g (some y))
    (hst : x.start.state.stack = a :: b :: d :: e :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m) :
    LocatedReturn F (fun z => z.start.state.stack = rest ∧ Saved sig ptr z.start.state.memory)
      x (some y) := by
  cases Option.some.inj (got.symm.trans (show cert.prog[112]? = some t_4dc8_c112 from rfl))
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_4dc8_c112 at hs
  step_spine_all
  refine cpsStep_contextWord (by decide) (word := fun cx => cx.block.timestamp)
    step_timestamp hs hc hst hm hw ?_
  intro n hs hc hst hm hw
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw ?_ ?_
  · intro _ _ run _ _ _ _
    exact (run.noRet_some_false noReturnTable rfl).elim
  intro z _ hs hc hst hm hw
  unfold t_4e20_c112 at hs
  step_spine_all
  refine cpsStep_contextWord (by decide) (word := fun cx => cx.block.timestamp)
    step_timestamp hs hc hst hm hw ?_
  intro n hs hc hst hm hw
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw ?_ ?_
  · intro _ _ run _ _ _ _
    exact (run.noRet_some_false noReturnTable rfl).elim
  intro z _ hs hc hst hm hw
  unfold t_4e78_c112 at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro g inner resumed got run _ stack mem _ _ hs hc
  obtain ⟨hst, kept⟩ := unused got run stack mem ok resumed rfl
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  have hw : resumed.start.state.world = resumed.start.state.world := rfl
  unfold t_4e82_c112 at hs
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro n ended _ stack mem _ _ node eq
  cases Option.some.inj (ended.symm.trans eq)
  exact ⟨stack, kept.of_eq mem⟩

end Blanc.V4.Usdc.Authorization.SignedPay22
