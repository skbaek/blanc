import Blanc.Composition.Uniswap.V4.Usdc.V22PermitDigest

/-! # Both V2.2 permit formats enter the same signature check -/

namespace Blanc.V4.Usdc.Authorization.Permit22

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F x y : Frame.Run.Node} {m : Memory} {fork : Fork}
  {sig ptr ret u v w a b d : U256} {rest : List U256}

open Signature
open Blanc.Lift.UniswapV4.PositionManager.PermitWalk (step_timestamp)

variable {owner : U256}

private theorem deadline {flag : U256}
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .grant) (hs : SFunc.RunSpine cert x t_46c0_c8 (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = flag :: sig :: u :: v :: w :: owner :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m) (room : ptr.toNat ≤ 2 ^ 65) :
    LocatedReturn F (fun _ => Accepted F owner.toAddress) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_46c0_c8 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw ?_ ?_
  · intro nx _ run _ _ _ _
    exact (run.noRet_some_false noReturnTable rfl).elim
  intro nx _ run context stack mem _
  exact withDomain scope frame guard run context stack mem ok room

theorem permit {g : SFunc}
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .grant) (got : cert.prog[94]? = some g)
    (hs : SFunc.RunSpine cert x g (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = sig :: u :: v :: w :: owner :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m) (room : ptr.toNat ≤ 2 ^ 65) :
    LocatedReturn F (fun _ => Accepted F owner.toAddress) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  cases Option.some.inj (got.symm.trans (show cert.prog[94]? = some t_4692_c94 from rfl))
  unfold t_4692_c94 at hs
  step_spine_all
  refine cpsStep_branchTo hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    unfold t_46bb_c94 at hs
    generalize body : t_46c0_c8 = tail at hs
    step_spine_all
    refine cpsStep_contextWord (by decide) (word := fun cx => cx.block.timestamp)
      step_timestamp hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    step_spine_all
    subst tail
    exact deadline scope frame guard hs hc hst hm ok room
  intro nx f _ entry run context stack mem _
  cases Option.some.inj (entry.symm.trans (show cert.prog[8]? = some t_46c0_c8 from rfl))
  exact deadline scope frame guard run context stack mem ok room

theorem packed {g : SFunc}
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .grant) (got : cert.prog[88]? = some g)
    (hs : SFunc.RunSpine cert x g (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = a :: b :: d :: u :: v :: w :: owner :: rest)
    (hm : x.start.state.memory.ByteEq m) (base : m.wordAt 64 = 128) :
    LocatedReturn F (fun _ => Accepted F owner.toAddress) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  cases Option.some.inj (got.symm.trans (show cert.prog[88]? = some t_4be7_c88 from rfl))
  unfold t_4be7_c88 at hs
  step_spine_all
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, base,
    show Bytes.toU256 [32] = 32 from rfl] at hst hm
  rw [Memory.wordAt_write_disjoint _ 64 _ _ (.inr (by decide)),
    Memory.wordAt_write_disjoint _ 64 _ _ (.inr (by decide)),
    Memory.wordAt_write_disjoint _ 64 _ _ (.inr (by decide)), base] at hst hm
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro f inner n entry run context stack mem _ loc _ _
  have verified := permit (ptr := 225) scope frame guard entry run context stack mem
    ⟨by decide, by decide, by
      rw [Memory.wordAt_write_disjoint _ _ _ _ (.inl (by rw [U256.length_toBytes]; decide)),
        Memory.wordAt_write_self]
      decide +kernel, by rw [Memory.wordAt_write_self]; rfl⟩ (by decide) loc n rfl
  exact fun _ _ _ => verified

theorem fixed {g : SFunc}
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .grant) (got : cert.prog[24]? = some g)
    (hs : SFunc.RunSpine cert x g (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = a :: b :: d :: u :: v :: w :: owner :: rest)
    (hm : x.start.state.memory.ByteEq m) (base : m.wordAt 64 = 128) :
    LocatedReturn F (fun _ => Accepted F owner.toAddress) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  cases Option.some.inj (got.symm.trans (show cert.prog[24]? = some t_36a2_c24 from rfl))
  unfold t_36a2_c24 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw ?_ ?_
  · intro nx _ run _ _ _ _
    exact (run.noRet_some_false noReturnTable rfl).elim
  intro nx _ hs hc hst hm hw
  unfold t_372c_c24 at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro f inner n entry run context stack mem _ loc _ _
  have verified := packed scope frame guard entry run context stack mem base loc n rfl
  exact fun _ _ _ => verified

theorem dynamic {g : SFunc}
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .grant) (got : cert.prog[41]? = some g)
    (hs : SFunc.RunSpine cert x g (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = sig :: u :: v :: w :: owner :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m) (room : ptr.toNat ≤ 2 ^ 65) :
    LocatedReturn F (fun _ => Accepted F owner.toAddress) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  cases Option.some.inj (got.symm.trans (show cert.prog[41]? = some t_2e53_c41 from rfl))
  unfold t_2e53_c41 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw ?_ ?_
  · intro nx _ run _ _ _ _
    exact (run.noRet_some_false noReturnTable rfl).elim
  intro nx _ hs hc hst hm hw
  unfold t_2edd_c41 at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro f inner n entry run context stack mem _ loc _ _
  have verified := permit scope frame guard entry run context stack mem ok room loc n rfl
  exact fun _ _ _ => verified

end Blanc.V4.Usdc.Authorization.Permit22
