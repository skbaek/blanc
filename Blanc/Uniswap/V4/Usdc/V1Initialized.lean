import Blanc.Uniswap.V4.Usdc.V1Admin
import Blanc.Uniswap.V4.Usdc.V1WriteWalk

/-! # A second V1 initialization cannot reach a store

The ABI decoder does not change slot 8. The initializer tests the byte immediately
above the master minter in that slot before any of the three string assignments.
-/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline V1Walk

private def InitSeen (F x : Frame.Run.Node) : Prop :=
  (⟨some F⟩ : SpineOrigin).At x ∧ sload usdc x.start.state.world 8 / 2 ^ 160 % 2 ^ 8 ≠ 0

private theorem initStep {F : Frame.Run.Node} (localOps : SpineAll (fun n =>
    localStorageOp n.start.getOp = true) F) (x y : Frame.Run.Node) (hx : InitSeen F x)
    (next : x.parentNext = some y) (free : ¬ IsSStoreNode x) : InitSeen F y := by
  have op : localStorageOp x.start.getOp = true :=
    localOps x ((hx.1 F rfl).subset (spine_self_mem x))
  have eq : sload usdc y.start.state.world 8 = sload usdc x.start.state.world 8 :=
    congrArg U256.toNat (storage_of_local_next op next (fun st => (free st).elim))
  exact ⟨hx.1.next next, by rw [eq]; exact hx.2⟩

private theorem initializedByte {v : U256} (flag : v.toNat / 2 ^ 160 % 2 ^ 8 ≠ 0) :
    (((U256.and 255 (v / Nat.toU256 (2 ^ 160))).eqCheck 0).eqCheck 0).eqCheck 0 = 0 := by
  apply U256.eqCheck_eq_zero_iff.mpr
  apply U256.eqCheck_ne_zero_iff.mpr
  apply U256.eqCheck_eq_zero_iff.mpr
  intro zero
  have h := congrArg U256.toNat zero
  rw [U256.toNat_and, Nat.and_comm, show (255 : U256).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, U256.toNat_div (by decide)] at h
  exact flag h

private theorem initBody (x : Frame.Run.Node) (e : Option Frame.Run.Node)
    (hs : SFunc.RunPrefix cert x t_16b0_c16 e) (recipient : x.start.context.recipient = usdc)
    (flag : sload usdc x.start.state.world 8 / 2 ^ 160 % 2 ^ 8 ≠ 0) :
    StoresToReturn (fun _ => False) x e := by
  rw [← recipient] at flag
  have hc : x.start.context = x.start.context := rfl
  have hst : x.start.state.stack = x.start.state.stack := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  dsimp only [t_16b0_c16] at hs
  cases e
  all_goals
    step_spine_all
    refine cpsPre_exp hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    repeat step_spine_input
    refine cpsPre_branch hs hc hst hm hw ?_ ?_
    · intro y _ sub _ _ _ _
      exact StoresToReturn.quiet noEntries_checked sub rfl
    · intro y nz _ _ _ _ _
      exact (nz (initializedByte (v := (x.start.state.world.state.get x.start.context.recipient).storage.get
        (Nat.toU256 8)) flag)).elim

/-- Once initialized, every invocation of initialize is store-free, even if cut short. -/
theorem v1Initialized_quiet {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (formed : UsdcFrameWellFormed F.start.state.world)
    (sel : v1SelectorWord F.start.context.calldata = 0x3357162b) :
    SpineSStoreP F (fun _ => False) := by
  have advance := initStep (F := F) (v1Local (frame.code.trans runtime) frame.entered)
  suffices body : LocatedStores ⟨some F⟩ (fun _ => False) F none by
    apply StoresToReturn.done (body ?_)
    intro root eq
    cases Option.some.inj eq
    exact List.suffix_rfl
  refine v1DispatchTo (R := LocatedStores ⟨some F⟩ (fun _ => False)) frame runtime sel
    (index := 60) (by decide +kernel) (show cert.prog[60]? = some t_0404_c60 from rfl)
    (fun _ run _ => StoresToReturn.halt run) ?_
  intro x hs _ _ hw atX
  have start : InitSeen F x := ⟨atX, by rw [hw]; exact formed.1⟩
  refine StoresToReturn.suffixInv start advance noEntries_checked 65 hs rfl ?_
  intro mid seen run
  refine StoresToReturn.suffixInv seen advance noEntries_checked 70 run rfl ?_
  intro mid seen run
  refine StoresToReturn.suffixInv seen advance noEntries_checked 67 run rfl ?_
  intro mid seen run
  refine StoresToReturn.suffixInv seen advance noEntries_checked 60 run rfl ?_
  intro y loc run
  refine StoresToReturn.callNextEdge loc.1 (show cert.prog[16]? = some t_16b0_c16 from rfl) run ?_
    (fun _ _ sub => StoresToReturn.quiet noEntries_checked sub rfl)
  intro z e next atZ sub
  have flag := advance y z loc next (by
    intro st
    have bad := run.headOp_eq.symm.trans st.1
    cases bad)
  refine initBody z e sub ?_ flag.2
  rw [spine_context F.run z ((atZ F rfl).subset (spine_self_mem z))]
  exact beq_iff_eq.mp frame.runsAs

end Blanc.V4.Usdc
