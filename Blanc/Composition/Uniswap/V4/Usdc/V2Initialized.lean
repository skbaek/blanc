import Blanc.Composition.Uniswap.V4.Usdc.SlotEight
import Blanc.Composition.Uniswap.V4.Usdc.V2Roles

/-! # An initialized V2-family frame cannot repeat first initialization

The ABI decoder performs no writes. Its successful path reaches the same
one-byte test of slot 8 in all three binaries. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline

variable {c : Cert} {F x : Frame.Run.Node} {fork : Fork} {codes : UsdcCodes}

private def firstGuard (ds : Bytes) (hd : ds.length ≤ 32) (fail pass : SFunc) : SFunc :=
  .dest (.next (.push [8] (by decide)) (.next (.plain .sload)
    (.next (.push (1 :: List.replicate 20 0) (by decide)) (.next (.plain (.swap 0))
      (.next (.plain .div) (.next (.push [0xff] (by decide)) (.next (.plain .and)
        (.next (.plain .iszero) (.next (.push ds hd) (.branch fail pass))))))))))

private theorem guardFails {ds : Bytes} {hd : ds.length ≤ 32} {fail pass : SFunc}
    {e : Option Frame.Run.Node} {mask : List Bool}
    (checked : entriesNoSStore c.prog mask = true) (quiet : fail.noSStore mask = true)
    (hs : SFunc.RunPrefix c x (firstGuard ds hd fail pass) e)
    (recipient : x.start.context.recipient = usdc)
    (flag : sload usdc x.start.state.world 8 / 2 ^ 160 % 2 ^ 8 ≠ 0) :
    StoresToReturn (fun _ => False) x e := by
  rw [← recipient] at flag
  have hc : x.start.context = x.start.context := rfl
  have hst : x.start.state.stack = x.start.state.stack := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold firstGuard at hs
  cases e
  all_goals
    step_spine_all
    refine cpsPre_branch hs hc hst hm hw ?_ ?_
    · intro y _ run _ _ _ _
      exact StoresToReturn.quiet checked run quiet
    · intro y nz _ _ _ _ _
      exact (nz (initFlag_zeroTest (v := (x.start.state.world.state.get x.start.context.recipient).storage.get
        (Nat.toU256 8)) flag)).elim

private theorem initialized {v : UsdcVersion} {code : ByteArray} {wrapper part1 part2 part3 part4 fail pass : SFunc}
    {j : Nat} {ds : Bytes} {hd : ds.length ≤ 32}
    (routes : Routes v c) (frame : UsdcRuns codes v fork F)
    (runtime : codes.code v = code) (certified : Cert.check code c = true)
    (flag : sload usdc F.start.state.world 8 / 2 ^ 160 % 2 ^ 8 ≠ 0)
    (selector : word F.start.context.calldata = 0x3357162b)
    (lookup : c.prog[routes.search.index 0x3357162b]? = some wrapper)
    (found : c.prog[j]? = some (firstGuard ds hd fail pass)) (mask : List Bool)
    (localCheck : entriesOpsOk localStorageOp c.prog mask = true)
    (localTarget : mask.getD (routes.search.index 0x3357162b) false = true)
    (clear : entriesNoSStore c.prog (List.replicate c.prog.length false) = true)
    (decode0 : wrapper.storeSuffix (List.replicate c.prog.length false) 59 = some part1)
    (decode1 : part1.storeSuffix (List.replicate c.prog.length false) 64 = some part2)
    (decode2 : part2.storeSuffix (List.replicate c.prog.length false) 96 = some part3)
    (decode3 : part3.storeSuffix (List.replicate c.prog.length false) 32 = some part4)
    (decode4 : part4.storeSuffix (List.replicate c.prog.length false) 85 =
      some (.callNext j (.dest (.last .stop))))
    (quiet : fail.noSStore (List.replicate c.prog.length false) = true) :
    LocalOps F none ∧ SpineSStoreP F (fun _ => False) := by
  have ops := routes.search.localOps (sels := [0x3357162b]) certified
    (frame.code.trans runtime) frame.entered localCheck
    (by simp only [List.all_cons, List.all_nil, Bool.and_true]; exact localTarget)
    (List.mem_singleton.mpr selector)
  refine ⟨ops, ?_⟩
  have advance := initStep (F := F) ops
  suffices body : LocatedStores ⟨some F⟩ (fun _ => False) F none by
    apply StoresToReturn.done (body ?_)
    intro root eq
    cases Option.some.inj eq
    exact List.suffix_rfl
  refine routes.enter frame runtime certified selector lookup (fun _ h _ => StoresToReturn.halt h) ?_
  intro x hs _ _ _ hw atX
  have start : InitSeen F x := ⟨atX, by rw [hw]; exact flag⟩
  refine StoresToReturn.suffixInv start advance clear 59 hs decode0 ?_
  intro mid start hs
  refine StoresToReturn.suffixInv start advance clear 64 hs decode1 ?_
  intro mid start hs
  refine StoresToReturn.suffixInv start advance clear 96 hs decode2 ?_
  intro mid start hs
  refine StoresToReturn.suffixInv start advance clear 32 hs decode3 ?_
  intro mid start hs
  refine StoresToReturn.suffixInv start advance clear 85 hs decode4 ?_
  intro y loc run
  refine StoresToReturn.callNextEdge loc.1 found run ?_
    (fun _ _ sub => StoresToReturn.quiet clear sub rfl)
  intro z e next atZ sub
  have flag := advance y z loc next (by
    intro st
    have bad := run.headOp_eq.symm.trans st.1
    cases bad)
  refine guardFails clear quiet sub ?_ flag.2
  rw [spine_context F.run z ((atZ F rfl).subset (spine_self_mem z))]
  exact beq_iff_eq.mp frame.runsAs

open Blanc.Lift.Usdc.ImplV2 in
theorem v2Initialized (frame : UsdcRuns codes .v2 fork F)
    (runtime : codes.v2 = Blanc.Lift.Usdc.ImplV2.code)
    (formed : UsdcFrameWellFormed F.start.state.world)
    (selector : word F.start.context.calldata = 0x3357162b) :
    LocalOps F none ∧ SpineSStoreP F (fun _ => False) :=
  initialized (wrapper := t_0541_c139) (j := 51) (ds := [0x17, 0xf2]) (hd := by decide)
    (fail := t_17a2_c51) (pass := t_17f2_c51)
    (part1 := t_05a7_c139) (part2 := t_05fa_c139)
    (part3 := t_0681_c139) (part4 := t_06b5_c139)
    v2Routes frame runtime cert_check formed.1 selector rfl rfl
    ((List.range cert.prog.length).map fun i =>
      [8, 51, 64, 65, 80, 82, 90, 139].contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl rfl

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21Initialized (frame : UsdcRuns codes .v21 fork F)
    (runtime : codes.v21 = Blanc.Lift.Usdc.ImplV2_1.code)
    (formed : UsdcFrameWellFormed F.start.state.world)
    (selector : word F.start.context.calldata = 0x3357162b) :
    LocalOps F none ∧ SpineSStoreP F (fun _ => False) :=
  initialized (wrapper := t_0556_c136) (j := 52) (ds := [0x17, 0x68]) (hd := by decide)
    (fail := t_1718_c52) (pass := t_1768_c52)
    (part1 := t_05bc_c136) (part2 := t_060f_c136)
    (part3 := t_0696_c136) (part4 := t_06ca_c136)
    v21Routes frame runtime cert_check formed.1 selector rfl rfl
    ((List.range cert.prog.length).map fun i =>
      [9, 52, 66, 68, 78, 81, 88, 136].contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl rfl

open Blanc.Lift.Usdc.Impl in
theorem v22Initialized_of_flag (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (flag : sload usdc F.start.state.world 8 / 2 ^ 160 % 2 ^ 8 ≠ 0)
    (selector : word F.start.context.calldata = 0x3357162b) :
    LocalOps F none ∧ SpineSStoreP F (fun _ => False) :=
  initialized (wrapper := t_058d_c168) (j := 61) (ds := [0x1a, 0x55]) (hd := by decide)
    (fail := t_1a05_c61) (pass := t_1a55_c61)
    (part1 := t_05f3_c168) (part2 := t_0646_c168)
    (part3 := t_06cd_c168) (part4 := t_0701_c168)
    v22Routes frame runtime cert_check flag selector rfl rfl
    ((List.range cert.prog.length).map fun i =>
      [14, 61, 82, 85, 103, 108, 116, 168].contains i)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl rfl rfl rfl rfl rfl

theorem v22Initialized (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (formed : UsdcFrameWellFormed F.start.state.world)
    (selector : word F.start.context.calldata = 0x3357162b) :
    LocalOps F none ∧ SpineSStoreP F (fun _ => False) :=
  v22Initialized_of_flag frame runtime formed.1 selector

end Blanc.V4.Usdc
