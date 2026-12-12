import Blanc.Lift.DispatchKeys
import Blanc.Composition.Uniswap.V4.Usdc.SlotEight
import Blanc.Composition.Uniswap.V4.Usdc.V2Dispatch

/-! # Version 3 blocks both string writers

The two ABI decoders touch no storage. The name writer needs a zero
version, and the symbol writer needs version two. This argument does not
inspect the current contents or lengths of either string.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F x : Frame.Run.Node} {e : Option Frame.Run.Node} {fork : Fork} {codes : UsdcCodes}

private abbrev mask := List.replicate cert.prog.length false

private theorem clear : entriesNoSStore cert.prog mask = true := by decide +kernel

private theorem versionByte {v : U256} (version : v.toNat % 2 ^ 8 = 3) :
    U256.and 255 v = 3 := by
  apply U256.toNat_inj
  rw [U256.toNat_and, Nat.and_comm, show (255 : U256).toNat = 2 ^ 8 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]
  exact version

private theorem symbolClosed (who : x.start.context.recipient = usdc)
    (init : UsdcInitialized x.start.state.world) (hs : SFunc.RunPrefix cert x t_2538_c55 e) :
    StoresToReturn (fun _ => False) x e := by
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  have hst : x.start.state.stack = x.start.state.stack := rfl
  have version := versionByte (v := (x.start.state.world.state.get usdc).storage.get 18) init.2
  unfold t_2538_c55 at hs
  cases e
  all_goals
    step_spine_all
    refine cpsPre_branch hs hc hst hm hw (fun _ _ run _ _ _ _ => StoresToReturn.quiet clear run rfl) ?_
    intro _ nz _ _ _ _ _
    rw [who] at nz
    apply False.elim
    apply nz
    change U256.eqCheck 2 (U256.and 255 ((x.start.state.world.state.get usdc).storage.get 18)) = 0
    rw [version]
    decide

private theorem nameClosed (who : x.start.context.recipient = usdc)
    (init : UsdcInitialized x.start.state.world) (hs : SFunc.RunPrefix cert x t_3744_c25 e) :
    StoresToReturn (fun _ => False) x e := by
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  have hst : x.start.state.stack = x.start.state.stack := rfl
  have version := versionByte (v := (x.start.state.world.state.get usdc).storage.get 18) init.2
  unfold t_3744_c25 at hs
  cases e
  all_goals
    step_spine_all
    refine cpsPre_branchTo hs hc hst hm hw ?_ ?_
    · intro _ _ hs hc hst hm hw
      unfold t_3769_c25 t_3771_c5 at hs
      step_spine_all
      refine cpsPre_branch hs hc hst hm hw (fun _ _ run _ _ _ _ => StoresToReturn.quiet clear run rfl) ?_
      intro _ nz _ _ _ _ _
      rw [who] at nz
      apply False.elim
      apply nz
      change U256.eqCheck (U256.and 255 ((x.start.state.world.state.get usdc).storage.get 18)) 0 = 0
      rw [version]
      decide
    · intro _ _ nz _ _ _ _ _ _
      rw [who] at nz
      exact (nz (initFlag_zeroTest (v := (x.start.state.world.state.get usdc).storage.get 8) init.1)).elim

private def Seen (F x : Frame.Run.Node) : Prop :=
  (⟨some F⟩ : SpineOrigin).At x ∧ UsdcInitialized x.start.state.world

private theorem keep (ops : LocalOps F none) (x y : Frame.Run.Node)
    (hx : Seen F x) (next : x.parentNext = some y) (free : ¬ IsSStoreNode x) : Seen F y := by
  have flag := initStep ops x y ⟨hx.1, hx.2.1⟩ next free
  have op := ops x ((hx.1 F rfl).subset (spine_self_mem x))
  have eq : storageWord usdc y.start.state.world.state 18 = storageWord usdc x.start.state.world.state 18 :=
    congrArg U256.toNat (storage_of_local_next op next (fun st => (free st).elim))
  exact ⟨flag.1, flag.2, by rw [eq]; exact hx.2.2⟩

private theorem stringQuiet {wrapper part body : SFunc} {sel : U256} {j n : Nat}
    (frame : UsdcRuns codes .v22 fork F) (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (ops : LocalOps F none) (init : UsdcInitialized F.start.state.world)
    (selector : word F.start.context.calldata = sel)
    (lookup : cert.prog[v22Routes.search.index sel]? = some wrapper)
    (found : cert.prog[j]? = some body)
    (first : wrapper.storeSuffix mask 59 = some part)
    (decode : part.storeSuffix mask n = some (.callNext j (.dest (.last .stop))))
    (closed : ∀ {x : Frame.Run.Node} {e : Option Frame.Run.Node}, x.start.context.recipient = usdc →
      UsdcInitialized x.start.state.world → SFunc.RunPrefix cert x body e →
      StoresToReturn (fun _ => False) x e) :
    SpineSStoreP F (fun _ => False) := by
  suffices body : LocatedStores ⟨some F⟩ (fun _ => False) F none by
    apply StoresToReturn.done (body ?_)
    intro root eq
    cases Option.some.inj eq
    exact List.suffix_rfl
  refine v22Routes.enter frame runtime cert_check selector lookup (fun _ h _ => StoresToReturn.halt h) ?_
  intro x hs _ _ _ hw atX
  have start : Seen F x := ⟨atX, by rw [hw]; exact init⟩
  refine StoresToReturn.suffixInv start (keep ops) clear 59 hs first ?_
  intro mid start hs
  refine StoresToReturn.suffixInv start (keep ops) clear n hs decode ?_
  intro y loc run
  refine StoresToReturn.callNextEdge loc.1 found run ?_
    (fun _ _ sub => StoresToReturn.quiet clear sub rfl)
  intro z e next atZ sub
  have atBody := keep ops y z loc next (by
    intro st
    have bad := run.headOp_eq.symm.trans st.1
    cases bad)
  refine closed ?_ atBody.2 sub
  rw [spine_context F.run z ((atZ F rfl).subset (spine_self_mem z))]
  exact beq_iff_eq.mp frame.runsAs

theorem noStrings (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (init : UsdcInitialized F.start.state.world)
    (which : word F.start.context.calldata ∈ [0xd608ea64, 0x430239b4]) :
    LocalOps F none ∧ SpineSStoreP F (fun _ => False) := by
  let ids : List Nat := [5, 10, 14, 25, 55, 74, 75, 77, 82, 86, 96, 101, 105, 108, 109, 133, 162]
  have ops := v22Routes.search.localOps (sels := [0xd608ea64, 0x430239b4])
    (mask := (List.range cert.prog.length).map fun i => ids.contains i)
    cert_check (frame.code.trans runtime) frame.entered (by decide +kernel) (by decide +kernel) which
  refine ⟨ops, ?_⟩
  rcases List.mem_cons.mp which with name | symbol
  · exact stringQuiet (wrapper := t_0fc2_c133) (body := t_3744_c25) (j := 25) (part := t_1027_c133) (n := 8)
      frame runtime ops init name rfl rfl rfl rfl nameClosed
  · exact stringQuiet (wrapper := t_0851_c162) (body := t_2538_c55) (j := 55) (part := t_08b6_c162) (n := 58)
      frame runtime ops init (List.mem_singleton.mp symbol) rfl rfl rfl rfl symbolClosed

end Blanc.V4.Usdc.Trace
