import Blanc.Composition.Uniswap.V4.Usdc.V2MasterMinter

/-! # USDC's pauser and the byte next to it

The unpause operation clears byte twenty of word one. Rotating the
pauser leaves that byte intact. The pause operation itself requires
the current pauser as caller.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F x : Frame.Run.Node} {e : Option Frame.Run.Node} {fork : Fork} {codes : UsdcCodes}

/-- A store to slot one must keep the pause byte clear if it was clear. -/
def NoPause (x : Frame.Run.Node) : Prop :=
  (SStoreKey x).toNat = 1 →
    sload x.start.context.recipient x.start.state.world 1 / 2 ^ 160 % 2 ^ 8 = 0 →
    (SStoreVal x).toNat / 2 ^ 160 % 2 ^ 8 = 0

private abbrev mask := List.replicate cert.prog.length false
private theorem clear : entriesNoSStore cert.prog mask = true := by decide +kernel

private theorem unpauseBlock (hs : SFunc.RunPrefix cert x t_1e72_c59 e) :
    StoresToReturn NoPause x e := by
  have hc : x.start.context = x.start.context := rfl
  have hst : x.start.state.stack = x.start.state.stack := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_1e72_c59 at hs
  cases e
  all_goals
    step_spine_all
    refine StoresToReturn.storeQuietTail clear hs rfl ?_
    intro _ _
    unfold SStoreVal
    simp only [hst, List.set, List.headD_cons, List.tail_cons]
    let m : U256 := Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]
    change (U256.and m _).toNat / 2 ^ 160 % 2 ^ 8 = 0
    rw [U256.toNat_and, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_and_distrib,
      Nat.and_mod_two_pow, show (m.toNat >>> 160) % 2 ^ 8 = 0 by decide, Nat.zero_and]

private theorem replaceBlock (hs : SFunc.RunPrefix cert x t_29ab_c51 e) :
    StoresToReturn NoPause x e := by
  have hc : x.start.context = x.start.context := rfl
  have hst : x.start.state.stack = x.start.state.stack := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_29ab_c51 at hs
  cases e
  all_goals
    iterate 7 step_spine
    refine cpsPre_dupInput hs hc hst hm hw ?_
    intro nx value hs hc hst hm hw
    step_spine_all
    refine StoresToReturn.storeQuietTail clear hs rfl ?_
    intro _ prior
    unfold SStoreVal
    simp only [hst, List.set, List.headD_cons, List.tail_cons]
    unfold sload at prior
    rw [hc, hw] at prior
    exact (congrArg (· % 2 ^ 8) (WordBits.U256.maskedAddress_high
      ((x.start.state.world.state.get x.start.context.recipient).storage.get (Nat.toU256 1)) value)).trans prior

private theorem localHandler {wrapper body tail : SFunc} {sel : U256} {j outer inner : Nat}
    (frame : UsdcRuns codes .v22 fork F) (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = sel)
    (lookup : cert.prog[v22Routes.search.index sel]? = some wrapper)
    (found : cert.prog[j]? = some body)
    (decode : wrapper.storeSuffix mask outer = some (.callNext j (.dest (.last .stop))))
    (branch : body.storeSuffix mask inner = some tail)
    (block : ∀ {x : Frame.Run.Node} {e : Option Frame.Run.Node},
      SFunc.RunPrefix cert x tail e → StoresToReturn NoPause x e) :
    SpineSStoreP F NoPause := by
  apply StoresToReturn.done
  refine v22Routes.enter frame runtime cert_check selector lookup (fun _ h => StoresToReturn.halt h) ?_
  intro x run _ _ _ _
  refine StoresToReturn.suffix clear outer run decode ?_
  intro y call
  refine StoresToReturn.callNext found call ?_ (fun _ h => StoresToReturn.quiet clear h rfl)
  intro z e sub
  refine StoresToReturn.suffix clear inner sub branch ?_
  exact fun _ h => block h

theorem unpause (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0x3f4ba83a) : SpineSStoreP F NoPause :=
  localHandler (wrapper := t_07f3_c166) (j := 59) (body := t_1e02_c59)
    (tail := t_1e72_c59) (outer := 3) (inner := 9) frame runtime selector rfl rfl rfl rfl unpauseBlock

theorem replacePauser (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0x554bab3c) : SpineSStoreP F NoPause :=
  localHandler (wrapper := t_0954_c158) (j := 51) (body := t_28b9_c51)
    (tail := t_29ab_c51) (outer := 18) (inner := 15) frame runtime selector rfl rfl rfl rfl replaceBlock

private theorem pauseBlock (who : x.start.context.recipient = usdc)
    (other : x.start.context.caller ≠ wordAddr (sload usdc x.start.state.world 1))
    (hs : SFunc.RunPrefix cert x t_2b3c_c42 e) : StoresToReturn NoPause x e := by
  have hc : x.start.context = x.start.context := rfl
  have hst : x.start.state.stack = x.start.state.stack := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_2b3c_c42 at hs
  cases e
  all_goals
    step_spine_all
    refine cpsPre_branch hs hc hst hm hw (fun _ _ run _ _ _ _ => StoresToReturn.quiet clear run rfl) ?_
    intro _ yes _ _ _ _ _
    rw [who] at yes
    have same := U256.eqCheck_ne_zero_iff.mp yes
    change x.start.context.caller.toU256 =
      (Blanc.Lift.UniswapV4.PoolManager.mask160 &&& ((x.start.state.world.state.get usdc).storage.get 1)) at same
    rw [WordBits.U256.and_comm, Blanc.Lift.UniswapV4.PoolManager.mask160_and_toAddress_toU256] at same
    unfold sload at other
    rw [Blanc.Lift.UniswapV4.PoolManager.wordAddr_eq_toAddress] at other
    exact (other (Address.toU256_inj same)).elim

theorem noPauseCall (frame : UsdcRuns codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0x8456cb59)
    (other : F.start.context.caller ≠ wordAddr (sload usdc F.start.state.world 1)) :
    SpineSStoreP F NoPause := by
  have ops := (v22Roles frame runtime (by rw [selector]; decide)).internal
  let I := fun x : Frame.Run.Node => (⟨some F⟩ : SpineOrigin).At x ∧
    sload usdc x.start.state.world 1 = sload usdc F.start.state.world 1
  have advance (x y : Frame.Run.Node) (seen : I x) (next : x.parentNext = some y)
      (free : ¬ IsSStoreNode x) : I y := by
    have op := ops x ((seen.1 F rfl).subset (spine_self_mem x))
    refine ⟨seen.1.next next, Eq.trans ?_ seen.2⟩
    exact congrArg U256.toNat (storage_of_local_next op next (fun st => (free st).elim))
  suffices body : LocatedStores ⟨some F⟩ NoPause F none by
    apply StoresToReturn.done (body ?_)
    intro root eq
    cases Option.some.inj eq
    exact List.suffix_rfl
  refine v22Routes.enter (target := t_0a4b_c150) frame runtime cert_check selector rfl
    (fun _ h _ => StoresToReturn.halt h) ?_
  intro x hs _ _ _ hw atX
  have start : I x := ⟨atX, by rw [hw]⟩
  refine StoresToReturn.suffixInv (g := .callNext 42 t_0489_c150) start advance clear 3 hs rfl ?_
  intro y loc run
  refine StoresToReturn.callNextEdge (g := t_2b3c_c42) loc.1 rfl run ?_
    (fun _ _ sub => StoresToReturn.quiet clear sub rfl)
  intro z e next atZ sub
  have seen := advance y z loc next (by
    intro st
    have bad := run.headOp_eq.symm.trans st.1
    cases bad)
  have ctx := spine_context F.run z ((atZ F rfl).subset (spine_self_mem z))
  refine pauseBlock ?_ ?_ sub
  · rw [ctx]
    exact beq_iff_eq.mp frame.runsAs
  · rw [ctx, seen.2]
    exact other

end Blanc.V4.Usdc.Trace
