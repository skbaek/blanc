import Blanc.Chain.NodeKindFacts
import Blanc.Lift.StorageQuiet
import Blanc.Lift.Usdc.ImplV1.Lift
import Blanc.Lift.WordBits
import Blanc.Lift.UniswapV4.PoolManager.DispatchPrefix
import Blanc.Composition.Uniswap.V4.Usdc.FrameInterface

/-! Selector dispatch over the certified FiatTokenV1 prefix, including cut and revert exits. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PoolManager (findSelector SelectorRoute)

/-- The word computed from calldata by the V1 dispatcher. -/
def v1SelectorWord (cd : Bytes) : U256 :=
  U256.and (Bytes.toU256 (cd.sliceD 0 32 0) / Nat.toU256 (2 ^ 224)) (Nat.toU256 (2 ^ 32 - 1))

/-- The first comparison after the dispatcher extracts its selector. -/
def v1FirstComparison : SFunc :=
  .next (.plain (.dup 0)) (.next (.push [0x06, 0xfd, 0xde, 0x03] (by decide))
    (.next (.plain .eq) (.next (.push [0x01, 0x90] (by decide)) (.branchTo t_0041_c0 53))))

variable {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R] [SpineCut R]

private theorem dispatch {nd : Frame.Run.Node} {ctx : CallContext} {mem : Memory} {before : World}
    (hs : SFunc.RunPrefix cert nd t_0000_c0 none)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = [])
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = before)
    (short : ∀ x, SFunc.RunPrefix cert x (.last .revert) none → R x none)
    (long : ∀ x, SFunc.RunPrefix cert x v1FirstComparison none → x.start.context = ctx →
      x.start.state.stack = [v1SelectorWord ctx.calldata] →
      x.start.state.world = before → R x none) : R nd none := by
  dsimp only [t_0000_c0] at hs
  repeat step_spine_input
  apply cpsPre_branch hs hc hst hm hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_000d_c0] at hs
    iterate 7 step_spine_input
    change _ = [Nat.toU256 (2 ^ 32 - 1) &&& (Bytes.toU256 (ctx.calldata.sliceD 0 32 0) / Nat.toU256 (2 ^ 224))] at hst
    rw [WordBits.U256.and_comm] at hst
    exact long _ hs hc hst hw
  · intro nx _ hs hc hst hm hw
    dsimp only [t_018b_c0] at hs
    step_spine_all
    exact short _ hs

/-- A handler receives the dispatcher selector and the entry world on any prefix that reaches it. -/
theorem v1DispatchTo {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
    {sel : U256} {index : Nat} {target : SFunc}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (selectorIs : v1SelectorWord F.start.context.calldata = sel)
    (lookup : (findSelector sel 31 v1FirstComparison).map Subtype.val = some index)
    (entry : cert.prog[index]? = some target)
    (short : ∀ x, SFunc.RunPrefix cert x (.last .revert) none → R x none)
    (body : ∀ x, SFunc.RunPrefix cert x target none → x.start.context = F.start.context →
      x.start.state.stack = [sel] → x.start.state.world = F.start.state.world → R x none) : R F none := by
  have bytes : F.start.context.code = Blanc.Lift.Usdc.ImplV1.code := frame.code.trans runtime
  obtain ⟨f, found, run⟩ := lift_prefix_node cert_check bytes frame.entered.pc
  rw [show cert.prog[0]? = some t_0000_c0 from rfl] at found
  cases Option.some.inj found
  refine dispatch run rfl frame.entered.stack (fun _ => rfl) rfl short ?_
  intro x hs hc hst hw
  rw [selectorIs] at hst
  cases hit : findSelector sel 31 v1FirstComparison with
  | none => rw [hit] at lookup; cases lookup
  | some r =>
    have exactIndex : r.val = index := Option.some.inj (by simpa only [hit, Option.map_some] using lookup)
    subst index
    exact r.property.enterPrefix entry hs hc hst (fun _ => rfl) hw fun y run ctx st _ w => body y run ctx st w

/-- Every V1 selector whose code can reach a persistent write. Inclusion here does not
assert that every run of that selector writes. -/
def v1WritingSelectors : List U256 :=
  [0x095ea7b3, 0x1a895266, 0x23b872dd, 0x3092afd5, 0x3357162b, 0x3f4ba83a,
   0x40c10f19, 0x42966c68, 0x4e44d956, 0x554bab3c, 0x8456cb59, 0xa9059cbb,
   0xaa20e1e4, 0xad38bf22, 0xf2fde38b, 0xf9f92be4]

private def passive : List Bool :=
  (List.range cert.prog.length).map fun i =>
    ![0, 7, 10, 12, 13, 14, 16, 18, 19, 20, 21, 22, 25, 31, 32, 34, 39, 40, 42, 46, 47, 50, 52,
      54, 56, 57, 58, 60, 62, 63, 64, 65, 66, 69, 74, 75, 77, 81, 82].contains i

private theorem passive_ok : entriesOpsOk storageQuietOp cert.prog passive = true := by decide +kernel

private theorem passive_step {nd : Frame.Run.Node} {before : World} {ctx : CallContext}
    {bs dest : Bytes} {hbs : bs.length ≤ 32} {hds : dest.length ≤ 32}
    {tail : SFunc} {idx : Nat} {sel : U256}
    (hs : SFunc.RunPrefix cert nd
      (.next (.plain (.dup 0)) (.next (.push bs hbs) (.next (.plain .eq)
        (.next (.push dest hds) (.branchTo tail idx))))) none)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = [sel])
    (hw : nd.start.state.world = before) (outside : sel ∉ v1WritingSelectors)
    (checked : passive.getD idx false = true ∨ Bytes.toU256 bs ∈ v1WritingSelectors)
    (k : ∀ n, SFunc.RunPrefix cert n tail none → n.start.context = ctx →
      n.start.state.stack = [sel] → n.start.state.world = before → StorageQuiet n none) :
    StorageQuiet nd none := by
  have hm : nd.start.state.memory.ByteEq nd.start.state.memory := fun _ => rfl
  step_spine_all
  apply cpsPre_branchTo hs hc hst hm hw
  · intro nx _ hs hc hst _ hw
    exact k nx hs hc hst hw
  · intro nx g hit found run _ _ _ _
    have free := checked.resolve_right fun mem => outside ((U256.eqCheck_ne_zero_iff.mp hit) ▸ mem)
    exact StorageQuiet.of_tree passive_ok run (entry_opsOk passive_ok free found)

/-- All other selector values, including unknown selectors and truncated calldata, are
store-free throughout the frame, whatever its eventual exit. -/
theorem v1Passive_quiet {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork}
    (frame : UsdcRuns codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (outside : v1SelectorWord F.start.context.calldata ∉ v1WritingSelectors) :
    StorageQuiet F none := by
  have bytes : F.start.context.code = Blanc.Lift.Usdc.ImplV1.code := frame.code.trans runtime
  obtain ⟨f, found, run⟩ := lift_prefix_node cert_check bytes frame.entered.pc
  rw [show cert.prog[0]? = some t_0000_c0 from rfl] at found
  cases Option.some.inj found
  refine dispatch run rfl frame.entered.stack (fun _ => rfl) rfl (fun _ h => StorageQuiet.revert h) ?_
  intro x hs hc hst hw
  iterate 31
    apply passive_step hs hc hst hw outside (by decide)
    intro x hs hc hst hw
  exact StorageQuiet.of_tree passive_ok hs (by decide +kernel)

/-- In particular, all stored words agree with the entry world at a successful exit. -/
theorem v1Passive_words {F : Frame.Run.Node} {codes : UsdcCodes} {fork : Fork} {w : World}
    (frame : UsdcFrame codes .v1 fork F) (runtime : codes.v1 = Blanc.Lift.Usdc.ImplV1.code)
    (outside : v1SelectorWord F.start.context.calldata ∉ v1WritingSelectors)
    (exit : exitWorld? F.exit = some w) : WordsKept F.start.state.world w := by
  have quiet := v1Passive_quiet frame.toUsdcRuns runtime outside
  obtain ⟨out, s, finished⟩ := rawFinished_form frame.committed
  rw [finished] at exit
  change some s.world = some w at exit
  cases Option.some.inj exit
  exact quiet.words finished

end Blanc.V4.Usdc
