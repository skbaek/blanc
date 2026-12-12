import Blanc.Uniswap.V4.Usdc.V1Dispatch
import Blanc.Uniswap.V4.Usdc.V1WriteWalk
import Blanc.Lift.SpineFinish
import Blanc.Chain.SegmentBridgeEnd
import Blanc.Chain.SpawnFinished
import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice

/-! # V1 boolean return wrappers and committed effects -/

namespace Blanc.V4.Usdc.V1Walk

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline

def Finishes (F : Frame.Run.Node) (Q : World → Prop)
    (nd : Frame.Run.Node) (_ : Option Frame.Run.Node) : Prop :=
  (⟨some F⟩ : SpineOrigin).At nd →
    FinishAhead (fun fin => ∀ w, exitWorld? fin.exit = some w →
      Q w)
      (fun _ _ => False) nd none ∧ StoresToReturn (UsdcStoreKind F) nd none

instance {F : Frame.Run.Node} {Q : World → Prop} :
    SpineStep (Finishes F Q) where
  step op quiet notStore next k loc :=
    let pair := k (loc.next next)
    ⟨SpineStep.step op quiet notStore next pair.1, SpineStep.step op quiet notStore next pair.2⟩

instance {F : Frame.Run.Node} {Q : World → Prop} :
    SpineCut (Finishes F Q) where
  cut op quiet notStore last _ :=
    ⟨SpineCut.cut op quiet notStore last, SpineCut.cut op quiet notStore last⟩

theorem revertAt {F nd : Frame.Run.Node} {Q : World → Prop}
    (hs : SFunc.RunPrefix cert nd (.last .revert) none) :
    Finishes F Q nd none :=
  fun _ => ⟨FinishAhead.revert hs, StoresToReturn.halt hs⟩

def internalMask : List Bool :=
  (List.range cert.prog.length).map fun i => i == 10 || i == 13 || i == 19 || i == 20 || i == 31 || i == 44 || i == 45

private theorem internalChecked : entriesNoFinish false cert.prog internalMask = true := by
  decide +kernel

private theorem transfer_terminal {F nd : Frame.Run.Node} {post : World}
    {Q : World → Prop} {ctx : CallContext}
    {result selectorWord : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunPrefix cert nd t_09ab_c74 none)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = result :: selectorWord :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = post)
    (effect : Q post) :
    Finishes F Q nd none := by
  dsimp only [t_09ab_c74] at hs
  step_spine_all
  intro _
  refine ⟨?_, StoresToReturn.halt hs⟩
  apply FinishAhead.last hs
  intro fin w out
  have hop : nx.start.getOp = some (.halt .return_) := by
    cases hs with
    | last hop _ _ _ => exact hop
    | cut hop _ => exact hop
  obtain ⟨bytes, st, finished⟩ := isFinishNode_exit fin
  rcases nx with ⟨r, outcome, t⟩
  have stepEq : step r = (HaltOp.step r.context r.state .return_).map Step.exit := by
    unfold step
    rw [show r.getOp = some (.halt .return_) from hop]
  have stepOut := (prefix_of_halt t stepEq).2
  change exitWorld? outcome = some w at out
  rw [show outcome = .ok (.finished bytes st) from finished] at stepOut out
  change some st.world = some w at out
  have world := (Blanc.Lift.UniswapV4.PoolManager.HaltOp.run_return_finished hst stepOut.symm).2
  have eq : post = w := (world.trans hw).symm.trans (Option.some.inj out)
  exact eq ▸ effect

/-- A handler with a checked stack frame, followed by its external return wrapper. -/
theorem callStack {F nd : Frame.Run.Node} {before : World}
    {ctx : CallContext} {jump : U256} {count : Nat} {tail : SFunc} {args : List U256} {shape : List AVal}
    {mem : Memory}
    {Q : World → Prop} {idx pc : Nat} {body : SFunc}
    (found : cert.prog[idx]? = some body)
    (entEq : cert.entries[idx]? = some ⟨pc, shape, count⟩)
    (internal : internalMask.getD idx false = true)
    (hs : SFunc.RunPrefix cert nd (.callNext idx tail) none)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = jump :: args)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = before)
    (walkBody : ∀ {x e}, SFunc.RunPrefix cert x body e → (⟨some F⟩ : SpineOrigin).At x →
      x.start.context = ctx → ctx.recipient = usdc →
      x.start.state.stack = args →
      x.start.state.memory.ByteEq mem → x.start.state.world = before →
      StoresToReturn (UsdcStoreKind F) x e ∧ ∀ mid, e = some mid → Q mid.start.state.world)
    (finish : ∀ (mid : Frame.Run.Node) (values : List U256), values.length = count →
      mid.start.state.stack = values ++ args.drop shape.length → mid.start.context = ctx →
      SFunc.RunPrefix cert mid tail none → Q mid.start.state.world → Finishes F Q mid none) :
    Finishes F Q nd none := by
  intro loc
  have quiet := entry_noFinish internalChecked internal found
  cases hs with
  | cut hop last =>
    exact ⟨SpineCut.cut hop rfl (by intro h; cases h) last, SpineCut.cut hop rfl (by intro h; cases h) last⟩
  | callHalt _ got hop next burn inner =>
    cases Option.some.inj (got.symm.trans found)
    have stack := burn.stack_eq
    rw [hst, List.singleton_append] at stack
    have walk := walkBody inner (loc.next next) ((parentNext_context next).1.trans hc)
      asUsdc (List.cons.inj stack).2.symm
      (fun j => (congrArg (fun m => m.byteAt j) burn.memory_eq).trans (hm j)) (burn.world_eq.trans hw)
    exact ⟨SpineStep.step hop rfl (by intro h; cases h) next
      (inner.finishAhead_of_tree internalChecked (fun h => by cases h) quiet (fun _ eq => by cases eq)),
      SpineStep.step hop rfl (by intro h; cases h) next walk.1⟩
  | callRet _ ent got hop next burn inner returned cont =>
    cases Option.some.inj (got.symm.trans found)
    cases Option.some.inj (ent.symm.trans entEq)
    have stack := burn.stack_eq
    rw [hst, List.singleton_append] at stack
    have input := (List.cons.inj stack).2.symm
    have innerCtx := (parentNext_context next).1.trans hc
    have beforeInner := burn.world_eq.trans hw
    have innerMem := fun j => (congrArg (fun m => m.byteAt j) burn.memory_eq).trans (hm j)
    have innerLoc := loc.next next
    obtain ⟨stores, effectAt⟩ := walkBody inner innerLoc innerCtx asUsdc input innerMem beforeInner
    have effect := effectAt _ rfl
    obtain ⟨values, len, outStack⟩ := returned
    change _ = values ++ List.drop shape.length _ at outStack
    rw [input] at outStack
    have outCtx := inner.end_context.1.trans innerCtx
    have resumedLoc := inner.toSpine.returnAt (loc.next next)
    have after := finish _ values len outStack outCtx cont effect resumedLoc
    have through := inner.finishAhead_of_tree
      (Q := fun fin => ∀ w, exitWorld? fin.exit = some w →
        Q w)
      (C := fun _ _ => False) internalChecked (fun h => by cases h) quiet (fun _ eq => by
        cases Option.some.inj eq
        exact after.1)
    refine ⟨SpineStep.step hop rfl (by intro h; cases h) next through,
      SpineStep.step hop rfl (by intro h; cases h) next ?_⟩
    intro _
    apply stores
    intro mid same
    cases Option.some.inj same
    exact after.2.done

/-- A V1 internal call with a certified stack frame and a single boolean result. -/
theorem boolCallStack {F nd : Frame.Run.Node} {before : World}
    {ctx : CallContext} {selectorWord jump : U256} {args : List U256} {shape : List AVal}
    {rest : List U256} {mem : Memory}
    {Q : World → Prop} {idx pc : Nat} {body : SFunc}
    (found : cert.prog[idx]? = some body)
    (entEq : cert.entries[idx]? = some ⟨pc, shape, 1⟩)
    (internal : internalMask.getD idx false = true)
    (hs : SFunc.RunPrefix cert nd (.callNext idx t_09ab_c74) none)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = jump :: args)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = before)
    (drop : args.drop shape.length = selectorWord :: rest)
    (walkBody : ∀ {x e}, SFunc.RunPrefix cert x body e → (⟨some F⟩ : SpineOrigin).At x →
      x.start.context = ctx → ctx.recipient = usdc →
      x.start.state.stack = args →
      x.start.state.memory.ByteEq mem → x.start.state.world = before →
      StoresToReturn (UsdcStoreKind F) x e ∧ ∀ mid, e = some mid → Q mid.start.state.world) :
    Finishes F Q nd none := by
  refine callStack found entEq internal hs hc asUsdc hst hm hw walkBody ?_
  intro mid values len outStack outCtx cont effect
  obtain ⟨result, rfl⟩ := List.length_eq_one_iff.mp len
  rw [drop] at outStack
  exact transfer_terminal cont outCtx outStack (fun _ => rfl) rfl effect

/-- The burn handler returns no values. Its public wrapper immediately stops. -/
theorem stopAfter {F nd : Frame.Run.Node} {Q : World → Prop}
    (run : SFunc.RunPrefix cert nd t_0684_c64 none) (effect : Q nd.start.state.world) :
    Finishes F Q nd none := by
  have hs := run
  dsimp only [t_0684_c64] at hs
  have hc : nd.start.context = nd.start.context := rfl
  have hst : nd.start.state.stack = nd.start.state.stack := rfl
  have hm : nd.start.state.memory.ByteEq nd.start.state.memory := fun _ => rfl
  have hw : nd.start.state.world = nd.start.state.world := rfl
  step_spine_all
  intro _
  refine ⟨?_, StoresToReturn.halt hs⟩
  apply FinishAhead.last hs
  intro _ w out
  have hop : nx.start.getOp = some (.halt .stop) := hs.headOp_eq
  rcases nx with ⟨r, outcome, t⟩
  have stepEq : step r = (HaltOp.step r.context r.state .stop).map Step.exit := by
    unfold step
    rw [show r.getOp = some (.halt .stop) from hop]
  have endEq : outcome = .ok (.finished [] r.state) := (prefix_of_halt t stepEq).2
  change exitWorld? outcome = some w at out
  rw [endEq] at out
  change some r.state.world = some w at out
  exact (hw.symm.trans (Option.some.inj out)) ▸ effect

/-- A V1 internal call with two arguments and a single boolean result. -/
theorem boolCall {F nd : Frame.Run.Node} {before : World}
    {ctx : CallContext} {amount ret selectorWord jump : U256} {target : Address}
    {rest : List U256} {mem : Memory}
    {Q : World → Prop} {idx pc : Nat} {body : SFunc}
    (found : cert.prog[idx]? = some body)
    (entEq : cert.entries[idx]? = some ⟨pc, [.unk, .unk, .ret], 1⟩)
    (internal : internalMask.getD idx false = true)
    (hs : SFunc.RunPrefix cert nd (.callNext idx t_09ab_c74) none)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = jump :: amount :: target.toU256 :: ret :: selectorWord :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = before)
    (walkBody : ∀ {x e}, SFunc.RunPrefix cert x body e → (⟨some F⟩ : SpineOrigin).At x →
      x.start.context = ctx → ctx.recipient = usdc →
      x.start.state.stack = amount :: target.toU256 :: ret :: selectorWord :: rest →
      x.start.state.memory.ByteEq mem → x.start.state.world = before →
      StoresToReturn (UsdcStoreKind F) x e ∧ ∀ mid, e = some mid → Q mid.start.state.world) :
    Finishes F Q nd none :=
  boolCallStack found entEq internal hs hc asUsdc hst hm hw rfl walkBody

theorem initialAt (F : Frame.Run.Node) : (⟨some F⟩ : SpineOrigin).At F := by
  intro root eq
  cases Option.some.inj eq
  exact List.suffix_rfl

theorem Finishes.effect {F : Frame.Run.Node} {w : World} {Q : World → Prop}
    {codes : UsdcCodes} {fork : Fork} (route : Finishes F Q F none)
    (frame : UsdcFrame codes .v1 fork F) (exit : exitWorld? F.exit = some w) : Q w := by
  have finish := (route (initialAt F)).1
  obtain ⟨last, listed, finished⟩ := spine_last_finish F.run frame.committed
  have member := List.mem_of_getLast? listed
  have lastExit := Blanc.Chain.CallView.spine_exit_eq (F := F) member
  exact (finish last member).1 finished w (lastExit ▸ exit)

end Blanc.V4.Usdc.V1Walk
