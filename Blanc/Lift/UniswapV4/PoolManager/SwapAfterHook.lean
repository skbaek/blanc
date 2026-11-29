import Blanc.Lift.UniswapV4.PoolManager.SwapTailPosting
import Blanc.Lift.UniswapV4.PoolManager.SwapAfterPacket
import Blanc.Lift.UniswapV4.PoolManager.HookBoundarySlice

/-!
# `Hooks.afterSwap` around its callback: the dispatch, the join, and the two deltas

`t_3d81_c156` returns the swap's delta untouched when the hook is the caller. Otherwise it splits
the before-callback's delta, runs the `afterSwap` callback when the hook's flag asks for it, and
joins at `t_3db8_c58`, which subtracts the hook's delta from the swap's (`c174`, checked) and
returns the caller's delta and the hook's. This module follows those blocks on the actual spine.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- A zero balance delta has zero parts. -/
theorem balanceDeltaPart_zero (i : Fin 2) : V4.balanceDeltaPart (Bytes.toU256 []).toNat i = 0 := by
  have zero : Blanc.CL.wrapI 128 ((0 : Nat) : Int) = 0 := Blanc.CL.wrapI_of_inI (by decide) (by decide)
  unfold V4.balanceDeltaPart Blanc.Chain.bits
  rw [show (Bytes.toU256 []).toNat = 0 by decide, Nat.zero_div, Nat.zero_div, Nat.zero_mod, ite_self, zero]

private def joinHelpers (i : Nat) : Bool := [59, 60, 61, 160, 174].contains i

/-- **The join of `Hooks.afterSwap`.** From `t_3db8_c58` with the hook's two amounts and the swap's
delta on the stack, a returning run hands its caller the hook's delta and the caller's, whose two
halves add up to the swap's, with memory and world unchanged and no call in between. -/
theorem afterSwap_join {nd mid : Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {j1 j2 j3 j4 j5 unspec spec delta ret params : U256} {rest : List U256} {out : Bytes} {sf : Frame.State}
    (run : SFunc.RunSpine cert nd t_3db8_c58 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = j1 :: j2 :: j3 :: j4 :: j5 :: unspec :: spec :: delta :: ret :: params :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (finished : nd.exit = .ok (.finished out sf)) :
    ∃ hookDelta callerDelta, mid.start.context = ctx ∧
      mid.start.state.stack = hookDelta :: callerDelta :: rest ∧ mid.start.state.memory.ByteEq M ∧
      mid.start.state.world = W ∧ QuietPrefix nd mid ∧
      ∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i + V4.balanceDeltaPart callerDelta.toNat i =
        V4.balanceDeltaPart delta.toNat i := by
  have path : QuietPrefix nd mid := run.quietPrefix
    (SFunc.returnTree_closed (entry := joinHelpers) (messages := false) (by decide +kernel)) (by decide +kernel)
  let G := ∃ hookDelta callerDelta, mid.start.context = ctx ∧
      mid.start.state.stack = hookDelta :: callerDelta :: rest ∧ mid.start.state.memory.ByteEq M ∧
      mid.start.state.world = W ∧ QuietPrefix nd mid ∧
      ∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i + V4.balanceDeltaPart callerDelta.toNat i =
        V4.balanceDeltaPart delta.toNat i
  let : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  let R := WithQuietPrefix nd (fun _ _ => G)
  have exitAt {x : Frame.Run.Node} (path : QuietPrefix nd x) : x.exit = .ok (.finished out sf) := by
    obtain ⟨_, same, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine nd x).mpr (path.suffix.subset (spine_self_mem x))
    exact same.trans finished
  -- the return block: three pops and the two swaps
  have leave {x : Frame.Run.Node} {a b c hookDelta callerDelta : U256}
      (hs : SFunc.RunSpine cert x t_3dd1_c60 (some mid)) (hc : x.start.context = ctx)
      (hst : x.start.state.stack = a :: b :: c :: callerDelta :: ret :: hookDelta :: rest)
      (hm : x.start.state.memory.ByteEq M) (hw : x.start.state.world = W)
      (sum : ∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i + V4.balanceDeltaPart callerDelta.toNat i =
        V4.balanceDeltaPart delta.toNat i) : R x (some mid) := by
    dsimp only [t_3dd1_c60] at hs
    step_spine_all
    try norm_stack hst
    apply cpsStep_ret hs hc hst hm hw
    intro n eq hc hst hm hw _
    cases Option.some.inj eq
    exact ⟨hookDelta, callerDelta, hc, hst, hm, hw, path, sum⟩
  -- the checked subtraction of the hook's delta from the swap's
  have atSub {x : Frame.Run.Node} {h : U256}
      (hs : SFunc.RunSpine cert x (.callNext 174 t_3e0f_c61) (some mid)) (hc : x.start.context = ctx)
      (hst : x.start.state.stack = Bytes.toU256 [0x45,0xbf] :: delta :: h :: Bytes.toU256 [0x3e,0x0f] :: ret ::
        h :: rest)
      (hm : x.start.state.memory.ByteEq M) (hw : x.start.state.world = W) : R x (some mid) := by
    intro toX
    obtain ⟨inner, back, body, cont, enter, cx, args, mem1, world1, _⟩ :=
      returning_callee (g := t_45bf_c174) rfl hs hc hst hm hw (exitAt toX)
    have rp := body.toRunP (ex := .reverted [] inner.start.state) (VisitOf.self inner.run) (fun h => by cases h)
    obtain ⟨callerDelta, st, memB, worldB, sum⟩ := c174_balanceDelta_sub_spec rp args mem1 world1
    clear hs hc hst hm hw
    have hs := cont
    have hc := body.end_context.1.trans cx
    have hst := st
    have hm := memB
    have hw := worldB
    refine (show R back (some mid) from ?_) ((toX.trans enter).trans (body.quietPrefix
      (SFunc.returnTree_closed (entry := joinHelpers) (messages := false) (by decide +kernel)) (by decide +kernel)))
    dsimp only [t_3e0f_c61] at hs
    step_spine_all
    apply cpsStep_jump (f := t_3dd1_c60) rfl hs hc hst hm hw
    intro y hs hc hst hm hw
    exact leave hs hc hst hm hw sum
  have decide59 {x : Frame.Run.Node} {flag : U256}
      (hs : SFunc.RunSpine cert x t_3dcc_c59 (some mid)) (hc : x.start.context = ctx)
      (hst : x.start.state.stack = flag :: params :: unspec :: spec :: delta :: ret :: Bytes.toU256 [] :: rest)
      (hm : x.start.state.memory.ByteEq M) (hw : x.start.state.world = W) : R x (some mid) := by
    dsimp only [t_3dcc_c59] at hs
    step_spine_all
    apply cpsStep_branch hs hc hst hm hw
    · intro y _ hs hc hst hm hw
      exact leave hs hc hst hm hw (fun i => by
        rw [balanceDeltaPart_zero i, Int.zero_add])
    · intro y _ hs hc hst hm hw
      dsimp only [t_3dd8_c59] at hs
      step_spine_all
      try norm_stack hst
      apply cpsStep_branch hs hc hst hm hw
      · intro z _ hs hc hst hm hw
        dsimp only [t_3df1_c59] at hs
        step_spine_all
        try norm_stack hst
        exact atSub hs hc hst hm hw
      · intro z _ hs hc hst hm hw
        dsimp only [t_3e17_c59] at hs
        step_spine_all
        apply cpsStep_jump (f := t_3e08_c61) rfl hs hc hst hm hw
        intro v hs hc hst hm hw
        dsimp only [t_3e08_c61] at hs
        step_spine_all
        try norm_stack hst
        exact atSub hs hc hst hm hw
  have reach : R nd (some mid) := by
    have hs := run
    dsimp only [t_3db8_c58] at hs
    step_spine_all
    try norm_stack hst
    apply cpsStep_branch hs hc hst hm hw
    · intro x _ hs hc hst hm hw
      exact decide59 hs hc hst hm hw
    · intro x _ hs hc hst hm hw
      dsimp only [t_3e34_c58] at hs
      step_spine_all
      apply cpsStep_jump (f := t_3dcc_c59) rfl hs hc hst hm hw
      intro y hs hc hst hm hw
      exact decide59 hs hc hst hm hw
  exact reach (.refl nd)

private def afterSwapCallees (i : Nat) : Bool :=
  [44, 52, 58, 59, 60, 61, 62, 138, 139, 160, 169, 173, 174, 195, 197, 199, 203].contains i

/-- **A swap's tail when no `afterSwap` callback runs**: the hook is the caller, or its address
lacks the `afterSwap` flag. From the internal call to `Hooks.afterSwap`, a finished frame makes no
call: the hook's delta and the caller's add up to the swap's, both are posted, and the frame
returns. -/
theorem swapTail_noCallback {call : Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {d hookW keyPtr params delta off len before hookPtr r0 : U256} {rest : List U256} {out : Bytes}
    {sf : Frame.State}
    (run : SFunc.RunSpine cert call (.callNext 156 t_078f_c7) none) (hc : call.start.context = ctx)
    (hst : call.start.state.stack = d :: hookW :: keyPtr :: params :: delta :: off :: len :: before ::
      Bytes.toU256 [0x07,0x8f] :: keyPtr :: Bytes.toU256 [0x07,0xa2] :: hookPtr :: Bytes.toU256 [32] :: r0 :: rest)
    (hm : call.start.state.memory.ByteEq M) (hw : call.start.state.world = W)
    (finished : call.exit = .ok (.finished out sf))
    (keyLo : 64 ≤ keyPtr.toNat) (keyHi : keyPtr.toNat + 64 < 2 ^ 64)
    (skip : hookW.and mask160W = ctx.caller.toU256 ∨ hookW.and 64 = 0) :
    ∃ first last hookDelta callerDelta, QuietPrefix call first ∧ QuietPrefix first last ∧
      SFunc.RunSpine cert last (.last .return_) none ∧
      (∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i + V4.balanceDeltaPart callerDelta.toNat i =
        V4.balanceDeltaPart delta.toNat i) ∧
      SwapPosted ctx first last W (M.wordAt hookPtr.toNat).toAddress (M.wordAt keyPtr.toNat)
        (M.wordAt (keyPtr.toNat + 32)) hookDelta callerDelta := by
  have enter {inner : Frame.Run.Node} {dest : U256} (hn : call.parentNext = some inner)
      (pop : PopBurn [dest] call.start.state inner.start.state) (op : call.start.getOp = some (.jump .jump)) :
      QuietPrefix call inner ∧ inner.start.context = ctx ∧
        inner.start.state.stack = hookW :: keyPtr :: params :: delta :: off :: len :: before ::
          Bytes.toU256 [0x07,0x8f] :: keyPtr :: Bytes.toU256 [0x07,0xa2] :: hookPtr :: Bytes.toU256 [32] :: r0 :: rest ∧
        inner.start.state.memory.ByteEq M ∧ inner.start.state.world = W ∧
        inner.exit = .ok (.finished out sf) := by
    have stack := pop.stack_eq
    rw [hst, List.singleton_append] at stack
    exact ⟨QuietPrefix.step hn ((congrArg OpQuiet op).trans rfl), (Blanc.Lift.parentNext_context hn).1.trans hc,
      (List.cons.inj stack).2.symm, fun j => (congrArg (fun m => m.byteAt j) pop.memory_eq).trans (hm j),
      pop.world_eq.trans hw, (Blanc.Lift.parentNext_context hn).2.trans finished⟩
  have closed := SFunc.returnTree_closed (c := cert) (entry := afterSwapCallees) (messages := true) (by decide +kernel)
  cases run with
  | callHalt _ found op hn pop body =>
    cases Option.some.inj (found.symm.trans (show cert.prog[156]? = some t_3d81_c156 from rfl))
    obtain ⟨_, impossible⟩ := body.return_of_finished closed (by decide +kernel)
      (by rw [(enter hn pop op).2.2.2.2.2]; rfl)
    cases impossible
  | @callRet _ inner mid _ _ _ _ _ _ _ found op hn pop body _ cont =>
    cases Option.some.inj (found.symm.trans (show cert.prog[156]? = some t_3d81_c156 from rfl))
    obtain ⟨toInner, cx, st, mem, world, fin⟩ := enter hn pop op
    let G := ∃ hookDelta callerDelta, mid.start.context = ctx ∧
      mid.start.state.stack = hookDelta :: callerDelta :: keyPtr :: Bytes.toU256 [0x07,0xa2] :: hookPtr ::
        Bytes.toU256 [32] :: r0 :: rest ∧
      mid.start.state.memory.ByteEq M ∧ mid.start.state.world = W ∧ QuietPrefix inner mid ∧
      ∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i + V4.balanceDeltaPart callerDelta.toNat i =
        V4.balanceDeltaPart delta.toNat i
    let : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
    let R := WithQuietPrefix inner (fun _ _ => G)
    have exitAt {x : Frame.Run.Node} (path : QuietPrefix inner x) : x.exit = .ok (.finished out sf) := by
      obtain ⟨_, same, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine inner x).mpr (path.suffix.subset (spine_self_mem x))
      exact same.trans fin
    have reach : R inner (some mid) := by
      have hs := body
      have hc := cx
      have hst := st
      have hm := mem
      have hw := world
      dsimp only [t_3d81_c156] at hs
      step_spine_all
      try norm_stack hst
      refine cpsStep_branch hs hc hst hm hw ?_ ?_
      · intro nx other hs hc hst hm hw
        have notCaller : hookW.and mask160W ≠ ctx.caller.toU256 := Ne.symm (U256.eqCheck_eq_zero_iff.mp other)
        dsimp only [t_3da6_c156] at hs
        step_spine_all
        try norm_stack hst
        refine cpsStep_branch hs hc hst hm hw ?_ (fun _ enabled _ _ _ _ _ => ((skip.resolve_left notCaller) ▸ enabled) rfl |>.elim)
        intro nx _ hs hc hst hm hw path
        obtain ⟨hookDelta, callerDelta, a, b, c, e, through, sum⟩ := afterSwap_join hs hc hst hm hw (exitAt path)
        exact ⟨hookDelta, callerDelta, a, b, c, e, path.trans through, sum⟩
      · intro nx _ hs hc hst hm hw
        dsimp only [t_3f18_c156] at hs
        step_spine_all
        try norm_stack hst
        apply cpsStep_ret hs hc hst hm hw
        intro n eq hc hst hm hw path
        cases Option.some.inj eq
        refine ⟨_, _, hc, hst, hm, hw, path, fun i => ?_⟩
        rw [balanceDeltaPart_zero i, Int.zero_add]
    obtain ⟨hookDelta, callerDelta, midCtx, midStack, midMem, midWorld, through, sum⟩ := reach (.refl inner)
    obtain ⟨last, tail, halt, posted⟩ := swapTail_posted cont midCtx midStack midMem midWorld
      (body.end_context.2.trans fin) keyLo keyHi
    exact ⟨mid, last, hookDelta, callerDelta, toInner.trans through, tail, halt, sum, posted⟩

end Blanc.Lift.UniswapV4.PoolManager
