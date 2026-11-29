import Blanc.Lift.UniswapV4.PoolManager.AccountDeltaCall
import Blanc.Lift.UniswapV4.PoolManager.SwapAfterEvent

/-!
# The end of a swap: posting the hook's delta and the caller's, and the return

After `Hooks.afterSwap` returns the caller's delta and the hook's, the manager's `swap` posts the
hook's delta to the hook when it is nonzero, posts the caller's delta to the caller, and returns
the caller's delta (`t_078f_c7`, `t_07aa_c7`, `t_07cc_c7`, `t_0798_c8`, `t_07a2_c8`). This module
follows those blocks on the actual spine with `accountPoolDelta_posting`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- The high half of a packed balance delta, as the manager posts it. -/
abbrev deltaHigh (x : U256) : U256 := x.arithmeticShiftRight (Bytes.toU256 [128]).toNat

/-- The low half of a packed balance delta, as the manager posts it. -/
abbrev deltaLow (x : U256) : U256 := (Bytes.toU256 [15]).signextend x

/-- **What the end of a swap posts.** From the world `W`, four checked `_accountDelta` steps in
order lead to the world of the node `last`: the hook's delta in the key's two currencies, then the
caller's (a zero amount is the step from a world to itself). Each nonzero amount has its delta
preimage hashed in every segment through `first` that ends at `last`. The slot premises ask only
that a nonzero amount's delta slot is not the count slot. -/
structure SwapPosted (ctx : CallContext) (first last : Frame.Run.Node) (W : World) (hook : Address)
    (c0 c1 hookDelta callerDelta : U256) : Prop where
  hashed : ∀ n, first ∈ Frame.Run.spine n.run → (IsCallNode last || IsFinishNode last) = true →
    (deltaHigh hookDelta ≠ 0 → V4.deltaPre hook c0.toAddress ∈ V4.Proof.segPreN n last) ∧
    (deltaLow hookDelta ≠ 0 → V4.deltaPre hook c1.toAddress ∈ V4.Proof.segPreN n last) ∧
    (deltaHigh callerDelta ≠ 0 → V4.deltaPre ctx.caller c0.toAddress ∈ V4.Proof.segPreN n last) ∧
    (deltaLow callerDelta ≠ 0 → V4.deltaPre ctx.caller c1.toAddress ∈ V4.Proof.segPreN n last)
  steps : (deltaHigh hookDelta ≠ 0 → deltaSlotU256 hook.toU256 c0 ≠ countSlotU256) →
    (deltaLow hookDelta ≠ 0 → deltaSlotU256 hook.toU256 c1 ≠ countSlotU256) →
    (deltaHigh callerDelta ≠ 0 → deltaSlotU256 ctx.caller.toU256 c0 ≠ countSlotU256) →
    (deltaLow callerDelta ≠ 0 → deltaSlotU256 ctx.caller.toU256 c1 ≠ countSlotU256) →
    ∃ w1 w2 w3,
      DonateTStoreStep ctx.recipient (deltaSlotU256 hook.toU256 c0) (deltaHigh hookDelta) W w1 ∧
      DonateTStoreStep ctx.recipient (deltaSlotU256 hook.toU256 c1) (deltaLow hookDelta) w1 w2 ∧
      DonateTStoreStep ctx.recipient (deltaSlotU256 ctx.caller.toU256 c0) (deltaHigh callerDelta) w2 w3 ∧
      DonateTStoreStep ctx.recipient (deltaSlotU256 ctx.caller.toU256 c1) (deltaLow callerDelta) w3
        last.start.state.world

/-- **A call to a routine that returns or reverts, on a finished frame, returns**: the callee's
actual run, its return node, the caller's continuation there (wherever that ends), and the call
instruction's stack, memory, world and exit. -/
theorem finished_callee {call : Frame.Run.Node} {endN : Option Frame.Run.Node} {i : Nat} {g k : SFunc}
    {entry : Nat → Bool} {d : U256} {args : List U256} {ctx : CallContext} {mem : Memory} {w : World}
    {out : Bytes} {sf : Frame.State}
    (closure : ∀ j t, entry j = true → cert.prog[j]? = some t → t.returnsOrReverts entry = true)
    (found : cert.prog[i]? = some g) (good : g.returnsOrReverts entry = true)
    (hs : SFunc.RunSpine cert call (.callNext i k) endN) (hc : call.start.context = ctx)
    (hst : call.start.state.stack = d :: args) (hm : call.start.state.memory.ByteEq mem)
    (hw : call.start.state.world = w) (finished : call.exit = .ok (.finished out sf)) :
    ∃ inner mid, SFunc.RunSpine cert inner g (some mid) ∧ SFunc.RunSpine cert mid k endN ∧
      QuietPrefix call inner ∧ inner.start.context = ctx ∧ inner.start.state.stack = args ∧
      inner.start.state.memory.ByteEq mem ∧ inner.start.state.world = w ∧
      inner.exit = .ok (.finished out sf) := by
  have enter {inner : Frame.Run.Node} {dest : U256} (hn : call.parentNext = some inner)
      (pop : PopBurn [dest] call.start.state inner.start.state) (op : call.start.getOp = some (.jump .jump)) :
      QuietPrefix call inner ∧ inner.start.context = ctx ∧ inner.start.state.stack = args ∧
        inner.start.state.memory.ByteEq mem ∧ inner.start.state.world = w ∧
        inner.exit = .ok (.finished out sf) := by
    have stack := pop.stack_eq
    rw [hst, List.singleton_append] at stack
    exact ⟨QuietPrefix.step hn ((congrArg OpQuiet op).trans rfl), (Blanc.Lift.parentNext_context hn).1.trans hc,
      (List.cons.inj stack).2.symm, fun j => (congrArg (fun m => m.byteAt j) pop.memory_eq).trans (hm j),
      pop.world_eq.trans hw, (Blanc.Lift.parentNext_context hn).2.trans finished⟩
  cases hs with
  | callHalt _ checked op hn pop body =>
    cases Option.some.inj (checked.symm.trans found)
    obtain ⟨_, impossible⟩ := body.return_of_finished closure good (by rw [(enter hn pop op).2.2.2.2.2]; rfl)
    cases impossible
  | @callRet _ inner mid _ _ _ _ _ _ _ checked op hn pop body _ cont =>
    cases Option.some.inj (checked.symm.trans found)
    exact ⟨inner, mid, body, cont, enter hn pop op⟩

private def poolDeltaHelpers (i : Nat) : Bool := [129, 173, 193].contains i

/-- A call to `_accountPoolBalanceDelta` on a finished frame returns. -/
private theorem poolDelta_returns {call : Frame.Run.Node} {endN : Option Frame.Run.Node} {k : SFunc}
    {d : U256} {args : List U256} {ctx : CallContext} {mem : Memory} {w : World} {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert call (.callNext 157 k) endN) (hc : call.start.context = ctx)
    (hst : call.start.state.stack = d :: args) (hm : call.start.state.memory.ByteEq mem)
    (hw : call.start.state.world = w) (finished : call.exit = .ok (.finished out sf)) :
    ∃ inner mid, SFunc.RunSpine cert inner t_3652_c157 (some mid) ∧ SFunc.RunSpine cert mid k endN ∧
      QuietPrefix call inner ∧ inner.start.context = ctx ∧ inner.start.state.stack = args ∧
      inner.start.state.memory.ByteEq mem ∧ inner.start.state.world = w ∧
      inner.exit = .ok (.finished out sf) :=
  finished_callee (SFunc.returnTree_closed (entry := poolDeltaHelpers) (messages := true) (by decide +kernel))
    rfl (by decide +kernel) hs hc hst hm hw finished

/-- **The end of a swap on the actual spine.** Entered at `t_078f_c7` with the hook's delta and the
caller's on the stack, the key record at `keyPtr` and the hook's address word at `hookPtr`, a
finished frame runs with no further call to its `RETURN`, having posted both deltas. -/
theorem swapTail_posted {nd : Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {hookDelta callerDelta keyPtr hookPtr r0 : U256} {rest : List U256} {out : Bytes} {sf : Frame.State}
    (run : SFunc.RunSpine cert nd t_078f_c7 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = hookDelta :: callerDelta :: keyPtr :: Bytes.toU256 [0x07,0xa2] ::
      hookPtr :: Bytes.toU256 [32] :: r0 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (finished : nd.exit = .ok (.finished out sf))
    (keyLo : 64 ≤ keyPtr.toNat) (keyHi : keyPtr.toNat + 64 < 2 ^ 64) :
    ∃ last, QuietPrefix nd last ∧ SFunc.RunSpine cert last (.last .return_) none ∧
      SwapPosted ctx nd last W (M.wordAt hookPtr.toNat).toAddress (M.wordAt keyPtr.toNat)
        (M.wordAt (keyPtr.toNat + 32)) hookDelta callerDelta := by
  let hook := (M.wordAt hookPtr.toNat).toAddress
  let c0 := M.wordAt keyPtr.toNat
  let c1 := M.wordAt (keyPtr.toNat + 32)
  let G := ∃ last, QuietPrefix nd last ∧ SFunc.RunSpine cert last (.last .return_) none ∧
    SwapPosted ctx nd last W hook c0 c1 hookDelta callerDelta
  let : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  let R := WithQuietPrefix nd (fun _ _ => G)
  have exitAt {x : Frame.Run.Node} (path : QuietPrefix nd x) : x.exit = .ok (.finished out sf) := by
    obtain ⟨_, same, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine nd x).mpr (path.suffix.subset (spine_self_mem x))
    exact same.trans finished
  -- the caller's posting and the return, from the hook's part
  have callerPart {x : Frame.Run.Node} {a b : U256} {N : Memory}
      (hs : SFunc.RunSpine cert x t_0798_c8 none) (hc : x.start.context = ctx)
      (hst : x.start.state.stack = a :: b :: keyPtr :: Bytes.toU256 [0x07,0xa2] :: callerDelta ::
        Bytes.toU256 [32] :: r0 :: rest)
      (hm : x.start.state.memory.ByteEq N) (kept : ∀ j, 64 ≤ j → N.byteAt j = M.byteAt j)
      (hashed : ∀ n m, nd ∈ Frame.Run.spine n.run → m ∈ Frame.Run.spine x.run →
        (IsCallNode m || IsFinishNode m) = true →
        (deltaHigh hookDelta ≠ 0 → V4.deltaPre hook c0.toAddress ∈ V4.Proof.segPreN n m) ∧
        (deltaLow hookDelta ≠ 0 → V4.deltaPre hook c1.toAddress ∈ V4.Proof.segPreN n m))
      (steps : (deltaHigh hookDelta ≠ 0 → deltaSlotU256 hook.toU256 c0 ≠ countSlotU256) →
        (deltaLow hookDelta ≠ 0 → deltaSlotU256 hook.toU256 c1 ≠ countSlotU256) →
        ∃ w1, DonateTStoreStep ctx.recipient (deltaSlotU256 hook.toU256 c0) (deltaHigh hookDelta) W w1 ∧
          DonateTStoreStep ctx.recipient (deltaSlotU256 hook.toU256 c1) (deltaLow hookDelta) w1
            x.start.state.world) (toX : QuietPrefix nd x) : G := by
    have hw : x.start.state.world = x.start.state.world := rfl
    let Rx := WithQuietPrefix x (fun _ _ => G)
    refine (show Rx x none from ?_) (.refl x)
    dsimp only [t_0798_c8] at hs
    step_spine_all
    try norm_stack hst
    intro path
    obtain ⟨inner, mid, body, cont, enter, cx, args, mem1, world1, fin1⟩ :=
      poolDelta_returns hs hc hst hm hw (exitAt (toX.trans path))
    obtain ⟨midCtx, midStack, midMem, through, hash0, hash1, posted⟩ :=
      accountPoolDelta_posting (target := ctx.caller) body cx args mem1 world1 fin1 keyLo keyHi
    have word0 : N.wordAt keyPtr.toNat = c0 := Memory.wordAt_eq_of_agreeOn fun j lo _ => kept j (by omega)
    have word1 : N.wordAt (keyPtr.toNat + 32) = c1 := Memory.wordAt_eq_of_agreeOn fun j lo _ => kept j (by omega)
    rw [word0] at hash0 posted
    rw [word1] at hash1 posted
    have toInner := path.trans enter
    have toMid := toInner.trans through
    clear hs hc hst hm
    let Rm := WithQuietPrefix mid (fun _ _ => G)
    have final : Rm mid none := by
      have hs := cont
      have hc := midCtx
      have hst := midStack
      have hm := Memory.ByteEq.refl mid.start.state.memory
      have hw : mid.start.state.world = mid.start.state.world := rfl
      dsimp only [t_07a2_c8] at hs
      step_spine_all
      intro done
      refine ⟨_, toX.trans (toMid.trans done), hs, fun n inFrame bound => ?_, fun apart0 apart1 apart2 apart3 => ?_⟩
      · have atInner : inner ∈ Frame.Run.spine n.run :=
          mem_spine_trans inFrame ((toX.trans toInner).suffix.subset (spine_self_mem inner))
        obtain ⟨hook0, hook1⟩ := hashed n _ inFrame ((toMid.trans done).suffix.subset (spine_self_mem _)) bound
        exact ⟨hook0, hook1, fun nz => hash0 nz n _ atInner (done.suffix.subset (spine_self_mem _)) bound,
          fun nz => hash1 nz n _ atInner (done.suffix.subset (spine_self_mem _)) bound⟩
      · obtain ⟨w1, s0, s1⟩ := steps apart0 apart1
        obtain ⟨w3, s2, s3⟩ := posted apart2 apart3
        exact ⟨w1, _, w3, s0, s1, s2, hw ▸ s3⟩
    exact final (.refl mid)
  have reach : R nd none := by
    have hs := run
    dsimp only [t_078f_c7] at hs
    step_spine_all
    try norm_stack hst
    apply cpsStep_branch hs hc hst hm hw
    · intro x zero hs hc hst hm hw toX
      subst zero
      refine callerPart hs hc hst hm (fun _ _ => rfl)
        (fun _ _ _ _ _ => ⟨fun nz => (nz (by decide)).elim, fun nz => (nz (by decide)).elim⟩) (fun _ _ => ?_) toX
      rw [hw, show deltaHigh 0 = 0 by decide, show deltaLow 0 = 0 by decide]
      exact ⟨W, donate_tstore_step_refl _ _ _, donate_tstore_step_refl _ _ _⟩
    · intro x _ hs hc hst hm hw toX
      let Rx := WithQuietPrefix x (fun _ _ => G)
      refine (show Rx x none from ?_) (.refl x)
      dsimp only [t_07aa_c7] at hs
      step_spine_all
      try norm_stack hst
      intro path
      have target : (M.wordAt hookPtr.toNat).and (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]) = hook.toU256 :=
        mask160_and_toAddress_toU256 _
      rw [target] at hst
      obtain ⟨inner, mid, body, cont, enter, cx, args, mem1, world1, fin1⟩ :=
        poolDelta_returns hs hc hst hm hw (exitAt (toX.trans path))
      obtain ⟨midCtx, midStack, midMem, through, hash0, hash1, posted⟩ :=
        accountPoolDelta_posting (target := hook) body cx args mem1 world1 fin1 keyLo keyHi
      have toInner := toX.trans (path.trans enter)
      clear hs hc hst hm hw
      let Rm := WithQuietPrefix mid (fun _ _ => G)
      refine (show Rm mid none from ?_) (.refl mid)
      have hs := cont
      have hc := midCtx
      have hst := midStack
      have hm := Memory.ByteEq.refl mid.start.state.memory
      have hw : mid.start.state.world = mid.start.state.world := rfl
      dsimp only [t_07cc_c7] at hs
      step_spine_all
      apply cpsStep_jump (f := t_0798_c8) rfl hs hc hst hm hw
      intro y hs hc hst hm hw toY
      refine callerPart hs hc hst hm midMem (fun n m inFrame later bound => ?_) (fun apart0 apart1 => ?_)
        (toInner.trans (through.trans toY))
      · have atInner : inner ∈ Frame.Run.spine n.run :=
          mem_spine_trans inFrame (toInner.suffix.subset (spine_self_mem inner))
        have atMid : m ∈ Frame.Run.spine mid.run := mem_spine_trans (toY.suffix.subset (spine_self_mem y)) later
        exact ⟨fun nz => hash0 nz n m atInner atMid bound, fun nz => hash1 nz n m atInner atMid bound⟩
      · rw [hw]
        exact posted apart0 apart1
  exact reach (.refl nd)

end Blanc.Lift.UniswapV4.PoolManager
