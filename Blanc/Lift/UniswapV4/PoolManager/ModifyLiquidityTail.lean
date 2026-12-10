import Blanc.Lift.UniswapV4.PoolManager.AccountDeltaCall
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityDelta
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityReturn

/-!
# The end of `modifyLiquidity`: posting the hook's delta and the caller's, and the return

After `Hooks.afterModifyLiquidity` (`c167`) returns the caller's delta and the hook's, the
manager's `modifyLiquidity` posts the hook's delta to the hook when it is nonzero
(`t_184e_c21`, `t_186c_c21`, `t_1892_c21`), posts the caller's delta to the caller
(`t_1857_c22`), and returns the caller's delta and the fees accrued (`t_1860_c22`). This module
follows those blocks on the actual spine with `accountPoolDelta_posting`, and composes them with
the skipped after hook (`liquidity_afterSkip_walk`). It also records the node `pn` entering the
caller's posting block `t_1857_c22`: the hook's posting runs from the tail's world to `pn`'s, the
caller's from `pn`'s to the return's, and the return's output is the caller's delta and the fees
(`liquidityReturn_out`) whenever the free pointer leaves room (`ok`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- **What the end of a liquidity change posts.** From the world `W`, four checked `_accountDelta`
steps in order lead to the world of the node `last`: the hook's delta in the key's two
currencies, then the caller's (a zero amount is the step from a world to itself). Each nonzero
amount has its delta preimage hashed in every segment through `first` that ends at `last`. The
slot premises ask only that a nonzero amount's delta slot is not the count slot. The halves are
read as the manager posts them: the high half by an arithmetic shift, the low half by sign
extension.

`post` names the node `pn` between the two postings: it runs the caller's posting block
`t_1857_c22` in the context `ctx` with the fees word `fees` and the caller's delta on its stack,
the hook's two steps lead from `W` to its world and the caller's two from its world to `last`'s.
`returns`: under `ok` (the producer's condition that the free pointer leaves room for the
output), a finishing `last` returns the caller's delta followed by `fees`. -/
structure LiquidityPosted (ctx : CallContext) (first last : Frame.Run.Node) (W : World) (hook : Address)
    (c0 c1 hookDelta callerDelta fees : U256) (ok : Prop) : Prop where
  hashed : ∀ n, first ∈ Frame.Run.spine n.run → (IsCallNode last || IsFinishNode last) = true →
    (hookDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat ≠ 0 →
        V4.deltaPre hook c0.toAddress ∈ V4.Proof.segPreN n last) ∧
    ((Bytes.toU256 [15]).signextend hookDelta ≠ 0 → V4.deltaPre hook c1.toAddress ∈ V4.Proof.segPreN n last) ∧
    (callerDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat ≠ 0 →
        V4.deltaPre ctx.caller c0.toAddress ∈ V4.Proof.segPreN n last) ∧
    ((Bytes.toU256 [15]).signextend callerDelta ≠ 0 →
        V4.deltaPre ctx.caller c1.toAddress ∈ V4.Proof.segPreN n last)
  steps : (hookDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat ≠ 0 →
        deltaSlotU256 hook.toU256 c0 ≠ countSlotU256) →
    ((Bytes.toU256 [15]).signextend hookDelta ≠ 0 → deltaSlotU256 hook.toU256 c1 ≠ countSlotU256) →
    (callerDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat ≠ 0 →
        deltaSlotU256 ctx.caller.toU256 c0 ≠ countSlotU256) →
    ((Bytes.toU256 [15]).signextend callerDelta ≠ 0 → deltaSlotU256 ctx.caller.toU256 c1 ≠ countSlotU256) →
    ∃ w1 w2 w3,
      DonateTStoreStep ctx.recipient (deltaSlotU256 hook.toU256 c0)
        (hookDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat) W w1 ∧
      DonateTStoreStep ctx.recipient (deltaSlotU256 hook.toU256 c1) ((Bytes.toU256 [15]).signextend hookDelta) w1 w2 ∧
      DonateTStoreStep ctx.recipient (deltaSlotU256 ctx.caller.toU256 c0)
        (callerDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat) w2 w3 ∧
      DonateTStoreStep ctx.recipient (deltaSlotU256 ctx.caller.toU256 c1) ((Bytes.toU256 [15]).signextend callerDelta) w3
        last.start.state.world
  post : ∃ pn, QuietPrefix first pn ∧ QuietPrefix pn last ∧ SFunc.RunSpine cert pn t_1857_c22 none ∧
    pn.start.context = ctx ∧
    (∃ j s0 rest, pn.start.state.stack = j :: Nat.toU256 0xa0 :: Bytes.toU256 [0x18, 0x60] :: fees ::
      callerDelta :: Bytes.toU256 [0x40] :: s0 :: rest) ∧
    ((hookDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat ≠ 0 →
        deltaSlotU256 hook.toU256 c0 ≠ countSlotU256) →
      ((Bytes.toU256 [15]).signextend hookDelta ≠ 0 → deltaSlotU256 hook.toU256 c1 ≠ countSlotU256) →
      ∃ w1, DonateTStoreStep ctx.recipient (deltaSlotU256 hook.toU256 c0)
          (hookDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat) W w1 ∧
        DonateTStoreStep ctx.recipient (deltaSlotU256 hook.toU256 c1) ((Bytes.toU256 [15]).signextend hookDelta) w1
          pn.start.state.world) ∧
    ((callerDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat ≠ 0 →
        deltaSlotU256 ctx.caller.toU256 c0 ≠ countSlotU256) →
      ((Bytes.toU256 [15]).signextend callerDelta ≠ 0 → deltaSlotU256 ctx.caller.toU256 c1 ≠ countSlotU256) →
      ∃ w3, DonateTStoreStep ctx.recipient (deltaSlotU256 ctx.caller.toU256 c0)
          (callerDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat) pn.start.state.world w3 ∧
        DonateTStoreStep ctx.recipient (deltaSlotU256 ctx.caller.toU256 c1) ((Bytes.toU256 [15]).signextend callerDelta)
          w3 last.start.state.world)
  returns : ok → ∀ out sf, last.exit = .ok (.finished out sf) → out = callerDelta.toBytes ++ fees.toBytes

/-- A weaker producer condition. -/
theorem LiquidityPosted.weaken {ctx : CallContext} {first last : Frame.Run.Node} {W : World} {hook : Address}
    {c0 c1 hookDelta callerDelta fees : U256} {ok ok' : Prop}
    (h : LiquidityPosted ctx first last W hook c0 c1 hookDelta callerDelta fees ok) (imp : ok' → ok) :
    LiquidityPosted ctx first last W hook c0 c1 hookDelta callerDelta fees ok' :=
  ⟨h.hashed, h.steps, h.post, fun o => h.returns (imp o)⟩

/-- The free pointer at `0x40` of `M` leaves room for the two returned words. -/
def ReturnRoom (M : Memory) : Prop := ∃ P, M.wordAt 0x40 = Nat.toU256 P ∧ P + 64 < 2 ^ 256

private def liquidityPoolDeltaHelpers (i : Nat) : Bool := [129, 157, 173, 193].contains i

/-- A call to `_accountPoolBalanceDelta` on a finished frame returns. -/
private theorem liquidityPoolDelta_returns {call : Frame.Run.Node} {endN : Option Frame.Run.Node} {k : SFunc}
    {d : U256} {args : List U256} {ctx : CallContext} {mem : Memory} {w : World} {out : Bytes} {sf : Frame.State}
    (hs : SFunc.RunSpine cert call (.callNext 157 k) endN) (hc : call.start.context = ctx)
    (hst : call.start.state.stack = d :: args) (hm : call.start.state.memory.ByteEq mem)
    (hw : call.start.state.world = w) (finished : call.exit = .ok (.finished out sf)) :
    ∃ inner mid, SFunc.RunSpine cert inner t_3652_c157 (some mid) ∧ SFunc.RunSpine cert mid k endN ∧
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
  | callHalt _ found op hn pop body =>
    cases Option.some.inj (found.symm.trans (show cert.prog[157]? = some t_3652_c157 from rfl))
    obtain ⟨_, impossible⟩ := body.return_of_finished
      (SFunc.returnTree_closed (entry := liquidityPoolDeltaHelpers) (messages := true) (by decide +kernel))
      (by decide +kernel) (by rw [(enter hn pop op).2.2.2.2.2]; rfl)
    cases impossible
  | @callRet _ inner mid _ _ _ _ _ _ _ found op hn pop body _ cont =>
    cases Option.some.inj (found.symm.trans (show cert.prog[157]? = some t_3652_c157 from rfl))
    exact ⟨inner, mid, body, cont, enter hn pop op⟩

/-- **The end of a liquidity change on the actual spine.** Entered at `t_184e_c21` with the hook's
delta and the caller's on the stack and the key record at `0xa0` (its hook word at `0x120`), a
finished frame runs with no further call to its `RETURN`, having posted both deltas. -/
theorem liquidityTail_posted {nd : Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {hookDelta callerDelta fees s0 : U256} {rest : List U256} {out : Bytes} {sf : Frame.State}
    (run : SFunc.RunSpine cert nd t_184e_c21 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = hookDelta :: callerDelta :: Bytes.toU256 [0x18, 0x60] :: fees ::
      Nat.toU256 0xa0 :: Bytes.toU256 [0x40] :: s0 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (finished : nd.exit = .ok (.finished out sf)) :
    ∃ last, QuietPrefix nd last ∧ SFunc.RunSpine cert last (.last .return_) none ∧
      LiquidityPosted ctx nd last W (M.wordAt 0x120).toAddress (M.wordAt 0xa0) (M.wordAt 0xc0)
        hookDelta callerDelta fees (ReturnRoom M) := by
  let hook := (M.wordAt 0x120).toAddress
  let c0 := M.wordAt 0xa0
  let c1 := M.wordAt 0xc0
  have keyLo : 64 ≤ (Nat.toU256 0xa0).toNat := by decide
  have keyHi : (Nat.toU256 0xa0).toNat + 64 < 2 ^ 64 := by decide
  have key0 : (Nat.toU256 0xa0).toNat = 0xa0 := by decide
  have key1 : (Nat.toU256 0xa0).toNat + 32 = 0xc0 := by decide
  let G := ∃ last, QuietPrefix nd last ∧ SFunc.RunSpine cert last (.last .return_) none ∧
    LiquidityPosted ctx nd last W hook c0 c1 hookDelta callerDelta fees (ReturnRoom M)
  let : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  let R := WithQuietPrefix nd (fun _ _ => G)
  have exitAt {x : Frame.Run.Node} (path : QuietPrefix nd x) : x.exit = .ok (.finished out sf) := by
    obtain ⟨_, same, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine nd x).mpr (path.suffix.subset (spine_self_mem x))
    exact same.trans finished
  -- the caller's posting and the return, from the hook's part
  have callerPart {x : Frame.Run.Node} {j : U256} {N : Memory}
      (hs : SFunc.RunSpine cert x t_1857_c22 none) (hc : x.start.context = ctx)
      (hst : x.start.state.stack = j :: Nat.toU256 0xa0 :: Bytes.toU256 [0x18, 0x60] :: fees :: callerDelta ::
        Bytes.toU256 [0x40] :: s0 :: rest)
      (hm : x.start.state.memory.ByteEq N) (kept : ∀ j, 64 ≤ j → N.byteAt j = M.byteAt j)
      (hashed : ∀ n m, nd ∈ Frame.Run.spine n.run → m ∈ Frame.Run.spine x.run →
        (IsCallNode m || IsFinishNode m) = true →
        (hookDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat ≠ 0 →
          V4.deltaPre hook c0.toAddress ∈ V4.Proof.segPreN n m) ∧
        ((Bytes.toU256 [15]).signextend hookDelta ≠ 0 → V4.deltaPre hook c1.toAddress ∈ V4.Proof.segPreN n m))
      (steps : (hookDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat ≠ 0 →
          deltaSlotU256 hook.toU256 c0 ≠ countSlotU256) →
        ((Bytes.toU256 [15]).signextend hookDelta ≠ 0 → deltaSlotU256 hook.toU256 c1 ≠ countSlotU256) →
        ∃ w1, DonateTStoreStep ctx.recipient (deltaSlotU256 hook.toU256 c0)
            (hookDelta.arithmeticShiftRight (Bytes.toU256 [128]).toNat) W w1 ∧
          DonateTStoreStep ctx.recipient (deltaSlotU256 hook.toU256 c1) ((Bytes.toU256 [15]).signextend hookDelta) w1
            x.start.state.world) (toX : QuietPrefix nd x) : G := by
    have hw : x.start.state.world = x.start.state.world := rfl
    have xRun := hs
    have xStack := hst
    have xCtx := hc
    let Rx := WithQuietPrefix x (fun _ _ => G)
    refine (show Rx x none from ?_) (.refl x)
    dsimp only [t_1857_c22] at hs
    step_spine_all
    try norm_stack hst
    intro path
    obtain ⟨inner, mid, body, cont, enter, cx, args, mem1, world1, fin1⟩ :=
      liquidityPoolDelta_returns hs hc hst hm hw (exitAt (toX.trans path))
    obtain ⟨midCtx, midStack, midMem, through, hash0, hash1, posted⟩ :=
      accountPoolDelta_posting (target := ctx.caller) body cx args mem1 world1 fin1 keyLo keyHi
    have word0 : N.wordAt (Nat.toU256 0xa0).toNat = c0 := by
      rw [key0]; exact Memory.wordAt_eq_of_agreeOn fun j lo _ => kept j (by omega)
    have word1 : N.wordAt ((Nat.toU256 0xa0).toNat + 32) = c1 := by
      rw [key1]; exact Memory.wordAt_eq_of_agreeOn fun j lo _ => kept j (by omega)
    rw [word0] at hash0 posted
    rw [word1] at hash1 posted
    have toInner := path.trans enter
    have toMid := toInner.trans through
    have retMid : ReturnRoom M → ∀ out sf, mid.exit = .ok (.finished out sf) →
        out = callerDelta.toBytes ++ fees.toBytes := by
      rintro ⟨P, free, room⟩ out sf ex
      refine liquidityReturn_out (M := mid.start.state.memory) (P := P) cont
        (by rw [midStack]; rfl) (Memory.ByteEq.refl _) ?_ room ex
      rw [← free]
      exact Memory.wordAt_eq_of_agreeOn fun j lo _ => (midMem j (by omega)).trans (kept j (by omega))
    clear hs hc hst hm
    let Rm := WithQuietPrefix mid (fun _ _ => G)
    have final : Rm mid none := by
      have hs := cont
      have hc := midCtx
      have hst := midStack
      have hm := Memory.ByteEq.refl mid.start.state.memory
      have hw : mid.start.state.world = mid.start.state.world := rfl
      dsimp only [t_1860_c22] at hs
      step_spine_all
      intro done
      obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine mid _).mpr
        (done.suffix.subset (spine_self_mem _))
      refine ⟨_, toX.trans (toMid.trans done), hs, fun n inFrame bound => ?_, fun apart0 apart1 apart2 apart3 => ?_,
        ⟨x, toX, toMid.trans done, xRun, xCtx, ⟨j, s0, rest, xStack⟩, steps, fun apart2 apart3 => ?_⟩,
        fun room out sf ex => retMid room out sf (sameExit.symm.trans ex)⟩
      · have atInner : inner ∈ Frame.Run.spine n.run :=
          mem_spine_trans inFrame ((toX.trans toInner).suffix.subset (spine_self_mem inner))
        obtain ⟨hook0, hook1⟩ := hashed n _ inFrame ((toMid.trans done).suffix.subset (spine_self_mem _)) bound
        exact ⟨hook0, hook1, fun nz => hash0 nz n _ atInner (done.suffix.subset (spine_self_mem _)) bound,
          fun nz => hash1 nz n _ atInner (done.suffix.subset (spine_self_mem _)) bound⟩
      · obtain ⟨w1, s0, s1⟩ := steps apart0 apart1
        obtain ⟨w3, s2, s3⟩ := posted apart2 apart3
        exact ⟨w1, _, w3, s0, s1, s2, hw ▸ s3⟩
      · obtain ⟨w3, s2, s3⟩ := posted apart2 apart3
        exact ⟨w3, s2, hw ▸ s3⟩
    exact final (.refl mid)
  have reach : R nd none := by
    have hs := run
    dsimp only [t_184e_c21] at hs
    step_spine_all
    try norm_stack hst
    apply cpsStep_branch hs hc hst hm hw
    · intro x zero hs hc hst hm hw toX
      subst zero
      refine callerPart hs hc hst hm (fun _ _ => rfl)
        (fun _ _ _ _ _ => ⟨fun nz => (nz (by decide)).elim, fun nz => (nz (by decide)).elim⟩) (fun _ _ => ?_) toX
      rw [hw, show (0 : U256).arithmeticShiftRight (Bytes.toU256 [128]).toNat = 0 by decide,
        show (Bytes.toU256 [15]).signextend (0 : U256) = 0 by decide]
      exact ⟨W, donate_tstore_step_refl _ _ _, donate_tstore_step_refl _ _ _⟩
    · intro x _ hs hc hst hm hw toX
      let Rx := WithQuietPrefix x (fun _ _ => G)
      refine (show Rx x none from ?_) (.refl x)
      dsimp only [t_186c_c21] at hs
      step_spine_all
      try norm_stack hst
      intro path
      rw [show (Nat.toU256 0xa0 + Bytes.toU256 [0x80]).toNat = 0x120 by decide] at hst
      have target : (M.wordAt 0x120).and (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]) = hook.toU256 :=
        mask160_and_toAddress_toU256 _
      rw [target] at hst
      obtain ⟨inner, mid, body, cont, enter, cx, args, mem1, world1, fin1⟩ :=
        liquidityPoolDelta_returns hs hc hst hm hw (exitAt (toX.trans path))
      obtain ⟨midCtx, midStack, midMem, through, hash0, hash1, posted⟩ :=
        accountPoolDelta_posting (target := hook) body cx args mem1 world1 fin1 keyLo keyHi
      rw [key1] at hash1 posted
      rw [key0] at hash0 posted
      have toInner := toX.trans (path.trans enter)
      clear hs hc hst hm hw
      let Rm := WithQuietPrefix mid (fun _ _ => G)
      refine (show Rm mid none from ?_) (.refl mid)
      have hs := cont
      have hc := midCtx
      have hst := midStack
      have hm := Memory.ByteEq.refl mid.start.state.memory
      have hw : mid.start.state.world = mid.start.state.world := rfl
      dsimp only [t_1892_c21] at hs
      step_spine_all
      apply cpsStep_jump (f := t_1857_c22) rfl hs hc hst hm hw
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

/-- A node of a finished frame's spine has the frame's finished exit. -/
theorem exit_of_spine_finished {F nd : Frame.Run.Node} (finish : Frame.rawFinished F.exit = true)
    (loc : Frame.Run.spine nd.run <:+ Frame.Run.spine F.run) :
    ∃ out sf, nd.exit = .ok (.finished out sf) := by
  obtain ⟨_, same, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F nd).mpr (loc.subset (spine_self_mem nd))
  rw [same]
  revert finish
  cases F.exit with
  | error => intro h; cases h
  | ok e => cases e with
    | finished out sf => exact fun _ => ⟨out, sf, rfl⟩
    | _ => intro h; cases h

/-- A node that halts is the only node of its spine. -/
theorem spine_of_runSpine_last {nd : Frame.Run.Node} {l : HaltOp}
    (hs : SFunc.RunSpine cert nd (.last l) none) : Frame.Run.spine nd.run = [nd] := by
  cases hs with
  | last _ _ hpn _ => exact spine_of_parentNext_none hpn

/-- **The end of a liquidity change, toward the segment's end.** A walk located at `t_184e_c21`
toward a call or finish `m` of the frame reaches `m` at the frame's `RETURN`, having posted the
hook's delta and the caller's from the node it starts at. -/
theorem liquidityTail_toFinish {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {M : Memory}
    {W : World} {hookDelta callerDelta fees s0 : U256} {rest : List U256}
    (finish : Frame.rawFinished F.exit = true)
    (hs : SFunc.RunSpine cert nd t_184e_c21 none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = hookDelta :: callerDelta :: Bytes.toU256 [0x18, 0x60] :: fees ::
      Nat.toU256 0xa0 :: Bytes.toU256 [0x40] :: s0 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ first, QuietPrefix F first → QuietPrefix F m → SFunc.RunSpine cert m (.last .return_) none →
      LiquidityPosted ctx first m W (M.wordAt 0x120).toAddress (M.wordAt 0xa0) (M.wordAt 0xc0)
        hookDelta callerDelta fees (ReturnRoom M) → G) :
    SwapInputWalk F m G nd none := by
  intro pre loc ahead bound
  obtain ⟨_, _, fin⟩ := exit_of_spine_finished finish loc
  obtain ⟨last, q, ret, posted⟩ := liquidityTail_posted hs hc hst hm hw fin
  have atLast := q.boundary ahead bound
  rw [spine_of_runSpine_last ret] at atLast
  cases List.mem_singleton.mp atLast
  exact k nd pre (pre.trans q) ret posted

/-- **A skipped after hook, then the end of a liquidity change.** From the internal call to
`Hooks.afterModifyLiquidity` (`c167`) when the hook is the caller or lacks the after flag, a walk
toward a call or finish `m` reaches `m` at the frame's `RETURN`, having posted a zero hook delta
and the caller's delta `delta`. -/
theorem liquidityAfterSkip_toFinish {F m nd : Frame.Run.Node} {G : Prop} {ctx : CallContext} {M : Memory}
    {W : World} {d hooks delta fees off len ret fees' s0 : U256} {rest : List U256}
    (finish : Frame.rawFinished F.exit = true)
    (hs : SFunc.RunSpine cert nd (.callNext 167 t_184e_c21) none) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: hooks.and mask160W :: Nat.toU256 0xa0 :: Nat.toU256 0x140 :: delta ::
      fees :: off :: len :: ret :: Bytes.toU256 [0x18, 0x60] :: fees' :: Nat.toU256 0xa0 :: Bytes.toU256 [0x40] ::
      s0 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (skip : ctx.caller.toU256 = hooks.and mask160W ∨
      (hooks.and mask160W).and (liquidityAfterFlag (M.wordAt 0x180)) = 0)
    (k : ∀ first, QuietPrefix F first → QuietPrefix F m → SFunc.RunSpine cert m (.last .return_) none →
      LiquidityPosted ctx first m W (M.wordAt 0x120).toAddress (M.wordAt 0xa0) (M.wordAt 0xc0) 0 delta fees'
        (ReturnRoom M) → G) :
    SwapInputWalk F m G nd none := by
  intro pre
  have quiet : OpQuiet nd.start.getOp = true := by
    change OpQuiet (nd.start.context.code.getOp nd.start.pc) = true
    cases hs with
    | callHalt _ _ hop _ _ _ | callRet _ _ _ hop _ _ _ _ _ => rw [hop]; rfl
  refine BeforeBoundary.enterCall (show cert.prog[167]? = some t_385b_c167 from rfl) hs ?_
  intro inner _ ek hn pb body cont
  have st := pb.stack_eq
  rw [hst, List.singleton_append] at st
  refine liquidity_afterSkip_walk ek body ((Blanc.Lift.parentNext_context hn).1.trans hc) (List.cons.inj st).2.symm
    (fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hm j)) (pb.world_eq.trans hw) skip ?_
    (pre.trans (QuietPrefix.step hn quiet))
  intro mid he cx st' mem w
  exact liquidityTail_toFinish finish (cont mid he) cx st' mem w k

end Blanc.Lift.UniswapV4.PoolManager

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie accountDelta_keyWalk accountDelta_sum_walk)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- Skip the after-removal hook and return the caller delta and a zero hook delta. -/
theorem after_removal_skip_forward {s : Frame.State} {m : Memory} {G c : Nat}
    {rawHooks delta fees off len : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [rawHooks.and mask160W, 0xa0, 0x140, delta, fees, off, len, 0x184e,
      0x1860, fees, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (paid : m.size = 896)
    (other : ctx.caller.toU256 ≠ rawHooks.and mask160W)
    (nonpositive : (m.wordAt 0x180).toInt ≤ 0)
    (disabled : (rawHooks.and mask160W).and 0x100 = 0)
    (gas : c + 155 ≤ G)
    (k : ∀ t, Sh W t [0, delta, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda] m G (c + 155) →
      Reach ⟨0x184e, ctx, t⟩ P) :
    Reach ⟨0x385b, ctx, s⟩ P := by
  let hooks := rawHooks.and mask160W
  let d := m.wordAt 0x180
  have push0 := (forks_opcodes _ fork).1
  have hookAgain : hooks.and mask160W = hooks := mask160_twice rawHooks
  have callerFlag : U256.eqCheck ctx.caller.toU256 hooks = 0 := U256.eqCheck_eq_zero_iff.mpr other
  have removalFlag : U256.sgtCheck d 0 = 0 := by
    apply U256.sgtCheck_eq_zero_iff.mpr
    change ¬ 0 < d.toInt
    exact Int.not_lt.mpr nonpositive
  have load : Bytes.toU256 (Array.sliceD m.data (U256.toNat 0x180) 32 0) = d := by
    change Bytes.toU256 (Array.sliceD m.data 0x180 32 0) = m.wordAt 0x180
    rw [← read_fst]; rfl
  refine h.jumpdest hc (pc := 0x385b) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc 3 (pc := 0x385c)
    (S' := [fees, 0xa0, 0x140, delta, hooks, off, len, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 4) (by omega) fun _ h4 => ?_
  refine h4.swap hc 5 (pc := 0x385d)
    (S' := [len, 0xa0, 0x140, delta, hooks, off, fees, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 7) (by omega) fun _ h7 => ?_
  refine h7.swap hc 0 (pc := 0x385e)
    (S' := [0xa0, len, 0x140, delta, hooks, off, fees, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 10) (by omega) fun _ h10 => ?_
  refine h10.swap hc 1 (pc := 0x385f)
    (S' := [0x140, len, 0xa0, delta, hooks, off, fees, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 13) (by omega) fun _ h13 => ?_
  refine h13.swap hc 2 (pc := 0x3860)
    (S' := [delta, len, 0xa0, 0x140, hooks, off, fees, 0x184e, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 16) (by omega) fun _ h16 => ?_
  refine h16.swap hc 6 (pc := 0x3861)
    (S' := [0x184e, len, 0xa0, 0x140, hooks, off, fees, delta, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 19) (by omega) fun _ h19 => ?_
  refine h19.swap hc 4 (pc := 0x3862)
    (S' := [off, len, 0xa0, 0x140, hooks, 0x184e, fees, delta, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 22) (by omega) fun _ h22 => ?_
  refine h22.push0 hc (pc := 0x3863) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by change 13 < 1024; decide)
    (c + 24) (by omega) fun _ h24 => ?_
  refine h24.swap hc 6 (pc := 0x3864)
    (S' := [fees, off, len, 0xa0, 0x140, hooks, 0x184e, 0, delta, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 27) (by omega) fun _ h27 => ?_
  refine h27.push hc (pc := 0x3865)
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 14 < 1024; decide) mask160W
    (c + 30) rfl (by omega) fun _ h30 => ?_
  refine h30.dup hc 6 (v := hooks) rfl (pc := 0x387a) (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide)
    (c + 33) (by omega) fun _ h33 => ?_
  refine h33.bin hc (pc := 0x387b) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) hooks hookAgain
    (c + 36) (by omega) fun _ h36 => ?_
  refine h36.caller hc (pc := 0x387c) (nextAt_trie (by decide +kernel)) (by omega) (by change 15 < 1024; decide)
    (c + 38) (by omega) fun _ h38 => ?_
  refine h38.bin hc (pc := 0x387d) (op := .eq) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) 0 callerFlag
    (c + 41) (by omega) fun _ h41 => ?_
  refine h41.push hc (pc := 0x387e) [0x39, 0xac] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 15 < 1024; decide) 0x39ac
    (c + 44) rfl (by omega) fun _ h44 => ?_
  refine h44.jumpi_fall hc (pc := 0x3881) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 54) (by omega) fun _ h54 => ?_
  refine h54.dup hc 8 (v := delta) rfl (pc := 0x3882) (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide)
    (c + 57) (by omega) fun _ h57 => ?_
  refine h57.push0 hc (pc := 0x3883) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by change 15 < 1024; decide)
    (c + 59) (by omega) fun _ h59 => ?_
  refine h59.push hc (pc := 0x3884) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 16 < 1024; decide) 0x40
    (c + 62) rfl (by omega) fun _ h62 => ?_
  refine h62.dup hc 7 (v := 0x140) rfl (pc := 0x3886) (nextAt_trie (by decide +kernel))
    (by omega) (by change 17 < 1024; decide)
    (c + 65) (by omega) fun _ h65 => ?_
  refine h65.bin hc (pc := 0x3887) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 16 < 1024; decide) 0x180 (by decide)
    (c + 68) (by omega) fun _ h68 => ?_
  refine h68.mload hc (pc := 0x3888) (nextAt_trie (by decide +kernel))
    (by
      change memorySizeAfterAccess m.size 0x180 32 = m.size
      rw [paid]; decide) (by omega) (by change 16 < 1024; decide) d load
    (c + 71) (by omega) fun _ h71 => ?_
  refine h71.bin hc (pc := 0x3889) (op := .sgt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) 0 removalFlag
    (c + 74) (by omega) fun _ h74 => ?_
  refine h74.push0 hc (pc := 0x388a) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by change 16 < 1024; decide)
    (c + 76) (by omega) fun _ h76 => ?_
  refine h76.bin hc (pc := 0x388b) (op := .eq) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) 1 (by decide)
    (c + 79) (by omega) fun _ h79 => ?_
  refine h79.push hc (pc := 0x388c) [0x39, 0x3b] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 16 < 1024; decide) 0x393b
    (c + 82) rfl (by omega) fun _ h82 => ?_
  refine h82.jumpi_taken hc (pc := 0x388f) (jumpAt_trie (by decide +kernel)) (by decide)
    (by decide +kernel) (by omega) 0x393b
    (c + 92) rfl (by omega) fun _ h92 => ?_
  refine h92.jumpdest hc (pc := 0x393b) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 93) (by omega) fun _ h93 => ?_
  refine h93.swap hc 5 (pc := 0x393c)
    (S' := [hooks, fees, off, len, 0xa0, 0x140, delta, 0x184e, 0, delta, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 96) (by omega) fun _ h96 => ?_
  refine h96.swap hc 4 (pc := 0x393d)
    (S' := [0x140, fees, off, len, 0xa0, hooks, delta, 0x184e, 0, delta, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 99) (by omega) fun _ h99 => ?_
  refine h99.swap hc 3 (pc := 0x393e)
    (S' := [0xa0, fees, off, len, 0x140, hooks, delta, 0x184e, 0, delta, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 102) (by omega) fun _ h102 => ?_
  refine h102.swap hc 2 (pc := 0x393f)
    (S' := [len, fees, off, 0xa0, 0x140, hooks, delta, 0x184e, 0, delta, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 105) (by omega) fun _ h105 => ?_
  refine h105.swap hc 1 (pc := 0x3940)
    (S' := [off, fees, len, 0xa0, 0x140, hooks, delta, 0x184e, 0, delta, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 108) (by omega) fun _ h108 => ?_
  refine h108.swap hc 0 (pc := 0x3941)
    (S' := [fees, off, len, 0xa0, 0x140, hooks, delta, 0x184e, 0, delta, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 111) (by omega) fun _ h111 => ?_
  refine h111.push hc (pc := 0x3942) [0x01, 0x00] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 15 < 1024; decide) 0x0100
    (c + 114) rfl (by omega) fun _ h114 => ?_
  refine h114.dup hc 6 (v := hooks) rfl (pc := 0x3945) (nextAt_trie (by decide +kernel))
    (by omega) (by change 16 < 1024; decide)
    (c + 117) (by omega) fun _ h117 => ?_
  refine h117.bin hc (pc := 0x3946) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) 0 disabled
    (c + 120) (by omega) fun _ h120 => ?_
  refine h120.push hc (pc := 0x3947) [0x39, 0x53] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 16 < 1024; decide) 0x3953
    (c + 123) rfl (by omega) fun _ h123 => ?_
  refine h123.jumpi_fall hc (pc := 0x394a) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 133) (by omega) fun _ h133 => ?_
  refine h133.pop hc (pc := 0x394b) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 135) (by omega) fun _ h135 => ?_
  refine h135.pop hc (pc := 0x394c) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 137) (by omega) fun _ h137 => ?_
  refine h137.pop hc (pc := 0x394d) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 139) (by omega) fun _ h139 => ?_
  refine h139.pop hc (pc := 0x394e) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 141) (by omega) fun _ h141 => ?_
  refine h141.pop hc (pc := 0x394f) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 143) (by omega) fun _ h143 => ?_
  refine h143.pop hc (pc := 0x3950) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 145) (by omega) fun _ h145 => ?_
  refine h145.pop hc (pc := 0x3951) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 147) (by omega) fun _ h147 => ?_
  exact h147.jump hc (pc := 0x3952) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x184e
    (c + 155) rfl (by omega) k

/-- A zero hook delta skips the hook posting and enters the caller posting wrapper. -/
theorem after_skip_caller_post_forward {s : Frame.State} {m : Memory} {G c : Nat}
    {delta fees : U256}
    (hc : ctx.code = code)
    (h : Sh W s [0, delta, 0x1860, fees, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (gas : c + 48 ≤ G)
    (k : ∀ t, Sh W t [0xa0, delta, ctx.caller.toU256, 0x1860, fees, delta, 0x40,
      0x5a6bcfda] m G (c + 48) → Reach ⟨0x3652, ctx, t⟩ P) :
    Reach ⟨0x184e, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x184e) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.dup hc 0 (v := 0) rfl (pc := 0x184f) (nextAt_trie (by decide +kernel))
    (by omega) (by change 7 < 1024; decide)
    (c + 4) (by omega) fun _ h4 => ?_
  refine h4.swap hc 4 (pc := 0x1850)
    (S' := [0xa0, 0, delta, 0x1860, fees, 0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 7) (by omega) fun _ h7 => ?_
  refine h7.swap hc 1 (pc := 0x1851)
    (S' := [delta, 0, 0xa0, 0x1860, fees, 0, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 10) (by omega) fun _ h10 => ?_
  refine h10.swap hc 4 (pc := 0x1852)
    (S' := [0, 0, 0xa0, 0x1860, fees, delta, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 13) (by omega) fun _ h13 => ?_
  refine h13.push hc (pc := 0x1853) [0x18, 0x6c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 8 < 1024; decide) 0x186c
    (c + 16) rfl (by omega) fun _ h16 => ?_
  refine h16.jumpi_fall hc (pc := 0x1856) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 26) (by omega) fun _ h26 => ?_
  refine h26.jumpdest hc (pc := 0x1857) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 27) (by omega) fun _ h27 => ?_
  refine h27.pop hc (pc := 0x1858) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 29) (by omega) fun _ h29 => ?_
  refine h29.dup hc 3 (v := delta) rfl (pc := 0x1859) (nextAt_trie (by decide +kernel))
    (by omega) (by change 6 < 1024; decide)
    (c + 32) (by omega) fun _ h32 => ?_
  refine h32.caller hc (pc := 0x185a) (nextAt_trie (by decide +kernel)) (by omega) (by change 7 < 1024; decide)
    (c + 34) (by omega) fun _ h34 => ?_
  refine h34.swap hc 1 (pc := 0x185b)
    (S' := [0xa0, delta, ctx.caller.toU256, 0x1860, fees, delta, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega)
    (c + 37) (by omega) fun _ h37 => ?_
  refine h37.push hc (pc := 0x185c) [0x36, 0x52] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 8 < 1024; decide) 0x3652
    (c + 40) rfl (by omega) fun _ h40 => ?_
  exact h40.jump hc (pc := 0x185f) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x3652
    (c + 48) rfl (by omega) k

/-- From the ordinary no-after-removal-hook entry through the caller posting dispatch. -/
theorem after_removal_skip_to_post {s : Frame.State} {m : Memory} {G c : Nat}
    {rawHooks delta fees off len : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [rawHooks.and mask160W, 0xa0, 0x140, delta, fees, off, len, 0x184e,
      0x1860, fees, 0xa0, 0x40, 0x5a6bcfda] m G c)
    (paid : m.size = 896)
    (other : ctx.caller.toU256 ≠ rawHooks.and mask160W)
    (nonpositive : (m.wordAt 0x180).toInt ≤ 0)
    (disabled : (rawHooks.and mask160W).and 0x100 = 0)
    (gas : c + 203 ≤ G)
    (k : ∀ t, Sh W t [0xa0, delta, ctx.caller.toU256, 0x1860, fees, delta, 0x40,
      0x5a6bcfda] m G (c + 203) → Reach ⟨0x3652, ctx, t⟩ P) :
    Reach ⟨0x385b, ctx, s⟩ P := by
  refine after_removal_skip_forward hc fork h paid other nonpositive disabled (by omega) fun _ skipped => ?_
  refine after_skip_caller_post_forward hc skipped (by omega) fun t posted => ?_
  exact k t (posted.regas (G' := G) (c' := c + 203) (by omega) (by omega))

/-- Read currency0 and open the first caller-accounting leg with the high signed delta lane. -/
theorem callerDelta_first {s : Frame.State} {m : Memory} {G c : Nat} {delta fees target : U256}
    (R : Req ctx)
    (h : Sh W s [0xa0, delta, target, 0x1860, fees, delta, 0x40, 0x5a6bcfda] m G c)
    (paid : m.size = 896) (gas : c + 60 ≤ G)
    (k : ∀ t, Sh W t [(m.wordAt 0xa0).and mask160W, delta.arithmeticShiftRight 128, target, 0x3681,
        0xa0, 0x20, mask160W, delta, target, 0x31a1, 0x1860, fees, delta, 0x40, 0x5a6bcfda]
      m G (c + 60) → Reach ⟨0x30f0, ctx, t⟩ P) :
    Reach ⟨0x3652, ctx, s⟩ P := by
  let currency0 := m.wordAt 0xa0
  let high := delta.arithmeticShiftRight 128
  refine h.jumpdest R.code (pc := 0x3652) (jumpAt_trie (by decide +kernel)) (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap R.code (pc := 0x3653) 0 (S' := [delta, 0xa0, target, 0x1860, fees, delta, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push R.code (pc := 0x3654) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 8 < 1024; decide) mask160W
    (c + 7) rfl (by omega) fun _ h7 => ?_
  refine h7.push R.code (pc := 0x3669) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 9 < 1024; decide) 0x20
    (c + 10) rfl (by omega) fun _ h10 => ?_
  refine h10.push R.code (pc := 0x366b) [0x31, 0xa1] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 10 < 1024; decide) 0x31a1
    (c + 13) rfl (by omega) fun _ h13 => ?_
  refine h13.swap R.code (pc := 0x366e) 4 (S' := [target, 0x20, mask160W, delta, 0xa0, 0x31a1, 0x1860, fees, delta, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 16) (by omega) fun _ h16 => ?_
  refine h16.swap R.code (pc := 0x366f) 3 (S' := [0xa0, 0x20, mask160W, delta, target, 0x31a1, 0x1860, fees, delta, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 19) (by omega) fun _ h19 => ?_
  refine h19.push R.code (pc := 0x3670) [0x36, 0x81] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 11 < 1024; decide) 0x3681
    (c + 22) rfl (by omega) fun _ h22 => ?_
  refine h22.dup R.code (pc := 0x3673) 5 (v := target) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change 12 < 1024; decide) (c + 25) (by omega) fun _ h25 => ?_
  refine h25.dup R.code (pc := 0x3674) 4 (v := mask160W) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change 13 < 1024; decide) (c + 28) (by omega) fun _ h28 => ?_
  refine h28.dup R.code (pc := 0x3675) 3 (v := 0xa0) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change 14 < 1024; decide) (c + 31) (by omega) fun _ h31 => ?_
  refine h31.mload R.code (pc := 0x3676) (nextAt_trie (by decide +kernel)) (by rw [paid]; decide)
    (by omega) (by change 14 < 1024; decide) currency0 rfl (c + 34) (by omega) fun _ h34 => ?_
  refine h34.bin R.code (pc := 0x3677) (op := .and) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change 13 < 1024; decide) (currency0.and mask160W) rfl (c + 37) (by omega) fun _ h37 => ?_
  refine h37.dup R.code (pc := 0x3678) 6 (v := delta) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change 14 < 1024; decide) (c + 40) (by omega) fun _ h40 => ?_
  refine h40.push R.code (pc := 0x3679) [0x80] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 15 < 1024; decide) 0x80
    (c + 43) rfl (by omega) fun _ h43 => ?_
  refine h43.sar R.code (pc := 0x367b) (nextAt_trie (by decide +kernel)) (forks_opcodes _ R.fork).2
    (by omega) (by change 14 < 1024; decide) high rfl (c + 46) (by omega) fun _ h46 => ?_
  refine h46.swap R.code (pc := 0x367c) 0 (S' := [(currency0.and mask160W), high, target, 0x3681, 0xa0, 0x20, mask160W, delta, target, 0x31a1, 0x1860, fees, delta, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 49) (by omega) fun _ h49 => ?_
  refine h49.push R.code (pc := 0x367d) [0x30, 0xf0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 15 < 1024; decide) 0x30f0
    (c + 52) rfl (by omega) fun _ h52 => ?_
  exact h52.jump R.code (pc := 0x3680) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x30f0 (c + 60) rfl (by omega) k

/-- Read currency1 in the first leg's continuation and open the low signed delta leg. -/
theorem callerDelta_second {s : Frame.State} {m : Memory} {G c : Nat} {delta fees target : U256}
    (R : Req ctx)
    (h : Sh W s [0xa0, 0x20, mask160W, delta, target, 0x31a1, 0x1860, fees, delta, 0x40, 0x5a6bcfda]
      m G c)
    (paid : m.size = 896) (gas : c + 35 ≤ G)
    (k : ∀ t, Sh W t [(m.wordAt 0xc0).and mask160W, U256.signextend 0xf delta, target, 0x31a1,
        0x1860, fees, delta, 0x40, 0x5a6bcfda] m G (c + 35) → Reach ⟨0x30f0, ctx, t⟩ P) :
    Reach ⟨0x3681, ctx, s⟩ P := by
  let currency1 := m.wordAt 0xc0
  let low := U256.signextend 0xf delta
  refine h.jumpdest R.code (pc := 0x3681) (jumpAt_trie (by decide +kernel)) (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.bin R.code (pc := 0x3682) (op := .add) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change 9 < 1024; decide) 0xc0 rfl (c + 4) (by omega) fun _ h4 => ?_
  refine h4.mload R.code (pc := 0x3683) (nextAt_trie (by decide +kernel)) (by rw [paid]; decide)
    (by omega) (by change 9 < 1024; decide) currency1 rfl (c + 7) (by omega) fun _ h7 => ?_
  refine h7.bin R.code (pc := 0x3684) (op := .and) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change 8 < 1024; decide) (currency1.and mask160W) rfl (c + 10) (by omega) fun _ h10 => ?_
  refine h10.swap R.code (pc := 0x3685) 0 (S' := [delta, (currency1.and mask160W), target, 0x31a1, 0x1860, fees, delta, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 13) (by omega) fun _ h13 => ?_
  refine h13.push R.code (pc := 0x3686) [0x0f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 9 < 1024; decide) 0xf
    (c + 16) rfl (by omega) fun _ h16 => ?_
  refine h16.binLow R.code (pc := 0x3688) (op := .signextend) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by change 8 < 1024; decide) low rfl (c + 21) (by omega) fun _ h21 => ?_
  refine h21.swap R.code (pc := 0x3689) 0 (S' := [(currency1.and mask160W), low, target, 0x31a1, 0x1860, fees, delta, 0x40, 0x5a6bcfda]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 24) (by omega) fun _ h24 => ?_
  refine h24.push R.code (pc := 0x368a) [0x30, 0xf0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change 9 < 1024; decide) 0x30f0
    (c + 27) rfl (by omega) fun _ h27 => ?_
  exact h27.jump R.code (pc := 0x368d) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x30f0 (c + 35) rfl (by omega) k

/-- The second accounting leg returns through the shared jump thunk to the ABI encoder. -/
theorem callerDelta_toReturn {s : Frame.State} {m : Memory} {G c : Nat} {delta fees : U256}
    (R : Req ctx) (h : Sh W s [0x1860, fees, delta, 0x40, 0x5a6bcfda] m G c)
    (gas : c + 9 ≤ G)
    (k : ∀ t, Sh W t [fees, delta, 0x40, 0x5a6bcfda] m G (c + 9) → Reach ⟨0x1860, ctx, t⟩ P) :
    Reach ⟨0x31a1, ctx, s⟩ P := by
  refine h.jumpdest R.code (pc := 0x31a1) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  exact h1.jump R.code (pc := 0x31a2) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x1860 (c + 9) rfl (by omega) k

/-- Load the old transient delta and enter the checked signed addition. -/
theorem accountDelta_readWalk {s : Frame.State} {m : Memory} {G c : Nat}
    {key delta ret : U256} {S : List U256} (R : Req ctx)
    (h : Sh W s (key :: delta :: ret :: S) m G c) (gas : c + 124 ≤ G)
    (room : S.length + 8 < 1024)
    (k : ∀ t, let old := tget W ctx key
      Sh W t (old :: delta :: 0x3132 :: key :: old :: ret :: S) m G (c + 124) →
      Reach ⟨0x3b29, ctx, t⟩ P) :
    Reach ⟨0x3126, ctx, s⟩ P := by
  have hc := R.code
  have transient := (forks_access _ R.fork).1
  let old := tget W ctx key
  refine h.jumpdest hc (pc := 0x3126) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x3127) [0x31, 0x32]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x3132 (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.dup hc (pc := 0x312a) 1 (v := key) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.tload hc (pc := 0x312b) (nextAt_trie (by decide +kernel)) transient
    (by omega) (by simp only [List.length_cons]; omega) (c + 107) (by omega) fun _ h107 => ?_
  refine h107.swap hc (pc := 0x312c) 2 (S' := delta :: 0x3132 :: key :: old :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 110) (by omega) fun _ h110 => ?_
  refine h110.dup hc (pc := 0x312d) 3 (v := old) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 113) (by omega) fun _ h113 => ?_
  refine h113.push hc (pc := 0x312e) [0x3b, 0x29]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x3b29 (c + 116) rfl (by omega) fun _ h116 => ?_
  exact h116.jump hc (pc := 0x3131) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x3b29 (c + 124) rfl (by omega) k

/-- The spent gas from the checked-sum return at `0x3132` to the account-delta return address. -/
def accountDeltaCountGas (old sum : U256) : Nat :=
  if sum = 0 then 343 else if old = 0 then 358 else 145

/-- The delta is written first. If the count moves, its load reads the resulting world. -/
def accountDeltaCountWorld (W : World) (ctx : CallContext) (key old sum : U256) : World :=
  let posted := tstoreWorld W ctx.recipient key sum
  let count := tget posted ctx countSlotU256
  if sum = 0 then
    tstoreWorld posted ctx.recipient countSlotU256 (count + U256.max)
  else if old = 0 then
    tstoreWorld posted ctx.recipient countSlotU256 (count + 1)
  else
    posted

/-- Write the checked sum, execute the deployed count branch, and return from the account-delta
update. The previous delta word is the one held on the input stack. -/
theorem accountDelta_countWalk {s : Frame.State} {m : Memory} {G c : Nat}
    {key old sum ret : U256} {S : List U256} (R : Req ctx)
    (h : Sh W s (sum :: key :: old :: ret :: S) m G c)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : c + accountDeltaCountGas old sum ≤ G) (room : S.length + 5 < 1024)
    (k : ∀ t, Sh (accountDeltaCountWorld W ctx key old sum) t S m G
      (c + accountDeltaCountGas old sum) → Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x3132, ctx, s⟩ P := by
  have hc := R.code
  have transient := (forks_access _ R.fork).1
  let posted := tstoreWorld W ctx.recipient key sum
  let count := tget posted ctx countSlotU256
  have commonGas : c + 145 ≤ G := by
    unfold accountDeltaCountGas at gas
    split at gas
    · omega
    · split at gas <;> omega
  refine h.jumpdest hc (pc := 0x3132) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.dup hc 0 (v := sum) rfl (pc := 0x3133) (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 4 < 1024; omega)
    (c + 4) (by omega) fun _ h4 => ?_
  refine h4.swap hc 1 (S' := key :: sum :: sum :: old :: ret :: S) rfl
    (pc := 0x3134) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 7) (by omega) fun _ h7 => ?_
  refine h7.tstore hc (pc := 0x3135) (nextAt_trie (by decide +kernel)) transient R.notStatic
    (by omega) (c + 107) (by omega) fun _ h107 => ?_
  refine h107.push hc (pc := 0x3136) [0x31, 0xa3] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change S.length + 3 < 1024; omega)
    0x31a3 (c + 110) rfl (by omega) fun _ h110 => ?_
  by_cases cleared : sum = 0
  · simp only [accountDeltaCountGas, accountDeltaCountWorld, ite_eq_left cleared] at gas k
    refine (h110.snd_eq cleared).jumpi_fall hc (pc := 0x3139) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 120) (by omega) fun _ h120 => ?_
    refine h120.pop hc (pc := 0x313a) (nextAt_trie (by decide +kernel)) (by omega)
      (c + 122) (by omega) fun _ h122 => ?_
    refine h122.push hc (pc := 0x313b) (List.replicate 32 0xff) (by decide)
      (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change S.length + 1 < 1024; omega)
      U256.max (c + 125) (by decide +kernel) (by omega) fun _ h125 => ?_
    refine h125.push hc (pc := 0x315c) [0x7d, 0x4b, 0x31, 0x64, 0xc6, 0xe4, 0x5b, 0x97, 0xe7, 0xd8, 0x7b, 0x71, 0x25, 0xa4,
      0x4c, 0x58, 0x28, 0xd0, 0x05, 0xaf, 0x88, 0xf9, 0xd7, 0x51, 0xcf, 0xd7, 0x87, 0x29,
      0xc5, 0xd9, 0x9a, 0x0b]
      (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega)
      (by change S.length + 2 < 1024; omega)
      countSlotU256 (c + 128) rfl (by omega) fun _ h128 => ?_
    refine h128.tload hc (pc := 0x317d) (nextAt_trie (by decide +kernel)) transient (by omega)
      (by change S.length + 2 < 1024; omega)
      (c + 228) (by omega) fun _ h228 => ?_
    refine h228.bin hc (pc := 0x317e) (op := .add) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by change S.length + 1 < 1024; omega)
      (count + U256.max) rfl (c + 231) (by omega) fun _ h231 => ?_
    refine h231.push hc (pc := 0x317f) [0x7d, 0x4b, 0x31, 0x64, 0xc6, 0xe4, 0x5b, 0x97, 0xe7, 0xd8, 0x7b, 0x71, 0x25, 0xa4,
      0x4c, 0x58, 0x28, 0xd0, 0x05, 0xaf, 0x88, 0xf9, 0xd7, 0x51, 0xcf, 0xd7, 0x87, 0x29,
      0xc5, 0xd9, 0x9a, 0x0b]
      (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega)
      (by change S.length + 2 < 1024; omega)
      countSlotU256 (c + 234) rfl (by omega) fun _ h234 => ?_
    refine h234.tstore hc (pc := 0x31a0) (nextAt_trie (by decide +kernel)) transient R.notStatic
      (by omega) (c + 334) (by omega) fun _ h334 => ?_
    refine h334.jumpdest hc (pc := 0x31a1) (jumpAt_trie (by decide +kernel)) (by omega)
      (c + 335) (by omega) fun _ h335 => ?_
    exact h335.jump hc (pc := 0x31a2) (jumpAt_trie (by decide +kernel)) dest (by omega)
      ret.toNat (c + 343) rfl (by omega) k
  · simp only [accountDeltaCountGas, accountDeltaCountWorld, ite_eq_right cleared] at gas k
    refine h110.jumpi_taken hc (pc := 0x3139) (jumpAt_trie (by decide +kernel)) cleared
      (by decide +kernel) (by omega) 0x31a3 (c + 120) rfl (by omega) fun _ h120 => ?_
    refine h120.jumpdest hc (pc := 0x31a3) (jumpAt_trie (by decide +kernel)) (by omega)
      (c + 121) (by omega) fun _ h121 => ?_
    refine h121.un hc (pc := 0x31a4) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by change S.length + 1 < 1024; omega) (U256.eqCheck old 0) rfl
      (c + 124) (by omega) fun _ h124 => ?_
    refine h124.push hc (pc := 0x31a5) [0x31, 0xaa] (by decide)
      (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change S.length + 2 < 1024; omega)
      0x31aa (c + 127) rfl (by omega) fun _ h127 => ?_
    by_cases fresh : old = 0
    · simp only [ite_eq_left fresh] at gas k
      have takeBranch : U256.eqCheck old 0 ≠ 0 := U256.eqCheck_ne_zero_iff.mpr fresh
      refine h127.jumpi_taken hc (pc := 0x31a8) (jumpAt_trie (by decide +kernel)) takeBranch
        (by decide +kernel) (by omega) 0x31aa (c + 137) rfl (by omega) fun _ h137 => ?_
      refine h137.jumpdest hc (pc := 0x31aa) (jumpAt_trie (by decide +kernel)) (by omega)
        (c + 138) (by omega) fun _ h138 => ?_
      refine h138.push hc (pc := 0x31ab) [0x01] (by decide)
        (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by change S.length + 1 < 1024; omega)
        1 (c + 141) rfl (by omega) fun _ h141 => ?_
      refine h141.push hc (pc := 0x31ad) [0x7d, 0x4b, 0x31, 0x64, 0xc6, 0xe4, 0x5b, 0x97, 0xe7, 0xd8, 0x7b, 0x71, 0x25, 0xa4,
      0x4c, 0x58, 0x28, 0xd0, 0x05, 0xaf, 0x88, 0xf9, 0xd7, 0x51, 0xcf, 0xd7, 0x87, 0x29,
      0xc5, 0xd9, 0x9a, 0x0b]
        (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega)
        (by change S.length + 2 < 1024; omega)
        countSlotU256 (c + 144) rfl (by omega) fun _ h144 => ?_
      refine h144.tload hc (pc := 0x31ce) (nextAt_trie (by decide +kernel)) transient (by omega)
        (by change S.length + 2 < 1024; omega)
        (c + 244) (by omega) fun _ h244 => ?_
      refine h244.bin hc (pc := 0x31cf) (op := .add) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change S.length + 1 < 1024; omega)
        (count + 1) rfl (c + 247) (by omega) fun _ h247 => ?_
      refine h247.push hc (pc := 0x31d0) [0x7d, 0x4b, 0x31, 0x64, 0xc6, 0xe4, 0x5b, 0x97, 0xe7, 0xd8, 0x7b, 0x71, 0x25, 0xa4,
      0x4c, 0x58, 0x28, 0xd0, 0x05, 0xaf, 0x88, 0xf9, 0xd7, 0x51, 0xcf, 0xd7, 0x87, 0x29,
      0xc5, 0xd9, 0x9a, 0x0b]
        (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega)
        (by change S.length + 2 < 1024; omega)
        countSlotU256 (c + 250) rfl (by omega) fun _ h250 => ?_
      refine h250.tstore hc (pc := 0x31f1) (nextAt_trie (by decide +kernel)) transient R.notStatic
        (by omega) (c + 350) (by omega) fun _ h350 => ?_
      exact h350.jump hc (pc := 0x31f2) (jumpAt_trie (by decide +kernel)) dest (by omega)
        ret.toNat (c + 358) rfl (by omega) k
    · simp only [ite_eq_right fresh] at gas k
      have fall : U256.eqCheck old 0 = 0 := U256.eqCheck_eq_zero_iff.mpr fresh
      refine (h127.snd_eq fall).jumpi_fall hc (pc := 0x31a8) (jumpAt_trie (by decide +kernel))
        (by omega) (c + 137) (by omega) fun _ h137 => ?_
      exact h137.jump hc (pc := 0x31a9) (jumpAt_trie (by decide +kernel)) dest (by omega)
        ret.toNat (c + 145) rfl (by omega) k

private theorem accountDelta_zeroWalk {s : Frame.State} {m : Memory} {G c : Nat}
    {currency delta target ret : U256} {S : List U256} (R : Req ctx)
    (h : Sh W s (currency :: delta :: target :: ret :: S) m G c)
    (zero : U256.signextend 0xf delta = 0) (dest : jumpdestOk code ret.toNat = true)
    (gas : c + 52 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t, Sh W t S m G (c + 52) → Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨0x30f0, ctx, s⟩ P := by
  refine h.jumpdest R.code (pc := 0x30f0) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap R.code (pc := 0x30f1) 1 (S' := target :: delta :: currency :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.swap R.code (pc := 0x30f2) 0 (S' := delta :: target :: currency :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.push R.code (pc := 0x30f3) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 4 < 1024; omega) 0xf
    (c + 10) rfl (by omega) fun _ h10 => ?_
  refine h10.binLow R.code (pc := 0x30f5) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 3 < 1024; omega) 0 zero (c + 15) (by omega) fun _ h15 => ?_
  refine h15.swap R.code (pc := 0x30f6) 1 (S' := currency :: target :: 0 :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 18) (by omega) fun _ h18 => ?_
  refine h18.dup R.code (pc := 0x30f7) 2 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 4 < 1024; omega) (c + 21) (by omega) fun _ h21 => ?_
  refine h21.un R.code (pc := 0x30f8) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change S.length + 4 < 1024; omega) 1 (by decide) (c + 24) (by omega) fun _ h24 => ?_
  refine h24.push R.code (pc := 0x30f9) [0x31, 0xf3] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change S.length + 5 < 1024; omega) 0x31f3
    (c + 27) rfl (by omega) fun _ h27 => ?_
  refine h27.jumpi_taken R.code (pc := 0x30fc) (jumpAt_trie (by decide +kernel))
    (by decide) (by decide +kernel) (by omega) 0x31f3 (c + 37) rfl (by omega) fun _ h37 => ?_
  refine h37.jumpdest R.code (pc := 0x31f3) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 38) (by omega) fun _ h38 => ?_
  refine h38.pop R.code (pc := 0x31f4) (nextAt_trie (by decide +kernel))
    (by omega) (c + 40) (by omega) fun _ h40 => ?_
  refine h40.pop R.code (pc := 0x31f5) (nextAt_trie (by decide +kernel))
    (by omega) (c + 42) (by omega) fun _ h42 => ?_
  refine h42.pop R.code (pc := 0x31f6) (nextAt_trie (by decide +kernel))
    (by omega) (c + 44) (by omega) fun _ h44 => ?_
  exact h44.jump R.code (pc := 0x31f7) (jumpAt_trie (by decide +kernel)) dest
    (by omega) ret.toNat (c + 52) rfl (by omega) k

/-- The accounting leg uses two scratch words only on a nonzero signed delta. -/
def accountDeltaMemory (m : Memory) (target currency signed : U256) : Memory :=
  if signed = 0 then m else
    (m.write 0 (target.and mask160).toBytes).write 32 (currency.and mask160).toBytes

/-- The exact world committed by a returning account-delta leg. -/
def accountDeltaWorld (W : World) (ctx : CallContext) (key signed : U256) : World :=
  let old := tget W ctx key
  if signed = 0 then W else accountDeltaCountWorld W ctx key old (old + signed)

/-- The exact gas charge of a returning account-delta leg. -/
def accountDeltaGas (old signed : U256) : Nat :=
  if signed = 0 then 52 else 338 + accountDeltaCountGas old (old + signed)

private theorem accountDelta_nonzeroWalk {s : Frame.State} {m : Memory} {G c : Nat}
    {currency delta target ret : U256} {S : List U256} (R : Req ctx)
    (h : Sh W s (currency :: delta :: target :: ret :: S) m G c)
    (aligned : 32 ∣ m.size) (paid : 64 ≤ m.size) (dest : jumpdestOk code ret.toNat = true)
    (room : S.length + 16 < 1024) :
    let signed := U256.signextend 0xf delta
    let key := deltaSlotU256 target currency
    let old := tget W ctx key
    let sum := old + signed
    let charge := 338 + accountDeltaCountGas old sum
    signed ≠ 0 → old.sltCheck 0 = sum.sltCheck signed → c + charge ≤ G →
    (∀ t, Sh (accountDeltaCountWorld W ctx key old sum) t S
      ((m.write 0 (target.and mask160).toBytes).write 32 (currency.and mask160).toBytes) G (c + charge) →
      Reach ⟨ret.toNat, ctx, t⟩ P) → Reach ⟨0x30f0, ctx, s⟩ P := by
  intro signed key old sum charge nonzero guard gas k
  dsimp only [charge] at gas
  have keyPath := accountDelta_keyWalk R.code R.fork h nonzero aligned paid (by omega) (by omega)
  refine keyPath.trans ?_
  rintro ⟨pc, context, state⟩ ⟨pcEq, contextEq, _, _, ready⟩
  change pc = 0x3126 at pcEq
  change context = ctx at contextEq
  subst pc
  subst context
  refine accountDelta_readWalk R ready (by omega) (by omega) fun _ loaded => ?_
  refine accountDelta_sum_walk R.code (forks_opcodes _ R.fork).1 loaded guard
    (by omega) (by simp only [List.length_cons]; omega) fun _ checked => ?_
  have countEntry := checked.regas (G' := G) (c' := c + 338) (by omega) (by omega)
  refine accountDelta_countWalk (key := key) (old := old) (sum := sum) R countEntry dest
    (by omega) (by omega) fun t done => ?_
  exact k t (done.regas (G' := G) (c' := c + charge) (by dsimp only [charge]; omega)
    (by dsimp only [charge]; omega))

/-- Walk one deployed caller delta posting, including the zero-delta bypass and exact
sequential updates of the delta and count in transient storage. -/
theorem accountDelta_walk {s : Frame.State} {m : Memory} {G c : Nat}
    {currency delta target ret : U256} {S : List U256} (R : Req ctx)
    (h : Sh W s (currency :: delta :: target :: ret :: S) m G c)
    (aligned : 32 ∣ m.size) (paid : 64 ≤ m.size) (dest : jumpdestOk code ret.toNat = true)
    (room : S.length + 16 < 1024) :
    let signed := U256.signextend 0xf delta
    let key := deltaSlotU256 target currency
    let old := tget W ctx key
    (signed ≠ 0 → old.sltCheck 0 = (old + signed).sltCheck signed) →
    c + accountDeltaGas old signed ≤ G →
    (∀ t, Sh (accountDeltaWorld W ctx key signed) t S (accountDeltaMemory m target currency signed)
      G (c + accountDeltaGas old signed) → Reach ⟨ret.toNat, ctx, t⟩ P) →
    Reach ⟨0x30f0, ctx, s⟩ P := by
  intro signed key old guard gas k
  by_cases zero : signed = 0
  · simp only [accountDeltaWorld, accountDeltaMemory, accountDeltaGas, ite_eq_left zero] at gas k
    exact accountDelta_zeroWalk R h zero dest gas (by omega) k
  · simp only [accountDeltaWorld, accountDeltaMemory, accountDeltaGas, ite_eq_right zero] at gas k
    exact accountDelta_nonzeroWalk R h aligned paid dest room zero (guard zero) gas k

private theorem accountDeltaMemory_keeps_paid {m : Memory} (paid : m.size = 896)
    (target currency signed : U256) :
    (accountDeltaMemory m target currency signed).size = 896 ∧
      ∀ i : Nat, 64 ≤ i → (accountDeltaMemory m target currency signed).wordAt i = m.wordAt i := by
  by_cases zero : signed = 0
  · unfold accountDeltaMemory
    rw [ite_eq_left zero]
    exact ⟨paid, fun _ _ => rfl⟩
  · simp only [accountDeltaMemory, ite_eq_right zero]
    have firstPaid : (m.write 0 (target.and mask160).toBytes).size = 896 :=
      (size_mstore paid (by decide) 0 (target.and mask160)).trans (by decide)
    refine ⟨(size_mstore firstPaid (by decide) 32 (currency.and mask160)).trans (by decide), ?_⟩
    intro i outside
    exact (wordAt_mstore_ne _ i 32 _ (Or.inl outside)).trans
      (wordAt_mstore_ne _ i 0 _ (Or.inl (by omega)))

private theorem callerDelta_key_mask (target currency : U256) :
    deltaSlotU256 target (currency.and mask160W) = deltaSlotU256 target currency := by
  change deltaSlotU256 target (currency &&& mask160) = _
  unfold deltaSlotU256
  rw [show (currency &&& mask160) &&& mask160 = currency &&& mask160 from mask160_twice currency]

/-- Posting both deltas and returning the result makes no calls. -/
theorem callerDelta_finishKeeps {ctx : CallContext} {W : World} {s : Frame.State} {m : Memory}
    {G c : Nat} {delta fees : U256} (R : Req ctx)
    (h : Sh W s [0xa0, delta, ctx.caller.toU256, 0x1860, fees, delta, 0x40, 0x5a6bcfda] m G c)
    (paid : m.size = 896) (free : m.wordAt 0x40 = 0x300) :
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (m.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (m.wordAt 0xc0)
    let w1 := accountDeltaWorld W ctx key0 high
    let w2 := accountDeltaWorld w1 ctx key1 low
    let old0 := tget W ctx key0
    let old1 := tget w1 ctx key1
    let charge := 132 + accountDeltaGas old0 high + accountDeltaGas old1 low
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    c + charge ≤ G →
    ∃ out, RunKeeps ⟨0x3652, ctx, s⟩ (.ok (.finished (delta.toBytes ++ fees.toBytes) out))
      (Blanc.Chain.CallView.CallsAre · []) ∧
      out.world = w2 ∧ out.machine.gasLeft = G - (c + charge) := by
  intro high low key0 key1 w1 w2 old0 old1 charge guard0 guard1 gas
  let target := ctx.caller.toU256
  let currency0 := (m.wordAt 0xa0).and mask160W
  let currency1 := (m.wordAt 0xc0).and mask160W
  let m1 := accountDeltaMemory m target currency0 high
  let m2 := accountDeltaMemory m1 target currency1 low
  let g0 := accountDeltaGas old0 high
  let g1 := accountDeltaGas old1 low
  change c + (132 + g0 + g1) ≤ G at gas
  have highSigned : U256.signextend 0xf high = high := signextend_sar128 delta
  have lowSigned : U256.signextend 0xf low = low := signextend_15_idem delta
  have key0Mask : deltaSlotU256 target currency0 = key0 :=
    callerDelta_key_mask target (m.wordAt 0xa0)
  have key1Mask : deltaSlotU256 target currency1 = key1 :=
    callerDelta_key_mask target (m.wordAt 0xc0)
  obtain ⟨paid1, keep1⟩ : m1.size = 896 ∧ ∀ i : Nat, 64 ≤ i → m1.wordAt i = m.wordAt i :=
    accountDeltaMemory_keeps_paid paid target currency0 high
  obtain ⟨paid2, keep2⟩ : m2.size = 896 ∧ ∀ i : Nat, 64 ≤ i → m2.wordAt i = m1.wordAt i :=
    accountDeltaMemory_keeps_paid paid1 target currency1 low
  have currency1Same : m1.wordAt 0xc0 = m.wordAt 0xc0 := keep1 0xc0 (by decide)
  have free2 : m2.wordAt 0x40 = 0x300 :=
    (keep2 0x40 (by decide)).trans ((keep1 0x40 (by decide)).trans free)
  have aligned0 : 32 ∣ m.size := by rw [paid]; decide
  have aligned1 : 32 ∣ m1.size := by rw [paid1]; decide
  have scratch0 : 64 ≤ m.size := by omega
  have scratch1 : 64 ≤ m1.size := by omega
  have path : Reach ⟨0x3652, ctx, s⟩ (fun t => t.pc = 0x1860 ∧ t.context = ctx ∧
      Sh w2 t.state [fees, delta, 0x40, 0x5a6bcfda] m2 G (c + 104 + g0 + g1)) := by
    refine callerDelta_first R h paid (by omega) fun _ atFirst => ?_
    change Sh W _ [currency0, high, target, 0x3681, 0xa0, 0x20, mask160W, delta, target, 0x31a1,
      0x1860, fees, delta, 0x40, 0x5a6bcfda] m G (c + 60) at atFirst
    refine accountDelta_walk R atFirst aligned0 scratch0 (by decide +kernel)
      (by change 11 + 16 < 1024; decide) ?_ ?_ ?_
    · simpa only [highSigned, key0Mask] using guard0
    · simp only [highSigned, key0Mask]
      change c + 60 + g0 ≤ G
      omega
    · intro _ firstDone
      simp only [highSigned, key0Mask] at firstDone
      change Sh w1 _ [0xa0, 0x20, mask160W, delta, target, 0x31a1, 0x1860, fees, delta, 0x40,
        0x5a6bcfda] m1 G (c + 60 + g0) at firstDone
      refine callerDelta_second R firstDone paid1 (by omega) fun _ atSecond => ?_
      change Sh w1 _ [(m1.wordAt 0xc0).and mask160W, low, target, 0x31a1, 0x1860, fees, delta,
        0x40, 0x5a6bcfda] m1 G (c + 60 + g0 + 35) at atSecond
      rw [currency1Same] at atSecond
      change Sh w1 _ [currency1, low, target, 0x31a1, 0x1860, fees, delta, 0x40, 0x5a6bcfda]
        m1 G (c + 60 + g0 + 35) at atSecond
      refine accountDelta_walk R atSecond aligned1 scratch1 (by decide +kernel)
        (by change 5 + 16 < 1024; decide) ?_ ?_ ?_
      · simpa only [lowSigned, key1Mask] using guard1
      · simp only [lowSigned, key1Mask]
        change c + 60 + g0 + 35 + g1 ≤ G
        omega
      · intro _ secondDone
        simp only [lowSigned, key1Mask] at secondDone
        change Sh w2 _ [0x1860, fees, delta, 0x40, 0x5a6bcfda]
          m2 G (c + 60 + g0 + 35 + g1) at secondDone
        refine callerDelta_toReturn R secondDone (by omega) fun _ beforeReturn => ?_
        exact Reach.here ⟨rfl, rfl,
          beforeReturn.regas (G' := G) (c' := c + 104 + g0 + g1) (by omega) (by omega)⟩
  obtain ⟨⟨pc, actual, state⟩, ⟨beforeReturnRun⟩, atReturn, sameContext, ready⟩ := path
  change pc = 0x1860 at atReturn
  change actual = ctx at sameContext
  subst pc
  subst actual
  obtain ⟨out, tail, world, left⟩ := modifyReturn_finishKeeps R ready paid2 free2 (by omega)
  have spent : c + 104 + g0 + g1 + 28 = c + charge := by
    change c + 104 + g0 + g1 + 28 = c + (132 + g0 + g1)
    omega
  exact ⟨out, RunKeeps.prefix beforeReturnRun tail, world, by rw [left, spent]⟩

/-- The two caller delta legs and the deployed raw modification RETURN. The low leg's old word is
read from the high leg's result world. The returned bytes and remaining gas are exact. -/
theorem callerDelta_finish {ctx : CallContext} {W : World} {s : Frame.State} {m : Memory}
    {G c : Nat} {delta fees : U256} (R : Req ctx)
    (h : Sh W s [0xa0, delta, ctx.caller.toU256, 0x1860, fees, delta, 0x40, 0x5a6bcfda] m G c)
    (paid : m.size = 896) (free : m.wordAt 0x40 = 0x300) :
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := deltaSlotU256 ctx.caller.toU256 (m.wordAt 0xa0)
    let key1 := deltaSlotU256 ctx.caller.toU256 (m.wordAt 0xc0)
    let w1 := accountDeltaWorld W ctx key0 high
    let w2 := accountDeltaWorld w1 ctx key1 low
    let old0 := tget W ctx key0
    let old1 := tget w1 ctx key1
    let charge := 132 + accountDeltaGas old0 high + accountDeltaGas old1 low
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    c + charge ≤ G →
    ∃ out, Nonempty (Frame.Run ⟨0x3652, ctx, s⟩
        (.exit (.ok (.finished (delta.toBytes ++ fees.toBytes) out)))) ∧
      out.world = w2 ∧ out.machine.gasLeft = G - (c + charge) := by
  intro high low key0 key1 w1 w2 old0 old1 charge guard0 guard1 gas
  obtain ⟨out, run, world, left⟩ := callerDelta_finishKeeps R h paid free guard0 guard1 gas
  exact ⟨out, run.nonempty, world, left⟩

private theorem takeCount_zeroAdd (x : U256) : 0 + x = x :=
  (U256.add_comm (xs := 0) (ys := x)).trans (U256.add_zero x)

/-- One initially empty delta slot contributes one to the deployed count precisely
when the amount posted to it is nonzero. -/
private theorem takeCount_postFromEmpty (W : World) (ctx : CallContext) {key delta : U256}
    (distinct : key ≠ countSlotU256) (empty : tget W ctx key = 0) :
    let posted := accountDeltaWorld W ctx key delta
    tget posted ctx key = delta ∧
    tget posted ctx countSlotU256 = tget W ctx countSlotU256 + (if delta = 0 then 0 else 1) ∧
    ∀ slot, slot ≠ key → slot ≠ countSlotU256 → tget posted ctx slot = tget W ctx slot := by
  have writes : accountDeltaWorld W ctx key delta =
      if delta = 0 then W else
        let credited := tstoreWorld W ctx.recipient key delta
        tstoreWorld credited ctx.recipient countSlotU256 (tget credited ctx countSlotU256 + 1) := by
    by_cases zero : delta = 0
    · simp only [accountDeltaWorld, ite_eq_left zero]
    · simp only [accountDeltaWorld, accountDeltaCountWorld, empty, takeCount_zeroAdd, ite_eq_right zero]
      exact ite_eq_left True.intro
  dsimp only
  rw [writes]
  exact GasUnlock.creditEmptySlot_words W ctx.recipient distinct empty

/-- The two actual accountDelta postings for the equal-fees modification yield
both credits and the sum of their contributions to `NonzeroDeltaCount`.
The keys are the two exact bytecode keys, with separation given as a premise. -/
theorem equalFees_postedWords (W : World) (ctx : CallContext) {key0 key1 high low : U256}
    (keys : key0 ≠ key1) (firstKey : key0 ≠ countSlotU256) (secondKey : key1 ≠ countSlotU256)
    (old0 : tget W ctx key0 = 0) (old1 : tget W ctx key1 = 0)
    (oldCount : tget W ctx countSlotU256 = 0) :
    let W1 := accountDeltaWorld W ctx key0 high
    let W2 := accountDeltaWorld W1 ctx key1 low
    tget W2 ctx key0 = high ∧ tget W2 ctx key1 = low ∧
      tget W2 ctx countSlotU256 = ((if high = 0 then 0 else 1) + (if low = 0 then 0 else 1)) := by
  intro W1 W2
  obtain ⟨highCredit, firstCount, firstOther⟩ := takeCount_postFromEmpty (delta := high) W ctx firstKey old0
  have nextEmpty : tget W1 ctx key1 = 0 := (firstOther key1 keys.symm secondKey).trans old1
  obtain ⟨lowCredit, secondCount, secondOther⟩ := takeCount_postFromEmpty (delta := low) W1 ctx secondKey nextEmpty
  refine ⟨(secondOther key0 keys firstKey).trans highCredit, lowCredit, ?_⟩
  change tget (accountDeltaWorld W1 ctx key1 low) ctx countSlotU256 = _
  rw [secondCount]
  change tget (accountDeltaWorld W ctx key0 high) ctx countSlotU256 + _ = _
  rw [firstCount, oldCount, takeCount_zeroAdd]

end Blanc.Lift.UniswapV4.PoolManager.GasModify
