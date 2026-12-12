import Blanc.Lift.GasWalk
import Blanc.Lift.ReturnDataStep
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerKit

/-! # Walking the position manager's handlers with a call's reply in hand

Row B2f of goal `blanc-uniswap-line-v1`. After the manager's `modifyLiquidity` `CALL`, a liquidity
handler reads the reply (`RETURNDATASIZE`, then a decode from the call's output window or after a
`RETURNDATACOPY`). `HandlerKit.EAhead` does not see the return-data buffer; this module adds a walk
that does:

* `RAhead F g S C out`: `EAhead F g S C`, given that the buffer is `out` (`WithReply out` over
  `EAhead`). It has the `SpineStep` and `SpineCut` instances (quiet steps keep the buffer:
  `returnData_of_quiet`), so `step_spine_all` and the generic `cpsPre_*` lemmas run on it;
  `cpsPre_returndatasize_reply` pushes `out.length` and `cpsPre_returndatacopy_reply` writes
  `out.sliceD o sz 0`.
* `SAhead.callR`: `SAhead.callE` whose continuation also gets, on a nonzero flag, the spawn of this
  node with result `.success out …`, and the output window holding `out.take os`, and goes on in
  `RAhead … out`.
* `RAhead.enterCall`: an internal helper entered with the reply in hand; `RAhead.drop`: back to a
  plain `EAhead` once the reply has been read.
* `reply_word`: the worked example: a `CALL`, `RETURNDATASIZE`, two `POP`s, a `RETURNDATACOPY` of
  the reply's first word to fresh memory and an `MLOAD` of it load `Bytes.toU256 (out.sliceD 0 32 0)`.

Contract-neutral.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.ReplyKit

open Jaune Blanc.Lift Blanc.Chain
open HandlerKit

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **`EAhead` with the return-data buffer known**: if the buffer at `nd` is `out`, every store and
spawn ahead of `nd` meets `S` and `C` (after the check's node `g`, calls allowed). -/
abbrev RAhead (F g : Frame.Run.Node) (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop)
    (out : Bytes) : Frame.Run.Node → Option Frame.Run.Node → Prop :=
  WithReply out (EAhead F g S C)

instance {out : Bytes} : SpineStep (RAhead F g S C out) := inferInstanceAs (SpineStep (WithReply out _))

instance {out : Bytes} : SpineCut (RAhead F g S C out) := inferInstanceAs (SpineCut (WithReply out _))

variable {out : Bytes} {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}

/-- Back to a plain walk once the reply has been read. -/
theorem RAhead.drop (h : EAhead F g S C nd endN) : RAhead F g S C out nd endN := WithReply.drop h

/-- `RAhead` does not depend on where the walk ends. -/
theorem RAhead.irr {e e' : Option Frame.Run.Node} (h : RAhead F g S C out nd e) :
    RAhead F g S C out nd e' := h

/-- Enter an internal helper with the reply in hand; the helper's body is walked from it too. -/
theorem RAhead.enterCall {idx : Nat} {gf : SFunc} {ctx : CallContext} {mem : Memory} {W : World}
    {d : U256} {rest : List U256} (found : c.prog[idx]? = some gf)
    (run : SFunc.RunPrefix c nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx ek, SFunc.RunPrefix c nx gf ek → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      (∀ mid, ek = some mid → SFunc.RunPrefix c mid f endN) → RAhead F g S C out nx ek) :
    RAhead F g S C out nd endN :=
  cpsPre_enterCall (R := RAhead F g S C out) (fun _ _ _ h => h) found run hc hst hm hw k

/-- **What a `CALL` hands the next node**: the next node runs the call's continuation in the same
context with the flag pushed and the output window written (`bytes`, at most `os` of them), and its
return-data buffer is some `out`; on a nonzero flag, `bytes = out.take os` and this node spawned a
child, with the data read from `mem`, whose result is `.success out …` with the resumed world. -/
theorem call_next {ctx : CallContext} {mem : Memory} {gas target value ii size oi os : U256}
    {rest : List U256} {nx : Frame.Run.Node} (hn : ctx.block.rules.stateGas = none)
    (hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .call)))
    (next : nd.parentNext = some nx)
    (step : NextOp.Run nd.start.context nd.start.state (.message .call) nx.start.state)
    (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem) :
    nx.start.context = ctx ∧ ∃ (flag : U256) (bytes out : Bytes),
      nx.start.state.stack = flag :: rest ∧ bytes.length ≤ os.toNat ∧
      nx.start.state.memory.ByteEq (mem.write oi.toNat bytes) ∧
      nx.start.state.machine.returnData = out ∧
      (flag ≠ 0 → bytes = out.take os.toNat ∧ ∃ s gasLeft meter sub trail, nodeSpawn nd = some s ∧
        s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 ∧
        s.result = .ok (.success out gasLeft meter nx.start.state.world sub trail)) := by
  have ctxEq := (parentNext_context next).1.trans hc
  have window : ∀ bs, nx.start.state.memory = (nd.start.state.memory.extends
      [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write oi.toNat bs →
      nx.start.state.memory.ByteEq (mem.write oi.toNat bs) := fun bs memory =>
    byteEq_of_eq memory (byteEq_write (fun j => (Memory.byteAt_extends _ _ j).trans (hm j)) _ _)
  refine ⟨ctxEq, ?_⟩
  rcases callNode_reply hop next (hc ▸ hn) hst with ⟨-, st, -⟩ |
      ⟨sp, r, spawn, result, rd, memory, ⟨-, st, -⟩ | ⟨gl, meter, sub, trail, hr, st⟩⟩
  · obtain ⟨-, bytes, len, memory⟩ := NextOp.call_run_effects hst step
    exact ⟨0, bytes, _, st, len, window bytes memory, rfl, fun h => (h rfl).elim⟩
  · exact ⟨0, r.output.take os.toNat, r.output, st, List.length_take_le _ _, window _ memory, rd,
      fun h => (h rfl).elim⟩
  · obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hop spawn
    have data := (message_step_spawn_eq_of_call hst (hc ▸ hn) actual).2.2.2.2.2.1
    refine ⟨1, r.output.take os.toNat, r.output, st, List.length_take_le _ _, window _ memory, rd,
      fun _ => ⟨rfl, sp, gl, meter, sub, trail, spawn,
        data.trans (Memory.read_eq_of_agreeOn (hm.agreeOn _ _)), ?_⟩⟩
    rw [result, ← hr]

/-- **Pass a `CALL` from the check's node, keeping its reply**: as `SAhead.callE`, and the
continuation also gets the return-data buffer `out` it goes on with (`RAhead … out`) and, on a
nonzero flag, that the bytes written to the output window are `out.take os` and that this node
spawned a child whose result is `.success out …` with the resumed world. -/
theorem SAhead.callR {ctx : CallContext} {mem : Memory} {gas target value ii size oi os : U256}
    {rest : List U256} (hn : ctx.block.rules.stateGas = none)
    (run : SFunc.RunPrefix c nd (.next (.message .call) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (atNode : Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g nd →
      ∀ s, nodeSpawn nd = some s → s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 →
        C nd s)
    (k : ∀ nx (flag : U256) (bytes out : Bytes), SFunc.RunPrefix c nx f endN →
      nx.start.context = ctx → nx.start.state.stack = flag :: rest → bytes.length ≤ os.toNat →
      nx.start.state.memory.ByteEq (mem.write oi.toNat bytes) →
      (flag ≠ 0 → bytes = out.take os.toNat ∧ ∃ s gasLeft meter sub trail, nodeSpawn nd = some s ∧
        s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 ∧ StaticPrefix g nd ∧
        s.result = .ok (.success out gasLeft meter nx.start.state.world sub trail)) →
      RAhead F g S C out nx endN) :
    SAhead F g S C nd endN := by
  intro loc pre
  have hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .call)) := by
    cases run with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  refine Ahead.message run ?_ ?_
  · intro s sp
    obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hop sp
    have data := (message_step_spawn_eq_of_call hst (hc ▸ hn) actual).2.2.2.2.2.1
    exact atNode loc pre s sp (data.trans (Memory.read_eq_of_agreeOn (hm.agreeOn _ _)))
  · intro nx next step tail
    have here := spine_mem_spine_trans pre.mem (mem_spine_of_parentNext next)
    obtain ⟨ctxEq, flag, bytes, out, st, len, window, rd, facts⟩ := call_next hn hop next step hc hst hm
    exact k nx flag bytes out tail ctxEq st len window
      (fun h => (facts h).imp_right fun ⟨s, gl, meter, sub, trail, sp, data, res⟩ =>
        ⟨s, gl, meter, sub, trail, sp, data, pre, res⟩) rd loc here
end

/-! ### A worked example -/

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
  {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}

/-- **A reply's first word, read back.** From a `CALL` node, a `RETURNDATASIZE` (pushing the
reply's length), two `POP`s, a `RETURNDATACOPY` of the reply's first 32 bytes to `d` and an
`MLOAD` at `d`: on the successful branch the loaded word is `Bytes.toU256 (out.sliceD 0 32 0)` for
the reply `out` of the child this node spawned. -/
theorem reply_word {ctx : CallContext} {mem : Memory} {gas target value ii size oi os d z w : U256}
    {rest : List U256} (hn : ctx.block.rules.stateGas = none)
    (run : SFunc.RunPrefix c nd (.next (.message .call) (.next (.plain .returndatasize)
      (.next (.plain .pop) (.next (.plain .pop) (.next (.plain .returndatacopy)
        (.next (.plain .mload) f)))))) endN)
    (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: d :: z :: w :: d :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hz : z.toNat = 0) (hw32 : w.toNat = 32)
    (atNode : Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g nd →
      ∀ s, nodeSpawn nd = some s → s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 →
        C nd s)
    (failed : ∀ nx, SFunc.RunPrefix c nx (.next (.plain .returndatasize) (.next (.plain .pop)
      (.next (.plain .pop) (.next (.plain .returndatacopy) (.next (.plain .mload) f))))) endN →
      nx.start.context = ctx → nx.start.state.stack = 0 :: d :: z :: w :: d :: rest →
      EAhead F g S C nx endN)
    (k : ∀ nx (out : Bytes) s gasLeft meter sub trail, nodeSpawn nd = some s →
      s.result = .ok (.success out gasLeft meter nx.start.state.world sub trail) →
      SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 (out.sliceD 0 32 0) :: rest → EAhead F g S C nx endN) :
    SAhead F g S C nd endN := by
  refine SAhead.callR hn run hc hst hm atNode ?_
  intro nx flag bytes out hs hc hst _ hm reply
  by_cases h0 : flag = 0
  · subst h0
    exact WithReply.drop (failed nx hs hc hst)
  obtain ⟨-, s, gasLeft, meter, sub, trail, spawn, -, -, result⟩ := reply h0
  have hw : nx.start.state.world = nx.start.state.world := rfl
  refine cpsPre_returndatasize_reply hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  refine cpsPre_pop (R := RAhead F g S C out) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  refine cpsPre_pop (R := RAhead F g S C out) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  refine cpsPre_returndatacopy_reply hs hc hst hm hw ?_
  intro nx hs hc hst _ hm hw
  refine cpsPre_mload (R := RAhead F g S C out) hs hc hst hm hw ?_
  intro nx hs hc hst _ kept
  refine RAhead.drop (k nx out s gasLeft meter sub trail spawn (by rw [kept]; exact result) hs hc ?_)
  have len : (out.sliceD 0 32 0).length = 32 := sliceD_length out 0 32
  rw [hst, hz, hw32, Memory.wordAt]
  nth_rw 2 [← len]
  rw [Memory.read_write_exact]

end

end Blanc.Lift.UniswapV4.PositionManager.ReplyKit
