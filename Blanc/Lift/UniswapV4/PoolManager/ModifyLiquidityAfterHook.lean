import Blanc.Lift.UniswapV4.PoolManager.LiquidityAfterPacket
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityFinish
import Blanc.Lift.UniswapV4.PoolManager.SwapHookCall
import Blanc.Lift.UniswapV4.PoolManager.SwapHookPacket
import Blanc.Lift.UniswapV4.PoolManager.SwapAfterPacket

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- An internal call whose caller's run returns: the callee's run and its return node, the
caller's continuation there, and the call instruction's stack, memory and world. -/
private theorem callee_returned {call fin : Frame.Run.Node} {i : Nat} {g k : SFunc}
    {d : U256} {args : List U256} {ctx : CallContext} {mem : Memory} {w : World}
    (found : cert.prog[i]? = some g)
    (hs : SFunc.RunSpine cert call (.callNext i k) (some fin)) (hc : call.start.context = ctx)
    (hst : call.start.state.stack = d :: args) (hm : call.start.state.memory.ByteEq mem)
    (hw : call.start.state.world = w) :
    ∃ inner back, SFunc.RunSpine cert inner g (some back) ∧ SFunc.RunSpine cert back k (some fin) ∧
      QuietPrefix call inner ∧ inner.start.context = ctx ∧ inner.start.state.stack = args ∧
      inner.start.state.memory.ByteEq mem ∧ inner.start.state.world = w := by
  cases hs with
  | @callRet _ inner back _ _ _ _ _ _ _ checked op hn pop body _ cont =>
    cases Option.some.inj (checked.symm.trans found)
    have stack := pop.stack_eq
    rw [hst, List.singleton_append] at stack
    exact ⟨inner, back, body, cont, QuietPrefix.step hn ((congrArg OpQuiet op).trans rfl),
      (Blanc.Lift.parentNext_context hn).1.trans hc, (List.cons.inj stack).2.symm,
      fun j => (congrArg (fun m => m.byteAt j) pop.memory_eq).trans (hm j), pop.world_eq.trans hw⟩

/-- **`Hooks.callHookWithReturnDelta` (`c199`) on the actual spine.** A returning run makes the
hook call at a node `site` with the packet at `dataPtr`, and hands back the hook's delta: zero
when `flag` is zero, else the second word of a 64-byte reply. The free pointer it leaves is at
most the reply's length and `0x3f` bytes past the one it was entered with. -/
theorem c199_returned_child {nd back : Frame.Run.Node} {M : Memory} {ctx : CallContext} {W : World}
    {target dataPtr flag r : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_459f_c199 (some back)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = target :: dataPtr :: flag :: r :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (rules : ctx.block.rules.stateGas = none) (sz : (M.wordAt dataPtr.toNat).toNat < 2^160)
    (lo : 0x1c0 ≤ (M.wordAt 64).toNat) (hi : (M.wordAt 64).toNat < 2^200) :
    ∃ site sp out hookDelta, QuietPrefix nd site ∧ site.start.state.world = W ∧ nodeSpawn site = some sp ∧
      sp.child.message.context.caller = ctx.recipient ∧ sp.child.message.context.recipient = target.toAddress ∧
      sp.child.message.context.value = 0 ∧
      sp.child.message.context.calldata = (M.read (dataPtr + Bytes.toU256 [32]).toNat (M.wordAt dataPtr.toNat).toNat).1 ∧
      sp.child.enteredWorld = W ∧
      (∃ resumed, site.parentNext = some resumed ∧ resumed.start.state.world = back.start.state.world ∧
        QuietPrefix resumed back) ∧
      (∃ g meter sub trail, sp.result = .ok (.success out g meter back.start.state.world sub trail)) ∧
      back.start.state.stack = hookDelta :: rest ∧ back.start.state.memory.AgreeOn 0x80 0x1c0 M ∧
      (back.start.state.memory.wordAt 64).toNat ≤ (M.wordAt 64).toNat + out.length + 0x3f ∧
      (flag = 0 → hookDelta = 0) ∧ (flag ≠ 0 → out.length = 64 ∧ hookDelta.toNat = replyWord out 1) := by
  let G := ∃ site sp out hookDelta, QuietPrefix nd site ∧ site.start.state.world = W ∧ nodeSpawn site = some sp ∧
      sp.child.message.context.caller = ctx.recipient ∧ sp.child.message.context.recipient = target.toAddress ∧
      sp.child.message.context.value = 0 ∧
      sp.child.message.context.calldata = (M.read (dataPtr + Bytes.toU256 [32]).toNat (M.wordAt dataPtr.toNat).toNat).1 ∧
      sp.child.enteredWorld = W ∧
      (∃ resumed, site.parentNext = some resumed ∧ resumed.start.state.world = back.start.state.world ∧
        QuietPrefix resumed back) ∧
      (∃ g meter sub trail, sp.result = .ok (.success out g meter back.start.state.world sub trail)) ∧
      back.start.state.stack = hookDelta :: rest ∧ back.start.state.memory.AgreeOn 0x80 0x1c0 M ∧
      (back.start.state.memory.wordAt 64).toNat ≤ (M.wordAt 64).toNat + out.length + 0x3f ∧
      (flag = 0 → hookDelta = 0) ∧ (flag ≠ 0 → out.length = 64 ∧ hookDelta.toNat = replyWord out 1)
  let : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  let R := WithQuietPrefix nd (fun _ _ => G)
  have reach : R nd (some back) := by
    dsimp only [t_459f_c199] at hs
    step_spine_all
    try norm_stack hst
    intro toX
    obtain ⟨inner, mid, body, cont, enter, cx, args, mem1, world1⟩ := callee_returned rfl hs hc hst hm hw
    obtain ⟨site, toSite, atWorld, sp, out, spawn, caller, recipient, value, packet, entered,
        ⟨resumed, nextSite, resumedWorld, quietTail⟩, ⟨g, meter, sub, trail, result⟩, stack, kept, _, image⟩ :=
      c139_returned_child body cx args mem1 world1 rules sz lo hi
    have world := cont.world_eq_of_tree (mask := maskOfList cert.prog.length [52]) (by decide +kernel)
      (by decide +kernel)
    have path := toX.trans (enter.trans toSite)
    have tailQuiet : QuietPrefix mid back := cont.quietPrefix
      (SFunc.returnTree_closed (entry := fun i => [52].contains i) (messages := false) (by decide +kernel))
      (by decide +kernel)
    have finish {hookDelta : U256} (st : back.start.state.stack = hookDelta :: rest)
        (mem : back.start.state.memory.ByteEq mid.start.state.memory)
        (zero : flag = 0 → hookDelta = 0)
        (reply : flag ≠ 0 → out.length = 64 ∧ hookDelta.toNat = replyWord out 1) : G :=
      ⟨site, sp, out, hookDelta, path, atWorld, spawn, caller, recipient, value, packet, entered.trans atWorld,
        ⟨resumed, nextSite, resumedWorld.trans world.symm, quietTail.trans tailQuiet⟩,
        ⟨g, meter, sub, trail, world ▸ result⟩, st, fun j a b => (mem j).trans (kept j a b),
        by rw [Memory.wordAt_eq_of_byteEq mem]; exact image.free, zero, reply⟩
    clear hs hc hst hm hw
    have hs := cont
    have hc := body.end_context.1.trans cx
    have hst := stack
    have hm := Memory.ByteEq.refl mid.start.state.memory
    have hw : mid.start.state.world = mid.start.state.world := rfl
    let Rm := WithQuietPrefix mid (fun _ _ => G)
    refine (show Rm mid (some back) from ?_) (.refl mid)
    dsimp only [t_45a9_c199] at hs
    step_spine_all
    try norm_stack hst
    refine cpsStep_branchTo hs hc hst hm hw ?_ ?_
    · intro nx nonzero hs hc hst hm hw
      dsimp only [t_45b0_c199] at hs
      step_spine_all
      have set : flag ≠ 0 := U256.eqCheck_eq_zero_iff.mp nonzero
      refine cpsStep_branch hs hc hst hm hw ?_ ?_
      · intro nx sized hs hc hst hm hw
        have len : out.length = 64 := by
          rw [← image.length, u256_sub_eq_zero_iff_eq.mp sized]
          decide
        dsimp only [t_45b9_c199] at hs
        step_spine_all
        try norm_stack hst
        apply cpsStep_ret hs hc hst hm hw
        intro n eq hc hst hm hw _
        cases Option.some.inj eq
        refine finish hst hm (fun h => absurd h set) (fun _ => ⟨len, ?_⟩)
        rw [show (Bytes.toU256 [64] + M.wordAt 64).toNat = (M.wordAt 64).toNat + 32 + 32 * 1 by
            rw [WordBits.toNat_add_lt, Nat.add_comm, show (Bytes.toU256 [64]).toNat = 64 by decide, Nat.mod_eq_of_lt (by omega)]]
        exact image.word 1 (by omega)
      · intro nx _ hs hc hst hm hw
        dsimp only [t_3d05_c199] at hs
        step_spine_all
        cases hs
    · intro nx g' zero found hs hc hst hm hw
      cases Option.some.inj (found.symm.trans (show cert.prog[52]? = some t_3a8d_c52 from rfl))
      dsimp only [t_3a8d_c52] at hs
      step_spine_all
      try norm_stack hst
      apply cpsStep_ret hs hc hst hm hw
      intro n eq hc hst hm hw _
      cases Option.some.inj eq
      exact finish hst hm (fun _ => by decide)
        (fun ne => absurd (U256.eqCheck_ne_zero_iff.mp zero) ne)
  exact reach (.refl nd)

/-- The selector of the after-liquidity callback for the signed change `amount`. -/
def liquidityAfterSelector (amount : U256) : Nat :=
  if 0 < amount.toInt then V4.selAfterAdd else V4.selAfterRemove

/-- The hook-address bit asking for the after-liquidity callback's returned delta. -/
def liquidityReturnFlag (amount : U256) : U256 := if 0 < amount.toInt then 2 else 1

/-- **The after-liquidity packet**, against the memory `M` the manager holds when it enters
`Hooks.afterModifyLiquidity`: the selector chosen by the sign of the change at `0x180`, the masked
caller in ABI word 0, the key record at `0xa0 .. 0x140` in words 1 to 5 (as `c198` encodes it),
and the caller's delta `delta` in word 10. -/
structure LiquidityAfterPacket (cd : Bytes) (caller : Address) (M : Memory) (delta : U256) : Prop where
  selector : Blanc.Chain.calldataSelector cd = liquidityAfterSelector (M.wordAt 0x180)
  sender : Blanc.Chain.calldataWord cd 0 = (caller.toU256.and mask160W).toNat
  currency0 : Blanc.Chain.calldataWord cd 1 = ((M.wordAt 0xa0).and mask160W).toNat
  currency1 : Blanc.Chain.calldataWord cd 2 = ((M.wordAt 0xc0).and mask160W).toNat
  fee : Blanc.Chain.calldataWord cd 3 = ((M.wordAt 0xe0).and (Bytes.toU256 [0xff, 0xff, 0xff])).toNat
  tickSpacing : Blanc.Chain.calldataWord cd 4 = ((Bytes.toU256 [2]).signextend (M.wordAt 0x100)).toNat
  hooks : Blanc.Chain.calldataWord cd 5 = ((M.wordAt 0x120).and mask160W).toNat
  delta : Blanc.Chain.calldataWord cd 10 = delta.toNat

/-- **What a returning `Hooks.afterModifyLiquidity` did when it called the hook.** From `nd` the
frame reaches, with no call or finish before it, the call node `site` whose child is the hook
`hooks` called by the manager with no value and the packet `LiquidityAfterPacket`, entered in the
world `W`. The child succeeded with the reply `out`; after it the frame resumes quietly to the
return node `mid`, where the stack holds the hook's delta and the caller's, whose two halves add up
to `delta`'s, memory still agrees with `M` on `0x80 .. 0x1c0`, and the free pointer is below
`2^200` plus the reply's length and `0x40`. The hook's delta is zero
unless the hook has the return-delta flag, and then is the second word of a 64-byte reply. -/
def LiquidityAfterReturn (nd mid : Frame.Run.Node) (ctx : CallContext) (W : World) (M : Memory)
    (hooks delta : U256) (rest : List U256) : Prop :=
  ∃ site sp out hookDelta callerDelta, QuietPrefix nd site ∧ site.start.state.world = W ∧
    nodeSpawn site = some sp ∧ sp.child.message.context.caller = ctx.recipient ∧
    sp.child.message.context.recipient = (hooks.and mask160W).toAddress ∧
    sp.child.message.context.value = 0 ∧ sp.child.enteredWorld = W ∧
    LiquidityAfterPacket sp.child.message.context.calldata ctx.caller M delta ∧
    (∃ resumed, site.parentNext = some resumed ∧ resumed.start.state.world = mid.start.state.world ∧
      QuietPrefix resumed mid) ∧
    (∃ g meter sub trail, sp.result = .ok (.success out g meter mid.start.state.world sub trail)) ∧
    mid.start.state.stack = hookDelta :: callerDelta :: rest ∧ mid.start.state.memory.AgreeOn 0x80 0x1c0 M ∧
    (mid.start.state.memory.wordAt 0x40).toNat < 2 ^ 200 + out.length + 0x40 ∧
    ((hooks.and mask160W).and (liquidityReturnFlag (M.wordAt 0x180)) = 0 → hookDelta = 0) ∧
    ((hooks.and mask160W).and (liquidityReturnFlag (M.wordAt 0x180)) ≠ 0 →
      out.length = 64 ∧ hookDelta.toNat = replyWord out 1) ∧
    ∀ i : Fin 2, V4.balanceDeltaPart hookDelta.toNat i + V4.balanceDeltaPart callerDelta.toNat i =
      V4.balanceDeltaPart delta.toNat i

/-- The shared encoder, allocation, hook call and join for either sign. -/
private theorem liquidity_afterCall_encode {nd mid : Frame.Run.Node} {ctx : CallContext}
    {W : World} {M : Memory} {hooks delta fees off len ret : U256} {rest : List U256} {f : Nat}
    (flo : 0x1c0 ≤ f) (fhi : f < 2 ^ 64) (small : len.toNat < 2 ^ 64)
    (rules : ctx.block.rules.stateGas = none)
    (add : Bool) {x : Frame.Run.Node} {sel : U256}
    (hs : SFunc.RunSpine cert x (.callNext 198 (bif add then t_38ef_c167 else t_38ef_c167_1)) (some mid))
    (hc : x.start.context = ctx)
    (hst : x.start.state.stack = Bytes.toU256 [55, 147] :: (Nat.toU256 f + Bytes.toU256 [36]) ::
      ctx.caller.toU256 :: Nat.toU256 160 :: Nat.toU256 320 :: delta :: fees :: off :: len ::
      Bytes.toU256 [56, 239] :: Nat.toU256 f ::
      (bif add then Bytes.toU256 [57, 27] else Bytes.toU256 [57, 160]) ::
      Nat.toU256 f :: hooks.and mask160W :: Bytes.toU256 [57, 39] :: Bytes.toU256 [57, 46] :: delta ::
      ret :: rest)
    (hm : x.start.state.memory.ByteEq (M.write (f + 0x20) sel.toBytes)) (hw : x.start.state.world = W)
    (selector : (Bytes.toU256 (sel.toBytes.take 4)).toNat = liquidityAfterSelector (M.wordAt 0x180))
    (flag : (bif add then Bytes.toU256 [2] else Bytes.toU256 [1]) = liquidityReturnFlag (M.wordAt 0x180)) :
    WithQuietPrefix nd (fun _ _ => LiquidityAfterReturn nd mid ctx W M hooks delta rest)
      x (some mid) := by
  let G := LiquidityAfterReturn nd mid ctx W M hooks delta rest
  let : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  let R := WithQuietPrefix nd (fun _ _ => G)
  have h768 : (Nat.toU256 f).toNat = f := U256.toNat_toU256_of_lt (by omega)
  change R x (some mid)
  · intro toX
    obtain ⟨inner198, back, body198, cont198, enter198, cx, args, mem1, world1⟩ :=
      callee_returned rfl hs hc hst hm hw
    have rp := body198.toRunP (ex := .reverted [] inner198.start.state) (VisitOf.self inner198.run)
      (fun h => by cases h)
    have dst : (Nat.toU256 f + Bytes.toU256 [36]).toNat = f + 0x24 := toU256_off rfl rfl (by omega)
    obtain ⟨endPtr, st, lo, hi, kept, w0, w1, w2, w3, w4, w5, wd, wb⟩ :=
      c198_words_spec rp args mem1 world1 (by rw [dst]; omega)
      (by rw [dst, show (Nat.toU256 160).toNat = 160 by decide]; omega)
    rw [dst] at lo hi kept w0 w1 w2 w3 w4 w5 wd
    rw [show (Nat.toU256 160).toNat = 0xa0 by decide] at w1 w2 w3 w4 w5
    have keyW (k : Nat) (hk : k + 32 ≤ f + 0x20) : (M.write (f + 0x20) sel.toBytes).wordAt k = M.wordAt k :=
      Memory.wordAt_write_disjoint _ _ _ _ (.inr hk)
    rw [keyW 0xa0 (by omega)] at w1
    rw [keyW (0xa0 + 0x20) (by omega)] at w2
    rw [keyW (0xa0 + 0x40) (by omega)] at w3
    rw [keyW (0xa0 + 0x60) (by omega)] at w4
    rw [keyW (0xa0 + 0x80) (by omega)] at w5
    have q198 : QuietPrefix inner198 back := body198.quietPrefix
      (SFunc.returnTree_closed (entry := fun i => [198, 204, 206, 44].contains i) (messages := false)
        (by decide +kernel)) (by decide +kernel)
    clear hs hc hst hm hw
    have hs := cont198
    have hc := body198.end_context.1.trans cx
    have hst := st
    have hm := Memory.ByteEq.refl back.start.state.memory
    have hw := wb
    refine (show R back (some mid) from ?_) (toX.trans (enter198.trans q198))
    cases add <;> dsimp only [cond, t_38ef_c167, t_38ef_c167_1] at hs hst flag <;> step_spine_all <;>
    all_goals
      intro toY
      obtain ⟨inner138, back2, body138, cont138, enter138, cx, args, mem1, world1⟩ :=
        callee_returned rfl hs hc hst hm hw
      have rp := body138.toRunP (ex := .reverted [] inner138.start.state) (VisitOf.self inner138.run)
        (fun h => by cases h)
      obtain ⟨st, keep138, fmpW, fmpLo, fmpHi, wb2⟩ := c138_world_fmp_spec rp args mem1 world1
      rw [h768] at fmpLo keep138
      have q138 : QuietPrefix inner138 back2 := body138.quietPrefix (entry := fun _ => false)
        (fun _ _ h _ => by cases h) (by decide +kernel)
      clear hs hc hst hm hw
      have hs := cont138
      have hc := body138.end_context.1.trans cx
      have hst := st
      have hm := Memory.ByteEq.refl back2.start.state.memory
      have hw := wb2
      refine (show R back2 (some mid) from ?_) (toY.trans (enter138.trans q138))
      first | dsimp only [t_391b_c167] at hs | dsimp only [t_39a0_c167] at hs
      step_spine_all
      try norm_stack hst
      rw [flag] at hst
      intro toZ
      obtain ⟨inner199, back3, body199, cont199, enter199, cx, args, mem1, world1⟩ :=
        callee_returned rfl hs hc hst hm hw
      -- the packet in the memory of the call
      have below (j : Nat) (lo' : 0x80 ≤ j) (hi' : j < f) :
          back2.start.state.memory.byteAt j = M.byteAt j := by
        rw [keep138 j (.inr (by omega)), Memory.byteAt_write_of_lt (by omega), kept j (by omega),
          Memory.byteAt_write_of_lt (by omega)]
      have above (j : Nat) (lo' : f + 0x20 ≤ j) :
          back2.start.state.memory.byteAt j = back.start.state.memory.byteAt j := by
        rw [keep138 j (.inr (by omega)), Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega)]
      have sizeWord : back2.start.state.memory.wordAt f = endPtr - Nat.toU256 f + Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 224] := by
        rw [Memory.wordAt_eq_of_agreeOn fun j _ _ => keep138 j (.inr (by omega)), Memory.wordAt_write_self]
      have sizeNat : (endPtr - Nat.toU256 f + Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 224]).toNat = endPtr.toNat - (f + 0x20) := by
        rw [show Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 224] = Nat.toU256 (2 ^ 256 - 32) by decide,
          WordBits.toNat_add_lt, U256.toNat_toU256_of_lt (by decide),
          U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr (by rw [h768]; omega)), h768]
        omega
      have hlo : 0x1c0 ≤ (back2.start.state.memory.wordAt 64).toNat := by
        rw [show (64 : Nat) = 0x40 from rfl, fmpW]; omega
      have hhi : (back2.start.state.memory.wordAt 64).toNat < 2 ^ 200 := by
        rw [show (64 : Nat) = 0x40 from rfl, fmpW]; omega
      obtain ⟨site, sp, out, hookDelta, toSite, atWorld, spawn, caller, recipient, value, packet, entered,
          ⟨resumed, nextSite, resumedWorld, quietTail⟩, ⟨g, meter, sub, trail, result⟩, st, kept199,
          free199, zeroFlag, replyFlag⟩ :=
        c199_returned_child body199 cx args mem1 world1 rules
          (by rw [h768, sizeWord, sizeNat]; omega) hlo hhi
      rw [show (Nat.toU256 f + Bytes.toU256 [32]).toNat = f + 0x20 from toU256_off rfl rfl (by omega), h768, sizeWord,
        sizeNat] at packet
      have word (k : Nat) (hk : 4 + 32 * k + 32 ≤ endPtr.toNat - (f + 0x20)) :
          Blanc.Chain.calldataWord (back2.start.state.memory.read (f + 0x20) (endPtr.toNat - (f + 0x20))).1 k =
            (back.start.state.memory.wordAt (f + 0x24 + 32 * k)).toNat := by
        rw [calldataWord_read _ _ _ _ hk, show f + 0x20 + (4 + 32 * k) = f + 0x24 + 32 * k by omega,
          Memory.wordAt_eq_of_agreeOn fun j lo' _ => above j (by omega)]
      have shape : LiquidityAfterPacket sp.child.message.context.calldata ctx.caller M delta := by
        rw [packet]
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · refine (donate_hook_packet_selector (by omega) ?_).trans selector
          rw [Memory.read_eq_of_agreeOn fun j lo' _ => above j lo',
            Memory.read_eq_of_agreeOn fun j _ hj => kept j (by omega)]
          exact hookSelector_write M (f + 0x20) sel
        · rw [word 0 (by omega)]; exact congrArg U256.toNat w0
        · rw [word 1 (by omega)]; exact congrArg U256.toNat w1
        · rw [word 2 (by omega)]; exact congrArg U256.toNat w2
        · rw [word 3 (by omega)]; exact congrArg U256.toNat w3
        · rw [word 4 (by omega)]; exact congrArg U256.toNat w4
        · rw [word 5 (by omega)]; exact congrArg U256.toNat w5
        · rw [word 10 (by omega)]; exact congrArg U256.toNat wd
      have path := toZ.trans (enter199.trans toSite)
      clear hs hc hst hm hw
      have hs := cont199
      have hc := body199.end_context.1.trans cx
      have hst := st
      have hm := Memory.ByteEq.refl back3.start.state.memory
      have hw : back3.start.state.world = back3.start.state.world := rfl
      let R3 := WithQuietPrefix back3 (fun _ _ => G)
      refine (show R3 back3 (some mid) from ?_) (.refl back3)
      dsimp only [t_3927_c167] at hs
      step_spine_all
      try norm_stack hst
      intro toV
      obtain ⟨inner174, back4, body174, cont174, enter174, cx, args, mem1, world1⟩ :=
        callee_returned rfl hs hc hst hm hw
      have rp := body174.toRunP (ex := .reverted [] inner174.start.state) (VisitOf.self inner174.run)
        (fun h => by cases h)
      obtain ⟨callerDelta, st, mem174, world174, sum⟩ := c174_balanceDelta_sub_spec rp args mem1 world1
      have q174 : QuietPrefix inner174 back4 := body174.quietPrefix
        (SFunc.returnTree_closed (entry := fun i => [174, 160].contains i) (messages := false)
          (by decide +kernel)) (by decide +kernel)
      clear hs hc hst hm hw
      have hs := cont174
      have hc := body174.end_context.1.trans cx
      have hst := st
      have hm := mem174
      have hw := world174
      refine (show R3 back4 (some mid) from ?_) (toV.trans (enter174.trans q174))
      dsimp only [t_392e_c167] at hs
      step_spine_all
      try norm_stack hst
      apply cpsStep_jump (f := t_3899_c46) rfl hs hc hst hm hw
      intro y hs hc hst hm hw
      dsimp only [t_3899_c46] at hs
      step_spine_all
      apply cpsStep_ret hs hc hst hm hw
      intro n eq hc hst hm hw toMid
      cases Option.some.inj eq
      exact ⟨site, sp, out, hookDelta, callerDelta, path, atWorld, spawn, caller, recipient, value, entered,
        shape, ⟨resumed, nextSite, resumedWorld.trans hw.symm, quietTail.trans toMid⟩,
        ⟨g, meter, sub, trail, hw ▸ result⟩, hst,
        fun j lo' hi' => (hm j).trans ((kept199 j lo' hi').trans (below j lo' (by omega))),
        by rw [Memory.wordAt_eq_of_byteEq hm]; exact lt_of_le_of_lt free199 (by omega),
        fun h => zeroFlag (by rw [h]; decide),
        fun h => replyFlag (by rw [U256.eqCheck_eq_zero_iff.mpr h]; decide), sum⟩

/-- **`Hooks.afterModifyLiquidity` (`c167`) when it calls the hook.** Entered as the manager
enters it from the delta join (the key record at `0xa0`, the parameters at `0x140`, the free
pointer at `f` above them), a returning run whose hook is not the caller and has the after flag for the
change at `0x180` calls the hook once and returns its delta and the caller's
(`LiquidityAfterReturn`). -/
theorem liquidity_afterCall_returnsB {nd mid : Frame.Run.Node} {ctx : CallContext} {W : World} {M : Memory}
    {hooks delta fees off len ret : U256} {rest : List U256} {f : Nat}
    (hs : SFunc.RunSpine cert nd t_385b_c167 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = hooks.and mask160W :: Nat.toU256 0xa0 :: Nat.toU256 0x140 :: delta :: fees ::
      off :: len :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (free : M.wordAt 0x40 = Nat.toU256 f) (flo : 0x1c0 ≤ f) (fhi : f < 2 ^ 64) (small : len.toNat < 2 ^ 64)
    (rules : ctx.block.rules.stateGas = none)
    (other : ctx.caller.toU256 ≠ hooks.and mask160W)
    (on : (hooks.and mask160W).and (liquidityAfterFlag (M.wordAt 0x180)) ≠ 0) :
    LiquidityAfterReturn nd mid ctx W M hooks delta rest := by
  let G := LiquidityAfterReturn nd mid ctx W M hooks delta rest
  let : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  let R := WithQuietPrefix nd (fun _ _ => G)
  have reach : R nd (some mid) := by
    dsimp only [t_385b_c167] at hs
    step_spine_all
    try norm_stack hst
    refine cpsStep_branch hs hc hst hm hw ?_ ?_
    · intro nx notCaller hs hc hst hm hw
      dsimp only [t_3882_c167] at hs
      step_spine_all
      rw [show (Nat.toU256 320 + Bytes.toU256 [64]).toNat = 0x180 by decide] at hst
      refine cpsStep_branch hs hc hst hm hw ?_ ?_
      · intro nx pos hs hc hst hm hw
        have positive : 0 < (M.wordAt 0x180).toInt := by
          have ne := U256.eqCheck_eq_zero_iff.mp pos
          rw [WordBits.sgtCheck_eq, empty_word, show (0 : U256).toInt = 0 by decide] at ne
          by_contra h
          exact ne (by rw [ite_eq_right h])
        rw [liquidityAfterFlag, ite_eq_left positive] at on
        dsimp only [t_3890_c167] at hs
        step_spine_all
        refine cpsStep_branch hs hc hst hm hw ?_ ?_
        · intro nx flagOff _ _ _ _ _
          exact absurd (by rw [show (0x400 : U256) = Bytes.toU256 [4, 0] by decide]; exact flagOff) on
        · intro nx _ hs hc hst hm hw
          dsimp only [t_38a2_c167] at hs
          step_spine_all
          try norm_stack hst
          rw [show (Bytes.toU256 [64]).toNat = 0x40 by decide, free] at hst hm
          rw [show (Nat.toU256 f + Bytes.toU256 [32]).toNat = f + 0x20 from toU256_off rfl rfl (by omega)] at hm
          exact liquidity_afterCall_encode (nd := nd) (hooks := hooks) (M := M) flo fhi small rules true hs hc hst hm hw
            (by rw [liquidityAfterSelector, ite_eq_left positive, selAfterAdd_eq]; decide +kernel)
            (by rw [liquidityReturnFlag, ite_eq_left positive]; decide)
      · intro nx neg hs hc hst hm hw
        have notPositive : ¬ 0 < (M.wordAt 0x180).toInt := by
          have e := U256.eqCheck_ne_zero_iff.mp neg
          rw [WordBits.sgtCheck_eq, empty_word, show (0 : U256).toInt = 0 by decide] at e
          intro h
          rw [ite_eq_left h] at e
          exact absurd e (by decide)
        rw [liquidityAfterFlag, ite_eq_right notPositive] at on
        dsimp only [t_393b_c167] at hs
        step_spine_all
        try norm_stack hst
        refine cpsStep_branch hs hc hst hm hw ?_ ?_
        · intro nx flagOff _ _ _ _ _
          exact absurd (by rw [show (0x100 : U256) = Bytes.toU256 [1, 0] by decide]; exact flagOff) on
        · intro nx _ hs hc hst hm hw
          dsimp only [t_3953_c167] at hs
          step_spine_all
          try norm_stack hst
          rw [show (Bytes.toU256 [64]).toNat = 0x40 by decide, free] at hst hm
          rw [show (Nat.toU256 f + Bytes.toU256 [32]).toNat = f + 0x20 from toU256_off rfl rfl (by omega)] at hm
          exact liquidity_afterCall_encode (nd := nd) (hooks := hooks) (M := M) flo fhi small rules false hs hc hst hm hw
            (by rw [liquidityAfterSelector, ite_eq_right notPositive]; decide +kernel)
            (by rw [liquidityReturnFlag, ite_eq_right notPositive]; decide)
    · intro nx same _ _ _ _ _
      exact absurd (U256.eqCheck_ne_zero_iff.mp same) (by rw [mask160_twice]; exact other)
  exact reach (.refl nd)

/-- `liquidity_afterCall_returnsB` for the free pointer `0x300` of a record at `0x1c0`. -/
theorem liquidity_afterCall_returns {nd mid : Frame.Run.Node} {ctx : CallContext} {W : World} {M : Memory}
    {hooks delta fees off len ret : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_385b_c167 (some mid)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = hooks.and mask160W :: Nat.toU256 0xa0 :: Nat.toU256 0x140 :: delta :: fees ::
      off :: len :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (free : M.wordAt 0x40 = Nat.toU256 0x300) (small : len.toNat < 2 ^ 64)
    (rules : ctx.block.rules.stateGas = none)
    (other : ctx.caller.toU256 ≠ hooks.and mask160W)
    (on : (hooks.and mask160W).and (liquidityAfterFlag (M.wordAt 0x180)) ≠ 0) :
    LiquidityAfterReturn nd mid ctx W M hooks delta rest :=
  liquidity_afterCall_returnsB hs hc hst hm hw free (by decide) (by decide) small rules other on

end Blanc.Lift.UniswapV4.PoolManager
