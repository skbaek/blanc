import Blanc.Lift.UniswapV4.PoolManager.SettlePosting
import Blanc.Lift.UniswapV4.PoolManager.SwapIterCross

/-!
# The manager's `_accountPoolBalanceDelta` routine, for any caller

`t_3652_c157` posts a packed balance delta to one target in a pool's two currencies: the high half
to the first currency of the key record in memory, the low half to the second, each through
`_accountDelta` (`t_30f0_c129`). `accountPoolDelta_posting` is its specification on the actual
spine, for an arbitrary key pointer, packed delta and target, and for any caller that reaches its
return: the caller's stack and upper memory are restored, no call or frame finish lies between
entry and return, each nonzero half has its delta preimage hashed on this spine, and the two
halves are two checked `DonateTStoreStep`s in order. `donate_tstore_step_refl` (in `DonateSpine`)
is the zero-amount step from a world to itself.

`swap` and `modifyLiquidity` run the routine for the hook and for the caller; `donate` keeps its
own copy over its packed donation (`c157_spine`, private to `DonateSpine`), stated in that
module's history-carrying continuation form.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- The high half of a packed balance delta is already a sign-extended `int128`. -/
theorem signextend_sar128 (x : U256) :
    (Bytes.toU256 [15]).signextend (x.arithmeticShiftRight (Bytes.toU256 [128]).toNat) =
      x.arithmeticShiftRight (Bytes.toU256 [128]).toNat :=
  clear_signextend (toInt_sar128_bounds x).1 (toInt_sar128_bounds x).2

/-- Sign extension from 128 bits is idempotent. -/
theorem signextend_15_idem (x : U256) :
    (Bytes.toU256 [15]).signextend ((Bytes.toU256 [15]).signextend x) = (Bytes.toU256 [15]).signextend x := by
  have value : ((Bytes.toU256 [15]).signextend x).toInt = Int.bmod (x.toNat : Int) (2 ^ 128 : Nat) := by
    rw [U256.toInt_signextend, show 8 * (min (Bytes.toU256 [15]).toNat 31 + 1) = 128 by decide]
  apply clear_signextend
  · rw [value]
    exact (by decide : (-2 ^ 127 : Int) = -((2 ^ 128 : Nat) : Int) / 2) ▸ Int.le_bmod (by decide)
  · rw [value]
    have lt := Int.bmod_lt (x := (x.toNat : Int)) (m := (2 ^ 128 : Nat)) (by decide)
    exact lt.trans_eq (by decide)

/-- A returning internal call on a finished frame: the callee's actual run, its return node, the
caller's continuation there, and the call instruction's stack, memory, world and exit. -/
private theorem returning_callee {call fin : Frame.Run.Node} {i : Nat} {g k : SFunc}
    {d : U256} {args : List U256} {ctx : CallContext} {mem : Memory} {w : World} {out : Bytes} {sf : Frame.State}
    (found : cert.prog[i]? = some g)
    (hs : SFunc.RunSpine cert call (.callNext i k) (some fin)) (hc : call.start.context = ctx)
    (hst : call.start.state.stack = d :: args) (hm : call.start.state.memory.ByteEq mem)
    (hw : call.start.state.world = w) (finished : call.exit = .ok (.finished out sf)) :
    ∃ inner mid, SFunc.RunSpine cert inner g (some mid) ∧ SFunc.RunSpine cert mid k (some fin) ∧
      QuietPrefix call inner ∧ inner.start.context = ctx ∧ inner.start.state.stack = args ∧
      inner.start.state.memory.ByteEq mem ∧ inner.start.state.world = w ∧
      inner.exit = .ok (.finished out sf) := by
  cases hs with
  | @callRet _ inner mid _ _ _ _ _ _ _ checked op hn pop body _ cont =>
    cases Option.some.inj (checked.symm.trans found)
    have stack := pop.stack_eq
    rw [hst, List.singleton_append] at stack
    exact ⟨inner, mid, body, cont, QuietPrefix.step hn ((congrArg OpQuiet op).trans rfl),
      (Blanc.Lift.parentNext_context hn).1.trans hc, (List.cons.inj stack).2.symm,
      fun j => (congrArg (fun m => m.byteAt j) pop.memory_eq).trans (hm j), pop.world_eq.trans hw,
      (Blanc.Lift.parentNext_context hn).2.trans finished⟩

private def accountDeltaHelpers (i : Nat) : Bool := [173, 193].contains i

private theorem accountDelta_quiet {inner mid : Frame.Run.Node}
    (body : SFunc.RunSpine cert inner t_30f0_c129 (some mid)) : QuietPrefix inner mid :=
  body.quietPrefix
    (SFunc.returnTree_closed (entry := accountDeltaHelpers) (messages := false) (by decide +kernel))
    (by decide +kernel)

/-- **`_accountPoolBalanceDelta` on the actual spine, for any caller.** Entered with the key
pointer, a packed balance delta and a target on the stack, the routine returns to its caller with
the stack below its arguments and the memory from byte 64 on unchanged, and with no call or frame
finish in between. Each nonzero half of the delta has the preimage `target ‖ currency` hashed on
this spine, in every segment through the routine that ends at or after its return. When neither
nonzero half's delta slot is the count slot, the routine's effect on the world is two checked
`_accountDelta` steps: the high half in the key's first currency, then the low half in its
second. -/
theorem accountPoolDelta_posting {nd mid : Frame.Run.Node} {ctx : CallContext} {keyPtr delta ret : U256}
    {target : Address} {rest : List U256} {mem : Memory} {w : World} {out : Bytes} {sf : Frame.State}
    (run : SFunc.RunSpine cert nd t_3652_c157 (some mid)) (context : nd.start.context = ctx)
    (stack : nd.start.state.stack = keyPtr :: delta :: target.toU256 :: ret :: rest)
    (memory : nd.start.state.memory.ByteEq mem) (world : nd.start.state.world = w)
    (finished : nd.exit = .ok (.finished out sf))
    (keyLo : 64 ≤ keyPtr.toNat) (keyHi : keyPtr.toNat + 64 < 2 ^ 64) :
    let c0 := mem.wordAt keyPtr.toNat
    let c1 := mem.wordAt (keyPtr.toNat + 32)
    let a0 := delta.arithmeticShiftRight (Bytes.toU256 [128]).toNat
    let a1 := (Bytes.toU256 [15]).signextend delta
    mid.start.context = ctx ∧ mid.start.state.stack = rest ∧
      (∀ j, 64 ≤ j → mid.start.state.memory.byteAt j = mem.byteAt j) ∧ QuietPrefix nd mid ∧
      (a0 ≠ 0 → ∀ n m, nd ∈ Frame.Run.spine n.run → m ∈ Frame.Run.spine mid.run →
        (IsCallNode m || IsFinishNode m) = true → V4.deltaPre target c0.toAddress ∈ V4.Proof.segPreN n m) ∧
      (a1 ≠ 0 → ∀ n m, nd ∈ Frame.Run.spine n.run → m ∈ Frame.Run.spine mid.run →
        (IsCallNode m || IsFinishNode m) = true → V4.deltaPre target c1.toAddress ∈ V4.Proof.segPreN n m) ∧
      ((a0 ≠ 0 → deltaSlotU256 target.toU256 c0 ≠ countSlotU256) →
        (a1 ≠ 0 → deltaSlotU256 target.toU256 c1 ≠ countSlotU256) →
        ∃ w1, DonateTStoreStep ctx.recipient (deltaSlotU256 target.toU256 c0) a0 w w1 ∧
          DonateTStoreStep ctx.recipient (deltaSlotU256 target.toU256 c1) a1 w1 mid.start.state.world) := by
  intro c0 c1 a0 a1
  let G := mid.start.context = ctx ∧ mid.start.state.stack = rest ∧
      (∀ j, 64 ≤ j → mid.start.state.memory.byteAt j = mem.byteAt j) ∧ QuietPrefix nd mid ∧
      (a0 ≠ 0 → ∀ n m, nd ∈ Frame.Run.spine n.run → m ∈ Frame.Run.spine mid.run →
        (IsCallNode m || IsFinishNode m) = true → V4.deltaPre target c0.toAddress ∈ V4.Proof.segPreN n m) ∧
      (a1 ≠ 0 → ∀ n m, nd ∈ Frame.Run.spine n.run → m ∈ Frame.Run.spine mid.run →
        (IsCallNode m || IsFinishNode m) = true → V4.deltaPre target c1.toAddress ∈ V4.Proof.segPreN n m) ∧
      ((a0 ≠ 0 → deltaSlotU256 target.toU256 c0 ≠ countSlotU256) →
        (a1 ≠ 0 → deltaSlotU256 target.toU256 c1 ≠ countSlotU256) →
        ∃ w1, DonateTStoreStep ctx.recipient (deltaSlotU256 target.toU256 c0) a0 w w1 ∧
          DonateTStoreStep ctx.recipient (deltaSlotU256 target.toU256 c1) a1 w1 mid.start.state.world)
  let : SpineStep (fun _ _ => G) := ⟨fun _ _ _ _ h => h⟩
  let R := WithQuietPrefix nd (fun _ _ => G)
  have idem (x : U256) : (x &&& mask160) &&& mask160 = x &&& mask160 := by
    rw [mask160_and_toAddress_toU256 x, mask160_and_toAddress_toU256, toAddress_toU256]
  have slotMask (x : U256) : deltaSlotU256 target.toU256 (x.and mask160W) = deltaSlotU256 target.toU256 x := by
    change deltaSlotU256 target.toU256 (x &&& mask160) = _
    unfold deltaSlotU256
    rw [idem]
  have addrMask (x : U256) : (x.and mask160W).toAddress = x.toAddress := by
    change (x &&& mask160).toAddress = _
    rw [mask160_and_toAddress_toU256, toAddress_toU256]
  have exitAt {x : Frame.Run.Node} (path : QuietPrefix nd x) : x.exit = .ok (.finished out sf) := by
    obtain ⟨_, same, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine nd x).mpr (path.suffix.subset (spine_self_mem x))
    exact same.trans finished
  have reach : R nd (some mid) := by
    have hs := run
    have hc := context
    have hst := stack
    have hm := memory
    have hw := world
    dsimp only [t_3652_c157] at hs
    step_spine_all
    try norm_stack hst
    intro first
    obtain ⟨inner, back, body, cont, enter, cx, args, mem1, world1, fin1⟩ :=
      returning_callee (g := t_30f0_c129) rfl hs hc hst hm hw (exitAt first)
    obtain ⟨st1, keep1, hash1, post1⟩ :=
      accountDelta_posting body cx args mem1 world1 fin1 (signextend_sar128 delta)
    have toInner := first.trans enter
    have toBack := toInner.trans (accountDelta_quiet body)
    clear hs hc hst hm hw
    let R2 := WithQuietPrefix back (fun _ _ => G)
    have second : R2 back (some mid) := by
      have hs := cont
      have hc := body.end_context.1.trans cx
      have hst := st1
      have hm := Memory.ByteEq.refl back.start.state.memory
      have hw : back.start.state.world = back.start.state.world := rfl
      dsimp only [t_3681_c157] at hs
      step_spine_all
      try norm_stack hst
      intro path
      obtain ⟨inner2, back2, body2, cont2, enter2, cx2, args2, mem2, world2, fin2⟩ :=
        returning_callee (g := t_30f0_c129) rfl hs hc hst hm hw (exitAt (toBack.trans path))
      obtain ⟨st2, keep2, hash2, post2⟩ :=
        accountDelta_posting body2 cx2 args2 mem2 world2 fin2 (signextend_15_idem delta)
      have toInner2 := path.trans enter2
      clear hs hc hst hm hw
      let R3 := WithQuietPrefix back2 (fun _ _ => G)
      have last : R3 back2 (some mid) := by
        have hs := cont2
        have hc := body2.end_context.1.trans cx2
        have hst := st2
        have hm := Memory.ByteEq.refl back2.start.state.memory
        have hw : back2.start.state.world = back2.start.state.world := rfl
        dsimp only [t_31a1_c157] at hs
        step_spine_all
        apply cpsStep_ret hs hc hst hm hw
        intro n eq hc hst hm hw
        cases Option.some.inj eq
        intro done
        have second : (keyPtr + Bytes.toU256 [32]).toNat = keyPtr.toNat + 32 := by
          rw [WordBits.toNat_add_lt, show (Bytes.toU256 [32]).toNat = 32 by decide, Nat.mod_eq_of_lt (by omega)]
        have word1 : back.start.state.memory.wordAt (keyPtr + Bytes.toU256 [32]).toNat = c1 := by
          rw [second]
          exact Memory.wordAt_eq_of_agreeOn fun j lo _ => keep1 j (by omega)
        rw [word1] at hash2 post2
        rw [addrMask] at hash1 hash2
        rw [slotMask] at post1 post2
        have fromInner2 := (accountDelta_quiet body2).trans done
        have fromInner := ((accountDelta_quiet body).trans toInner2).trans fromInner2
        refine ⟨hc, hst, fun j lo => (hm j).trans ((keep2 j lo).trans (keep1 j lo)), toInner.trans fromInner, ?_, ?_, ?_⟩
        · intro nz n m inFrame later bound
          exact observedHash_mem_segment (hash1 nz) (mem_spine_trans inFrame (toInner.suffix.subset (spine_self_mem inner)))
            (mem_spine_trans (fromInner.suffix.subset (spine_self_mem mid)) later) bound
        · intro nz n m inFrame later bound
          exact observedHash_mem_segment (hash2 nz)
            (mem_spine_trans inFrame ((toBack.trans toInner2).suffix.subset (spine_self_mem inner2)))
            (mem_spine_trans (fromInner2.suffix.subset (spine_self_mem mid)) later) bound
        · intro apart0 apart1
          exact ⟨back.start.state.world, post1 apart0, hw ▸ post2 apart1⟩
      exact last (.refl back2)
    exact second (.refl back)
  exact reach (.refl nd)

end Blanc.Lift.UniswapV4.PoolManager
