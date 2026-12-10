import Blanc.Lift.CallKeep
import Blanc.Lift.CallKeepRun
import Blanc.Lift.UniswapV4.PoolManager.GasModifyKit
import Blanc.Lift.UniswapV4.PositionManager.GasCallback
import Jaune.MessageCall.ResumeFacts

/-! The deployed PositionManager's successful modification reply and continuation dispatch. -/

namespace Blanc.Lift.UniswapV4.PositionManager.GasCallback

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie)

@[inherit_doc Blanc.Lift.replyWordStep]
theorem replyWordStep {ctx : CallContext} {s : Frame.State} {W : World}
    {before post : List U256} {m : Memory} {G used cost spent pc nextPc : Nat}
    {output : Bytes} {P : Frame.Running → Prop}
    (h : Sh W s before m G used) (reply : s.machine.returnData = output)
    (advance : step ⟨pc, ctx, s⟩ = .ok (.next nextPc (wordPost s post cost)))
    (gas : spent ≤ G) (spentEq : used + cost = spent)
    (next : ∀ after, Sh W after post m G spent → after.machine.returnData = output →
      Reach ⟨nextPc, ctx, after⟩ P) : Reach ⟨pc, ctx, s⟩ P :=
  Blanc.Lift.replyWordStep h reply advance gas spentEq next

/-- A successful modification reply takes the deployed caller from resumption to its
return-data size check. The intervening instructions preserve its reply bytes. -/
theorem modifyReply_beforeSize {ctx : CallContext} {s0 : Frame.State} {W : World}
    {delta token : U256} {S : List U256} {m : Memory} {G : Nat} {output : Bytes}
    (hc : ctx.code = code) (enabled : ctx.block.rules.opcodes.push0 = true)
    (h0 : Sh W s0 (1 :: delta :: token :: 0x4a73 :: 0x240 :: S) m G 0)
    (reply0 : s0.machine.returnData = output)
    (gas : 65 ≤ G) (room : S.length + 8 < 1024) :
    Reach ⟨0x5792, ctx, s0⟩ fun r => r.pc = 0x57c5 ∧ r.context = ctx ∧
      Sh W r.state (0x40 :: 0x240 :: 0x57d6 :: token :: 0x4a73 :: delta :: S) m G 65 ∧ r.state.machine.returnData = output := by
  refine replyWordStep h0 reply0 (post := delta :: 0x1 :: token :: 0x4a73 :: 0x240 :: S) (cost := 3) (spent := 3)
    (by
      exact Forward.step_swap (r := ⟨0x5792, ctx, s0⟩) (n := 0) (dec_plain hc (nextAt_trie (pc := 0x5792) (by decide +kernel)))
        (by dsimp only; rw [h0.stack]; rfl) (by change 3 ≤ s0.machine.gasLeft; rw [h0.gas]; omega)) (by omega) rfl fun s1 h1 reply1 => ?_
  refine replyWordStep h1 reply1 (post := 0x1 :: delta :: 0x1 :: token :: 0x4a73 :: 0x240 :: S) (cost := 3) (spent := 6)
    (by
      have advanced := Forward.step_dup (r := ⟨0x5793, ctx, s1⟩) (n := 1) (dec_plain hc (nextAt_trie (pc := 0x5793) (by decide +kernel)))
          (by dsimp only; rw [h1.stack]; rfl) (by change 3 ≤ s1.machine.gasLeft; rw [h1.gas]; omega) (by dsimp only; rw [h1.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h1.stack] at advanced
      exact advanced) (by omega) rfl fun s2 h2 reply2 => ?_
  refine replyWordStep h2 reply2 (post := 0x0 :: delta :: 0x1 :: token :: 0x4a73 :: 0x240 :: S) (cost := 3) (spent := 9)
    (by
      exact Forward.step_unary (r := ⟨0x5794, ctx, s2⟩) (op := .iszero) rfl (dec_plain hc (nextAt_trie (pc := 0x5794) (by decide +kernel))) h2.stack
        (by change 3 ≤ s2.machine.gasLeft; rw [h2.gas]; omega) (by simp only [List.length_cons]; omega)) (by omega) rfl fun s3 h3 reply3 => ?_
  refine replyWordStep h3 reply3 (post := 0x13c9 :: 0x0 :: delta :: 0x1 :: token :: 0x4a73 :: 0x240 :: S) (cost := 3) (spent := 12)
    (by
      have advanced := Forward.step_push (r := ⟨0x5795, ctx, s3⟩) (dec_push hc (bs := [0x13, 0xc9]) (hb := by decide) (nextAt_trie (pc := 0x5795) (by decide +kernel))) (by decide)
          (by change 3 ≤ s3.machine.gasLeft; rw [h3.gas]; omega) (by dsimp only; rw [h3.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h3.stack] at advanced
      exact advanced) (by omega) rfl fun s4 h4 reply4 => ?_
  refine replyWordStep h4 reply4 (post := delta :: 0x1 :: token :: 0x4a73 :: 0x240 :: S) (cost := 10) (spent := 22)
    (by
      exact Forward.step_jumpi_fall (r := ⟨0x5798, ctx, s4⟩) (dec_jump hc (jumpAt_trie (pc := 0x5798) (by decide +kernel))) h4.stack (by change 10 ≤ s4.machine.gasLeft; rw [h4.gas]; omega)) (by omega) rfl fun s5 h5 reply5 => ?_
  refine replyWordStep h5 reply5 (post := 0x0 :: delta :: 0x1 :: token :: 0x4a73 :: 0x240 :: S) (cost := 2) (spent := 24)
    (by
      have advanced := Forward.step_push0 (r := ⟨0x5799, ctx, s5⟩) (dec_push hc (bs := []) (hb := by decide) (nextAt_trie (pc := 0x5799) (by decide +kernel))) enabled
          (by change 2 ≤ s5.machine.gasLeft; rw [h5.gas]; omega) (by dsimp only; rw [h5.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h5.stack] at advanced
      exact advanced) (by omega) rfl fun s6 h6 reply6 => ?_
  refine replyWordStep h6 reply6 (post := 0x240 :: delta :: 0x1 :: token :: 0x4a73 :: 0x0 :: S) (cost := 3) (spent := 27)
    (by
      exact Forward.step_swap (r := ⟨0x579a, ctx, s6⟩) (n := 4) (dec_plain hc (nextAt_trie (pc := 0x579a) (by decide +kernel)))
        (by dsimp only; rw [h6.stack]; rfl) (by change 3 ≤ s6.machine.gasLeft; rw [h6.gas]; omega)) (by omega) rfl fun s7 h7 reply7 => ?_
  refine replyWordStep h7 reply7 (post := 0x0 :: 0x240 :: delta :: 0x1 :: token :: 0x4a73 :: 0x0 :: S) (cost := 2) (spent := 29)
    (by
      have advanced := Forward.step_push0 (r := ⟨0x579b, ctx, s7⟩) (dec_push hc (bs := []) (hb := by decide) (nextAt_trie (pc := 0x579b) (by decide +kernel))) enabled
          (by change 2 ≤ s7.machine.gasLeft; rw [h7.gas]; omega) (by dsimp only; rw [h7.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h7.stack] at advanced
      exact advanced) (by omega) rfl fun s8 h8 reply8 => ?_
  refine replyWordStep h8 reply8 (post := 0x1 :: 0x240 :: delta :: 0x0 :: token :: 0x4a73 :: 0x0 :: S) (cost := 3) (spent := 32)
    (by
      exact Forward.step_swap (r := ⟨0x579c, ctx, s8⟩) (n := 2) (dec_plain hc (nextAt_trie (pc := 0x579c) (by decide +kernel)))
        (by dsimp only; rw [h8.stack]; rfl) (by change 3 ≤ s8.machine.gasLeft; rw [h8.gas]; omega)) (by omega) rfl fun s9 h9 reply9 => ?_
  refine replyWordStep h9 reply9 (post := 0x57ba :: 0x1 :: 0x240 :: delta :: 0x0 :: token :: 0x4a73 :: 0x0 :: S) (cost := 3) (spent := 35)
    (by
      have advanced := Forward.step_push (r := ⟨0x579d, ctx, s9⟩) (dec_push hc (bs := [0x57, 0xba]) (hb := by decide) (nextAt_trie (pc := 0x579d) (by decide +kernel))) (by decide)
          (by change 3 ≤ s9.machine.gasLeft; rw [h9.gas]; omega) (by dsimp only; rw [h9.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h9.stack] at advanced
      exact advanced) (by omega) rfl fun s10 h10 reply10 => ?_
  refine replyWordStep h10 reply10 (post := 0x240 :: delta :: 0x0 :: token :: 0x4a73 :: 0x0 :: S) (cost := 10) (spent := 45)
    (by
      exact Forward.step_jumpi_taken (r := ⟨0x57a0, ctx, s10⟩) (dec_jump hc (jumpAt_trie (pc := 0x57a0) (by decide +kernel))) h10.stack (by decide)
        (jumpable_of hc (by decide +kernel)) (by change 10 ≤ s10.machine.gasLeft; rw [h10.gas]; omega)) (by omega) rfl fun s11 h11 reply11 => ?_
  refine replyWordStep h11 reply11 (post := 0x240 :: delta :: 0x0 :: token :: 0x4a73 :: 0x0 :: S) (cost := 1) (spent := 46)
    (by
      have advanced := Forward.step_jumpdest (r := ⟨0x57ba, ctx, s11⟩) (dec_jump hc (jumpAt_trie (pc := 0x57ba) (by decide +kernel))) (by change 1 ≤ s11.machine.gasLeft; rw [h11.gas]; omega)
      dsimp only at advanced
      rw [h11.stack] at advanced
      exact advanced) (by omega) rfl fun s12 h12 reply12 => ?_
  refine replyWordStep h12 reply12 (post := delta :: 0x240 :: 0x0 :: token :: 0x4a73 :: 0x0 :: S) (cost := 3) (spent := 49)
    (by
      exact Forward.step_swap (r := ⟨0x57bb, ctx, s12⟩) (n := 0) (dec_plain hc (nextAt_trie (pc := 0x57bb) (by decide +kernel)))
        (by dsimp only; rw [h12.stack]; rfl) (by change 3 ≤ s12.machine.gasLeft; rw [h12.gas]; omega)) (by omega) rfl fun s13 h13 reply13 => ?_
  refine replyWordStep h13 reply13 (post := 0x0 :: 0x240 :: 0x0 :: token :: 0x4a73 :: delta :: S) (cost := 3) (spent := 52)
    (by
      exact Forward.step_swap (r := ⟨0x57bc, ctx, s13⟩) (n := 4) (dec_plain hc (nextAt_trie (pc := 0x57bc) (by decide +kernel)))
        (by dsimp only; rw [h13.stack]; rfl) (by change 3 ≤ s13.machine.gasLeft; rw [h13.gas]; omega)) (by omega) rfl fun s14 h14 reply14 => ?_
  refine replyWordStep h14 reply14 (post := 0x240 :: 0x0 :: token :: 0x4a73 :: delta :: S) (cost := 2) (spent := 54)
    (by
      exact Forward.step_pop (r := ⟨0x57bd, ctx, s14⟩) (dec_plain hc (nextAt_trie (pc := 0x57bd) (by decide +kernel))) h14.stack (by change 2 ≤ s14.machine.gasLeft; rw [h14.gas]; omega)) (by omega) rfl fun s15 h15 reply15 => ?_
  refine replyWordStep h15 reply15 (post := 0x57d6 :: 0x240 :: 0x0 :: token :: 0x4a73 :: delta :: S) (cost := 3) (spent := 57)
    (by
      have advanced := Forward.step_push (r := ⟨0x57be, ctx, s15⟩) (dec_push hc (bs := [0x57, 0xd6]) (hb := by decide) (nextAt_trie (pc := 0x57be) (by decide +kernel))) (by decide)
          (by change 3 ≤ s15.machine.gasLeft; rw [h15.gas]; omega) (by dsimp only; rw [h15.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h15.stack] at advanced
      exact advanced) (by omega) rfl fun s16 h16 reply16 => ?_
  refine replyWordStep h16 reply16 (post := 0x0 :: 0x240 :: 0x57d6 :: token :: 0x4a73 :: delta :: S) (cost := 3) (spent := 60)
    (by
      exact Forward.step_swap (r := ⟨0x57c1, ctx, s16⟩) (n := 1) (dec_plain hc (nextAt_trie (pc := 0x57c1) (by decide +kernel)))
        (by dsimp only; rw [h16.stack]; rfl) (by change 3 ≤ s16.machine.gasLeft; rw [h16.gas]; omega)) (by omega) rfl fun s17 h17 reply17 => ?_
  refine replyWordStep h17 reply17 (post := 0x240 :: 0x57d6 :: token :: 0x4a73 :: delta :: S) (cost := 2) (spent := 62)
    (by
      exact Forward.step_pop (r := ⟨0x57c2, ctx, s17⟩) (dec_plain hc (nextAt_trie (pc := 0x57c2) (by decide +kernel))) h17.stack (by change 2 ≤ s17.machine.gasLeft; rw [h17.gas]; omega)) (by omega) rfl fun s18 h18 reply18 => ?_
  refine replyWordStep h18 reply18 (post := 0x40 :: 0x240 :: 0x57d6 :: token :: 0x4a73 :: delta :: S) (cost := 3) (spent := 65)
    (by
      have advanced := Forward.step_push (r := ⟨0x57c3, ctx, s18⟩) (dec_push hc (bs := [0x40]) (hb := by decide) (nextAt_trie (pc := 0x57c3) (by decide +kernel))) (by decide)
          (by change 3 ≤ s18.machine.gasLeft; rw [h18.gas]; omega) (by dsimp only; rw [h18.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h18.stack] at advanced
      exact advanced) (by omega) rfl fun s19 h19 reply19 => ?_
  exact Reach.here ⟨rfl, rfl, h19, reply19⟩

/-- With a two-word reply, the size check falls through to the fixed-size decoder.
It takes 21 gas and preserves the stack, memory, and world. -/
theorem modifyReply_size64 {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G : Nat}
    (hc : ctx.code = code) (h : Sh W s S m G 0)
    (reply : s.machine.returnData.length = 64) (gas : 21 ≤ G) (room : S.length + 1 < 1024) :
    Reach ⟨0x57c5, ctx, s⟩ fun r => r.pc = 0x57cd ∧ r.context = ctx ∧ Sh W r.state S m G 21 := by
  have valid := dec_plain hc (pc := 0x57c5) (op := .returndatasize) (nextAt_trie (by decide +kernel))
  have enough : Gas.base ≤ s.machine.gasLeft := by rw [h.gas]; unfold Gas.base; omega
  have fits : s.machine.stack.length < 1024 := by rw [h.stack]; omega
  refine Reach.next (Forward.step_context (r := ⟨0x57c5, ctx, s⟩) rfl valid enough fits) ?_
  have size : Sh W (wordPost s (s.machine.returnData.length.toU256 :: s.machine.stack) Gas.base)
      (0x40 :: S) m G 2 := by
    refine ⟨?_, h.memory, ?_, by omega, h.world⟩
    · dsimp only [wordPost]; rw [reply, h.stack]; rfl
    · dsimp only [wordPost]; rw [h.gas]; rfl
  refine size.push hc (pc := 0x57c6) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) room 0x40 5 rfl rfl fun s' pushed => ?_
  refine pushed.binary hc (pc := 0x57c8) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by omega) 8 rfl fun s'' compared => ?_
  have test : Sh W s'' (0 :: S) m G 8 := compared
  refine test.push hc (pc := 0x57c9) [0x43, 0xa7] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) room 0x43a7 11 rfl rfl fun s''' branch => ?_
  exact branch.jumpi_fall hc (pc := 0x57cc) (jumpAt_trie (by decide +kernel)) (by omega) 21 rfl
    fun resume ready => Reach.here ⟨rfl, rfl, ready⟩

/-- The deployed allocator rounds the requested length to 32 bytes, advances
the free-memory pointer without wrapping, and returns with the tail intact.
Both the reply decoder and the notification use this routine. -/
private theorem callbackAllocatePaid {ctx : CallContext} {s : Frame.State} {W : World}
    {base length ret top : U256} {S : List U256} {m : Memory} {G c spent : Nat}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (base :: length :: ret :: S) m G c)
    (advance : base + U256.and (length + 0x1f)
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 = top)
    (noWrap : ¬ top < base) (belowLimit : ¬ top > (0xffffffffffffffff : U256))
    (jumpOk : jumpdestOk code ret.toNat = true) (price : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses m.size [(0x40, 32)]) - calculateMemoryGasCost m.size) = 3)
    (gas : c + 73 ≤ G) (room : S.length + 4 < 1024) (cost : c + 73 = spent)
    (k : ∀ s', Sh W s' S (m.write 0x40 top.toBytes) G spent → Reach ⟨ret.toNat, ctx, s'⟩ P) :
    Reach ⟨0x6ae, ctx, s⟩ P := by
  let mask : U256 := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0
  let rounded := U256.and (length + 0x1f) mask
  refine h.jumpdest hc (pc := 0x6ae) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x6af) 0 (S' := length :: base :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x6b0) [0x1f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1f (c + 7) rfl (by omega) fun _ h7 => ?_
  refine h7.push hc (pc := 0x6b2) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    mask (c + 10) rfl (by omega) fun _ h10 => ?_
  refine h10.swap hc (pc := 0x6d3) 1 (S' := length :: 0x1f :: mask :: base :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 13) (by omega) fun _ h13 => ?_
  refine h13.bin hc (pc := 0x6d4) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (length + 0x1f) rfl (c + 16) (by omega) fun _ h16 => ?_
  refine h16.bin hc (pc := 0x6d5) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    rounded rfl (c + 19) (by omega) fun _ h19 => ?_
  refine h19.dup hc (pc := 0x6d6) 1 (v := base) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.bin hc (pc := 0x6d7) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    top advance (c + 25) (by omega) fun _ h25 => ?_
  refine h25.swap hc (pc := 0x6d8) 0 (S' := base :: top :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 28) (by omega) fun _ h28 => ?_
  refine h28.dup hc (pc := 0x6d9) 1 (v := top) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 31) (by omega) fun _ h31 => ?_
  refine h31.bin hc (pc := 0x6da) (op := .lt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0 (by rw [U256.ltCheck, ite_eq_right noWrap]) (c + 34) (by omega) fun _ h34 => ?_
  refine h34.push hc (pc := 0x6db) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xffffffffffffffff (c + 37) rfl (by omega) fun _ h37 => ?_
  refine h37.dup hc (pc := 0x6e4) 2 (v := top) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 40) (by omega) fun _ h40 => ?_
  refine h40.bin hc (pc := 0x6e5) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0 (by rw [U256.gtCheck, ite_eq_right belowLimit]) (c + 43) (by omega) fun _ h43 => ?_
  refine h43.bin hc (pc := 0x6e6) (op := .or) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0 rfl (c + 46) (by omega) fun _ h46 => ?_
  refine h46.push hc (pc := 0x6e7) [0x06, 0xa9] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x6a9 (c + 49) rfl (by omega) fun _ h49 => ?_
  refine h49.jumpi_fall hc (pc := 0x6ea) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 59) (by omega) fun _ h59 => ?_
  refine h59.push hc (pc := 0x6eb) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x40 (c + 62) rfl (by omega) fun _ h62 => ?_
  refine h62.mstore hc (pc := 0x6ed) (nextAt_trie (by decide +kernel))
    (k := 3) price (by omega) (c + 65) (by omega) fun _ h65 => ?_
  exact h65.jump hc (pc := 0x6ee) (jumpAt_trie (by decide +kernel)) jumpOk
    (by omega) ret.toNat spent rfl (by omega) k

private theorem callbackAllocate {ctx : CallContext} {s : Frame.State} {W : World}
    {base length ret top : U256} {S : List U256} {m : Memory} {G c spent : Nat}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (base :: length :: ret :: S) m G c)
    (advance : base + U256.and (length + 0x1f)
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 = top)
    (noWrap : ¬ top < base) (belowLimit : ¬ top > (0xffffffffffffffff : U256))
    (jumpOk : jumpdestOk code ret.toNat = true) (size : m.size = 992)
    (gas : c + 73 ≤ G) (room : S.length + 4 < 1024) (cost : c + 73 = spent)
    (k : ∀ s', Sh W s' S (m.write 0x40 top.toBytes) G spent → Reach ⟨ret.toNat, ctx, s'⟩ P) :
    Reach ⟨0x6ae, ctx, s⟩ P :=
  callbackAllocatePaid hc h advance noWrap belowLimit jumpOk
    (by rw [size]; decide) gas room cost k

/-- The fixed-size reply path advances Solidity's free-memory pointer and enters the
decoder with the two-word reply window. -/
theorem modifyReply_allocate64 {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G : Nat}
    (hc : ctx.code = code) (h : Sh W s (0x40 :: 0x240 :: 0x57d6 :: S) m G 0)
    (memorySize : m.size = 992) (gas : 114 ≤ G) (room : S.length + 7 < 1024) :
    Reach ⟨0x57cd, ctx, s⟩ fun r => r.pc = 0x43e3 ∧ r.context = ctx ∧
      Sh W r.state (0x240 :: 0x280 :: 0x57d6 :: S) (m.write 0x40 (0x280 : U256).toBytes) G 114 := by
  let allocated := m.write 0x40 (0x280 : U256).toBytes
  refine h.push hc (pc := 0x57cd) [0x43, 0x93] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x4393 3 rfl rfl fun _ next => ?_
  have step1 : Sh W _ (0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 3 := next
  refine step1.dup hc (pc := 0x57d0) 1 rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 6 rfl fun _ next => ?_
  have step2 : Sh W _ (0x40 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 6 := next
  refine step2.dup hc (pc := 0x57d1) 3 rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 9 rfl fun _ next => ?_
  have step3 : Sh W _ (0x240 :: 0x40 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 9 := next
  refine step3.push hc (pc := 0x57d2) [0x06, 0xae] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x6ae 12 rfl rfl fun _ next => ?_
  have step4 : Sh W _ (0x6ae :: 0x240 :: 0x40 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 12 := next
  refine step4.jump hc (pc := 0x57d5) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega) 0x6ae 20 rfl rfl fun _ next => ?_
  have step5 : Sh W _ (0x240 :: 0x40 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 20 := next
  refine callbackAllocate (top := 0x280) (spent := 93) hc step5 (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) memorySize (by omega)
    (by simp only [List.length_cons]; omega) rfl fun _ step26 => ?_
  refine step26.jumpdest hc (pc := 0x4393) (jumpAt_trie (by decide +kernel)) (by omega) 94 rfl fun _ next => ?_
  have step27 : Sh W _ (0x40 :: 0x240 :: 0x57d6 :: S) allocated G 94 := next
  refine step27.dup hc (pc := 0x4394) 1 rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 97 rfl fun _ next => ?_
  have step28 : Sh W _ (0x240 :: 0x40 :: 0x240 :: 0x57d6 :: S) allocated G 97 := next
  refine step28.binary hc (pc := 0x4395) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 100 rfl fun _ next => ?_
  have step29 : Sh W _ (0x280 :: 0x240 :: 0x57d6 :: S) allocated G 100 := next
  refine step29.swap hc (pc := 0x4396) 0 rfl (nextAt_trie (by decide +kernel)) (by omega) 103 rfl fun _ next => ?_
  have step30 : Sh W _ (0x240 :: 0x280 :: 0x57d6 :: S) allocated G 103 := next
  refine step30.push hc (pc := 0x4397) [0x43, 0xe3] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x43e3 106 rfl rfl fun _ next => ?_
  have step31 : Sh W _ (0x43e3 :: 0x240 :: 0x280 :: 0x57d6 :: S) allocated G 106 := next
  refine step31.jump hc (pc := 0x439a) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega) 0x43e3 114 rfl rfl fun _ next => ?_
  have step32 : Sh W _ (0x240 :: 0x280 :: 0x57d6 :: S) allocated G 114 := next
  exact Reach.here ⟨rfl, rfl, step32⟩

/-- The fixed-size decoder reads the two words from the call's reply window and
returns to the modification continuation in 64 gas. -/
theorem modifyReply_decode64 {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G : Nat}
    (hc : ctx.code = code) (h : Sh W s (0x240 :: 0x280 :: 0x57d6 :: S) m G 0)
    (first : memorySizeAfterAccess m.size 0x240 32 = m.size)
    (second : memorySizeAfterAccess m.size 0x260 32 = m.size)
    (gas : 64 ≤ G) (room : S.length + 4 < 1024) :
    Reach ⟨0x43e3, ctx, s⟩ fun r => r.pc = 0x57d6 ∧ r.context = ctx ∧
      Sh W r.state (m.wordAt 0x260 :: m.wordAt 0x240 :: S) m G 64 := by
  refine h.jumpdest hc (pc := 0x43e3) (jumpAt_trie (by decide +kernel))
    (by omega) 1 rfl fun _ dest => ?_
  refine dest.swap hc (pc := 0x43e4) 1 rfl (nextAt_trie (by decide +kernel))
    (by omega) 4 rfl fun _ swapped => ?_
  refine swapped.swap hc (pc := 0x43e5) 0 rfl (nextAt_trie (by decide +kernel))
    (by omega) 7 rfl fun _ reordered => ?_
  have decodeArgs : Sh W _ (0x280 :: 0x57d6 :: 0x240 :: S) m G 7 := reordered
  refine decodeArgs.dup hc (pc := 0x43e6) 2 rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 10 rfl fun _ copied => ?_
  refine copied.push hc (pc := 0x43e7) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x40 13 rfl rfl fun _ limit => ?_
  refine limit.swap hc (pc := 0x43e9) 1 rfl (nextAt_trie (by decide +kernel))
    (by omega) 16 rfl fun _ bounds => ?_
  have interval : Sh W _ (0x280 :: 0x240 :: 0x40 :: 0x57d6 :: 0x240 :: S) m G 16 := bounds
  refine interval.binary hc (pc := 0x43ea) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 19 rfl fun _ length => ?_
  have size : Sh W _ (0x40 :: 0x40 :: 0x57d6 :: 0x240 :: S) m G 19 := length
  refine size.binary hc (pc := 0x43eb) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 22 rfl fun _ fits => ?_
  have condition : Sh W _ (0 :: 0x57d6 :: 0x240 :: S) m G 22 := fits
  refine condition.push hc (pc := 0x43ec) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x2a6 25 rfl rfl fun _ branch => ?_
  refine branch.jumpi_fall hc (pc := 0x43ef) (jumpAt_trie (by decide +kernel))
    (by omega) 35 rfl fun _ inBounds => ?_
  refine inBounds.push hc (pc := 0x43f0) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x20 38 rfl rfl fun _ spacing => ?_
  refine spacing.dup hc (pc := 0x43f2) 2 rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 41 rfl fun _ lowAddress => ?_
  refine lowAddress.mload hc (pc := 0x43f3) (nextAt_trie (by decide +kernel)) first
    (by omega) (by simp only [List.length_cons]; omega) (m.wordAt 0x240) rfl 44 rfl fun _ low => ?_
  refine low.swap hc (pc := 0x43f4) 2 rfl (nextAt_trie (by decide +kernel))
    (by omega) 47 rfl fun _ nextAddress => ?_
  have secondAddress : Sh W _ (0x240 :: 0x20 :: 0x57d6 :: m.wordAt 0x240 :: S) m G 47 := nextAddress
  refine secondAddress.binary hc (pc := 0x43f5) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 50 rfl fun _ highAddress => ?_
  refine highAddress.mload hc (pc := 0x43f6) (nextAt_trie (by decide +kernel)) second
    (by omega) (by simp only [List.length_cons]; omega) (m.wordAt 0x260) rfl 53 rfl fun _ high => ?_
  refine high.swap hc (pc := 0x43f7) 0 rfl (nextAt_trie (by decide +kernel))
    (by omega) 56 rfl fun _ returned => ?_
  exact returned.jump hc (pc := 0x43f8) (jumpAt_trie (by decide +kernel))
    (by decide +kernel) (by omega) 0x57d6 64 rfl rfl fun _ ready => Reach.here ⟨rfl, rfl, ready⟩

/-- From the return-data size check through the decoder's return, the fixed two-word
reply takes 199 gas. Updating Solidity's free-memory pointer leaves both reply words intact. -/
theorem modifyReply_read64 {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G : Nat}
    (hc : ctx.code = code) (h : Sh W s (0x40 :: 0x240 :: 0x57d6 :: S) m G 0)
    (reply : s.machine.returnData.length = 64) (memorySize : m.size = 992)
    (gas : 199 ≤ G) (room : S.length + 7 < 1024) :
    Reach ⟨0x57c5, ctx, s⟩ fun r => r.pc = 0x57d6 ∧ r.context = ctx ∧
      Sh W r.state (m.wordAt 0x260 :: m.wordAt 0x240 :: S)
        (m.write 0x40 (0x280 : U256).toBytes) G 199 := by
  refine (modifyReply_size64 hc h reply (by omega) (by simp only [List.length_cons]; omega)).trans ?_
  rintro ⟨_, _, state⟩ ⟨rfl, rfl, ready⟩
  have start := ready.regas (G' := G - 21) (c' := 0) (by omega) (by omega)
  refine (modifyReply_allocate64 hc start memorySize (by omega) room).trans ?_
  rintro ⟨_, _, entered⟩ ⟨rfl, rfl, allocated⟩
  let written := m.write 0x40 (0x280 : U256).toBytes
  have writtenSize : written.size = 992 :=
    (size_mstore memorySize (by decide) 0x40 0x280).trans (by decide)
  have first : memorySizeAfterAccess written.size 0x240 32 = written.size := by rw [writtenSize]; decide
  have second : memorySizeAfterAccess written.size 0x260 32 = written.size := by rw [writtenSize]; decide
  have decode := allocated.regas (G' := G - 135) (c' := 0) (by omega) (by omega)
  refine (modifyReply_decode64 hc decode first second (by omega) (by omega)).mono ?_
  rintro r ⟨pc, req, read⟩
  have low : written.wordAt 0x240 = m.wordAt 0x240 :=
    wordAt_mstore_ne m 0x240 0x40 0x280 (Or.inl (by decide))
  have high : written.wordAt 0x260 = m.wordAt 0x260 :=
    wordAt_mstore_ne m 0x260 0x40 0x280 (Or.inl (by decide))
  change Sh W r.state (written.wordAt 0x260 :: written.wordAt 0x240 :: S) written (G - 135) 64 at read
  rw [low, high] at read
  exact ⟨pc, req, read.regas (by omega) (by omega)⟩

/-- The successful two-word path from the caller's resumed state to the modification
continuation takes 264 gas. -/
theorem modifyReply_fromReturn64 {ctx : CallContext} {s : Frame.State} {W : World}
    {delta token : U256} {S : List U256} {m : Memory} {G : Nat}
    (hc : ctx.code = code) (enabled : ctx.block.rules.opcodes.push0 = true)
    (h : Sh W s (1 :: delta :: token :: 0x4a73 :: 0x240 :: S) m G 0)
    (reply : s.machine.returnData.length = 64) (memorySize : m.size = 992)
    (gas : 264 ≤ G) (room : S.length + 10 < 1024) :
    Reach ⟨0x5792, ctx, s⟩ fun r => r.pc = 0x57d6 ∧ r.context = ctx ∧
      Sh W r.state (m.wordAt 0x260 :: m.wordAt 0x240 :: token :: 0x4a73 :: delta :: S)
        (m.write 0x40 (0x280 : U256).toBytes) G 264 := by
  refine (modifyReply_beforeSize hc enabled h rfl (by omega) (by omega)).trans ?_
  rintro ⟨_, _, _⟩ ⟨rfl, rfl, ready, sameReply⟩
  have start := ready.regas (G' := G - 65) (c' := 0) (by omega) (by omega)
  refine (modifyReply_read64 hc start (by rw [sameReply]; exact reply)
    memorySize (by omega) (by simp only [List.length_cons]; omega)).mono ?_
  rintro r ⟨pc, context, read⟩
  exact ⟨pc, context, read.regas (by omega) (by omega)⟩

/-- Resuming the saved CALL checkpoint with a successful 64-byte result copies the actual
reply into the output window. The deployed continuation decodes both words and returns
with the child's world and the updated free-memory pointer. -/
theorem modifyReply_afterResume64 {ctx : CallContext} {child : Frame} {s : Frame.State}
    {W : World} {delta token : U256} {S : List U256} {output : Bytes}
    {childGas : Nat} {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (hc : ctx.code = code) (enabled : ctx.block.rules.opcodes.push0 = true)
    (noStateGas : ctx.block.rules.stateGas = none)
    (checkpoint : child.checkpoint.stack = delta :: token :: 0x4a73 :: 0x240 :: S)
    (memorySize : child.checkpoint.memory.size = 992)
    (reply : output.length = 64)
    (returned : resumeCaller ctx.block.rules child ⟨.call 0x240 64, false⟩
      (.ok (.success output childGas meter W sub trail)) = .ok s)
    (gas : 264 ≤ child.checkpoint.gasLeft + childGas) (room : S.length + 10 < 1024) :
    Reach ⟨0x5792, ctx, s⟩ fun r => r.pc = 0x57d6 ∧ r.context = ctx ∧
      Sh W r.state (Bytes.toU256 (output.drop 32) :: Bytes.toU256 (output.take 32) ::
          token :: 0x4a73 :: delta :: S)
        ((child.checkpoint.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes)
        (child.checkpoint.gasLeft + childGas) 264 := by
  let pending : Pending := ⟨.call 0x240 64, false⟩
  let result : Frame.Result := .success output childGas meter W sub trail
  let saved := child.checkpoint
  have fits : saved.machine.stack.length < 1024 := by
    change saved.stack.length < 1024
    rw [checkpoint]
    simp only [List.length_cons]
    omega
  have resumed := resume_success ctx.block.rules pending saved output childGas meter W sub trail
    fits (by rw [noStateGas]; intro impossible; cases impossible)
  let after := resumedState ctx.block.rules pending saved result
  have checked : resumeCaller ctx.block.rules child pending (.ok result) = .ok after := by
    simp only [resumeCaller,
      show resume ctx.block.rules pending child.checkpoint result = _ from resumed]
    rfl
  have same : s = after := Except.ok.inj (returned.symm.trans checked)
  subst s
  let m := saved.memory.write 0x240 output
  have capped : output.take 64 = output := List.take_of_length_le (by omega)
  have h :
      Sh W after (1 :: delta :: token :: 0x4a73 :: 0x240 :: S) m (saved.gasLeft + childGas) 0 := by
    dsimp only [after, resumedState, returnedMachine, absorbMeters]
    rw [noStateGas]
    refine ⟨?_, ?_, ?_, Nat.zero_le _, rfl⟩
    · change 1 :: saved.stack = _
      rw [checkpoint]
    · change saved.memory.write 0x240 (output.take 64) = m
      rw [capped]
    · change saved.gasLeft + childGas = saved.gasLeft + childGas - 0
      rw [Nat.sub_zero]
  have readData : after.machine.returnData.length = 64 := by
    dsimp only [after, resumedState, returnedMachine, absorbMeters]
    rw [noStateGas]
    exact reply
  have allocated : m.size = 992 :=
    size_write_of_inside memorySize (by decide) 0x240 output (by rw [reply]; decide)
  refine (modifyReply_fromReturn64 hc enabled h readData allocated gas room).mono ?_
  have lowBytes : (m.read 0x240 32).1 = output.take 32 := by
    have all := Memory.read_write_exact saved.memory 0x240 output
    change (m.read 0x240 output.length).1 = output at all
    rw [reply, show (64 : Nat) = 32 + 32 from rfl, Memory.read_append] at all
    have first := congrArg (fun bs : Bytes => bs.take 32) all
    rw [List.take_left' (Memory.read_length m 0x240 32)] at first
    exact first
  have highBytes : (m.read 0x260 32).1 = output.drop 32 := by
    have high := Memory.read_write_drop saved.memory 0x240 32 output (by omega)
    rwa [reply] at high
  rintro r ⟨pc, context, read⟩
  exact ⟨pc, context, read.stack_eq (by simp only [Memory.wordAt, lowBytes, highBytes])⟩

/-- The successful reply of the concrete child opened by the deployed modification call
reaches its continuation with both returned words and 264 gas spent by the caller. -/
theorem modifyChild_reply64 {ctx : CallContext} {s returnedState : Frame.State}
    {beforeWorld afterWorld : World} {v : Vals} {L acc childGas : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (R : Req ctx v) (memorySize : s.memory.size = 992) (reply : output.length = 64)
    (returned : resumeCaller ctx.block.rules (modifyChild ctx beforeWorld s v L acc)
      ⟨.call 0x240 64, false⟩ (.ok (.success output childGas meter afterWorld sub trail)) =
        .ok returnedState)
    (gas : 264 ≤ (modifyChild ctx beforeWorld s v L acc).checkpoint.gasLeft + childGas) :
    Reach ⟨0x5792, ctx, returnedState⟩ fun r => r.pc = 0x57d6 ∧ r.context = ctx ∧
      Sh afterWorld r.state
        (Bytes.toU256 (output.drop 32) :: Bytes.toU256 (output.take 32) ::
          v.t :: 0x4a73 :: (0x0 - v.x) :: (callRest v).drop 4)
        ((s.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes)
        ((modifyChild ctx beforeWorld s v L acc).checkpoint.gasLeft + childGas) 264 := by
  let child := modifyChild ctx beforeWorld s v L acc
  have memory : child.checkpoint.memory = s.memory := by
    change s.memory.extends [(0x240, 0x164), (0x240, 64)] = s.memory
    generalize s.memory = m at memorySize ⊢
    cases m with
    | mk data size wf =>
      change size = 992 at memorySize
      subst size
      have sizeEq : memorySizeAfterAccesses 992 [(0x240, 0x164), (0x240, 64)] = 992 := by
        decide
      simp only [Memory.extends, sizeEq]
  have decoded := modifyReply_afterResume64 (child := child) (S := (callRest v).drop 4)
    R.code (forks_opcodes _ R.fork).1 (forks_gas _ R.fork).2 rfl
    (by rw [memory]; exact memorySize) reply returned gas (by change 25 < 1024; decide)
  rwa [memory] at decoded

/-- The continuation tests the low byte of the position info word. A zero byte
returns to `0x4a73` in 65 gas with the two decoded words. A nonzero byte
enters `0x5a00` in 69 gas with the arguments for the next call. -/
theorem modifyReply_dispatch {ctx : CallContext} {s : Frame.State} {W : World}
    {high low token delta info : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (enabled : ctx.block.rules.opcodes.push0 = true)
    (h : Sh W s (high :: low :: token :: 0x4a73 :: delta :: info :: S) m G c)
    (gas : c + (if U256.and 0xff info = 0 then 65 else 69) ≤ G)
    (room : S.length + 8 < 1024) :
    Reach ⟨0x57d6, ctx, s⟩ fun r => r.context = ctx ∧
      ((U256.and 0xff info = 0 ∧ r.pc = 0x4a73 ∧
          Sh W r.state (high :: low :: S) m G (c + 65)) ∨
        (U256.and 0xff info ≠ 0 ∧ r.pc = 0x5a00 ∧
          Sh W r.state (token :: delta :: high :: 0x2b5 :: 0x4a73 :: high :: low :: S)
            m G (c + 69))) := by
  have commonGas : c + 65 ≤ G := by split at gas <;> omega
  refine h.jumpdest hc (pc := 0x57d6) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ h1 => ?_
  refine h1.swap hc (pc := 0x57d7) 0 rfl (nextAt_trie (by decide +kernel))
    (by omega) (c + 4) (by omega) fun _ h4 => ?_
  have swapped : Sh W _ (low :: high :: token :: 0x4a73 :: delta :: info :: S) m G (c + 4) := h4
  refine swapped.swap hc (pc := 0x57d8) 3 rfl (nextAt_trie (by decide +kernel))
    (by omega) (c + 7) (by omega) fun _ h7 => ?_
  have reordered : Sh W _ (delta :: high :: token :: 0x4a73 :: low :: info :: S) m G (c + 7) := h7
  refine reordered.push0 hc (pc := 0x57d9) (by decide) (nextAt_trie (by decide +kernel)) enabled
    (by omega) (by simp only [List.length_cons]; omega) (c + 9) (by omega) fun _ h9 => ?_
  refine h9.push hc (pc := 0x57da) [0x57, 0xa1] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x57a1 (c + 12) rfl (by omega) fun _ h12 => ?_
  refine h12.jump hc (pc := 0x57dd) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x57a1 (c + 20) rfl (by omega) fun _ h20 => ?_
  refine h20.jumpdest hc (pc := 0x57a1) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 21) (by omega) fun _ h21 => ?_
  refine h21.pop hc (pc := 0x57a2) (nextAt_trie (by decide +kernel))
    (by omega) (c + 23) (by omega) fun _ h23 => ?_
  refine h23.dup hc (pc := 0x57a3) 1 rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 26) (by omega) fun _ h26 => ?_
  have copied : Sh W _ (high :: delta :: high :: token :: 0x4a73 :: low :: info :: S) m G
      (c + 26) := h26
  refine copied.swap hc (pc := 0x57a4) 4 rfl (nextAt_trie (by decide +kernel))
    (by omega) (c + 29) (by omega) fun _ h29 => ?_
  have reordered : Sh W _ (low :: delta :: high :: token :: 0x4a73 :: high :: info :: S) m G
      (c + 29) := h29
  refine reordered.swap hc (pc := 0x57a5) 5 rfl (nextAt_trie (by decide +kernel))
    (by omega) (c + 32) (by omega) fun _ h32 => ?_
  have infoOnTop : Sh W _ (info :: delta :: high :: token :: 0x4a73 :: high :: low :: S) m G
      (c + 32) := h32
  refine infoOnTop.push hc (pc := 0x57a6) [0xff] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xff (c + 35) rfl (by omega) fun _ h35 => ?_
  refine h35.binary hc (pc := 0x57a8) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 38) (by omega) fun _ h38 => ?_
  have masked : Sh W _ (U256.and 0xff info :: delta :: high :: token :: 0x4a73 :: high :: low :: S)
      m G (c + 38) := h38
  refine masked.push hc (pc := 0x57a9) [0x57, 0xb1] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x57b1 (c + 41) rfl (by omega) fun _ h41 => ?_
  by_cases flag : U256.and 0xff info = 0
  · rw [flag] at h41
    refine h41.jumpi_fall hc (pc := 0x57ac) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 51) (by omega) fun _ h51 => ?_
    refine h51.pop hc (pc := 0x57ad) (nextAt_trie (by decide +kernel))
      (by omega) (c + 53) (by omega) fun _ h53 => ?_
    refine h53.pop hc (pc := 0x57ae) (nextAt_trie (by decide +kernel))
      (by omega) (c + 55) (by omega) fun _ h55 => ?_
    refine h55.pop hc (pc := 0x57af) (nextAt_trie (by decide +kernel))
      (by omega) (c + 57) (by omega) fun _ h57 => ?_
    refine h57.jump hc (pc := 0x57b0) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
      (by omega) 0x4a73 (c + 65) rfl (by omega) fun _ h65 => ?_
    exact Reach.here ⟨rfl, Or.inl ⟨flag, rfl, h65⟩⟩
  · rw [ite_eq_right flag] at gas
    refine h41.jumpi_taken hc (pc := 0x57ac) (jumpAt_trie (by decide +kernel)) flag
      (by decide +kernel) (by omega) 0x57b1 (c + 51) rfl (by omega) fun _ h51 => ?_
    refine h51.jumpdest hc (pc := 0x57b1) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 52) (by omega) fun _ h52 => ?_
    refine h52.push hc (pc := 0x57b2) [0x02, 0xb5] (by decide) (nextAt_trie (by decide +kernel))
      (by decide) (by omega) (by simp only [List.length_cons]; omega)
      0x2b5 (c + 55) rfl (by omega) fun _ h55 => ?_
    refine h55.swap hc (pc := 0x57b5) 2 rfl (nextAt_trie (by decide +kernel))
      (by omega) (c + 58) (by omega) fun _ h58 => ?_
    have callArgs : Sh W _ (token :: delta :: high :: 0x2b5 :: 0x4a73 :: high :: low :: S) m G
        (c + 58) := h58
    refine callArgs.push hc (pc := 0x57b6) [0x5a, 0x00] (by decide) (nextAt_trie (by decide +kernel))
      (by decide) (by omega) (by simp only [List.length_cons]; omega)
      0x5a00 (c + 61) rfl (by omega) fun _ h61 => ?_
    refine h61.jump hc (pc := 0x57b9) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
      (by omega) 0x5a00 (c + 69) rfl (by omega) fun _ h69 => ?_
    exact Reach.here ⟨rfl, Or.inr ⟨flag, rfl, h69⟩⟩

/-- After Jaune resumes the actual deployed CALL with a two-word success, the
position info dispatch takes 329 gas in total for a zero low byte and 333 gas
for a nonzero low byte. -/
theorem modifyChild_reply64_dispatch {ctx : CallContext} {s returnedState : Frame.State}
    {beforeWorld afterWorld : World} {v : Vals} {L acc childGas : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (R : Req ctx v) (memorySize : s.memory.size = 992) (reply : output.length = 64)
    (returned : resumeCaller ctx.block.rules (modifyChild ctx beforeWorld s v L acc)
      ⟨.call 0x240 64, false⟩ (.ok (.success output childGas meter afterWorld sub trail)) =
        .ok returnedState)
    (gas : (if U256.and 0xff v.info = 0 then 329 else 333) ≤
      (modifyChild ctx beforeWorld s v L acc).checkpoint.gasLeft + childGas) :
    let G := (modifyChild ctx beforeWorld s v L acc).checkpoint.gasLeft + childGas
    let m := (s.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes
    let high := Bytes.toU256 (output.drop 32)
    let low := Bytes.toU256 (output.take 32)
    let S := (callRest v).drop 5
    Reach ⟨0x5792, ctx, returnedState⟩ fun r => r.context = ctx ∧
      ((U256.and 0xff v.info = 0 ∧ r.pc = 0x4a73 ∧
          Sh afterWorld r.state (high :: low :: S) m G 329) ∨
        (U256.and 0xff v.info ≠ 0 ∧ r.pc = 0x5a00 ∧
          Sh afterWorld r.state
            (v.t :: (0x0 - v.x) :: high :: 0x2b5 :: 0x4a73 :: high :: low :: S) m G 333)) := by
  dsimp only
  refine (modifyChild_reply64 R memorySize reply returned (by split at gas <;> omega)).trans ?_
  rintro ⟨_, _, _⟩ ⟨rfl, rfl, decoded⟩
  refine modifyReply_dispatch (info := v.info) (S := (callRest v).drop 5)
    R.code (forks_opcodes _ R.fork).1 decoded ?_ (by change 22 < 1024; decide)
  split <;> rename_i flag
  · rw [ite_eq_left flag] at gas
    exact gas
  · rw [ite_eq_right flag] at gas
    exact gas

/-- The shared checked-narrowing routine at `0x592c` returns a signed
128-bit value when sign extension leaves it unchanged. -/
private theorem replyCheckInt128 {ctx : CallContext} {s : Frame.State} {W : World}
    {x ret : U256} {S : List U256} {m : Memory} {G c spent : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (x :: ret :: S) m G c)
    (fits : U256.signextend 0xf x = x) (jumpable : jumpdestOk code ret.toNat = true)
    (gas : c + 45 ≤ G) (room : S.length + 4 < 1024) (cost : c + 45 = spent)
    (k : ∀ s', Sh W s' (x :: S) m G spent → Reach ⟨ret.toNat, ctx, s'⟩ P) :
    Reach ⟨0x592c, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x592c) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ h1 => ?_
  refine h1.swap hc (pc := 0x592d) 0 (S' := ret :: x :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.dup hc (pc := 0x592e) 1 (v := x) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.push hc (pc := 0x592f) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xf (c + 10) rfl (by omega) fun _ h10 => ?_
  refine h10.binLow hc (pc := 0x5931) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    x fits (c + 15) (by omega) fun _ h15 => ?_
  refine h15.swap hc (pc := 0x5932) 1 (S' := x :: ret :: x :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 18) (by omega) fun _ h18 => ?_
  refine h18.dup hc (pc := 0x5933) 2 (v := x) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 21) (by omega) fun _ h21 => ?_
  refine h21.bin hc (pc := 0x5934) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0 (U256.sub_self x) (c + 24) (by omega) fun _ h24 => ?_
  refine h24.push hc (pc := 0x5935) [0x50, 0x88] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x5088 (c + 27) rfl (by omega) fun _ h27 => ?_
  refine h27.jumpi_fall hc (pc := 0x5938) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 37) (by omega) fun _ h37 => ?_
  refine h37.jump hc (pc := 0x5939) (jumpAt_trie (by decide +kernel)) jumpable
    (by omega) ret.toNat spent rfl (by omega) k

/-- The first signed subtraction and width check leave the lower halves
to be processed at `0x50c5`. -/
private theorem replySubtractUpper {ctx : CallContext} {s : Frame.State} {W : World}
    {first second : U256} {S : List U256} {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (enabled : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (second :: first :: 0x435d :: S) m G c)
    (upperFits : let diff := U256.arithmeticShiftRight first 128 - U256.arithmeticShiftRight second 128
      U256.signextend 0xf diff = diff)
    (gas : c + 102 ≤ G) (room : S.length + 9 < 1024)
    (k : ∀ s', Sh W s'
      ((U256.arithmeticShiftRight first 128 - U256.arithmeticShiftRight second 128) ::
        first :: 0x50d3 :: second :: 0x435d :: S) m G (c + 102) → Reach ⟨0x50c5, ctx, s'⟩ P) :
    Reach ⟨0x4a73, ctx, s⟩ P := by
  let upper := U256.arithmeticShiftRight first 128 - U256.arithmeticShiftRight second 128
  refine h.jumpdest hc (pc := 0x4a73) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x4a74) 0 (S' := (first :: second :: 0x435d :: S)) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x4a75) [0x50, 0xb0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x50b0 (c + 7) rfl (by omega) fun _ h7 => ?_
  refine h7.jump hc (pc := 0x4a78) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x50b0 (c + 15) rfl (by omega) fun _ h15 => ?_
  refine h15.jumpdest hc (pc := 0x50b0) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 16) (by omega) fun _ h16 => ?_
  refine h16.push hc (pc := 0x50b1) [0x50, 0xd3] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x50d3 (c + 19) rfl (by omega) fun _ h19 => ?_
  refine h19.swap hc (pc := 0x50b4) 0 (S' := (first :: 0x50d3 :: second :: 0x435d :: S)) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.push hc (pc := 0x50b5) [0x50, 0xc5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x50c5 (c + 25) rfl (by omega) fun _ h25 => ?_
  refine h25.dup hc (pc := 0x50b8) 3 (v := second) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 28) (by omega) fun _ h28 => ?_
  refine h28.push hc (pc := 0x50b9) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x80 (c + 31) rfl (by omega) fun _ h31 => ?_
  refine h31.sar hc (pc := 0x50bb) (nextAt_trie (by decide +kernel)) enabled
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.arithmeticShiftRight second 128) rfl (c + 34) (by omega) fun _ h34 => ?_
  refine h34.dup hc (pc := 0x50bc) 2 (v := first) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 37) (by omega) fun _ h37 => ?_
  refine h37.push hc (pc := 0x50bd) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x80 (c + 40) rfl (by omega) fun _ h40 => ?_
  refine h40.sar hc (pc := 0x50bf) (nextAt_trie (by decide +kernel)) enabled
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.arithmeticShiftRight first 128) rfl (c + 43) (by omega) fun _ h43 => ?_
  refine h43.bin hc (pc := 0x50c0) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    upper rfl (c + 46) (by omega) fun _ h46 => ?_
  refine h46.push hc (pc := 0x50c1) [0x59, 0x2c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x592c (c + 49) rfl (by omega) fun _ h49 => ?_
  refine h49.jump hc (pc := 0x50c4) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x592c (c + 57) rfl (by omega) fun _ h57 => ?_
  refine replyCheckInt128 (ret := 0x50c5) (spent := c + 102) hc h57 upperFits (by decide +kernel)
    (by omega) (by simp only [List.length_cons]; omega) (by omega) k

/-- On the zero-byte continuation the deployed caller subtracts the signed
128-bit halves of the first reply word and the corresponding second word.
When both differences fit, it returns their packed representation at
`0x435d` after 214 gas, preserving memory and world. -/
theorem modifyReply_subtractPacked {ctx : CallContext} {s : Frame.State} {W : World}
    {first second : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (enabled : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (second :: first :: 0x435d :: S) m G c)
    (upperFits : let diff := U256.arithmeticShiftRight first 128 - U256.arithmeticShiftRight second 128
      U256.signextend 0xf diff = diff)
    (lowerFits : let diff := U256.signextend 0xf first - U256.signextend 0xf second
      U256.signextend 0xf diff = diff)
    (gas : c + 214 ≤ G) (room : S.length + 9 < 1024) :
    let upper := U256.arithmeticShiftRight first 128 - U256.arithmeticShiftRight second 128
    let lower := U256.signextend 0xf first - U256.signextend 0xf second
    Reach ⟨0x4a73, ctx, s⟩ fun r => r.pc = 0x435d ∧ r.context = ctx ∧
      Sh W r.state (U256.or (upper <<< (128 : Nat)) (U256.and 0xffffffffffffffffffffffffffffffff lower) :: S)
        m G (c + 214) := by
  dsimp only
  let upper := U256.arithmeticShiftRight first 128 - U256.arithmeticShiftRight second 128
  let lower := U256.signextend 0xf first - U256.signextend 0xf second
  let mask : U256 := 0xffffffffffffffffffffffffffffffff
  refine replySubtractUpper hc enabled h upperFits (by omega) room fun _ h102 => ?_
  refine h102.jumpdest hc (pc := 0x50c5) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 103) (by omega) fun _ h103 => ?_
  refine h103.swap hc (pc := 0x50c6) 2 (S' := (second :: first :: 0x50d3 :: upper :: 0x435d :: S)) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 106) (by omega) fun _ h106 => ?_
  refine h106.push hc (pc := 0x50c7) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xf (c + 109) rfl (by omega) fun _ h109 => ?_
  refine h109.binLow hc (pc := 0x50c9) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.signextend 0xf second) rfl (c + 114) (by omega) fun _ h114 => ?_
  refine h114.swap hc (pc := 0x50ca) 0 (S' := (first :: (U256.signextend 0xf second) :: 0x50d3 :: upper :: 0x435d :: S)) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 117) (by omega) fun _ h117 => ?_
  refine h117.push hc (pc := 0x50cb) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xf (c + 120) rfl (by omega) fun _ h120 => ?_
  refine h120.binLow hc (pc := 0x50cd) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.signextend 0xf first) rfl (c + 125) (by omega) fun _ h125 => ?_
  refine h125.bin hc (pc := 0x50ce) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    lower rfl (c + 128) (by omega) fun _ h128 => ?_
  refine h128.push hc (pc := 0x50cf) [0x59, 0x2c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x592c (c + 131) rfl (by omega) fun _ h131 => ?_
  refine h131.jump hc (pc := 0x50d2) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x592c (c + 139) rfl (by omega) fun _ h139 => ?_
  refine replyCheckInt128 (ret := 0x50d3) (spent := c + 184) hc h139 lowerFits (by decide +kernel)
    (by omega) (by simp only [List.length_cons]; omega) (by omega) fun _ h184 => ?_
  refine h184.jumpdest hc (pc := 0x50d3) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 185) (by omega) fun _ h185 => ?_
  refine h185.push hc (pc := 0x50d4) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    mask (c + 188) rfl (by omega) fun _ h188 => ?_
  refine h188.bin hc (pc := 0x50e5) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.and mask lower) rfl (c + 191) (by omega) fun _ h191 => ?_
  refine h191.swap hc (pc := 0x50e6) 0 (S' := (upper :: (U256.and mask lower) :: 0x435d :: S)) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 194) (by omega) fun _ h194 => ?_
  refine h194.push hc (pc := 0x50e7) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x80 (c + 197) rfl (by omega) fun _ h197 => ?_
  refine h197.shl hc (pc := 0x50e9) (nextAt_trie (by decide +kernel)) enabled
    (by omega) (by simp only [List.length_cons]; omega)
    (upper <<< (128 : Nat)) rfl (c + 200) (by omega) fun _ h200 => ?_
  refine h200.bin hc (pc := 0x50ea) (op := .or) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.or (upper <<< (128 : Nat)) (U256.and mask lower)) rfl (c + 203) (by omega) fun _ h203 => ?_
  refine h203.swap hc (pc := 0x50eb) 0 (S' := (0x435d :: (U256.or (upper <<< (128 : Nat)) (U256.and mask lower)) :: S)) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 206) (by omega) fun _ h206 => ?_
  refine h206.jump hc (pc := 0x50ec) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x435d (c + 214) rfl (by omega) fun _ h214 => ?_
  exact Reach.here ⟨rfl, rfl, h214⟩

/-- On the zero-byte branch, the deployed caller takes 543 gas from
successful resumption through both signed-width checks to the packed
difference at pc `0x435d`. -/
theorem modifyChild_reply64_subtractPacked {ctx : CallContext} {s returnedState : Frame.State}
    {beforeWorld afterWorld : World} {v : Vals} {L acc childGas : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (R : Req ctx v) (memorySize : s.memory.size = 992) (reply : output.length = 64)
    (returned : resumeCaller ctx.block.rules (modifyChild ctx beforeWorld s v L acc)
      ⟨.call 0x240 64, false⟩ (.ok (.success output childGas meter afterWorld sub trail)) =
        .ok returnedState)
    (flag : U256.and 0xff v.info = 0)
    (upperFits :
      let diff := U256.arithmeticShiftRight (Bytes.toU256 (output.take 32)) 128 -
        U256.arithmeticShiftRight (Bytes.toU256 (output.drop 32)) 128
      U256.signextend 0xf diff = diff)
    (lowerFits :
      let diff := U256.signextend 0xf (Bytes.toU256 (output.take 32)) -
        U256.signextend 0xf (Bytes.toU256 (output.drop 32))
      U256.signextend 0xf diff = diff)
    (gas : 543 ≤ (modifyChild ctx beforeWorld s v L acc).checkpoint.gasLeft + childGas) :
    let first := Bytes.toU256 (output.take 32)
    let second := Bytes.toU256 (output.drop 32)
    let upper := U256.arithmeticShiftRight first 128 - U256.arithmeticShiftRight second 128
    let lower := U256.signextend 0xf first - U256.signextend 0xf second
    Reach ⟨0x5792, ctx, returnedState⟩ fun r => r.pc = 0x435d ∧ r.context = ctx ∧
      Sh afterWorld r.state
        (U256.or (upper <<< (128 : Nat)) (U256.and 0xffffffffffffffffffffffffffffffff lower) ::
          (callRest v).drop 6)
        ((s.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes)
        ((modifyChild ctx beforeWorld s v L acc).checkpoint.gasLeft + childGas) 543 := by
  dsimp only
  refine (modifyChild_reply64_dispatch R memorySize reply returned (by rw [ite_eq_left flag]; omega)).trans ?_
  rintro ⟨_, _, _⟩ ⟨rfl, zero | nonzero⟩
  · rcases zero with ⟨_, rfl, ready⟩
    exact modifyReply_subtractPacked (S := (callRest v).drop 6)
      R.code (forks_opcodes _ R.fork).2 ready upperFits lowerFits gas (by change 22 < 1024; decide)
  · exact (nonzero.1 flag).elim

/-- The call target read from the PositionManager's subscriber mapping at slot 7. -/
def subscriberWord (W : World) (ctx : CallContext) (token : U256) : U256 :=
  U256.and ((Jaune.State.get W.state ctx.recipient).storage.get (keccakTwoWords token 7))
    0xffffffffffffffffffffffffffffffffffffffff

/-- The scratch memory hashed to find the subscriber for this token. -/
def subscriberScratch (m : Memory) (token : U256) : Memory :=
  (m.write 0 token.toBytes).write 0x20 (7 : U256).toBytes

/-- The notification path hashes the two scratch words, reads the subscriber
address from slot 7, and loads the existing free-memory pointer. The caller
pays at most 2201 gas, with the storage access priced cold in this bound. -/
theorem subscriber_lookup {ctx : CallContext} {s : Frame.State} {W : World}
    {token delta first second : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (token :: delta :: second :: 0x2b5 :: 0x4a73 :: second :: first :: S) m G c)
    (size : m.size = 992) (free : m.wordAt 0x40 = 0x280)
    (gas : c + 2201 ≤ G) (room : S.length + 12 < 1024) :
    Reach ⟨0x5a00, ctx, s⟩ fun r => r.pc = 0x5a20 ∧ r.context = ctx ∧
      ∃ G', G ≤ G' ∧ G' ≤ G + 2000 ∧
        Sh W r.state (0x280 :: delta :: second :: token :: 0x5a6a ::
          subscriberWord W ctx token :: 0x2b5 :: 0x4a73 :: second :: first :: S)
          (subscriberScratch m token) G' (c + 2201) := by
  have push0 := (forks_opcodes _ fork).1
  have shifts := (forks_opcodes _ fork).2
  let tokenMemory := m.write 0 token.toBytes
  let scratch := subscriberScratch m token
  have tokenSize : tokenMemory.size = 992 :=
    (size_mstore size (by decide) 0 token).trans (by decide)
  have scratchSize : scratch.size = 992 :=
    (size_mstore tokenSize (by decide) 0x20 7).trans (by decide)
  have tokenWord : scratch.wordAt 0 = token :=
    (wordAt_mstore_ne tokenMemory 0 0x20 7 (Or.inr (by decide))).trans
      (wordAt_mstore m 0 token)
  have slotWord : scratch.wordAt 0x20 = 7 := wordAt_mstore tokenMemory 0x20 7
  have scratchFree : scratch.wordAt 0x40 = 0x280 :=
    (wordAt_mstore_ne tokenMemory 0x40 0x20 7 (Or.inl (by decide))).trans
      ((wordAt_mstore_ne m 0x40 0 token (Or.inl (by decide))).trans free)
  let subscriber := subscriberWord W ctx token
  refine h.jumpdest hc (pc := 0x5a00) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x5a01) [0x5a, 0x6a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x5a6a (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.swap hc (pc := 0x5a04) 1 (S' := delta :: token :: 0x5a6a :: second :: 0x2b5 :: 0x4a73 :: second :: first :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.swap hc (pc := 0x5a05) 2 (S' := second :: token :: 0x5a6a :: delta :: 0x2b5 :: 0x4a73 :: second :: first :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.dup hc (pc := 0x5a06) 1 (v := token) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 13) (by omega) fun _ h13 => ?_
  refine h13.push0 hc (pc := 0x5a07) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 15) (by omega) fun _ h15 => ?_
  refine h15.mstore hc (pc := 0x5a08) (nextAt_trie (by decide +kernel))
    (k := 3) (by rw [size]; decide) (by omega) (c + 18) (by omega) fun _ h18 => ?_
  have withToken : Sh W _ (second :: token :: 0x5a6a :: delta :: 0x2b5 :: 0x4a73 ::
      second :: first :: S) tokenMemory G (c + 18) := h18
  refine withToken.push hc (pc := 0x5a09) [0x07] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    7 (c + 21) rfl (by omega) fun _ h21 => ?_
  refine h21.push hc (pc := 0x5a0b) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x20 (c + 24) rfl (by omega) fun _ h24 => ?_
  refine h24.mstore hc (pc := 0x5a0d) (nextAt_trie (by decide +kernel))
    (k := 3) (by rw [tokenSize]; decide) (by omega) (c + 27) (by omega) fun _ h27 => ?_
  have withScratch : Sh W _ (second :: token :: 0x5a6a :: delta :: 0x2b5 :: 0x4a73 ::
      second :: first :: S) scratch G (c + 27) := h27
  refine withScratch.push hc (pc := 0x5a0e) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    1 (c + 30) rfl (by omega) fun _ h30 => ?_
  refine h30.push hc (pc := 0x5a10) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    1 (c + 33) rfl (by omega) fun _ h33 => ?_
  refine h33.push hc (pc := 0x5a12) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xa0 (c + 36) rfl (by omega) fun _ h36 => ?_
  refine h36.shl hc (pc := 0x5a14) (nextAt_trie (by decide +kernel)) shifts
    (by omega) (by simp only [List.length_cons]; omega)
    0x10000000000000000000000000000000000000000 (by decide +kernel) (c + 39) (by omega) fun _ h39 => ?_
  refine h39.bin hc (pc := 0x5a15) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) (c + 42) (by omega) fun _ h42 => ?_
  refine h42.push hc (pc := 0x5a16) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x40 (c + 45) rfl (by omega) fun _ h45 => ?_
  refine h45.push0 hc (pc := 0x5a18) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 47) (by omega) fun _ h47 => ?_
  refine h47.keccak hc (pc := 0x5a19) (nextAt_trie (by decide +kernel))
    (by rw [scratchSize]; decide) (k := 42) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    (keccakTwoWords token 7) (twoWords_window _ 0 token 7 tokenWord slotWord) (c + 89) (by omega) fun _ h89 => ?_
  refine h89.sload hc (pc := 0x5a1a) (nextAt_trie (by decide +kernel)) fork (by omega)
    (by simp only [List.length_cons]; omega) (c + 2189) (by omega) fun _ G' remaining remainingMax h2189 => ?_
  refine h2189.bin hc (pc := 0x5a1b) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    subscriber rfl (c + 2192) (by omega) fun _ h2192 => ?_
  refine h2192.swap hc (pc := 0x5a1c) 3 (S' := delta :: second :: token :: 0x5a6a :: subscriber :: 0x2b5 :: 0x4a73 :: second :: first :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 2195) (by omega) fun _ h2195 => ?_
  refine h2195.push hc (pc := 0x5a1d) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x40 (c + 2198) rfl (by omega) fun _ h2198 => ?_
  refine h2198.mload hc (pc := 0x5a1f) (nextAt_trie (by decide +kernel))
    (by rw [scratchSize]; decide) (by omega) (by simp only [List.length_cons]; omega)
    0x280 scratchFree (c + 2201) (by omega) fun _ h2201 => ?_
  exact Reach.here ⟨rfl, rfl, G', remaining, remainingMax, h2201⟩

/-- The selector word written before the three notification arguments. -/
private def subscriberSelectorWord : U256 :=
  0xd8865c2700000000000000000000000000000000000000000000000000000000

/-- The notification's bytes object at `0x280`, with its length word and
100 bytes of data beginning at `0x2a0`. -/
def subscriberCallMemory (m : Memory) (token delta second : U256) : Memory :=
  let withSelector := m.write 0x2a0 subscriberSelectorWord.toBytes
  let withToken := withSelector.write 0x2a4 token.toBytes
  let withDelta := withToken.write 0x2c4 delta.toBytes
  let withSecond := withDelta.write 0x2e4 second.toBytes
  withSecond.write 0x280 (0x64 : U256).toBytes

/-- Before updating Solidity's free-memory pointer, the nonzero-byte path
writes the selector, token, liquidity delta, and second reply word into the
notification's input buffer. -/
theorem subscriber_payload {ctx : CallContext} {s : Frame.State} {W : World}
    {token delta first second subscriber : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code)
    (h : Sh W s (0x280 :: delta :: second :: token :: 0x5a6a :: subscriber ::
      0x2b5 :: 0x4a73 :: second :: first :: S) m G c)
    (size : m.size = 992) (gas : c + 83 ≤ G) (room : S.length + 14 < 1024) :
    Reach ⟨0x5a20, ctx, s⟩ fun r => r.pc = 0x6ae ∧ r.context = ctx ∧
      r.state.machine.memory.size = 992 ∧ Sh W r.state (0x280 :: 0x84 :: 0x5a64 :: 0x280 :: 0x5a6a :: subscriber ::
        0x2b5 :: 0x4a73 :: second :: first :: S) (subscriberCallMemory m token delta second)
        G (c + 83) := by
  let selectorMemory := m.write 0x2a0 subscriberSelectorWord.toBytes
  let tokenMemory := selectorMemory.write 0x2a4 token.toBytes
  let deltaMemory := tokenMemory.write 0x2c4 delta.toBytes
  let secondMemory := deltaMemory.write 0x2e4 second.toBytes
  let callMemory := subscriberCallMemory m token delta second
  have selectorSize : selectorMemory.size = 992 :=
    (size_mstore size (by decide) 0x2a0 subscriberSelectorWord).trans (by decide)
  have tokenSize : tokenMemory.size = 992 :=
    (size_mstore selectorSize (by decide) 0x2a4 token).trans (by decide)
  have deltaSize : deltaMemory.size = 992 :=
    (size_mstore tokenSize (by decide) 0x2c4 delta).trans (by decide)
  have secondSize : secondMemory.size = 992 :=
    (size_mstore deltaSize (by decide) 0x2e4 second).trans (by decide)
  refine h.swap hc (pc := 0x5a20) 2 (S' := token :: delta :: second :: 0x280 :: 0x5a6a :: subscriber :: 0x2b5 :: 0x4a73 :: second :: first :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 3) (by omega) fun _ h3 => ?_
  refine h3.push hc (pc := 0x5a21) [0xd8, 0x86, 0x5c, 0x27, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    subscriberSelectorWord (c + 6) (by decide +kernel) (by omega) fun _ h6 => ?_
  refine h6.push hc (pc := 0x5a42) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x20 (c + 9) rfl (by omega) fun _ h9 => ?_
  refine h9.dup hc (pc := 0x5a44) 5 (v := 0x280) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 12) (by omega) fun _ h12 => ?_
  refine h12.bin hc (pc := 0x5a45) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0x2a0 rfl (c + 15) (by omega) fun _ h15 => ?_
  refine h15.mstore hc (pc := 0x5a46) (nextAt_trie (by decide +kernel))
    (k := 3) (by rw [size]; decide) (by omega) (c + 18) (by omega) fun _ h18 => ?_
  have withSelector : Sh W _ (token :: delta :: second :: 0x280 :: 0x5a6a :: subscriber :: 0x2b5 :: 0x4a73 :: second :: first :: S)
      selectorMemory G (c + 18) := h18
  refine withSelector.push hc (pc := 0x5a47) [0x24] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x24 (c + 21) rfl (by omega) fun _ h21 => ?_
  refine h21.dup hc (pc := 0x5a49) 4 (v := 0x280) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 24) (by omega) fun _ h24 => ?_
  refine h24.bin hc (pc := 0x5a4a) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0x2a4 rfl (c + 27) (by omega) fun _ h27 => ?_
  refine h27.mstore hc (pc := 0x5a4b) (nextAt_trie (by decide +kernel))
    (k := 3) (by rw [selectorSize]; decide) (by omega) (c + 30) (by omega) fun _ h30 => ?_
  have withToken : Sh W _ (delta :: second :: 0x280 :: 0x5a6a :: subscriber :: 0x2b5 :: 0x4a73 :: second :: first :: S)
      tokenMemory G (c + 30) := h30
  refine withToken.push hc (pc := 0x5a4c) [0x44] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x44 (c + 33) rfl (by omega) fun _ h33 => ?_
  refine h33.dup hc (pc := 0x5a4e) 3 (v := 0x280) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 36) (by omega) fun _ h36 => ?_
  refine h36.bin hc (pc := 0x5a4f) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0x2c4 rfl (c + 39) (by omega) fun _ h39 => ?_
  refine h39.mstore hc (pc := 0x5a50) (nextAt_trie (by decide +kernel))
    (k := 3) (by rw [tokenSize]; decide) (by omega) (c + 42) (by omega) fun _ h42 => ?_
  have withDelta : Sh W _ (second :: 0x280 :: 0x5a6a :: subscriber :: 0x2b5 :: 0x4a73 :: second :: first :: S)
      deltaMemory G (c + 42) := h42
  refine withDelta.push hc (pc := 0x5a51) [0x64] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x64 (c + 45) rfl (by omega) fun _ h45 => ?_
  refine h45.dup hc (pc := 0x5a53) 2 (v := 0x280) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 48) (by omega) fun _ h48 => ?_
  refine h48.bin hc (pc := 0x5a54) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0x2e4 rfl (c + 51) (by omega) fun _ h51 => ?_
  refine h51.mstore hc (pc := 0x5a55) (nextAt_trie (by decide +kernel))
    (k := 3) (by rw [deltaSize]; decide) (by omega) (c + 54) (by omega) fun _ h54 => ?_
  have withSecond : Sh W _ (0x280 :: 0x5a6a :: subscriber :: 0x2b5 :: 0x4a73 :: second :: first :: S)
      secondMemory G (c + 54) := h54
  refine withSecond.push hc (pc := 0x5a56) [0x64] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x64 (c + 57) rfl (by omega) fun _ h57 => ?_
  refine h57.dup hc (pc := 0x5a58) 1 (v := 0x280) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 60) (by omega) fun _ h60 => ?_
  refine h60.mstore hc (pc := 0x5a59) (nextAt_trie (by decide +kernel))
    (k := 3) (by rw [secondSize]; decide) (by omega) (c + 63) (by omega) fun _ h63 => ?_
  have withLength : Sh W _ (0x280 :: 0x5a6a :: subscriber :: 0x2b5 :: 0x4a73 :: second :: first :: S)
      callMemory G (c + 63) := h63
  refine withLength.push hc (pc := 0x5a5a) [0x5a, 0x64] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x5a64 (c + 66) rfl (by omega) fun _ h66 => ?_
  refine h66.push hc (pc := 0x5a5d) [0x84] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x84 (c + 69) rfl (by omega) fun _ h69 => ?_
  refine h69.dup hc (pc := 0x5a5f) 2 (v := 0x280) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 72) (by omega) fun _ h72 => ?_
  refine h72.push hc (pc := 0x5a60) [0x06, 0xae] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x6ae (c + 75) rfl (by omega) fun _ h75 => ?_
  refine h75.jump hc (pc := 0x5a63) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x6ae (c + 83) rfl (by omega) fun _ h83 => ?_
  have callSize : callMemory.size = 992 :=
    (size_mstore secondSize (by decide) 0x280 0x64).trans (by decide)
  exact Reach.here ⟨rfl, rfl, (by rw [h83.memory]; exact callSize), h83⟩

/-- The deployed writes produce a length of 100 and the ABI selector followed
by the three arguments in the notification's bytes object. -/
theorem subscriberCallMemory_bytes (m : Memory) (token delta second : U256) :
    let prepared := subscriberCallMemory m token delta second
    prepared.wordAt 0x280 = 100 ∧
      (prepared.read 0x2a0 100).1 =
        [0xd8, 0x86, 0x5c, 0x27] ++ token.toBytes ++ delta.toBytes ++ second.toBytes := by
  dsimp only
  let mSel := m.write 0x2a0 subscriberSelectorWord.toBytes
  let mTok := mSel.write 0x2a4 token.toBytes
  let mDelta := mTok.write 0x2c4 delta.toBytes
  let mSecond := mDelta.write 0x2e4 second.toBytes
  let prepared := mSecond.write 0x280 (0x64 : U256).toBytes
  change prepared.wordAt 0x280 = 100 ∧ _
  refine ⟨wordAt_mstore mSecond 0x280 0x64, ?_⟩
  have sel : (prepared.read 0x2a0 4).1 = [0xd8, 0x86, 0x5c, 0x27] := by
    change ((mSecond.write 0x280 (0x64 : U256).toBytes).read 0x2a0 4).1 = _
    rw [read_write_ne mSecond 0x2a0 4 0x280 _ (Or.inl (by decide))]
    change ((mDelta.write 0x2e4 second.toBytes).read 0x2a0 4).1 = _
    rw [read_write_ne mDelta 0x2a0 4 0x2e4 _ (Or.inr (by decide))]
    change ((mTok.write 0x2c4 delta.toBytes).read 0x2a0 4).1 = _
    rw [read_write_ne mTok 0x2a0 4 0x2c4 _ (Or.inr (by decide))]
    change ((mSel.write 0x2a4 token.toBytes).read 0x2a0 4).1 = _
    rw [read_write_ne mSel 0x2a0 4 0x2a4 _ (Or.inr (by decide))]
    exact (read_prefix_of_wordAt mSel 0x2a0 4 subscriberSelectorWord (by decide)
      (wordAt_mstore m 0x2a0 subscriberSelectorWord)).trans (by decide +kernel)
  have tok : (prepared.read 0x2a4 32).1 = token.toBytes := by
    change ((mSecond.write 0x280 (0x64 : U256).toBytes).read 0x2a4 32).1 = _
    rw [read_write_ne mSecond 0x2a4 32 0x280 _ (Or.inl (by decide))]
    change ((mDelta.write 0x2e4 second.toBytes).read 0x2a4 32).1 = _
    rw [read_write_ne mDelta 0x2a4 32 0x2e4 _ (Or.inr (by decide))]
    change ((mTok.write 0x2c4 delta.toBytes).read 0x2a4 32).1 = _
    rw [read_write_ne mTok 0x2a4 32 0x2c4 _ (Or.inr (by decide))]
    rw [Memory.read_wordAt_bytes, show mTok.wordAt 0x2a4 = token from wordAt_mstore mSel 0x2a4 token]
  have liq : (prepared.read 0x2c4 32).1 = delta.toBytes := by
    change ((mSecond.write 0x280 (0x64 : U256).toBytes).read 0x2c4 32).1 = _
    rw [read_write_ne mSecond 0x2c4 32 0x280 _ (Or.inl (by decide))]
    change ((mDelta.write 0x2e4 second.toBytes).read 0x2c4 32).1 = _
    rw [read_write_ne mDelta 0x2c4 32 0x2e4 _ (Or.inr (by decide))]
    rw [Memory.read_wordAt_bytes, show mDelta.wordAt 0x2c4 = delta from wordAt_mstore mTok 0x2c4 delta]
  have snd : (prepared.read 0x2e4 32).1 = second.toBytes := by
    change ((mSecond.write 0x280 (0x64 : U256).toBytes).read 0x2e4 32).1 = _
    rw [read_write_ne mSecond 0x2e4 32 0x280 _ (Or.inl (by decide))]
    rw [Memory.read_wordAt_bytes, show mSecond.wordAt 0x2e4 = second from wordAt_mstore mDelta 0x2e4 second]
  change (prepared.read 0x2a0 100).1 = _
  rw [Memory.read_append prepared 0x2a0 4 96, Memory.read_append prepared 0x2a4 32 64,
    Memory.read_append prepared 0x2c4 32 32, sel, tok, liq, snd]
  simp only [List.append_assoc]

/-- From the deployed notification entry, the caller obtains the subscriber
and constructs the exact input bytes before entering the allocation helper.
The storage access accounts for up to 2000 gas of variation in the bound. -/
theorem subscriber_prepare {ctx : CallContext} {s : Frame.State} {W : World}
    {token delta first second : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (token :: delta :: second :: 0x2b5 :: 0x4a73 :: second :: first :: S) m G c)
    (size : m.size = 992) (free : m.wordAt 0x40 = 0x280)
    (gas : c + 2284 ≤ G) (room : S.length + 14 < 1024) :
    let prepared := subscriberCallMemory (subscriberScratch m token) token delta second
    Reach ⟨0x5a00, ctx, s⟩ fun r => r.pc = 0x6ae ∧ r.context = ctx ∧
      (r.state.machine.memory.read 0x2a0 100).1 =
        [0xd8, 0x86, 0x5c, 0x27] ++ token.toBytes ++ delta.toBytes ++ second.toBytes ∧
      r.state.machine.memory.wordAt 0x280 = 100 ∧ r.state.machine.memory.size = 992 ∧
      ∃ G', G ≤ G' ∧ G' ≤ G + 2000 ∧
        Sh W r.state (0x280 :: 0x84 :: 0x5a64 :: 0x280 :: 0x5a6a ::
          subscriberWord W ctx token :: 0x2b5 :: 0x4a73 :: second :: first :: S)
          prepared G' (c + 2284) := by
  dsimp only
  have firstSize : (m.write 0 token.toBytes).size = 992 :=
    (size_mstore size (by decide) 0 token).trans (by decide)
  have scratchSize : (subscriberScratch m token).size = 992 :=
    (size_mstore firstSize (by decide) 0x20 7).trans (by decide)
  refine (subscriber_lookup hc fork h size free (by omega) (by omega)).trans ?_
  rintro ⟨_, _, _⟩ ⟨rfl, rfl, G', remaining, remainingMax, lookedUp⟩
  refine (subscriber_payload hc lookedUp scratchSize (by omega) room).mono ?_
  rintro r ⟨pc, context, preparedSize, prepared⟩
  obtain ⟨len, bytes⟩ := subscriberCallMemory_bytes (subscriberScratch m token) token delta second
  exact ⟨pc, context, (by rw [prepared.memory]; exact bytes), (by rw [prepared.memory]; exact len), preparedSize, G',
    remaining, remainingMax, prepared⟩

/-- The allocation helper advances the pointer and returns to the subscriber
path, which jumps to the code check with the prepared bytes object. -/
private theorem subscriber_allocateAndJump {ctx : CallContext} {s : Frame.State} {W : World}
    {callee : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code)
    (h : Sh W s (0x280 :: 0x84 :: 0x5a64 :: 0x280 :: 0x5a6a :: callee :: S) m G c)
    (size : m.size = 992) (gas : c + 88 ≤ G) (room : S.length + 9 < 1024) :
    Reach ⟨0x6ae, ctx, s⟩ fun r => r.pc = 0x334b ∧ r.context = ctx ∧
      Sh W r.state (callee :: 0x280 :: 0x5a6a :: callee :: S)
        (m.write 0x40 (0x320 : U256).toBytes) G (c + 88) := by
  refine callbackAllocate (top := 0x320) (spent := c + 73) hc h (by decide +kernel)
    (by decide) (by decide) (by decide +kernel) size (by omega)
    (by simp only [List.length_cons]; omega) (by omega) fun _ allocated => ?_
  refine allocated.jumpdest hc (pc := 0x5a64) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 74) (by omega) fun _ h74 => ?_
  refine h74.dup hc (pc := 0x5a65) 2 (v := callee) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 77) (by omega) fun _ h77 => ?_
  refine h77.push hc (pc := 0x5a66) [0x33, 0x4b] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x334b (c + 80) rfl (by omega) fun _ h80 => ?_
  refine h80.jump hc (pc := 0x5a69) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x334b (c + 88) rfl (by omega) fun _ readyCode => ?_
  exact Reach.here ⟨rfl, rfl, readyCode⟩

/-- The notification payload survives the allocation helper. When the caller
reaches the deployed code check at `0x334b`, the free pointer is `0x320` and
the target and bytes object remain on the stack. -/
theorem subscriber_to_codecheck {ctx : CallContext} {s : Frame.State} {W : World}
    {token delta first second : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (token :: delta :: second :: 0x2b5 :: 0x4a73 :: second :: first :: S) m G c)
    (size : m.size = 992) (free : m.wordAt 0x40 = 0x280)
    (gas : c + 2372 ≤ G) (room : S.length + 14 < 1024) :
    let callee := subscriberWord W ctx token
    let prepared := subscriberCallMemory (subscriberScratch m token) token delta second
    Reach ⟨0x5a00, ctx, s⟩ fun r => r.pc = 0x334b ∧ r.context = ctx ∧
      (r.state.machine.memory.read 0x2a0 100).1 =
        [0xd8, 0x86, 0x5c, 0x27] ++ token.toBytes ++ delta.toBytes ++ second.toBytes ∧
      r.state.machine.memory.wordAt 0x280 = 100 ∧
      r.state.machine.memory.wordAt 0x40 = 0x320 ∧
      ∃ G', G ≤ G' ∧ G' ≤ G + 2000 ∧
        Sh W r.state (callee :: 0x280 :: 0x5a6a :: callee :: 0x2b5 ::
          0x4a73 :: second :: first :: S) (prepared.write 0x40 (0x320 : U256).toBytes)
          G' (c + 2372) := by
  dsimp only
  let prepared := subscriberCallMemory (subscriberScratch m token) token delta second
  let callee := subscriberWord W ctx token
  let tail := 0x2b5 :: 0x4a73 :: second :: first :: S
  obtain ⟨objectLength, inputBytes⟩ :=
    subscriberCallMemory_bytes (subscriberScratch m token) token delta second
  have readyGas : c + 2284 ≤ G := by omega
  refine (subscriber_prepare hc fork h size free readyGas room).trans ?_
  rintro ⟨pc0, ctx0, state⟩ ⟨stepPC, stepCtx, _, _, preparedSize, G', remaining, remainingMax, ready⟩
  change pc0 = 0x6ae at stepPC
  change ctx0 = ctx at stepCtx
  subst pc0
  subst ctx0
  have enough : c + 2284 + 88 ≤ G' := by omega
  have tailRoom : tail.length + 9 < 1024 := by
    dsimp only [tail]
    simp only [List.length_cons]
    omega
  have payloadSize : prepared.size = 992 :=
    (congrArg Memory.size ready.memory).symm.trans preparedSize
  refine (subscriber_allocateAndJump (callee := callee) (S := tail) (m := prepared)
    hc ready payloadSize enough tailRoom).mono ?_
  rintro r ⟨pc, context, readyCode⟩
  have readMemory := congrArg (fun m : Memory => (m.read 0x2a0 100).1) readyCode.memory
  have lenMemory := congrArg (fun m : Memory => m.wordAt 0x280) readyCode.memory
  have freeMemory := congrArg (fun m : Memory => m.wordAt 0x40) readyCode.memory
  have storedBytes := (read_write_ne prepared 0x2a0 100 0x40 (0x320 : U256).toBytes
    (Or.inl (by decide))).trans inputBytes
  have storedLen := (wordAt_mstore_ne prepared 0x280 0x40 0x320 (Or.inl (by decide))).trans objectLength
  have priced := readyCode.regas (G' := G') (c' := c + 2372) (by omega) (by omega)
  exact ⟨pc, context, readMemory.trans storedBytes, lenMemory.trans storedLen,
    freeMemory.trans (wordAt_mstore prepared 0x40 0x320), G', remaining, remainingMax, priced⟩

/-- A successful concrete modification reply on the nonzero-byte branch
reaches the subscriber code check with the exact input bytes within a
2705-gas caller budget, accounting for the slot-7 access. -/
theorem modifyChild_reply64_notifyCodecheck {ctx : CallContext} {s returnedState : Frame.State}
    {beforeWorld afterWorld : World} {v : Vals} {L acc childGas : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (R : Req ctx v) (memorySize : s.memory.size = 992) (reply : output.length = 64)
    (returned : resumeCaller ctx.block.rules (modifyChild ctx beforeWorld s v L acc)
      ⟨.call 0x240 64, false⟩ (.ok (.success output childGas meter afterWorld sub trail)) =
        .ok returnedState)
    (flag : U256.and 0xff v.info ≠ 0)
    (gas : 2705 ≤ (modifyChild ctx beforeWorld s v L acc).checkpoint.gasLeft + childGas) :
    let G := (modifyChild ctx beforeWorld s v L acc).checkpoint.gasLeft + childGas
    let first := Bytes.toU256 (output.take 32)
    let second := Bytes.toU256 (output.drop 32)
    let delta := 0x0 - v.x
    let callee := subscriberWord afterWorld ctx v.t
    let m := (s.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes
    let prepared := subscriberCallMemory (subscriberScratch m v.t) v.t delta second
    Reach ⟨0x5792, ctx, returnedState⟩ fun r => r.pc = 0x334b ∧ r.context = ctx ∧
      (r.state.machine.memory.read 0x2a0 100).1 =
        [0xd8, 0x86, 0x5c, 0x27] ++ v.t.toBytes ++ delta.toBytes ++ second.toBytes ∧
      r.state.machine.memory.wordAt 0x280 = 100 ∧
      r.state.machine.memory.wordAt 0x40 = 0x320 ∧
      ∃ G', G ≤ G' ∧ G' ≤ G + 2000 ∧
        Sh afterWorld r.state (callee :: 0x280 :: 0x5a6a :: callee :: 0x2b5 ::
          0x4a73 :: second :: first :: (callRest v).drop 5) (prepared.write 0x40 (0x320 : U256).toBytes)
          G' 2705 := by
  dsimp only
  have copiedSize : (s.memory.write 0x240 output).size = 992 :=
    size_write_of_inside memorySize (by decide) 0x240 output (by rw [reply]; decide)
  have allocatedSize : ((s.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes).size = 992 :=
    (size_mstore copiedSize (by decide) 0x40 0x280).trans (by decide)
  refine (modifyChild_reply64_dispatch R memorySize reply returned (by rw [ite_eq_right flag]; omega)).trans ?_
  rintro ⟨_, _, _⟩ ⟨rfl, zero | nonzero⟩
  · exact (flag zero.1).elim
  · rcases nonzero with ⟨_, rfl, ready⟩
    exact subscriber_to_codecheck (S := (callRest v).drop 5)
      R.code R.fork ready allocatedSize (wordAt_mstore _ _ _) gas (by change 28 < 1024; decide)

/-- A successful 32-byte currency-delta query fills its output window and
resumes with the decoded word available at the original free pointer. -/
theorem currencyDelta_resumed32 {ctx : CallContext} {child : Frame} {resumed : Frame.State}
    {W : World} {S : List U256} {p gasReturned : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (fork : WalkRules ctx.block.fork)
    (checkpoint : child.checkpoint.stack = p.toU256 :: 0x4e08 :: S)
    (size : child.checkpoint.memory.size = 992)
    (free : child.checkpoint.memory.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320 ∨ p = 0x2a0 ∨ p = 0x340)
    (length : output.length = 32)
    (returned : resumeCaller ctx.block.rules child ⟨.call p 32, false⟩
      (.ok (.success output gasReturned meter W sub trail)) = .ok resumed)
    (room : S.length + 6 < 1024) :
    let m := child.checkpoint.memory.write p output
    Sh W resumed (1 :: p.toU256 :: 0x4e08 :: S) m (child.checkpoint.gasLeft + gasReturned) 0 ∧
      resumed.machine.returnData = output ∧ m.size = 992 ∧ m.wordAt 0x40 = p.toU256 ∧
      m.wordAt p = Bytes.toU256 output := by
  let pending : Pending := ⟨.call p 32, false⟩
  let reply : Frame.Result := .success output gasReturned meter W sub trail
  let saved := child.checkpoint
  let after := resumedState ctx.block.rules pending saved reply
  have noStateGas : ctx.block.rules.stateGas = none := (forks_gas _ fork).2
  have fits : saved.machine.stack.length < 1024 := by
    change saved.stack.length < 1024
    rw [checkpoint]
    simp only [List.length_cons]
    omega
  have resumeEq := resume_success ctx.block.rules pending saved output gasReturned meter W sub trail
    fits (by rw [noStateGas]; intro impossible; cases impossible)
  have checked : resumeCaller ctx.block.rules child pending (.ok reply) = .ok after := by
    simp only [resumeCaller,
      show resume ctx.block.rules pending child.checkpoint reply = _ from resumeEq]
    rfl
  have same : resumed = after := Except.ok.inj (returned.symm.trans checked)
  subst resumed
  let m := saved.memory.write p output
  have capped : output.take 32 = output := List.take_of_length_le (by omega)
  have current : Sh W after (1 :: p.toU256 :: 0x4e08 :: S) m
      (saved.gasLeft + gasReturned) 0 := by
    dsimp only [after, resumedState, returnedMachine, absorbMeters]
    rw [noStateGas]
    refine ⟨?_, ?_, ?_, Nat.zero_le _, rfl⟩
    · change 1 :: saved.stack = _
      rw [checkpoint]
    · change saved.memory.write p (output.take 32) = m
      rw [capped]
    · change saved.gasLeft + gasReturned = saved.gasLeft + gasReturned - 0
      rw [Nat.sub_zero]
  have readData : after.machine.returnData = output := by
    dsimp only [after, resumedState, returnedMachine, absorbMeters]
    rw [noStateGas]
    rfl
  have inside : memorySizeAfterAccess 992 p output.length = 992 := by
    rw [length]
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have allocated : m.size = 992 :=
    size_write_of_inside size (by decide) p output inside
  have disjoint : 0x40 + 32 ≤ p := by rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have preserved : m.wordAt 0x40 = p.toU256 := by
    change Bytes.toU256 (m.read 0x40 32).1 = _
    rw [read_write_ne saved.memory 0x40 32 p output (Or.inr disjoint)]
    exact free
  have copied : (m.read p 32).1 = output := by
    have exactBytes := Memory.read_write_exact saved.memory p output
    rwa [length] at exactBytes
  exact ⟨current, readData, allocated, preserved, congrArg Bytes.toU256 copied⟩

/-- The successful STATICCALL result with 32 returned bytes reaches the
caller allocator. The exact return buffer is available at every step. -/
theorem currencyDelta_replyAllocateEntry {ctx : CallContext} {s : Frame.State} {W : World}
    {p : U256} {S : List U256} {m : Memory} {G c : Nat} {output : Bytes}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (1 :: p :: S) m G c) (reply : s.machine.returnData = output)
    (length : output.length = 32) (gas : c + 93 ≤ G) (room : S.length + 7 < 1024) :
    Reach ⟨0x4e97, ctx, s⟩ fun r => r.pc = 0x06ae ∧ r.context = ctx ∧
      Sh W r.state (p :: 0x20 :: 0x2f7a :: 0x20 :: p :: 0x0339 :: S) m G (c + 93) ∧
      r.state.machine.returnData = output := by
  have push0 := (forks_opcodes _ fork).1
  refine replyWordStep h reply (nextPc := 0x4e98)
    (post := p :: 1 :: S) (cost := 3) (spent := c + 3)
    ?_ (by omega) (by omega) fun s3 h3 rd3 => ?_
  · exact Forward.step_swap (r := ⟨0x4e97, ctx, s⟩) (n := 0) (dec_plain hc (nextAt_trie (pc := 0x4e97) (by decide +kernel))) (by dsimp only; rw [h.stack]; rfl)
      (by change 3 ≤ s.machine.gasLeft; rw [h.gas]; omega)
  refine replyWordStep h3 rd3 (nextPc := 0x4e99)
    (post := 1 :: p :: 1 :: S) (cost := 3) (spent := c + 6)
    ?_ (by omega) (by omega) fun s6 h6 rd6 => ?_
  · have stepEq := Forward.step_dup (r := ⟨0x4e98, ctx, s3⟩) (n := 1) (dec_plain hc (nextAt_trie (pc := 0x4e98) (by decide +kernel))) (by dsimp only; rw [h3.stack]; rfl)
      (by change 3 ≤ s3.machine.gasLeft; rw [h3.gas]; omega) (by dsimp only; rw [h3.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h3.stack] at stepEq
    exact stepEq
  refine replyWordStep h6 rd6 (nextPc := 0x4e9a)
    (post := 0 :: p :: 1 :: S) (cost := 3) (spent := c + 9)
    ?_ (by omega) (by omega) fun s9 h9 rd9 => ?_
  · exact Forward.step_unary (r := ⟨0x4e99, ctx, s6⟩) (op := .iszero) rfl (dec_plain hc (nextAt_trie (pc := 0x4e99) (by decide +kernel))) h6.stack
      (by change 3 ≤ s6.machine.gasLeft; rw [h6.gas]; omega) (by simp only [List.length_cons]; omega)
  refine replyWordStep h9 rd9 (nextPc := 0x4e9d)
    (post := 0x13c9 :: 0 :: p :: 1 :: S) (cost := 3) (spent := c + 12)
    ?_ (by omega) (by omega) fun s12 h12 rd12 => ?_
  · have stepEq := Forward.step_push (r := ⟨0x4e9a, ctx, s9⟩) (dec_push hc (bs := [0x13, 0xc9]) (hb := by decide) (nextAt_trie (pc := 0x4e9a) (by decide +kernel))) (by decide)
      (by change 3 ≤ s9.machine.gasLeft; rw [h9.gas]; omega)
      (by dsimp only; rw [h9.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h9.stack] at stepEq
    exact stepEq
  refine replyWordStep h12 rd12 (nextPc := 0x4e9e)
    (post := p :: 1 :: S) (cost := 10) (spent := c + 22)
    ?_ (by omega) (by omega) fun s22 h22 rd22 => ?_
  · exact Forward.step_jumpi_fall (r := ⟨0x4e9d, ctx, s12⟩) (dec_jump hc (jumpAt_trie (pc := 0x4e9d) (by decide +kernel))) h12.stack
      (by change 10 ≤ s12.machine.gasLeft; rw [h12.gas]; omega)
  refine replyWordStep h22 rd22 (nextPc := 0x4e9f)
    (post := 0 :: p :: 1 :: S) (cost := 2) (spent := c + 24)
    ?_ (by omega) (by omega) fun s24 h24 rd24 => ?_
  · have stepEq := Forward.step_push0 (r := ⟨0x4e9e, ctx, s22⟩) (dec_push hc (bs := []) (hb := by decide) (nextAt_trie (pc := 0x4e9e) (by decide +kernel))) push0
      (by change 2 ≤ s22.machine.gasLeft; rw [h22.gas]; omega)
      (by dsimp only; rw [h22.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h22.stack] at stepEq
    exact stepEq
  refine replyWordStep h24 rd24 (nextPc := 0x4ea0)
    (post := 1 :: p :: 0 :: S) (cost := 3) (spent := c + 27)
    ?_ (by omega) (by omega) fun s27 h27 rd27 => ?_
  · exact Forward.step_swap (r := ⟨0x4e9f, ctx, s24⟩) (n := 1) (dec_plain hc (nextAt_trie (pc := 0x4e9f) (by decide +kernel))) (by dsimp only; rw [h24.stack]; rfl)
      (by change 3 ≤ s24.machine.gasLeft; rw [h24.gas]; omega)
  refine replyWordStep h27 rd27 (nextPc := 0x4ea3)
    (post := 0x4c46 :: 1 :: p :: 0 :: S) (cost := 3) (spent := c + 30)
    ?_ (by omega) (by omega) fun s30 h30 rd30 => ?_
  · have stepEq := Forward.step_push (r := ⟨0x4ea0, ctx, s27⟩) (dec_push hc (bs := [0x4c, 0x46]) (hb := by decide) (nextAt_trie (pc := 0x4ea0) (by decide +kernel))) (by decide)
      (by change 3 ≤ s27.machine.gasLeft; rw [h27.gas]; omega)
      (by dsimp only; rw [h27.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h27.stack] at stepEq
    exact stepEq
  refine replyWordStep h30 rd30 (nextPc := 0x4c46)
    (post := p :: 0 :: S) (cost := 10) (spent := c + 40)
    ?_ (by omega) (by omega) fun s40 h40 rd40 => ?_
  · exact Forward.step_jumpi_taken (r := ⟨0x4ea3, ctx, s30⟩) (dec_jump hc (jumpAt_trie (pc := 0x4ea3) (by decide +kernel))) h30.stack (by decide) (jumpable_of hc (by decide +kernel))
      (by change 10 ≤ s30.machine.gasLeft; rw [h30.gas]; omega)
  refine replyWordStep h40 rd40 (nextPc := 0x4c47)
    (post := p :: 0 :: S) (cost := 1) (spent := c + 41)
    ?_ (by omega) (by omega) fun s41 h41 rd41 => ?_
  · have stepEq := Forward.step_jumpdest (r := ⟨0x4c46, ctx, s40⟩) (dec_jump hc (jumpAt_trie (pc := 0x4c46) (by decide +kernel)))
      (by change 1 ≤ s40.machine.gasLeft; rw [h40.gas]; omega)
    dsimp only at stepEq
    rw [h40.stack] at stepEq
    exact stepEq
  refine replyWordStep h41 rd41 (nextPc := 0x4c4a)
    (post := 0x339 :: p :: 0 :: S) (cost := 3) (spent := c + 44)
    ?_ (by omega) (by omega) fun s44 h44 rd44 => ?_
  · have stepEq := Forward.step_push (r := ⟨0x4c47, ctx, s41⟩) (dec_push hc (bs := [0x03, 0x39]) (hb := by decide) (nextAt_trie (pc := 0x4c47) (by decide +kernel))) (by decide)
      (by change 3 ≤ s41.machine.gasLeft; rw [h41.gas]; omega)
      (by dsimp only; rw [h41.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h41.stack] at stepEq
    exact stepEq
  refine replyWordStep h44 rd44 (nextPc := 0x4c4b)
    (post := 0 :: p :: 0x339 :: S) (cost := 3) (spent := c + 47)
    ?_ (by omega) (by omega) fun s47 h47 rd47 => ?_
  · exact Forward.step_swap (r := ⟨0x4c4a, ctx, s44⟩) (n := 1) (dec_plain hc (nextAt_trie (pc := 0x4c4a) (by decide +kernel))) (by dsimp only; rw [h44.stack]; rfl)
      (by change 3 ≤ s44.machine.gasLeft; rw [h44.gas]; omega)
  refine replyWordStep h47 rd47 (nextPc := 0x4c4c)
    (post := p :: 0x339 :: S) (cost := 2) (spent := c + 49)
    ?_ (by omega) (by omega) fun s49 h49 rd49 => ?_
  · exact Forward.step_pop (r := ⟨0x4c4b, ctx, s47⟩) (dec_plain hc (nextAt_trie (pc := 0x4c4b) (by decide +kernel))) h47.stack
      (by change 2 ≤ s47.machine.gasLeft; rw [h47.gas]; omega)
  refine replyWordStep h49 rd49 (nextPc := 0x4c4e)
    (post := 0x20 :: p :: 0x339 :: S) (cost := 3) (spent := c + 52)
    ?_ (by omega) (by omega) fun s52 h52 rd52 => ?_
  · have stepEq := Forward.step_push (r := ⟨0x4c4c, ctx, s49⟩) (dec_push hc (bs := [0x20]) (hb := by decide) (nextAt_trie (pc := 0x4c4c) (by decide +kernel))) (by decide)
      (by change 3 ≤ s49.machine.gasLeft; rw [h49.gas]; omega)
      (by dsimp only; rw [h49.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h49.stack] at stepEq
    exact stepEq
  refine replyWordStep h52 rd52 (nextPc := 0x4c4f)
    (post := 0x20 :: 0x20 :: p :: 0x339 :: S) (cost := 2) (spent := c + 54)
    ?_ (by omega) (by omega) fun s54 h54 rd54 => ?_
  · have stepEq := Forward.step_context (r := ⟨0x4c4e, ctx, s52⟩) (op := .returndatasize) rfl (dec_plain hc (nextAt_trie (pc := 0x4c4e) (by decide +kernel)))
      (by change 2 ≤ s52.machine.gasLeft; rw [h52.gas]; omega)
      (by dsimp only; rw [h52.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h52.stack, rd52, length] at stepEq
    exact stepEq
  refine replyWordStep h54 rd54 (nextPc := 0x4c51)
    (post := 0x20 :: 0x20 :: 0x20 :: p :: 0x339 :: S) (cost := 3) (spent := c + 57)
    ?_ (by omega) (by omega) fun s57 h57 rd57 => ?_
  · have stepEq := Forward.step_push (r := ⟨0x4c4f, ctx, s54⟩) (dec_push hc (bs := [0x20]) (hb := by decide) (nextAt_trie (pc := 0x4c4f) (by decide +kernel))) (by decide)
      (by change 3 ≤ s54.machine.gasLeft; rw [h54.gas]; omega)
      (by dsimp only; rw [h54.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h54.stack] at stepEq
    exact stepEq
  refine replyWordStep h57 rd57 (nextPc := 0x4c52)
    (post := 0 :: 0x20 :: p :: 0x339 :: S) (cost := 3) (spent := c + 60)
    ?_ (by omega) (by omega) fun s60 h60 rd60 => ?_
  · exact Forward.step_binary (r := ⟨0x4c51, ctx, s57⟩) (op := .gt) rfl (dec_plain hc (nextAt_trie (pc := 0x4c51) (by decide +kernel))) h57.stack
      (by change 3 ≤ s57.machine.gasLeft; rw [h57.gas]; omega) (by simp only [List.length_cons]; omega)
  refine replyWordStep h60 rd60 (nextPc := 0x4c55)
    (post := 0x2f86 :: 0 :: 0x20 :: p :: 0x339 :: S) (cost := 3) (spent := c + 63)
    ?_ (by omega) (by omega) fun s63 h63 rd63 => ?_
  · have stepEq := Forward.step_push (r := ⟨0x4c52, ctx, s60⟩) (dec_push hc (bs := [0x2f, 0x86]) (hb := by decide) (nextAt_trie (pc := 0x4c52) (by decide +kernel))) (by decide)
      (by change 3 ≤ s60.machine.gasLeft; rw [h60.gas]; omega)
      (by dsimp only; rw [h60.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h60.stack] at stepEq
    exact stepEq
  refine replyWordStep h63 rd63 (nextPc := 0x4c56)
    (post := 0x20 :: p :: 0x339 :: S) (cost := 10) (spent := c + 73)
    ?_ (by omega) (by omega) fun s73 h73 rd73 => ?_
  · exact Forward.step_jumpi_fall (r := ⟨0x4c55, ctx, s63⟩) (dec_jump hc (jumpAt_trie (pc := 0x4c55) (by decide +kernel))) h63.stack
      (by change 10 ≤ s63.machine.gasLeft; rw [h63.gas]; omega)
  refine replyWordStep h73 rd73 (nextPc := 0x4c59)
    (post := 0x2f7a :: 0x20 :: p :: 0x339 :: S) (cost := 3) (spent := c + 76)
    ?_ (by omega) (by omega) fun s76 h76 rd76 => ?_
  · have stepEq := Forward.step_push (r := ⟨0x4c56, ctx, s73⟩) (dec_push hc (bs := [0x2f, 0x7a]) (hb := by decide) (nextAt_trie (pc := 0x4c56) (by decide +kernel))) (by decide)
      (by change 3 ≤ s73.machine.gasLeft; rw [h73.gas]; omega)
      (by dsimp only; rw [h73.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h73.stack] at stepEq
    exact stepEq
  refine replyWordStep h76 rd76 (nextPc := 0x4c5a)
    (post := 0x20 :: 0x2f7a :: 0x20 :: p :: 0x339 :: S) (cost := 3) (spent := c + 79)
    ?_ (by omega) (by omega) fun s79 h79 rd79 => ?_
  · have stepEq := Forward.step_dup (r := ⟨0x4c59, ctx, s76⟩) (n := 1) (dec_plain hc (nextAt_trie (pc := 0x4c59) (by decide +kernel))) (by dsimp only; rw [h76.stack]; rfl)
      (by change 3 ≤ s76.machine.gasLeft; rw [h76.gas]; omega) (by dsimp only; rw [h76.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h76.stack] at stepEq
    exact stepEq
  refine replyWordStep h79 rd79 (nextPc := 0x4c5b)
    (post := p :: 0x20 :: 0x2f7a :: 0x20 :: p :: 0x339 :: S) (cost := 3) (spent := c + 82)
    ?_ (by omega) (by omega) fun s82 h82 rd82 => ?_
  · have stepEq := Forward.step_dup (r := ⟨0x4c5a, ctx, s79⟩) (n := 3) (dec_plain hc (nextAt_trie (pc := 0x4c5a) (by decide +kernel))) (by dsimp only; rw [h79.stack]; rfl)
      (by change 3 ≤ s79.machine.gasLeft; rw [h79.gas]; omega) (by dsimp only; rw [h79.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h79.stack] at stepEq
    exact stepEq
  refine replyWordStep h82 rd82 (nextPc := 0x4c5e)
    (post := 0x6ae :: p :: 0x20 :: 0x2f7a :: 0x20 :: p :: 0x339 :: S) (cost := 3) (spent := c + 85)
    ?_ (by omega) (by omega) fun s85 h85 rd85 => ?_
  · have stepEq := Forward.step_push (r := ⟨0x4c5b, ctx, s82⟩) (dec_push hc (bs := [0x06, 0xae]) (hb := by decide) (nextAt_trie (pc := 0x4c5b) (by decide +kernel))) (by decide)
      (by change 3 ≤ s82.machine.gasLeft; rw [h82.gas]; omega)
      (by dsimp only; rw [h82.stack]; simp only [List.length_cons]; omega)
    dsimp only at stepEq
    rw [h82.stack] at stepEq
    exact stepEq
  refine replyWordStep h85 rd85 (nextPc := 0x6ae)
    (post := p :: 0x20 :: 0x2f7a :: 0x20 :: p :: 0x339 :: S) (cost := 8) (spent := c + 93)
    ?_ (by omega) (by omega) fun s93 h93 rd93 => ?_
  · exact Forward.step_jump (r := ⟨0x4c5e, ctx, s85⟩) (dec_jump hc (jumpAt_trie (pc := 0x4c5e) (by decide +kernel))) h85.stack (jumpable_of hc (by decide +kernel))
      (by change 8 ≤ s85.machine.gasLeft; rw [h85.gas]; omega)
  exact Reach.here ⟨rfl, rfl, h93, rd93⟩

/-- After the allocator, the query decoder reads the original buffer at p
and returns the actual delta to the signed guard. -/
theorem currencyDelta_replyDecode {ctx : CallContext} {s : Frame.State} {W : World}
    {p delta : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code)
    (h : Sh W s (0x20 :: p :: 0x0339 :: 0x4e08 :: S) m G c)
    (fits : memorySizeAfterAccess m.size p.toNat 32 = m.size)
    (word : m.wordAt p.toNat = delta)
    (pointer : p = 0x280 ∨ p = 0x320 ∨ p = 0x2a0 ∨ p = 0x340)
    (gas : c + 79 ≤ G) (room : S.length + 8 < 1024) :
    Reach ⟨0x2f7a, ctx, s⟩ fun r => r.pc = 0x4e08 ∧ r.context = ctx ∧
      Sh W r.state (delta :: S) m G (c + 79) := by
  have span : p + 0x20 - p = 0x20 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide +kernel
  refine h.jumpdest hc (pc := 0x2f7a) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.dup hc (pc := 0x2f7b) 1 (v := p) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.bin hc (pc := 0x2f7c) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (p + 0x20) rfl
    (c + 7) (by omega) fun _ h7 => ?_
  refine h7.swap hc (pc := 0x2f7d) 0 (S' := p :: (p + 0x20) :: 0x0339 :: 0x4e08 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.push hc (pc := 0x2f7e) [0x2f, 0x8d] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x2f8d (c + 13) rfl
    (by omega) fun _ h13 => ?_
  refine h13.jump hc (pc := 0x2f81) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x2f8d (c + 21) rfl (by omega) fun _ h21 => ?_
  refine h21.jumpdest hc (pc := 0x2f8d) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.swap hc (pc := 0x2f8e) 0 (S' := (p + 0x20) :: p :: 0x0339 :: 0x4e08 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 25) (by omega) fun _ h25 => ?_
  refine h25.dup hc (pc := 0x2f8f) 1 (v := p) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 28) (by omega) fun _ h28 => ?_
  refine h28.push hc (pc := 0x2f90) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x20 (c + 31) rfl
    (by omega) fun _ h31 => ?_
  refine h31.swap hc (pc := 0x2f92) 1 (S' := (p + 0x20) :: p :: 0x20 :: p :: 0x0339 :: 0x4e08 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 34) (by omega) fun _ h34 => ?_
  refine h34.bin hc (pc := 0x2f93) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x20 span
    (c + 37) (by omega) fun _ h37 => ?_
  refine h37.bin hc (pc := 0x2f94) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0 (by decide +kernel)
    (c + 40) (by omega) fun _ h40 => ?_
  refine h40.push hc (pc := 0x2f95) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x02a6 (c + 43) rfl
    (by omega) fun _ h43 => ?_
  refine h43.jumpi_fall hc (pc := 0x2f98) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 53) (by omega) fun _ h53 => ?_
  refine h53.mload hc (pc := 0x2f99) (nextAt_trie (by decide +kernel)) fits
    (by omega) (by simp only [List.length_cons]; omega) delta word (c + 56) (by omega)
    fun _ h56 => ?_
  refine h56.swap hc (pc := 0x2f9a) 0 (S' := 0x0339 :: delta :: 0x4e08 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 59) (by omega) fun _ h59 => ?_
  refine h59.jump hc (pc := 0x2f9b) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x0339 (c + 67) rfl (by omega) fun _ h67 => ?_
  refine h67.jumpdest hc (pc := 0x0339) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 68) (by omega) fun _ h68 => ?_
  refine h68.swap hc (pc := 0x033a) 0 (S' := 0x4e08 :: delta :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 71) (by omega) fun _ h71 => ?_
  refine h71.jump hc (pc := 0x033b) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x4e08 (c + 79) rfl (by omega) fun _ ready => ?_
  exact Reach.here ⟨rfl, rfl, ready⟩

/-- Decode the actual successful 32-byte currency-delta response through
the caller's allocator, then enter the signed guard with that word. -/
theorem currencyDelta_reply32 {ctx : CallContext} {child : Frame} {resumed : Frame.State}
    {W : World} {S : List U256} {p gasReturned : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (checkpoint : child.checkpoint.stack = p.toU256 :: 0x4e08 :: S)
    (size : child.checkpoint.memory.size = 992)
    (free : child.checkpoint.memory.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320 ∨ p = 0x2a0 ∨ p = 0x340)
    (length : output.length = 32)
    (returned : resumeCaller ctx.block.rules child ⟨.call p 32, false⟩
      (.ok (.success output gasReturned meter W sub trail)) = .ok resumed)
    (gas : 245 ≤ child.checkpoint.gasLeft + gasReturned) (room : S.length + 10 < 1024) :
    Reach ⟨0x4e97, ctx, resumed⟩ fun r => r.pc = 0x4e08 ∧ r.context = ctx ∧
      Sh W r.state (Bytes.toU256 output :: S)
        ((child.checkpoint.memory.write p output).write 0x40 (p + 32).toU256.toBytes)
        (child.checkpoint.gasLeft + gasReturned) 245 := by
  let m := child.checkpoint.memory.write p output
  let alloc := m.write 0x40 (p + 32).toU256.toBytes
  obtain ⟨initial, reply, paid, _, word⟩ :=
    currencyDelta_resumed32 fork checkpoint size free pointer length returned (by omega)
  have atPC := currencyDelta_replyAllocateEntry hc fork initial reply length (by omega)
    (by simp only [List.length_cons]; omega)
  have words : p.toU256 = 0x280 ∨ p.toU256 = 0x320 ∨ p.toU256 = 0x2a0 ∨ p.toU256 = 0x340 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have advance : p.toU256 + U256.and (0x20 + 0x1f)
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 = (p + 32).toU256 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide +kernel
  have noWrap : ¬ (p + 32).toU256 < p.toU256 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide +kernel
  have belowLimit : ¬ (p + 32).toU256 > (0xffffffffffffffff : U256) := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide +kernel
  have wordNat : p.toU256.toNat = p := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have disjoint : 0x40 + 32 ≤ p := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have preserved : alloc.wordAt p = Bytes.toU256 output :=
    (wordAt_mstore_ne m p 0x40 (p + 32).toU256 (Or.inl disjoint)).trans word
  have readBack : Bytes.toU256 (Array.sliceD alloc.data p.toU256.toNat 32 0) =
      Bytes.toU256 output := by
    rw [wordNat]
    exact preserved
  have allocSize : alloc.size = 992 :=
    (size_mstore paid (by decide) 0x40 (p + 32).toU256).trans (by decide)
  have covered : memorySizeAfterAccess alloc.size p.toU256.toNat 32 = alloc.size := by
    rw [allocSize, wordNat]
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  refine atPC.trans ?_
  rintro ⟨pc, context, state⟩ ⟨atAllocate, sameContext, ready, _⟩
  change pc = 0x06ae at atAllocate
  change context = ctx at sameContext
  subst pc
  subst context
  refine callbackAllocate hc ready advance noWrap belowLimit (by decide +kernel) paid
    (by omega) (by simp only [List.length_cons]; omega) (spent := 166) rfl fun _ allocated => ?_
  exact currencyDelta_replyDecode hc allocated covered readBack words (by omega) (by omega)

/-- A successful PoolManager take copies no bytes into its zero-capacity
output window. The callback allocates zero bytes and jumps to its
supplied continuation, preserving the free pointer. -/
theorem takePair_takeReply {ctx : CallContext} {child : Frame} {resumed : Frame.State}
    {W : World} {ret : U256} {S : List U256} {q gasReturned : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (checkpoint : child.checkpoint.stack = q.toU256 :: ret :: S)
    (size : child.checkpoint.memory.size = 992)
    (pointer : q = 0x2a0 ∨ q = 0x340 ∨ q = 0x2c0 ∨ q = 0x360)
    (returned : resumeCaller ctx.block.rules child ⟨.call q 0, false⟩
      (.ok (.success output gasReturned meter W sub trail)) = .ok resumed)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : 162 ≤ child.checkpoint.gasLeft + gasReturned) (room : S.length + 9 < 1024) :
    let m := child.checkpoint.memory.write 0x40 q.toU256.toBytes
    Reach ⟨0x3f52, ctx, resumed⟩ fun r => r.pc = ret.toNat ∧ r.context = ctx ∧
      m.size = 992 ∧ m.wordAt 0x40 = q.toU256 ∧
      Sh W r.state S m (child.checkpoint.gasLeft + gasReturned) 162 := by
  let pending : Pending := ⟨.call q 0, false⟩
  let reply : Frame.Result := .success output gasReturned meter W sub trail
  let saved := child.checkpoint
  let G := saved.gasLeft + gasReturned
  let after := resumedState ctx.block.rules pending saved reply
  have noStateGas : ctx.block.rules.stateGas = none := (forks_gas _ fork).2
  have fits : saved.machine.stack.length < 1024 := by
    change saved.stack.length < 1024
    rw [checkpoint]
    simp only [List.length_cons]
    omega
  have resumeEq := resume_success ctx.block.rules pending saved output gasReturned meter W sub trail
    fits (by rw [noStateGas]; intro impossible; cases impossible)
  have checked : resumeCaller ctx.block.rules child pending (.ok reply) = .ok after := by
    simp only [resumeCaller, show resume ctx.block.rules pending child.checkpoint reply = _ from resumeEq]
    rfl
  have same : resumed = after := Except.ok.inj (returned.symm.trans checked)
  subst resumed
  have initial : Sh W after (1 :: q.toU256 :: ret :: S) saved.memory G 0 := by
    dsimp only [after, resumedState, returnedMachine, absorbMeters]
    rw [noStateGas]
    refine ⟨?_, rfl, ?_, Nat.zero_le _, rfl⟩
    · change 1 :: saved.stack = _
      rw [checkpoint]
    · change saved.gasLeft + gasReturned = saved.gasLeft + gasReturned - 0
      rw [Nat.sub_zero]
  have advance : q.toU256 + U256.and (0 + 0x1f)
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 = q.toU256 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide +kernel
  have noWrap : ¬ q.toU256 < q.toU256 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide +kernel
  have belowLimit : ¬ q.toU256 > (0xffffffffffffffff : U256) := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide +kernel
  have newSize : (saved.memory.write 0x40 q.toU256.toBytes).size = 992 :=
    (size_mstore size (by decide) 0x40 q.toU256).trans (by decide)
  have enough : 162 ≤ G := gas
  have push0 := (forks_opcodes _ fork).1
  refine initial.dup hc (pc := 0x3f52) 0 (v := 1) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 3 rfl fun _ h3 => ?_
  refine h3.un hc (pc := 0x3f53) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0 (by decide +kernel) 6 rfl fun _ h6 => ?_
  refine h6.push hc (pc := 0x3f54) [0x13, 0xc9] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x13c9 9 rfl rfl fun _ h9 => ?_
  refine h9.jumpi_fall hc (pc := 0x3f57) (jumpAt_trie (by decide +kernel))
    (by omega) 19 rfl fun _ h19 => ?_
  refine h19.push hc (pc := 0x3f58) [0x3f, 0x5e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x3f5e 22 rfl rfl fun _ h22 => ?_
  refine h22.jumpi_taken hc (pc := 0x3f5b) (jumpAt_trie (by decide +kernel)) (by decide)
    (by decide +kernel) (by omega) 0x3f5e 32 rfl rfl fun _ h32 => ?_
  refine h32.jumpdest hc (pc := 0x3f5e) (jumpAt_trie (by decide +kernel))
    (by omega) 33 rfl fun _ h33 => ?_
  refine h33.dup hc (pc := 0x3f5f) 0 (v := q.toU256) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 36 rfl fun _ h36 => ?_
  refine h36.push hc (pc := 0x3f60) [0x3f, 0x6a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x3f6a 39 rfl rfl fun _ h39 => ?_
  refine h39.push0 hc (pc := 0x3f63) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) 41 rfl fun _ h41 => ?_
  refine h41.dup hc (pc := 0x3f64) 0 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 44 rfl fun _ h44 => ?_
  refine h44.swap hc (pc := 0x3f65) 3 (S' := q.toU256 :: 0 :: 0x3f6a :: q.toU256 :: 0 :: ret :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) 47 rfl fun _ h47 => ?_
  refine h47.push hc (pc := 0x3f66) [0x06, 0xae] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x6ae 50 rfl rfl fun _ h50 => ?_
  refine h50.jump hc (pc := 0x3f69) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x6ae 58 rfl rfl fun _ h58 => ?_
  refine callbackAllocate hc h58 advance noWrap belowLimit (by decide +kernel) size
    (by omega) (by simp only [List.length_cons]; omega) (spent := 131) rfl fun _ h131 => ?_
  refine h131.jumpdest hc (pc := 0x3f6a) (jumpAt_trie (by decide +kernel))
    (by omega) 132 rfl fun _ h132 => ?_
  refine h132.dup hc (pc := 0x3f6b) 0 (v := q.toU256) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 135 rfl fun _ h135 => ?_
  refine h135.bin hc (pc := 0x3f6c) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0 (U256.sub_self _) 138 rfl fun _ h138 => ?_
  refine h138.bin hc (pc := 0x3f6d) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0 (by decide +kernel) 141 rfl fun _ h141 => ?_
  refine h141.push hc (pc := 0x3f6e) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x2a6 144 rfl rfl fun _ h144 => ?_
  refine h144.jumpi_fall hc (pc := 0x3f71) (jumpAt_trie (by decide +kernel))
    (by omega) 154 rfl fun _ h154 => ?_
  refine h154.jump hc (pc := 0x3f72) (jumpAt_trie (by decide +kernel)) dest
    (by omega) ret.toNat 162 rfl rfl fun _ ready => ?_
  exact Reach.here ⟨rfl, rfl, newSize, wordAt_mstore _ _ _, ready⟩

/-- The empty ABI byte string copies zero bytes at the deployed MCOPY. -/
private theorem callbackEmptyMcopy {ctx : CallContext} {s : Frame.State}
    {W : World} {d src : U256} {S : List U256} {m : Memory} {G c : Nat}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code) (enabled : ctx.block.rules.opcodes.mcopy = true)
    (h : Sh W s (d :: src :: 0 :: S) m G c) (gas : c + 3 ≤ G)
    (k : ∀ t, Sh W t S m G (c + 3) → Reach ⟨0x031b, ctx, t⟩ P) :
    Reach ⟨0x031a, ctx, s⟩ P :=
  h.mcopyEmpty (dec_plain hc (pc := 0x031a) (nextAt_trie (by decide +kernel)))
    enabled gas rfl k

/-- Allocate the empty bytes object before the Solidity ABI return encoder. -/
private theorem callbackAllocateEmptyReturn {ctx : CallContext} {s : Frame.State} {W : World}
    {q : U256} {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [0x91dd7346] m G c) (size : m.size = 992) (free : m.wordAt 0x40 = q)
    (pointer : q = 0x2c0 ∨ q = 0x360) (gas : c + 138 ≤ G)
    (k : ∀ t empty, empty.size = 992 → empty.wordAt 0x40 = q + 0x20 →
      empty.wordAt q.toNat = 0 → Sh W t [q, 0x04f3, 0x91dd7346] empty G (c + 138) →
      Reach ⟨0x04e7, ctx, t⟩ P) :
    Reach ⟨0x1957, ctx, s⟩ P := by
  have push0 := (forks_opcodes _ fork).1
  let base := q + 0x20
  let allocated := m.write 0x40 base.toBytes
  let empty := allocated.write q.toNat (0 : U256).toBytes
  have advance : q + U256.and (0x20 + 0x1f)
      0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 = base := by
    rcases pointer with rfl | rfl <;> decide +kernel
  have noWrap : ¬ base < q := by rcases pointer with rfl | rfl <;> decide +kernel
  have belowLimit : ¬ base > (0xffffffffffffffff : U256) := by
    rcases pointer with rfl | rfl <;> decide +kernel
  have freeInside : memorySizeAfterAccess m.size 0x40 32 = m.size := by rw [size]; decide
  have allocatedSize : allocated.size = 992 :=
    (size_mstore size (by decide) 0x40 base).trans (by decide)
  have qInside : memorySizeAfterAccess 992 q.toNat 32 = 992 := by
    rcases pointer with rfl | rfl <;> decide
  have emptySize : empty.size = 992 :=
    (size_mstore allocatedSize (by decide) q.toNat 0).trans qInside
  have storeEmpty : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses allocated.size [(q.toNat, 32)]) -
        calculateMemoryGasCost allocated.size) = 3 := by
    rw [allocatedSize]
    simp only [memorySizeAfterAccesses, qInside, Nat.sub_self]
    rfl
  have newFree : empty.wordAt 0x40 = base :=
    (wordAt_mstore_ne allocated 0x40 q.toNat 0 (Or.inr (by
      rcases pointer with rfl | rfl <;> decide))).trans (wordAt_mstore m 0x40 base)
  refine h.jumpdest hc (pc := 0x1957) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x1958) [0x04, 0xf3] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x4f3 (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x195b) [0x04, 0xe7] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x4e7 (c + 7) rfl (by omega) fun _ h7 => ?_
  refine h7.push hc (pc := 0x195e) [0x24, 0x52] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x2452 (c + 10) rfl (by omega) fun _ h10 => ?_
  refine h10.jump hc (pc := 0x1961) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x2452 (c + 18) rfl (by omega) fun _ h18 => ?_
  refine h18.jumpdest hc (pc := 0x2452) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 19) (by omega) fun _ h19 => ?_
  refine h19.push hc (pc := 0x2453) [0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x40 (c + 22) rfl (by omega) fun _ h22 => ?_
  refine h22.mload hc (pc := 0x2455) (nextAt_trie (by decide +kernel)) freeInside
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) q free (c + 25) (by omega) fun _ h25 => ?_
  refine h25.swap hc (pc := 0x2456) 0 (S' := [0x4e7, q, 0x4f3, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 28) (by omega) fun _ h28 => ?_
  refine h28.push hc (pc := 0x2457) [0x24, 0x61] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x2461 (c + 31) rfl (by omega) fun _ h31 => ?_
  refine h31.push hc (pc := 0x245a) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x20 (c + 34) rfl (by omega) fun _ h34 => ?_
  refine h34.dup hc (pc := 0x245c) 3 (v := q) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 37) (by omega) fun _ h37 => ?_
  refine h37.push hc (pc := 0x245d) [0x06, 0xae] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x6ae (c + 40) rfl (by omega) fun _ h40 => ?_
  refine h40.jump hc (pc := 0x2460) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x6ae (c + 48) rfl (by omega) fun _ h48 => ?_
  refine callbackAllocate hc h48 advance noWrap belowLimit (by decide +kernel) size
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (spent := c + 121) (by omega) fun _ h121 => ?_
  refine h121.jumpdest hc (pc := 0x2461) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 122) (by omega) fun _ h122 => ?_
  refine h122.push0 hc (pc := 0x2462) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 124) (by omega) fun _ h124 => ?_
  refine h124.dup hc (pc := 0x2463) 2 (v := q) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 127) (by omega) fun _ h127 => ?_
  refine h127.mstore hc (pc := 0x2464) (nextAt_trie (by decide +kernel)) storeEmpty
    (by omega) (c + 130) (by omega) fun _ h130 => ?_
  refine h130.jump hc (pc := 0x2465) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x4e7 (c + 138) rfl (by omega) fun _ h138 => ?_
  exact k _ empty emptySize newFree (wordAt_mstore _ _ _) h138

/-- Write the dynamic offset and pass the empty object to the bytes encoder. -/
private theorem callbackEncodeEmptyHead {ctx : CallContext} {s : Frame.State} {W : World}
    {q : U256} {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code)
    (h : Sh W s [q, 0x04f3, 0x91dd7346] m G (c + 138))
    (size : m.size = 992) (newFree : m.wordAt 0x40 = q + 0x20)
    (emptyLength : m.wordAt q.toNat = 0)
    (pointer : q = 0x2c0 ∨ q = 0x360) (gas : c + 207 ≤ G)
    (k : ∀ t offset, offset.size = 992 → offset.wordAt (q + 0x20).toNat = 0x20 →
      offset.wordAt q.toNat = 0 →
      Sh W t [q, q + 0x40, 0x0339, 0x04f3, q + 0x20, q + 0x20, 0x91dd7346]
        offset G (c + 207) → Reach ⟨0x02e5, ctx, t⟩ P) :
    Reach ⟨0x04e7, ctx, s⟩ P := by
  let base := q + 0x20
  let lengthSlot := q + 0x40
  let offset := m.write base.toNat (0x20 : U256).toBytes
  have newFreeInside : memorySizeAfterAccess m.size 0x40 32 = m.size := by rw [size]; decide
  have baseInside : memorySizeAfterAccess 992 base.toNat 32 = 992 := by
    rcases pointer with rfl | rfl <;> decide
  have offsetSize : offset.size = 992 :=
    (size_mstore size (by decide) base.toNat 0x20).trans baseInside
  have storeOffset : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses m.size [(base.toNat, 32)]) -
        calculateMemoryGasCost m.size) = 3 := by
    rw [size]
    simp only [memorySizeAfterAccesses, baseInside, Nat.sub_self]
    rfl
  have bytesLength : offset.wordAt q.toNat = 0 :=
    (wordAt_mstore_ne m q.toNat base.toNat 0x20 (Or.inr (by
      rcases pointer with rfl | rfl <;> decide))).trans emptyLength
  refine h.jumpdest hc (pc := 0x04e7) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 139) (by omega) fun _ h139 => ?_
  refine h139.push hc (pc := 0x04e8) [0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x40 (c + 142) rfl (by omega) fun _ h142 => ?_
  refine h142.mload hc (pc := 0x04ea) (nextAt_trie (by decide +kernel)) newFreeInside
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) base newFree (c + 145) (by omega) fun _ h145 => ?_
  refine h145.swap hc (pc := 0x04eb) 1 (S' := [0x4f3, q, base, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 148) (by omega) fun _ h148 => ?_
  refine h148.dup hc (pc := 0x04ec) 2 (v := base) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 151) (by omega) fun _ h151 => ?_
  refine h151.swap hc (pc := 0x04ed) 1 (S' := [q, 0x4f3, base, base, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 154) (by omega) fun _ h154 => ?_
  refine h154.dup hc (pc := 0x04ee) 2 (v := base) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 157) (by omega) fun _ h157 => ?_
  refine h157.push hc (pc := 0x04ef) [0x03, 0x28] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x328 (c + 160) rfl (by omega) fun _ h160 => ?_
  refine h160.jump hc (pc := 0x04f2) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x328 (c + 168) rfl (by omega) fun _ h168 => ?_
  refine h168.jumpdest hc (pc := 0x0328) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 169) (by omega) fun _ h169 => ?_
  refine h169.swap hc (pc := 0x0329) 0 (S' := [q, base, 0x4f3, base, base, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 172) (by omega) fun _ h172 => ?_
  refine h172.push hc (pc := 0x032a) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x20 (c + 175) rfl (by omega) fun _ h175 => ?_
  refine h175.push hc (pc := 0x032c) [0x03, 0x39] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x339 (c + 178) rfl (by omega) fun _ h178 => ?_
  refine h178.swap hc (pc := 0x032f) 2 (S' := [base, 0x20, q, 0x339, 0x4f3, base, base, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 181) (by omega) fun _ h181 => ?_
  refine h181.dup hc (pc := 0x0330) 1 (v := 0x20) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 184) (by omega) fun _ h184 => ?_
  refine h184.dup hc (pc := 0x0331) 1 (v := base) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 187) (by omega) fun _ h187 => ?_
  refine h187.mstore hc (pc := 0x0332) (nextAt_trie (by decide +kernel)) storeOffset
    (by omega) (c + 190) (by omega) fun _ h190 => ?_
  refine h190.bin hc (pc := 0x0333) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) lengthSlot (by rcases pointer with rfl | rfl <;> decide +kernel)
    (c + 193) (by omega) fun _ h193 => ?_
  refine h193.swap hc (pc := 0x0334) 0 (S' := [q, lengthSlot, 0x339, 0x4f3, base, base, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 196) (by omega) fun _ h196 => ?_
  refine h196.push hc (pc := 0x0335) [0x02, 0xe5] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x2e5 (c + 199) rfl (by omega) fun _ h199 => ?_
  refine h199.jump hc (pc := 0x0338) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x2e5 (c + 207) rfl (by omega) fun _ h207 => ?_
  exact k _ offset offsetSize (wordAt_mstore _ _ _) bytesLength h207

/-- Encode the zero length, execute the empty MCOPY and reach RETURN
with both ABI words and the complete return window. -/
private theorem callbackEncodeEmptyTail {ctx : CallContext} {s : Frame.State} {W : World}
    {q : U256} {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [q, q + 0x40, 0x0339, 0x04f3, q + 0x20, q + 0x20, 0x91dd7346]
      m G (c + 207)) (size : m.size = 992) (offsetWord : m.wordAt (q + 0x20).toNat = 0x20)
    (bytesLength : m.wordAt q.toNat = 0)
    (pointer : q = 0x2c0 ∨ q = 0x360) (gas : c + 327 ≤ G)
    (k : ∀ t encoded, encoded.size = 992 →
      encoded.wordAt (q + 0x20).toNat = 0x20 →
      encoded.wordAt ((q + 0x20).toNat + 32) = 0 →
      Sh W t [q + 0x20, 0x40, 0x91dd7346] encoded G (c + 327) →
      Reach ⟨0x04f6, ctx, t⟩ P) :
    Reach ⟨0x02e5, ctx, s⟩ P := by
  have push0 := (forks_opcodes _ fork).1
  have copyEnabled : ctx.block.rules.opcodes.mcopy = true := fork.mcopy
  let base := q + 0x20
  let lengthSlot := q + 0x40
  let endSlot := q + 0x60
  let length := m.write lengthSlot.toNat (0 : U256).toBytes
  let encoded := length.write endSlot.toNat (0 : U256).toBytes
  have bytesInside : memorySizeAfterAccess m.size q.toNat 32 = m.size := by
    rw [size]
    rcases pointer with rfl | rfl <;> decide
  have lengthInside : memorySizeAfterAccess 992 lengthSlot.toNat 32 = 992 := by
    rcases pointer with rfl | rfl <;> decide
  have endInside : memorySizeAfterAccess 992 endSlot.toNat 32 = 992 := by
    rcases pointer with rfl | rfl <;> decide
  have lengthSize : length.size = 992 :=
    (size_mstore size (by decide) lengthSlot.toNat 0).trans lengthInside
  have encodedSize : encoded.size = 992 :=
    (size_mstore lengthSize (by decide) endSlot.toNat 0).trans endInside
  have storeLength : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses m.size [(lengthSlot.toNat, 32)]) -
        calculateMemoryGasCost m.size) = 3 := by
    rw [size]
    simp only [memorySizeAfterAccesses, lengthInside, Nat.sub_self]
    rfl
  have storePadding : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses length.size [(endSlot.toNat, 32)]) -
        calculateMemoryGasCost length.size) = 3 := by
    rw [lengthSize]
    simp only [memorySizeAfterAccesses, endInside, Nat.sub_self]
    rfl
  have encodedOffset : encoded.wordAt base.toNat = 0x20 :=
    (wordAt_mstore_ne length base.toNat endSlot.toNat 0 (Or.inr (by
      rcases pointer with rfl | rfl <;> decide))).trans
      ((wordAt_mstore_ne m base.toNat lengthSlot.toNat 0 (Or.inr (by
        rcases pointer with rfl | rfl <;> decide))).trans offsetWord)
  have lengthIndex : base.toNat + 32 = lengthSlot.toNat := by
    rcases pointer with rfl | rfl <;> decide
  have encodedLength : encoded.wordAt (base.toNat + 32) = 0 := by
    rw [lengthIndex]
    exact (wordAt_mstore_ne length lengthSlot.toNat endSlot.toNat 0 (Or.inr (by
      rcases pointer with rfl | rfl <;> decide))).trans (wordAt_mstore m lengthSlot.toNat 0)
  refine h.jumpdest hc (pc := 0x02e5) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 208) (by omega) fun _ h208 => ?_
  refine h208.swap hc (pc := 0x02e6) 0 (S' := [lengthSlot, q, 0x339, 0x4f3, base, base, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 211) (by omega) fun _ h211 => ?_
  refine h211.push hc (pc := 0x02e7) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 (c + 214) rfl (by omega) fun _ h214 => ?_
  refine h214.push hc (pc := 0x0308) [0x1f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x1f (c + 217) rfl (by omega) fun _ h217 => ?_
  refine h217.push hc (pc := 0x030a) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x20 (c + 220) rfl (by omega) fun _ h220 => ?_
  refine h220.dup hc (pc := 0x030c) 0 (v := 0x20) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 223) (by omega) fun _ h223 => ?_
  refine h223.swap hc (pc := 0x030d) 4 (S' := [q, 0x20, 0x1f, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, lengthSlot, 0x20, 0x339, 0x4f3, base, base, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 226) (by omega) fun _ h226 => ?_
  refine h226.dup hc (pc := 0x030e) 0 (v := q) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 229) (by omega) fun _ h229 => ?_
  refine h229.mload hc (pc := 0x030f) (nextAt_trie (by decide +kernel)) bytesInside
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0 bytesLength (c + 232) (by omega) fun _ h232 => ?_
  refine h232.swap hc (pc := 0x0310) 1 (S' := [0x20, q, 0, 0x1f, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, lengthSlot, 0x20, 0x339, 0x4f3, base, base, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 235) (by omega) fun _ h235 => ?_
  refine h235.dup hc (pc := 0x0311) 2 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 238) (by omega) fun _ h238 => ?_
  refine h238.swap hc (pc := 0x0312) 1 (S' := [q, 0x20, 0, 0, 0x1f, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, lengthSlot, 0x20, 0x339, 0x4f3, base, base, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 241) (by omega) fun _ h241 => ?_
  refine h241.dup hc (pc := 0x0313) 2 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 244) (by omega) fun _ h244 => ?_
  refine h244.dup hc (pc := 0x0314) 7 (v := lengthSlot) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 247) (by omega) fun _ h247 => ?_
  refine h247.mstore hc (pc := 0x0315) (nextAt_trie (by decide +kernel)) storeLength
    (by omega) (c + 250) (by omega) fun _ h250 => ?_
  refine h250.bin hc (pc := 0x0316) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) base (by rcases pointer with rfl | rfl <;> decide +kernel)
    (c + 253) (by omega) fun _ h253 => ?_
  refine h253.dup hc (pc := 0x0317) 6 (v := 0x20) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 256) (by omega) fun _ h256 => ?_
  refine h256.dup hc (pc := 0x0318) 6 (v := lengthSlot) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 259) (by omega) fun _ h259 => ?_
  refine h259.bin hc (pc := 0x0319) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) endSlot (by rcases pointer with rfl | rfl <;> decide +kernel)
    (c + 262) (by omega) fun _ h262 => ?_
  refine callbackEmptyMcopy hc copyEnabled h262 (by omega) fun _ h265 => ?_
  refine h265.push0 hc (pc := 0x031b) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 267) (by omega) fun _ h267 => ?_
  refine h267.dup hc (pc := 0x031c) 5 (v := 0x20) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 270) (by omega) fun _ h270 => ?_
  refine h270.dup hc (pc := 0x031d) 2 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 273) (by omega) fun _ h273 => ?_
  refine h273.dup hc (pc := 0x031e) 6 (v := lengthSlot) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 276) (by omega) fun _ h276 => ?_
  refine h276.bin hc (pc := 0x031f) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) lengthSlot (by rcases pointer with rfl | rfl <;> decide +kernel)
    (c + 279) (by omega) fun _ h279 => ?_
  refine h279.bin hc (pc := 0x0320) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) endSlot (by rcases pointer with rfl | rfl <;> decide +kernel)
    (c + 282) (by omega) fun _ h282 => ?_
  refine h282.mstore hc (pc := 0x0321) (nextAt_trie (by decide +kernel)) storePadding
    (by omega) (c + 285) (by omega) fun _ h285 => ?_
  refine h285.bin hc (pc := 0x0322) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x1f (by rcases pointer with rfl | rfl <;> decide +kernel)
    (c + 288) (by omega) fun _ h288 => ?_
  refine h288.bin hc (pc := 0x0323) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0 (by rcases pointer with rfl | rfl <;> decide +kernel)
    (c + 291) (by omega) fun _ h291 => ?_
  refine h291.bin hc (pc := 0x0324) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) lengthSlot (by rcases pointer with rfl | rfl <;> decide +kernel)
    (c + 294) (by omega) fun _ h294 => ?_
  refine h294.bin hc (pc := 0x0325) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) endSlot (by rcases pointer with rfl | rfl <;> decide +kernel)
    (c + 297) (by omega) fun _ h297 => ?_
  refine h297.swap hc (pc := 0x0326) 0 (S' := [0x339, endSlot, 0x4f3, base, base, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 300) (by omega) fun _ h300 => ?_
  refine h300.jump hc (pc := 0x0327) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x339 (c + 308) rfl (by omega) fun _ h308 => ?_
  refine h308.jumpdest hc (pc := 0x0339) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 309) (by omega) fun _ h309 => ?_
  refine h309.swap hc (pc := 0x033a) 0 (S' := [0x4f3, endSlot, base, base, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 312) (by omega) fun _ h312 => ?_
  refine h312.jump hc (pc := 0x033b) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x4f3 (c + 320) rfl (by omega) fun _ h320 => ?_
  refine h320.jumpdest hc (pc := 0x04f3) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 321) (by omega) fun _ h321 => ?_
  refine h321.bin hc (pc := 0x04f4) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x40 (by rcases pointer with rfl | rfl <;> decide +kernel)
    (c + 324) (by omega) fun _ h324 => ?_
  refine h324.swap hc (pc := 0x04f5) 0 (S' := [base, 0x40, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 327) (by omega) fun _ h327 => ?_
  exact k _ encoded encodedSize encodedOffset encodedLength h327

/-- `callback_returnEmpty`, keeping that the return makes no call. -/
theorem callback_returnEmptyKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {q : U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [0x91dd7346] m G c) (size : m.size = 992) (free : m.wordAt 0x40 = q)
    (pointer : q = 0x2c0 ∨ q = 0x360) (gas : c + 327 ≤ G) :
    ∃ out, RunKeeps ⟨0x1957, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · []) ∧
      out.world = W ∧ out.machine.gasLeft = G - (c + 327) := by
  let base := q + 0x20
  have walk : Reach ⟨0x1957, ctx, s⟩ fun r => r.pc = 0x04f6 ∧ r.context = ctx ∧
      ∃ encoded, encoded.size = 992 ∧ encoded.wordAt base.toNat = 0x20 ∧
        encoded.wordAt (base.toNat + 32) = 0 ∧
        Sh W r.state [base, 0x40, 0x91dd7346] encoded G (c + 327) :=
    by
      refine callbackAllocateEmptyReturn hc fork h size free pointer (by omega)
        fun _ _ paid newFree len allocated => ?_
      refine callbackEncodeEmptyHead hc allocated paid newFree len pointer (by omega)
        fun _ _ paid offset len head => ?_
      exact callbackEncodeEmptyTail hc fork head paid offset len pointer gas
        (fun _ encoded paid offset len ready => Reach.here ⟨rfl, rfl, encoded, paid, offset, len, ready⟩)
  obtain ⟨⟨pc, actual, state⟩, ⟨path⟩, atReturn, sameContext, encoded, paid, offset, len, ready⟩ := walk
  change pc = 0x04f6 at atReturn
  change actual = ctx at sameContext
  subst pc
  subst actual
  let out := wordPost state [0x91dd7346] 0
  have decoded : HaltOp.At ctx.code 0x04f6 .return_ := by
    rw [HaltOp.At, hc, ← getOpT_eq codeTrie]
    rfl
  have inside : memorySizeAfterAccess state.machine.memory.size base.toNat 64 =
      state.machine.memory.size := by
    rw [ready.memory, paid]
    rcases pointer with rfl | rfl <;> decide
  have ext : (state.machine.memory.read base.toNat 64).2 = state.machine.memory :=
    Memory.extend_eq_self inside
  have readBytes : (state.machine.memory.read base.toNat 64).1 =
      (0x20 : U256).toBytes ++ (0 : U256).toBytes := by
    rw [ready.memory, show (64 : Nat) = 32 + 32 by decide, Memory.read_append,
      Memory.read_wordAt_bytes, Memory.read_wordAt_bytes, offset, len]
  have noCharge : calculateMemoryGasCost
      (memorySizeAfterAccesses state.machine.memory.size [(base.toNat, 64)]) -
      calculateMemoryGasCost state.machine.memory.size = 0 := by
    simp only [memorySizeAfterAccesses, inside, Nat.sub_self]
  have halted : step ⟨0x04f6, ctx, state⟩ =
      .ok (.exit (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out)) := by
    have stack : state.machine.stack = [base, 0x40, 0x91dd7346] := ready.stack
    have width : (0x40 : U256).toNat = 64 := rfl
    rw [step_of_halt (r := ⟨0x04f6, ctx, state⟩) decoded]
    simp only [HaltOp.step, Frame.Exit.catchHalt, Frame.State.popToNat, Frame.State.liftMachineValue,
      Frame.State.liftMachine, Frame.State.chargeGas, Machine.popToNat, Machine.pop, stack,
      Frame.State.withMachine, Machine.memoryExpansionCost, width, noCharge,
      Machine.chargeGas, safeSub, Nat.zero_le, Nat.sub_zero, bind, Except.bind, pure, Except.pure,
      Machine.readMemory, readBytes, ext, Except.map, wordPost, out, ↓reduceIte]
  exact ⟨out, RunKeeps.prefix path (RunKeeps.callFree (.halt halted) trivial), ready.world, (Nat.sub_zero _).trans ready.gas⟩

open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie lockKey lockWord)

/-- The two-action callback returns the 64-byte ABI encoding of empty bytes
from the deployed RETURN. The caller uses 327 gas after leaving the action loop. -/
theorem callback_returnEmpty {ctx : CallContext} {s : Frame.State} {W : World}
    {q : U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [0x91dd7346] m G c) (size : m.size = 992) (free : m.wordAt 0x40 = q)
    (pointer : q = 0x2c0 ∨ q = 0x360) (gas : c + 327 ≤ G) :
    ∃ out, Nonempty (Frame.Run ⟨0x1957, ctx, s⟩
      (.exit (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out)))) ∧
      out.world = W ∧ out.machine.gasLeft = G - (c + 327) :=
  let ⟨out, keeps, world, left⟩ := callback_returnEmptyKeeps hc fork h size free pointer gas
  ⟨out, keeps.nonempty, world, left⟩

/-- The successful unlock child returns the ABI representation of empty bytes. -/
def modifyLiquiditiesUnlockReply : Bytes :=
  (0x20 : U256).toBytes ++ (0 : U256).toBytes

/-- The outer caller copies the reply, advances the free pointer twice, and
initializes the decoded empty bytes object and its padding. -/
def modifyLiquiditiesReplyMemory (m : Memory) : Memory :=
  let copied := m.write 0x80 modifyLiquiditiesUnlockReply
  let allocated := copied.write 0x40 (0xc0 : U256).toBytes
  let object := allocated.write 0x40 (0xe0 : U256).toBytes
  let length := object.write 0xc0 (0 : U256).toBytes
  length.write 0xe0 (0 : U256).toBytes

private theorem modifyLiquiditiesUnlockReply_length : modifyLiquiditiesUnlockReply.length = 64 := by
  decide +kernel

/-- Follow the successful unlock reply to its 64-byte copy, keeping
the return data and the caller's saved continuation. -/
private theorem modifyLiquidities_successfulReplyHeader {ctx : CallContext} {s0 : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat} {output : Bytes} {deadline : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h0 : Sh W s0 (1 :: 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) m G c)
    (reply0 : s0.machine.returnData = output) (replySize : output.length = 64)
    (gas : c + 43 ≤ G) (room : S.length + 16 < 1024) :
    Reach ⟨0x21bb, ctx, s0⟩ fun r => r.pc = 0x21d2 ∧ r.context = ctx ∧
      Sh W r.state (0x80 :: 0x0 :: 0x40 :: 0x40 :: 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) m G (c + 43) ∧
      r.state.machine.returnData = output := by
  refine Blanc.Lift.replyWordStep h0 reply0 (post := 0x1 :: 0x1 :: 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
    (cost := 3) (spent := c + 3) (by
      have advanced := Forward.step_dup (r := ⟨0x21bb, ctx, s0⟩) (n := 0) (dec_plain hc (nextAt_trie (pc := 0x21bb) (by decide +kernel)))
        (by dsimp only; rw [h0.stack]; rfl) (by change 3 ≤ s0.machine.gasLeft; rw [h0.gas]; omega) (by dsimp only; rw [h0.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h0.stack] at advanced
      exact advanced)
    (by omega) (by omega) fun s1 h1 reply1 => ?_
  refine Blanc.Lift.replyWordStep h1 reply1 (post := 0x0 :: 0x1 :: 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
    (cost := 3) (spent := c + 6) (by
      exact Forward.step_unary (r := ⟨0x21bc, ctx, s1⟩) (op := .iszero) rfl (dec_plain hc (nextAt_trie (pc := 0x21bc) (by decide +kernel))) h1.stack
        (by change 3 ≤ s1.machine.gasLeft; rw [h1.gas]; omega) (by simp only [List.length_cons]; omega))
    (by omega) (by omega) fun s2 h2 reply2 => ?_
  refine Blanc.Lift.replyWordStep h2 reply2 (post := 0x13c9 :: 0x0 :: 0x1 :: 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
    (cost := 3) (spent := c + 9) (by
      have advanced := Forward.step_push (r := ⟨0x21bd, ctx, s2⟩)
        (dec_push hc (bs := [0x13, 0xc9]) (hb := by decide) (nextAt_trie (pc := 0x21bd) (by decide +kernel)))
        (by decide) (by change 3 ≤ s2.machine.gasLeft; rw [h2.gas]; omega) (by dsimp only; rw [h2.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h2.stack] at advanced
      exact advanced)
    (by omega) (by omega) fun s3 h3 reply3 => ?_
  refine Blanc.Lift.replyWordStep h3 reply3 (post := 0x1 :: 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
    (cost := 10) (spent := c + 19) (by
      exact Forward.step_jumpi_fall (r := ⟨0x21c0, ctx, s3⟩) (dec_jump hc (jumpAt_trie (pc := 0x21c0) (by decide +kernel))) h3.stack (by change 10 ≤ s3.machine.gasLeft; rw [h3.gas]; omega))
    (by omega) (by omega) fun s4 h4 reply4 => ?_
  refine Blanc.Lift.replyWordStep h4 reply4 (post := 0x21cd :: 0x1 :: 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
    (cost := 3) (spent := c + 22) (by
      have advanced := Forward.step_push (r := ⟨0x21c1, ctx, s4⟩)
        (dec_push hc (bs := [0x21, 0xcd]) (hb := by decide) (nextAt_trie (pc := 0x21c1) (by decide +kernel)))
        (by decide) (by change 3 ≤ s4.machine.gasLeft; rw [h4.gas]; omega) (by dsimp only; rw [h4.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h4.stack] at advanced
      exact advanced)
    (by omega) (by omega) fun s5 h5 reply5 => ?_
  refine Blanc.Lift.replyWordStep h5 reply5 (post := 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
    (cost := 10) (spent := c + 32) (by
      exact Forward.step_jumpi_taken (r := ⟨0x21c4, ctx, s5⟩) (dec_jump hc (jumpAt_trie (pc := 0x21c4) (by decide +kernel))) h5.stack
        (by decide) (jumpable_of hc (by decide +kernel)) (by change 10 ≤ s5.machine.gasLeft; rw [h5.gas]; omega))
    (by omega) (by omega) fun s6 h6 reply6 => ?_
  refine Blanc.Lift.replyWordStep h6 reply6 (post := 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
    (cost := 1) (spent := c + 33) (by
      have advanced := Forward.step_jumpdest (r := ⟨0x21cd, ctx, s6⟩) (dec_jump hc (jumpAt_trie (pc := 0x21cd) (by decide +kernel))) (by change 1 ≤ s6.machine.gasLeft; rw [h6.gas]; omega)
      dsimp only at advanced
      rw [h6.stack] at advanced
      exact advanced)
    (by omega) (by omega) fun s7 h7 reply7 => ?_
  refine Blanc.Lift.replyWordStep h7 reply7 (post := 0x40 :: 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
    (cost := 2) (spent := c + 35) (by
      have advanced := Forward.step_context (r := ⟨0x21ce, ctx, s7⟩) (op := .returndatasize) rfl (dec_plain hc (nextAt_trie (pc := 0x21ce) (by decide +kernel)))
        (by change 2 ≤ s7.machine.gasLeft; rw [h7.gas]; omega) (by dsimp only; rw [h7.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [reply7, replySize, h7.stack] at advanced
      exact advanced)
    (by omega) (by omega) fun s8 h8 reply8 => ?_
  refine Blanc.Lift.replyWordStep h8 reply8 (post := 0x40 :: 0x40 :: 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
    (cost := 3) (spent := c + 38) (by
      have advanced := Forward.step_dup (r := ⟨0x21cf, ctx, s8⟩) (n := 0) (dec_plain hc (nextAt_trie (pc := 0x21cf) (by decide +kernel)))
        (by dsimp only; rw [h8.stack]; rfl) (by change 3 ≤ s8.machine.gasLeft; rw [h8.gas]; omega) (by dsimp only; rw [h8.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h8.stack] at advanced
      exact advanced)
    (by omega) (by omega) fun s9 h9 reply9 => ?_
  refine Blanc.Lift.replyWordStep h9 reply9 (post := 0x0 :: 0x40 :: 0x40 :: 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
    (cost := 2) (spent := c + 40) (by
      have advanced := Forward.step_push0 (r := ⟨0x21d0, ctx, s9⟩) (dec_push hc (bs := []) (hb := by decide) (nextAt_trie (pc := 0x21d0) (by decide +kernel)))
        (forks_opcodes _ fork).1 (by change 2 ≤ s9.machine.gasLeft; rw [h9.gas]; omega) (by dsimp only; rw [h9.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h9.stack] at advanced
      exact advanced)
    (by omega) (by omega) fun s10 h10 reply10 => ?_
  refine Blanc.Lift.replyWordStep h10 reply10 (post := 0x80 :: 0x0 :: 0x40 :: 0x40 :: 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
    (cost := 3) (spent := c + 43) (by
      have advanced := Forward.step_dup (r := ⟨0x21d1, ctx, s10⟩) (n := 3) (dec_plain hc (nextAt_trie (pc := 0x21d1) (by decide +kernel)))
        (by dsimp only; rw [h10.stack]; rfl) (by change 3 ≤ s10.machine.gasLeft; rw [h10.gas]; omega) (by dsimp only; rw [h10.stack]; simp only [List.length_cons]; omega)
      dsimp only at advanced
      rw [h10.stack] at advanced
      exact advanced)
    (by omega) (by omega) fun s11 h11 reply11 => ?_
  exact Reach.here ⟨rfl, rfl, h11, reply11⟩

private theorem outerReply_cleared (W : World) (ctx : CallContext) :
    lockWord (tstoreWorld W ctx.recipient lockKey 0) ctx = 0 := by
  change ((W.transientStorage.setStorageValue ctx.recipient lockKey 0).getD ctx.recipient
    .empty).get lockKey = 0
  unfold TransientStorage.setStorageValue
  rw [Std.TreeMap.getD_eq_getD_getElem?, TransientStorage.getElem?_set, ite_eq_left rfl]
  split
  · rfl
  · exact Storage.get_set_self _ _ _

private theorem outerReply_copiedWords (m : Memory) :
    let copied := m.write 0x80 modifyLiquiditiesUnlockReply
    copied.wordAt 0x80 = 0x20 ∧ copied.wordAt 0xa0 = 0 := by
  let reply := modifyLiquiditiesUnlockReply
  let copied := m.write 0x80 reply
  have length : reply.length = 64 := modifyLiquiditiesUnlockReply_length
  have low : (copied.read 0x80 32).1 = reply.take 32 := by
    have all := Memory.read_write_exact m 0x80 reply
    change (copied.read 0x80 reply.length).1 = reply at all
    rw [length, show (64 : Nat) = 32 + 32 from rfl, Memory.read_append] at all
    have first := congrArg (fun bytes : Bytes => bytes.take 32) all
    rw [List.take_left' (Memory.read_length copied 0x80 32)] at first
    exact first
  have high : (copied.read 0xa0 32).1 = reply.drop 32 := by
    have rest := Memory.read_write_drop m 0x80 32 reply (by omega)
    rwa [length] at rest
  change copied.wordAt 0x80 = 0x20 ∧ copied.wordAt 0xa0 = 0
  exact ⟨by rw [Memory.wordAt, low, show reply.take 32 = (0x20 : U256).toBytes from by decide +kernel,
      U256.toU256_toBytes], by rw [Memory.wordAt, high,
        show reply.drop 32 = (0 : U256).toBytes from by decide +kernel, U256.toU256_toBytes]⟩

private theorem outerReply_copyAndAllocate {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat} {deadline : U256}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code)
    (h43 : Sh W s (0x80 :: 0 :: 0x40 :: 0x40 :: 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
      m G (c + 43)) (reply : s.machine.returnData = modifyLiquiditiesUnlockReply)
    (size : m.size = 832) (gas : c + 145 ≤ G) (room : S.length + 16 < 1024)
    (k : ∀ t, Sh W t (0x40 :: 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
      ((m.write 0x80 modifyLiquiditiesUnlockReply).write 0x40 (0xc0 : U256).toBytes)
      G (c + 145) → Reach ⟨0x21dc, ctx, t⟩ P) :
    Reach ⟨0x21d2, ctx, s⟩ P := by
  let copied := m.write 0x80 modifyLiquiditiesUnlockReply
  have copiedSize : copied.size = 832 :=
    size_write_of_inside size (by decide) 0x80 modifyLiquiditiesUnlockReply
      (by rw [modifyLiquiditiesUnlockReply_length]; decide)
  have decode : NextOp.At ctx.code 0x21d2 (.plain .returndatacopy) :=
    dec_plain hc (nextAt_trie (by decide +kernel))
  have slice : modifyLiquiditiesUnlockReply.sliceD 0 64 0 = modifyLiquiditiesUnlockReply := by
    decide +kernel
  refine h43.returndatacopy (charge := 9) (c' := c + 52) decode reply
    (by change 0 + 64 ≤ modifyLiquiditiesUnlockReply.length
        rw [modifyLiquiditiesUnlockReply_length])
    (by rw [size]; decide) (by omega) (by omega) fun _ afterCopy => ?_
  have h52 := afterCopy.mem_eq (show m.write 0x80 (modifyLiquiditiesUnlockReply.sliceD 0 64 0) =
      copied by rw [slice])
  refine h52.push hc (pc := 0x21d3) [0x21, 0xdc] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x21dc (c + 55) rfl (by omega) fun _ h55 => ?_
  refine h55.dup hc (pc := 0x21d6) 1 (v := 0x40) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 58) (by omega) fun _ h58 => ?_
  refine h58.dup hc (pc := 0x21d7) 3 (v := 0x80) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 61) (by omega) fun _ h61 => ?_
  refine h61.push hc (pc := 0x21d8) [0x06, 0xae] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x6ae (c + 64) rfl (by omega) fun _ h64 => ?_
  refine h64.jump hc (pc := 0x21db) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    0x06ae (c + 72) rfl (by omega) fun _ h72 => ?_
  exact callbackAllocatePaid (top := 0xc0) (spent := c + 145) hc h72
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [copiedSize]; decide)
    (by omega) (by simp only [List.length_cons]; omega) (by omega) k

private theorem outerReply_readBytes {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat} {deadline : U256}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code)
    (h145 : Sh W s (0x40 :: 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) m G (c + 145))
    (size : m.size = 832) (word_21eb : m.wordAt 0x80 = 0x20) (word_220a : m.wordAt 0xa0 = 0)
    (gas : c + 257 ≤ G) (room : S.length + 16 < 1024)
    (k : ∀ t, Sh W t (0 :: 0xc0 :: 0xa0 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
      m G (c + 257) → Reach ⟨0x220b, ctx, t⟩ P) :
    Reach ⟨0x21dc, ctx, s⟩ P := by
  have inside_21eb : memorySizeAfterAccess m.size 0x80 32 = m.size := by rw [size]; decide
  have inside_220a : memorySizeAfterAccess m.size 0xa0 32 = m.size := by rw [size]; decide
  refine h145.jumpdest hc (pc := 0x21dc) (jumpAt_trie (by decide +kernel)) (by omega) (c + 146) (by omega) fun _ h146 => ?_
  refine h146.dup hc (pc := 0x21dd) 1 (v := 0x80) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 149) (by omega) fun _ h149 => ?_
  refine h149.bin hc (pc := 0x21de) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xc0 (by decide +kernel) (c + 152) (by omega) fun _ h152 => ?_
  refine h152.swap hc (pc := 0x21df) 0 (S' := 0x80 :: 0xc0 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 155) (by omega) fun _ h155 => ?_
  refine h155.push hc (pc := 0x21e0) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x20 (c + 158) rfl (by omega) fun _ h158 => ?_
  refine h158.dup hc (pc := 0x21e2) 1 (v := 0x80) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 161) (by omega) fun _ h161 => ?_
  refine h161.dup hc (pc := 0x21e3) 3 (v := 0xc0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 164) (by omega) fun _ h164 => ?_
  refine h164.bin hc (pc := 0x21e4) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x40 (by decide +kernel) (c + 167) (by omega) fun _ h167 => ?_
  refine h167.bin hc (pc := 0x21e5) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 170) (by omega) fun _ h170 => ?_
  refine h170.push hc (pc := 0x21e6) [0x02, 0xa6] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x2a6 (c + 173) rfl (by omega) fun _ h173 => ?_
  refine h173.jumpi_fall hc (pc := 0x21e9) (jumpAt_trie (by decide +kernel)) (by omega) (c + 183) (by omega) fun _ h183 => ?_
  refine h183.dup hc (pc := 0x21ea) 0 (v := 0x80) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 186) (by omega) fun _ h186 => ?_
  refine h186.mload hc (pc := 0x21eb) (nextAt_trie (by decide +kernel)) inside_21eb
    (by omega) (by simp only [List.length_cons]; omega) 0x20 word_21eb (c + 189) (by omega) fun _ h189 => ?_
  refine h189.swap hc (pc := 0x21ec) 0 (S' := 0x80 :: 0x20 :: 0xc0 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 192) (by omega) fun _ h192 => ?_
  refine h192.push hc (pc := 0x21ed) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xffffffffffffffff (c + 195) rfl (by omega) fun _ h195 => ?_
  refine h195.dup hc (pc := 0x21f6) 2 (v := 0x20) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 198) (by omega) fun _ h198 => ?_
  refine h198.bin hc (pc := 0x21f7) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 201) (by omega) fun _ h201 => ?_
  refine h201.push hc (pc := 0x21f8) [0x02, 0xa6] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x2a6 (c + 204) rfl (by omega) fun _ h204 => ?_
  refine h204.jumpi_fall hc (pc := 0x21fb) (jumpAt_trie (by decide +kernel)) (by omega) (c + 214) (by omega) fun _ h214 => ?_
  refine h214.bin hc (pc := 0x21fc) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xa0 (by decide +kernel) (c + 217) (by omega) fun _ h217 => ?_
  refine h217.swap hc (pc := 0x21fd) 0 (S' := 0xc0 :: 0xa0 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 220) (by omega) fun _ h220 => ?_
  refine h220.dup hc (pc := 0x21fe) 0 (v := 0xc0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 223) (by omega) fun _ h223 => ?_
  refine h223.push hc (pc := 0x21ff) [0x1f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1f (c + 226) rfl (by omega) fun _ h226 => ?_
  refine h226.dup hc (pc := 0x2201) 3 (v := 0xa0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 229) (by omega) fun _ h229 => ?_
  refine h229.bin hc (pc := 0x2202) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xbf (by decide +kernel) (c + 232) (by omega) fun _ h232 => ?_
  refine h232.bin hc (pc := 0x2203) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x1 (by decide +kernel) (c + 235) (by omega) fun _ h235 => ?_
  refine h235.un hc (pc := 0x2204) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 238) (by omega) fun _ h238 => ?_
  refine h238.push hc (pc := 0x2205) [0x02, 0xa6] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x2a6 (c + 241) rfl (by omega) fun _ h241 => ?_
  refine h241.jumpi_fall hc (pc := 0x2208) (jumpAt_trie (by decide +kernel)) (by omega) (c + 251) (by omega) fun _ h251 => ?_
  refine h251.dup hc (pc := 0x2209) 1 (v := 0xa0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 254) (by omega) fun _ h254 => ?_
  refine h254.mload hc (pc := 0x220a) (nextAt_trie (by decide +kernel)) inside_220a
    (by omega) (by simp only [List.length_cons]; omega) 0x0 word_220a (c + 257) (by omega) fun _ h257 => ?_
  exact k _ h257

private theorem outerReply_setLengthGuard {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat} {deadline : U256}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code)
    (h257 : Sh W s (0 :: 0xc0 :: 0xa0 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) m G (c + 257))
    (gas : c + 307 ≤ G) (room : S.length + 16 < 1024)
    (k : ∀ t, Sh W t (0 :: 0x284c :: 0xc0 :: 0 :: 0x2216 :: 0xc0 :: deadline ::
      0x240 :: 0x64 :: 0xdd46508f :: S) m G (c + 307) → Reach ⟨0x2418, ctx, t⟩ P) :
    Reach ⟨0x220b, ctx, s⟩ P := by
  refine h257.push hc (pc := 0x220b) [0x22, 0x16] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x2216 (c + 260) rfl (by omega) fun _ h260 => ?_
  refine h260.swap hc (pc := 0x220e) 2 (S' := 0xa0 :: 0x0 :: 0xc0 :: 0x2216 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 263) (by omega) fun _ h263 => ?_
  refine h263.push hc (pc := 0x220f) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x20 (c + 266) rfl (by omega) fun _ h266 => ?_
  refine h266.bin hc (pc := 0x2211) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xc0 (by decide +kernel) (c + 269) (by omega) fun _ h269 => ?_
  refine h269.push hc (pc := 0x2212) [0x28, 0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x2840 (c + 272) rfl (by omega) fun _ h272 => ?_
  refine h272.jump hc (pc := 0x2215) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    0x2840 (c + 280) rfl (by omega) fun _ h280 => ?_
  refine h280.jumpdest hc (pc := 0x2840) (jumpAt_trie (by decide +kernel)) (by omega) (c + 281) (by omega) fun _ h281 => ?_
  refine h281.swap hc (pc := 0x2841) 2 (S' := 0x2216 :: 0x0 :: 0xc0 :: 0xc0 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 284) (by omega) fun _ h284 => ?_
  refine h284.swap hc (pc := 0x2842) 1 (S' := 0xc0 :: 0x0 :: 0x2216 :: 0xc0 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 287) (by omega) fun _ h287 => ?_
  refine h287.swap hc (pc := 0x2843) 2 (S' := 0xc0 :: 0x0 :: 0x2216 :: 0xc0 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 290) (by omega) fun _ h290 => ?_
  refine h290.push hc (pc := 0x2844) [0x28, 0x4c] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x284c (c + 293) rfl (by omega) fun _ h293 => ?_
  refine h293.dup hc (pc := 0x2847) 2 (v := 0x0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 296) (by omega) fun _ h296 => ?_
  refine h296.push hc (pc := 0x2848) [0x24, 0x18] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x2418 (c + 299) rfl (by omega) fun _ h299 => ?_
  refine h299.jump hc (pc := 0x284b) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    0x2418 (c + 307) rfl (by omega) fun _ h307 => ?_
  exact k _ h307

private theorem outerReply_checkLength {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat} {deadline : U256}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code)
    (h307 : Sh W s (0 :: 0x284c :: 0xc0 :: 0 :: 0x2216 :: 0xc0 :: deadline ::
      0x240 :: 0x64 :: 0xdd46508f :: S) m G (c + 307))
    (gas : c + 359 ≤ G) (room : S.length + 16 < 1024)
    (k : ∀ t, Sh W t (0x20 :: 0xc0 :: 0 :: 0x2216 :: 0xc0 :: deadline ::
      0x240 :: 0x64 :: 0xdd46508f :: S) m G (c + 359) → Reach ⟨0x284c, ctx, t⟩ P) :
    Reach ⟨0x2418, ctx, s⟩ P := by
  refine h307.jumpdest hc (pc := 0x2418) (jumpAt_trie (by decide +kernel)) (by omega) (c + 308) (by omega) fun _ h308 => ?_
  refine h308.push hc (pc := 0x2419) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xffffffffffffffff (c + 311) rfl (by omega) fun _ h311 => ?_
  refine h311.dup hc (pc := 0x2422) 1 (v := 0x0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 314) (by omega) fun _ h314 => ?_
  refine h314.bin hc (pc := 0x2423) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 317) (by omega) fun _ h317 => ?_
  refine h317.push hc (pc := 0x2424) [0x06, 0xa9] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x6a9 (c + 320) rfl (by omega) fun _ h320 => ?_
  refine h320.jumpi_fall hc (pc := 0x2427) (jumpAt_trie (by decide +kernel)) (by omega) (c + 330) (by omega) fun _ h330 => ?_
  refine h330.push hc (pc := 0x2428) [0x1f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1f (c + 333) rfl (by omega) fun _ h333 => ?_
  refine h333.bin hc (pc := 0x242a) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x1f (by decide +kernel) (c + 336) (by omega) fun _ h336 => ?_
  refine h336.push hc (pc := 0x242b) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 (c + 339) rfl (by omega) fun _ h339 => ?_
  refine h339.bin hc (pc := 0x244c) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 342) (by omega) fun _ h342 => ?_
  refine h342.push hc (pc := 0x244d) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x20 (c + 345) rfl (by omega) fun _ h345 => ?_
  refine h345.bin hc (pc := 0x244f) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x20 (by decide +kernel) (c + 348) (by omega) fun _ h348 => ?_
  refine h348.swap hc (pc := 0x2450) 0 (S' := 0x284c :: 0x20 :: 0xc0 :: 0x0 :: 0x2216 :: 0xc0 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 351) (by omega) fun _ h351 => ?_
  refine h351.jump hc (pc := 0x2451) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    0x284c (c + 359) rfl (by omega) fun _ h359 => ?_
  exact k _ h359

private theorem outerReply_allocateObject {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat} {deadline : U256}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code)
    (h359 : Sh W s (0x20 :: 0xc0 :: 0 :: 0x2216 :: 0xc0 :: deadline ::
      0x240 :: 0x64 :: 0xdd46508f :: S) m G (c + 359))
    (size : m.size = 832) (word_2853 : m.wordAt 0x40 = 0xc0)
    (gas : c + 462 ≤ G) (room : S.length + 16 < 1024)
    (k : ∀ t, Sh W t (0 :: 0xc0 :: 0xc0 :: 0x2216 :: 0xc0 :: deadline :: 0x240 :: 0x64 ::
      0xdd46508f :: S) (m.write 0x40 (0xe0 : U256).toBytes) G (c + 462) →
      Reach ⟨0x285a, ctx, t⟩ P) :
    Reach ⟨0x284c, ctx, s⟩ P := by
  have inside_2853 : memorySizeAfterAccess m.size 0x40 32 = m.size := by rw [size]; decide
  refine h359.jumpdest hc (pc := 0x284c) (jumpAt_trie (by decide +kernel)) (by omega) (c + 360) (by omega) fun _ h360 => ?_
  refine h360.swap hc (pc := 0x284d) 1 (S' := 0x0 :: 0xc0 :: 0x20 :: 0x2216 :: 0xc0 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 363) (by omega) fun _ h363 => ?_
  refine h363.push hc (pc := 0x284e) [0x28, 0x5a] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x285a (c + 366) rfl (by omega) fun _ h366 => ?_
  refine h366.push hc (pc := 0x2851) [0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x40 (c + 369) rfl (by omega) fun _ h369 => ?_
  refine h369.mload hc (pc := 0x2853) (nextAt_trie (by decide +kernel)) inside_2853
    (by omega) (by simp only [List.length_cons]; omega) 0xc0 word_2853 (c + 372) (by omega) fun _ h372 => ?_
  refine h372.swap hc (pc := 0x2854) 3 (S' := 0x20 :: 0x285a :: 0x0 :: 0xc0 :: 0xc0 :: 0x2216 :: 0xc0 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 375) (by omega) fun _ h375 => ?_
  refine h375.dup hc (pc := 0x2855) 4 (v := 0xc0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 378) (by omega) fun _ h378 => ?_
  refine h378.push hc (pc := 0x2856) [0x06, 0xae] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x6ae (c + 381) rfl (by omega) fun _ h381 => ?_
  refine h381.jump hc (pc := 0x2859) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    0x06ae (c + 389) rfl (by omega) fun _ h389 => ?_
  exact callbackAllocatePaid (top := 0xe0) (spent := c + 462) hc h389
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by rw [size]; decide)
    (by omega) (by simp only [List.length_cons]; omega) (by omega) k

private theorem outerReply_storeObject {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat} {deadline : U256}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h462 : Sh W s (0 :: 0xc0 :: 0xc0 :: 0x2216 :: 0xc0 :: deadline :: 0x240 :: 0x64 ::
      0xdd46508f :: S) m G (c + 462)) (size : m.size = 832)
    (gas : c + 546 ≤ G) (room : S.length + 16 < 1024)
    (k : ∀ t, Sh W t (0xc0 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
      ((m.write 0xc0 (0 : U256).toBytes).write 0xe0 (0 : U256).toBytes) G (c + 546) →
      Reach ⟨0x2216, ctx, t⟩ P) :
    Reach ⟨0x285a, ctx, s⟩ P := by
  let stored := m.write 0xc0 (0 : U256).toBytes
  have storedSize : stored.size = 832 := (size_mstore size (by decide) 0xc0 0).trans (by decide)
  have paid_285f : Gas.veryLow +
      (calculateMemoryGasCost (memorySizeAfterAccesses m.size [(0xc0, 32)]) -
        calculateMemoryGasCost m.size) = 3 := by rw [size]; decide
  have paid_2874 : Gas.veryLow +
      (calculateMemoryGasCost (memorySizeAfterAccesses stored.size [(0xe0, 32)]) -
        calculateMemoryGasCost stored.size) = 3 := by rw [storedSize]; decide
  have pushEnabled := (forks_opcodes _ fork).1
  have copyEnabled : ctx.block.rules.opcodes.mcopy = true := fork.mcopy
  refine h462.jumpdest hc (pc := 0x285a) (jumpAt_trie (by decide +kernel)) (by omega) (c + 463) (by omega) fun _ h463 => ?_
  refine h463.dup hc (pc := 0x285b) 2 (v := 0xc0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 466) (by omega) fun _ h466 => ?_
  refine h466.swap hc (pc := 0x285c) 4 (S' := 0xc0 :: 0x0 :: 0xc0 :: 0xc0 :: 0x2216 :: 0xc0 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 469) (by omega) fun _ h469 => ?_
  refine h469.dup hc (pc := 0x285d) 1 (v := 0x0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 472) (by omega) fun _ h472 => ?_
  refine h472.dup hc (pc := 0x285e) 4 (v := 0xc0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 475) (by omega) fun _ h475 => ?_
  refine h475.mstore hc (pc := 0x285f) (nextAt_trie (by decide +kernel)) (k := 3) paid_285f (by omega) (c + 478) (by omega) fun _ h478 => ?_
  refine h478.dup hc (pc := 0x2860) 1 (v := 0x0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 481) (by omega) fun _ h481 => ?_
  refine h481.dup hc (pc := 0x2861) 3 (v := 0xc0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 484) (by omega) fun _ h484 => ?_
  refine h484.bin hc (pc := 0x2862) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xc0 (by decide +kernel) (c + 487) (by omega) fun _ h487 => ?_
  refine h487.bin hc (pc := 0x2863) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0x0 (by decide +kernel) (c + 490) (by omega) fun _ h490 => ?_
  refine h490.push hc (pc := 0x2864) [0x02, 0xa6] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x2a6 (c + 493) rfl (by omega) fun _ h493 => ?_
  refine h493.jumpi_fall hc (pc := 0x2867) (jumpAt_trie (by decide +kernel)) (by omega) (c + 503) (by omega) fun _ h503 => ?_
  refine h503.dup hc (pc := 0x2868) 2 (v := 0xc0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 506) (by omega) fun _ h506 => ?_
  refine h506.dup hc (pc := 0x2869) 1 (v := 0x0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 509) (by omega) fun _ h509 => ?_
  refine h509.push hc (pc := 0x286a) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x20 (c + 512) rfl (by omega) fun _ h512 => ?_
  refine h512.swap hc (pc := 0x286c) 3 (S' := 0xc0 :: 0x0 :: 0xc0 :: 0x0 :: 0x20 :: 0xc0 :: 0x2216 :: 0xc0 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 515) (by omega) fun _ h515 => ?_
  refine h515.dup hc (pc := 0x286d) 4 (v := 0x20) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 518) (by omega) fun _ h518 => ?_
  refine h518.push0 hc (pc := 0x286e) (by decide) (nextAt_trie (by decide +kernel)) pushEnabled (by omega)
    (by simp only [List.length_cons]; omega) (c + 520) (by omega) fun _ h520 => ?_
  refine h520.swap hc (pc := 0x286f) 6 (S' := 0xc0 :: 0x20 :: 0xc0 :: 0x0 :: 0xc0 :: 0x0 :: 0x20 :: 0x0 :: 0x2216 :: 0xc0 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 523) (by omega) fun _ h523 => ?_
  refine h523.bin hc (pc := 0x2870) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xe0 (by decide +kernel) (c + 526) (by omega) fun _ h526 => ?_
  refine h526.mcopyEmpty (pc := 0x2871) (c' := c + 529)
    (dec_plain hc (nextAt_trie (by decide +kernel))) copyEnabled (by omega) (by omega)
    fun _ h529 => ?_
  refine h529.bin hc (pc := 0x2872) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xc0 (by decide +kernel) (c + 532) (by omega) fun _ h532 => ?_
  refine h532.bin hc (pc := 0x2873) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xe0 (by decide +kernel) (c + 535) (by omega) fun _ h535 => ?_
  refine h535.mstore hc (pc := 0x2874) (nextAt_trie (by decide +kernel)) (k := 3) paid_2874 (by omega) (c + 538) (by omega) fun _ h538 => ?_
  refine h538.jump hc (pc := 0x2875) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    0x2216 (c + 546) rfl (by omega) fun _ h546 => ?_
  exact k _ h546

private theorem outerReply_clearLocker {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat} {deadline : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork) (notStatic : ctx.isStatic = false)
    (h546 : Sh W s (0xc0 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) m G (c + 546))
    (gas : c + 693 ≤ G) (room : S.length + 16 < 1024) :
    Reach ⟨0x2216, ctx, s⟩ fun r => r.pc = 0x21 ∧ r.context = ctx ∧
      Sh (tstoreWorld W ctx.recipient lockKey 0) r.state
        (deadline :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) m G (c + 693) := by
  have pushEnabled := (forks_opcodes _ fork).1
  have transientEnabled := (forks_access _ fork).1
  refine h546.jumpdest hc (pc := 0x2216) (jumpAt_trie (by decide +kernel)) (by omega) (c + 547) (by omega) fun _ h547 => ?_
  refine h547.pop hc (pc := 0x2217) (nextAt_trie (by decide +kernel)) (by omega) (c + 549) (by omega) fun _ h549 => ?_
  refine h549.dup hc (pc := 0x2218) 0 (v := deadline) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 552) (by omega) fun _ h552 => ?_
  refine h552.push hc (pc := 0x2219) [0x21, 0xc5] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x21c5 (c + 555) rfl (by omega) fun _ h555 => ?_
  refine h555.jump hc (pc := 0x221c) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    0x21c5 (c + 563) rfl (by omega) fun _ h563 => ?_
  refine h563.jumpdest hc (pc := 0x21c5) (jumpAt_trie (by decide +kernel)) (by omega) (c + 564) (by omega) fun _ h564 => ?_
  refine h564.push hc (pc := 0x21c6) [0x00, 0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x20 (c + 567) rfl (by omega) fun _ h567 => ?_
  refine h567.push hc (pc := 0x21c9) [0x37, 0x46] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x3746 (c + 570) rfl (by omega) fun _ h570 => ?_
  refine h570.jump hc (pc := 0x21cc) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    0x3746 (c + 578) rfl (by omega) fun _ h578 => ?_
  refine h578.jumpdest hc (pc := 0x3746) (jumpAt_trie (by decide +kernel)) (by omega) (c + 579) (by omega) fun _ h579 => ?_
  refine h579.push0 hc (pc := 0x3747) (by decide) (nextAt_trie (by decide +kernel)) pushEnabled (by omega)
    (by simp only [List.length_cons]; omega) (c + 581) (by omega) fun _ h581 => ?_
  refine h581.push hc (pc := 0x3748) [0x0a, 0xed, 0xd6, 0xbd, 0xe1, 0x0e, 0x3a, 0xa2, 0xad, 0xec, 0x09, 0x2b, 0x02, 0xa3, 0xe3, 0xe8, 0x05, 0x79, 0x55, 0x16, 0xcd, 0xa4, 0x1f, 0x27, 0xaa, 0x14, 0x5b, 0x8f, 0x30, 0x0a, 0xf8, 0x7a] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    lockKey (c + 584) rfl (by omega) fun _ h584 => ?_
  refine h584.tstore hc (pc := 0x3769) (nextAt_trie (by decide +kernel)) transientEnabled notStatic
    (by omega) (c + 684) (by omega) fun _ h684 => ?_
  refine h684.jump hc (pc := 0x376a) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega)
    0x0020 (c + 692) rfl (by omega) fun _ h692 => ?_
  refine h692.jumpdest hc (pc := 0x0020) (jumpAt_trie (by decide +kernel)) (by omega) (c + 693) (by omega) fun _ h693 => ?_
  exact Reach.here ⟨rfl, rfl, h693⟩

/-- Starting in the successful caller state at pc `0x21bb`, the deployed
outer PositionManager frame consumes 693 gas and stops with no output.
Its final memory and stack are exact, and the locker word is cleared. -/
theorem modifyLiquidities_finishUnlockReplyKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat} {deadline : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork) (notStatic : ctx.isStatic = false)
    (initial : Sh W s (1 :: 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) m G c)
    (reply : s.machine.returnData = modifyLiquiditiesUnlockReply)
    (size : m.size = 832) (gas : c + 693 ≤ G) (room : S.length + 16 < 1024) :
    ∃ out, RunKeeps ⟨0x21bb, ctx, s⟩ (.ok (.finished [] out)) (Blanc.Chain.CallView.CallsAre · []) ∧
      Sh (tstoreWorld W ctx.recipient lockKey 0) out
        (deadline :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
        (modifyLiquiditiesReplyMemory m) G (c + 693) ∧
      out.machine.memory.size = 832 ∧ lockWord out.world ctx = 0 := by
  let copied := m.write 0x80 modifyLiquiditiesUnlockReply
  let allocated := copied.write 0x40 (0xc0 : U256).toBytes
  let object := allocated.write 0x40 (0xe0 : U256).toBytes
  let length := object.write 0xc0 (0 : U256).toBytes
  have copiedSize : copied.size = 832 :=
    size_write_of_inside size (by decide) 0x80 modifyLiquiditiesUnlockReply
      (by rw [modifyLiquiditiesUnlockReply_length]; decide)
  have allocatedSize : allocated.size = 832 :=
    (size_mstore copiedSize (by decide) 0x40 0xc0).trans (by decide)
  have objectSize : object.size = 832 :=
    (size_mstore allocatedSize (by decide) 0x40 0xe0).trans (by decide)
  have lengthSize : length.size = 832 :=
    (size_mstore objectSize (by decide) 0xc0 0).trans (by decide)
  have finalSize : (modifyLiquiditiesReplyMemory m).size = 832 :=
    (size_mstore lengthSize (by decide) 0xe0 0).trans (by decide)
  have words : copied.wordAt 0x80 = 0x20 ∧ copied.wordAt 0xa0 = 0 := outerReply_copiedWords m
  have offset : allocated.wordAt 0x80 = 0x20 :=
    (wordAt_mstore_ne copied 0x80 0x40 0xc0 (Or.inl (by decide))).trans words.1
  have emptyLength : allocated.wordAt 0xa0 = 0 :=
    (wordAt_mstore_ne copied 0xa0 0x40 0xc0 (Or.inl (by decide))).trans words.2
  have free : allocated.wordAt 0x40 = 0xc0 := wordAt_mstore copied 0x40 0xc0
  have walk : Reach ⟨0x21bb, ctx, s⟩ fun r => r.pc = 0x21 ∧ r.context = ctx ∧
      Sh (tstoreWorld W ctx.recipient lockKey 0) r.state
        (deadline :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
        (modifyLiquiditiesReplyMemory m) G (c + 693) := by
    refine (modifyLiquidities_successfulReplyHeader hc fork initial reply
      modifyLiquiditiesUnlockReply_length (by omega) room).trans ?_
    rintro ⟨pc, actual, state⟩ ⟨atCopy, sameContext, h43, returnData⟩
    change pc = 0x21d2 at atCopy
    change actual = ctx at sameContext
    subst pc
    subst actual
    refine outerReply_copyAndAllocate hc h43 returnData size (by omega) room fun _ h145 => ?_
    refine outerReply_readBytes hc h145 allocatedSize offset emptyLength (by omega) room fun _ h257 => ?_
    refine outerReply_setLengthGuard hc h257 (by omega) room fun _ h307 => ?_
    refine outerReply_checkLength hc h307 (by omega) room fun _ h359 => ?_
    refine outerReply_allocateObject hc h359 allocatedSize free (by omega) room fun _ h462 => ?_
    refine outerReply_storeObject hc fork h462 objectSize (by omega) room fun _ h546 => ?_
    exact outerReply_clearLocker hc fork notStatic h546 gas room
  obtain ⟨⟨pc, actual, out⟩, ⟨path⟩, atStop, sameContext, ready⟩ := walk
  change pc = 0x21 at atStop
  change actual = ctx at sameContext
  subst pc
  subst actual
  have decoded : HaltOp.At ctx.code 0x21 .stop := by
    rw [HaltOp.At, hc, ← getOpT_eq codeTrie]
    rfl
  have halted : step ⟨0x21, ctx, out⟩ = .ok (.exit (.finished [] out)) := by
    rw [step_of_halt (r := ⟨0x21, ctx, out⟩) decoded]; rfl
  exact ⟨out, RunKeeps.prefix path (RunKeeps.halt halted |>.mono fun L hL => by subst hL; trivial), ready, ready.memory.symm ▸ finalSize,
    ready.world.symm ▸ outerReply_cleared W ctx⟩

/-- `modifyLiquidities_finishUnlockReplyKeeps` without the calls. -/
theorem modifyLiquidities_finishUnlockReply {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat} {deadline : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork) (notStatic : ctx.isStatic = false)
    (initial : Sh W s (1 :: 0x80 :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S) m G c)
    (reply : s.machine.returnData = modifyLiquiditiesUnlockReply)
    (size : m.size = 832) (gas : c + 693 ≤ G) (room : S.length + 16 < 1024) :
    ∃ out, Nonempty (Frame.Run ⟨0x21bb, ctx, s⟩ (.exit (.ok (.finished [] out)))) ∧
      Sh (tstoreWorld W ctx.recipient lockKey 0) out
        (deadline :: deadline :: 0x240 :: 0x64 :: 0xdd46508f :: S)
        (modifyLiquiditiesReplyMemory m) G (c + 693) ∧
      out.machine.memory.size = 832 ∧ lockWord out.world ctx = 0 := by
  obtain ⟨out, keeps, rest⟩ :=
    modifyLiquidities_finishUnlockReplyKeeps hc fork notStatic initial reply size gas room
  exact ⟨out, keeps.nonempty, rest⟩

/-- The outer PositionManager finishes the actual unlock child run and clears
its own locker before the deployed STOP. -/
theorem modifyLiquidities_finishUnlockSpawnKeeps {r : Frame.Running} {child : Frame}
    {running : Frame.Running} {raw : Frame.Exit} {W : World}
    {deadline : U256} {gasReturned : Nat}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (hc : r.context.code = code) (fork : WalkRules r.context.block.fork)
    (notStatic : r.context.isStatic = false)
    (spawn : step r = .ok (.spawn child ⟨.call 0x80 0, false⟩ 0x21bb))
    (entered : enter child = .run running) (run : Frame.Run running (.exit (.ok raw)))
    (settled : settle child raw =
      .ok (.success modifyLiquiditiesUnlockReply gasReturned meter W sub trail))
    (stack : child.checkpoint.stack = [0x80, deadline, 0x240, 0x64, 0xdd46508f])
    (size : child.checkpoint.memory.size = 832)
    (gas : 693 ≤ child.checkpoint.gasLeft + gasReturned) :
    ∃ out, RunKeeps r (.ok (.finished [] out)) (Blanc.Chain.CallView.CallsAre · [fun made inside =>
        made = ⟨some r.context, child.message, true, running.state.world, .ok raw >>= settle child⟩ ∧
        inside = Blanc.Chain.CallView.tried run]) ∧
      Sh (tstoreWorld W r.context.recipient lockKey 0) out
        [deadline, deadline, 0x240, 0x64, 0xdd46508f]
        (modifyLiquiditiesReplyMemory child.checkpoint.memory)
        (child.checkpoint.gasLeft + gasReturned) 693 ∧
      out.machine.memory.size = 832 ∧ lockWord out.world r.context = 0 := by
  obtain ⟨resumed, restart, initial, reply⟩ := resumeCallSuccessNoCopy
    (ctx := r.context) (child := child) (offset := 0x80) (returnedGas := gasReturned)
    (output := modifyLiquiditiesUnlockReply) (W := W) (meter := meter) (sub := sub) (trail := trail)
    fork stack (by simp only [List.length_cons, List.length_nil]; decide)
  obtain ⟨out, tail, ready, paid, cleared⟩ :=
    modifyLiquidities_finishUnlockReplyKeeps hc fork notStatic initial reply size
      (by simpa only [Nat.zero_add] using gas) (by decide)
  have restartRaw : resumeCaller r.context.block.rules child ⟨.call 0x80 0, false⟩
      (.ok raw >>= settle child) = .ok resumed := by
    change resumeCaller r.context.block.rules child _ (settle child raw) = .ok resumed
    rw [settled]
    exact restart
  exact ⟨out, RunKeeps.ranAre (Qc := fun _ => True) spawn entered ⟨run, trivial⟩ restartRaw
    (fun c _ => ⟨rfl, congrArg Blanc.Chain.CallView.tried (Subsingleton.elim c run)⟩) tail,
    ready, paid, cleared⟩

/-- `modifyLiquidities_finishUnlockSpawnKeeps` without the calls. -/
theorem modifyLiquidities_finishUnlockSpawn {r : Frame.Running} {child : Frame}
    {running : Frame.Running} {raw : Frame.Exit} {W : World}
    {deadline : U256} {gasReturned : Nat}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (hc : r.context.code = code) (fork : WalkRules r.context.block.fork)
    (notStatic : r.context.isStatic = false)
    (spawn : step r = .ok (.spawn child ⟨.call 0x80 0, false⟩ 0x21bb))
    (entered : enter child = .run running) (run : Frame.Run running (.exit (.ok raw)))
    (settled : settle child raw =
      .ok (.success modifyLiquiditiesUnlockReply gasReturned meter W sub trail))
    (stack : child.checkpoint.stack = [0x80, deadline, 0x240, 0x64, 0xdd46508f])
    (size : child.checkpoint.memory.size = 832)
    (gas : 693 ≤ child.checkpoint.gasLeft + gasReturned) :
    ∃ out, Nonempty (Frame.Run r (.exit (.ok (.finished [] out)))) ∧
      Sh (tstoreWorld W r.context.recipient lockKey 0) out
        [deadline, deadline, 0x240, 0x64, 0xdd46508f]
        (modifyLiquiditiesReplyMemory child.checkpoint.memory)
        (child.checkpoint.gasLeft + gasReturned) 693 ∧
      out.machine.memory.size = 832 ∧ lockWord out.world r.context = 0 := by
  obtain ⟨out, keeps, rest⟩ := modifyLiquidities_finishUnlockSpawnKeeps (deadline := deadline)
    hc fork notStatic spawn entered run settled stack size gas
  exact ⟨out, keeps.nonempty, rest⟩

open Blanc.Lift.UniswapV4.PositionManager.GasEntry (selML)
open Blanc.Lift.UniswapV4.PositionManager.GasToCall
  (LockClear lockKey lockWord lockedWorld managerWord mem5 mem5_size to_unlock_call
    unlockChild unlockChild_gas_ge)

/-- A fresh `modifyLiquidities` frame opens the deployed `unlock` call and
finishes with empty output when the actual child executes the expected reply.
The premise receives the concrete child checkpoint and grant at the spawn.
The caller's retained one sixty-fourth pays for its own reply path even if
the child returns no gas. -/
theorem modifyLiquidities_successfulRunKeepsAt {ctx : CallContext} {s : Frame.State} {W : World}
    {G : Nat} {deadline : U256} {unlockPost : Frame.State → Prop}
    {Qu : World → List Blanc.Chain.CallView.Item → Prop}
    (request : GasToCall.Req ctx deadline) (lock : LockClear W ctx)
    (ordinary : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none)
    (depth : ctx.depthLeft ≠ 0)
    (initial : Sh W s [] Memory.empty G 0) (gas : 48610 ≤ G) (width : G < 2 ^ 256)
    (executeUnlock : ∀ atCall acc,
      Nonempty (Frame.Run.Prefix ⟨0, ctx, s⟩ atCall) →
      let child := unlockChild ctx W atCall.state G deadline acc
      step atCall = .ok (.spawn child ⟨.call 0x80 0, false⟩ 0x21bb) →
      child.checkpoint.world = lockedWorld W ctx →
      except64th (G - 4258) ≤ child.message.gas →
      child.message.gas < 2 ^ 256 →
      ∃ running unlockOut, enter child = .run running ∧
        RunKeeps running (.ok (.finished modifyLiquiditiesUnlockReply unlockOut)) (Qu unlockOut.world) ∧
        unlockPost unlockOut) :
    ∃ acc unlockOut out, acc ≤ 2600 ∧
      RunKeeps ⟨0, ctx, s⟩ (.ok (.finished [] out)) (Blanc.Chain.CallView.CallsAre · [fun made inside =>
        made.caller = some ctx ∧ made.ranCode = true ∧ Blanc.Chain.CallView.succeeded made.result = true ∧
        Qu unlockOut.world (Blanc.Chain.CallView.calls inside)]) ∧
      unlockPost unlockOut ∧
      Sh (tstoreWorld unlockOut.world ctx.recipient lockKey 0) out
        [deadline, deadline, 0x240, 0x64, selML]
        (modifyLiquiditiesReplyMemory (mem5 ctx.calldata))
        ((G - 1658 - acc) / 64 + unlockOut.machine.gasLeft) 693 ∧
      out.machine.memory.size = 832 ∧ lockWord out.world ctx = 0 := by
  obtain ⟨⟨pc, actual, state⟩, ⟨preCall⟩, atCall, sameContext, ready, acc, bounded, spawn⟩ :=
    to_unlock_call request lock ordinary depth initial (by omega) width
  change pc = 0x21ba at atCall
  change actual = ctx at sameContext
  subst pc
  subst actual
  let child := unlockChild ctx W state G deadline acc
  have actualSpawn : step ⟨0x21ba, ctx, state⟩ =
      .ok (.spawn child ⟨.call 0x80 0, false⟩ 0x21bb) := spawn
  have childWorld : child.checkpoint.world = lockedWorld W ctx := ready.world
  have childFloor : except64th (G - 4258) ≤ child.message.gas :=
    unlockChild_gas_ge (ctx := ctx) (W := W) (s := state) (d := deadline) bounded
  have childWidth : child.message.gas < 2 ^ 256 := by
    change except64th (G - 1658 - acc) < 2 ^ 256
    exact lt_of_le_of_lt ((except64th_le _).trans (by omega)) width
  obtain ⟨running, unlockOut, entered, ⟨run, hrun⟩, post⟩ :=
    executeUnlock _ acc ⟨preCall.1⟩ actualSpawn childWorld childFloor childWidth
  let raw : Frame.Exit := .finished modifyLiquiditiesUnlockReply unlockOut
  let touched := unlockOut.recordTouch child.message.context.block.rules true child.message.context.recipient
  have settled : settle child raw =
      .ok (.success modifyLiquiditiesUnlockReply unlockOut.machine.gasLeft
        touched.machine.stateGas unlockOut.world touched.substate touched.trail) := by
    change settle child (.finished modifyLiquiditiesUnlockReply unlockOut) = _
    rw [MessageExecution.settle_ok_call child modifyLiquiditiesUnlockReply unlockOut rfl]; rfl
  have checkpoint : child.checkpoint.memory = mem5 ctx.calldata := by
    change state.machine.memory.extends [(0x80, 0x284), (0x80, 0)] = _
    calc
      _ = (mem5 ctx.calldata).extends [(0x80, 0x284), (0x80, 0)] :=
        congrArg (fun memory : Memory => memory.extends [(0x80, 0x284), (0x80, 0)]) ready.memory
      _ = _ := by
        have inside : memorySizeAfterAccesses (mem5 ctx.calldata).size [(0x80, 0x284), (0x80, 0)] =
            (mem5 ctx.calldata).size := by rw [mem5_size]; decide
        generalize mem5 ctx.calldata = m at inside ⊢
        cases m with
        | mk data size wf =>
          simp only [Memory.extends, inside]
  have paid : child.checkpoint.memory.size = 832 := by rw [checkpoint, mem5_size]
  have reserve : child.checkpoint.gasLeft = (G - 1658 - acc) / 64 := by
    change state.machine.gasLeft - (except64th (G - 1658 - acc) + acc) = _
    rw [ready.gas]
    unfold except64th
    omega
  have enough : 693 ≤ child.checkpoint.gasLeft + unlockOut.machine.gasLeft := by
    rw [reserve]
    omega
  obtain ⟨out, tail, finished, finalSize, cleared⟩ :=
    modifyLiquidities_finishUnlockSpawnKeeps (deadline := deadline) request.code request.fork request.notStatic
      actualSpawn entered run settled rfl paid enough
  refine ⟨acc, unlockOut, out, bounded, RunKeeps.prefix preCall (tail.mono fun L hL =>
    Blanc.Chain.CallView.CallsAre.mono (.cons (fun made inside ⟨hm, hi⟩ => by
      subst hm hi
      exact ⟨rfl, rfl, by
        change Blanc.Chain.CallView.succeeded (settle child raw) = true
        rw [settled]
        rfl, hrun⟩) .nil) hL), post, ?_, finalSize, cleared⟩
  simpa only [checkpoint, reserve, selML] using finished

/-- `modifyLiquidities_successfulRunKeepsAt` with the unlock's calls read without its returned
world. -/
theorem modifyLiquidities_successfulRunKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {G : Nat} {deadline : U256} {unlockPost : Frame.State → Prop}
    {Qu : List Blanc.Chain.CallView.Item → Prop}
    (request : GasToCall.Req ctx deadline) (lock : LockClear W ctx)
    (ordinary : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none)
    (depth : ctx.depthLeft ≠ 0)
    (initial : Sh W s [] Memory.empty G 0) (gas : 48610 ≤ G) (width : G < 2 ^ 256)
    (executeUnlock : ∀ atCall acc,
      Nonempty (Frame.Run.Prefix ⟨0, ctx, s⟩ atCall) →
      let child := unlockChild ctx W atCall.state G deadline acc
      step atCall = .ok (.spawn child ⟨.call 0x80 0, false⟩ 0x21bb) →
      child.checkpoint.world = lockedWorld W ctx →
      except64th (G - 4258) ≤ child.message.gas →
      child.message.gas < 2 ^ 256 →
      ∃ running unlockOut, enter child = .run running ∧
        RunKeeps running (.ok (.finished modifyLiquiditiesUnlockReply unlockOut)) Qu ∧
        unlockPost unlockOut) :
    ∃ acc unlockOut out, acc ≤ 2600 ∧
      RunKeeps ⟨0, ctx, s⟩ (.ok (.finished [] out)) (Blanc.Chain.CallView.CallsAre · [fun made inside =>
        made.caller = some ctx ∧ made.ranCode = true ∧ Blanc.Chain.CallView.succeeded made.result = true ∧
        Qu (Blanc.Chain.CallView.calls inside)]) ∧
      unlockPost unlockOut ∧
      Sh (tstoreWorld unlockOut.world ctx.recipient lockKey 0) out
        [deadline, deadline, 0x240, 0x64, selML]
        (modifyLiquiditiesReplyMemory (mem5 ctx.calldata))
        ((G - 1658 - acc) / 64 + unlockOut.machine.gasLeft) 693 ∧
      out.machine.memory.size = 832 ∧ lockWord out.world ctx = 0 :=
  modifyLiquidities_successfulRunKeepsAt (Qu := fun _ => Qu) request lock ordinary depth initial gas
    width executeUnlock

/-- `modifyLiquidities_successfulRunKeeps` without the calls. -/
theorem modifyLiquidities_successfulRun {ctx : CallContext} {s : Frame.State} {W : World}
    {G : Nat} {deadline : U256} {unlockPost : Frame.State → Prop}
    (request : GasToCall.Req ctx deadline) (lock : LockClear W ctx)
    (ordinary : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none)
    (depth : ctx.depthLeft ≠ 0)
    (initial : Sh W s [] Memory.empty G 0) (gas : 48610 ≤ G) (width : G < 2 ^ 256)
    (executeUnlock : ∀ atCall acc,
      Nonempty (Frame.Run.Prefix ⟨0, ctx, s⟩ atCall) →
      let child := unlockChild ctx W atCall.state G deadline acc
      step atCall = .ok (.spawn child ⟨.call 0x80 0, false⟩ 0x21bb) →
      child.checkpoint.world = lockedWorld W ctx →
      except64th (G - 4258) ≤ child.message.gas →
      child.message.gas < 2 ^ 256 →
      ∃ running unlockOut, enter child = .run running ∧
        Nonempty (Frame.Run running (.exit (.ok (.finished modifyLiquiditiesUnlockReply unlockOut)))) ∧
        unlockPost unlockOut) :
    ∃ acc unlockOut out, acc ≤ 2600 ∧
      Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out)))) ∧
      unlockPost unlockOut ∧
      Sh (tstoreWorld unlockOut.world ctx.recipient lockKey 0) out
        [deadline, deadline, 0x240, 0x64, selML]
        (modifyLiquiditiesReplyMemory (mem5 ctx.calldata))
        ((G - 1658 - acc) / 64 + unlockOut.machine.gasLeft) 693 ∧
      out.machine.memory.size = 832 ∧ lockWord out.world ctx = 0 := by
  obtain ⟨acc, unlockOut, out, bounded, keeps, rest⟩ :=
    modifyLiquidities_successfulRunKeeps (Qu := fun _ => True) request lock ordinary depth initial
      gas width (fun atCall acc pre spawn world floor wide => by
        obtain ⟨running, unlockOut, entered, ⟨run⟩, post⟩ :=
          executeUnlock atCall acc pre spawn world floor wide
        exact ⟨running, unlockOut, entered, ⟨run, trivial⟩, post⟩)
  exact ⟨acc, unlockOut, out, bounded, keeps.nonempty, rest⟩


private theorem modifyCalldata_size (v : Vals) : (modifyCalldata v).length = 0x164 := by
  simp only [modifyCalldata, List.length_append, List.length_cons, List.length_nil,
    U256.length_toBytes]

private theorem modifyCalldata_selector (v : Vals) :
    Blanc.Chain.calldataSelector (modifyCalldata v) = 0x5a6bcfda := by
  unfold Blanc.Chain.calldataSelector
  have first : ((modifyCalldata v ++ List.replicate 4 (0 : UInt8)).take 4) =
      [0x5a, 0x6b, 0xcf, 0xda] := by
    simp only [modifyCalldata, List.append_assoc,
      List.take_append_of_le_length (by decide : 4 ≤ ([0x5a, 0x6b, 0xcf, 0xda] : Bytes).length)]; rfl
  rw [first]; decide +kernel

/-- Decode the delta, hook-data offset and hook-data length from the actual packet. -/
private theorem modifyCalldata_words (v : Vals) :
    Bytes.toU256 ((modifyCalldata v).sliceD 0x124 32 0) = 0x140 ∧
    Bytes.toU256 ((modifyCalldata v).sliceD 0x144 32 0) = 0 ∧
    Bytes.toU256 ((modifyCalldata v).sliceD 0xe4 32 0) = 0 - v.x := by
  let head : Bytes := [0x5a, 0x6b, 0xcf, 0xda] ++
    (U256.and (U256.and v.k0 0xffffffffffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffffffffffff).toBytes ++
    (U256.and (U256.and v.k1 0xffffffffffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffffffffffff).toBytes ++
    (U256.and (U256.and (v.k1 >>> U256.toNat 0xa0) 0xffffff) 0xffffff).toBytes ++
    (U256.signextend 0x2 (U256.signextend 0x2 (U256.signextend 0x2 (v.k1 >>> U256.toNat 0xb8)))).toBytes ++
    (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.k2)) 0xffffffffffffffffffffffffffffffffffffffff).toBytes ++
    (U256.signextend 0x2 (U256.signextend 0x2 (v.info >>> U256.toNat 0x8))).toBytes ++
    (U256.signextend 0x2 (U256.signextend 0x2 (v.info >>> U256.toNat 0x20))).toBytes
  let offPrefix := head ++ (0 - v.x).toBytes ++ v.t.toBytes
  let lenPrefix := offPrefix ++ (0x140 : U256).toBytes
  have packet : modifyCalldata v =
      head ++ ((0 - v.x).toBytes ++ v.t.toBytes ++ (0x140 : U256).toBytes ++ (0 : U256).toBytes) := by
    simp only [modifyCalldata, head, List.append_assoc]
  have deltaIndex : head.length = 0xe4 := by
    simp only [head, List.length_append, List.length_cons, List.length_nil,
      U256.length_toBytes]
  have offIndex : offPrefix.length = 0x124 := by
    simp only [offPrefix, List.length_append, deltaIndex, U256.length_toBytes]
  have lenIndex : lenPrefix.length = 0x144 := by
    simp only [lenPrefix, List.length_append, offIndex, U256.length_toBytes]
  have offsetPacket : modifyCalldata v = offPrefix ++ ((0x140 : U256).toBytes ++ (0 : U256).toBytes) := by
    simpa only [offPrefix, List.append_assoc] using packet
  have lengthPacket : modifyCalldata v = lenPrefix ++ ((0 : U256).toBytes ++ []) := by
    simpa only [lenPrefix, offPrefix, List.append_nil, List.append_assoc] using packet
  refine ⟨?_, ?_, ?_⟩
  · rw [offsetPacket, List.sliceD, List.drop_left' offIndex,
      List.takeD_left' (U256.length_toBytes (0x140 : U256)), U256.toU256_toBytes]
  · rw [lengthPacket, List.sliceD, List.drop_left' lenIndex,
      List.takeD_left' (U256.length_toBytes (0 : U256)), U256.toU256_toBytes]
  · rw [packet, List.sliceD, List.drop_left' deltaIndex]
    let suffix := v.t.toBytes ++ (0x140 : U256).toBytes ++ (0 : U256).toBytes
    have taken : List.takeD 32 ((0 - v.x).toBytes ++ suffix) 0 = (0 - v.x).toBytes :=
      List.takeD_left' (l₁ := (0 - v.x).toBytes) (l₂ := suffix) (U256.length_toBytes (0 - v.x))
    have decoded := (congrArg Bytes.toU256 taken).trans (U256.toU256_toBytes (0 - v.x))
    simpa only [suffix, List.append_assoc] using decoded

/-- The actual PositionManager child enters PoolManager with the deployed
`modifyLiquidity` request and an empty hook-data argument. -/
theorem modifyChild_req {ctx : CallContext} {W : World} {s : Frame.State}
    {v : Vals} {L acc : Nat} (R : Req ctx v)
    (installed : (W.state.get GasToCall.managerWord.toAddress).code = PoolManager.code)
    (notStatic : ctx.isStatic = false) :
    PoolManager.GasModify.Req (modifyChild ctx W s v L acc).message.context := by
  obtain ⟨hookOff, hookLen, _⟩ := modifyCalldata_words v
  have sel : Bytes.toU256 ((modifyCalldata v).sliceD 0 32 0) >>> (224 : Nat) = 0x5a6bcfda :=
    PoolManager.calldataWord_shr_of_selector (modifyCalldata_selector v) (by decide +kernel)
  refine ⟨installed, R.fork, modifyCalldata_size v, sel, hookOff, hookLen, rfl, ?_, ?_⟩
  · change (false || ctx.isStatic) = false
    simp only [Bool.false_or, notStatic]
  · change GasToCall.managerWord.toAddress.toU256 = 0x4444c5dc75cb358380d2e3de08a90
    decide +kernel

/-- The signed liquidity-delta argument of the actual child is the word `0 - v.x`. -/
theorem modifyChild_deltaWord {ctx : CallContext} {W : World} {s : Frame.State}
    {v : Vals} {L acc : Nat} :
    PoolManager.GasModify.cw (modifyChild ctx W s v L acc).message.context 0xe4 = 0 - v.x := by
  change Bytes.toU256 ((modifyCalldata v).sliceD 0xe4 32 0) = 0 - v.x
  exact (modifyCalldata_words v).2.2

end Blanc.Lift.UniswapV4.PositionManager.GasCallback
