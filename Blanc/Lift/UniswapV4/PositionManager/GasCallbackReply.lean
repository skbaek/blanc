import Blanc.Lift.UniswapV4.PositionManager.GasCallback
import Jaune.MessageCall.ResumeFacts

/-! The deployed PositionManager's successful modification reply and continuation dispatch. -/

namespace Blanc.Lift.UniswapV4.PositionManager.GasCallback

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie)

/-- One caller instruction that only changes the stack and gas preserves the actual reply. -/
private theorem replyWordStep {ctx : CallContext} {s : Frame.State} {W : World}
    {before post : List U256} {m : Memory} {G used cost spent pc nextPc : Nat}
    {output : Bytes} {P : Frame.Running → Prop}
    (h : Sh W s before m G used) (reply : s.machine.returnData = output)
    (advance : step ⟨pc, ctx, s⟩ = .ok (.next nextPc (wordPost s post cost)))
    (gas : spent ≤ G) (spentEq : used + cost = spent)
    (next : ∀ after, Sh W after post m G spent → after.machine.returnData = output →
      Reach ⟨nextPc, ctx, after⟩ P) : Reach ⟨pc, ctx, s⟩ P :=
  Reach.next advance (next _ ⟨rfl, h.memory, by
    change s.machine.gasLeft - cost = G - spent
    rw [h.gas, Nat.sub_sub, spentEq], gas, h.world⟩ reply)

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
  refine step5.jumpdest hc (pc := 0x6ae) (jumpAt_trie (by decide +kernel)) (by omega) 21 rfl fun _ next => ?_
  have step6 : Sh W _ (0x240 :: 0x40 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 21 := next
  refine step6.swap hc (pc := 0x6af) 0 rfl (nextAt_trie (by decide +kernel)) (by omega) 24 rfl fun _ next => ?_
  have step7 : Sh W _ (0x40 :: 0x240 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 24 := next
  refine step7.push hc (pc := 0x6b0) [0x1f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x1f 27 rfl rfl fun _ next => ?_
  have step8 : Sh W _ (0x1f :: 0x40 :: 0x240 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 27 := next
  refine step8.push hc (pc := 0x6b2) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega) 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 30 rfl rfl fun _ next => ?_
  have step9 : Sh W _ (0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 :: 0x1f :: 0x40 :: 0x240 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 30 := next
  refine step9.swap hc (pc := 0x6d3) 1 rfl (nextAt_trie (by decide +kernel)) (by omega) 33 rfl fun _ next => ?_
  have step10 : Sh W _ (0x40 :: 0x1f :: 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 :: 0x240 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 33 := next
  refine step10.binary hc (pc := 0x6d4) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 36 rfl fun _ next => ?_
  have step11 : Sh W _ (0x5f :: 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 :: 0x240 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 36 := next
  refine step11.binary hc (pc := 0x6d5) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 39 rfl fun _ next => ?_
  have step12 : Sh W _ (0x40 :: 0x240 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 39 := next
  refine step12.dup hc (pc := 0x6d6) 1 rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 42 rfl fun _ next => ?_
  have step13 : Sh W _ (0x240 :: 0x40 :: 0x240 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 42 := next
  refine step13.binary hc (pc := 0x6d7) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 45 rfl fun _ next => ?_
  have step14 : Sh W _ (0x280 :: 0x240 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 45 := next
  refine step14.swap hc (pc := 0x6d8) 0 rfl (nextAt_trie (by decide +kernel)) (by omega) 48 rfl fun _ next => ?_
  have step15 : Sh W _ (0x240 :: 0x280 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 48 := next
  refine step15.dup hc (pc := 0x6d9) 1 rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 51 rfl fun _ next => ?_
  have step16 : Sh W _ (0x280 :: 0x240 :: 0x280 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 51 := next
  refine step16.binary hc (pc := 0x6da) (op := .lt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 54 rfl fun _ next => ?_
  have step17 : Sh W _ (0x0 :: 0x280 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 54 := next
  refine step17.push hc (pc := 0x6db) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega) 0xffffffffffffffff 57 rfl rfl fun _ next => ?_
  have step18 : Sh W _ (0xffffffffffffffff :: 0x0 :: 0x280 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 57 := next
  refine step18.dup hc (pc := 0x6e4) 2 rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 60 rfl fun _ next => ?_
  have step19 : Sh W _ (0x280 :: 0xffffffffffffffff :: 0x0 :: 0x280 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 60 := next
  refine step19.binary hc (pc := 0x6e5) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 63 rfl fun _ next => ?_
  have step20 : Sh W _ (0x0 :: 0x0 :: 0x280 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 63 := next
  refine step20.binary hc (pc := 0x6e6) (op := .or) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 66 rfl fun _ next => ?_
  have step21 : Sh W _ (0x0 :: 0x280 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 66 := next
  refine step21.push hc (pc := 0x6e7) [0x06, 0xa9] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x6a9 69 rfl rfl fun _ next => ?_
  have step22 : Sh W _ (0x6a9 :: 0x0 :: 0x280 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 69 := next
  refine step22.jumpi_fall hc (pc := 0x6ea) (jumpAt_trie (by decide +kernel)) (by omega) 79 rfl fun _ next => ?_
  have step23 : Sh W _ (0x280 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 79 := next
  refine step23.push hc (pc := 0x6eb) [0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x40 82 rfl rfl fun _ next => ?_
  have step24 : Sh W _ (0x40 :: 0x280 :: 0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) m G 82 := next
  refine step24.mstore hc (pc := 0x6ed) (nextAt_trie (by decide +kernel))
    (k := 3) (by rw [memorySize]; decide) (by omega) 85 rfl fun _ next => ?_
  have step25 : Sh W _ (0x4393 :: 0x40 :: 0x240 :: 0x57d6 :: S) allocated G 85 := next
  refine step25.jump hc (pc := 0x6ee) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega) 0x4393 93 rfl rfl fun _ next => ?_
  have step26 : Sh W _ (0x40 :: 0x240 :: 0x57d6 :: S) allocated G 93 := next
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
  · rw [if_neg flag] at gas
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
  · rw [if_pos flag] at gas
    exact gas
  · rw [if_neg flag] at gas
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
  refine (modifyChild_reply64_dispatch R memorySize reply returned (by rw [if_pos flag]; omega)).trans ?_
  rintro ⟨_, _, _⟩ ⟨rfl, zero | nonzero⟩
  · rcases zero with ⟨_, rfl, ready⟩
    exact modifyReply_subtractPacked (S := (callRest v).drop 6)
      R.code (forks_opcodes _ R.fork).2 ready upperFits lowerFits gas (by change 22 < 1024; decide)
  · exact (nonzero.1 flag).elim

end Blanc.Lift.UniswapV4.PositionManager.GasCallback
