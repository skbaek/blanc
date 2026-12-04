import Blanc.Lift.UniswapV4.PositionManager.GasCallbackReply

/-! The deployed subscriber notification's account check and call. -/

namespace Blanc.Lift.UniswapV4.PositionManager.GasCallback

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie)

/-- A deployed code-size read of an already warm account charges 100 gas. -/
theorem positionCodeSizeWarmStep {ctx : CallContext} {s : Frame.State} {pc : Nat}
    {callee : U256} {S : List U256}
    (decoded : NextOp.At ctx.code pc (.plain .extcodesize))
    (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (stack : s.machine.stack = callee :: S) (room : S.length < 1024)
    (gas : 100 ≤ s.machine.gasLeft) (warm : callee.toAddress ∈ s.accessedAddresses) :
    step ⟨pc, ctx, s⟩ = .ok (.next (pc + 1)
      ((wordPost s ((s.world.state.get callee.toAddress).code.size.toU256 :: S) 100).recordAccountRead
        ctx.block.rules callee.toAddress)) := by
  have schedule : ctx.block.rules.gas = pragueGasSchedule := (forks_gas _ fork).1
  have access : ctx.block.rules.access = .eip2929 := (forks_access _ fork).2
  have warmGas : Gas.warmStorageReadCost ≤ s.machine.gasLeft := gas
  rw [step_of_next (r := ⟨pc, ctx, s⟩) decoded]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    ReadRow.step, ReadTarget.pop, Machine.popToAddress, ReadPrice.quote, ReadResult.finish,
    ReadTarget.readKey, Frame.State.liftRead, Frame.State.readView, NextOp.size, access,
    warm, schedule, Machine.pop, stack, Frame.State.withMachine, Machine.chargeGas,
    safeSub, Machine.push, room, Step.ofHalt, Bool.not_true, Bool.false_eq_true,
    pragueGasSchedule, Nat.add_zero, warmGas, ↓reduceIte]
  rfl

/-- Read the subscriber's code-size word at the notification's deployed account check. -/
private theorem notifyCodeSizeStep {ctx : CallContext} {s : Frame.State}
    {callee : U256} {S : List U256}
    (hc : ctx.code = code) (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (stack : s.machine.stack = callee :: S) (room : S.length < 1024)
    (gas : 2600 ≤ s.machine.gasLeft) :
    ∃ t charge, (charge = 100 ∨ charge = 2600) ∧
      step ⟨0x334d, ctx, s⟩ = .ok (.next 0x334e t) ∧
      t.machine.stack = (s.world.state.get callee.toAddress).code.size.toU256 :: S ∧
      t.machine.memory = s.machine.memory ∧
      t.machine.gasLeft = s.machine.gasLeft - charge ∧ t.world = s.world := by
  have schedule : ctx.block.rules.gas = pragueGasSchedule := (forks_gas _ fork).1
  have access : ctx.block.rules.access = .eip2929 := (forks_access _ fork).2
  have decoded : NextOp.At ctx.code 0x334d (.plain .extcodesize) :=
    dec_plain hc (nextAt_trie (by decide +kernel))
  let stk := (s.world.state.get callee.toAddress).code.size.toU256 :: S
  by_cases warm : callee.toAddress ∈ s.accessedAddresses
  · let t := (wordPost s stk 100).recordAccountRead ctx.block.rules callee.toAddress
    exact ⟨t, 100, .inl rfl, positionCodeSizeWarmStep decoded fork stack room (by omega) warm,
      rfl, rfl, rfl, rfl⟩
  · let t := Frame.State.recordAccountRead ctx.block.rules callee.toAddress
      ((wordPost s stk 2600).addAccessedAddress callee.toAddress)
    refine ⟨t, 2600, .inr rfl, ?_, rfl, rfl, rfl, rfl⟩
    rw [step_of_next (r := ⟨0x334d, ctx, s⟩) decoded]
    simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
      ReadRow.step, ReadTarget.pop, Machine.popToAddress, ReadPrice.quote, ReadResult.finish,
      ReadTarget.readKey, Frame.State.liftRead, Frame.State.readView, NextOp.size, access,
      warm, schedule, Machine.pop, stack, Frame.State.withMachine, Machine.chargeGas,
      safeSub, Machine.push, room, Step.ofHalt, Bool.not_true, Bool.false_eq_true,
      pragueGasSchedule, Nat.add_zero, gas, ↓reduceIte]
    rfl

private theorem notifyCodeSize {ctx : CallContext} {s : Frame.State} {W : World}
    {callee : U256} {S : List U256} {m : Memory} {G c spent : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (h : Sh W s (callee :: S) m G c) (gas : c + 2600 ≤ G)
    (room : S.length < 1024) (cost : c + 2600 = spent)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 2500 →
      Sh W t ((W.state.get callee.toAddress).code.size.toU256 :: S) m G' spent →
      Reach ⟨0x334e, ctx, t⟩ P) : Reach ⟨0x334d, ctx, s⟩ P := by
  have enough : 2600 ≤ s.machine.gasLeft := by rw [h.gas]; omega
  obtain ⟨t, charge, price, next, stk, mem, left, world⟩ :=
    notifyCodeSizeStep hc fork h.stack room enough
  have bounds : 100 ≤ charge ∧ charge ≤ 2600 := by rcases price with rfl | rfl <;> omega
  refine Reach.next next (k t (G + (2600 - charge)) (by omega) (by omega) ⟨?_, ?_, ?_, by omega, ?_⟩)
  · rw [stk, h.world]
  · exact mem.trans h.memory
  · rw [left, h.gas]; omega
  · exact world.trans h.world

/-- With a nonzero code-size word, the notification reaches its deployed
`CALL` with all available gas, zero value, and the 100-byte input window.
The only variable charge in this prefix is the account code read. -/
theorem subscriber_callOperands {ctx : CallContext} {s : Frame.State} {W : World}
    {callee : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (h : Sh W s (callee :: 0x280 :: 0x5a6a :: callee :: S) m G c)
    (present : (W.state.get callee.toAddress).code.size.toU256 ≠ 0)
    (size : m.size = 992) (lengthWord : m.wordAt 0x280 = 100)
    (gas : c + 2657 ≤ G) (room : S.length + 10 < 1024) :
    Reach ⟨0x334b, ctx, s⟩ fun r => r.pc = 0x3361 ∧ r.context = ctx ∧
      ∃ G', G ≤ G' ∧ G' ≤ G + 2500 ∧
        Sh W r.state ((G' - (c + 2657)).toU256 :: callee :: 0 :: 0x2a0 :: 100 ::
          0 :: 0 :: 0x5a6a :: callee :: S) m G' (c + 2657) := by
  have push0 := (forks_opcodes _ fork).1
  refine h.jumpdest hc (pc := 0x334b) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ h1 => ?_
  refine h1.dup hc (pc := 0x334c) 0 (v := callee) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 4) (by omega) fun _ h4 => ?_
  refine notifyCodeSize (spent := c + 2604) hc fork h4 (by omega)
    (by simp only [List.length_cons]; omega) (by omega) fun _ G' lower upper h2604 => ?_
  refine h2604.un hc (pc := 0x334e) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0 (by rw [U256.eqCheck, ite_eq_right present]) (c + 2607) (by omega) fun _ h2607 => ?_
  refine h2607.push hc (pc := 0x334f) [0x33, 0x64] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x3364 (c + 2610) rfl (by omega) fun _ h2610 => ?_
  refine h2610.jumpi_fall hc (pc := 0x3352) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 2620) (by omega) fun _ h2620 => ?_
  refine h2620.dup hc (pc := 0x3353) 1 (v := 0x280) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 2623) (by omega) fun _ h2623 => ?_
  refine h2623.push0 hc (pc := 0x3354) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 2625) (by omega) fun _ h2625 => ?_
  refine h2625.swap hc (pc := 0x3355) 2 (S' := 0x280 :: 0x280 :: callee :: 0 :: 0x5a6a :: callee :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 2628) (by omega) fun _ h2628 => ?_
  refine h2628.swap hc (pc := 0x3356) 1 (S' := callee :: 0x280 :: 0x280 :: 0 :: 0x5a6a :: callee :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 2631) (by omega) fun _ h2631 => ?_
  refine h2631.dup hc (pc := 0x3357) 3 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 2634) (by omega) fun _ h2634 => ?_
  refine h2634.push hc (pc := 0x3358) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x20 (c + 2637) rfl (by omega) fun _ h2637 => ?_
  refine h2637.dup hc (pc := 0x335a) 1 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 2640) (by omega) fun _ h2640 => ?_
  refine h2640.swap hc (pc := 0x335b) 4 (S' := 0x280 :: 0x20 :: 0 :: callee :: 0x280 :: 0 :: 0 :: 0x5a6a :: callee :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 2643) (by omega) fun _ h2643 => ?_
  refine h2643.mload hc (pc := 0x335c) (nextAt_trie (by decide +kernel))
    (by rw [size]; decide) (by omega) (by simp only [List.length_cons]; omega)
    100 lengthWord (c + 2646) (by omega) fun _ h2646 => ?_
  refine h2646.swap hc (pc := 0x335d) 3 (S' := 0x280 :: 0x20 :: 0 :: callee :: 100 :: 0 :: 0 :: 0x5a6a :: callee :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 2649) (by omega) fun _ h2649 => ?_
  refine h2649.bin hc (pc := 0x335e) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0x2a0 rfl (c + 2652) (by omega) fun _ h2652 => ?_
  refine h2652.swap hc (pc := 0x335f) 1 (S' := callee :: 0 :: 0x2a0 :: 100 :: 0 :: 0 :: 0x5a6a :: callee :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 2655) (by omega) fun _ h2655 => ?_
  refine h2655.gasop hc (pc := 0x3360) (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 2657) (by omega) fun _ ready => ?_
  exact Reach.here ⟨rfl, rfl, G', lower, upper, ready⟩

/-- The zero-value call at `0x3361` opens this subscriber frame and resumes
at `0x3362` with a zero-sized output window. -/
def subscriberChild (ctx : CallContext) (W : World) (s : Frame.State) (callee : U256)
    (tail : List U256) (input : Bytes) (available charge : Nat) : Frame :=
  ⟨callMessage ctx (except64th (available - charge)) 0 ctx.recipient callee.toAddress
    callee.toAddress true false input (W.state.get callee.toAddress).code false,
    callCheckpoint s callee.toAddress (0x5a6a :: callee :: tail)
      (except64th (available - charge) + charge) [(0x2a0, 100), (0, 0)]⟩

/-- From the deployed code check, a present nondelegated subscriber receives
the prepared bytes in a zero-value child with the exact EIP-150 grant. The
account read and call are budgeted at the cold price. -/
theorem subscriber_call {ctx : CallContext} {s : Frame.State} {W : World}
    {callee : U256} {S : List U256} {m : Memory} {input : Bytes} {G c : Nat}
    (hc : ctx.code = code) (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (h : Sh W s (callee :: 0x280 :: 0x5a6a :: callee :: S) m G c)
    (present : (W.state.get callee.toAddress).code.size.toU256 ≠ 0)
    (ordinary : getDelegatedCodeAddress (W.state.get callee.toAddress).code = none)
    (depth : ctx.depthLeft ≠ 0)
    (size : m.size = 992) (lengthWord : m.wordAt 0x280 = 100)
    (payload : (m.read 0x2a0 100).1 = input)
    (gas : c + 5257 ≤ G) (width : G + 2500 < 2 ^ 256) (room : S.length + 10 < 1024) :
    Reach ⟨0x334b, ctx, s⟩ fun r => r.pc = 0x3361 ∧ r.context = ctx ∧ r.state.world = W ∧
      r.state.machine.memory = m ∧
      ∃ available charge, G - (c + 2657) ≤ available ∧ available ≤ G + 2500 - (c + 2657) ∧
        charge ≤ 2600 ∧ r.state.machine.gasLeft = available ∧
        step r = .ok (.spawn (subscriberChild ctx W r.state callee S input available charge)
          ⟨.call 0 0, false⟩ 0x3362) := by
  refine (subscriber_callOperands hc fork h present size lengthWord (by omega) room).mono ?_
  rintro ⟨pc, context, state⟩ ⟨hpc, hctx, G', lower, upper, ready⟩
  change pc = 0x3361 at hpc
  change context = ctx at hctx
  subst pc
  subst context
  obtain ⟨charge, bounded, spawn⟩ := Sh.call_step (pc := 0x3361) ready hc
    (nextAt_trie (by decide +kernel)) fork ordinary depth (by rw [size]; decide)
    (by omega) (by omega)
  change Array.sliceD m.data (0x2a0 : U256).toNat (100 : U256).toNat 0 = input at payload
  rw [payload] at spawn
  exact ⟨rfl, rfl, ready.world, ready.memory, G' - (c + 2657), charge, by omega, by omega, bounded,
    ready.gas, spawn⟩

/-- A successful subscriber result follows the deployed success branch and
returns to the packed-difference continuation at `0x4a73`. -/
theorem subscriber_successReturn {ctx : CallContext} {s : Frame.State} {W : World}
    {callee : U256} {S : List U256} {m : Memory} {G : Nat}
    (hc : ctx.code = code)
    (h : Sh W s (1 :: 0x5a6a :: callee :: 0x2b5 :: 0x4a73 :: S) m G 0)
    (gas : 47 ≤ G) (room : S.length + 6 < 1024) :
    Reach ⟨0x3362, ctx, s⟩ fun r => r.pc = 0x4a73 ∧ r.context = ctx ∧ Sh W r.state S m G 47 := by
  refine h.swap hc (pc := 0x3362) 0 (S' := 0x5a6a :: 1 :: callee :: 0x2b5 :: 0x4a73 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) 3 rfl fun _ h3 => ?_
  refine h3.jump hc (pc := 0x3363) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x5a6a 11 rfl rfl fun _ h11 => ?_
  refine h11.jumpdest hc (pc := 0x5a6a) (jumpAt_trie (by decide +kernel))
    (by omega) 12 rfl fun _ h12 => ?_
  refine h12.un hc (pc := 0x5a6b) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0 rfl 15 rfl fun _ h15 => ?_
  refine h15.push hc (pc := 0x5a6c) [0x5a, 0x72] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x5a72 18 rfl rfl fun _ h18 => ?_
  refine h18.jumpi_fall hc (pc := 0x5a6f) (jumpAt_trie (by decide +kernel))
    (by omega) 28 rfl fun _ h28 => ?_
  refine h28.pop hc (pc := 0x5a70) (nextAt_trie (by decide +kernel))
    (by omega) 30 rfl fun _ h30 => ?_
  refine h30.jump hc (pc := 0x5a71) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x2b5 38 rfl rfl fun _ h38 => ?_
  refine h38.jumpdest hc (pc := 0x2b5) (jumpAt_trie (by decide +kernel))
    (by omega) 39 rfl fun _ h39 => ?_
  refine h39.jump hc (pc := 0x2b6) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x4a73 47 rfl rfl fun _ h47 => ?_
  exact Reach.here ⟨rfl, rfl, h47⟩

/-- A successful result from the concrete notification child resumes the
deployed caller with the child's world and leaves the caller memory intact.
The caller reaches `0x4a73` in 47 gas after resumption. -/
theorem subscriberChild_afterSuccess {ctx : CallContext} {s resumed : Frame.State}
    {before after : World} {callee : U256} {S : List U256}
    {input output : Bytes} {available charge childGas : Nat}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (hc : ctx.code = code) (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (returned : resumeCaller ctx.block.rules
      (subscriberChild ctx before s callee (0x2b5 :: 0x4a73 :: S) input available charge)
      ⟨.call 0 0, false⟩ (.ok (.success output childGas meter after sub trail)) = .ok resumed)
    (gas : let child := subscriberChild ctx before s callee (0x2b5 :: 0x4a73 :: S) input available charge
      47 ≤ child.checkpoint.gasLeft + childGas)
    (room : S.length + 6 < 1024) :
    let saved := (subscriberChild ctx before s callee (0x2b5 :: 0x4a73 :: S) input available charge).checkpoint
    Reach ⟨0x3362, ctx, resumed⟩ fun r => r.pc = 0x4a73 ∧ r.context = ctx ∧
      Sh after r.state S saved.memory (saved.gasLeft + childGas) 47 := by
  dsimp only
  let child := subscriberChild ctx before s callee (0x2b5 :: 0x4a73 :: S) input available charge
  let pending : Pending := ⟨.call 0 0, false⟩
  let result : Frame.Result := .success output childGas meter after sub trail
  let saved := child.checkpoint
  let resumedState' := resumedState ctx.block.rules pending saved result
  have noStateGas : ctx.block.rules.stateGas = none := (forks_gas _ fork).2
  have fits : saved.machine.stack.length < 1024 := by
    change (0x5a6a :: callee :: 0x2b5 :: 0x4a73 :: S).length < 1024
    simp only [List.length_cons]
    omega
  have resumedOK := resume_success ctx.block.rules pending saved output childGas meter after sub trail
    fits (by rw [noStateGas]; intro impossible; cases impossible)
  have checked : resumeCaller ctx.block.rules child pending (.ok result) = .ok resumedState' := by
    simp only [resumeCaller, show resume ctx.block.rules pending child.checkpoint result = _ from resumedOK]
    rfl
  have same : resumed = resumedState' := Except.ok.inj (returned.symm.trans checked)
  subst resumed
  have h : Sh after resumedState' (1 :: 0x5a6a :: callee :: 0x2b5 :: 0x4a73 :: S)
      saved.memory (saved.gasLeft + childGas) 0 := by
    dsimp only [resumedState', resumedState, returnedMachine, absorbMeters]
    rw [noStateGas]
    exact ⟨rfl, rfl, (Nat.sub_zero _).symm, Nat.zero_le _, rfl⟩
  exact subscriber_successReturn hc h gas room

private theorem subscriberPrepared_size {m : Memory} (size : m.size = 992)
    (token delta second : U256) :
    ((subscriberCallMemory (subscriberScratch m token) token delta second).write 0x40
      (0x320 : U256).toBytes).size = 992 := by
  unfold subscriberCallMemory subscriberScratch
  dsimp only
  refine (size_mstore (n := 992) ?_ (by decide) 0x40 _).trans (by decide)
  refine (size_mstore (n := 992) ?_ (by decide) 0x280 _).trans (by decide)
  refine (size_mstore (n := 992) ?_ (by decide) 0x2e4 _).trans (by decide)
  refine (size_mstore (n := 992) ?_ (by decide) 0x2c4 _).trans (by decide)
  refine (size_mstore (n := 992) ?_ (by decide) 0x2a4 _).trans (by decide)
  refine (size_mstore (n := 992) ?_ (by decide) 0x2a0 _).trans (by decide)
  refine (size_mstore (n := 992) ?_ (by decide) 0x20 _).trans (by decide)
  exact (size_mstore size (by decide) 0 token).trans (by decide)

/-- The actual successful modification reply with the subscriber flag set
leads to the deployed subscriber child. The grant uses the caller's actual
available gas and actual account-access charge. -/
theorem modifyChild_reply64_notifyCall {ctx : CallContext} {s returnedState : Frame.State}
    {beforeWorld afterWorld : World} {v : Vals} {L acc childGas : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (R : Req ctx v) (memorySize : s.memory.size = 992) (reply : output.length = 64)
    (returned : resumeCaller ctx.block.rules (modifyChild ctx beforeWorld s v L acc)
      ⟨.call 0x240 64, false⟩ (.ok (.success output childGas meter afterWorld sub trail)) =
        .ok returnedState)
    (flag : U256.and 0xff v.info ≠ 0)
    (present : (afterWorld.state.get (subscriberWord afterWorld ctx v.t).toAddress).code.size.toU256 ≠ 0)
    (ordinary : getDelegatedCodeAddress
      (afterWorld.state.get (subscriberWord afterWorld ctx v.t).toAddress).code = none)
    (depth : ctx.depthLeft ≠ 0)
    (gas : 7962 ≤ (modifyChild ctx beforeWorld s v L acc).checkpoint.gasLeft + childGas)
    (width : (modifyChild ctx beforeWorld s v L acc).checkpoint.gasLeft + childGas + 4500 < 2 ^ 256) :
    let G := (modifyChild ctx beforeWorld s v L acc).checkpoint.gasLeft + childGas
    let first := Bytes.toU256 (output.take 32)
    let second := Bytes.toU256 (output.drop 32)
    let callee := subscriberWord afterWorld ctx v.t
    let input := [0xd8, 0x86, 0x5c, 0x27] ++ v.t.toBytes ++ (0x0 - v.x).toBytes ++ second.toBytes
    Reach ⟨0x5792, ctx, returnedState⟩ fun r =>
      r.pc = 0x3361 ∧ r.context = ctx ∧ r.state.world = afterWorld ∧
        r.state.machine.memory.size = 992 ∧ r.state.machine.memory.wordAt 0x40 = 0x320 ∧
        ∃ available charge, G - 5362 ≤ available ∧ available ≤ G + 4500 - 5362 ∧
          charge ≤ 2600 ∧ r.state.machine.gasLeft = available ∧
          step r = .ok (.spawn
            (subscriberChild ctx afterWorld r.state callee (0x2b5 :: 0x4a73 :: second ::
              first :: (callRest v).drop 5) input available charge)
            ⟨.call 0 0, false⟩ 0x3362) := by
  dsimp only
  let G := (modifyChild ctx beforeWorld s v L acc).checkpoint.gasLeft + childGas
  let first := Bytes.toU256 (output.take 32)
  let second := Bytes.toU256 (output.drop 32)
  let callee := subscriberWord afterWorld ctx v.t
  let m := (s.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes
  let prepared := (subscriberCallMemory (subscriberScratch m v.t) v.t (0x0 - v.x) second).write
    0x40 (0x320 : U256).toBytes
  have copiedSize : (s.memory.write 0x240 output).size = 992 :=
    size_write_of_inside memorySize (by decide) 0x240 output (by rw [reply]; decide)
  have mSize : m.size = 992 := (size_mstore copiedSize (by decide) 0x40 0x280).trans (by decide)
  have preparedSize : prepared.size = 992 := subscriberPrepared_size mSize v.t (0x0 - v.x) second
  refine (modifyChild_reply64_notifyCodecheck R memorySize reply returned flag (by omega)).trans ?_
  rintro ⟨pc, context, state⟩ ⟨hpc, hctx, payload, len, _, G', lower, upper, ready⟩
  change pc = 0x334b at hpc
  change context = ctx at hctx
  subst pc
  subst context
  have bytes := (congrArg (fun m : Memory => (m.read 0x2a0 100).1) ready.memory).symm.trans payload
  have lengthWord := (congrArg (fun m : Memory => m.wordAt 0x280) ready.memory).symm.trans len
  refine (subscriber_call (callee := callee) (S := 0x2b5 :: 0x4a73 :: second :: first ::
    (callRest v).drop 5) (m := prepared) R.code R.fork ready present ordinary depth
    preparedSize lengthWord bytes (by omega) (by omega) (by change 28 < 1024; decide)).mono ?_
  rintro r ⟨callPC, callContext, world, memory, available, charge, low, high, charged, left, spawn⟩
  change G ≤ G' at lower
  change G' ≤ G + 2000 at upper
  change G' - 5362 ≤ available at low
  change available ≤ G' + 2500 - 5362 at high
  have budgetLow : G - 5362 ≤ available := (Nat.sub_le_sub_right lower 5362).trans low
  have ceiling : G' + 2500 ≤ G + 4500 := by
    simpa only [Nat.add_assoc] using Nat.add_le_add_right upper 2500
  have budgetHigh : available ≤ G + 4500 - 5362 := high.trans (Nat.sub_le_sub_right ceiling 5362)
  have paid : r.state.machine.memory.size = 992 :=
    (congrArg Memory.size memory).trans preparedSize
  have free : r.state.machine.memory.wordAt 0x40 = 0x320 :=
    (congrArg (fun mem : Memory => mem.wordAt 0x40) memory).trans (wordAt_mstore _ _ _)
  exact ⟨callPC, callContext, world, paid, free, available, charge, budgetLow, budgetHigh, charged, left, spawn⟩

/-- The deployed code check reverts with its four-byte error selector when
the subscriber's code-size word is zero. Account access is priced cold in
the 2634-gas bound. -/
theorem subscriber_emptyCode {ctx : CallContext} {s : Frame.State} {W : World}
    {callee : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (h : Sh W s (callee :: 0x280 :: 0x5a6a :: callee :: S) m G c)
    (empty : (W.state.get callee.toAddress).code.size.toU256 = 0)
    (size : m.size = 992) (gas : c + 2634 ≤ G) (room : S.length + 7 < 1024) :
    Reach ⟨0x334b, ctx, s⟩ fun r => r.pc = 0x338b ∧ r.context = ctx ∧
      ∃ failed G', G ≤ G' ∧ G' ≤ G + 2500 ∧
        step r = .ok (.exit (.reverted [0x7c, 0x40, 0x2b, 0x21] failed)) ∧
        failed.world = W ∧ failed.machine.gasLeft = G' - (c + 2634) := by
  have push0 := (forks_opcodes _ fork).1
  let errorWord : U256 := 0x7c402b2100000000000000000000000000000000000000000000000000000000
  let written := m.write 0 errorWord.toBytes
  have writtenSize : written.size = 992 :=
    (size_mstore size (by decide) 0 errorWord).trans (by decide)
  have payload : (written.read 0 4).1 = [0x7c, 0x40, 0x2b, 0x21] :=
    (read_prefix_of_wordAt written 0 4 errorWord (by decide) (wordAt_mstore m 0 errorWord)).trans
      (by decide +kernel)
  refine h.jumpdest hc (pc := 0x334b) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ h1 => ?_
  refine h1.dup hc (pc := 0x334c) 0 (v := callee) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 4) (by omega) fun _ h4 => ?_
  refine notifyCodeSize (spent := c + 2604) hc fork h4 (by omega)
    (by simp only [List.length_cons]; omega) (by omega) fun _ G' lower upper h2604 => ?_
  refine (h2604.top_eq empty).un hc (pc := 0x334e) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 1 rfl (c + 2607) (by omega) fun _ h2607 => ?_
  refine h2607.push hc (pc := 0x334f) [0x33, 0x64] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x3364 (c + 2610) rfl (by omega) fun _ h2610 => ?_
  refine h2610.jumpi_taken hc (pc := 0x3352) (jumpAt_trie (by decide +kernel))
    (by decide) (by decide +kernel) (by omega) 0x3364 (c + 2620) rfl (by omega) fun _ h2620 => ?_
  refine h2620.jumpdest hc (pc := 0x3364) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 2621) (by omega) fun _ h2621 => ?_
  refine h2621.push hc (pc := 0x3365) [0x7c, 0x40, 0x2b, 0x21,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons]; omega)
    errorWord (c + 2624) (by decide +kernel) (by omega) fun _ h2624 => ?_
  refine h2624.push0 hc (pc := 0x3386) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 2626) (by omega) fun _ h2626 => ?_
  refine h2626.mstore hc (pc := 0x3387) (nextAt_trie (by decide +kernel))
    (k := 3) (by rw [size]; decide) (by omega) (c + 2629) (by omega) fun _ h2629 => ?_
  have stored : Sh W _ (callee :: 0x280 :: 0x5a6a :: callee :: S) written G' (c + 2629) := h2629
  refine stored.push hc (pc := 0x3388) [4] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    4 (c + 2632) rfl (by omega) fun _ h2632 => ?_
  refine h2632.push0 hc (pc := 0x338a) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 2634) (by omega) fun state ready => ?_
  let failed := wordPost state (callee :: 0x280 :: 0x5a6a :: callee :: S) 0
  refine Reach.here ⟨rfl, rfl, failed, G', lower, upper, ?_, ready.world,
    (Nat.sub_zero _).trans ready.gas⟩
  have decoded : HaltOp.At ctx.code 0x338b .revert := by
    rw [HaltOp.At, hc, ← getOpT_eq codeTrie]
    rfl
  have inside : memorySizeAfterAccess state.machine.memory.size 0 4 = state.machine.memory.size := by
    rw [ready.memory, writtenSize]
    decide
  have ext : (state.machine.memory.read 0 4).2 = state.machine.memory :=
    Memory.extend_eq_self inside
  have readBytes : (state.machine.memory.read 0 4).1 = [0x7c, 0x40, 0x2b, 0x21] := by
    rw [ready.memory]
    exact payload
  have noCharge : calculateMemoryGasCost
      (memorySizeAfterAccesses state.machine.memory.size [(0, 4)]) -
      calculateMemoryGasCost state.machine.memory.size = 0 := by
    simp only [memorySizeAfterAccesses, inside, Nat.sub_self]
  have zeroNat : (0 : U256).toNat = 0 := rfl
  have fourNat : (4 : U256).toNat = 4 := rfl
  rw [step_of_halt (r := ⟨0x338b, ctx, state⟩) decoded]
  simp only [HaltOp.step, Frame.Exit.catchHalt, Frame.State.popToNat, Frame.State.liftMachineValue, Frame.State.liftMachine,
    Frame.State.chargeGas, Machine.popToNat, Machine.pop, ready.stack, Frame.State.withMachine,
    Machine.memoryExpansionCost, zeroNat, fourNat, noCharge, Machine.chargeGas, safeSub, Nat.zero_le, Nat.sub_zero,
    bind, Except.bind, pure, Except.pure, Machine.readMemory, readBytes, ext,
    Except.map, wordPost, failed, ↓reduceIte]

/-- When a modification reply requests notification but the selected
subscriber has a zero code-size word, the concrete path reaches the
four-byte revert with a sufficient 5339-gas caller budget. -/
theorem modifyChild_reply64_notifyEmptyCode {ctx : CallContext} {s returnedState : Frame.State}
    {beforeWorld afterWorld : World} {v : Vals} {L acc childGas : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (R : Req ctx v) (memorySize : s.memory.size = 992) (reply : output.length = 64)
    (returned : resumeCaller ctx.block.rules (modifyChild ctx beforeWorld s v L acc)
      ⟨.call 0x240 64, false⟩ (.ok (.success output childGas meter afterWorld sub trail)) =
        .ok returnedState)
    (flag : U256.and 0xff v.info ≠ 0)
    (empty : (afterWorld.state.get (subscriberWord afterWorld ctx v.t).toAddress).code.size.toU256 = 0)
    (gas : 5339 ≤ (modifyChild ctx beforeWorld s v L acc).checkpoint.gasLeft + childGas) :
    let G := (modifyChild ctx beforeWorld s v L acc).checkpoint.gasLeft + childGas
    Reach ⟨0x5792, ctx, returnedState⟩ fun r => r.pc = 0x338b ∧ r.context = ctx ∧
      ∃ failed G', G ≤ G' ∧ G' ≤ G + 4500 ∧
        step r = .ok (.exit (.reverted [0x7c, 0x40, 0x2b, 0x21] failed)) ∧
        failed.world = afterWorld ∧ failed.machine.gasLeft = G' - 5339 := by
  dsimp only
  let first := Bytes.toU256 (output.take 32)
  let second := Bytes.toU256 (output.drop 32)
  let callee := subscriberWord afterWorld ctx v.t
  let m := (s.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes
  let prepared := (subscriberCallMemory (subscriberScratch m v.t) v.t (0x0 - v.x) second).write
    0x40 (0x320 : U256).toBytes
  have copiedSize : (s.memory.write 0x240 output).size = 992 :=
    size_write_of_inside memorySize (by decide) 0x240 output (by rw [reply]; decide)
  have mSize : m.size = 992 := (size_mstore copiedSize (by decide) 0x40 0x280).trans (by decide)
  have preparedSize : prepared.size = 992 := subscriberPrepared_size mSize v.t (0x0 - v.x) second
  refine (modifyChild_reply64_notifyCodecheck R memorySize reply returned flag (by omega)).trans ?_
  rintro ⟨pc, context, state⟩ ⟨hpc, hctx, _, _, _, G', lower, upper, ready⟩
  change pc = 0x334b at hpc
  change context = ctx at hctx
  subst pc
  subst context
  refine (subscriber_emptyCode (callee := callee) (S := 0x2b5 :: 0x4a73 :: second :: first ::
    (callRest v).drop 5) (m := prepared) R.code R.fork ready empty
    preparedSize (by omega) (by change 25 < 1024; decide)).mono ?_
  rintro r ⟨revertPC, revertContext, failed, G'', low, high, halted, world, left⟩
  have ceiling := high.trans (Nat.add_le_add_right upper 2500)
  exact ⟨revertPC, revertContext, failed, G'', lower.trans low,
    (by simpa only [Nat.add_assoc] using ceiling), halted, world, left⟩

/-- A false subscriber result branches to the deployed error encoder in 28 gas. -/
theorem subscriber_failureBranch {ctx : CallContext} {s : Frame.State} {W : World}
    {callee : U256} {S : List U256} {m : Memory} {G : Nat} {output : Bytes}
    (hc : ctx.code = code)
    (h : Sh W s (0 :: 0x5a6a :: callee :: 0x2b5 :: 0x4a73 :: S) m G 0)
    (reply : s.machine.returnData = output)
    (gas : 28 ≤ G) (room : S.length + 6 < 1024) :
    Reach ⟨0x3362, ctx, s⟩ fun r => r.pc = 0x5a72 ∧ r.context = ctx ∧
      Sh W r.state (callee :: 0x2b5 :: 0x4a73 :: S) m G 28 ∧
      r.state.machine.returnData = output := by
  refine replyWordStep h reply (nextPc := 0x3363) (post := 0x5a6a :: 0 :: callee :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 3) ?_ (by omega) rfl fun s3 h3 rd3 => ?_
  · exact Forward.step_swap (r := ⟨0x3362, ctx, s⟩) (n := 0)
      (dec_plain hc (nextAt_trie (pc := 0x3362) (by decide +kernel)))
      (by dsimp only; rw [h.stack]; rfl) (by change 3 ≤ s.machine.gasLeft; rw [h.gas]; omega)
  refine replyWordStep h3 rd3 (nextPc := 0x5a6a) (post := 0 :: callee :: 0x2b5 :: 0x4a73 :: S)
    (cost := 8) (spent := 11) ?_ (by omega) rfl fun s11 h11 rd11 => ?_
  · exact Forward.step_jump (r := ⟨0x3363, ctx, s3⟩)
      (dec_jump hc (jumpAt_trie (pc := 0x3363) (by decide +kernel))) h3.stack
      (jumpable_of hc (by decide +kernel)) (by change 8 ≤ s3.machine.gasLeft; rw [h3.gas]; omega)
  refine replyWordStep h11 rd11 (nextPc := 0x5a6b) (post := 0 :: callee :: 0x2b5 :: 0x4a73 :: S)
    (cost := 1) (spent := 12) ?_ (by omega) rfl fun s12 h12 rd12 => ?_
  · have advance := Forward.step_jumpdest (r := ⟨0x5a6a, ctx, s11⟩)
      (dec_jump hc (jumpAt_trie (pc := 0x5a6a) (by decide +kernel))) (by change 1 ≤ s11.machine.gasLeft; rw [h11.gas]; omega)
    dsimp only at advance
    rw [h11.stack] at advance
    exact advance
  refine replyWordStep h12 rd12 (nextPc := 0x5a6c) (post := 1 :: callee :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 15) ?_ (by omega) rfl fun s15 h15 rd15 => ?_
  · exact Forward.step_unary (r := ⟨0x5a6b, ctx, s12⟩) (op := .iszero) rfl
      (dec_plain hc (nextAt_trie (pc := 0x5a6b) (by decide +kernel))) h12.stack
      (by change 3 ≤ s12.machine.gasLeft; rw [h12.gas]; omega)
      (by simp only [List.length_cons]; omega)
  refine replyWordStep h15 rd15 (nextPc := 0x5a6f) (post := 0x5a72 :: 1 :: callee :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 18) ?_ (by omega) rfl fun s18 h18 rd18 => ?_
  · have advance := Forward.step_push (r := ⟨0x5a6c, ctx, s15⟩)
      (dec_push hc (bs := [0x5a, 0x72]) (hb := by decide) (nextAt_trie (pc := 0x5a6c) (by decide +kernel))) (by decide)
      (by change 3 ≤ s15.machine.gasLeft; rw [h15.gas]; omega)
      (by dsimp only; rw [h15.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h15.stack] at advance
    exact advance
  refine replyWordStep h18 rd18 (nextPc := 0x5a72) (post := callee :: 0x2b5 :: 0x4a73 :: S)
    (cost := 10) (spent := 28) ?_ (by omega) rfl fun _ done bytes => ?_
  · exact Forward.step_jumpi_taken (r := ⟨0x5a6f, ctx, s18⟩)
      (dec_jump hc (jumpAt_trie (pc := 0x5a6f) (by decide +kernel))) h18.stack (by decide)
      (jumpable_of hc (by decide +kernel)) (by change 10 ≤ s18.machine.gasLeft; rw [h18.gas]; omega)
  exact Reach.here ⟨rfl, rfl, done, bytes⟩


/-- The memory header is complete immediately before the subscriber payload copy. -/
def subscriberFailureRounded (output : Bytes) : U256 :=
  U256.and (output.length.toU256 + 31)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0

def subscriberFailureHeader (m : Memory) (callee : U256) (output : Bytes) : Memory :=
  ((((((m.write 0x320
    (0x90bfb86500000000000000000000000000000000000000000000000000000000 : U256).toBytes).write
      0x324 callee.toBytes).write 0x344
      (0xd8865c2700000000000000000000000000000000000000000000000000000000 : U256).toBytes).write
      0x364 (0x80 : U256).toBytes).write
      0x384 ((0xa0 : U256) + subscriberFailureRounded output).toBytes).write
      0x3a4 output.length.toU256.toBytes)

private theorem subscriberFailMstore {ctx : CallContext} {s : Frame.State} {W : World}
    {i v : U256} {S : List U256} {m : Memory} {G used pc : Nat} {output : Bytes}
    {P : Frame.Running → Prop}
    (h : Sh W s (i :: v :: S) m G used) (reply : s.machine.returnData = output) (hc : ctx.code = code)
    (decode : nextAt code pc (.plain .mstore) = true)
    (inside : memorySizeAfterAccess m.size i.toNat 32 = m.size) (gas : used + 3 ≤ G)
    (next : ∀ post, Sh W post S (m.write i.toNat v.toBytes) G (used + 3) → post.machine.returnData = output →
      Reach ⟨pc + 1, ctx, post⟩ P) : Reach ⟨pc, ctx, s⟩ P := by
  have advance := Forward.step_mstore (r := ⟨pc, ctx, s⟩) (c := 3) (dec_plain hc decode) h.stack
    (by dsimp only; rw [h.memory]; simp only [memorySizeAfterAccesses, inside, Nat.sub_self]; rfl)
    (by dsimp only; rw [h.gas]; omega)
  refine Reach.next advance (next _ ⟨rfl, ?_, ?_, gas, h.world⟩ reply)
  · dsimp only
    rw [h.memory]
  · dsimp only
    rw [h.gas, Nat.sub_sub]

private theorem subscriberFailFmp {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G used pc : Nat} {output : Bytes}
    {P : Frame.Running → Prop}
    (h : Sh W s (0x40 :: S) m G used) (reply : s.machine.returnData = output) (hc : ctx.code = code)
    (decode : nextAt code pc (.plain .mload) = true) (size : m.size = 992) (fmp : m.wordAt 0x40 = 0x320)
    (gas : used + 3 ≤ G) (room : S.length < 1024)
    (next : ∀ post, Sh W post (0x320 :: S) m G (used + 3) → post.machine.returnData = output →
      Reach ⟨pc + 1, ctx, post⟩ P) : Reach ⟨pc, ctx, s⟩ P := by
  have inside : memorySizeAfterAccess m.size (0x40 : U256).toNat 32 = m.size := by rw [size]; decide
  have advance := Forward.step_mload (r := ⟨pc, ctx, s⟩) (c := 3) (dec_plain hc decode) h.stack
    (by dsimp only; rw [h.memory]; simp only [memorySizeAfterAccesses, inside, Nat.sub_self]; rfl)
    (by dsimp only; rw [h.gas]; omega) room
  refine Reach.next advance (next _ ⟨?_, ?_, ?_, gas, h.world⟩ reply)
  · dsimp only
    rw [h.memory]
    exact congrArg (fun v => v :: S) fmp
  · dsimp only
    rw [h.memory]
    exact Memory.extend_eq_self inside
  · dsimp only
    rw [h.gas, Nat.sub_sub]

/-- From the error encoder's entry, the complete fixed header and copy operands take 123 gas.
The copy itself and its dynamic charge occur in the next instruction. -/
theorem subscriber_failureHeader_atCopy {ctx : CallContext} {s0 : Frame.State} {W : World}
    {callee : U256} {S : List U256} {m : Memory} {G : Nat} {output : Bytes}
    (hc : ctx.code = code) (push0 : ctx.block.rules.opcodes.push0 = true)
    (h0 : Sh W s0 (callee :: 0x2b5 :: 0x4a73 :: S) m G 0)
    (rd0 : s0.machine.returnData = output)
    (size : m.size = 992) (fmp : m.wordAt 0x40 = 0x320)
    (gas : 123 ≤ G) (room : S.length + 9 < 1024) :
    Reach ⟨0x5a72, ctx, s0⟩ fun r => r.pc = 0x5b07 ∧ r.context = ctx ∧
      Sh W r.state (0x3c4 :: 0 :: output.length.toU256 :: subscriberFailureRounded output ::
        0x320 :: 0x2b5 :: 0x4a73 :: S) (subscriberFailureHeader m callee output) G 123 ∧
      r.state.machine.returnData = output ∧
      (subscriberFailureHeader m callee output).size = 992 := by
  have extent {mem : Memory} (size : mem.size = 992) {i : Nat} (inside : memorySizeAfterAccess 992 i 32 = 992)
      (v : U256) : (mem.write i v.toBytes).size = 992 := by
    exact (size_mstore size (by decide) i v).trans inside
  refine replyWordStep h0 rd0 (nextPc := 0x5a73) (post := callee :: 0x2b5 :: 0x4a73 :: S)
    (cost := 1) (spent := 1) ?_ (by omega) rfl fun s1 h1 rd1 => ?_
  · have advance := Forward.step_jumpdest (r := ⟨0x5a72, ctx, s0⟩) (dec_jump hc (jumpAt_trie (pc := 0x5a72) (by decide +kernel))) (by change 1 ≤ s0.machine.gasLeft; rw [h0.gas]; omega)
    dsimp only at advance
    rw [h0.stack] at advance
    exact advance
  refine replyWordStep h1 rd1 (nextPc := 0x5a94) (post := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 :: callee :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 4) ?_ (by omega) rfl fun s4 h4 rd4 => ?_
  · have advance := Forward.step_push (r := ⟨0x5a73, ctx, s1⟩)
      (dec_push hc (bs := [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]) (hb := by decide) (nextAt_trie (pc := 0x5a73) (by decide +kernel))) (by decide) (by change 3 ≤ s1.machine.gasLeft; rw [h1.gas]; omega)
      (by dsimp only; rw [h1.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h1.stack] at advance
    exact advance
  refine replyWordStep h4 rd4 (nextPc := 0x5a96) (post := 0x1f :: 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 :: callee :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 7) ?_ (by omega) rfl fun s7 h7 rd7 => ?_
  · have advance := Forward.step_push (r := ⟨0x5a94, ctx, s4⟩)
      (dec_push hc (bs := [0x1f]) (hb := by decide) (nextAt_trie (pc := 0x5a94) (by decide +kernel))) (by decide) (by change 3 ≤ s4.machine.gasLeft; rw [h4.gas]; omega)
      (by dsimp only; rw [h4.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h4.stack] at advance
    exact advance
  refine replyWordStep h7 rd7 (nextPc := 0x5a97) (post := output.length.toU256 :: 0x1f :: 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 :: callee :: 0x2b5 :: 0x4a73 :: S)
    (cost := 2) (spent := 9) ?_ (by omega) rfl fun s9 h9 rd9 => ?_
  · have advance := Forward.step_context (r := ⟨0x5a96, ctx, s7⟩) (op := .returndatasize) rfl
      (dec_plain hc (nextAt_trie (pc := 0x5a96) (by decide +kernel))) (by change 2 ≤ s7.machine.gasLeft; rw [h7.gas]; omega)
      (by dsimp only; rw [h7.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h7.stack, rd7] at advance
    exact advance
  refine replyWordStep h9 rd9 (nextPc := 0x5a98) (post := (output.length.toU256 + 0x1f) :: 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 :: callee :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 12) ?_ (by omega) rfl fun s12 h12 rd12 => ?_
  · exact Forward.step_binary (r := ⟨0x5a97, ctx, s9⟩) (op := .add) rfl
      (dec_plain hc (nextAt_trie (pc := 0x5a97) (by decide +kernel))) h9.stack (by change 3 ≤ s9.machine.gasLeft; rw [h9.gas]; omega)
      (by simp only [List.length_cons]; omega)
  refine replyWordStep h12 rd12 (nextPc := 0x5a99) (post := subscriberFailureRounded output :: callee :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 15) ?_ (by omega) rfl fun s15 h15 rd15 => ?_
  · exact Forward.step_binary (r := ⟨0x5a98, ctx, s12⟩) (op := .and) rfl
      (dec_plain hc (nextAt_trie (pc := 0x5a98) (by decide +kernel))) h12.stack (by change 3 ≤ s12.machine.gasLeft; rw [h12.gas]; omega)
      (by simp only [List.length_cons]; omega)
  refine replyWordStep h15 rd15 (nextPc := 0x5a9b) (post := 0x40 :: subscriberFailureRounded output :: callee :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 18) ?_ (by omega) rfl fun s18 h18 rd18 => ?_
  · have advance := Forward.step_push (r := ⟨0x5a99, ctx, s15⟩)
      (dec_push hc (bs := [0x40]) (hb := by decide) (nextAt_trie (pc := 0x5a99) (by decide +kernel))) (by decide) (by change 3 ≤ s15.machine.gasLeft; rw [h15.gas]; omega)
      (by dsimp only; rw [h15.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h15.stack] at advance
    exact advance
  refine subscriberFailFmp (pc := 0x5a9b) h18 rd18 hc (nextAt_trie (pc := 0x5a9b) (by decide +kernel)) size fmp (by omega)
    (by simp only [List.length_cons]; omega) fun s21 h21 rd21 => ?_
  refine replyWordStep h21 rd21 (nextPc := 0x5a9d) (post := callee :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 24) ?_ (by omega) rfl fun s24 h24 rd24 => ?_
  · exact Forward.step_swap (r := ⟨0x5a9c, ctx, s21⟩) (n := 1) (dec_plain hc (nextAt_trie (pc := 0x5a9c) (by decide +kernel)))
      (by dsimp only; rw [h21.stack]; rfl) (by change 3 ≤ s21.machine.gasLeft; rw [h21.gas]; omega)
  refine replyWordStep h24 rd24 (nextPc := 0x5abe) (post := 0x90bfb86500000000000000000000000000000000000000000000000000000000 :: callee :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 27) ?_ (by omega) rfl fun s27 h27 rd27 => ?_
  · have advance := Forward.step_push (r := ⟨0x5a9d, ctx, s24⟩)
      (dec_push hc (bs := [0x90, 0xbf, 0xb8, 0x65, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]) (hb := by decide) (nextAt_trie (pc := 0x5a9d) (by decide +kernel))) (by decide) (by change 3 ≤ s24.machine.gasLeft; rw [h24.gas]; omega)
      (by dsimp only; rw [h24.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h24.stack] at advance
    exact advance
  refine replyWordStep h27 rd27 (nextPc := 0x5abf) (post := 0x320 :: 0x90bfb86500000000000000000000000000000000000000000000000000000000 :: callee :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 30) ?_ (by omega) rfl fun s30 h30 rd30 => ?_
  · have advance := Forward.step_dup (r := ⟨0x5abe, ctx, s27⟩) (n := 3) (dec_plain hc (nextAt_trie (pc := 0x5abe) (by decide +kernel)))
      (by dsimp only; rw [h27.stack]; rfl) (by change 3 ≤ s27.machine.gasLeft; rw [h27.gas]; omega)
      (by dsimp only; rw [h27.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h27.stack] at advance
    exact advance
  refine subscriberFailMstore (pc := 0x5abf) h30 rd30 hc (nextAt_trie (pc := 0x5abf) (by decide +kernel))
    (by rw [size]; decide) (by omega) fun s33 h33 rd33 => ?_
  have size1 := extent size (i := (0x320 : U256).toNat) (by decide) (0x90bfb86500000000000000000000000000000000000000000000000000000000 : U256)
  refine replyWordStep h33 rd33 (nextPc := 0x5ac2) (post := 0x04 :: callee :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 36) ?_ (by omega) rfl fun s36 h36 rd36 => ?_
  · have advance := Forward.step_push (r := ⟨0x5ac0, ctx, s33⟩)
      (dec_push hc (bs := [0x04]) (hb := by decide) (nextAt_trie (pc := 0x5ac0) (by decide +kernel))) (by decide) (by change 3 ≤ s33.machine.gasLeft; rw [h33.gas]; omega)
      (by dsimp only; rw [h33.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h33.stack] at advance
    exact advance
  refine replyWordStep h36 rd36 (nextPc := 0x5ac3) (post := 0x320 :: 0x04 :: callee :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 39) ?_ (by omega) rfl fun s39 h39 rd39 => ?_
  · have advance := Forward.step_dup (r := ⟨0x5ac2, ctx, s36⟩) (n := 3) (dec_plain hc (nextAt_trie (pc := 0x5ac2) (by decide +kernel)))
      (by dsimp only; rw [h36.stack]; rfl) (by change 3 ≤ s36.machine.gasLeft; rw [h36.gas]; omega)
      (by dsimp only; rw [h36.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h36.stack] at advance
    exact advance
  refine replyWordStep h39 rd39 (nextPc := 0x5ac4) (post := 0x324 :: callee :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 42) ?_ (by omega) rfl fun s42 h42 rd42 => ?_
  · exact Forward.step_binary (r := ⟨0x5ac3, ctx, s39⟩) (op := .add) rfl
      (dec_plain hc (nextAt_trie (pc := 0x5ac3) (by decide +kernel))) h39.stack (by change 3 ≤ s39.machine.gasLeft; rw [h39.gas]; omega)
      (by simp only [List.length_cons]; omega)
  refine subscriberFailMstore (pc := 0x5ac4) h42 rd42 hc (nextAt_trie (pc := 0x5ac4) (by decide +kernel))
    (by rw [size1]; decide) (by omega) fun s45 h45 rd45 => ?_
  have size2 := extent size1 (i := (0x324 : U256).toNat) (by decide) (callee : U256)
  refine replyWordStep h45 rd45 (nextPc := 0x5ae6) (post := 0xd8865c2700000000000000000000000000000000000000000000000000000000 :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 48) ?_ (by omega) rfl fun s48 h48 rd48 => ?_
  · have advance := Forward.step_push (r := ⟨0x5ac5, ctx, s45⟩)
      (dec_push hc (bs := [0xd8, 0x86, 0x5c, 0x27, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]) (hb := by decide) (nextAt_trie (pc := 0x5ac5) (by decide +kernel))) (by decide) (by change 3 ≤ s45.machine.gasLeft; rw [h45.gas]; omega)
      (by dsimp only; rw [h45.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h45.stack] at advance
    exact advance
  refine replyWordStep h48 rd48 (nextPc := 0x5ae8) (post := 0x24 :: 0xd8865c2700000000000000000000000000000000000000000000000000000000 :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 51) ?_ (by omega) rfl fun s51 h51 rd51 => ?_
  · have advance := Forward.step_push (r := ⟨0x5ae6, ctx, s48⟩)
      (dec_push hc (bs := [0x24]) (hb := by decide) (nextAt_trie (pc := 0x5ae6) (by decide +kernel))) (by decide) (by change 3 ≤ s48.machine.gasLeft; rw [h48.gas]; omega)
      (by dsimp only; rw [h48.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h48.stack] at advance
    exact advance
  refine replyWordStep h51 rd51 (nextPc := 0x5ae9) (post := 0x320 :: 0x24 :: 0xd8865c2700000000000000000000000000000000000000000000000000000000 :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 54) ?_ (by omega) rfl fun s54 h54 rd54 => ?_
  · have advance := Forward.step_dup (r := ⟨0x5ae8, ctx, s51⟩) (n := 3) (dec_plain hc (nextAt_trie (pc := 0x5ae8) (by decide +kernel)))
      (by dsimp only; rw [h51.stack]; rfl) (by change 3 ≤ s51.machine.gasLeft; rw [h51.gas]; omega)
      (by dsimp only; rw [h51.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h51.stack] at advance
    exact advance
  refine replyWordStep h54 rd54 (nextPc := 0x5aea) (post := 0x344 :: 0xd8865c2700000000000000000000000000000000000000000000000000000000 :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 57) ?_ (by omega) rfl fun s57 h57 rd57 => ?_
  · exact Forward.step_binary (r := ⟨0x5ae9, ctx, s54⟩) (op := .add) rfl
      (dec_plain hc (nextAt_trie (pc := 0x5ae9) (by decide +kernel))) h54.stack (by change 3 ≤ s54.machine.gasLeft; rw [h54.gas]; omega)
      (by simp only [List.length_cons]; omega)
  refine subscriberFailMstore (pc := 0x5aea) h57 rd57 hc (nextAt_trie (pc := 0x5aea) (by decide +kernel))
    (by rw [size2]; decide) (by omega) fun s60 h60 rd60 => ?_
  have size3 := extent size2 (i := (0x344 : U256).toNat) (by decide) (0xd8865c2700000000000000000000000000000000000000000000000000000000 : U256)
  refine replyWordStep h60 rd60 (nextPc := 0x5aed) (post := 0x80 :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 63) ?_ (by omega) rfl fun s63 h63 rd63 => ?_
  · have advance := Forward.step_push (r := ⟨0x5aeb, ctx, s60⟩)
      (dec_push hc (bs := [0x80]) (hb := by decide) (nextAt_trie (pc := 0x5aeb) (by decide +kernel))) (by decide) (by change 3 ≤ s60.machine.gasLeft; rw [h60.gas]; omega)
      (by dsimp only; rw [h60.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h60.stack] at advance
    exact advance
  refine replyWordStep h63 rd63 (nextPc := 0x5aef) (post := 0x44 :: 0x80 :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 66) ?_ (by omega) rfl fun s66 h66 rd66 => ?_
  · have advance := Forward.step_push (r := ⟨0x5aed, ctx, s63⟩)
      (dec_push hc (bs := [0x44]) (hb := by decide) (nextAt_trie (pc := 0x5aed) (by decide +kernel))) (by decide) (by change 3 ≤ s63.machine.gasLeft; rw [h63.gas]; omega)
      (by dsimp only; rw [h63.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h63.stack] at advance
    exact advance
  refine replyWordStep h66 rd66 (nextPc := 0x5af0) (post := 0x320 :: 0x44 :: 0x80 :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 69) ?_ (by omega) rfl fun s69 h69 rd69 => ?_
  · have advance := Forward.step_dup (r := ⟨0x5aef, ctx, s66⟩) (n := 3) (dec_plain hc (nextAt_trie (pc := 0x5aef) (by decide +kernel)))
      (by dsimp only; rw [h66.stack]; rfl) (by change 3 ≤ s66.machine.gasLeft; rw [h66.gas]; omega)
      (by dsimp only; rw [h66.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h66.stack] at advance
    exact advance
  refine replyWordStep h69 rd69 (nextPc := 0x5af1) (post := 0x364 :: 0x80 :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 72) ?_ (by omega) rfl fun s72 h72 rd72 => ?_
  · exact Forward.step_binary (r := ⟨0x5af0, ctx, s69⟩) (op := .add) rfl
      (dec_plain hc (nextAt_trie (pc := 0x5af0) (by decide +kernel))) h69.stack (by change 3 ≤ s69.machine.gasLeft; rw [h69.gas]; omega)
      (by simp only [List.length_cons]; omega)
  refine subscriberFailMstore (pc := 0x5af1) h72 rd72 hc (nextAt_trie (pc := 0x5af1) (by decide +kernel))
    (by rw [size3]; decide) (by omega) fun s75 h75 rd75 => ?_
  have size4 := extent size3 (i := (0x364 : U256).toNat) (by decide) (0x80 : U256)
  refine replyWordStep h75 rd75 (nextPc := 0x5af3) (post := subscriberFailureRounded output :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 78) ?_ (by omega) rfl fun s78 h78 rd78 => ?_
  · have advance := Forward.step_dup (r := ⟨0x5af2, ctx, s75⟩) (n := 0) (dec_plain hc (nextAt_trie (pc := 0x5af2) (by decide +kernel)))
      (by dsimp only; rw [h75.stack]; rfl) (by change 3 ≤ s75.machine.gasLeft; rw [h75.gas]; omega)
      (by dsimp only; rw [h75.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h75.stack] at advance
    exact advance
  refine replyWordStep h78 rd78 (nextPc := 0x5af5) (post := 0xa0 :: subscriberFailureRounded output :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 81) ?_ (by omega) rfl fun s81 h81 rd81 => ?_
  · have advance := Forward.step_push (r := ⟨0x5af3, ctx, s78⟩)
      (dec_push hc (bs := [0xa0]) (hb := by decide) (nextAt_trie (pc := 0x5af3) (by decide +kernel))) (by decide) (by change 3 ≤ s78.machine.gasLeft; rw [h78.gas]; omega)
      (by dsimp only; rw [h78.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h78.stack] at advance
    exact advance
  refine replyWordStep h81 rd81 (nextPc := 0x5af6) (post := (0xa0 + subscriberFailureRounded output) :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 84) ?_ (by omega) rfl fun s84 h84 rd84 => ?_
  · exact Forward.step_binary (r := ⟨0x5af5, ctx, s81⟩) (op := .add) rfl
      (dec_plain hc (nextAt_trie (pc := 0x5af5) (by decide +kernel))) h81.stack (by change 3 ≤ s81.machine.gasLeft; rw [h81.gas]; omega)
      (by simp only [List.length_cons]; omega)
  refine replyWordStep h84 rd84 (nextPc := 0x5af8) (post := 0x64 :: (0xa0 + subscriberFailureRounded output) :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 87) ?_ (by omega) rfl fun s87 h87 rd87 => ?_
  · have advance := Forward.step_push (r := ⟨0x5af6, ctx, s84⟩)
      (dec_push hc (bs := [0x64]) (hb := by decide) (nextAt_trie (pc := 0x5af6) (by decide +kernel))) (by decide) (by change 3 ≤ s84.machine.gasLeft; rw [h84.gas]; omega)
      (by dsimp only; rw [h84.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h84.stack] at advance
    exact advance
  refine replyWordStep h87 rd87 (nextPc := 0x5af9) (post := 0x320 :: 0x64 :: (0xa0 + subscriberFailureRounded output) :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 90) ?_ (by omega) rfl fun s90 h90 rd90 => ?_
  · have advance := Forward.step_dup (r := ⟨0x5af8, ctx, s87⟩) (n := 3) (dec_plain hc (nextAt_trie (pc := 0x5af8) (by decide +kernel)))
      (by dsimp only; rw [h87.stack]; rfl) (by change 3 ≤ s87.machine.gasLeft; rw [h87.gas]; omega)
      (by dsimp only; rw [h87.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h87.stack] at advance
    exact advance
  refine replyWordStep h90 rd90 (nextPc := 0x5afa) (post := 0x384 :: (0xa0 + subscriberFailureRounded output) :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 93) ?_ (by omega) rfl fun s93 h93 rd93 => ?_
  · exact Forward.step_binary (r := ⟨0x5af9, ctx, s90⟩) (op := .add) rfl
      (dec_plain hc (nextAt_trie (pc := 0x5af9) (by decide +kernel))) h90.stack (by change 3 ≤ s90.machine.gasLeft; rw [h90.gas]; omega)
      (by simp only [List.length_cons]; omega)
  refine subscriberFailMstore (pc := 0x5afa) h93 rd93 hc (nextAt_trie (pc := 0x5afa) (by decide +kernel))
    (by rw [size4]; decide) (by omega) fun s96 h96 rd96 => ?_
  have size5 := extent size4 (i := (0x384 : U256).toNat) (by decide) ((0xa0 + subscriberFailureRounded output) : U256)
  refine replyWordStep h96 rd96 (nextPc := 0x5afc) (post := output.length.toU256 :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 2) (spent := 98) ?_ (by omega) rfl fun s98 h98 rd98 => ?_
  · have advance := Forward.step_context (r := ⟨0x5afb, ctx, s96⟩) (op := .returndatasize) rfl
      (dec_plain hc (nextAt_trie (pc := 0x5afb) (by decide +kernel))) (by change 2 ≤ s96.machine.gasLeft; rw [h96.gas]; omega)
      (by dsimp only; rw [h96.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h96.stack, rd96] at advance
    exact advance
  refine replyWordStep h98 rd98 (nextPc := 0x5afe) (post := 0x84 :: output.length.toU256 :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 101) ?_ (by omega) rfl fun s101 h101 rd101 => ?_
  · have advance := Forward.step_push (r := ⟨0x5afc, ctx, s98⟩)
      (dec_push hc (bs := [0x84]) (hb := by decide) (nextAt_trie (pc := 0x5afc) (by decide +kernel))) (by decide) (by change 3 ≤ s98.machine.gasLeft; rw [h98.gas]; omega)
      (by dsimp only; rw [h98.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h98.stack] at advance
    exact advance
  refine replyWordStep h101 rd101 (nextPc := 0x5aff) (post := 0x320 :: 0x84 :: output.length.toU256 :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 104) ?_ (by omega) rfl fun s104 h104 rd104 => ?_
  · have advance := Forward.step_dup (r := ⟨0x5afe, ctx, s101⟩) (n := 3) (dec_plain hc (nextAt_trie (pc := 0x5afe) (by decide +kernel)))
      (by dsimp only; rw [h101.stack]; rfl) (by change 3 ≤ s101.machine.gasLeft; rw [h101.gas]; omega)
      (by dsimp only; rw [h101.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h101.stack] at advance
    exact advance
  refine replyWordStep h104 rd104 (nextPc := 0x5b00) (post := 0x3a4 :: output.length.toU256 :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 107) ?_ (by omega) rfl fun s107 h107 rd107 => ?_
  · exact Forward.step_binary (r := ⟨0x5aff, ctx, s104⟩) (op := .add) rfl
      (dec_plain hc (nextAt_trie (pc := 0x5aff) (by decide +kernel))) h104.stack (by change 3 ≤ s104.machine.gasLeft; rw [h104.gas]; omega)
      (by simp only [List.length_cons]; omega)
  refine subscriberFailMstore (pc := 0x5b00) h107 rd107 hc (nextAt_trie (pc := 0x5b00) (by decide +kernel))
    (by rw [size5]; decide) (by omega) fun s110 h110 rd110 => ?_
  have size6 := extent size5 (i := (0x3a4 : U256).toNat) (by decide) (output.length.toU256 : U256)
  refine replyWordStep h110 rd110 (nextPc := 0x5b02) (post := output.length.toU256 :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 2) (spent := 112) ?_ (by omega) rfl fun s112 h112 rd112 => ?_
  · have advance := Forward.step_context (r := ⟨0x5b01, ctx, s110⟩) (op := .returndatasize) rfl
      (dec_plain hc (nextAt_trie (pc := 0x5b01) (by decide +kernel))) (by change 2 ≤ s110.machine.gasLeft; rw [h110.gas]; omega)
      (by dsimp only; rw [h110.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h110.stack, rd110] at advance
    exact advance
  refine replyWordStep h112 rd112 (nextPc := 0x5b03) (post := 0 :: output.length.toU256 :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 2) (spent := 114) ?_ (by omega) rfl fun s114 h114 rd114 => ?_
  · have advance := Forward.step_push0 (r := ⟨0x5b02, ctx, s112⟩) (dec_push hc (bs := []) (hb := by decide) (nextAt_trie (pc := 0x5b02) (by decide +kernel))) push0 (by change 2 ≤ s112.machine.gasLeft; rw [h112.gas]; omega)
      (by dsimp only; rw [h112.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h112.stack] at advance
    exact advance
  refine replyWordStep h114 rd114 (nextPc := 0x5b05) (post := 0xa4 :: 0 :: output.length.toU256 :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 117) ?_ (by omega) rfl fun s117 h117 rd117 => ?_
  · have advance := Forward.step_push (r := ⟨0x5b03, ctx, s114⟩)
      (dec_push hc (bs := [0xa4]) (hb := by decide) (nextAt_trie (pc := 0x5b03) (by decide +kernel))) (by decide) (by change 3 ≤ s114.machine.gasLeft; rw [h114.gas]; omega)
      (by dsimp only; rw [h114.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h114.stack] at advance
    exact advance
  refine replyWordStep h117 rd117 (nextPc := 0x5b06) (post := 0x320 :: 0xa4 :: 0 :: output.length.toU256 :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 120) ?_ (by omega) rfl fun s120 h120 rd120 => ?_
  · have advance := Forward.step_dup (r := ⟨0x5b05, ctx, s117⟩) (n := 4) (dec_plain hc (nextAt_trie (pc := 0x5b05) (by decide +kernel)))
      (by dsimp only; rw [h117.stack]; rfl) (by change 3 ≤ s117.machine.gasLeft; rw [h117.gas]; omega)
      (by dsimp only; rw [h117.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [h117.stack] at advance
    exact advance
  refine replyWordStep h120 rd120 (nextPc := 0x5b07) (post := 0x3c4 :: 0 :: output.length.toU256 :: subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
    (cost := 3) (spent := 123) ?_ (by omega) rfl fun s123 h123 rd123 => ?_
  · exact Forward.step_binary (r := ⟨0x5b06, ctx, s120⟩) (op := .add) rfl
      (dec_plain hc (nextAt_trie (pc := 0x5b06) (by decide +kernel))) h120.stack (by change 3 ≤ s120.machine.gasLeft; rw [h120.gas]; omega)
      (by simp only [List.length_cons]; omega)
  exact Reach.here ⟨rfl, rfl, h123, rd123, size6⟩


/-- A failed child in the deployed notification preserves the caller's
saved world and zero-length output window. Its actual return data reaches
the error encoder in 28 caller gas. -/
theorem subscriberChild_afterFailure {ctx : CallContext} {s resumed : Frame.State}
    {before : World} {callee : U256} {S : List U256} {input : Bytes}
    {available charge : Nat} {result : Frame.Result}
    (hc : ctx.code = code) (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (failed : result.failed = true)
    (returned : resumeCaller ctx.block.rules
      (subscriberChild ctx before s callee (0x2b5 :: 0x4a73 :: S) input available charge)
      ⟨.call 0 0, false⟩ (.ok result) = .ok resumed)
    (gas : let child := subscriberChild ctx before s callee (0x2b5 :: 0x4a73 :: S) input available charge
      28 ≤ child.checkpoint.gasLeft + result.gasLeft)
    (room : S.length + 6 < 1024) :
    let saved := (subscriberChild ctx before s callee (0x2b5 :: 0x4a73 :: S) input available charge).checkpoint
    Reach ⟨0x3362, ctx, resumed⟩ fun r => r.pc = 0x5a72 ∧ r.context = ctx ∧
      Sh saved.world r.state (callee :: 0x2b5 :: 0x4a73 :: S)
        saved.memory (saved.gasLeft + result.gasLeft) 28 ∧
      r.state.machine.returnData = result.output := by
  dsimp only
  let child := subscriberChild ctx before s callee (0x2b5 :: 0x4a73 :: S) input available charge
  let pending : Pending := ⟨.call 0 0, false⟩
  let saved := child.checkpoint
  have noStateGas : ctx.block.rules.stateGas = none := (forks_gas _ fork).2
  have fits : saved.machine.stack.length < 1024 := by
    change (0x5a6a :: callee :: 0x2b5 :: 0x4a73 :: S).length < 1024
    simp only [List.length_cons]
    omega
  have resumedOK := resume_failed ctx.block.rules pending saved result failed fits
    (by rw [noStateGas]; intro impossible; cases impossible)
  rw [noStateGas] at resumedOK
  let restored : Frame.State :=
    { machine := returnedMachine ctx.block.rules pending saved.machine result
      world := saved.world
      substate := saved.substate.keepTouch result.trail
      trail := saved.trail.absorb result.trail }
  have checked : resumeCaller ctx.block.rules child pending (.ok result) = .ok restored := by
    simp only [resumeCaller, show resume ctx.block.rules pending child.checkpoint result = _ from resumedOK]
    rfl
  have same : resumed = restored := Except.ok.inj (returned.symm.trans checked)
  subst resumed
  have machine := returnedMachine_failed_call ctx.block.rules pending saved.machine result rfl failed
  rw [noStateGas] at machine
  have h : Sh saved.world restored (0 :: 0x5a6a :: callee :: 0x2b5 :: 0x4a73 :: S)
      saved.memory (saved.gasLeft + result.gasLeft) 0 := by
    refine ⟨?_, ?_, ?_, Nat.zero_le _, rfl⟩
    · change (returnedMachine ctx.block.rules pending saved.machine result).stack = _
      rw [machine]
      rfl
    · change (returnedMachine ctx.block.rules pending saved.machine result).memory = _
      rw [machine]
      rfl
    · change (returnedMachine ctx.block.rules pending saved.machine result).gasLeft = _
      rw [machine, Nat.sub_zero]
  have output : restored.machine.returnData = result.output := by
    change (returnedMachine ctx.block.rules pending saved.machine result).returnData = _
    rw [machine]
  exact subscriber_failureBranch hc h output gas room

/-- From actual failed-child resumption, reach the copy instruction with
the complete header and the unmodified return-data buffer after 151 gas. -/
theorem subscriberChild_failureToCopy {ctx : CallContext} {s resumed : Frame.State}
    {before : World} {callee : U256} {S : List U256} {input : Bytes}
    {available charge : Nat} {result : Frame.Result}
    (hc : ctx.code = code) (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (failed : result.failed = true)
    (returned : resumeCaller ctx.block.rules
      (subscriberChild ctx before s callee (0x2b5 :: 0x4a73 :: S) input available charge)
      ⟨.call 0 0, false⟩ (.ok result) = .ok resumed)
    (prepared : let saved :=
        (subscriberChild ctx before s callee (0x2b5 :: 0x4a73 :: S) input available charge).checkpoint
      saved.memory.size = 992 ∧ saved.memory.wordAt 0x40 = 0x320)
    (gas : let saved :=
        (subscriberChild ctx before s callee (0x2b5 :: 0x4a73 :: S) input available charge).checkpoint
      151 ≤ saved.gasLeft + result.gasLeft)
    (room : S.length + 9 < 1024) :
    let saved := (subscriberChild ctx before s callee (0x2b5 :: 0x4a73 :: S) input available charge).checkpoint
    Reach ⟨0x3362, ctx, resumed⟩ fun r => r.pc = 0x5b07 ∧ r.context = ctx ∧
      Sh saved.world r.state (0x3c4 :: 0 :: result.output.length.toU256 ::
        subscriberFailureRounded result.output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
        (subscriberFailureHeader saved.memory callee result.output)
        (saved.gasLeft + result.gasLeft) 151 ∧
      r.state.machine.returnData = result.output ∧
      (subscriberFailureHeader saved.memory callee result.output).size = 992 := by
  dsimp only at prepared gas ⊢
  refine (subscriberChild_afterFailure hc fork failed returned (by dsimp only; omega)
    (by omega)).trans ?_
  rintro ⟨pc, context, state⟩ ⟨entry, sameContext, atEncoder, output⟩
  change pc = 0x5a72 at entry
  change context = ctx at sameContext
  subst pc
  subst context
  have reset := atEncoder.regas (Nat.zero_le _) (Nat.sub_zero _).symm
  refine (subscriber_failureHeader_atCopy hc (forks_opcodes _ fork).1
    reset output prepared.1 prepared.2 (by omega) room).mono ?_
  rintro r ⟨atCopy, sameContext, header, returnData, size⟩
  exact ⟨atCopy, sameContext, header.regas (by omega) (by rw [Nat.sub_sub]), returnData, size⟩

/-- The charge for copying the entire failed subscriber reply into the error encoder. -/
def subscriberFailureCopyGas (m : Memory) (output : Bytes) : Nat :=
  Gas.veryLow + Gas.returnDataCopy * ceilDiv output.length 32 +
    (calculateMemoryGasCost (memorySizeAfterAccess m.size 0x3c4 output.length) -
      calculateMemoryGasCost m.size)

/-- The failure encoder copies the entire returned payload, preserving the source buffer. -/
theorem subscriber_failureCopy {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G used : Nat} {output : Bytes}
    (hc : ctx.code = code)
    (h : Sh W s (0x3c4 :: 0 :: output.length.toU256 :: subscriberFailureRounded output ::
      0x320 :: 0x2b5 :: 0x4a73 :: S) m G used)
    (reply : s.machine.returnData = output) (width : output.length < 2 ^ 256)
    (gas : used + subscriberFailureCopyGas m output ≤ G) :
    ∃ post,
      step ⟨0x5b07, ctx, s⟩ = .ok (.next 0x5b08 post) ∧
      Sh W post (subscriberFailureRounded output :: 0x320 :: 0x2b5 :: 0x4a73 :: S)
        (m.write 0x3c4 output) G (used + subscriberFailureCopyGas m output) ∧
      post.machine.returnData = output := by
  have nNat := U256.toNat_toU256_of_lt width
  have decode : NextOp.At ctx.code 0x5b07 (.plain .returndatacopy) :=
    dec_plain hc (nextAt_trie (by decide +kernel))
  have within : (0 : U256).toNat + output.length.toU256.toNat ≤ s.machine.returnData.length := by
    simpa only [reply, nNat, show (0 : U256).toNat = 0 from rfl, Nat.zero_add] using
      Nat.le_refl output.length
  have cost : Gas.veryLow + Gas.returnDataCopy * ceilDiv output.length.toU256.toNat 32 +
      (calculateMemoryGasCost (memorySizeAfterAccesses s.machine.memory.size
        [((0x3c4 : U256).toNat, output.length.toU256.toNat)]) -
        calculateMemoryGasCost s.machine.memory.size) = subscriberFailureCopyGas m output := by
    rw [h.memory, nNat]
    rfl
  have enough : subscriberFailureCopyGas m output ≤ s.machine.gasLeft := by
    rw [h.gas]
    omega
  have advance := Forward.step_returndatacopy (r := ⟨0x5b07, ctx, s⟩) decode h.stack within cost enough
  have allBytes : output.sliceD (0 : U256).toNat output.length.toU256.toNat 0 = output := by
    rw [nNat]
    exact List.takeD_eq_self (xs := output) 0 rfl
  dsimp only at advance
  rw [h.memory, reply, allBytes] at advance
  refine ⟨_, advance, ⟨rfl, rfl, ?_, gas, h.world⟩, rfl⟩
  change s.machine.gasLeft - subscriberFailureCopyGas m output = G - (used + subscriberFailureCopyGas m output)
  rw [h.gas, Nat.sub_sub]

/-- An empty subscriber reply writes no bytes and costs only the copy's base charge. -/
theorem subscriberFailureCopy_empty (m : Memory) :
    m.write 0x3c4 [] = m ∧ subscriberFailureCopyGas m [] = Gas.veryLow := by
  refine ⟨rfl, ?_⟩
  have words : ceilDiv 0 32 = 0 := by decide
  change Gas.veryLow + Gas.returnDataCopy * ceilDiv 0 32 +
    (calculateMemoryGasCost m.size - calculateMemoryGasCost m.size) = Gas.veryLow
  simp only [words, Nat.mul_zero, Nat.sub_self, Nat.add_zero]

/-- The two trailer stores use the encoder's rounded returndata size as a word. -/
def subscriberFailureTrailerLengthSlot (rounded : U256) : U256 :=
  (0x320 + rounded) + 0xa4

def subscriberFailureTrailerSelectorSlot (rounded : U256) : U256 :=
  0xc4 + (0x320 + rounded)

def subscriberFailureTrailerSelector : U256 :=
  0xe94f10e200000000000000000000000000000000000000000000000000000000

def subscriberFailureTrailerLengthWord (rounded : U256) : U256 := 0xe4 + rounded

def subscriberFailureTrailerFirstMemory (m : Memory) (rounded : U256) : Memory :=
  m.write (subscriberFailureTrailerLengthSlot rounded).toNat (4 : U256).toBytes

def subscriberFailureTrailerMemory (m : Memory) (rounded : U256) : Memory :=
  (subscriberFailureTrailerFirstMemory m rounded).write
    (subscriberFailureTrailerSelectorSlot rounded).toNat subscriberFailureTrailerSelector.toBytes

/-- The exact return window, including whatever bytes the copy left between the payload
and the length of the four-byte context. -/
def subscriberFailureReturn (m : Memory) (rounded : U256) : Bytes :=
  ((subscriberFailureTrailerMemory m rounded).read 0x320
    (subscriberFailureTrailerLengthWord rounded).toNat).1

private def subscriberFailureExpansion (m : Memory) (i n : Nat) : Nat :=
  calculateMemoryGasCost (memorySizeAfterAccess m.size i n) - calculateMemoryGasCost m.size

/-- The static 45 gas and the expansions for the two writes and the return window. -/
def subscriberFailureTrailerGas (m : Memory) (rounded : U256) : Nat :=
  45 + subscriberFailureExpansion m (subscriberFailureTrailerLengthSlot rounded).toNat 32 +
    subscriberFailureExpansion (subscriberFailureTrailerFirstMemory m rounded)
      (subscriberFailureTrailerSelectorSlot rounded).toNat 32 +
    subscriberFailureExpansion (subscriberFailureTrailerMemory m rounded) 0x320
      (subscriberFailureTrailerLengthWord rounded).toNat

/-- The deployed trailer writes the nested error length and selector, then reverts over the
exact memory window. All address arithmetic here is in EVM words. -/
theorem subscriber_failureTrailer {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G used : Nat} {rounded : U256}
    (hc : ctx.code = code)
    (h : Sh W s (rounded :: 0x320 :: 0x2b5 :: 0x4a73 :: S) m G used)
    (gas : used + subscriberFailureTrailerGas m rounded ≤ G)
    (room : S.length + 9 < 1024) :
    Reach ⟨0x5b08, ctx, s⟩ fun r => r.pc = 0x5b3b ∧ r.context = ctx ∧
      ∃ failed, step r = .ok (.exit (.reverted (subscriberFailureReturn m rounded) failed)) ∧
        failed.world = W ∧ failed.machine.stack = 0x2b5 :: 0x4a73 :: S ∧
        failed.machine.gasLeft = G - (used + subscriberFailureTrailerGas m rounded) := by
  let e₁ := subscriberFailureExpansion m (subscriberFailureTrailerLengthSlot rounded).toNat 32
  let e₂ := subscriberFailureExpansion (subscriberFailureTrailerFirstMemory m rounded)
    (subscriberFailureTrailerSelectorSlot rounded).toNat 32
  let e₃ := subscriberFailureExpansion (subscriberFailureTrailerMemory m rounded) 0x320
    (subscriberFailureTrailerLengthWord rounded).toNat
  change used + (45 + e₁ + e₂ + e₃) ≤ G at gas
  refine h.push hc (pc := 0x5b08) [0xe9, 0x4f, 0x10, 0xe2,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons]; omega) subscriberFailureTrailerSelector (used + 3)
    (by decide +kernel) rfl fun _ h3 => ?_
  refine h3.push hc (pc := 0x5b29) [0xc4] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0xc4 (used + 6) rfl (by omega)
    fun _ h6 => ?_
  refine h6.dup hc (pc := 0x5b2b) 2 (v := rounded) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (used + 9) (by omega) fun _ h9 => ?_
  refine h9.dup hc (pc := 0x5b2c) 4 (v := 0x320) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (used + 12) (by omega) fun _ h12 => ?_
  refine h12.bin hc (pc := 0x5b2d) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (0x320 + rounded) rfl (used + 15) (by omega)
    fun _ h15 => ?_
  refine h15.push hc (pc := 0x5b2e) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 4 (used + 18) rfl (by omega)
    fun _ h18 => ?_
  refine h18.push hc (pc := 0x5b30) [0xa4] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0xa4 (used + 21) rfl (by omega)
    fun _ h21 => ?_
  refine h21.dup hc (pc := 0x5b32) 2 (v := 0x320 + rounded) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (used + 24) (by omega) fun _ h24 => ?_
  refine h24.bin hc (pc := 0x5b33) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (subscriberFailureTrailerLengthSlot rounded)
    rfl (used + 27) (by omega) fun _ h27 => ?_
  refine h27.mstore hc (pc := 0x5b34) (nextAt_trie (by decide +kernel)) (k := 3 + e₁)
    rfl (by omega) (used + 30 + e₁) (by omega) fun _ h30 => ?_
  refine h30.bin hc (pc := 0x5b35) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (subscriberFailureTrailerSelectorSlot rounded)
    (by unfold subscriberFailureTrailerSelectorSlot; rw [U256.add_comm]) (used + 33 + e₁)
    (by omega) fun _ h33 => ?_
  refine h33.mstore hc (pc := 0x5b36) (nextAt_trie (by decide +kernel)) (k := 3 + e₂)
    rfl (by omega) (used + 36 + e₁ + e₂) (by omega) fun _ h36 => ?_
  refine h36.push hc (pc := 0x5b37) [0xe4] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0xe4 (used + 39 + e₁ + e₂)
    rfl (by omega) fun _ h39 => ?_
  refine h39.bin hc (pc := 0x5b39) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (subscriberFailureTrailerLengthWord rounded)
    rfl (used + 42 + e₁ + e₂) (by omega) fun _ h42 => ?_
  refine h42.swap hc (pc := 0x5b3a) 0
    (S' := 0x320 :: subscriberFailureTrailerLengthWord rounded :: 0x2b5 :: 0x4a73 :: S)
    rfl (nextAt_trie (by decide +kernel)) (by omega) (used + 45 + e₁ + e₂)
    (by omega) fun state ready => ?_
  let mt := subscriberFailureTrailerMemory m rounded
  let total := (subscriberFailureTrailerLengthWord rounded).toNat
  let failed : Frame.State := { state with machine := { state.machine with
    stack := 0x2b5 :: 0x4a73 :: S, gasLeft := state.machine.gasLeft - e₃,
    memory := (mt.read 0x320 total).2 } }
  refine Reach.here ⟨rfl, rfl, failed, ?_, ready.world, rfl, ?_⟩
  · have decoded : HaltOp.At ctx.code 0x5b3b .revert := by
      rw [HaltOp.At, hc, ← getOpT_eq codeTrie]
      rfl
    have mem : state.machine.memory = subscriberFailureTrailerMemory m rounded := ready.memory
    have charge : calculateMemoryGasCost
        (memorySizeAfterAccesses (subscriberFailureTrailerMemory m rounded).size [(0x320, total)]) -
        calculateMemoryGasCost (subscriberFailureTrailerMemory m rounded).size = e₃ := rfl
    have enough : e₃ ≤ state.machine.gasLeft := by rw [ready.gas]; omega
    have offset : (0x320 : U256).toNat = 0x320 := rfl
    have count : (subscriberFailureTrailerLengthWord rounded).toNat = total := rfl
    rw [step_of_halt (r := ⟨0x5b3b, ctx, state⟩) decoded]
    simp only [HaltOp.step, Frame.Exit.catchHalt, Frame.State.popToNat, Frame.State.liftMachineValue,
      Frame.State.liftMachine, Frame.State.chargeGas, Machine.popToNat, Machine.pop, ready.stack,
      Frame.State.withMachine, offset, count, Machine.memoryExpansionCost, Machine.chargeGas, safeSub, bind,
      Except.bind, pure, Except.pure, Machine.readMemory, mem, Except.map, failed, subscriberFailureReturn,
      mt, total]
    rw [charge]
    simp only [enough, ↓reduceIte]
  · change state.machine.gasLeft - e₃ = G - (used + (45 + e₁ + e₂ + e₃))
    rw [ready.gas, Nat.sub_sub]
    omega


/-- The remaining caller charge after preparing the failed subscriber header. -/
def subscriberFailureRemainingGas (m : Memory) (output : Bytes) : Nat :=
  subscriberFailureCopyGas m output +
    subscriberFailureTrailerGas (m.write 0x3c4 output) (subscriberFailureRounded output)

/-- The complete bytes emitted by the deployed failed-subscriber encoder. -/
def subscriberFailurePayload (savedMemory : Memory) (callee : U256) (output : Bytes) : Bytes :=
  subscriberFailureReturn ((subscriberFailureHeader savedMemory callee output).write 0x3c4 output)
    (subscriberFailureRounded output)

/-- Starting with the header in memory, copy the actual return data and
take the deployed REVERT exit with its complete payload and gas charge. -/
theorem subscriber_failureCopyToRevert {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G used : Nat} {output : Bytes}
    (hc : ctx.code = code)
    (h : Sh W s (0x3c4 :: 0 :: output.length.toU256 :: subscriberFailureRounded output ::
      0x320 :: 0x2b5 :: 0x4a73 :: S) m G used)
    (reply : s.machine.returnData = output) (width : output.length < 2 ^ 256)
    (gas : used + subscriberFailureRemainingGas m output ≤ G) (room : S.length + 9 < 1024) :
    Reach ⟨0x5b07, ctx, s⟩ fun r => r.pc = 0x5b3b ∧ r.context = ctx ∧
      ∃ failed, step r = .ok (.exit (.reverted
        (subscriberFailureReturn (m.write 0x3c4 output) (subscriberFailureRounded output)) failed)) ∧
        failed.world = W ∧ failed.machine.stack = 0x2b5 :: 0x4a73 :: S ∧
        failed.machine.gasLeft = G - (used + subscriberFailureRemainingGas m output) := by
  unfold subscriberFailureRemainingGas at gas ⊢
  obtain ⟨post, copy, copied, _⟩ := subscriber_failureCopy hc h reply width (by omega)
  refine Reach.next copy ?_
  simpa only [Nat.add_assoc] using
    subscriber_failureTrailer hc copied (by omega) room

/-- From actual failed-child resumption the deployed caller reverts with
the wrapper around the subscriber's returned bytes. The residual caller
gas includes the branch, fixed writing work, copy and memory expansion. -/
theorem subscriberChild_failureToRevert {ctx : CallContext} {s resumed : Frame.State}
    {before : World} {callee : U256} {S : List U256} {input : Bytes}
    {available charge : Nat} {result : Frame.Result}
    (hc : ctx.code = code) (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (failed : result.failed = true)
    (returned : resumeCaller ctx.block.rules
      (subscriberChild ctx before s callee (0x2b5 :: 0x4a73 :: S) input available charge)
      ⟨.call 0 0, false⟩ (.ok result) = .ok resumed)
    (prepared : let saved :=
        (subscriberChild ctx before s callee (0x2b5 :: 0x4a73 :: S) input available charge).checkpoint
      saved.memory.size = 992 ∧ saved.memory.wordAt 0x40 = 0x320)
    (width : result.output.length < 2 ^ 256)
    (gas : let saved :=
        (subscriberChild ctx before s callee (0x2b5 :: 0x4a73 :: S) input available charge).checkpoint
      151 + subscriberFailureRemainingGas (subscriberFailureHeader saved.memory callee result.output)
          result.output ≤ saved.gasLeft + result.gasLeft)
    (room : S.length + 9 < 1024) :
    let saved :=
      (subscriberChild ctx before s callee (0x2b5 :: 0x4a73 :: S) input available charge).checkpoint
    Reach ⟨0x3362, ctx, resumed⟩ fun r => r.pc = 0x5b3b ∧ r.context = ctx ∧
      ∃ halted, step r = .ok (.exit
        (.reverted (subscriberFailurePayload saved.memory callee result.output) halted)) ∧
        halted.world = saved.world ∧ halted.machine.stack = 0x2b5 :: 0x4a73 :: S ∧
        halted.machine.gasLeft = saved.gasLeft + result.gasLeft -
          (151 + subscriberFailureRemainingGas (subscriberFailureHeader saved.memory callee result.output)
            result.output) := by
  have enough : let saved :=
      (subscriberChild ctx before s callee (0x2b5 :: 0x4a73 :: S) input available charge).checkpoint
    151 ≤ saved.gasLeft + result.gasLeft := by
    dsimp only at gas ⊢
    omega
  refine (subscriberChild_failureToCopy hc fork failed returned prepared enough room).trans ?_
  rintro ⟨pc, context, state⟩ ⟨atCopy, sameContext, header, bytes, _⟩
  change pc = 0x5b07 at atCopy
  change context = ctx at sameContext
  subst pc
  subst context
  exact subscriber_failureCopyToRevert hc header bytes width gas room

end Blanc.Lift.UniswapV4.PositionManager.GasCallback
