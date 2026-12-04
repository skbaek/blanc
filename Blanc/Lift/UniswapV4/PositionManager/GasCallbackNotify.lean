import Blanc.Lift.UniswapV4.PositionManager.GasCallbackReply

/-! The deployed subscriber notification's account check and call. -/

namespace Blanc.Lift.UniswapV4.PositionManager.GasCallback

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie)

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
  have warmGas : Gas.warmStorageReadCost ≤ s.machine.gasLeft := by
    change 100 ≤ _
    omega
  have decoded : NextOp.At ctx.code 0x334d (.plain .extcodesize) :=
    dec_plain hc (nextAt_trie (by decide +kernel))
  rw [step_of_next (r := ⟨0x334d, ctx, s⟩) decoded]
  let stk := (s.world.state.get callee.toAddress).code.size.toU256 :: S
  by_cases warm : callee.toAddress ∈ s.accessedAddresses
  · let t := (wordPost s stk 100).recordAccountRead ctx.block.rules callee.toAddress
    refine ⟨t, 100, .inl rfl, ?_, rfl, rfl, rfl, rfl⟩
    simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
      ReadRow.step, ReadTarget.pop, Machine.popToAddress, ReadPrice.quote, ReadResult.finish,
      ReadTarget.readKey, Frame.State.liftRead, Frame.State.readView, NextOp.size, access,
      warm, schedule, Machine.pop, stack, Frame.State.withMachine, Machine.chargeGas,
      safeSub, Machine.push, room, Step.ofHalt, Bool.not_true, Bool.false_eq_true,
      pragueGasSchedule, Nat.add_zero, warmGas, ↓reduceIte]
    rfl
  · let t := Frame.State.recordAccountRead ctx.block.rules callee.toAddress
      ((wordPost s stk 2600).addAccessedAddress callee.toAddress)
    refine ⟨t, 2600, .inr rfl, ?_, rfl, rfl, rfl, rfl⟩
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
  exact ⟨rfl, rfl, ready.world, G' - (c + 2657), charge, by omega, by omega, bounded,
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
  rintro r ⟨callPC, callContext, world, available, charge, low, high, charged, left, spawn⟩
  change G ≤ G' at lower
  change G' ≤ G + 2000 at upper
  change G' - 5362 ≤ available at low
  change available ≤ G' + 2500 - 5362 at high
  have budgetLow : G - 5362 ≤ available := (Nat.sub_le_sub_right lower 5362).trans low
  have ceiling : G' + 2500 ≤ G + 4500 := by
    simpa only [Nat.add_assoc] using Nat.add_le_add_right upper 2500
  have budgetHigh : available ≤ G + 4500 - 5362 := high.trans (Nat.sub_le_sub_right ceiling 5362)
  exact ⟨callPC, callContext, world, available, charge, budgetLow, budgetHigh, charged, left, spawn⟩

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

end Blanc.Lift.UniswapV4.PositionManager.GasCallback
