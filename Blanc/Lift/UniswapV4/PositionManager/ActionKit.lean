import Blanc.Lift.UniswapV4.PositionManager.HandlerEntry

/-! # Walking the action loop's non-handler actions: the kit

Row B2f of goal `blanc-uniswap-line-v1`. The nine actions that are not liquidity handlers (settle,
take, close, clear, sweep, wrap, unwrap and the pairs) store nothing and call the manager, tokens,
`Permit2` and `WETH`. Their walks carry a valid free-memory pointer (`FmpOk`) through every helper,
and show of each `CALL` that its data's first byte is neither `modifyLiquidity`'s (`0x5a`) nor
`unlock`'s (`0x48`). This module holds what those walks share:

* `FnSpec F S C body n m pre`: a helper's walk from its entry, with `n` arguments (satisfying
  `pre`) above the return address, a valid free-memory pointer in and out, and `m` results.
* `SendsSafe C`: the obligation on spawns whose data's first byte is neither `0x5a` nor `0x48`;
  `Ahead.callSafe` passes a `CALL` whose input window starts at such a byte (or is empty),
  `Ahead.staticcallC` a `STATICCALL` for a `C` that admits static spawns.
* the masks of the helpers crossed without a walk (`actQuiet`, `actMem`, `actClosed`), and steps
  the shared set lacks (`ADDRESS`, `BALANCE`, `SELFBALANCE`), the allocator (`allocA`).
-/

namespace Blanc.Lift.UniswapV4.PositionManager.ActionKit

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerEntry

/-! ### Masks -/

/-- Helpers with neither a store nor a message. -/
def actQuiet : List Bool :=
  (List.range cert.prog.length).map
    [2, 34, 35, 36, 37, 40, 41, 139, 140, 142, 150, 184, 220, 231, 243, 252, 253, 267, 271, 273,
      275, 277, 282, 288, 293, 306].contains

theorem actQuiet_checked : entriesAheadQuiet cert.prog actQuiet = true := by decide +kernel

/-- Helpers whose returning paths write no memory. -/
def actMem : List Bool :=
  (List.range cert.prog.length).map
    [2, 34, 35, 36, 37, 40, 41, 139, 142, 150, 184, 220, 243, 252, 267, 273, 275, 277, 282, 293].contains

theorem actMem_checked : entriesNoMemWriteOnRet cert.prog actMem = true := by decide +kernel

/-- Helpers that halt in their frame (the reverts). -/
def actClosed : List Bool :=
  (List.range cert.prog.length).map [6, 35, 116, 140, 220, 231, 253, 271, 293, 306].contains

theorem actClosed_checked : entriesAheadClosed cert.prog actQuiet actClosed = true := by decide +kernel

private theorem entry_quiet {k : Nat} {g : SFunc} (hmk : actQuiet.getD k false = true)
    (hg : cert.prog[k]? = some g) : g.aheadQuiet actQuiet = true := by
  have hent := actQuiet_checked
  unfold entriesAheadQuiet at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < cert.prog.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

/-! ### Specs -/

/-- **A helper's walk**: from a node running `body` in `F`'s context, with `args ++ ret :: rest` on
the stack (`n` arguments satisfying `pre`) and a valid free-memory pointer, every store and spawn ahead satisfies
`S` and `C`, provided this holds from the return node on; the return node sees `m` results above
`rest` and a valid free-memory pointer. -/
def FnSpec (F : Frame.Run.Node) (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop)
    (body : SFunc) (n m : Nat) (pre : List U256 → Prop) : Prop :=
  ∀ (nd : Frame.Run.Node) (ek : Option Frame.Run.Node) (M : Memory) (args : List U256) (ret : U256)
    (rest : List U256), args.length = n → pre args → FmpOk M →
    SFunc.RunPrefix cert nd body ek → nd.start.context = F.start.context →
    nd.start.state.stack = args ++ ret :: rest → nd.start.state.memory.ByteEq M →
    (∀ mid (M' : Memory) (outs : List U256), ek = some mid → mid.start.context = F.start.context →
      outs.length = m → mid.start.state.stack = outs ++ rest → mid.start.state.memory.ByteEq M' →
      FmpOk M' → Ahead F S C mid none) →
    Ahead F S C nd ek

/-- **The obligation on calls the actions make**: a spawn whose data's first byte (zero when it is
empty) is neither `modifyLiquidity`'s `0x5a` nor `unlock`'s `0x48`. -/
def SendsSafe (C : Frame.Run.Node → Spawn → Prop) : Prop :=
  ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 ≠ 0x5a →
    s.child.message.context.calldata.headD 0 ≠ 0x48 → C x s

/-- A first byte that is neither `0x5a` nor `0x48`. -/
def SafeHead (b : UInt8) : Prop := b ≠ 0x5a ∧ b ≠ 0x48

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
  {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}

/-- **Pass a `CALL` whose input starts with a safe byte**, or is empty. -/
theorem Ahead.callSafe {ctx : CallContext} {mem : Memory} {gas target value ii size oi os : U256}
    {rest : List U256} (hn : ctx.block.rules.stateGas = none) (safe : SendsSafe C)
    (run : SFunc.RunPrefix c nd (.next (.message .call) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (head : size.toNat = 0 ∨ SafeHead (mem.byteAt ii.toNat))
    (k : ∀ nx (flag : U256) (bytes : Bytes), SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = flag :: rest → bytes.length ≤ os.toNat →
      nx.start.state.memory.ByteEq (mem.write oi.toNat bytes) → Ahead F S C nx endN) :
    Ahead F S C nd endN := by
  refine Ahead.call hn run hc hst hm ?_ k
  intro s sp data
  have first : s.child.message.context.calldata.headD 0 =
      if size.toNat = 0 then 0 else mem.byteAt ii.toNat := by
    rw [data, Memory.read_headD]
  rcases head with zero | ⟨h1, h2⟩
  · rw [zero] at first; simp only [↓reduceIte] at first
    exact safe _ s sp (by rw [first]; decide) (by rw [first]; decide)
  · refine safe _ s sp ?_ ?_ <;> rw [first] <;> split
    all_goals first | decide | assumption

/-- **Pass a `STATICCALL` whose input starts with a safe byte**, or is empty: the spawn meets `C`
by `SendsSafe`, static or not. -/
theorem Ahead.staticcallSafe {ctx : CallContext} {mem : Memory} {gas target ii size oi os : U256}
    {rest : List U256} (hn : ctx.block.rules.stateGas = none) (safe : SendsSafe C)
    (run : SFunc.RunPrefix c nd (.next (.message .staticcall) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (head : size.toNat = 0 ∨ SafeHead (mem.byteAt ii.toNat))
    (k : ∀ nx (flag : U256) (bytes : Bytes), SFunc.RunPrefix c nx f endN →
      nx.start.context = ctx → nx.start.state.stack = flag :: rest → bytes.length ≤ os.toNat →
      nx.start.state.memory.ByteEq (mem.write oi.toNat bytes) → Ahead F S C nx endN) :
    Ahead F S C nd endN := by
  refine Ahead.staticcall hn run hc hst hm ?_ k
  intro s sp data
  have first : s.child.message.context.calldata.headD 0 =
      if size.toNat = 0 then 0 else mem.byteAt ii.toNat := by
    rw [data, Memory.read_headD]
  rcases head with zero | ⟨h1, h2⟩
  · rw [zero] at first; simp only [↓reduceIte] at first
    exact safe _ s sp (by rw [first]; decide) (by rw [first]; decide)
  · refine safe _ s sp ?_ ?_ <;> rw [first] <;> split
    all_goals first | decide | assumption

/-- Pass a `STATICCALL` whose spawn `C` admits because it is static. -/
theorem Ahead.staticcallC {ctx : CallContext} {mem : Memory} {gas target ii size oi os : U256}
    {rest : List U256} (hn : ctx.block.rules.stateGas = none)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s)
    (run : SFunc.RunPrefix c nd (.next (.message .staticcall) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx (flag : U256) (bytes : Bytes), SFunc.RunPrefix c nx f endN →
      nx.start.context = ctx → nx.start.state.stack = flag :: rest → bytes.length ≤ os.toNat →
      nx.start.state.memory.ByteEq (mem.write oi.toNat bytes) → Ahead F S C nx endN) :
    Ahead F S C nd endN := by
  have hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .staticcall)) := by
    cases run with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  refine Ahead.staticcall hn run hc hst hm (fun s sp _ => hC _ s ?_) k
  obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hop sp
  exact staticcall_spawn_static hst (by rw [hc]; exact hn) actual

/-- **Cross a quiet helper that writes no memory** on its returning paths (the masks of this
module). -/
theorem Ahead.callKeepA {idx : Nat} {g : SFunc} {e : Entry} {ctx : CallContext} {M : Memory}
    {d : U256} {rest : List U256} (found : cert.prog[idx]? = some g)
    (entry : cert.entries[idx]? = some e) (hq : actQuiet.getD idx false = true)
    (hmk : actMem.getD idx false = true)
    (run : SFunc.RunPrefix cert nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (out : List U256), out.length = e.rets → mid.start.context = ctx →
      mid.start.state.stack = out ++ rest.drop e.frame.length → mid.start.state.memory.ByteEq M →
      SFunc.RunPrefix cert mid f endN → Ahead F S C mid endN) :
    Ahead F S C nd endN := by
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := Ahead F S C) hop rfl (by intro h; cases h) hpn
  | callHalt d hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans found)
    exact SpineStep.step (R := Ahead F S C) hop rfl (by intro h; cases h) next
      (subrun.ahead_of_quiet actQuiet_checked (entry_quiet hq found) (fun _ h => by cases h))
  | @callRet _ nx mid _ e' _ _ _ d he hg hop next burn subrun hstack cont =>
    cases Option.some.inj (hg.symm.trans found)
    cases Option.some.inj (he.symm.trans entry)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    have enterStack : nx.start.state.stack = rest := (List.cons.inj st).2.symm
    obtain ⟨out, len, stack⟩ := hstack
    rw [enterStack] at stack
    have midCtx := subrun.end_context.1.trans ((parentNext_context next).1.trans hc)
    have enterMem : nx.start.state.memory.ByteEq M := byteEq_of_eq burn.memory_eq hm
    have midMem : mid.start.state.memory.ByteEq M := fun j =>
      ((subrun.toSpine.noMemWriteOnRet_of_entry actMem_checked hmk found) j).trans (enterMem j)
    exact SpineStep.step (R := Ahead F S C) hop rfl (by intro h; cases h) next
      (show Ahead F S C nx (some mid) from
        subrun.ahead_of_quiet actQuiet_checked (entry_quiet hq found) (fun _ h => by
          cases Option.some.inj h
          exact k mid out len midCtx stack midMem cont))

/-- A run of a helper that halts in its frame (`actClosed`) satisfies `Ahead`. -/
theorem Ahead.closedA {g : SFunc} (hs : SFunc.RunPrefix cert nd g endN)
    (hg : g.aheadClosed actQuiet actClosed = true) : Ahead F S C nd endN :=
  hs.ahead_of_closed actQuiet_checked actClosed_checked hg

end

/-! ### Steps the shared set lacks -/

/-- `BALANCE` pushes one word in place of its operand and keeps memory and world. -/
theorem step_balance {ctx : CallContext} {s s' : Frame.State} {a : U256} {rest : List U256}
    (hs : s.stack = a :: rest) (run : NextOp.Run ctx s (.plain .balance) s') :
    ∃ v, s'.stack = v :: rest ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftRead] at h
  split at h
  · cases h
  · rename_i m t hm
    cases h
    obtain ⟨-, key, m1, hpop, -, -, -, hdone⟩ := ReadRow.step_ok hm
    simp only [ReadTarget.pop, Machine.popToAddress] at hpop
    split at hpop
    · cases hpop
    rename_i x m' hp
    cases hpop
    obtain ⟨rest', hs', rfl⟩ := InstructionStep.pop_eq_ok hp
    obtain ⟨_, _, hm1⟩ := hdone
    have hkeeps := Frame.State.applyReadTouch_keeps ctx.block.rules t (s.withMachine m)
    refine ⟨(s.readView.world.state.get x.toAddress).balance, ?_, ?_, hkeeps.2.1⟩
    · rw [Frame.State.stack, hkeeps.1, Frame.State.withMachine_machine, hm1]
      have hs1 : s.stack = x :: rest' := hs'
      rw [hs] at hs1
      rw [(List.cons.inj hs1).2]
    · rw [Frame.State.memory, hkeeps.1, Frame.State.withMachine_machine, hm1]

/-- `SELFBALANCE` pushes one word and keeps memory and world. -/
theorem step_selfbalance {ctx : CallContext} {s s' : Frame.State}
    (run : NextOp.Run ctx s (.plain .selfbalance) s') :
    ∃ v, s'.stack = v :: s.stack ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftRead] at h
  split at h
  · cases h
  · rename_i m t hm
    cases h
    obtain ⟨-, key, m1, hpop, -, -, -, hdone⟩ := ReadRow.step_ok hm
    simp only [ReadTarget.pop] at hpop
    cases hpop
    obtain ⟨_, _, hm1⟩ := hdone
    have hkeeps := Frame.State.applyReadTouch_keeps ctx.block.rules t (s.withMachine m)
    refine ⟨(s.readView.world.state.get ctx.recipient).balance, ?_, ?_, hkeeps.2.1⟩
    · rw [Frame.State.stack, hkeeps.1, Frame.State.withMachine_machine, hm1]
    · rw [Frame.State.memory, hkeeps.1, Frame.State.withMachine_machine, hm1]

section

variable {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : SpineStep R] [cutR : SpineCut R]
  {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
  {ctx : CallContext} {mem : Memory} {W : World}

theorem cpsPre_balance {a : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .balance) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = a :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx (v : U256), SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨v, hst', hmem', hw'⟩ := step_balance hst hrun
    exact walk.step hop rfl (by intro h; cases h) hpn (k _ v hs' ((parentNext_context hpn).1.trans hctx)
      hst' (byteEq_of_eq hmem' hmem) (hw'.trans hw))

theorem cpsPre_selfbalance {st : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .selfbalance) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx (v : U256), SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = v :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨v, hst', hmem', hw'⟩ := step_selfbalance hrun
    rw [hst] at hst'
    exact walk.step hop rfl (by intro h; cases h) hpn (k _ v hs' ((parentNext_context hpn).1.trans hctx)
      hst' (byteEq_of_eq hmem' hmem) (hw'.trans hw))

theorem cpsPre_address {st : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .address) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = ctx.recipient.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → R nx endN) : R nd endN :=
  cpsPre_contextWord (by decide) (word := fun cx => cx.recipient.toU256) step_address hs hctx hst hmem hw k

end

set_option hygiene false in
/-- One step of the actions' walks: the shared set, the context and world reads it lacks. -/
macro "act_step" : tactic => `(tactic| first
  | step_spine
  | (refine cpsPre_returndatasize hs hc hst hm hw ?_; intro nx _ hs hc hst hm hw)
  | (refine cpsPre_gas hs hc hst hm hw ?_; intro nx _ hs hc hst hm hw)
  | (refine cpsPre_address hs hc hst hm hw ?_; intro nx hs hc hst hm hw)
  | (refine cpsPre_extcodesize hs hc hst hm hw ?_; intro nx _ hs hc hst hm hw)
  | (refine cpsPre_selfbalance hs hc hst hm hw ?_; intro nx _ hs hc hst hm hw)
  | (refine cpsPre_balance hs hc hst hm hw ?_; intro nx _ hs hc hst hm hw)
  | (refine cpsPre_tload hs hc hst hm hw ?_; intro nx hs hc hst hm hw))

set_option hygiene false in
/-- Walk straight-line code of the actions. -/
macro "act_walk" : tactic => `(tactic| ((repeat act_step); try simp only [List.set] at hst))

/-! ### Memory -/

/-- A call's reply window below `0x40`, or at or above `0x60`, keeps a valid free-memory pointer. -/
theorem fmpOk_reply {M : Memory} {oi os : U256} {bytes : Bytes} (fmp : FmpOk M)
    (where_ : oi.toNat + os.toNat ≤ 0x40 ∨ 0x60 ≤ oi.toNat) (len : bytes.length ≤ os.toNat) :
    FmpOk (M.write oi.toNat bytes) := by
  refine fmpOk_of_wordAt (Memory.wordAt_eq_of_agreeOn
    (Memory.agreeOn_write_of_disjoint M oi.toNat _ _ bytes ?_)) fmp
  omega

/-- The byte at `Q` survives a write strictly above it, at `Q + c` (no wrap below `2^64`). -/
theorem byteAt_write_add {M : Memory} {Q c : U256} (bs : Bytes) (hi : Q.toNat < 2 ^ 64)
    (pos : 0 < c.toNat) (hc : c.toNat < 2 ^ 64) :
    (M.write (Q + c).toNat bs).byteAt Q.toNat = M.byteAt Q.toNat := by
  apply Memory.byteAt_write_of_lt
  rw [toNat_add_small (by omega)]
  omega

/-- `byteAt_write_add` with the offset first. -/
theorem byteAt_write_add' {M : Memory} {Q c : U256} (bs : Bytes) (hi : Q.toNat < 2 ^ 64)
    (pos : 0 < c.toNat) (hc : c.toNat < 2 ^ 64) :
    (M.write (c + Q).toNat bs).byteAt Q.toNat = M.byteAt Q.toNat := by
  rw [U256.add_comm]
  exact byteAt_write_add bs hi pos hc

/-- The byte at `Q` after a word written at `Q`: the word's first byte. -/
theorem byteAt_write_word (M : Memory) (Q v : U256) :
    (M.write Q.toNat v.toBytes).byteAt Q.toNat = v.toBytes.getD 0 0 := by
  rw [Memory.byteAt_write_in (Nat.le_refl _) (by rw [U256.length_toBytes]; omega), Nat.sub_self]

/-- The simp set that reads the call data's first byte through the writes after its selector. -/
macro "head_simp" : tactic =>
  `(tactic| simp (disch := first | assumption | decide | omega) only
    [byteAt_write_add, byteAt_write_add', byteAt_write_word])

/-! ### The allocator -/

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **The allocator at `0x06ae`**: it moves the free-memory pointer from `x` to at least `x` and
below `2^64`, or reverts. -/
theorem allocA {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {x y ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_06ae_c118 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (n : U256), ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq (M.write 0x40 n.toBytes) → mid.start.state.world = W →
      x.toNat ≤ n.toNat → n.toNat < 2 ^ 64 → Ahead F S C mid none) : Ahead F S C nd ek := by
  dsimp only [t_06ae_c118] at hs
  step_spine_all
  simp only [List.set] at hst
  refine cpsPre_branchTo (R := Ahead F S C) hs hc hst hm hw ?_ ?_
  · intro nx fits hs hc hst hm hw
    clear * - k fits hs hc hst hm hw
    obtain ⟨high, wraps⟩ := PoolManager.u256_or_eq_zero_iff.mp fits
    have bound := PoolManager.toNat_lt_64_of_gtCheck_max64_eq_zero high
    have above := PoolManager.toNat_le_of_ltCheck_eq_zero wraps
    dsimp only [t_06eb_c118] at hs
    show Ahead F S C nx ek
    step_spine_all
    refine cpsPre_ret (R := Ahead F S C) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    exact k mid _ same hc hst hm hw above bound
  · intro nx g _ found hs _ _ _ _
    cases Option.some.inj (found.symm.trans (show cert.prog[6]? = some t_06a9_c6 from rfl))
    exact Ahead.closedA hs (by decide +kernel)

/-- The allocator from a valid pointer `x` (`FmpOk` after it). -/
theorem allocOk {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {x y ret : U256} {rest : List U256} (lo : 0x80 ≤ x.toNat)
    (hs : SFunc.RunPrefix cert nd t_06ae_c118 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = ctx → mid.start.state.stack = rest →
      mid.start.state.memory.ByteEq M' → FmpOk M' → Ahead F S C mid none) : Ahead F S C nd ek :=
  allocA hs hc hst hm hw fun mid n same hc hst hm _ above bound =>
    k mid _ same hc hst hm ⟨by rw [Memory.wordAt_write_self]; omega,
      by rw [Memory.wordAt_write_self]; exact bound⟩

end

end Blanc.Lift.UniswapV4.PositionManager.ActionKit
