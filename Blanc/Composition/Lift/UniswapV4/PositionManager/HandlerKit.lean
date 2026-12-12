import Blanc.Lift.AllocatedMemory
import Blanc.Composition.Lift.UniswapV4.PositionManager.SubscribeWalk

/-! # Walking the position manager's liquidity handlers: a check carried to later steps

Row B2f of goal `blanc-uniswap-line-v1`. The six liquidity handlers of the deployed position manager
(`mint`, `mintFromDeltas`, `increase`, `increaseFromDeltas`, `decrease`, `burn`) check something
once (`onlyIfApproved(msgSender(), tokenId)`, or solmate's `ALREADY_MINTED`) and then store several
words and call the manager. The integrity interface asks, of each such store or call, for a node of
the same frame at or before it where the check held, with only static calls between the two
(`CheckedBefore`). An `Ahead` walk of a handler proves its stores' and calls' obligations; this
module adds what lets it name the check's node:

* `StaticPrefix g nd`: `nd` lies on `g`'s spine and every node strictly before it from `g` that spawns
  spawns a static child. It is what the walk carries from the check's node `g`.
* `SAhead F g S C`: `Ahead F S C`, given that `g` lies on `F`'s spine and the walk has only static
  calls since `g`. It has a `SpineStep` instance, so the generic step lemmas and tactics run on it;
  `SAhead.store`, `SAhead.staticcall`, `SAhead.call` and `SAhead.enterCall` pass the operations
  a `SpineStep` walk cannot.
* `SendsSafe C`: the obligation on spawns whose data's first byte is neither `modifyLiquidity`'s
  `0x5a` nor `unlock`'s `0x48`, nor the first byte of a row entry of the position manager
  (`rowHeads`); `SAhead.staticcallSafe` passes a `STATICCALL` whose input window
  starts at such a byte (`head_simp` reads it through the writes after the selector), so a walk
  asks nothing of static spawns beyond their data.
* `EAhead F g S C`: `Ahead F S C` after the check's node `g` with calls allowed since (after a
  `CALL`, `SAhead.callE`); `EAhead.enterCall` enters a helper in that mode.
* `guardWalk`: the deployed `onlyIfApproved` check (`0x32b6`) for any spender word, walked for any
  obligations: it returns a nonzero word only if the spender passes (`GuardPass`), and it runs no
  store and no call, so it keeps the static prefix.

Contract-neutral but for the guard, which is this certificate's.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerKit

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk

/-! ### A prefix of static calls -/

/-- **From `first` to `last` the frame spawns only static children**: `last` lies on `first`'s
spine, and every node strictly before it from `first` that spawns, spawns a static child. -/
def StaticPrefix (first last : Frame.Run.Node) : Prop :=
  ∃ pre, pre ++ Frame.Run.spine last.run = Frame.Run.spine first.run ∧
    ∀ n ∈ pre, ∀ s, nodeSpawn n = some s → s.child.message.context.isStatic = true

theorem StaticPrefix.refl (n : Frame.Run.Node) : StaticPrefix n n :=
  ⟨[], rfl, fun _ h => by cases h⟩

theorem StaticPrefix.suffix {a b : Frame.Run.Node} (h : StaticPrefix a b) :
    Frame.Run.spine b.run <:+ Frame.Run.spine a.run := ⟨h.choose, h.choose_spec.1⟩

theorem StaticPrefix.mem {a b : Frame.Run.Node} (h : StaticPrefix a b) : b ∈ Frame.Run.spine a.run :=
  h.suffix.subset (spine_self_mem b)

theorem StaticPrefix.trans {a b c : Frame.Run.Node} (h : StaticPrefix a b) (k : StaticPrefix b c) :
    StaticPrefix a c := by
  obtain ⟨p, eqp, hp⟩ := h
  obtain ⟨q, eqq, hq⟩ := k
  refine ⟨p ++ q, by rw [List.append_assoc, eqq, eqp], ?_⟩
  intro n hn
  exact (List.mem_append.mp hn).elim (hp n) (hq n)

/-- One step whose node spawns only static children, if any. -/
theorem StaticPrefix.step {a b : Frame.Run.Node} (hn : a.parentNext = some b)
    (static : ∀ s, nodeSpawn a = some s → s.child.message.context.isStatic = true) : StaticPrefix a b :=
  ⟨[a], (spine_of_parentNext_some hn).symm, by
    intro n h
    cases List.mem_singleton.mp h
    exact static⟩

/-- A node whose operation is not a message spawns nothing. -/
theorem nodeSpawn_none_of_op {nd : Frame.Run.Node} {op : Op}
    (hop : nd.start.context.code.getOp nd.start.pc = some op) (nm : ∀ m, op ≠ .next (.message m)) :
    ∀ s, nodeSpawn nd = some s → s.child.message.context.isStatic = true := by
  intro s sp
  obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
  rw [hop] at hm
  exact (nm m (Option.some.inj hm)).elim

/-- A quiet prefix (no call between) is a static prefix. -/
theorem StaticPrefix.of_quiet {a b : Frame.Run.Node} (h : QuietPrefix a b) : StaticPrefix a b := by
  obtain ⟨p, eq, hp⟩ := h
  refine ⟨p, eq, fun n hn s sp => ?_⟩
  have quiet := hp n hn
  have notCall : IsCallNode n = false := by
    cases call : IsCallNode n with
    | false => rfl
    | true => rw [call, Bool.true_or] at quiet; cases quiet
  unfold IsCallNode at notCall
  unfold nodeSpawn spawnOf bare at sp
  cases hh : n.head <;> simp only [hh, reduceCtorEq, Frame.Run.Head.spawned?,
    Option.isSome_some] at sp notCall

/-! ### `Ahead` from a check's node -/

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **`Ahead` from a check's node `g`**: if `g` lies on `F`'s spine and the walk has spawned only
static children since `g`, every store and spawn ahead of `nd` meets `S` and `C`. -/
def SAhead (F g : Frame.Run.Node) (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop)
    (nd : Frame.Run.Node) (endN : Option Frame.Run.Node) : Prop :=
  Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g nd → Ahead F S C nd endN

instance : SpineStep (SAhead F g S C) where
  step {nd _ op _} hop quiet noStore next k := by
    intro loc pre
    have static : ∀ s, nodeSpawn nd = some s → s.child.message.context.isStatic = true := by
      refine nodeSpawn_none_of_op (op := op) hop ?_
      intro m h
      subst h
      cases quiet
    exact SpineStep.step (R := Ahead F S C) hop quiet noStore next
      (k loc (pre.trans (StaticPrefix.step next static)))

instance : SpineCut (SAhead F g S C) where
  cut hop quiet noStore last := fun _ _ => SpineCut.cut (R := Ahead F S C) hop quiet noStore last

/-- **Name the check's node**: from here the walk carries that it has spawned only static
children since `nd`. -/
theorem SAhead.fix {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    (h : SAhead F nd S C nd endN) : Ahead F S C nd endN :=
  fun loc => h loc (StaticPrefix.refl nd) loc

/-- **Name a later check's node, keeping the earlier one's facts**: from `r` as the check's node,
re-anchor the walk at `nd`, with `r`'s place in the frame and the static prefix from `r` to `nd` in
hand. -/
theorem SAhead.rebaseFrom {r nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    (h : Frame.Run.spine r.run <:+ Frame.Run.spine F.run → StaticPrefix r nd →
      SAhead F nd S C nd endN) : SAhead F r S C nd endN :=
  fun loc pre => SAhead.fix (h loc pre)

/-- **Forget the check's node** (before a call that may change state). -/
theorem SAhead.drop {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    (h : Ahead F S C nd endN) : SAhead F g S C nd endN :=
  fun _ _ => h

variable {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}

/-- Pass a store, proving `S` of it from the check's node. -/
theorem SAhead.store (run : SFunc.RunPrefix c nd (.next (.plain .sstore) f) endN)
    (atNode : Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g nd →
      IsSStoreNode nd → S nd)
    (k : ∀ nx, nd.parentNext = some nx →
      NextOp.Run nd.start.context nd.start.state (.plain .sstore) nx.start.state →
      SFunc.RunPrefix c nx f endN → SAhead F g S C nx endN) : SAhead F g S C nd endN := by
  intro loc pre
  have hop : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .sstore)) := by
    cases run with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  refine Ahead.store run (atNode loc pre) ?_
  intro nx hn hr hs
  exact k nx hn hr hs loc (pre.trans (StaticPrefix.step hn (nodeSpawn_none_of_op hop (by
    intro m h; cases h))))

/-- Pass a `STATICCALL`, keeping the check's node: its child is static. -/
theorem SAhead.staticcall {ctx : CallContext} {mem : Memory} {gas target ii size oi os : U256}
    {rest : List U256} (hn : ctx.block.rules.stateGas = none)
    (run : SFunc.RunPrefix c nd (.next (.message .staticcall) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (atNode : ∀ s, nodeSpawn nd = some s →
      s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 → C nd s)
    (k : ∀ nx (flag : U256) (bytes : Bytes), nd.parentNext = some nx → SFunc.RunPrefix c nx f endN →
      nx.start.context = ctx → nx.start.state.stack = flag :: rest → bytes.length ≤ os.toNat →
      nx.start.state.memory.ByteEq (mem.write oi.toNat bytes) → SAhead F g S C nx endN) :
    SAhead F g S C nd endN := by
  intro loc pre
  have hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .staticcall)) := by
    cases run with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  have static : ∀ s, nodeSpawn nd = some s → s.child.message.context.isStatic = true := by
    intro s sp
    obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hop sp
    exact staticcall_spawn_static hst (by rw [hc]; exact hn) actual
  have hn' : nd.start.context.block.rules.stateGas = none := by rw [hc]; exact hn
  refine Ahead.message run ?_ ?_
  · intro s sp
    obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hop sp
    have data := (message_step_spawn_eq_of_staticcall hst hn' actual).2.2.2.2.1
    exact atNode s sp (data.trans (Memory.read_eq_of_agreeOn (hm.agreeOn _ _)))
  · intro nx next step tail'
    obtain ⟨⟨flag, stack⟩, bytes, len, memory⟩ := NextOp.staticcall_run_effects hst step
    exact k nx flag bytes next tail' ((parentNext_context next).1.trans hc) stack len
      (byteEq_of_eq memory (byteEq_write (fun j => (Memory.byteAt_extends _ _ j).trans (hm j)) _ _))
      loc (pre.trans (StaticPrefix.step next static))

/-- **The first bytes of the position manager's own row entries**: the first byte of each selector
that a row of the integrity frame rules licenses (`approve` `0x09`, `setApprovalForAll` `0xa2`,
`revokeNonce` `0x05`, `permit` `0x0f`, `permitForAll` `0x3a`, `transferFrom` `0x23`, the two
`safeTransferFrom` `0x42` and `0xb8`, `subscribe` `0x2b`, `unsubscribe` `0xad`, `modifyLiquidities`
`0xdd`, `modifyLiquiditiesWithoutUnlock` `0x4a`, `unlockCallback` `0x91`, `multicall` `0xac`). A
call whose data begins with none of them sends the position manager no row's entry (F2, H-self). -/
def rowHeads : List UInt8 :=
  [0x09, 0xa2, 0x05, 0x0f, 0x3a, 0x23, 0x42, 0xb8, 0x2b, 0xad, 0xdd, 0x4a, 0x91, 0xac]

/-- **The obligation on calls whose data cannot carry `modifyLiquidity`, `unlock` or a row's
entry**: a spawn whose data's first byte (zero when it is empty) is neither `modifyLiquidity`'s
`0x5a` nor `unlock`'s `0x48`, nor in `rowHeads`. -/
def SendsSafe (C : Frame.Run.Node → Spawn → Prop) : Prop :=
  ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 ≠ 0x5a →
    s.child.message.context.calldata.headD 0 ≠ 0x48 →
    s.child.message.context.calldata.headD 0 ∉ rowHeads → C x s

/-- A first byte that is neither `0x5a` nor `0x48`, nor in `rowHeads`. -/
def SafeHead (b : UInt8) : Prop := b ≠ 0x5a ∧ b ≠ 0x48 ∧ b ∉ rowHeads

/-- **A spawn whose data is a memory window starting at a safe byte**, or empty, meets `C`. -/
theorem SendsSafe.of_window {x : Frame.Run.Node} {s : Spawn} {mem : Memory} {ii size : U256}
    (safe : SendsSafe C) (sp : nodeSpawn x = some s)
    (data : s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1)
    (head : size.toNat = 0 ∨ SafeHead (mem.byteAt ii.toNat)) : C x s := by
  have first : s.child.message.context.calldata.headD 0 =
      if size.toNat = 0 then 0 else mem.byteAt ii.toNat := by
    rw [data, Memory.read_headD]
  rcases head with zero | ⟨h1, h2, h3⟩
  · rw [zero] at first; simp only [↓reduceIte] at first
    exact safe _ s sp (by rw [first]; decide) (by rw [first]; decide) (by rw [first]; decide)
  · refine safe _ s sp ?_ ?_ ?_ <;> rw [first] <;> split
    all_goals first | decide | assumption

/-- **Pass a `STATICCALL` whose input starts with a safe byte**, or is empty, keeping the check's
node: the spawn meets `C` by `SendsSafe`. -/
theorem SAhead.staticcallSafe {ctx : CallContext} {mem : Memory} {gas target ii size oi os : U256}
    {rest : List U256} (hn : ctx.block.rules.stateGas = none) (safe : SendsSafe C)
    (run : SFunc.RunPrefix c nd (.next (.message .staticcall) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (head : size.toNat = 0 ∨ SafeHead (mem.byteAt ii.toNat))
    (k : ∀ nx (flag : U256) (bytes : Bytes), SFunc.RunPrefix c nx f endN →
      nx.start.context = ctx → nx.start.state.stack = flag :: rest → bytes.length ≤ os.toNat →
      nx.start.state.memory.ByteEq (mem.write oi.toNat bytes) → SAhead F g S C nx endN) :
    SAhead F g S C nd endN :=
  SAhead.staticcall hn run hc hst hm (fun _ sp data => safe.of_window sp data head)
    (fun nx flag bytes _ => k nx flag bytes)

/-- The continuation of a `JUMP` is at the popped target. -/
theorem jump_target_pc {nd nx : Frame.Run.Node} {d : U256} {rest : List U256}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.jump .jump))
    (next : nd.parentNext = some nx) (hst : nd.start.state.stack = d :: rest) :
    nx.start.pc = d.toNat := by
  obtain ⟨r', step, pc, -⟩ := parentNext_jumpOp hop next
  exact pc.symm.trans (jump_run hst step).1

/-- Enter an internal helper, keeping the check's node; the helper's body is walked from it too.
The helper's first node is at the jump's target. -/
theorem SAhead.enterCall {idx : Nat} {gf : SFunc} {ctx : CallContext} {mem : Memory} {W : World}
    {d : U256} {rest : List U256} (found : c.prog[idx]? = some gf)
    (run : SFunc.RunPrefix c nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx ek, nd.parentNext = some nx → nx.start.pc = d.toNat → SFunc.RunPrefix c nx gf ek →
      nx.start.context = ctx → nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → (∀ mid, ek = some mid → SFunc.RunPrefix c mid f endN) →
      SAhead F g S C nx ek) :
    SAhead F g S C nd endN := by
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := SAhead F g S C) hop rfl (by intro h; cases h) hpn
  | callHalt d' hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact SpineStep.step (R := SAhead F g S C) hop rfl (by intro h; cases h) next
      (k _ none next (jump_target_pc hop next hst) subrun ((parentNext_context next).1.trans hc)
        (List.cons.inj st).2.symm (byteEq_of_eq burn.memory_eq hm) (burn.world_eq.trans hw)
        (fun _ h => by cases h))
  | @callRet _ nx mid _ e _ _ _ d' _ hg hop next burn subrun _ cont =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact SpineStep.step (R := SAhead F g S C) hop rfl (by intro h; cases h) next
      (k nx (some mid) next (jump_target_pc hop next hst) subrun ((parentNext_context next).1.trans hc)
        (List.cons.inj st).2.symm (byteEq_of_eq burn.memory_eq hm) (burn.world_eq.trans hw)
        (fun _ h => by cases Option.some.inj h; exact cont))

/-- A region that halts in its frame with neither stores nor messages, from the check's node. -/
theorem SAhead.closed {quiet closed : List Bool} (hq : entriesAheadQuiet c.prog quiet = true)
    (hent : entriesAheadClosed c.prog quiet closed = true)
    (hs : SFunc.RunPrefix c nd f endN) (hf : f.aheadClosed quiet closed = true) :
    SAhead F g S C nd endN :=
  SAhead.drop (hs.ahead_of_closed hq hent hf)

/-- Pass a hash whose input the walk knows; the input is among the frame's hashed inputs. -/
theorem SAhead.hashInput {i len : U256} {rest : List U256} {mem : Memory}
    (run : SFunc.RunPrefix c nd (.next (.plain .keccak256) f) endN)
    (stack : nd.start.state.stack = i :: len :: rest) (memory : nd.start.state.memory.ByteEq mem)
    (k : (mem.read i.toNat len.toNat).1 ∈ (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)) →
      SAhead F g S C nd endN) : SAhead F g S C nd endN :=
  fun loc pre => Ahead.hashInput run stack memory (fun seen => k seen loc pre)

/-- Walk a mapping hash from the check's node, exposing its digest and its recorded input. -/
theorem SAhead.mappingHash {ctx : CallContext} {mem : Memory} {W : World}
    {key base : U256} {rest : List U256}
    (run : SFunc.RunPrefix c nd (.next (.plain .keccak256) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = 0 :: 64 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (input : (mem.read 0 64).1 = key.toBytes ++ base.toBytes)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = keccakTwoWords key base :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W →
      key.toBytes ++ base.toBytes ∈ (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)) →
      SAhead F g S C nx endN) : SAhead F g S C nd endN := by
  refine SAhead.hashInput run hst hm ?_
  intro observed
  change (mem.read 0 64).1 ∈ _ at observed
  rw [input] at observed
  refine cpsPre_keccak256 (R := SAhead F g S C) run hc hst hm hw ?_
  intro nx next cx stack memory world
  change nx.start.state.stack = keccakBytes (mem.read 0 64).1 :: rest at stack
  rw [input] at stack
  exact k nx next cx stack memory world observed

end

/-! ### A call's first byte through the writes after its selector -/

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

/-! ### The deployed `onlyIfApproved` check, for any spender -/

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **The deployed `onlyIfApproved` check passes for spender `sp` in world `W`**, with the words it
read hashed by the frame: `sp` is the token's owner; or its approved address; or the owner's
operator word for `sp` has a nonzero low byte. (`SubscribeWalk.GuardRead` is the case of the
frame's sender.) -/
def GuardPass (F : Frame.Run.Node) (W : World) (sp : Address) (token : U256) : Prop :=
  token.toBytes ++ (2 : U256).toBytes ∈ hashed F ∧
    (sp = loadedOwner F.start.context W token ∨
      (token.toBytes ++ (4 : U256).toBytes ∈ hashed F ∧
        sp = (word F.start.context W (keccakTwoWords token 4)).toAddress) ∨
      ((loadedOwner F.start.context W token).toU256.toBytes ++ (5 : U256).toBytes ∈ hashed F ∧
        sp.toU256.toBytes ++
            (keccakTwoWords (loadedOwner F.start.context W token).toU256 5).toBytes ∈ hashed F ∧
        (word F.start.context W (keccakTwoWords sp.toU256
          (keccakTwoWords (loadedOwner F.start.context W token).toU256 5))).and 0xff ≠ 0))

/-- The owner read at `0x2648` hashes `(token, 2)`, loads the owner and reverts if it is zero; it
runs no store and no call. Its return hands on that the loaded owner is not zero. -/
theorem ownerReadSZ {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {tok ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_2648_c137 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = tok :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = (loadedOwner ctx W tok).toU256 :: rest → mid.start.state.memory.ByteEq M' →
      mid.start.state.world = W → tok.toBytes ++ (2 : U256).toBytes ∈ hashed F →
      (loadedOwner ctx W tok).toU256 ≠ 0 →
      (FmpOk M → FmpOk M') → AllocatedMemoryKept M M' → SAhead F g S C mid none) : SAhead F g S C nd ek := by
  dsimp only [t_2648_c137] at hs
  iterate 13 step_spine
  apply SAhead.mappingHash hs hc hst hm hw (readMapping _ _ _)
  intro nx hs hc hst hm hw seen
  show SAhead F g S C nx ek
  step_spine_all
  simp only [List.set] at hst
  rw [wordMask] at hst
  refine SAhead.enterCall (show cert.prog[209]? = some t_25e3_c209 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  dsimp only [t_25e3_c209] at hs
  step_spine_all
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx hz hs hc hst hm hw
    have owner : (loadedOwner ctx W tok).toU256 ≠ 0 :=
      U256.eqCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp hz))
    show SAhead F g S C nx ek'
    dsimp only [t_25e9_c209] at hs
    refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    have hs := cont mid same
    show SAhead F g S C mid ek
    dsimp only [t_02b5_c137] at hs
    step_spine_all
    refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [32]).toNat = 32 from rfl] at hm
    exact k mid _ same hc hst hm hw seen owner (fun f => f.scratch _ _)
      ((AllocatedMemoryKept.scratch (by decide)).trans (AllocatedMemoryKept.scratch (by decide)))
  · intro nx _ hs _ _ _ _
    show SAhead F g S C nx ek'
    exact SAhead.closed quiet_checked closed_checked hs (by decide +kernel)

/-- The owner read at `0x2648` (`ownerReadSZ` without the owner's being nonzero). -/
theorem ownerReadS {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {ctx : CallContext} {M : Memory}
    {W : World} {tok ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_2648_c137 ek) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = tok :: ret :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = ctx →
      mid.start.state.stack = (loadedOwner ctx W tok).toU256 :: rest → mid.start.state.memory.ByteEq M' →
      mid.start.state.world = W → tok.toBytes ++ (2 : U256).toBytes ∈ hashed F →
      (FmpOk M → FmpOk M') → SAhead F g S C mid none) : SAhead F g S C nd ek :=
  ownerReadSZ hs hc hst hm hw fun mid M' same hc hst hm hw seen _ f _ => k mid M' same hc hst hm hw seen f

/-- **The deployed `onlyIfApproved` check at `0x32b6`, for the spender word `L`**: it returns a word
that is nonzero only if `L`'s address passes for the token in the world it ran in, with the words
it read hashed; it runs no store and no call. -/
theorem guardWalkZ {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {L tok ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_32b6_c167 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = L :: tok :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (v : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = v :: rest → mid.start.state.memory.ByteEq M' →
      mid.start.state.world = W → (v ≠ 0 → GuardPass F W L.toAddress tok) →
      (loadedOwner F.start.context W tok).toU256 ≠ 0 →
      (FmpOk M → FmpOk M') → SAhead F g S C mid none) : SAhead F g S C nd ek := by
  dsimp only [t_32b6_c167] at hs
  step_spine_all
  refine SAhead.enterCall (show cert.prog[137]? = some t_2648_c137 from rfl) hs hc hst hm hw ?_
  intro nx ek' _ _ hs hc hst hm hw cont
  refine ownerReadSZ hs hc hst hm hw ?_
  intro mid M1 same hc hst hm hw seen2 owner fm1 _
  have hs := cont mid same
  show SAhead F g S C mid ek
  dsimp only [t_32c7_c167] at hs
  step_spine_all
  rw [callerMask, wordMask] at hst
  simp only [List.set] at hst
  refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx owns hs hc hst hm hw
    show SAhead F g S C nx ek
    dsimp only [t_32de_c33] at hs
    step_spine_all
    refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      show SAhead F g S C nx ek
      dsimp only [t_32e6_c33] at hs
      step_spine_all
      refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
      intro mid same hc hst hm hw
      refine k mid _ M1 same hc hst hm hw (fun pass => ⟨seen2, Or.inl ?_⟩) owner fm1
      have h := U256.eqCheck_ne_zero_iff.mp pass
      simpa only [toAddress_toU256] using congrArg U256.toAddress h
    · intro nx fails _ _ _ _ _
      exact absurd owns fails
  · intro nx _ hs hc hst hm hw
    show SAhead F g S C nx ek
    dsimp only [t_332a_c167] at hs
    iterate 17 step_spine
    simp only [List.set] at hst
    apply SAhead.mappingHash hs hc hst hm hw (readMapping _ _ _)
    intro nx hs hc hst hm hw seen4
    show SAhead F g S C nx ek
    step_spine_all
    rw [wordMask] at hst
    simp only [List.set] at hst
    refine cpsPre_jump (show cert.prog[33]? = some t_32de_c33 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    show SAhead F g S C nx ek
    dsimp only [t_32de_c33] at hs
    step_spine_all
    rw [show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [32]).toNat = 32 from rfl] at hm
    refine cpsPre_branch (R := SAhead F g S C) hs hc hst hm hw ?_ ?_
    · intro nx _ hs hc hst hm hw
      show SAhead F g S C nx ek
      dsimp only [t_32e6_c33] at hs
      step_spine_all
      refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
      intro mid same hc hst hm hw
      refine k mid _ _ same hc hst hm hw (fun pass => ⟨seen2, Or.inr (Or.inl ⟨seen4, ?_⟩)⟩) owner
        (fun f => (fm1 f).scratch _ _)
      have h := congrArg U256.toAddress (U256.eqCheck_ne_zero_iff.mp pass)
      simp only [toAddress_toU256] at h
      exact h.symm
    · intro nx denied hs hc hst hm hw
      show SAhead F g S C nx ek
      dsimp only [t_32ea_c33] at hs
      step_spine_all
      simp only [List.set] at hst
      refine SAhead.enterCall (show cert.prog[137]? = some t_2648_c137 from rfl) hs hc hst hm hw ?_
      intro nx ek' _ _ hs hc hst hm hw cont
      refine ownerReadS hs hc hst hm hw ?_
      intro mid M2 same hc hst hm hw _ fm2
      have hs := cont mid same
      show SAhead F g S C mid ek
      dsimp only [t_3303_c33] at hs
      iterate 9 step_spine
      apply SAhead.mappingHash hs hc hst hm hw (readMapping _ _ _)
      intro nx hs hc hst hm hw seen5
      show SAhead F g S C nx ek
      iterate 13 step_spine
      apply SAhead.mappingHash hs hc hst hm hw (readMapping _ _ _)
      intro nx hs hc hst hm hw seenC
      show SAhead F g S C nx ek
      step_spine_all
      simp only [callerMask, stackAddressMask, List.set] at seen5 seenC hst hm
      refine cpsPre_jump (show cert.prog[138]? = some t_3325_c138 from rfl) hs hc hst hm hw ?_
      intro nx hs hc hst hm hw
      show SAhead F g S C nx ek
      dsimp only [t_3325_c138] at hs
      step_spine_all
      refine cpsPre_ret (R := SAhead F g S C) hs hc hst hm hw ?_
      intro mid same hc hst hm hw
      rw [show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [32]).toNat = 32 from rfl] at hm
      refine k mid _ _ same hc hst hm hw
        (fun pass => ⟨seen2, Or.inr (Or.inr ⟨seen5, seenC, pass⟩)⟩) owner
        (fun f => ((fm2 ((fm1 f).scratch _ _)).scratch _ _).scratch _ _)


/-- **The deployed `onlyIfApproved` check at `0x32b6`** (`guardWalkZ` without the owner's being
nonzero). -/
theorem guardWalk {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {W : World} {L tok ret : U256} {rest : List U256}
    (hs : SFunc.RunPrefix cert nd t_32b6_c167 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = L :: tok :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (v : U256) (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = v :: rest → mid.start.state.memory.ByteEq M' →
      mid.start.state.world = W → (v ≠ 0 → GuardPass F W L.toAddress tok) →
      (FmpOk M → FmpOk M') → SAhead F g S C mid none) : SAhead F g S C nd ek :=
  guardWalkZ hs hc hst hm hw fun mid v M' same hc hst hm hw pass _ f => k mid v M' same hc hst hm hw pass f

end

/-! ### Regions whose only messages are static calls -/

/-- A `STATICCALL` that spawns spawns a static child, whatever the stack (a short stack spawns
nothing). -/
theorem staticcall_static_of_spawn {ctx : CallContext} {s : Frame.State} {child : Frame}
    {pending : Pending} (hn : ctx.block.rules.stateGas = none)
    (hsp : MessageOp.step ctx s .staticcall = .spawn child pending) :
    child.message.context.isStatic = true := by
  rcases hs : s.stack with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, rest⟩⟩⟩⟩⟩⟩
  case cons.cons.cons.cons.cons.cons => exact staticcall_spawn_static hs hn hsp
  all_goals
    rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
    change operands = _ at hs
    subst operands
    simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
      Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
      Machine.popToAddress, Machine.pop, Frame.State.withMachine, MessageOp.Outcome.ofExcept,
      reduceCtorEq] at hsp

/-- Decides conservatively that every path through `f` runs no `SSTORE` and no message operation
but `STATICCALL`, through entries in `mask`. -/
def _root_.Blanc.Lift.SFunc.staticOnly (mask : List Bool) : SFunc → Bool
  | .next (.message .staticcall) f => f.staticOnly mask
  | .next (.message _) _ => false
  | .next n f => !nextOpIsSStore n && f.staticOnly mask
  | .pcAt _ f => f.staticOnly mask
  | .dest f => f.staticOnly mask
  | .branch f g => f.staticOnly mask && g.staticOnly mask
  | .branchTo f k => f.staticOnly mask && mask.getD k false
  | .jump k => mask.getD k false
  | .callNext k f => mask.getD k false && f.staticOnly mask
  | .last _ => true
  | .ret => true
  | .undefined => true

/-- Checks that `mask` marks entries closed under calls and jumps whose only messages are static
calls and which store nothing. -/
def entriesStaticOnly (fs : List SFunc) (mask : List Bool) : Bool :=
  mask.length == fs.length &&
    (List.range fs.length).all fun k => !mask.getD k false || (fs[k]?.elim false (SFunc.staticOnly mask))

theorem entry_staticOnly {fs : List SFunc} {mask : List Bool} {k : Nat} {g : SFunc}
    (hent : entriesStaticOnly fs mask = true) (hmk : mask.getD k false = true)
    (hg : fs[k]? = some g) : g.staticOnly mask = true := by
  unfold entriesStaticOnly at hent
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at hent
  have hk : k < fs.length := (List.getElem?_eq_some_iff.mp hg).1
  rcases hent.2 k hk with hfalse | hok
  · rw [hmk] at hfalse; cases hfalse
  · simp only [hg, Option.elim_some] at hok
    exact hok

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- The head operation of a static-only tree is no store, and a static call if it is a message. -/
private theorem headOp_staticOnly {mask : List Bool} {f : SFunc} (hf : f.staticOnly mask = true) :
    ∀ op, f.headOp = some op → op ≠ .next (.plain .sstore) ∧ ∀ m, op = .next (.message m) → m = .staticcall := by
  intro op h
  cases f with
  | next n f' =>
    cases Option.some.inj h
    cases n with
    | message m =>
      refine ⟨fun e => (nomatch e), fun m' e => ?_⟩
      cases e
      cases m <;> first | rfl | simp only [SFunc.staticOnly, Bool.false_eq_true] at hf
    | plain p =>
      refine ⟨fun e => ?_, fun _ e => (nomatch e)⟩
      cases e
      simp only [SFunc.staticOnly, nextOpIsSStore, Bool.not_true, Bool.false_and,
        Bool.false_eq_true] at hf
    | _ => exact ⟨fun e => (nomatch e), fun _ e => (nomatch e)⟩
  | undefined => cases h
  | _ =>
    cases Option.some.inj h
    exact ⟨fun e => (nomatch e), fun _ e => (nomatch e)⟩

private theorem plainStep {nd nx : Frame.Run.Node} {n : NextOp} {endN : Option Frame.Run.Node}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.next n)) (hn : nextOpIsSStore n = false)
    (nm : ∀ m, n ≠ .message m) (next : nd.parentNext = some nx) (k : SAhead F g S C nx endN) :
    SAhead F g S C nd endN := by
  refine SpineStep.step (R := SAhead F g S C) (op := .next n) hop ?_ ?_ next k
  · cases n with
    | message m => exact (nm m rfl).elim
    | _ => rfl
  · intro h
    cases h
    cases hn

/-- **A region whose only messages are static calls** passes `SAhead` to its return, when `C`
holds of every static spawn. -/
theorem _root_.Blanc.Lift.SFunc.RunPrefix.sahead_of_static {c : Cert} {mask : List Bool} {nd : Frame.Run.Node}
    {f : SFunc} {endN : Option Frame.Run.Node} (hn : nd.start.context.block.rules.stateGas = none)
    (hent : entriesStaticOnly c.prog mask = true)
    (hs : SFunc.RunPrefix c nd f endN) (hf : f.staticOnly mask = true)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s)
    (hend : ∀ mid, endN = some mid → SAhead F g S C mid none) : SAhead F g S C nd endN := by
  induction hs with
  | zero _ hop hpn _ _ ih =>
    simp only [SFunc.staticOnly, Bool.and_eq_true] at hf
    exact SpineStep.step (R := SAhead F g S C) (op := .jump .jumpi) hop rfl (by intro h; cases h) hpn
      (ih ((parentNext_context hpn).1 ▸ hn) hf.1 hend)
  | succ _ _ _ hop hpn _ _ ih =>
    simp only [SFunc.staticOnly, Bool.and_eq_true] at hf
    exact SpineStep.step (R := SAhead F g S C) (op := .jump .jumpi) hop rfl (by intro h; cases h) hpn
      (ih ((parentNext_context hpn).1 ▸ hn) hf.2 hend)
  | toZero _ hop hpn _ _ ih =>
    simp only [SFunc.staticOnly, Bool.and_eq_true] at hf
    exact SpineStep.step (R := SAhead F g S C) (op := .jump .jumpi) hop rfl (by intro h; cases h) hpn
      (ih ((parentNext_context hpn).1 ▸ hn) hf.1 hend)
  | toSucc _ _ _ found hop hpn _ _ ih =>
    simp only [SFunc.staticOnly, Bool.and_eq_true] at hf
    exact SpineStep.step (R := SAhead F g S C) (op := .jump .jumpi) hop rfl (by intro h; cases h) hpn
      (ih ((parentNext_context hpn).1 ▸ hn) (entry_staticOnly hent hf.2 found) hend)
  | last hop _ hpn _ =>
    intro _ _ _ x hx
    rw [spine_of_parentNext_none hpn] at hx
    cases List.mem_singleton.mp hx
    refine ⟨fun st => ?_, fun s sp => ?_⟩
    · rw [IsSStoreNode, hop] at st
      obtain ⟨h, -⟩ := st
      cases h
    · obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
      rw [hop] at hm
      cases hm
  | @next nd nx n f' _ hAt _ hpn _ _ ih =>
    have hop : nd.start.context.code.getOp nd.start.pc = some (.next n) := hAt
    have hn' := (parentNext_context hpn).1 ▸ hn
    cases n with
    | message m =>
      cases m with
      | staticcall =>
        simp only [SFunc.staticOnly] at hf
        intro loc pre
        have static : ∀ s, nodeSpawn nd = some s → s.child.message.context.isStatic = true := by
          intro s sp
          obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hop sp
          exact staticcall_static_of_spawn hn actual
        intro locN x hx
        rw [spine_of_parentNext_some hpn] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · refine ⟨fun st => ?_, fun s sp => hC _ s (static s sp)⟩
          rw [IsSStoreNode, hop] at st
          obtain ⟨h, -⟩ := st
          cases h
        · exact ih hn' hf hend loc (pre.trans (StaticPrefix.step hpn static))
            ((List.suffix_cons _ _).trans (spine_of_parentNext_some hpn ▸ locN)) x hx
      | _ => simp only [SFunc.staticOnly, Bool.false_eq_true] at hf
    | _ =>
      simp only [SFunc.staticOnly, Bool.and_eq_true, Bool.not_eq_true'] at hf
      exact plainStep hop hf.1 (fun _ h => by cases h) hpn (ih hn' hf.2 hend)
  | dest hop hpn _ _ ih =>
    exact SpineStep.step (R := SAhead F g S C) (op := .jump .jumpdest) hop rfl (by intro h; cases h) hpn
      (ih ((parentNext_context hpn).1 ▸ hn) hf hend)
  | jump _ found hop hpn _ _ ih =>
    exact SpineStep.step (R := SAhead F g S C) (op := .jump .jump) hop rfl (by intro h; cases h) hpn
      (ih ((parentNext_context hpn).1 ▸ hn) (entry_staticOnly hent hf found) hend)
  | ret _ hop hpn _ =>
    exact SpineStep.step (R := SAhead F g S C) (op := .jump .jump) hop rfl (by intro h; cases h) hpn
      (hend _ rfl)
  | callHalt _ found hop hpn _ _ ih =>
    simp only [SFunc.staticOnly, Bool.and_eq_true] at hf
    exact SpineStep.step (R := SAhead F g S C) (op := .jump .jump) hop rfl (by intro h; cases h) hpn
      (ih ((parentNext_context hpn).1 ▸ hn) (entry_staticOnly hent hf.1 found) (fun _ h => by cases h))
  | callRet _ _ found hop hpn _ sub _ cont ih ihc =>
    simp only [SFunc.staticOnly, Bool.and_eq_true] at hf
    have hn' := (parentNext_context hpn).1 ▸ hn
    exact SpineStep.step (R := SAhead F g S C) (op := .jump .jump) hop rfl (by intro h; cases h) hpn
      (ih hn' (entry_staticOnly hent hf.1 found) (fun mid h => by
        cases Option.some.inj h
        exact ihc ((sub.end_context.1.trans (parentNext_context hpn).1) ▸ hn) hf.2 hend))
  | pcAt hAt _ hpn _ _ _ ih =>
    exact plainStep hAt rfl (fun _ h => by cases h) hpn (ih ((parentNext_context hpn).1 ▸ hn) hf hend)
  | cut hop hpn =>
    intro _ _ _ x hx
    rw [spine_of_parentNext_none hpn] at hx
    cases List.mem_singleton.mp hx
    have head := headOp_staticOnly hf
    refine ⟨fun st => ?_, fun s sp => ?_⟩
    · exact ((head _ (hop.symm.trans st.1)).1 rfl).elim
    · obtain ⟨m, hm⟩ := nodeSpawn_getOp sp
      have hm' := hm
      rw [(head _ (hop.symm.trans hm)).2 m rfl] at hm'
      obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hm' sp
      exact hC _ s (staticcall_static_of_spawn hn actual)

end

/-! ### After the check's node, calls allowed -/

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **`Ahead` after the check's node `g`**, with calls possibly between: if `g` lies on `F`'s spine
and `nd` on `g`'s, every store and spawn ahead of `nd` meets `S` and `C`. -/
def EAhead (F g : Frame.Run.Node) (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop)
    (nd : Frame.Run.Node) (endN : Option Frame.Run.Node) : Prop :=
  Frame.Run.spine g.run <:+ Frame.Run.spine F.run → nd ∈ Frame.Run.spine g.run → Ahead F S C nd endN

/-- The next node of a node lies on its spine. -/
theorem mem_spine_of_parentNext {nd nx : Frame.Run.Node} (next : nd.parentNext = some nx) :
    nx ∈ Frame.Run.spine nd.run := by
  rw [spine_of_parentNext_some next]
  exact List.mem_cons_of_mem _ (spine_self_mem nx)

instance : SpineStep (EAhead F g S C) where
  step hop quiet noStore next k := fun loc mem =>
    SpineStep.step (R := Ahead F S C) hop quiet noStore next
      (k loc (spine_mem_spine_trans mem (mem_spine_of_parentNext next)))

instance : SpineCut (EAhead F g S C) where
  cut hop quiet noStore last := fun _ _ => SpineCut.cut (R := Ahead F S C) hop quiet noStore last

/-- A walk with calls allowed since the check's node is one with none. -/
theorem EAhead.sahead {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    (h : EAhead F g S C nd endN) : SAhead F g S C nd endN :=
  fun loc pre => h loc pre.mem

/-- Forget the check's node. -/
theorem EAhead.drop {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    (h : Ahead F S C nd endN) : EAhead F g S C nd endN :=
  fun _ _ => h

variable {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}

/-- Enter an internal helper with calls allowed since the check's node; the helper's body is
walked from it too. -/
theorem EAhead.enterCall
    {idx : Nat} {gf : SFunc} {ctx : CallContext} {mem : Memory} {W : World} {d : U256}
    {rest : List U256} (found : c.prog[idx]? = some gf)
    (run : SFunc.RunPrefix c nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx ek, SFunc.RunPrefix c nx gf ek → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      (∀ mid, ek = some mid → SFunc.RunPrefix c mid f endN) → EAhead F g S C nx ek) :
    EAhead F g S C nd endN := by
  cases run with
  | cut hop hpn => exact SpineCut.cut (R := EAhead F g S C) hop rfl (by intro h; cases h) hpn
  | callHalt d' hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact SpineStep.step (R := EAhead F g S C) hop rfl (by intro h; cases h) next
      (k _ none subrun ((parentNext_context next).1.trans hc) (List.cons.inj st).2.symm
        (byteEq_of_eq burn.memory_eq hm) (burn.world_eq.trans hw) (fun _ h => by cases h))
  | @callRet _ nx mid _ e _ _ _ d' _ hg hop next burn subrun _ cont =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact SpineStep.step (R := EAhead F g S C) hop rfl (by intro h; cases h) next
      (k nx (some mid) subrun ((parentNext_context next).1.trans hc) (List.cons.inj st).2.symm
        (byteEq_of_eq burn.memory_eq hm) (burn.world_eq.trans hw)
        (fun _ h => by cases Option.some.inj h; exact cont))

/-- **Pass a `CALL` from the check's node**: prove `C` of its spawn there (the walk has spawned
only static children since `g`); after it, the walk goes on with calls allowed. -/
theorem SAhead.callE {ctx : CallContext} {mem : Memory} {gas target value ii size oi os : U256}
    {rest : List U256} (hn : ctx.block.rules.stateGas = none)
    (run : SFunc.RunPrefix c nd (.next (.message .call) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (atNode : Frame.Run.spine g.run <:+ Frame.Run.spine F.run → StaticPrefix g nd →
      ∀ s, nodeSpawn nd = some s → s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 →
        C nd s)
    (k : ∀ nx (flag : U256) (bytes : Bytes), SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = flag :: rest → bytes.length ≤ os.toNat →
      nx.start.state.memory.ByteEq (mem.write oi.toNat bytes) → EAhead F g S C nx endN) :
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
    obtain ⟨⟨flag, stack⟩, bytes, len, memory⟩ := NextOp.call_run_effects hst step
    exact k nx flag bytes tail ((parentNext_context next).1.trans hc) stack len
      (byteEq_of_eq memory (byteEq_write (fun j => (Memory.byteAt_extends _ _ j).trans (hm j)) _ _))
      loc (spine_mem_spine_trans pre.mem (mem_spine_of_parentNext next))

end

end Blanc.Lift.UniswapV4.PositionManager.HandlerKit
