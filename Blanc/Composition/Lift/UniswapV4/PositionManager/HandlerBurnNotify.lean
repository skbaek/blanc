import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerBurnCall

/-! # The burn's subscriber branch, its end, and the whole burn handler

Row B2f of goal `blanc-uniswap-line-v1`. At `0x4267` the burn reads its position's subscriber flag
(the info word's low byte). With a subscriber, `0x51b4` clears the subscriber word
`keccak(tok, 7)` in its address bits and calls the subscriber's `notifyBurn` (selector
`0xb1a9116f`) through `0x334b` (the `CALL` at `0x3361`), reverting on a failed call; then, with or
without one, the handler returns (`0x4277`).

`burnNotify` walks this stretch from `0x4267`, with calls allowed since the check's node (the
manager's `modifyLiquidity` may have been called): its one store is a `BurnSubStore` and its one
call sends data whose first byte is `0xb1`. `burnWalk` composes the front walk, the liquidity walk
and this one: per node of a burn handler run from `0x41c1` to its return, every store is a
`BurnStore` or a `BurnSubStore`, every spawn is a static read whose data begins with `0x1e`
(`SendsSafe`), the `modifyLiquidity` call (selector and the
token as the salt), or the `notifyBurn` call; its inputs are a valid free-memory pointer at the
entry and the hook data's length bound.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerBurnNotify

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerBurnCall

/-- **How the burn's record clear reaches the subscriber clear at `0x51b4`**: some world `W0`
had `tok`'s record cleared (`BurnRecordCleared`), and `BurnLiquidityWorld` carried `W0` to `W`. -/
def BurnSubCleared (F : Frame.Run.Node) (tok : U256) (W : World) : Prop :=
  ∃ W0, BurnRecordCleared F tok W0 ∧ BurnLiquidityWorld F W0 W

/-- **The burn's subscriber store**: after the check's node `g` for `tok` (any calls between), the
subscriber word of `tok`, whose key the frame hashed, with its address bits cleared, in a world
reached from the cleared record word. -/
def BurnSubStore (F x : Frame.Run.Node) : Prop :=
  ∃ g tok, GuardAt F g tok ∧ Frame.Run.spine g.run <:+ Frame.Run.spine F.run ∧
    x ∈ Frame.Run.spine g.run ∧ tok.toBytes ++ (7 : U256).toBytes ∈ hashed F ∧
    SStoreKey x = keccakTwoWords tok 7 ∧ (SStoreVal x).toAddress = 0 ∧
    BurnSubCleared F tok x.start.state.world

/-- **The burn's subscriber store, for the token `tok`**: `BurnSubStore` with the token named. -/
def BurnSubStoreOf (F : Frame.Run.Node) (tok : U256) (x : Frame.Run.Node) : Prop :=
  ∃ g, GuardAt F g tok ∧ Frame.Run.spine g.run <:+ Frame.Run.spine F.run ∧
    x ∈ Frame.Run.spine g.run ∧ tok.toBytes ++ (7 : U256).toBytes ∈ hashed F ∧
    SStoreKey x = keccakTwoWords tok 7 ∧ (SStoreVal x).toAddress = 0 ∧
    BurnSubCleared F tok x.start.state.world

/-- A subscriber store for a named token is one of the burn. -/
theorem BurnSubStore.of {F x : Frame.Run.Node} {tok : U256} (h : BurnSubStoreOf F tok x) :
    BurnSubStore F x := by
  obtain ⟨g, h⟩ := h
  exact ⟨g, tok, h⟩

/-- A word with its low 160 bits masked off has address zero. -/
theorem and_notMask_toAddress (v : U256) : (v.and (~~~PoolManager.mask160)).toAddress = 0 := by
  have zero : v.and (~~~PoolManager.mask160) &&& PoolManager.mask160 = 0 := by
    apply U256.toNat_inj
    change (U256.and (U256.and v (~~~PoolManager.mask160)) PoolManager.mask160).toNat = 0
    rw [U256.toNat_and, U256.toNat_and, U256.toNat_complement,
      show PoolManager.mask160.toNat = 2 ^ 160 - 1 from by decide,
      show 2 ^ 256 - 1 - (2 ^ 160 - 1) = 2 ^ 256 - 2 ^ 160 from by decide,
      Nat.two_pow_sub_two_pow_eq_shiftLeft (by decide)]
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
    by_cases h : i < 160 <;> simp only [h, Nat.not_le.mpr, decide_true, decide_false, Bool.and_false,
      Bool.false_and, Bool.and_true, ge_iff_le]
  have eq := PoolManager.mask160_and_toAddress_toU256 (v.and (~~~PoolManager.mask160))
  rw [zero] at eq
  rw [← toAddress_toU256 (v.and (~~~PoolManager.mask160)).toAddress, ← eq]
  decide

/-- The mask `0x51b4` clears the subscriber word with: all but the address bits. -/
theorem subMask_eq : Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = ~~~PoolManager.mask160 := by
  decide

/-! Constant offsets of the notification's packet. -/

theorem c36 : (Bytes.toU256 [36]).toNat = 36 := rfl
theorem c68 : (Bytes.toU256 [68]).toNat = 68 := rfl
theorem c100 : (Bytes.toU256 [100]).toNat = 100 := rfl
theorem c132 : (Bytes.toU256 [132]).toNat = 132 := rfl
theorem c164 : (Bytes.toU256 [164]).toNat = 164 := rfl

/-! ### After the check's node, calls allowed: stores, hashes, calls -/

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}
  {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}

/-- Pass a store after the check's node, proving `S` of it there. -/
theorem EAhead.store (run : SFunc.RunPrefix c nd (.next (.plain .sstore) f) endN)
    (atNode : Frame.Run.spine g.run <:+ Frame.Run.spine F.run → nd ∈ Frame.Run.spine g.run →
      IsSStoreNode nd → S nd)
    (k : ∀ nx, nd.parentNext = some nx →
      NextOp.Run nd.start.context nd.start.state (.plain .sstore) nx.start.state →
      SFunc.RunPrefix c nx f endN → EAhead F g S C nx endN) : EAhead F g S C nd endN := by
  intro loc mem
  refine Ahead.store run (atNode loc mem) ?_
  intro nx hn hr hs
  exact k nx hn hr hs loc (spine_mem_spine_trans mem (mem_spine_of_parentNext hn))

/-- Walk a mapping hash after the check's node, exposing its digest and its recorded input. -/
theorem EAhead.mappingHash {ctx : CallContext} {mem : Memory} {W : World}
    {key base : U256} {rest : List U256}
    (run : SFunc.RunPrefix c nd (.next (.plain .keccak256) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = 0 :: 64 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (input : (mem.read 0 64).1 = key.toBytes ++ base.toBytes)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = keccakTwoWords key base :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → key.toBytes ++ base.toBytes ∈ hashed F →
      EAhead F g S C nx endN) : EAhead F g S C nd endN := by
  intro loc mem'
  refine Ahead.hashInput run hst hm (fun observed => ?_)
  change (mem.read 0 64).1 ∈ _ at observed
  rw [input] at observed
  have walk : EAhead F g S C nd endN := by
    refine cpsPre_keccak256 (R := EAhead F g S C) run hc hst hm hw ?_
    intro nx next cx stack memory world
    change nx.start.state.stack = keccakBytes (mem.read 0 64).1 :: rest at stack
    rw [input] at stack
    exact k nx next cx stack memory world observed
  exact walk loc mem'

/-- Pass a `CALL` after the check's node, proving `C` of its spawn. -/
theorem EAhead.call {ctx : CallContext} {mem : Memory} {gas target value ii size oi os : U256}
    {rest : List U256} (hn : ctx.block.rules.stateGas = none)
    (run : SFunc.RunPrefix c nd (.next (.message .call) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (atNode : ∀ s, nodeSpawn nd = some s →
      s.child.message.context.calldata = (mem.read ii.toNat size.toNat).1 → C nd s)
    (k : ∀ nx (flag : U256) (bytes : Bytes), SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = flag :: rest → bytes.length ≤ os.toNat →
      nx.start.state.memory.ByteEq (mem.write oi.toNat bytes) → EAhead F g S C nx endN) :
    EAhead F g S C nd endN := by
  intro loc mem'
  have hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .call)) := by
    cases run with
    | cut hop _ => exact hop
    | next hop _ _ _ _ => exact hop
  refine Ahead.message run ?_ ?_
  · intro s sp
    obtain ⟨pending, actual⟩ := message_spawn_of_nodeSpawn hop sp
    have data := (message_step_spawn_eq_of_call hst (hc ▸ hn) actual).2.2.2.2.2.1
    exact atNode s sp (data.trans (Memory.read_eq_of_agreeOn (hm.agreeOn _ _)))
  · intro nx next step tail
    obtain ⟨⟨flag, stack⟩, bytes, len, memory⟩ := NextOp.call_run_effects hst step
    exact k nx flag bytes tail ((parentNext_context next).1.trans hc) stack len
      (byteEq_of_eq memory (byteEq_write (fun j => (Memory.byteAt_extends _ _ j).trans (hm j)) _ _))
      loc (spine_mem_spine_trans mem' (mem_spine_of_parentNext next))

end

/-! ### The walk from `0x4267` -/

section

variable {F g : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **The burn from `0x4267` to its return**, with calls allowed since the check's node `g` for
the token `x0`. With a subscriber (the info word's low byte nonzero) it clears the subscriber word
(a `BurnSubStore`) and calls `notifyBurn`, whose data begins with the byte `0xb1`; every other
node neither stores nor spawns. It returns with a valid free-memory pointer. -/
theorem burnNotify (rules : F.start.context.block.rules.stateGas = none)
    {x0 : U256} (hSub : ∀ x, BurnSubStoreOf F x0 x → S x)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xb1 →
      C x s)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory}
    {a0 a1 a2 a3 a4 a5 a6 o info liq b ret : U256} {rest : List U256}
    (guard : GuardAt F g x0) (fmp : FmpOk M)
    (cleared : BurnSubCleared F x0 nd.start.state.world)
    (hs : SFunc.RunPrefix cert nd t_4267_c44 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = a0 :: a1 :: a2 :: a3 :: a4 :: a5 :: a6 :: o :: info :: liq :: b :: x0 ::
      ret :: rest)
    (hm : nd.start.state.memory.ByteEq M)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) :
    EAhead F g S C nd ek := by
  obtain ⟨W, hw⟩ : ∃ W, nd.start.state.world = W := ⟨_, rfl⟩
  rw [hw] at cleared
  dsimp only [t_4267_c44] at hs
  step_spine_all
  refine cpsPre_branch (R := EAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_4277_c45] at hs
    step_spine_all
    refine cpsPre_ret (R := EAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact EAhead.drop (k mid M same hc hst hm fmp)
  intro nx _ hs hc hst hm hw
  clear * - rules hSub hNotify guard fmp cleared hs hc hst hm hw k
  dsimp only [t_427e_c44] at hs
  step_spine_all
  simp only [List.set] at hst
  refine EAhead.enterCall (show cert.prog[144]? = some t_51b4_c144 from rfl) hs hc hst hm hw ?_
  intro nx ek' hs hc hst hm hw cont
  clear * - rules hSub hNotify guard fmp cleared hs hc hst hm hw k cont
  dsimp only [t_51b4_c144] at hs
  iterate 10 step_spine
  simp only [List.set] at hst
  rw [show (Bytes.toU256 []).toNat = 0 from rfl, show (Bytes.toU256 [32]).toNat = 32 from rfl] at hm
  refine EAhead.mappingHash hs hc hst hm hw (readMapping _ _ _) ?_
  intro nx hs hc hst hm hw seen7
  show EAhead F g S C nx ek'
  have f1 := fmp.scratch x0 (Bytes.toU256 [7])
  generalize (M.write 0 x0.toBytes).write 32 (Bytes.toU256 [7]).toBytes = M1 at hm f1
  rw [show Bytes.toU256 [7] = (7 : U256) from rfl] at seen7 hst
  clear * - rules hSub hNotify guard f1 cleared hs hc hst hm hw k cont seen7
  show EAhead F g S C nx ek'
  step_spine_all
  simp only [List.set] at hst
  generalize (W.state.get F.start.context.recipient).storage.get (keccakTwoWords x0 7) = V at hst
  refine EAhead.store hs (fun loc mem _ => hSub _ ⟨g, guard, loc, mem, seen7, ?_, ?_, hw ▸ cleared⟩) ?_
  · simp only [SStoreKey, hst, List.headD_cons]
  · simp only [SStoreVal, hst, List.tail_cons, List.headD_cons]
    rw [subMask_eq]
    exact and_notMask_toAddress V
  intro nx hpn run hs
  obtain ⟨hst, hm', -, -, -, -, -⟩ := step_sstore_world hst run
  have hc : nx.start.context = F.start.context := (parentNext_context hpn).1.trans hc
  have hm : nx.start.state.memory.ByteEq M1 := byteEq_of_eq hm' hm
  generalize hw : nx.start.state.world = W3
  clear * - rules hSub hNotify guard f1 hs hc hst hm hw k cont
  show EAhead F g S C nx ek'
  step_spine_all
  simp only [List.set] at hst
  rw [show (Bytes.toU256 [64]).toNat = 0x40 from rfl] at hst hm
  obtain ⟨lo, hi⟩ := f1
  generalize M1.wordAt 0x40 = Q at hst hm lo hi
  have e : ∀ c : U256, c.toNat < 2 ^ 128 → (Q + c).toNat = Q.toNat + c.toNat :=
    fun c hc' => toNat_add_lt128 (by omega) hc'
  obtain ⟨M2, hm, sel, len⟩ : ∃ M2, nx.start.state.memory.ByteEq M2 ∧
      M2.byteAt (Q.toNat + 32) = 177 ∧ M2.wordAt Q.toNat = Bytes.toU256 [164] := by
    refine ⟨_, hm, ?_, Memory.wordAt_write_self _ _ _⟩
    rw [Memory.byteAt_write_of_ge (by simp only [U256.length_toBytes]; omega)]
    repeat rw [Memory.byteAt_write_of_lt (by rw [e _ (by decide)]; simp only [c36, c68, c100, c132, c164]; omega)]
    rw [Memory.byteAt_write_in (by rw [e _ (by decide), c32]) (by rw [e _ (by decide), c32, U256.length_toBytes]; omega),
      e _ (by decide), c32, Nat.sub_self]
    decide
  clear * - rules hSub hNotify guard hs hc hst hm hw k cont lo hi sel len
  refine EAhead.enterCall (show cert.prog[118]? = some t_06ae_c118 from rfl) hs hc hst hm hw ?_
  intro nx ek'' hs hc hst hm hw cont'
  refine allocE hs hc hst hm hw ?_
  intro mid n same hc hst hm hw above bound
  have hs := cont' mid same
  obtain ⟨M3, hm, sel, len, f2⟩ : ∃ M3, mid.start.state.memory.ByteEq M3 ∧
      M3.byteAt (Q.toNat + 32) = 177 ∧ M3.wordAt Q.toNat = Bytes.toU256 [164] ∧ FmpOk M3 := by
    refine ⟨_, hm, ?_, ?_, FmpOk.set (by omega) bound⟩
    · rw [Memory.byteAt_write_of_ge (by simp only [U256.length_toBytes]; omega), sel]
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by simp only [U256.length_toBytes]; omega)), len]
  clear * - rules hSub hNotify guard hs hc hst hm hw k cont lo hi sel len f2
  show EAhead F g S C mid ek'
  dsimp only [t_0fb5_c144] at hs
  step_spine_all
  refine EAhead.enterCall (show cert.prog[170]? = some t_334b_c170 from rfl) hs hc hst hm hw ?_
  intro nx ek'' hs hc hst hm hw cont'
  dsimp only [t_334b_c170] at hs
  step_spine_all
  apply cpsPre_extcodesize hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show EAhead F g S C nx ek''
  step_spine_all
  refine cpsPre_branch (R := EAhead F g S C) hs hc hst hm hw ?_ ?_
  swap
  · intro nx _ hs _ _ _ _
    exact EAhead.drop (hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel))
  intro nx _ hs hc hst hm hw
  clear * - rules hNotify hs hc hst hm hw k cont cont' lo hi sel len f2
  dsimp only [t_3353_c170] at hs
  step_spine_all
  simp only [List.set] at hst
  rw [len] at hst
  apply cpsPre_gas hs hc hst hm hw
  intro nx _ hs hc hst hm hw
  show EAhead F g S C nx ek''
  refine EAhead.call (rules ▸ rfl) hs hc hst hm ?_ ?_
  · intro s sp data
    apply hNotify nx s sp
    rw [data, Memory.read_headD, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), toNat_add_lt128 (by omega) (by decide), c32, sel]
  intro nx flag bytes hs hc hst blen hm
  have f3 : FmpOk (M3.write (Bytes.toU256 []).toNat bytes) := by
    rw [show (Bytes.toU256 []).toNat = 0 from rfl] at blen ⊢
    rw [FmpOk, Memory.wordAt_write_disjoint _ _ _ _ (Or.inl (by omega))]
    exact f2
  obtain ⟨M4, hm, f3⟩ : ∃ M4, nx.start.state.memory.ByteEq M4 ∧ FmpOk M4 := ⟨_, hm, f3⟩
  have hw : nx.start.state.world = nx.start.state.world := rfl
  clear * - hs hc hst hm hw k cont cont' f3
  show EAhead F g S C nx ek''
  step_spine_all
  refine cpsPre_ret (R := EAhead F g S C) hs hc hst hm hw ?_
  intro mid same hc hst hm hw
  have hs := cont' mid same
  show EAhead F g S C mid ek'
  dsimp only [t_0fbb_c144] at hs
  step_spine_all
  refine cpsPre_jump (show cert.prog[211]? = some t_5258_c211 from rfl) hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  dsimp only [t_5258_c211] at hs
  step_spine_all
  refine cpsPre_branch (R := EAhead F g S C) hs hc hst hm hw ?_ ?_
  · intro nx _ hs hc hst hm hw
    dsimp only [t_525d_c211] at hs
    step_spine_all
    refine cpsPre_ret (R := EAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm hw
    have hs := cont mid same
    show EAhead F g S C mid ek
    dsimp only [t_4287_c44] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[45]? = some t_4277_c45 from rfl) hs hc hst hm hw ?_
    intro nx hs hc hst hm hw
    dsimp only [t_4277_c45] at hs
    step_spine_all
    refine cpsPre_ret (R := EAhead F g S C) hs hc hst hm hw ?_
    intro mid same hc hst hm _
    exact EAhead.drop (k mid _ same hc hst hm f3)
  · intro nx _ hs hc hst hm hw
    dsimp only [t_525f_c211] at hs
    step_spine_all
    refine cpsPre_jump (show cert.prog[254]? = some t_35e5_c254 from rfl) hs hc hst hm hw ?_
    intro nx hs _ _ _ _
    exact EAhead.drop (hs.ahead_of_closed quiet_checked closed_checked (by decide +kernel))

end

/-! ### The whole burn handler -/

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **The burn handler, from `0x41c1` to its return.** Every store ahead of the entry is a
`BurnStore` (a balance word, or a word of the token written after the check passed, only static
calls between) or a `BurnSubStore` (the token's subscriber word, cleared after the check); every
spawn is a static read whose data begins with `0x1e` (meeting `C` by `SendsSafe C`), or the
manager's `modifyLiquidity` called after the check of a nonzero owner (only static calls
between) with the token `x0` as the salt, or a call whose data begins with `notifyBurn`'s first
byte `0xb1`. The handler returns with a valid free-memory pointer. Its two inputs are the entry's
valid free-memory pointer (`fmp`) and the hook data's length bound (`len`), which the action loop
and its decoder supply. -/
theorem burnWalkAt (rules : F.start.context.block.rules.stateGas = none)
    {x0 x1 x2 x3 x4 ret : U256}
    (hS : ∀ x, BurnStoreOf F x0 x → S x) (hSub : ∀ x, BurnSubStoreOf F x0 x → S x)
    (safe : SendsSafe C)
    (hLiq : ∀ g x s, GuardAt F g x0 →
      (loadedOwner F.start.context g.start.state.world x0).toU256 ≠ 0 →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat →
      (∃ change hook, s.child.message.context.calldata =
        HandlerModifyCall.posmCall (word F.start.context g.start.state.world) x0 change hook ∧
        KeyHashed F g.start.state.world x0) → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xb1 →
      C x s)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (fmp : FmpOk M) (len : x4.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_41c1_c272 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) :
    Ahead F S C nd ek := by
  refine burnFrontAt rules hS safe hs hc hst hm hw ?_ fmp
  intro g mid p1 tl o info liq tu M' guard owner pos hs hc hst hm f clearedM
  obtain ⟨W', hw⟩ : ∃ W', mid.start.state.world = W' := ⟨_, rfl⟩
  rw [hw] at clearedM
  refine burnLiquidity rules (fun x s loc pre sp sel word => hLiq g x s guard owner loc pre sp sel word) pos len f
    hs hc hst hm hw ?_
  intro nx a0 a1 a2 a3 a4 a5 a6 b M'' hs hc hst hm f' bridged
  exact burnNotify rules hSub hNotify guard f' ⟨W', clearedM, bridged⟩ hs hc hst hm k


/-- **The burn handler's walk** (`burnWalkAt`, with every store a `BurnStore` or a
`BurnSubStore`). -/
theorem burnWalk (rules : F.start.context.block.rules.stateGas = none)
    (hS : ∀ x, BurnStore F x → S x) (hSub : ∀ x, BurnSubStore F x → S x)
    (safe : SendsSafe C)
    {x0 x1 x2 x3 x4 ret : U256}
    (hLiq : ∀ g x s, GuardAt F g x0 → Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xb1 →
      C x s)
    {nd : Frame.Run.Node} {ek : Option Frame.Run.Node} {M : Memory} {W : World} {rest : List U256}
    (fmp : FmpOk M) (len : x4.toNat < 2 ^ 64)
    (hs : SFunc.RunPrefix cert nd t_41c1_c272 ek) (hc : nd.start.context = F.start.context)
    (hst : nd.start.state.stack = x0 :: x1 :: x2 :: x3 :: x4 :: ret :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) :
    Ahead F S C nd ek :=
  burnWalkAt rules (fun x h => hS x (BurnStore.of h)) (fun x h => hSub x (BurnSubStore.of h)) safe
    (fun g x s guard _ loc pre sp sel salt _ => hLiq g x s guard loc pre sp sel salt) hNotify fmp len hs hc hst hm hw k

end

end Blanc.Lift.UniswapV4.PositionManager.HandlerBurnNotify
