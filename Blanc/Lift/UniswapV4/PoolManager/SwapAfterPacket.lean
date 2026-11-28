import Blanc.Chain.SegmentBridgeEnd
import Blanc.Lift.UniswapV4.PoolManager.SwapAfterDispatch
import Blanc.Lift.UniswapV4.PoolManager.SwapHookPacket

/-! The selector of the afterSwap callback on the actual manager spine. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

private def afterSelectorBytes : Bytes := [0xb4,0x7b,0x2f,0xb1]

private def afterSelectorAt (M : Memory) (base : U256) : Prop :=
  (M.read (base.toNat + 32) 4).1 = afterSelectorBytes

private theorem after_store_offset (base k : U256) (bound : base.toNat + 512 < 2^256)
    (lo : 36 ≤ k.toNat) (hi : k.toNat ≤ 512) : base.toNat + 36 ≤ (base + k).toNat := by
  rw [WordBits.toNat_add_lt, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem after_packet_store {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {f : SFunc} {ctx : CallContext} {M : Memory}
    {i x base : U256} {rest : List U256} {W : World}
    (hs : SFunc.RunSpine cert nd (.next (.plain .mstore) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) (prefixBytes : afterSelectorAt M base) (above : base.toNat + 36 ≤ i.toNat)
    (k : ∀ nx N, SFunc.RunSpine cert nx f endN → nx.start.context = ctx → nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W → afterSelectorAt N base → R nx endN) : R nd endN := by
  apply cpsStep_mstore_opaque hs hc hst hm hw
  intro nx N hs hc hst hm hw eq
  exact k _ _ hs hc hst hm hw ((Memory.read_eq_of_agreeOn (i := base.toNat + 32) (sz := 4) (Memory.agreeOn_of_byteEq_left eq
    (Memory.agreeOn_write_of_ge _ _ _ _ _ above))).trans prefixBytes)

local macro "after_argument_store" : tactic => do
  let hs := Lean.mkIdent `hs
  let hc := Lean.mkIdent `hc
  let hst := Lean.mkIdent `hst
  let hm := Lean.mkIdent `hm
  let hw := Lean.mkIdent `hw
  let hp := Lean.mkIdent `hp
  let bound := Lean.mkIdent `bound
  `(tactic|
    (apply after_packet_store $hs $hc $hst $hm $hw $hp (by
         try rw [WordBits.U256.add_assoc]
         exact after_store_offset _ _ $bound (by decide) (by decide))
     ; intro _ _ $hs $hc $hst $hm $hw $hp))

private theorem afterSwap_params_packet {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {params len off hook delta ret base : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3c16_c197 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = params :: Bytes.toU256 [0x3e,0xe1] :: len :: off :: Bytes.toU256 [0x38,0xef] :: base :: Bytes.toU256 [0x3e,0xfc] ::
        base :: hook :: Bytes.toU256 [0x18,0xed] :: Bytes.toU256 [0x3f,0x08] :: 0 :: Bytes.toU256 [0x3f,0x0e] ::
        0 :: delta :: ret :: params :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hp : afterSelectorAt M base) (bound : base.toNat + 512 < 2^256)
    (k : ∀ nx N, SFunc.RunSpine cert nx (.callNext 44 t_38ef_c203) endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 [0x30,0x6c] :: off :: len :: (base + Bytes.toU256 [0x01,0x84]) ::
        Bytes.toU256 [0x38,0xef] :: base :: Bytes.toU256 [0x3e,0xfc] :: base :: hook :: Bytes.toU256 [0x18,0xed] ::
        Bytes.toU256 [0x3f,0x08] :: 0 :: Bytes.toU256 [0x3f,0x0e] :: 0 :: delta :: ret :: params :: rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W →
      (N.read (base.toNat + 32) 4).1 = [0xb4,0x7b,0x2f,0xb1] → R nx endN) : R nd endN := by
  dsimp only [t_3c16_c197] at hs
  iterate 8 step_spine
  try norm_stack hst
  after_argument_store
  iterate 7 step_spine
  try norm_stack hst
  after_argument_store
  iterate 8 step_spine
  try norm_stack hst
  after_argument_store
  try norm_stack hst
  apply cpsStep_jump (f := t_3ee1_c203) rfl hs hc hst hm hw
  intro nx hs hc hst hm hw
  dsimp only [t_3ee1_c203] at hs
  iterate 5 step_spine
  try norm_stack hst
  after_argument_store
  iterate 4 step_spine
  try norm_stack hst
  after_argument_store
  iterate 5 step_spine
  try norm_stack hst
  exact k _ _ hs hc hst hm hw hp

/-- Starting at the enabled callback encoder, all fixed ABI fields are stored after
the four selector bytes. The dynamic bytes copy starts at base plus 388. -/
theorem afterSwap_fixed_packet {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {params len off key hook delta ret base : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3e40_c156 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = params :: len :: off :: key :: hook :: 0 :: 0 :: delta :: ret :: params :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (free : M.wordAt 64 = base) (bound : base.toNat + 512 < 2^256)
    (k : ∀ nx N, SFunc.RunSpine cert nx (.callNext 44 t_38ef_c203) endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 [0x30,0x6c] :: off :: len :: (base + Bytes.toU256 [0x01,0x84]) ::
        Bytes.toU256 [0x38,0xef] :: base :: Bytes.toU256 [0x3e,0xfc] :: base :: hook :: Bytes.toU256 [0x18,0xed] ::
        Bytes.toU256 [0x3f,0x08] :: 0 :: Bytes.toU256 [0x3f,0x0e] :: 0 :: delta :: ret :: params :: rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W →
      (N.read (base.toNat + 32) 4).1 = [0xb4,0x7b,0x2f,0xb1] → R nx endN) : R nd endN := by
  dsimp only [t_3e40_c156] at hs
  iterate 16 step_spine
  try norm_stack hst
  rw [show (Bytes.toU256 [64]).toNat = 64 by decide, free] at hst
  iterate 7 step_spine
  try norm_stack hst
  apply cpsStep_mstore_opaque hs hc hst hm hw
  intro nx N hs hc hst hm hw eq
  have addr : (base + Bytes.toU256 [32]).toNat = base.toNat + 32 := by
    rw [WordBits.toNat_add_lt, show (Bytes.toU256 [32]).toNat = 32 by decide, Nat.mod_eq_of_lt (by omega)]
  rw [addr] at eq
  have hp : afterSelectorAt N base := (Memory.read_eq_of_byteEq' eq _ 4).trans
    ((hookSelector_write _ _ _).trans (by decide))
  try norm_stack hst
  iterate 4 step_spine
  try norm_stack hst
  after_argument_store
  iterate 13 step_spine
  try norm_stack hst
  after_argument_store
  iterate 9 step_spine
  try norm_stack hst
  after_argument_store
  iterate 9 step_spine
  try norm_stack hst
  after_argument_store
  iterate 9 step_spine
  try norm_stack hst
  after_argument_store
  iterate 5 step_spine
  try norm_stack hst
  after_argument_store
  try norm_stack hst
  apply cpsStep_jump (f := t_3c16_c197) rfl hs hc hst hm hw
  intro nx hs hc hst hm hw
  exact afterSwap_params_packet hs hc hst hm hw hp bound k

private def afterPacketSize (base p : U256) : U256 := (p - base) + Nat.toU256 (2^256 - 32)

private theorem afterPacketSize_nat {base p : U256} (lo : base.toNat + 388 ≤ p.toNat) (hi : p.toNat < 2^100) :
    (afterPacketSize base p).toNat = p.toNat - (base.toNat + 32) := by
  rw [afterPacketSize, WordBits.toNat_add_lt, U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr (by omega)),
    U256.toNat_toU256_of_lt (by decide)]
  omega

/-- Allocating the completed packet keeps its selector and byte length. The remaining
hook router receives the original target and the packet's length-word address. -/
private theorem afterSwap_allocated {origin F m nd : Frame.Run.Node} {G : Prop} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : World} {p base hook : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_38ef_c203 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: base :: Bytes.toU256 [0x3e,0xfc] :: base :: hook :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) (hp : afterSelectorAt M base)
    (baseLo : 0x1c0 ≤ base.toNat) (lo : base.toNat + 388 ≤ p.toNat) (hi : p.toNat < 2^100)
    (k : ∀ call N rest', SFunc.RunSpine cert call (.callNext 199 t_18ed_c203) endN → call.start.context = ctx →
      call.start.state.stack = Bytes.toU256 [0x45,0x9f] :: hook :: base :: rest' → call.start.state.memory.ByteEq N →
      call.start.state.world = W → afterSelectorAt N base → 4 ≤ (N.wordAt base.toNat).toNat →
      (N.wordAt base.toNat).toNat < 2^160 → 0x1c0 ≤ (N.wordAt 64).toNat → (N.wordAt 64).toNat < 2^64 →
      WithQuietPrefix origin (BeforeBoundary F m G) call endN) : WithQuietPrefix origin (BeforeBoundary F m G) nd endN := by
  let R : Frame.Run.Node → Option Frame.Run.Node → Prop := WithQuietPrefix origin (BeforeBoundary F m G)
  letI : SpineStep R := inferInstanceAs (SpineStep (WithQuietPrefix origin (BeforeBoundary F m G)))
  change R nd endN
  let size := afterPacketSize base p
  let newFree := base + (((p-base) + 0x1f) &&& Nat.toU256 (2^256-32))
  let N := (M.write base.toNat size.toBytes).write 64 newFree.toBytes
  have keeps : N.AgreeOn base.toNat (base.toNat + 36) (M.write base.toNat size.toBytes) :=
    Memory.agreeOn_write_of_lt _ _ _ _ _ (by rw [U256.length_toBytes]; omega)
  have selector : afterSelectorAt N base := by
    apply (Memory.read_eq_of_agreeOn (keeps.mono (show base.toNat ≤ base.toNat+32 by omega) (Nat.le_refl _))).trans
    exact (Memory.read_eq_of_agreeOn (i := base.toNat + 32) (sz := 4) (Memory.agreeOn_write_of_lt _ _ _ _ _
      (by rw [U256.length_toBytes]))).trans hp
  have stored : N.wordAt base.toNat = size :=
    (Memory.wordAt_write_disjoint _ _ _ _ (.inl (by rw [U256.length_toBytes]; omega))).trans (Memory.wordAt_write_self _ _ _)
  have freeEq : N.wordAt 64 = newFree := Memory.wordAt_write_self _ _ _
  dsimp only [t_38ef_c203] at hs
  step_spine_all
  try norm_stack hst
  refine WithQuietPrefix.readCall (g := t_2e2e_c138) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (Q := fun mid => mid.start.state.stack = base :: hook :: rest ∧ mid.start.state.memory.ByteEq N ∧
      base.toNat ≤ newFree.toNat ∧ newFree.toNat < 2^64) ?_ ?_
  · intro inner mid run cx st mem _
    exact (c138_spec (P := fun _ => True) run cx st mem).2 mid rfl
  · intro mid hs hc data hw
    obtain ⟨hst, hm, freeLo, freeHi⟩ := data
    change R mid endN
    dsimp only [t_3efc_c203] at hs
    step_spine_all
    try norm_stack hst
    have sz : (N.wordAt base.toNat).toNat = p.toNat - (base.toNat+32) := by rw [stored]; exact afterPacketSize_nat lo hi
    refine k _ N _ hs hc hst hm hw selector (by omega) (by omega) ?_ ?_
    · rw [freeEq]; omega
    · rwa [freeEq]

/-- The dynamic copy and final allocation preserve the fixed afterSwap selector.
The router sees the exact packet in the manager's memory. -/
theorem afterSwap_complete_packet {origin F m nd : Frame.Run.Node} {G : Prop} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : World} {params len off key hook delta ret base : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3e40_c156 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = params :: len :: off :: key :: hook :: 0 :: 0 :: delta :: ret :: params :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (free : M.wordAt 64 = base) (baseLo : 0x1c0 ≤ base.toNat) (baseHi : base.toNat < 2^64) (length : len.toNat < 2^64)
    (k : ∀ call N rest', SFunc.RunSpine cert call (.callNext 199 t_18ed_c203) endN → call.start.context = ctx →
      call.start.state.stack = Bytes.toU256 [0x45,0x9f] :: hook :: base :: rest' → call.start.state.memory.ByteEq N →
      call.start.state.world = W → calldataSelector (N.read (base + Bytes.toU256 [32]).toNat (N.wordAt base.toNat).toNat).1 = V4.selAfterSwap →
      (N.wordAt base.toNat).toNat < 2^160 → 0x1c0 ≤ (N.wordAt 64).toNat → (N.wordAt 64).toNat < 2^64 →
      WithQuietPrefix origin (BeforeBoundary F m G) call endN) : WithQuietPrefix origin (BeforeBoundary F m G) nd endN := by
  refine afterSwap_fixed_packet (R := WithQuietPrefix origin (BeforeBoundary F m G)) hs hc hst hm hw free (by omega) ?_
  intro copy N hs hc hst hm hw bytes
  have dest : (base + Bytes.toU256 [1,0x84]).toNat = base.toNat + 388 := by
    rw [WordBits.toNat_add_lt, show (Bytes.toU256 [1,0x84]).toNat = 388 by decide, Nat.mod_eq_of_lt (by omega)]
  refine WithQuietPrefix.readCall (g := t_306c_c44) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (Q := fun mid => ∃ p : U256, mid.start.state.stack = p :: base :: Bytes.toU256 [0x3e,0xfc] :: base :: hook ::
      Bytes.toU256 [0x18,0xed] :: Bytes.toU256 [0x3f,0x08] :: 0 :: Bytes.toU256 [0x3f,0x0e] :: 0 :: delta :: ret :: params :: rest ∧
      base.toNat + 388 ≤ p.toNat ∧ p.toNat < 2^100 ∧ afterSelectorAt mid.start.state.memory base) ?_ ?_
  · intro inner mid run cx st mem _
    obtain ⟨p, stack, low, high, kept⟩ := (c44_prefix_spec (P := fun _ => True) run cx st mem (by omega) (by omega)).2 mid rfl
    rw [dest] at low high kept
    exact ⟨p, stack, low, by omega, (Memory.read_eq_of_agreeOn (i := base.toNat + 32) (sz := 4)
      (kept.mono (Nat.zero_le _) (by omega))).trans bytes⟩
  · intro mid hs hc data hw
    obtain ⟨p, hst, lo, hi, hp⟩ := data
    refine afterSwap_allocated hs hc hst (Memory.ByteEq.refl _) hw hp baseLo lo hi ?_
    intro call M' args run cx st mem world held enough sz freeLo freeHi
    refine k call M' args run cx st mem world ?_ sz freeLo freeHi
    rw [WordBits.toNat_add_lt, show (Bytes.toU256 [32]).toNat = 32 by decide, Nat.mod_eq_of_lt (by omega)]
    exact (donate_hook_packet_selector enough held).trans (by decide +kernel)


/-- On a successful frame the enabled encoder supplies the first physical child. Its
message has the selected hook address, the original manager world and the afterSwap
selector from the completed packet. -/
theorem AfterSwapEncoderAt.first_child {origin encoder : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : World} {hook key params delta off len ret : U256} {rest : List U256}
    (enc : AfterSwapEncoderAt origin encoder endN ctx M W hook key params delta off len ret rest)
    (finish : Frame.rawFinished origin.exit = true) (rules : ctx.block.rules.stateGas = none)
    (baseLo : 0x1c0 ≤ (M.wordAt 64).toNat) (baseHi : (M.wordAt 64).toNat < 2^64) (length : len.toNat < 2^64) :
    ∃ site sp, V4.Proof.firstCallNode origin = some site ∧ nodeSpawn site = some sp ∧
      sp.child.enteredWorld = W ∧ sp.child.message.context.caller = ctx.recipient ∧
      sp.child.message.context.recipient = hook.toAddress ∧ sp.child.message.context.value = 0 ∧
      calldataSelector sp.child.message.context.calldata = V4.selAfterSwap := by
  obtain ⟨last, atLast, final⟩ := spine_last_finish origin.run finish
  have member : last ∈ Frame.Run.spine origin.run := List.mem_of_getElem? (by rwa [← List.getLast?_eq_getElem?])
  have bound : (IsCallNode last || IsFinishNode last) = true := by rw [final, Bool.or_true]
  let G := ∃ site sp, V4.Proof.firstCallNode origin = some site ∧ nodeSpawn site = some sp ∧
    sp.child.enteredWorld = W ∧ sp.child.message.context.caller = ctx.recipient ∧
    sp.child.message.context.recipient = hook.toAddress ∧ sp.child.message.context.value = 0 ∧
    calldataSelector sp.child.message.context.calldata = V4.selAfterSwap
  let R := WithQuietPrefix origin (BeforeBoundary origin last G)
  letI : SpineStep R := inferInstanceAs (SpineStep (WithQuietPrefix origin (BeforeBoundary origin last G)))
  have enter {call : Frame.Run.Node} {ek : Option Frame.Run.Node} {i : Nat} {f g : SFunc} {d : U256}
      {args : List U256} {N : Memory}
      (found : cert.prog[i]? = some g) (run : SFunc.RunSpine cert call (.callNext i f) ek)
      (cx : call.start.context = ctx) (stack : call.start.state.stack = d :: args)
      (mem : call.start.state.memory.ByteEq N) (world : call.start.state.world = W)
      (k : ∀ inner subEnd, SFunc.RunSpine cert inner g subEnd → inner.start.context = ctx →
        inner.start.state.stack = args → inner.start.state.memory.ByteEq N → inner.start.state.world = W →
        R inner subEnd) : R call ek := by
    intro pre
    have quiet : OpQuiet call.start.getOp = true := by
      change OpQuiet (call.start.context.code.getOp call.start.pc) = true
      cases run with
      | callHalt _ _ hop _ _ _ | callRet _ _ _ hop _ _ _ _ _ => rw [hop]; rfl
    exact BeforeBoundary.enterCall (F := origin) (m := last) (G := G) found run (by
      intro inner dest subEnd hn pop subrun _
      have st := pop.stack_eq
      rw [stack, List.singleton_append] at st
      exact k inner subEnd subrun ((Blanc.Lift.parentNext_context hn).1.trans cx) (List.cons.inj st).2.symm
        (fun j => (congrArg (fun m => m.byteAt j) pop.memory_eq).trans (mem j)) (pop.world_eq.trans world)
        (pre.trans (.step hn quiet)))
  refine afterSwap_complete_packet (F := origin) (m := last) (G := G) enc.run enc.context enc.stack enc.memory enc.world
    rfl baseLo baseHi length ?_ enc.path enc.path.suffix (enc.path.boundary member bound) bound
  intro call N args run cx stack mem world selector size fLo fHi
  apply enter (g := t_459f_c199) rfl run cx stack mem world
  intro router subEnd hs hc hst hm hw
  dsimp only [t_459f_c199] at hs
  step_spine_all
  try norm_stack hst
  apply enter (g := t_3f25_c139) rfl hs hc hst hm hw
  intro inner ek body cx stack mem world pre _ _ _
  have inFrame := pre.suffix.subset (List.mem_of_getElem? (spine_zero inner.run))
  obtain ⟨_, sameExit, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine origin inner).mpr inFrame
  obtain ⟨mid, rfl⟩ := body.return_of_finished
    (SFunc.returnTree_closed (entry := fun i => [62, 195].contains i) (messages := true) (by decide +kernel))
    (by decide +kernel) (sameExit ▸ finish)
  obtain ⟨site, walk, atWorld, sp, out, spawn, sender, target, value, packet, entered,
      ⟨resumed, next, _, _⟩, _⟩ := c139_returned_child body cx stack mem world rules size fLo (by omega)
  have first : V4.Proof.firstCallNode origin = some site := by
    unfold V4.Proof.firstCallNode
    rw [(pre.trans walk).findCall, spine_of_parentNext_some next, List.find?_cons_of_pos (callNode_resumed_kind spawn next).1]
  exact ⟨site, sp, first, spawn, entered.trans atWorld, sender, target, value, packet ▸ selector⟩

/-- From a swap event reached without an earlier call, the remaining frame cannot
select a beforeSwap callback. -/
theorem swapEvent_beforeCall_none {origin event : Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {a : SwapCallerResult} {x y free : U256} (run : SFunc.RunSpine cert event t_06e6_c7 none)
    (hc : event.start.context = ctx) (hs : event.start.state.stack = x :: y :: a.eventStack)
    (hm : event.start.state.memory.ByteEq M) (hw : event.start.state.world = W)
    (freeWord : M.wordAt 64 = free) (baseLo : 0x1c0 ≤ free.toNat) (baseHi : free.toNat < 2^64)
    (length : a.dataLen.toNat < 2^64) (zero : a.beforeDelta = 0) (pre : QuietPrefix origin event)
    (finish : Frame.rawFinished origin.exit = true) (rules : ctx.block.rules.stateGas = none) :
    V4.Proof.beforeCall origin V4.selBeforeSwap = none := by
  rcases swapEvent_afterDispatch run hc hs hm hw freeWord (by omega) zero pre with noCall | ⟨N, encoder, ek, enc, kept⟩
  · simp only [V4.Proof.beforeCall, noCall]
  · have freeEq : N.wordAt 64 = free := (Memory.wordAt_eq_of_agreeOn (kept.mono (Nat.zero_le _) (by omega))).trans freeWord
    obtain ⟨site, sp, first, spawn, _, _, _, _, selector⟩ := enc.first_child finish rules
      (freeEq ▸ baseLo) (freeEq ▸ baseHi) length
    simp only [V4.Proof.beforeCall, first, spawn, selector, ite_eq_right (by decide +kernel : V4.selAfterSwap ≠ V4.selBeforeSwap)]

end Blanc.Lift.UniswapV4.PoolManager
