import Blanc.Lift.UniswapV4.PoolManager.SwapHookCall
import Blanc.Lift.UniswapV4.PoolManager.HookBoundarySlice
import Blanc.Lift.UniswapV4.PoolManager.DonateHookSite

/-! # The selector and original inputs of the deployed beforeSwap packet -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift

/-- The packet carries the callback selector while the pool key and swap parameters
remain in their decoded memory region. -/
structure SwapPacketPrefix (mem original : Memory) : Prop where
  inputs : mem.AgreeOn 0x80 0x1a0 original
  selector : (mem.read 0x1c0 4).1 = [0x57, 0x5e, 0x24, 0xb4]

private theorem SwapPacketPrefix.keep {M N A : Memory} (h : SwapPacketPrefix M A)
    (keep : N.AgreeOn 0x80 0x1c4 M) : SwapPacketPrefix N A :=
  ⟨(keep.mono (Nat.le_refl _) (by decide)).trans h.inputs,
    (Memory.read_eq_of_agreeOn (keep.mono (by decide) (Nat.le_refl _))).trans h.selector⟩

private theorem packet_start (M : Memory) :
    SwapPacketPrefix (M.write 0x1c0 ((Bytes.toU256
      ([0x57, 0x5e, 0x24, 0xb4] ++ List.replicate 28 0)).toBytes)) M := by
  let b := (Bytes.toU256 ([0x57, 0x5e, 0x24, 0xb4] ++ List.replicate 28 0)).toBytes
  refine ⟨Memory.agreeOn_write_of_ge _ _ _ _ _ (by decide), ?_⟩
  have hread := Memory.read_write_exact M 0x1c0 b
  rw [show b.length = 4 + 28 from U256.length_toBytes _, Memory.read_append] at hread
  have hfirst := congrArg (List.take 4) hread
  have len := Memory.read_length (M.write 0x1c0 b) 0x1c0 4
  rw [List.take_append_of_le_length (Nat.le_of_eq len.symm),
    List.take_of_length_le (Nat.le_of_eq len)] at hfirst
  exact hfirst.trans (by decide)

private theorem packet_store {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {f : SFunc} {ctx : CallContext} {M A : Memory}
    {i x : U256} {rest : List U256} {W : World}
    (hs : SFunc.RunSpine cert nd (.next (.plain .mstore) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) (protectedInputs : SwapPacketPrefix M A) (above : 0x1c4 ≤ i.toNat)
    (k : ∀ nx N, SFunc.RunSpine cert nx f endN → nx.start.context = ctx → nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W → SwapPacketPrefix N A → R nx endN) : R nd endN := by
  apply cpsStep_mstore_opaque hs hc hst hm hw
  intro nx N hs hc hst hm hw eq
  exact k nx N hs hc hst hm hw (protectedInputs.keep (Memory.agreeOn_of_byteEq_left eq
    (Memory.agreeOn_write_of_ge _ _ _ _ _ above)))

private theorem packet_jump {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {idx : Nat} {f : SFunc} {ctx : CallContext}
    {M : Memory} {W : World} {d : U256} {rest : List U256}
    (entry : cert.prog[idx]? = some f) (hs : SFunc.RunSpine cert nd (.jump idx) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = d :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx → nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq M → nx.start.state.world = W → R nx endN) : R nd endN := by
  cases hs with
  | jump _ hg hop hn pb run =>
    cases Option.some.inj (hg.symm.trans entry)
    have st := pb.stack_eq
    rw [hst, List.singleton_append] at st
    exact walk.step hop rfl (by intro h; cases h) hn (k _ run ((Blanc.Lift.parentNext_context hn).1.trans hc)
      (List.cons.inj st).2.symm (fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hm j))
      (pb.world_eq.trans hw))

/-- Store each ABI argument after the four selector bytes. The continuation receives a
fresh memory variable so the next load never unfolds previous symbolic writes. -/
local macro "packet_steps" : tactic => do
  let hs := Lean.mkIdent `hs
  let hc := Lean.mkIdent `hc
  let hst := Lean.mkIdent `hst
  let hm := Lean.mkIdent `hm
  let hw := Lean.mkIdent `hw
  let hp := Lean.mkIdent `hp
  `(tactic| repeat first
    | (apply packet_store $hs $hc $hst $hm $hw $hp (by decide); intro _ _ $hs $hc $hst $hm $hw $hp)
    | step_spine)

/-- The callback arm encodes the sender, key, direction, signed amount, and price limit
before reaching the dynamic bytes tail. It keeps the original manager inputs accessible. -/
theorem beforeSwap_encode_head {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {off len params hook key ret amt : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3b7e_c152 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: len :: params :: hook :: key :: ret :: 0 :: 0 :: amt :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) (free : M.wordAt 64 = Nat.toU256 0x1a0)
    (k : ∀ nx N, SFunc.RunSpine cert nx t_3c4c_c202 endN → nx.start.context = ctx →
      nx.start.state.stack = len :: off :: Bytes.toU256 [0x38,0xef] :: Nat.toU256 0x1a0 ::
        Bytes.toU256 [0x3c,0x60] :: Nat.toU256 0x1a0 :: Bytes.toU256 [0x3c,0x66] :: hook :: key ::
        ret :: 0 :: 0 :: amt :: rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W → SwapPacketPrefix N M → R nx endN) : R nd endN := by
  dsimp only [t_3b7e_c152] at hs
  iterate 10 step_spine
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, free] at hst
  iterate 7 step_spine
  apply cpsStep_mstore_opaque hs hc hst hm hw
  intro nx N hs hc hst hm hw eq
  have hp : SwapPacketPrefix N M := (packet_start M).keep (eq.agreeOn _ _)
  packet_steps
  try norm_stack hst
  apply packet_jump (f := t_3c16_c196) rfl hs hc hst hm hw
  intro nx hs hc hst hm hw
  dsimp only [t_3c16_c196] at hs
  packet_steps
  try norm_stack hst
  apply packet_jump (f := t_3c4c_c202) rfl hs hc hst hm hw
  intro nx hs hc hst hm hw
  exact k _ _ hs hc hst hm hw hp


private def packetSize (p : U256) : U256 :=
  (p - Nat.toU256 0x1a0) + Nat.toU256 (2^256 - 32)

private def packetFree (p : U256) : U256 :=
  Nat.toU256 0x1a0 + (((p - Nat.toU256 0x1a0) + 0x1f) &&& Nat.toU256 (2^256 - 32))

private theorem packetSize_bounds (p : U256) (lo : 0x304 ≤ p.toNat) (hi : p.toNat < 2^100) :
    4 ≤ (packetSize p).toNat ∧ (packetSize p).toNat < 2^160 ∧ 0x1c0 ≤ (packetFree p).toNat := by
  have base : (Nat.toU256 0x1a0).toNat = 0x1a0 := by decide
  have diff : (p - Nat.toU256 0x1a0).toNat = p.toNat - 0x1a0 := by
    rw [U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr (by rw [base]; omega)), base]
  have size : (packetSize p).toNat = p.toNat - 0x1c0 := by
    rw [packetSize, Blanc.Lift.WordBits.toNat_add_lt, U256.toNat_toU256_of_lt (by decide), diff]
    omega
  have rounded : (((p - Nat.toU256 0x1a0) + 0x1f) &&& Nat.toU256 (2^256 - 32)).toNat =
      (p.toNat - 0x1a0 + 31) - ((p.toNat - 0x1a0 + 31) % 32) := by
    rw [u256_and_alignMask_toNat, Blanc.Lift.WordBits.toNat_add_lt, diff,
      show (0x1f : U256).toNat = 31 by decide, Nat.mod_eq_of_lt (by omega)]
  rw [size, packetFree, Blanc.Lift.WordBits.toNat_add_lt, base, rounded, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem alloc_keeps_packet {mem initial : Memory} (p : U256) (keep : SwapPacketPrefix mem initial) :
    let N := (mem.write 0x1a0 (packetSize p).toBytes).write 64 (packetFree p).toBytes
    SwapPacketPrefix N initial ∧ N.wordAt 0x1a0 = packetSize p ∧ N.wordAt 64 = packetFree p := by
  intro N
  have old := Memory.agreeOn_write_of_lt (mem.write 0x1a0 (packetSize p).toBytes)
    0x80 0x1c4 64 (packetFree p).toBytes (by rw [U256.length_toBytes]; decide)
  have kept : SwapPacketPrefix (mem.write 0x1a0 (packetSize p).toBytes) initial := by
    refine ⟨(Memory.agreeOn_write_of_ge _ _ _ _ _ (Nat.le_refl _)).trans keep.inputs, ?_⟩
    exact (Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_lt _ _ _ _ _ (by rw [U256.length_toBytes]))).trans keep.selector
  exact ⟨kept.keep old, (Memory.wordAt_write_disjoint _ _ _ _ (.inl (by rw [U256.length_toBytes]; decide))).trans
    (Memory.wordAt_write_self _ _ _), Memory.wordAt_write_self _ _ _⟩

private theorem packet_internal {origin F m nd : Frame.Run.Node} {G : Prop} {endN : Option Frame.Run.Node}
    {idx : Nat} {f g : SFunc} {ctx : CallContext} {M : Memory} {W : World} {d : U256}
    {st : List U256} {Q : Frame.Run.Node → Prop} (entry : cert.prog[idx]? = some g)
    (localOnly : g.internalOnly (fun _ => false) = true) (worldOnly : g.noWorldWrite noWorldWriteMask = true)
    (hs : SFunc.RunSpine cert nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: st) (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (subproof : ∀ inner mid, SFunc.RunSpine cert inner g (some mid) → inner.start.context = ctx →
      inner.start.state.stack = st → inner.start.state.memory.ByteEq M → Q mid)
    (k : ∀ mid, SFunc.RunSpine cert mid f endN → mid.start.context = ctx → mid.start.state.world = W →
      Q mid → WithQuietPrefix origin (BeforeBoundary F m G) mid endN) : WithQuietPrefix origin (BeforeBoundary F m G) nd endN := by
  intro pre
  have quiet : OpQuiet nd.start.getOp = true := by
    change OpQuiet (nd.start.context.code.getOp nd.start.pc) = true
    cases hs with
    | callHalt _ _ hop _ _ _ | callRet _ _ _ hop _ _ _ _ _ => rw [hop]; rfl
  apply BeforeBoundary.callNext (F := F) (m := m) (G := G) (entry := fun _ => false)
    (fun _ _ h _ => by cases h) entry localOnly hs
  intro inner mid d' hn pb subrun cont
  have stack := pb.stack_eq
  rw [hst, List.singleton_append] at stack
  have cx := (Blanc.Lift.parentNext_context hn).1.trans hc
  exact k mid cont (subrun.end_context.1.trans cx)
    ((subrun.world_eq_of_tree entriesNoWorldWrite_ok worldOnly).trans (pb.world_eq.trans hw))
    (subproof inner mid subrun cx (List.cons.inj stack).2.symm
      (fun j => (congrArg (fun m => m.byteAt j) pb.memory_eq).trans (hm j)))
    (pre.trans ((QuietPrefix.step hn quiet).trans (subrun.quietPrefix (fun _ _ h _ => by cases h) localOnly)))

private theorem packet_finalize {origin F m nd : Frame.Run.Node} {G : Prop} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M original : Memory} {W : World} {p hook : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_38ef_c202 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: Nat.toU256 0x1a0 :: Bytes.toU256 [0x3c,0x60] :: Nat.toU256 0x1a0 ::
      Bytes.toU256 [0x3c,0x66] :: hook :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) (hp : SwapPacketPrefix M original)
    (lo : 0x304 ≤ p.toNat) (hi : p.toNat < 2^100)
    (k : ∀ site N, SFunc.RunSpine cert site (.callNext 139 t_3c66_c202) endN → site.start.context = ctx →
      site.start.state.stack = Bytes.toU256 [0x3f,0x25] :: hook :: Nat.toU256 0x1a0 ::
        Bytes.toU256 [0x3c,0x66] :: hook :: rest → site.start.state.memory.ByteEq N → site.start.state.world = W →
      SwapPacketPrefix N original → 4 ≤ (N.wordAt 0x1a0).toNat → (N.wordAt 0x1a0).toNat < 2^160 →
      0x1c0 ≤ (N.wordAt 64).toNat → (N.wordAt 64).toNat < 2^64 → WithQuietPrefix origin (BeforeBoundary F m G) site endN) :
    WithQuietPrefix origin (BeforeBoundary F m G) nd endN := by
  dsimp only [t_38ef_c202] at hs
  step_spine_all
  try norm_stack hst
  have facts := alloc_keeps_packet p hp
  obtain ⟨sizeLo, sizeHi, freeLo⟩ := packetSize_bounds p lo hi
  let N := (M.write 0x1a0 (packetSize p).toBytes).write 64 (packetFree p).toBytes
  apply packet_internal (origin := origin) (F := F) (m := m) (G := G) (g := t_2e2e_c138) (Q := fun mid =>
    mid.start.state.stack = Nat.toU256 0x1a0 :: Bytes.toU256 [0x3c,0x66] :: hook :: rest ∧
    mid.start.state.memory.ByteEq N ∧ (packetFree p).toNat < 2^64) rfl
    (by decide +kernel) (by decide +kernel) hs hc hst hm hw
  · intro inner mid run cx st mem
    obtain ⟨s, h, _, high⟩ := (c138_spec (P := fun _ => True) run cx st mem).2 mid rfl
    exact ⟨s, h, high⟩
  · intro mid hs hc hw factsMid
    obtain ⟨hst, hm, freeHi⟩ := factsMid
    dsimp only [t_3c60_c202] at hs
    step_spine_all
    try norm_stack hst
    exact k _ N hs hc hst hm hw facts.1 (facts.2.1.symm ▸ sizeLo) (facts.2.1.symm ▸ sizeHi)
      (facts.2.2.symm ▸ freeLo) (facts.2.2.symm ▸ freeHi)


/-- The deployed encoder allocates the dynamic bytes tail, records its size and enters
the shared CALL helper with the selector and pool inputs intact. -/
theorem beforeSwap_encode_packet_from {origin F m nd : Frame.Run.Node} {G : Prop} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : World} {off len params hook key ret amt : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3b7e_c152 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: len :: params :: hook :: key :: ret :: 0 :: 0 :: amt :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (free : M.wordAt 64 = Nat.toU256 0x1a0) (length : len.toNat < 2^64)
    (k : ∀ site N, SFunc.RunSpine cert site (.callNext 139 t_3c66_c202) endN → site.start.context = ctx →
      site.start.state.stack = Bytes.toU256 [0x3f,0x25] :: hook :: Nat.toU256 0x1a0 ::
        Bytes.toU256 [0x3c,0x66] :: hook :: key :: ret :: 0 :: 0 :: amt :: rest →
      site.start.state.memory.ByteEq N → site.start.state.world = W → N.AgreeOn 0x80 0x1a0 M →
      Blanc.Chain.calldataSelector (N.read 0x1c0 (N.wordAt 0x1a0).toNat).1 = V4.selBeforeSwap →
      (N.wordAt 0x1a0).toNat < 2^160 → 0x1c0 ≤ (N.wordAt 64).toNat →
      (N.wordAt 64).toNat < 2^64 → WithQuietPrefix origin (BeforeBoundary F m G) site endN) : WithQuietPrefix origin (BeforeBoundary F m G) nd endN := by
  apply beforeSwap_encode_head (R := WithQuietPrefix origin (BeforeBoundary F m G)) hs hc hst hm hw free
  intro nd N hs hc hst hm hw hp
  dsimp only [t_3c4c_c202] at hs
  packet_steps
  try norm_stack hst
  apply packet_internal (origin := origin) (F := F) (m := m) (G := G) (g := t_306c_c44) (Q := fun mid => ∃ p : U256,
      mid.start.state.stack = p :: Nat.toU256 0x1a0 :: Bytes.toU256 [0x3c,0x60] :: Nat.toU256 0x1a0 ::
        Bytes.toU256 [0x3c,0x66] :: hook :: key :: ret :: 0 :: 0 :: amt :: rest ∧
      0x304 ≤ p.toNat ∧ p.toNat < 2^100 ∧ SwapPacketPrefix mid.start.state.memory M)
    rfl (by decide +kernel) (by decide +kernel) hs hc hst hm hw
  · intro inner mid run cx st mem
    obtain ⟨p, stack, low, high, kept⟩ := (c44_prefix_spec (P := fun _ => True)
      run cx st mem (by decide) (by omega)).2 mid rfl
    change 0x304 ≤ p.toNat at low
    change p.toNat ≤ 0x304 + len.toNat + 0x40 at high
    exact ⟨p, stack, low, by omega, hp.keep (kept.mono (by decide) (by decide))⟩
  · intro mid hs hc hw hpost
    obtain ⟨p, hst, low, high, held⟩ := hpost
    apply packet_finalize (origin := origin) (F := F) (m := m) (G := G) hs hc hst (Memory.ByteEq.refl _) hw held low high
    intro site N hs hc hst hm hw packet sizeLo sizeHi freeLo freeHi
    refine k site N hs hc hst hm hw packet.inputs ?_ sizeHi freeLo freeHi
    have selector := donate_hook_packet_selector sizeLo packet.selector
    exact selector.trans (by decide +kernel)


/-- The deployed encoder allocates the dynamic bytes tail, records its size and enters
the shared CALL helper with the selector and pool inputs intact. -/
theorem beforeSwap_encode_packet {F m nd : Frame.Run.Node} {G : Prop} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : World} {off len params hook key ret amt : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3b7e_c152 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: len :: params :: hook :: key :: ret :: 0 :: 0 :: amt :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (free : M.wordAt 64 = Nat.toU256 0x1a0) (length : len.toNat < 2^64)
    (k : ∀ site N, SFunc.RunSpine cert site (.callNext 139 t_3c66_c202) endN → site.start.context = ctx →
      site.start.state.stack = Bytes.toU256 [0x3f,0x25] :: hook :: Nat.toU256 0x1a0 ::
        Bytes.toU256 [0x3c,0x66] :: hook :: key :: ret :: 0 :: 0 :: amt :: rest →
      site.start.state.memory.ByteEq N → site.start.state.world = W → N.AgreeOn 0x80 0x1a0 M →
      Blanc.Chain.calldataSelector (N.read 0x1c0 (N.wordAt 0x1a0).toNat).1 = V4.selBeforeSwap →
      (N.wordAt 0x1a0).toNat < 2^160 → 0x1c0 ≤ (N.wordAt 64).toNat →
      (N.wordAt 64).toNat < 2^64 → BeforeBoundary F m G site endN) : BeforeBoundary F m G nd endN := by
  refine beforeSwap_encode_packet_from (origin := nd) (F := F) (m := m) hs hc hst hm hw free length ?_ (.refl nd)
  intro site N run cx stack mem world kept sel size lo hi _
  exact k site N run cx stack mem world kept sel size lo hi

/-- The hook child, the two quiet portions of the parent spine surrounding it, and
the manager parameters decoded from that child's return. -/
def BeforeSwapObservation (origin fin : Frame.Run.Node) (ctx : CallContext) (key : V4.PoolKey)
    (M : Memory) (W : World) (rest : List U256) : Prop :=
  ∃ site sp out fee delta adjusted,
      QuietPrefix origin site ∧ Blanc.Chain.nodeSpawn site = some sp ∧
      sp.child.enteredWorld = W ∧ sp.child.message.context.recipient = key.hooks ∧
      sp.child.message.context.caller = ctx.recipient ∧ sp.child.message.context.value = 0 ∧
      Blanc.Chain.calldataSelector sp.child.message.context.calldata = V4.selBeforeSwap ∧
      (∃ resumed, site.parentNext = some resumed ∧ resumed.start.state.world = fin.start.state.world ∧ QuietPrefix resumed fin) ∧
      (∃ g meter sub trail, sp.result = .ok (.success out g meter fin.start.state.world sub trail)) ∧
      out.length = 96 ∧ V4.swapParams ctx.calldata key (some sp) = some ⟨adjusted.toInt,
        decide (Blanc.Chain.calldataWord ctx.calldata 5 ≠ 0), Blanc.Chain.bits (Blanc.Chain.calldataWord ctx.calldata 7) 0 160,
        fee.toNat % 2^24⟩ ∧
      delta.toNat = (if V4.hookHas key.hooks V4.beforeSwapReturnsDeltaBit then Blanc.Chain.replyWord out 1 else 0) ∧
      fin.start.state.stack = fee :: delta :: adjusted :: rest ∧
      fin.start.state.memory.AgreeOn 0x80 0x1a0 M ∧ 0x1c0 ≤ (fin.start.state.memory.wordAt 64).toNat

/-- The taken callback arm, from its first encoder instruction to its return. The
spawn is on this frame's spine, carries the beforeSwap selector, and supplies both
the model parameters and the world observed at the return. -/
theorem beforeSwap_invoked_params {origin F m nd fin : Frame.Run.Node} {M : Memory} {ctx : CallContext}
    {W : World} {key : V4.PoolKey} {off len params ret amt : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3b7e_c152 (some fin)) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: len :: params :: key.hooks.toU256 :: Nat.toU256 0xa0 ::
      ret :: 0 :: 0 :: amt :: rest) (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (rules : ctx.block.rules.stateGas = none) (free : M.wordAt 64 = Nat.toU256 0x1a0)
    (length : len.toNat < 2^64) (feeIn : (M.wordAt 0xe0).toNat % 2^24 = key.fee.val)
    (amtIn : amt.toNat = Blanc.Chain.calldataWord ctx.calldata 6) :
    WithQuietPrefix origin (BeforeBoundary F m (BeforeSwapObservation origin fin ctx key M W rest)) nd (some fin) := by
  intro pre start ahead boundary
  refine beforeSwap_encode_packet_from (origin := origin) (F := F) (m := m) hs hc hst hm hw free length ?_ pre start ahead boundary
  intro atCall N run cx stack mem world kept selector size fLo fHi preCall _ _ _
  have keyFee : (N.wordAt 0xe0).toNat % 2^24 = key.fee.val := by
    rw [Memory.wordAt_eq_of_agreeOn (kept.mono (by decide) (by decide) : N.AgreeOn 0xe0 (0xe0 + 32) M), feeIn]
  obtain ⟨site, sp, out, fee, delta, adj, suffix, spawn, entered, caller, target, value, input,
      resumed, result, olen, model, deltaEq, st, memKeep, freeOut⟩ :=
    beforeSwap_call_params run cx stack mem world rules size fLo (by omega) (by decide) (by decide) keyFee amtIn
  have sel : Blanc.Chain.calldataSelector sp.child.message.context.calldata = V4.selBeforeSwap := by rw [input]; exact selector
  exact ⟨site, sp, out, fee, delta, adj, preCall.trans suffix, spawn, entered, target.trans (toAddress_toU256 _),
    caller, value, sel, resumed, result, olen, model, deltaEq, st, (memKeep.mono (Nat.le_refl _) (by decide)).trans kept, freeOut⟩

end Blanc.Lift.UniswapV4.PoolManager
