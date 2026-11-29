import Blanc.Chain.SegmentBridgeEnd
import Blanc.Lift.UniswapV4.PoolManager.SwapAfterDispatch
import Blanc.Lift.UniswapV4.PoolManager.SwapHookPacket

/-! The selector of the afterSwap callback on the actual manager spine. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- **The afterSwap packet under construction at `base`**, written up to the byte `base + top`:
the selector, the memory under the packet as the encoder found it (`M`), and the three ABI words
the ledger reads, each once it is written: the key's two currencies (words 1 and 2, for a key record
under the packet) and the swap's delta (word 9). -/
structure AfterSwapPacket (N M : Memory) (base key delta : U256) (top : Nat) : Prop where
  selector : (N.read (base.toNat + 32) 4).1 = [0xb4,0x7b,0x2f,0xb1]
  under : N.AgreeOn 0x80 base.toNat M
  currency0 : 100 ≤ top → 0x80 ≤ key.toNat → key.toNat + 64 ≤ base.toNat →
    N.wordAt (base.toNat + 68) = (M.wordAt key.toNat).and mask160W
  currency1 : 132 ≤ top → 0x80 ≤ key.toNat → key.toNat + 64 ≤ base.toNat →
    N.wordAt (base.toNat + 100) = (M.wordAt (key.toNat + 32)).and mask160W
  amount : 356 ≤ top → N.wordAt (base.toNat + 324) = delta

/-- A memory that agrees with the packet's on the packet and under it carries the same packet. -/
theorem AfterSwapPacket.keep {N N' M : Memory} {base key delta : U256} {top : Nat}
    (h : AfterSwapPacket N M base key delta top) (lo : 36 ≤ top)
    (packet : N'.AgreeOn (base.toNat + 32) (base.toNat + top) N) (below : N'.AgreeOn 0x80 base.toNat N) :
    AfterSwapPacket N' M base key delta top :=
  ⟨(Memory.read_eq_of_agreeOn (packet.mono (Nat.le_refl _) (by omega))).trans h.selector, below.trans h.under,
    fun w lo hi => (Memory.wordAt_eq_of_agreeOn (packet.mono (by omega) (by omega))).trans (h.currency0 w lo hi),
    fun w lo hi => (Memory.wordAt_eq_of_agreeOn (packet.mono (by omega) (by omega))).trans (h.currency1 w lo hi),
    fun w => (Memory.wordAt_eq_of_agreeOn (packet.mono (by omega) (by omega))).trans (h.amount w)⟩

/-- Storing the next ABI word at `base + top` extends the packet. The three words the ledger reads
must be the ones stored at their offsets. -/
theorem AfterSwapPacket.store {N N' M : Memory} {base key delta i x : U256} {top : Nat}
    (h : AfterSwapPacket N M base key delta top) (eq : N'.ByteEq (N.write i.toNat x.toBytes))
    (addr : i.toNat = base.toNat + top) (lo : 36 ≤ top) (aligned : top % 32 = 4)
    (w1 : top = 68 → 0x80 ≤ key.toNat → key.toNat + 64 ≤ base.toNat → x = (M.wordAt key.toNat).and mask160W)
    (w2 : top = 100 → 0x80 ≤ key.toNat → key.toNat + 64 ≤ base.toNat →
      x = (M.wordAt (key.toNat + 32)).and mask160W)
    (w9 : top = 324 → x = delta) :
    AfterSwapPacket N' M base key delta (top + 32) := by
  have same : N'.AgreeOn 0 (base.toNat + top) N :=
    Memory.agreeOn_of_byteEq_left eq (Memory.agreeOn_write_of_ge _ _ _ _ _ (Nat.le_of_eq addr.symm))
  have stored : N'.wordAt (base.toNat + top) = x := by
    rw [Memory.wordAt_eq_of_byteEq eq, ← addr]
    exact Memory.wordAt_write_self _ _ _
  have old := h.keep lo (same.mono (Nat.zero_le _) (Nat.le_refl _)) (same.mono (Nat.zero_le _) (by omega))
  refine ⟨old.selector, old.under, fun w keyLo keyHi => ?_, fun w keyLo keyHi => ?_, fun w => ?_⟩
  · rcases Nat.lt_or_ge top 100 with new | done
    · have at68 : top = 68 := by omega
      rw [← w1 at68 keyLo keyHi, ← stored, at68]
    · exact old.currency0 done keyLo keyHi
  · rcases Nat.lt_or_ge top 132 with new | done
    · have at100 : top = 100 := by omega
      rw [← w2 at100 keyLo keyHi, ← stored, at100]
    · exact old.currency1 done keyLo keyHi
  · rcases Nat.lt_or_ge top 356 with new | done
    · have at324 : top = 324 := by omega
      rw [← w9 at324, ← stored, at324]
    · exact old.amount done

private theorem after_store_addr (base k : U256) {top : Nat} (bound : base.toNat + 512 < 2^256)
    (offset : k.toNat = top) (hi : top ≤ 512) : (base + k).toNat = base.toNat + top := by
  rw [WordBits.toNat_add_lt, Nat.mod_eq_of_lt (by omega), offset]

private theorem key_second_word {N M : Memory} {key base : U256} (under : N.AgreeOn 0x80 base.toNat M)
    (keyLo : 0x80 ≤ key.toNat) (keyHi : key.toNat + 64 ≤ base.toNat) (bound : base.toNat + 512 < 2^256) :
    N.wordAt (key + Bytes.toU256 [32]).toNat = M.wordAt (key.toNat + 32) :=
  (congrArg N.wordAt (after_store_addr key _ (top := 32) (by omega) (by decide) (by decide))).trans
    (Memory.wordAt_eq_of_agreeOn (under.mono (by omega) (by omega)))

private theorem after_packet_store {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {f : SFunc} {ctx : CallContext} {N M : Memory}
    {i x base key delta : U256} {rest : List U256} {W : World} {top : Nat}
    (hs : SFunc.RunSpine cert nd (.next (.plain .mstore) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hm : nd.start.state.memory.ByteEq N)
    (hw : nd.start.state.world = W) (packet : AfterSwapPacket N M base key delta top)
    (addr : i.toNat = base.toNat + top) (lo : 36 ≤ top) (aligned : top % 32 = 4)
    (w1 : top = 68 → 0x80 ≤ key.toNat → key.toNat + 64 ≤ base.toNat → x = (M.wordAt key.toNat).and mask160W)
    (w2 : top = 100 → 0x80 ≤ key.toNat → key.toNat + 64 ≤ base.toNat →
      x = (M.wordAt (key.toNat + 32)).and mask160W)
    (w9 : top = 324 → x = delta)
    (k : ∀ nx N', SFunc.RunSpine cert nx f endN → nx.start.context = ctx → nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq N' → nx.start.state.world = W →
      AfterSwapPacket N' M base key delta (top + 32) → R nx endN) : R nd endN := by
  apply cpsStep_mstore_opaque hs hc hst hm hw
  intro nx N' hs hc hst hm hw eq
  exact k _ _ hs hc hst hm hw (packet.store eq addr lo aligned w1 w2 w9)

/-- Store the next ABI word of the packet. The optional term proves that a word the ledger reads
is the stored one. -/
local syntax "after_argument_store" ("keeping " term)? : tactic

local macro_rules
  | `(tactic| after_argument_store $[keeping $word]?) => do
    let hs := Lean.mkIdent `hs
    let hc := Lean.mkIdent `hc
    let hst := Lean.mkIdent `hst
    let hm := Lean.mkIdent `hm
    let hw := Lean.mkIdent `hw
    let hp := Lean.mkIdent `hp
    let bound := Lean.mkIdent `bound
    let special ← match word with
      | some w => `(tactic| exact fun _ => $w)
      | none => `(tactic| fail "the stored word is one the packet keeps")
    `(tactic|
      (refine after_packet_store $hs $hc $hst $hm $hw $hp (by
           try rw [WordBits.U256.add_assoc]
           exact after_store_addr _ _ $bound (by decide) (by decide)) (by decide) (by decide)
         (by first | exact fun h => absurd h (by decide) | ($special:tactic))
         (by first | exact fun h => absurd h (by decide) | ($special:tactic))
         (by first | exact fun h => absurd h (by decide) | ($special:tactic)) ?_
       ; intro _ _ $hs $hc $hst $hm $hw $hp))

private theorem afterSwap_params_packet {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {M A : Memory} {W : World}
    {params len off key hook unspec spec delta ret base : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3c16_c197 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = params :: Bytes.toU256 [0x3e,0xe1] :: len :: off :: Bytes.toU256 [0x38,0xef] :: base :: Bytes.toU256 [0x3e,0xfc] ::
        base :: hook :: Bytes.toU256 [0x18,0xed] :: Bytes.toU256 [0x3f,0x08] :: unspec :: Bytes.toU256 [0x3f,0x0e] ::
        spec :: delta :: ret :: params :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hp : AfterSwapPacket M A base key delta 228) (bound : base.toNat + 512 < 2^256)
    (k : ∀ nx N, SFunc.RunSpine cert nx (.callNext 44 t_38ef_c203) endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 [0x30,0x6c] :: off :: len :: (base + Bytes.toU256 [0x01,0x84]) ::
        Bytes.toU256 [0x38,0xef] :: base :: Bytes.toU256 [0x3e,0xfc] :: base :: hook :: Bytes.toU256 [0x18,0xed] ::
        Bytes.toU256 [0x3f,0x08] :: unspec :: Bytes.toU256 [0x3f,0x0e] :: spec :: delta :: ret :: params :: rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W →
      AfterSwapPacket N A base key delta 388 → R nx endN) : R nd endN := by
  dsimp only [t_3c16_c197] at hs
  iterate 8 step_spine
  after_argument_store
  iterate 7 step_spine
  after_argument_store
  iterate 8 step_spine
  after_argument_store
  apply cpsStep_jump (f := t_3ee1_c203) rfl hs hc hst hm hw
  intro nx hs hc hst hm hw
  dsimp only [t_3ee1_c203] at hs
  iterate 5 step_spine
  after_argument_store keeping rfl
  iterate 4 step_spine
  after_argument_store
  iterate 5 step_spine
  try norm_stack hst
  exact k _ _ hs hc hst hm hw hp

/-- Starting at the enabled callback encoder, all fixed ABI fields are stored after
the four selector bytes: the packet keeps the key's two currencies and the swap's delta. The
dynamic bytes copy starts at base plus 388. -/
theorem afterSwap_fixed_packet {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {params len off key hook unspec spec delta ret base : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3e40_c156 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = params :: len :: off :: key :: hook :: unspec :: spec :: delta :: ret :: params :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (free : M.wordAt 64 = base) (bound : base.toNat + 512 < 2^256)
    (k : ∀ nx N, SFunc.RunSpine cert nx (.callNext 44 t_38ef_c203) endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 [0x30,0x6c] :: off :: len :: (base + Bytes.toU256 [0x01,0x84]) ::
        Bytes.toU256 [0x38,0xef] :: base :: Bytes.toU256 [0x3e,0xfc] :: base :: hook :: Bytes.toU256 [0x18,0xed] ::
        Bytes.toU256 [0x3f,0x08] :: unspec :: Bytes.toU256 [0x3f,0x0e] :: spec :: delta :: ret :: params :: rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W →
      AfterSwapPacket N M base key delta 388 → R nx endN) : R nd endN := by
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
  have hp : AfterSwapPacket N M base key delta 36 :=
    ⟨(Memory.read_eq_of_byteEq' eq _ 4).trans ((hookSelector_write _ _ _).trans (by decide)),
      Memory.agreeOn_of_byteEq_left eq (Memory.agreeOn_write_of_ge _ _ _ _ _ (Nat.le_add_right _ _)),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  iterate 4 step_spine
  after_argument_store
  iterate 13 step_spine
  try norm_stack hst
  after_argument_store keeping fun keyLo keyHi =>
    congrArg (·.and mask160W) (Memory.wordAt_eq_of_agreeOn (hp.under.mono keyLo (by omega)))
  iterate 9 step_spine
  after_argument_store keeping fun keyLo keyHi =>
    congrArg (·.and mask160W) (key_second_word hp.under keyLo keyHi bound)
  iterate 9 step_spine
  after_argument_store
  iterate 9 step_spine
  after_argument_store
  iterate 5 step_spine
  try norm_stack hst
  after_argument_store
  apply cpsStep_jump (f := t_3c16_c197) rfl hs hc hst hm hw
  intro nx hs hc hst hm hw
  exact afterSwap_params_packet hs hc hst hm hw hp bound k

private def afterPacketSize (base p : U256) : U256 := (p - base) + Nat.toU256 (2^256 - 32)

private theorem afterPacketSize_nat {base p : U256} (lo : base.toNat + 388 ≤ p.toNat) (hi : p.toNat < 2^100) :
    (afterPacketSize base p).toNat = p.toNat - (base.toNat + 32) := by
  rw [afterPacketSize, WordBits.toNat_add_lt, U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr (by omega)),
    U256.toNat_toU256_of_lt (by decide)]
  omega

/-- Allocating the completed packet keeps its words and stores its byte length. The remaining
hook router receives the original target, the packet's length-word address and whether the
hook's address asks for its returned delta (flag bit 4). -/
private theorem afterSwap_allocated {origin F m nd : Frame.Run.Node} {G : Prop} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M A : Memory} {W : World} {p base key delta hook : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_38ef_c203 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = p :: base :: Bytes.toU256 [0x3e,0xfc] :: base :: hook :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W) (hp : AfterSwapPacket M A base key delta 388)
    (baseLo : 0x1c0 ≤ base.toNat) (lo : base.toNat + 388 ≤ p.toNat) (hi : p.toNat < 2^100)
    (k : ∀ call N, SFunc.RunSpine cert call (.callNext 199 t_18ed_c203) endN → call.start.context = ctx →
      call.start.state.stack = Bytes.toU256 [0x45,0x9f] :: hook :: base :: ((hook.and (Bytes.toU256 [4])).eqCheck 0).eqCheck 0 :: rest →
      call.start.state.memory.ByteEq N → call.start.state.world = W → AfterSwapPacket N A base key delta 388 →
      356 ≤ (N.wordAt base.toNat).toNat → (N.wordAt base.toNat).toNat < 2^160 →
      0x1c0 ≤ (N.wordAt 64).toNat → (N.wordAt 64).toNat < 2^64 →
      WithQuietPrefix origin (BeforeBoundary F m G) call endN) : WithQuietPrefix origin (BeforeBoundary F m G) nd endN := by
  let R : Frame.Run.Node → Option Frame.Run.Node → Prop := WithQuietPrefix origin (BeforeBoundary F m G)
  let _ : SpineStep R := inferInstanceAs (SpineStep (WithQuietPrefix origin (BeforeBoundary F m G)))
  change R nd endN
  let size := afterPacketSize base p
  let newFree := base + (((p-base) + 0x1f) &&& Nat.toU256 (2^256-32))
  let N := (M.write base.toNat size.toBytes).write 64 newFree.toBytes
  have packet : N.AgreeOn (base.toNat + 32) (base.toNat + 388) M :=
    (Memory.agreeOn_write_of_lt _ _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans
      (Memory.agreeOn_write_of_lt _ _ _ _ _ (by rw [U256.length_toBytes]))
  have below : N.AgreeOn 0x80 base.toNat M :=
    (Memory.agreeOn_write_of_lt _ _ _ _ _ (by rw [U256.length_toBytes]; omega)).trans
      (Memory.agreeOn_write_of_ge _ _ _ _ _ (Nat.le_refl _))
  have stored : N.wordAt base.toNat = size :=
    (Memory.wordAt_write_disjoint _ _ _ _ (.inl (by rw [U256.length_toBytes]; omega))).trans (Memory.wordAt_write_self _ _ _)
  have freeEq : N.wordAt 64 = newFree := Memory.wordAt_write_self _ _ _
  dsimp only [t_38ef_c203] at hs
  step_spine_all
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
    refine k _ N hs hc hst hm hw (hp.keep (by decide) packet below) (by omega) (by omega) ?_ ?_
    · rw [freeEq]; omega
    · rwa [freeEq]

/-- The dynamic copy and final allocation preserve the fixed afterSwap packet. The router
sees the exact packet in the manager's memory, above the two halves of the before-callback's
delta and the swap's own. -/
theorem afterSwap_complete_packet {origin F m nd : Frame.Run.Node} {G : Prop} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : World} {params len off key hook unspec spec delta ret base : U256}
    {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3e40_c156 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = params :: len :: off :: key :: hook :: unspec :: spec :: delta :: ret :: params :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (free : M.wordAt 64 = base) (baseLo : 0x1c0 ≤ base.toNat) (baseHi : base.toNat < 2^64) (length : len.toNat < 2^64)
    (k : ∀ call N, SFunc.RunSpine cert call (.callNext 199 t_18ed_c203) endN → call.start.context = ctx →
      call.start.state.stack = Bytes.toU256 [0x45,0x9f] :: hook :: base :: ((hook.and (Bytes.toU256 [4])).eqCheck 0).eqCheck 0 ::
        Bytes.toU256 [0x18,0xed] :: Bytes.toU256 [0x3f,0x08] :: unspec :: Bytes.toU256 [0x3f,0x0e] :: spec :: delta ::
        ret :: params :: rest →
      call.start.state.memory.ByteEq N → call.start.state.world = W → AfterSwapPacket N M base key delta 388 →
      356 ≤ (N.wordAt base.toNat).toNat → (N.wordAt base.toNat).toNat < 2^160 →
      0x1c0 ≤ (N.wordAt 64).toNat → (N.wordAt 64).toNat < 2^64 →
      WithQuietPrefix origin (BeforeBoundary F m G) call endN) : WithQuietPrefix origin (BeforeBoundary F m G) nd endN := by
  refine afterSwap_fixed_packet (R := WithQuietPrefix origin (BeforeBoundary F m G)) (key := key) hs hc hst hm hw free
    (by omega) ?_
  intro copy N hs hc hst hm hw fixed
  have dest : (base + Bytes.toU256 [1,0x84]).toNat = base.toNat + 388 := by
    rw [WordBits.toNat_add_lt, show (Bytes.toU256 [1,0x84]).toNat = 388 by decide, Nat.mod_eq_of_lt (by omega)]
  refine WithQuietPrefix.readCall (g := t_306c_c44) (entry := fun _ => false) (fun _ _ h _ => by cases h)
    rfl (by decide +kernel) entriesNoWorldWrite_ok (by decide +kernel) hs hc hst hm hw
    (Q := fun mid => ∃ p : U256, mid.start.state.stack = p :: base :: Bytes.toU256 [0x3e,0xfc] :: base :: hook ::
      Bytes.toU256 [0x18,0xed] :: Bytes.toU256 [0x3f,0x08] :: unspec :: Bytes.toU256 [0x3f,0x0e] :: spec :: delta :: ret :: params :: rest ∧
      base.toNat + 388 ≤ p.toNat ∧ p.toNat < 2^100 ∧ AfterSwapPacket mid.start.state.memory M base key delta 388) ?_ ?_
  · intro inner mid run cx st mem _
    obtain ⟨p, stack, low, high, kept⟩ := (c44_prefix_spec (P := fun _ => True) run cx st mem (by omega) (by omega)).2 mid rfl
    rw [dest] at low high kept
    exact ⟨p, stack, low, by omega, fixed.keep (by decide) (kept.mono (Nat.zero_le _) (Nat.le_refl _))
      (kept.mono (Nat.zero_le _) (by omega))⟩
  · intro mid hs hc data hw
    obtain ⟨p, hst, lo, hi, hp⟩ := data
    exact afterSwap_allocated hs hc hst (Memory.ByteEq.refl _) hw hp baseLo lo hi k

/-- The statement's `k`-th calldata word of a packet read from memory is the memory word at its
offset. -/
theorem calldataWord_read (mem : Memory) (off size k : Nat) (fits : 4 + 32 * k + 32 ≤ size) :
    Blanc.Chain.calldataWord (mem.read off size).1 k = (mem.wordAt (off + (4 + 32 * k))).toNat := by
  have split : (mem.read off size).1 = (mem.read off (4 + 32 * k)).1 ++
      ((mem.read (off + (4 + 32 * k)) 32).1 ++ (mem.read (off + (4 + 32 * k) + 32) (size - (4 + 32 * k + 32))).1) := by
    rw [← Memory.read_append, ← Memory.read_append]
    congr 2
    omega
  unfold Blanc.Chain.calldataWord Memory.wordAt
  rw [split, List.drop_left' (Memory.read_length _ _ _), List.append_assoc,
    List.take_left' (Memory.read_length _ _ _)]

/-- **What the hook receives.** The completed packet, read as the callback's calldata, selects
`afterSwap` and carries the swap's delta as its ninth word; for a key record under the packet its
first two words are the key's currencies. -/
theorem AfterSwapPacket.calldata {N M : Memory} {base key delta : U256} {size : Nat}
    (h : AfterSwapPacket N M base key delta 388) (enough : 356 ≤ size) :
    calldataSelector (N.read (base.toNat + 32) size).1 = V4.selAfterSwap ∧
      Blanc.Chain.calldataWord (N.read (base.toNat + 32) size).1 9 = delta.toNat ∧
      (0x80 ≤ key.toNat → key.toNat + 64 ≤ base.toNat →
        Blanc.Chain.calldataWord (N.read (base.toNat + 32) size).1 1 = ((M.wordAt key.toNat).and mask160W).toNat ∧
        Blanc.Chain.calldataWord (N.read (base.toNat + 32) size).1 2 =
          ((M.wordAt (key.toNat + 32)).and mask160W).toNat) := by
  refine ⟨(donate_hook_packet_selector (by omega) h.selector).trans (by decide +kernel), ?_, fun keyLo keyHi => ⟨?_, ?_⟩⟩
  · rw [calldataWord_read _ _ _ _ (by omega), ← h.amount (by decide)]
  · rw [calldataWord_read _ _ _ _ (by omega), ← h.currency0 (by decide) keyLo keyHi]
  · rw [calldataWord_read _ _ _ _ (by omega), ← h.currency1 (by decide) keyLo keyHi]

/-- On a successful frame the enabled encoder supplies the first physical child. Its
message has the selected hook address, the original manager world and the afterSwap
selector from the completed packet; the call site is at that world too. -/
theorem AfterSwapEncoderAt.first_child {origin encoder : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {ctx : CallContext} {M : Memory} {W : World} {hook key params delta off len unspec spec ret : U256}
    {rest : List U256}
    (enc : AfterSwapEncoderAt origin encoder endN ctx M W hook key params delta off len unspec spec ret rest)
    (finish : Frame.rawFinished origin.exit = true) (rules : ctx.block.rules.stateGas = none)
    (baseLo : 0x1c0 ≤ (M.wordAt 64).toNat) (baseHi : (M.wordAt 64).toNat < 2^64) (length : len.toNat < 2^64) :
    ∃ site sp, V4.Proof.firstCallNode origin = some site ∧ nodeSpawn site = some sp ∧
      site.start.state.world = W ∧
      sp.child.enteredWorld = W ∧ sp.child.message.context.caller = ctx.recipient ∧
      sp.child.message.context.recipient = hook.toAddress ∧ sp.child.message.context.value = 0 ∧
      calldataSelector sp.child.message.context.calldata = V4.selAfterSwap := by
  obtain ⟨last, atLast, final⟩ := spine_last_finish origin.run finish
  have member : last ∈ Frame.Run.spine origin.run := List.mem_of_getElem? (by rwa [← List.getLast?_eq_getElem?])
  have bound : (IsCallNode last || IsFinishNode last) = true := by rw [final, Bool.or_true]
  let G := ∃ site sp, V4.Proof.firstCallNode origin = some site ∧ nodeSpawn site = some sp ∧
    site.start.state.world = W ∧
    sp.child.enteredWorld = W ∧ sp.child.message.context.caller = ctx.recipient ∧
    sp.child.message.context.recipient = hook.toAddress ∧ sp.child.message.context.value = 0 ∧
    calldataSelector sp.child.message.context.calldata = V4.selAfterSwap
  let R := WithQuietPrefix origin (BeforeBoundary origin last G)
  let _ : SpineStep R := inferInstanceAs (SpineStep (WithQuietPrefix origin (BeforeBoundary origin last G)))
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
  intro call N run cx stack mem world packet size sizeHi fLo fHi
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
  obtain ⟨site, walk, atWorld, sp, out, spawn, sender, target, value, input, entered,
      ⟨resumed, next, _, _⟩, _⟩ := c139_returned_child body cx stack mem world rules sizeHi fLo (by omega)
  have first : V4.Proof.firstCallNode origin = some site := by
    unfold V4.Proof.firstCallNode
    rw [(pre.trans walk).findCall, spine_of_parentNext_some next, List.find?_cons_of_pos (callNode_resumed_kind spawn next).1]
  have at32 : (M.wordAt 64 + Bytes.toU256 [32]).toNat = (M.wordAt 64).toNat + 32 := by
    rw [WordBits.toNat_add_lt, show (Bytes.toU256 [32]).toNat = 32 by decide, Nat.mod_eq_of_lt (by omega)]
  rw [at32] at input
  exact ⟨site, sp, first, spawn, atWorld, entered.trans atWorld, sender, target, value, input ▸ (packet.calldata size).1⟩

/-- From a swap event reached without an earlier call, the remaining frame cannot
select a beforeSwap callback. -/
theorem swapEvent_beforeCall_none {origin event : Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {a : SwapCallerResult} {x y free : U256} (run : SFunc.RunSpine cert event t_06e6_c7 none)
    (hc : event.start.context = ctx) (hs : event.start.state.stack = x :: y :: a.eventStack)
    (hm : event.start.state.memory.ByteEq M) (hw : event.start.state.world = W)
    (freeWord : M.wordAt 64 = free) (baseLo : 0x1c0 ≤ free.toNat) (baseHi : free.toNat < 2^64)
    (length : a.dataLen.toNat < 2^64) (_zero : a.beforeDelta = 0) (pre : QuietPrefix origin event)
    (finish : Frame.rawFinished origin.exit = true) (rules : ctx.block.rules.stateGas = none) :
    V4.Proof.beforeCall origin V4.selBeforeSwap = none := by
  rcases swapEvent_afterDispatch run hc hs hm hw freeWord (by omega) pre with noCall | ⟨N, encoder, ek, enc, kept⟩
  · simp only [V4.Proof.beforeCall, noCall]
  · have freeEq : N.wordAt 64 = free := (Memory.wordAt_eq_of_agreeOn (kept.mono (Nat.zero_le _) (by omega))).trans freeWord
    obtain ⟨site, sp, first, spawn, _, _, _, _, _, selector⟩ := enc.first_child finish rules
      (freeEq ▸ baseLo) (freeEq ▸ baseHi) length
    simp only [V4.Proof.beforeCall, first, spawn, selector, ite_eq_right (by decide +kernel : V4.selAfterSwap ≠ V4.selBeforeSwap)]

end Blanc.Lift.UniswapV4.PoolManager
