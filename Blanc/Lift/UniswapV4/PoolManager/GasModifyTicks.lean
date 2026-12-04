import Blanc.Lift.UniswapV4.PoolManager.GasModifyHead
import Blanc.Lift.UniswapV4.PoolManager.GasModifyTicksA
import Blanc.Lift.UniswapV4.PoolManager.GasModifyTicksB
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityUpper

/-!
# W12: the manager's `modifyLiquidity`, the two tick updates of a removal walked with their gas

From the head's last state (`head_walk`, the test of the liquidity delta against zero at pc
`0x1659`), for a delta that is not zero, to the test of the lower tick's flip flag at pc `0x1c5e`:
210 own steps, at most **49179 gas** (`ticks_walk`; 53692 from the frame's entry). For each of the
two ticks in turn: the tick's slot (`ticks[tick]`, the tick hashed with the pool's slot plus
`4`); its first word read (`SLOAD`, priced cold); the gross liquidity lowered by the amount
(`LiquidityMath.addDelta`, tested for underflow) and found not zero before; the net liquidity
moved by the amount (the lower tick's down, the upper tick's up, each tested for an `int128`);
the word written back (`SSTORE`, priced at its worst case `22100`); and the flip flag and the
gross liquidity after kept in memory.

The world the stretch ends in is the entry world with the two words written (`worldLower`,
`worldTicks`): the second read is of the world after the first write, so no premise about the two
slots being apart is made here.
-/

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- **The two tick updates of a removal, walked** (pc `0x1659` to `0x1c5e`, 210 own steps, at most
49179 gas: two storage reads priced cold and two writes priced at `22100`): from the head's
last state, with a liquidity delta that is not zero and the tests of `TickFacts` passing, the
frame reaches the test of the lower tick's flip flag, in the world with both ticks' first
words written, having spent exactly the count stated of a start figure `G'` between `G` and
`G + 48200`. -/
theorem ticks_walk {s : Frame.State} {G : Nat} (R : Req ctx) (T : TickFacts W ctx)
    (h590 : Sh W s [0x1b25, (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))), 0x0, 0x140,
      (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw ctx 0xc4)), (U256.signextend 0xf
      (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0, 0x1c0, 0x5a6bcfda]
      (mm27 ctx) G 4513)
    (hg : 53692 ≤ G)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 48200 → Sh (worldTicks W ctx) s' [0x1c85, (U256.eqCheck
      (lowerSame W ctx) 0), 0x0, 0x140, (poolId ctx), 0x280, 0x164, 0x0, (U256.signextend 0x2 (cw
      ctx 0xc4)), (U256.signextend 0xf (cw ctx 0xe4)), (U256.signextend 0x2 (cw ctx 0xa4)), 0xa0,
      0x1c0, 0x5a6bcfda]
      (mm35 W ctx) G' 53692 → Reach ⟨0x1c5e, ctx, s'⟩ P) :
    Reach ⟨0x1659, ctx, s⟩ P := by
  refine tb0 R T h590 (by omega) fun s1 G1 l1 u1 q1 => ?_
  refine tb1 R T q1 (by omega) fun s2 G2 l2 u2 q2 => ?_
  refine tb2 R T q2 (by omega) fun s3 G3 l3 u3 q3 => ?_
  refine tb3 R T q3 (by omega) fun s4 G4 l4 u4 q4 => ?_
  refine tb4 R q4 (by omega) fun s5 G5 l5 u5 q5 => ?_
  refine tb5 R T q5 (by omega) fun s6 G6 l6 u6 q6 => ?_
  refine tb6 R T q6 (by omega) fun s7 G7 l7 u7 q7 => ?_
  refine tb7 R T q7 (by omega) fun s8 G8 l8 u8 q8 => ?_
  refine tb8 R T q8 (by omega) fun s9 G9 l9 u9 q9 => ?_
  exact k _ _ (by omega) (by omega) q9

/-- The bitmap helper uses only its first two scratch words. -/
def flipTickMemory (m : Memory) (bitmapBase tick spacing : U256) : Memory :=
  (m.write 0 (flipWordPos tick spacing).toBytes).write 32 bitmapBase.toBytes

/-- The bitmap helper XORs the selected bit of the current word. -/
def flipTickWorld (W : World) (ctx : CallContext) (bitmapBase tick spacing : U256) : World :=
  let slot := keccakTwoWords (flipWordPos tick spacing) bitmapBase
  sstoreWorld W ctx.recipient slot ((sget W ctx slot).xor (flipMask tick spacing))

theorem flipTickMemory_size {m : Memory} (paid : m.size = 768) (bitmapBase tick spacing : U256) :
    (flipTickMemory m bitmapBase tick spacing).size = 768 := by
  have first := (size_mstore paid (by decide) 0 (flipWordPos tick spacing)).trans
    (by decide : memorySizeAfterAccess 768 0 32 = 768)
  exact (size_mstore first (by decide) 32 bitmapBase).trans (by decide)

private theorem flipTick_align {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    {bitmapBase tick spacing ret : U256} (hc : ctx.code = code)
    (h : Sh W s (bitmapBase :: tick :: spacing :: ret :: S) m G c)
    (aligned : (U256.signextend 2 tick).smod (U256.signextend 2 spacing) = 0)
    (gas : c + 53 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ s', Sh W s' (U256.signextend 2 tick :: U256.signextend 2 spacing :: bitmapBase ::
      ret :: S) m G (c + 53) → Reach ⟨0x411e, ctx, s'⟩ P) :
    Reach ⟨0x410c, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x410c) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) rfl fun _ h1 => ?_
  refine h1.swap hc 1 (S' := spacing :: tick :: bitmapBase :: ret :: S) rfl (pc := 0x410d) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 4) rfl fun _ h4 => ?_
  refine h4.swap hc 0 (S' := tick :: spacing :: bitmapBase :: ret :: S) rfl (pc := 0x410e) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 7) rfl fun _ h7 => ?_
  refine h7.push hc (pc := 0x410f) [0x02] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega) 2
    (c + 10) rfl rfl fun _ h10 => ?_
  refine h10.binLow hc (pc := 0x4111) (op := .signextend) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega) (U256.signextend 2 tick) rfl
    (c + 15) rfl fun _ h15 => ?_
  refine h15.swap hc 0 (S' := spacing :: U256.signextend 2 tick :: bitmapBase :: ret :: S) rfl (pc := 0x4112) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 18) rfl fun _ h18 => ?_
  refine h18.push hc (pc := 0x4113) [0x02] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega) 2
    (c + 21) rfl rfl fun _ h21 => ?_
  refine h21.binLow hc (pc := 0x4115) (op := .signextend) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega) (U256.signextend 2 spacing) rfl
    (c + 26) rfl fun _ h26 => ?_
  refine h26.swap hc 0 (S' := U256.signextend 2 tick :: U256.signextend 2 spacing :: bitmapBase :: ret :: S) rfl (pc := 0x4116) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 29) rfl fun _ h29 => ?_
  refine h29.dup hc 1 rfl (pc := 0x4117)
    (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega)
    (c + 32) rfl fun _ h32 => ?_
  refine h32.dup hc 1 rfl (pc := 0x4118)
    (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega)
    (c + 35) rfl fun _ h35 => ?_
  refine h35.binLow hc (pc := 0x4119) (op := .smod) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega) 0 aligned
    (c + 40) rfl fun _ h40 => ?_
  refine h40.push hc (pc := 0x411a) [0x41, 0x3a] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x413a
    (c + 43) rfl rfl fun _ h43 => ?_
  refine h43.jumpi_fall hc (pc := 0x411d) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 53) rfl fun _ h53 => ?_
  exact k _ h53

private theorem flipTick_hash {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    {bitmapBase tick spacing ret : U256} (hc : ctx.code = code)
    (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (h : Sh W s (U256.signextend 2 tick :: U256.signextend 2 spacing :: bitmapBase :: ret :: S)
      m G (c + 53))
    (paid : m.size = 768) (gas : c + 134 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ s', Sh W s' (keccakTwoWords (flipWordPos tick spacing) bitmapBase ::
      0xff :: 1 :: flipCompressed tick spacing :: ret :: S)
      (flipTickMemory m bitmapBase tick spacing) G (c + 134) → Reach ⟨0x4131, ctx, s'⟩ P) :
    Reach ⟨0x411e, ctx, s⟩ P := by
  have opcodes := forks_opcodes _ fork
  let compressed := flipCompressed tick spacing
  let word := flipWordPos tick spacing
  let slot := keccakTwoWords word bitmapBase
  let scratch := flipTickMemory m bitmapBase tick spacing
  let firstMemory := m.write 0 word.toBytes
  have firstSize : firstMemory.size = 768 := (size_mstore paid (by decide) 0 word).trans
    (by decide : memorySizeAfterAccess 768 0 32 = 768)
  have scratchSize : scratch.size = 768 := flipTickMemory_size paid bitmapBase tick spacing
  have posWord : scratch.wordAt 0 = word :=
    (wordAt_mstore_ne _ 0 32 _ (by decide)).trans (wordAt_mstore _ 0 _)
  have baseWord : scratch.wordAt 32 = bitmapBase := wordAt_mstore _ 32 _
  have hash := scratch_hash scratch word bitmapBase posWord baseWord
  refine h.binLow hc (pc := 0x411e) (op := .sdiv) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega) compressed rfl
    (c + 58) rfl fun _ h58 => ?_
  refine h58.swap hc 0 (S' := bitmapBase :: compressed :: ret :: S) rfl (pc := 0x411f) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 61) rfl fun _ h61 => ?_
  refine h61.dup hc 1 rfl (pc := 0x4120)
    (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega)
    (c + 64) rfl fun _ h64 => ?_
  refine h64.push hc (pc := 0x4121) [0x08] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega) 8
    (c + 67) rfl rfl fun _ h67 => ?_
  refine h67.sar hc (pc := 0x4123)
    (nextAt_trie (by decide +kernel)) opcodes.2 (by omega) (by simp only [List.length_cons]; omega) word rfl
    (c + 70) rfl fun _ h70 => ?_
  refine h70.push0 hc (pc := 0x4124) (by decide)
    (nextAt_trie (by decide +kernel)) opcodes.1 (by omega) (by simp only [List.length_cons]; omega)
    (c + 72) rfl fun _ h72 => ?_
  refine h72.mstore hc (pc := 0x4125) (k := 3) (nextAt_trie (by decide +kernel)) (by rw [paid] <;> decide) (by omega)
    (c + 75) rfl fun _ h75 => ?_
  refine h75.push hc (pc := 0x4126) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x20
    (c + 78) rfl rfl fun _ h78 => ?_
  change Sh W _ (0x20 :: bitmapBase :: compressed :: ret :: S) firstMemory G (c + 78) at h78
  refine h78.mstore hc (pc := 0x4128) (k := 3) (nextAt_trie (by decide +kernel))
    (by rw [firstSize] <;> decide) (by omega) (c + 81) rfl fun _ h81 => ?_
  refine h81.push hc (pc := 0x4129) [0x01] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega) 1
    (c + 84) rfl rfl fun _ h84 => ?_
  refine h84.push hc (pc := 0x412b) [0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega) 0xff
    (c + 87) rfl rfl fun _ h87 => ?_
  refine h87.push hc (pc := 0x412d) [0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x40
    (c + 90) rfl rfl fun _ h90 => ?_
  refine h90.push0 hc (pc := 0x412f) (by decide)
    (nextAt_trie (by decide +kernel)) opcodes.1 (by omega) (by simp only [List.length_cons]; omega)
    (c + 92) rfl fun _ h92 => ?_
  change Sh W _ (0 :: 0x40 :: 0xff :: 1 :: compressed :: ret :: S) scratch G (c + 92) at h92
  refine h92.keccak hc (pc := 0x4130) (k := 42)
    (nextAt_trie (by decide +kernel)) (by rw [scratchSize]; decide) (by decide) (by omega) (by simp only [List.length_cons]; omega) slot hash
    (c + 134) rfl fun _ h134 => ?_
  exact k _ h134

private theorem flipTick_store {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    {slot compressed ret : U256} (hc : ctx.code = code)
    (fork : ctx.block.fork ∈ Blanc.Chain.forks) (notStatic : ctx.isStatic = false)
    (h : Sh W s (slot :: 0xff :: 1 :: compressed :: ret :: S) m G (c + 134))
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 24360 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 24100 →
      Sh (sstoreWorld W ctx.recipient slot
        ((sget W ctx slot).xor ((1 : U256) <<< (compressed.and 0xff).toNat))) s' S m G' (c + 24360) →
        Reach ⟨ret.toNat, ctx, s'⟩ P) :
    Reach ⟨0x4131, ctx, s⟩ P := by
  have opcodes := forks_opcodes _ fork
  let mask := (1 : U256) <<< (compressed.and 0xff).toNat
  refine h.swap hc 2 (S' := compressed :: 0xff :: 1 :: slot :: ret :: S) rfl (pc := 0x4131) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 137) rfl fun _ h137 => ?_
  refine h137.bin hc (pc := 0x4132) (op := .and) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega) (compressed.and 0xff) rfl
    (c + 140) rfl fun _ h140 => ?_
  refine h140.shl hc (pc := 0x4133)
    (nextAt_trie (by decide +kernel)) opcodes.2 (by omega) (by simp only [List.length_cons]; omega) mask rfl
    (c + 143) rfl fun _ h143 => ?_
  refine h143.dup hc 1 rfl (pc := 0x4134)
    (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega)
    (c + 146) rfl fun _ h146 => ?_
  refine h146.sload hc (pc := 0x4135)
    (nextAt_trie (by decide +kernel)) fork (by omega) (by simp only [List.length_cons]; omega)
    (c + 2246) (by omega) fun _ loadStart loadLower loadUpper h2246 => ?_
  change G ≤ loadStart at loadLower
  change loadStart ≤ G + 2000 at loadUpper
  refine h2246.bin hc (pc := 0x4136) (op := .xor) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega) ((sget W ctx slot).xor mask) rfl
    (c + 2249) rfl fun _ h2249 => ?_
  refine h2249.swap hc 0 (S' := slot :: (sget W ctx slot).xor mask :: ret :: S) rfl (pc := 0x4137) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 2252) rfl fun _ h2252 => ?_
  refine h2252.sstore hc (pc := 0x4138) (nextAt_trie (by decide +kernel)) fork notStatic (by omega)
    (c + 24352) (by omega) fun _ writeStart writeLower writeUpper h24352 => ?_
  change loadStart ≤ writeStart at writeLower
  change writeStart ≤ loadStart + 22100 at writeUpper
  refine h24352.jump hc (pc := 0x4139) (jumpAt_trie (by decide +kernel)) dest (by omega) ret.toNat
    (c + 24360) rfl rfl fun state ready => ?_
  exact k state writeStart (by omega) (by omega) ready

/-- The deployed bitmap helper for an aligned tick, from its entry to the caller's return
destination. It spends at most 24,360 gas, pricing the load and store at their worst case. -/
theorem flipTick_forward {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    {bitmapBase tick spacing ret : U256} (hc : ctx.code = code)
    (fork : ctx.block.fork ∈ Blanc.Chain.forks) (notStatic : ctx.isStatic = false)
    (h : Sh W s (bitmapBase :: tick :: spacing :: ret :: S) m G c)
    (paid : m.size = 768)
    (aligned : (U256.signextend 2 tick).smod (U256.signextend 2 spacing) = 0)
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 24360 ≤ G)
    (room : S.length + 8 < 1024)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 24100 →
      Sh (flipTickWorld W ctx bitmapBase tick spacing) s' S (flipTickMemory m bitmapBase tick spacing)
        G' (c + 24360) → Reach ⟨ret.toNat, ctx, s'⟩ P) :
    Reach ⟨0x410c, ctx, s⟩ P := by
  refine flipTick_align hc h aligned (by omega) room fun _ alignedState => ?_
  refine flipTick_hash hc fork (tick := tick) (spacing := spacing)
    alignedState paid (by omega) room fun _ storedHash => ?_
  exact flipTick_store hc fork notStatic storedHash dest gas room k

private theorem mm35_w80 (W : World) (ctx : CallContext) :
    (mm35 W ctx).wordAt (U256.toNat 0x80) = poolSlot ctx :=
  (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x2c0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x2e0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x280) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x2a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    mm27_w80 ctx

private theorem mm35_w240 (W : World) (ctx : CallContext) :
    (mm35 W ctx).wordAt (U256.toNat 0x240) = U256.signextend 0x2 (cw ctx 0x64) :=
  (wordAt_mstore_ne _ (U256.toNat 0x240) (U256.toNat 0x2c0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x240) (U256.toNat 0x2e0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x240) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x240) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x240) (U256.toNat 0x280) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x240) (U256.toNat 0x2a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x240) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x240) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x240) (U256.toNat 0x2e0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x240) (U256.toNat 0x2c0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x240) (U256.toNat 0x2a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x240) (U256.toNat 0x280) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x240) (U256.toNat 0x40) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x240) (U256.toNat 0x260) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x240) _

private theorem mm35_w2c0 (W : World) (ctx : CallContext) :
    (mm35 W ctx).wordAt (U256.toNat 0x2c0) = U256.eqCheck (upperSame W ctx) 0 :=
  wordAt_mstore _ (U256.toNat 0x2c0) _

/-- The stack retained across both bitmap tests at the shared liquidity body. -/
def tickFlagTail (ctx : CallContext) : List U256 :=
  [0, 0x140, poolId ctx, 0x280, 0x164, 0, U256.signextend 2 (cw ctx 0xc4),
    U256.signextend 0xf (cw ctx 0xe4), U256.signextend 2 (cw ctx 0xa4),
    0xa0, 0x1c0, 0x5a6bcfda]

private def tickFlagSpacing (ctx : CallContext) : U256 :=
  U256.signextend 2 (U256.signextend 2 (cw ctx 0x64))

private def tickFlagTick (ctx : CallContext) (offset : U256) : U256 :=
  U256.signextend 2 (cw ctx offset)

private theorem flipCaller_scratchWord (m : Memory) (bitmapBase tick spacing : U256)
    (i : Nat) (outside : 64 ≤ i) :
    (flipTickMemory m bitmapBase tick spacing).wordAt i = m.wordAt i := by
  unfold flipTickMemory
  exact (wordAt_mstore_ne _ i 32 bitmapBase (Or.inl outside)).trans
    (wordAt_mstore_ne _ i 0 _ (Or.inl (by omega)))

private theorem flipCaller_prepareLower {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (tickFlagTail ctx) m G c)
    (paid : m.size = 768) (base : m.wordAt 0x80 = poolSlot ctx)
    (spacing : m.wordAt 0x240 = U256.signextend 2 (cw ctx 0x64))
    (gas : c + 50 ≤ G)
    (k : ∀ t, Sh W t ((poolSlot ctx + 5) :: tickFlagTick ctx 0xa4 ::
      tickFlagSpacing ctx :: 0x1c9c :: tickFlagTail ctx) m G (c + 50) →
      Reach ⟨0x410c, ctx, t⟩ P) :
    Reach ⟨0x1c85, ctx, s⟩ P := by
  have spacingInside : memorySizeAfterAccess m.size 0x240 32 = m.size := by rw [paid]; decide
  have baseInside : memorySizeAfterAccess m.size 0x80 32 = m.size := by rw [paid]; decide
  refine h.jumpdest hc (pc := 0x1c85) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x1c86) [0x1c, 0x9c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 12 < 1024; decide)
    0x1c9c (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x1c89) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 13 < 1024; decide)
    0x80 (c + 7) rfl (by omega) fun _ h7 => ?_
  refine h7.dup hc (pc := 0x1c8b) 12 (v := 0x1c0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.bin hc (pc := 0x1c8c) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 13 < 1024; decide)
    0x240 (by decide +kernel) (c + 13) (by omega) fun _ h13 => ?_
  refine h13.mload hc (pc := 0x1c8d) (nextAt_trie (by decide +kernel)) spacingInside
    (by omega) (by change 13 < 1024; decide) (U256.signextend 2 (cw ctx 0x64)) spacing (c + 16) (by omega) fun _ h16 => ?_
  refine h16.push hc (pc := 0x1c8e) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 14 < 1024; decide)
    2 (c + 19) rfl (by omega) fun _ h19 => ?_
  refine h19.binLow hc (pc := 0x1c90) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 13 < 1024; decide)
    (tickFlagSpacing ctx) rfl (c + 24) (by omega) fun _ h24 => ?_
  refine h24.dup hc (pc := 0x1c91) 10 (v := tickFlagTick ctx 0xa4) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) (c + 27) (by omega) fun _ h27 => ?_
  refine h27.push hc (pc := 0x1c92) [0x05] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 15 < 1024; decide)
    5 (c + 30) rfl (by omega) fun _ h30 => ?_
  refine h30.push hc (pc := 0x1c94) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 16 < 1024; decide)
    0x80 (c + 33) rfl (by omega) fun _ h33 => ?_
  refine h33.mload hc (pc := 0x1c96) (nextAt_trie (by decide +kernel)) baseInside
    (by omega) (by change 16 < 1024; decide) (poolSlot ctx) base (c + 36) (by omega) fun _ h36 => ?_
  refine h36.bin hc (pc := 0x1c97) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide)
    (poolSlot ctx + 5) rfl (c + 39) (by omega) fun _ h39 => ?_
  refine h39.push hc (pc := 0x1c98) [0x41, 0x0c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 16 < 1024; decide)
    0x410c (c + 42) rfl (by omega) fun _ h42 => ?_
  exact h42.jump hc (pc := 0x1c9b) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x410c (c + 50) rfl (by omega) k

private theorem flipCaller_prepareUpper {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (tickFlagTail ctx) m G c)
    (paid : m.size = 768) (base : m.wordAt 0x80 = poolSlot ctx)
    (spacing : m.wordAt 0x240 = U256.signextend 2 (cw ctx 0x64))
    (gas : c + 49 ≤ G)
    (k : ∀ t, Sh W t ((poolSlot ctx + 5) :: tickFlagTick ctx 0xc4 ::
      tickFlagSpacing ctx :: 0x1c80 :: tickFlagTail ctx) m G (c + 49) →
      Reach ⟨0x410c, ctx, t⟩ P) :
    Reach ⟨0x1c6a, ctx, s⟩ P := by
  have spacingInside : memorySizeAfterAccess m.size 0x240 32 = m.size := by rw [paid]; decide
  have baseInside : memorySizeAfterAccess m.size 0x80 32 = m.size := by rw [paid]; decide
  refine h.push hc (pc := 0x1c6a) [0x1c, 0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 12 < 1024; decide)
    0x1c80 (c + 3) rfl (by omega) fun _ h3 => ?_
  refine h3.push hc (pc := 0x1c6d) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 13 < 1024; decide)
    0x80 (c + 6) rfl (by omega) fun _ h6 => ?_
  refine h6.dup hc (pc := 0x1c6f) 12 (v := 0x1c0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) (c + 9) (by omega) fun _ h9 => ?_
  refine h9.bin hc (pc := 0x1c70) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 13 < 1024; decide)
    0x240 (by decide +kernel) (c + 12) (by omega) fun _ h12 => ?_
  refine h12.mload hc (pc := 0x1c71) (nextAt_trie (by decide +kernel)) spacingInside
    (by omega) (by change 13 < 1024; decide) (U256.signextend 2 (cw ctx 0x64)) spacing (c + 15) (by omega) fun _ h15 => ?_
  refine h15.push hc (pc := 0x1c72) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 14 < 1024; decide)
    2 (c + 18) rfl (by omega) fun _ h18 => ?_
  refine h18.binLow hc (pc := 0x1c74) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 13 < 1024; decide)
    (tickFlagSpacing ctx) rfl (c + 23) (by omega) fun _ h23 => ?_
  refine h23.dup hc (pc := 0x1c75) 8 (v := tickFlagTick ctx 0xc4) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) (c + 26) (by omega) fun _ h26 => ?_
  refine h26.push hc (pc := 0x1c76) [0x05] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 15 < 1024; decide)
    5 (c + 29) rfl (by omega) fun _ h29 => ?_
  refine h29.push hc (pc := 0x1c78) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 16 < 1024; decide)
    0x80 (c + 32) rfl (by omega) fun _ h32 => ?_
  refine h32.mload hc (pc := 0x1c7a) (nextAt_trie (by decide +kernel)) baseInside
    (by omega) (by change 16 < 1024; decide) (poolSlot ctx) base (c + 35) (by omega) fun _ h35 => ?_
  refine h35.bin hc (pc := 0x1c7b) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide)
    (poolSlot ctx + 5) rfl (c + 38) (by omega) fun _ h38 => ?_
  refine h38.push hc (pc := 0x1c7c) [0x41, 0x0c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 16 < 1024; decide)
    0x410c (c + 41) rfl (by omega) fun _ h41 => ?_
  exact h41.jump hc (pc := 0x1c7f) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x410c (c + 49) rfl (by omega) k

private theorem flipCallerLower {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {flag : U256} {G c : Nat} {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (0x1c85 :: flag :: tickFlagTail ctx) m G c)
    (paid : m.size = 768) (base : m.wordAt 0x80 = poolSlot ctx)
    (spacing : m.wordAt 0x240 = U256.signextend 2 (cw ctx 0x64))
    (aligned : flag ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xa4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0)
    (gas : c + 24432 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 24100 →
      Sh (if flag = 0 then W else
          flipTickWorld W ctx (poolSlot ctx + 5) (tickFlagTick ctx 0xa4) (tickFlagSpacing ctx))
        t (tickFlagTail ctx) (if flag = 0 then m else
          flipTickMemory m (poolSlot ctx + 5) (tickFlagTick ctx 0xa4) (tickFlagSpacing ctx))
        G' (c + (if flag = 0 then 10 else 24432)) →
      Reach ⟨0x1c5f, ctx, t⟩ P) :
    Reach ⟨0x1c5e, ctx, s⟩ P := by
  have hc := R.code
  by_cases clear : flag = 0
  · simp only [if_pos clear] at k
    exact (h.snd_eq clear).jumpi_fall hc (pc := 0x1c5e) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 10) rfl fun t ready => k t G (Nat.le_refl _) (by omega) ready
  · simp only [if_neg clear] at k
    refine h.jumpi_taken hc (pc := 0x1c5e) (jumpAt_trie (by decide +kernel)) clear (by decide +kernel)
      (by omega) 0x1c85 (c + 10) rfl rfl fun _ h10 => ?_
    refine flipCaller_prepareLower hc h10 paid base spacing (by omega) fun _ prepared => ?_
    refine flipTick_forward hc R.fork R.notStatic prepared paid (aligned clear)
      (by decide +kernel) (by omega) (by change 12 + 8 < 1024; decide)
      fun _ G' lower upper returned => ?_
    have h24420 := returned.regas (G' := G') (c' := c + 24420) (by omega) (by omega)
    refine h24420.jumpdest hc (pc := 0x1c9c) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 24421) (by omega) fun _ h24421 => ?_
    refine h24421.push hc (pc := 0x1c9d) [0x1c, 0x5f] (by decide) (nextAt_trie (by decide +kernel))
      (by decide) (by omega) (by change 12 < 1024; decide)
      0x1c5f (c + 24424) rfl (by omega) fun _ h24424 => ?_
    exact h24424.jump hc (pc := 0x1ca0) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
      (by omega) 0x1c5f (c + 24432) rfl (by omega) fun t ready => k t G' lower upper ready

private theorem flipCallerUpper {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {flag : U256} {G c : Nat} {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (tickFlagTail ctx) m G c)
    (paid : m.size = 768) (base : m.wordAt 0x80 = poolSlot ctx)
    (spacing : m.wordAt 0x240 = U256.signextend 2 (cw ctx 0x64))
    (flagWord : m.wordAt 0x2c0 = flag)
    (aligned : flag ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xc4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0)
    (gas : c + 24450 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 24100 →
      Sh (if flag = 0 then W else
          flipTickWorld W ctx (poolSlot ctx + 5) (tickFlagTick ctx 0xc4) (tickFlagSpacing ctx))
        t (tickFlagTail ctx) (if flag = 0 then m else
          flipTickMemory m (poolSlot ctx + 5) (tickFlagTick ctx 0xc4) (tickFlagSpacing ctx))
        G' (c + (if flag = 0 then 29 else 24450)) →
      Reach ⟨0x165a, ctx, t⟩ P) :
    Reach ⟨0x1c5f, ctx, s⟩ P := by
  have hc := R.code
  have flagInside : memorySizeAfterAccess m.size 0x2c0 32 = m.size := by rw [paid]; decide
  refine h.jumpdest hc (pc := 0x1c5f) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x1c60) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 12 < 1024; decide)
    0x40 (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.dup hc (pc := 0x1c62) 4 (v := 0x280) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 13 < 1024; decide) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.bin hc (pc := 0x1c63) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 12 < 1024; decide)
    0x2c0 (by decide +kernel) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.mload hc (pc := 0x1c64) (nextAt_trie (by decide +kernel)) flagInside
    (by omega) (by change 12 < 1024; decide) flag flagWord (c + 13) (by omega) fun _ h13 => ?_
  refine h13.un hc (pc := 0x1c65) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 12 < 1024; decide)
    (U256.eqCheck flag 0) rfl (c + 16) (by omega) fun _ h16 => ?_
  refine h16.push hc (pc := 0x1c66) [0x16, 0x5a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 13 < 1024; decide)
    0x165a (c + 19) rfl (by omega) fun _ h19 => ?_
  by_cases clear : flag = 0
  · simp only [if_pos clear] at k
    have taken : U256.eqCheck flag 0 ≠ 0 := by rw [U256.eqCheck, if_pos clear] <;> decide
    exact h19.jumpi_taken hc (pc := 0x1c69) (jumpAt_trie (by decide +kernel)) taken (by decide +kernel)
      (by omega) 0x165a (c + 29) rfl (by omega) fun t ready => k t G (Nat.le_refl _) (by omega) ready
  · simp only [if_neg clear] at k
    have fall : U256.eqCheck flag 0 = 0 := by rw [U256.eqCheck, if_neg clear]
    refine (h19.snd_eq fall).jumpi_fall hc (pc := 0x1c69) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 29) (by omega) fun _ h29 => ?_
    refine flipCaller_prepareUpper hc h29 paid base spacing (by omega) fun _ prepared => ?_
    refine flipTick_forward hc R.fork R.notStatic prepared paid (aligned clear)
      (by decide +kernel) (by omega) (by change 12 + 8 < 1024; decide)
      fun _ G' lower upper returned => ?_
    have h24438 := returned.regas (G' := G') (c' := c + 24438) (by omega) (by omega)
    refine h24438.jumpdest hc (pc := 0x1c80) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 24439) (by omega) fun _ h24439 => ?_
    refine h24439.push hc (pc := 0x1c81) [0x16, 0x5a] (by decide) (nextAt_trie (by decide +kernel))
      (by decide) (by omega) (by change 12 < 1024; decide)
      0x165a (c + 24442) rfl (by omega) fun _ h24442 => ?_
    exact h24442.jump hc (pc := 0x1c84) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
      (by omega) 0x165a (c + 24450) rfl (by omega) fun t ready => k t G' lower upper ready

private theorem flipCallerBoth {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {lowerFlag upperFlag : U256} {P : Frame.Running → Prop} (R : Req ctx)
    (h : Sh W s (0x1c85 :: lowerFlag :: tickFlagTail ctx) m G c)
    (paid : m.size = 768) (baseWord : m.wordAt 0x80 = poolSlot ctx)
    (spacingWord : m.wordAt 0x240 = U256.signextend 2 (cw ctx 0x64))
    (upperWord : m.wordAt 0x2c0 = upperFlag)
    (lowerAligned : lowerFlag ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xa4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0)
    (upperAligned : upperFlag ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xc4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0)
    (gas : c + 48882 ≤ G)
    (k :
      let base := poolSlot ctx + 5
      let spacing := tickFlagSpacing ctx
      let lower := tickFlagTick ctx 0xa4
      let upper := tickFlagTick ctx 0xc4
      let W0 := W
      let m0 := m
      let W1 := if lowerFlag = 0 then W0 else flipTickWorld W0 ctx base lower spacing
      let m1 := if lowerFlag = 0 then m0 else flipTickMemory m0 base lower spacing
      let W2 := if upperFlag = 0 then W1 else flipTickWorld W1 ctx base upper spacing
      let m2 := if upperFlag = 0 then m1 else flipTickMemory m1 base upper spacing
      ∀ t G', G ≤ G' → G' ≤ G + 48200 →
        Sh W2 t (tickFlagTail ctx) m2 G'
          (c + (if lowerFlag = 0 then 10 else 24432) + (if upperFlag = 0 then 29 else 24450)) →
        Reach ⟨0x165a, ctx, t⟩ P) :
    Reach ⟨0x1c5e, ctx, s⟩ P := by
  let base := poolSlot ctx + 5
  let spacing := tickFlagSpacing ctx
  let lower := tickFlagTick ctx 0xa4
  let m1 := if lowerFlag = 0 then m else flipTickMemory m base lower spacing
  have afterLowerPaid : m1.size = 768 := by
    by_cases clear : lowerFlag = 0
    · simpa only [m1, if_pos clear] using paid
    · simpa only [m1, if_neg clear] using flipTickMemory_size paid base lower spacing
  have afterLowerWord (i : Nat) (outside : 64 ≤ i) : m1.wordAt i = m.wordAt i := by
    change (if lowerFlag = 0 then m else flipTickMemory m base lower spacing).wordAt i = m.wordAt i
    split
    · rfl
    · exact flipCaller_scratchWord m base lower spacing i outside
  have lowerBound : (if lowerFlag = 0 then 10 else 24432) ≤ 24432 := by
    split <;> decide
  have lowerBudget : c + (if lowerFlag = 0 then 10 else 24432) + 24450 ≤ G := by omega
  refine flipCallerLower R h paid baseWord spacingWord lowerAligned (by omega)
    fun _ G1 low1 high1 ready => ?_
  refine flipCallerUpper R ready afterLowerPaid
    ((afterLowerWord 0x80 (by decide)).trans baseWord)
    ((afterLowerWord 0x240 (by decide)).trans spacingWord)
    ((afterLowerWord 0x2c0 (by decide)).trans upperWord) upperAligned
    (lowerBudget.trans low1) fun t G2 low2 high2 done => ?_
  exact k t G2 (low1.trans low2) (by omega) done

/-- Walk the two actual flip flags to the shared inside-fee-growth entry.
A taken flip updates the current world's bitmap word, and the helper leaves
all memory words at and above `0x40` untouched. -/
theorem tickFlags_walk {ctx : CallContext} {s : Frame.State} {W : World} {G c : Nat}
    {P : Frame.Running → Prop} (R : Req ctx)
    (h : Sh (worldTicks W ctx) s (0x1c85 :: U256.eqCheck (lowerSame W ctx) 0 :: tickFlagTail ctx)
      (mm35 W ctx) G c)
    (lowerAligned : U256.eqCheck (lowerSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xa4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0)
    (upperAligned : U256.eqCheck (upperSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xc4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0)
    (gas : c + 48882 ≤ G)
    (k :
      let lowerFlag := U256.eqCheck (lowerSame W ctx) 0
      let upperFlag := U256.eqCheck (upperSame W ctx) 0
      let base := poolSlot ctx + 5
      let spacing := tickFlagSpacing ctx
      let lower := tickFlagTick ctx 0xa4
      let upper := tickFlagTick ctx 0xc4
      let W0 := worldTicks W ctx
      let m0 := mm35 W ctx
      let W1 := if lowerFlag = 0 then W0 else flipTickWorld W0 ctx base lower spacing
      let m1 := if lowerFlag = 0 then m0 else flipTickMemory m0 base lower spacing
      let W2 := if upperFlag = 0 then W1 else flipTickWorld W1 ctx base upper spacing
      let m2 := if upperFlag = 0 then m1 else flipTickMemory m1 base upper spacing
      ∀ t G', G ≤ G' → G' ≤ G + 48200 →
        Sh W2 t (tickFlagTail ctx) m2 G'
          (c + (if lowerFlag = 0 then 10 else 24432) + (if upperFlag = 0 then 29 else 24450)) →
        Reach ⟨0x165a, ctx, t⟩ P) :
    Reach ⟨0x1c5e, ctx, s⟩ P :=
  flipCallerBoth R h (mm35_size W ctx) (mm35_w80 W ctx) (mm35_w240 W ctx) (mm35_w2c0 W ctx)
    lowerAligned upperAligned gas k

private def flipMemoryIf (flag : U256) (m : Memory) (bitmapBase tick spacing : U256) : Memory :=
  if flag = 0 then m else flipTickMemory m bitmapBase tick spacing

/-- The world at the shared liquidity body after a nonzero-delta tick update. -/
def tickFlagsWorld (W : World) (ctx : CallContext) : World :=
  let base := poolSlot ctx + 5
  let spacing := tickFlagSpacing ctx
  let lowerFlag := U256.eqCheck (lowerSame W ctx) 0
  let upperFlag := U256.eqCheck (upperSame W ctx) 0
  let initial := worldTicks W ctx
  let lower := if lowerFlag = 0 then initial
    else flipTickWorld initial ctx base (tickFlagTick ctx 0xa4) spacing
  if upperFlag = 0 then lower else flipTickWorld lower ctx base (tickFlagTick ctx 0xc4) spacing

/-- The memory at the shared liquidity body after a nonzero-delta tick update. -/
def tickFlagsMemory (W : World) (ctx : CallContext) : Memory :=
  let base := poolSlot ctx + 5
  let spacing := tickFlagSpacing ctx
  let lower := flipMemoryIf (U256.eqCheck (lowerSame W ctx) 0) (mm35 W ctx)
    base (tickFlagTick ctx 0xa4) spacing
  flipMemoryIf (U256.eqCheck (upperSame W ctx) 0) lower base (tickFlagTick ctx 0xc4) spacing

/-- The nominal caller gas spent through both nonzero-delta bitmap tests and any taken flips. -/
def tickFlagsCharge (W : World) (ctx : CallContext) : Nat :=
  53692 + (if U256.eqCheck (lowerSame W ctx) 0 = 0 then 10 else 24432) +
    (if U256.eqCheck (upperSame W ctx) 0 = 0 then 29 else 24450)

private theorem flipMemoryIf_paid (flag : U256) (m : Memory) (bitmap tick spacing base : U256)
    (paid : m.size = 768 ∧ m.wordAt 0x80 = base) :
    (flipMemoryIf flag m bitmap tick spacing).size = 768 ∧
      (flipMemoryIf flag m bitmap tick spacing).wordAt 0x80 = base := by
  unfold flipMemoryIf
  split
  · exact paid
  · exact ⟨flipTickMemory_size paid.1 bitmap tick spacing,
      (flipCaller_scratchWord m bitmap tick spacing 0x80 (by decide)).trans paid.2⟩

theorem tickFlagsMemory_paid (W : World) (ctx : CallContext) :
    (tickFlagsMemory W ctx).size = 768 ∧ (tickFlagsMemory W ctx).wordAt 0x80 = poolSlot ctx := by
  let base := poolSlot ctx
  let spacing := tickFlagSpacing ctx
  have afterLower := flipMemoryIf_paid (U256.eqCheck (lowerSame W ctx) 0) (mm35 W ctx)
    (base + 5) (tickFlagTick ctx 0xa4) spacing base ⟨mm35_size W ctx, mm35_w80 W ctx⟩
  exact flipMemoryIf_paid (U256.eqCheck (upperSame W ctx) 0) _ (base + 5)
    (tickFlagTick ctx 0xc4) spacing base afterLower

/-- From a fresh deployed modification, execute the shared head and the appropriate
tick-update path to the body at `0x165a`. The zero-delta branch enters the body directly. -/
theorem to_inside {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (initial : Sh W s [] Memory.empty G 0) :
    let delta := U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))
    let entryWorld := if delta = 0 then W else tickFlagsWorld W ctx
    let entryMemory := if delta = 0 then mm27 ctx else tickFlagsMemory W ctx
    (delta ≠ 0 → TickFacts W ctx) →
    (U256.eqCheck (lowerSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xa4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0) →
    (U256.eqCheck (upperSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xc4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0) →
    (if delta = 0 then 4523 else 102574) ≤ G →
    (∀ state G', G ≤ G' → G' ≤ G + 98400 →
      entryMemory.size = 768 → entryMemory.wordAt 0x80 = poolSlot ctx →
      Sh entryWorld state (tickFlagTail ctx) entryMemory G'
        (if delta = 0 then 4523 else tickFlagsCharge W ctx) →
      Reach ⟨0x165a, ctx, state⟩ P) →
    Reach ⟨0, ctx, s⟩ P := by
  intro delta entryWorld entryMemory tickFacts lowerAligned upperAligned budget k
  have headGas : 4513 ≤ G := by split at budget <;> omega
  refine head_walk R F initial headGas fun state G1 headLower headUpper ready => ?_
  by_cases zero : delta = 0
  · have gas : 4523 ≤ G1 := by
      rw [ite_eq_left zero] at budget
      omega
    have atTest : Sh W state (0x1b25 :: delta :: tickFlagTail ctx) (mm27 ctx) G1 4513 := ready
    refine (atTest.snd_eq zero).jumpi_fall R.code (pc := 0x1659)
      (jumpAt_trie (by decide +kernel)) gas 4523 rfl fun state inside => ?_
    have hm : entryMemory = mm27 ctx := ite_eq_left zero
    have hw : entryWorld = W := ite_eq_left zero
    refine k state G1 headLower (by omega) ?_ ?_ ?_
    · rw [hm]
      exact mm27_size ctx
    · rw [hm]
      exact mm27_w80 ctx
    · rw [hw, hm, ite_eq_left zero]
      exact inside
  · have gas : 102574 ≤ G1 := by
      rw [ite_eq_right zero] at budget
      omega
    refine ticks_walk R (tickFacts zero) ready (by omega) fun state G2 ticksLower ticksUpper atFlags => ?_
    refine tickFlags_walk R atFlags lowerAligned upperAligned (by omega) fun state G3 flagsLower flagsUpper inside => ?_
    have hm : entryMemory = tickFlagsMemory W ctx := ite_eq_right zero
    have hw : entryWorld = tickFlagsWorld W ctx := ite_eq_right zero
    have paid := tickFlagsMemory_paid W ctx
    refine k state G3 (headLower.trans (ticksLower.trans flagsLower)) (by omega) ?_ ?_ ?_
    · rw [hm]
      exact paid.1
    · rw [hm]
      exact paid.2
    · rw [hw, hm, ite_eq_right zero]
      exact inside

end Blanc.Lift.UniswapV4.PoolManager.GasModify
