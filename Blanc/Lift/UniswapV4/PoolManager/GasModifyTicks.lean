import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityPosition
import Blanc.Lift.UniswapV4.PoolManager.AccountDeltaCall
import Blanc.Lift.UniswapV4.PoolManager.GasModifyHead
import Blanc.Lift.UniswapV4.PoolManager.GasModifyTicksA
import Blanc.Lift.UniswapV4.PoolManager.GasModifyTicksB
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityInside
import Blanc.Lift.UniswapV4.PoolManager.GasPricedTicks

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
    (fork : WalkRules ctx.block.fork)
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
  refine h72.mstore hc (pc := 0x4125) (k := 3) (nextAt_trie (by decide +kernel)) (by rw [paid]; decide) (by omega)
    (c + 75) rfl fun _ h75 => ?_
  refine h75.push hc (pc := 0x4126) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x20
    (c + 78) rfl rfl fun _ h78 => ?_
  change Sh W _ (0x20 :: bitmapBase :: compressed :: ret :: S) firstMemory G (c + 78) at h78
  refine h78.mstore hc (pc := 0x4128) (k := 3) (nextAt_trie (by decide +kernel))
    (by rw [firstSize]; decide) (by omega) (c + 81) rfl fun _ h81 => ?_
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
    (fork : WalkRules ctx.block.fork) (notStatic : ctx.isStatic = false)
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
    (fork : WalkRules ctx.block.fork) (notStatic : ctx.isStatic = false)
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
  · simp only [ite_eq_left clear] at k
    exact (h.snd_eq clear).jumpi_fall hc (pc := 0x1c5e) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 10) rfl fun t ready => k t G (Nat.le_refl _) (by omega) ready
  · simp only [ite_eq_right clear] at k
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
  · simp only [ite_eq_left clear] at k
    have taken : U256.eqCheck flag 0 ≠ 0 := by rw [U256.eqCheck, ite_eq_left clear]; decide
    exact h19.jumpi_taken hc (pc := 0x1c69) (jumpAt_trie (by decide +kernel)) taken (by decide +kernel)
      (by omega) 0x165a (c + 29) rfl (by omega) fun t ready => k t G (Nat.le_refl _) (by omega) ready
  · simp only [ite_eq_right clear] at k
    have fall : U256.eqCheck flag 0 = 0 := by rw [U256.eqCheck, ite_eq_right clear]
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
    · simpa only [m1, ite_eq_left clear] using paid
    · simpa only [m1, ite_eq_right clear] using flipTickMemory_size paid base lower spacing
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

/-! ### The bitmap flips, priced by what the walk knows

A taken flip reads its bitmap word at `0x4135` just before it writes it at `0x4138`, so the write
is to a warm slot and costs at most `20000` (`Sh.sstore_warm`) in place of `22100`. Whether the
write sets a clear word depends on the bit being set, a fact the walk does not carry, so no cheaper
price is claimed. -/

private theorem flipTick_store_priced {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    {slot compressed ret : U256} (hc : ctx.code = code)
    (fork : WalkRules ctx.block.fork) (notStatic : ctx.isStatic = false)
    (h : Sh W s (slot :: 0xff :: 1 :: compressed :: ret :: S) m G (c + 134))
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 22260 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 22000 →
      Sh (sstoreWorld W ctx.recipient slot
        ((sget W ctx slot).xor ((1 : U256) <<< (compressed.and 0xff).toNat))) s' S m G' (c + 22260) →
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
  refine h146.sload_mark hc (pc := 0x4135)
    (nextAt_trie (by decide +kernel)) fork (by omega) (by simp only [List.length_cons]; omega)
    (c + 2246) (by omega) fun _ loadStart loadLower loadUpper h2246 hot => ?_
  refine Sh.warm (pc' := 0x4138) (R := fun t => Sh W t (slot :: (sget W ctx slot).xor mask :: ret :: S)
      m loadStart (c + 2252)) hot ?_ ?_
  · intro P' kw
    refine h2246.bin hc (pc := 0x4136) (op := .xor) rfl
      (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega) ((sget W ctx slot).xor mask) rfl
      (c + 2249) rfl fun _ h2249 => ?_
    exact h2249.swap hc 0 (S' := slot :: (sget W ctx slot).xor mask :: ret :: S) rfl (pc := 0x4137) (nextAt_trie (by decide +kernel)) (by omega)
      (c + 2252) rfl kw
  intro _ h2252 hot2252
  refine h2252.sstore_warm hc (pc := 0x4138) (nextAt_trie (by decide +kernel)) fork notStatic hot2252
    (by omega) (c + 22252) (by omega) fun _ writeStart writeLower writeUpper h22252 => ?_
  refine h22252.jump hc (pc := 0x4139) (jumpAt_trie (by decide +kernel)) dest (by omega) ret.toNat
    (c + 22260) (by omega) rfl fun state ready => ?_
  exact k state writeStart (by omega) (by omega) ready

/-- **The deployed bitmap helper, priced**: `flipTick_forward` with the word's write warm (it is
read just before), at most `22260` gas in place of `24360`. -/
theorem flipTick_forward_priced {s : Frame.State} {m : Memory} {G c : Nat} {S : List U256}
    {bitmapBase tick spacing ret : U256} (hc : ctx.code = code)
    (fork : WalkRules ctx.block.fork) (notStatic : ctx.isStatic = false)
    (h : Sh W s (bitmapBase :: tick :: spacing :: ret :: S) m G c)
    (paid : m.size = 768)
    (aligned : (U256.signextend 2 tick).smod (U256.signextend 2 spacing) = 0)
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 22260 ≤ G)
    (room : S.length + 8 < 1024)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 22000 →
      Sh (flipTickWorld W ctx bitmapBase tick spacing) s' S (flipTickMemory m bitmapBase tick spacing)
        G' (c + 22260) → Reach ⟨ret.toNat, ctx, s'⟩ P) :
    Reach ⟨0x410c, ctx, s⟩ P := by
  refine flipTick_align hc h aligned (by omega) room fun _ alignedState => ?_
  refine flipTick_hash hc fork (tick := tick) (spacing := spacing)
    alignedState paid (by omega) room fun _ storedHash => ?_
  exact flipTick_store_priced hc fork notStatic storedHash dest gas room k

private theorem flipCallerLower_priced {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {flag : U256} {G c : Nat} {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (0x1c85 :: flag :: tickFlagTail ctx) m G c)
    (paid : m.size = 768) (base : m.wordAt 0x80 = poolSlot ctx)
    (spacing : m.wordAt 0x240 = U256.signextend 2 (cw ctx 0x64))
    (aligned : flag ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xa4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0)
    (gas : c + 22332 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 22000 →
      Sh (if flag = 0 then W else
          flipTickWorld W ctx (poolSlot ctx + 5) (tickFlagTick ctx 0xa4) (tickFlagSpacing ctx))
        t (tickFlagTail ctx) (if flag = 0 then m else
          flipTickMemory m (poolSlot ctx + 5) (tickFlagTick ctx 0xa4) (tickFlagSpacing ctx))
        G' (c + (if flag = 0 then 10 else 22332)) →
      Reach ⟨0x1c5f, ctx, t⟩ P) :
    Reach ⟨0x1c5e, ctx, s⟩ P := by
  have hc := R.code
  by_cases clear : flag = 0
  · simp only [ite_eq_left clear] at k
    exact (h.snd_eq clear).jumpi_fall hc (pc := 0x1c5e) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 10) rfl fun t ready => k t G (Nat.le_refl _) (by omega) ready
  · simp only [ite_eq_right clear] at k
    refine h.jumpi_taken hc (pc := 0x1c5e) (jumpAt_trie (by decide +kernel)) clear (by decide +kernel)
      (by omega) 0x1c85 (c + 10) rfl rfl fun _ h10 => ?_
    refine flipCaller_prepareLower hc h10 paid base spacing (by omega) fun _ prepared => ?_
    refine flipTick_forward_priced hc R.fork R.notStatic prepared paid (aligned clear)
      (by decide +kernel) (by omega) (by change 12 + 8 < 1024; decide)
      fun _ G' lower upper returned => ?_
    have h22320 := returned.regas (G' := G') (c' := c + 22320) (by omega) (by omega)
    refine h22320.jumpdest hc (pc := 0x1c9c) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 22321) (by omega) fun _ h22321 => ?_
    refine h22321.push hc (pc := 0x1c9d) [0x1c, 0x5f] (by decide) (nextAt_trie (by decide +kernel))
      (by decide) (by omega) (by change 12 < 1024; decide)
      0x1c5f (c + 22324) rfl (by omega) fun _ h22324 => ?_
    exact h22324.jump hc (pc := 0x1ca0) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
      (by omega) 0x1c5f (c + 22332) rfl (by omega) fun t ready => k t G' lower upper ready

private theorem flipCallerUpper_priced {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {flag : U256} {G c : Nat} {P : Frame.Running → Prop}
    (R : Req ctx) (h : Sh W s (tickFlagTail ctx) m G c)
    (paid : m.size = 768) (base : m.wordAt 0x80 = poolSlot ctx)
    (spacing : m.wordAt 0x240 = U256.signextend 2 (cw ctx 0x64))
    (flagWord : m.wordAt 0x2c0 = flag)
    (aligned : flag ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xc4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0)
    (gas : c + 22350 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 22000 →
      Sh (if flag = 0 then W else
          flipTickWorld W ctx (poolSlot ctx + 5) (tickFlagTick ctx 0xc4) (tickFlagSpacing ctx))
        t (tickFlagTail ctx) (if flag = 0 then m else
          flipTickMemory m (poolSlot ctx + 5) (tickFlagTick ctx 0xc4) (tickFlagSpacing ctx))
        G' (c + (if flag = 0 then 29 else 22350)) →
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
  · simp only [ite_eq_left clear] at k
    have taken : U256.eqCheck flag 0 ≠ 0 := by rw [U256.eqCheck, ite_eq_left clear]; decide
    exact h19.jumpi_taken hc (pc := 0x1c69) (jumpAt_trie (by decide +kernel)) taken (by decide +kernel)
      (by omega) 0x165a (c + 29) rfl (by omega) fun t ready => k t G (Nat.le_refl _) (by omega) ready
  · simp only [ite_eq_right clear] at k
    have fall : U256.eqCheck flag 0 = 0 := by rw [U256.eqCheck, ite_eq_right clear]
    refine (h19.snd_eq fall).jumpi_fall hc (pc := 0x1c69) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 29) (by omega) fun _ h29 => ?_
    refine flipCaller_prepareUpper hc h29 paid base spacing (by omega) fun _ prepared => ?_
    refine flipTick_forward_priced hc R.fork R.notStatic prepared paid (aligned clear)
      (by decide +kernel) (by omega) (by change 12 + 8 < 1024; decide)
      fun _ G' lower upper returned => ?_
    have h22338 := returned.regas (G' := G') (c' := c + 22338) (by omega) (by omega)
    refine h22338.jumpdest hc (pc := 0x1c80) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 22339) (by omega) fun _ h22339 => ?_
    refine h22339.push hc (pc := 0x1c81) [0x16, 0x5a] (by decide) (nextAt_trie (by decide +kernel))
      (by decide) (by omega) (by change 12 < 1024; decide)
      0x165a (c + 22342) rfl (by omega) fun _ h22342 => ?_
    exact h22342.jump hc (pc := 0x1c84) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
      (by omega) 0x165a (c + 22350) rfl (by omega) fun t ready => k t G' lower upper ready

private theorem flipCallerBoth_priced {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {G c : Nat}
    {lowerFlag upperFlag : U256} {P : Frame.Running → Prop} (R : Req ctx)
    (h : Sh W s (0x1c85 :: lowerFlag :: tickFlagTail ctx) m G c)
    (paid : m.size = 768) (baseWord : m.wordAt 0x80 = poolSlot ctx)
    (spacingWord : m.wordAt 0x240 = U256.signextend 2 (cw ctx 0x64))
    (upperWord : m.wordAt 0x2c0 = upperFlag)
    (lowerAligned : lowerFlag ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xa4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0)
    (upperAligned : upperFlag ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xc4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0)
    (gas : c + 44682 ≤ G)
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
      ∀ t G', G ≤ G' → G' ≤ G + 44000 →
        Sh W2 t (tickFlagTail ctx) m2 G'
          (c + (if lowerFlag = 0 then 10 else 22332) + (if upperFlag = 0 then 29 else 22350)) →
        Reach ⟨0x165a, ctx, t⟩ P) :
    Reach ⟨0x1c5e, ctx, s⟩ P := by
  let base := poolSlot ctx + 5
  let spacing := tickFlagSpacing ctx
  let lower := tickFlagTick ctx 0xa4
  let m1 := if lowerFlag = 0 then m else flipTickMemory m base lower spacing
  have afterLowerPaid : m1.size = 768 := by
    by_cases clear : lowerFlag = 0
    · simpa only [m1, ite_eq_left clear] using paid
    · simpa only [m1, ite_eq_right clear] using flipTickMemory_size paid base lower spacing
  have afterLowerWord (i : Nat) (outside : 64 ≤ i) : m1.wordAt i = m.wordAt i := by
    change (if lowerFlag = 0 then m else flipTickMemory m base lower spacing).wordAt i = m.wordAt i
    split
    · rfl
    · exact flipCaller_scratchWord m base lower spacing i outside
  have lowerBound : (if lowerFlag = 0 then 10 else 22332) ≤ 22332 := by
    split <;> decide
  have lowerBudget : c + (if lowerFlag = 0 then 10 else 22332) + 22350 ≤ G := by omega
  refine flipCallerLower_priced R h paid baseWord spacingWord lowerAligned (by omega)
    fun _ G1 low1 high1 ready => ?_
  refine flipCallerUpper_priced R ready afterLowerPaid
    ((afterLowerWord 0x80 (by decide)).trans baseWord)
    ((afterLowerWord 0x240 (by decide)).trans spacingWord)
    ((afterLowerWord 0x2c0 (by decide)).trans upperWord) upperAligned
    (lowerBudget.trans low1) fun t G2 low2 high2 done => ?_
  exact k t G2 (low1.trans low2) (by omega) done

/-- **`tickFlags_walk`, priced**: each taken flip writes its bitmap word warm, `22332` and
`22350` in place of `24432` and `24450`. -/
theorem tickFlags_walk_priced {ctx : CallContext} {s : Frame.State} {W : World} {G c : Nat}
    {P : Frame.Running → Prop} (R : Req ctx)
    (h : Sh (worldTicks W ctx) s (0x1c85 :: U256.eqCheck (lowerSame W ctx) 0 :: tickFlagTail ctx)
      (mm35 W ctx) G c)
    (lowerAligned : U256.eqCheck (lowerSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xa4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0)
    (upperAligned : U256.eqCheck (upperSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xc4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0)
    (gas : c + 44682 ≤ G)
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
      ∀ t G', G ≤ G' → G' ≤ G + 44000 →
        Sh W2 t (tickFlagTail ctx) m2 G'
          (c + (if lowerFlag = 0 then 10 else 22332) + (if upperFlag = 0 then 29 else 22350)) →
        Reach ⟨0x165a, ctx, t⟩ P) :
    Reach ⟨0x1c5e, ctx, s⟩ P :=
  flipCallerBoth_priced R h (mm35_size W ctx) (mm35_w80 W ctx) (mm35_w240 W ctx) (mm35_w2c0 W ctx)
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

/-- Scratch memory used to derive one fee-growth tick's storage slot. -/
def insideScratch (m : Memory) (base tick : U256) : Memory :=
  (m.write 0 (U256.signextend 2 tick).toBytes).write 32 (base + 4).toBytes

private theorem insideScratch_firstSize {m : Memory} (paid : m.size = 768) (tick : U256) :
    (m.write 0 (U256.signextend 2 tick).toBytes).size = 768 :=
  (size_mstore paid (by decide) 0 (U256.signextend 2 tick)).trans (by decide)

theorem insideScratch_size {m : Memory} (paid : m.size = 768) (base tick : U256) :
    (insideScratch m base tick).size = 768 :=
  (size_mstore (insideScratch_firstSize paid tick) (by decide) 32 (base + 4)).trans (by decide)

theorem insideScratch_wordAt (m : Memory) (base tick : U256) (i : Nat) (outside : 64 ≤ i) :
    (insideScratch m base tick).wordAt i = m.wordAt i :=
  (wordAt_mstore_ne _ i 32 (base + 4) (Or.inl outside)).trans
    (wordAt_mstore_ne _ i 0 _ (Or.inl (by omega)))

private theorem insideScratch_hash (m : Memory) (base tick : U256) :
    keccakBytes (Array.sliceD (insideScratch m base tick).data (U256.toNat 0) (U256.toNat 0x40) 0) =
      tickSlot base tick :=
  scratch_hash _ _ _
    ((wordAt_mstore_ne _ 0 32 (base + 4) (by decide)).trans (wordAt_mstore _ 0 _))
    (wordAt_mstore _ 32 (base + 4))

/-- The signed tick read from the pool's first storage word. -/
def insideCurrentTick (W : World) (ctx : CallContext) (base : U256) : U256 :=
  U256.signextend 2 (sget W ctx base >>> U256.toNat 0xa0)

private theorem inside_lower_slot {s : Frame.State} {m : Memory} {G c : Nat}
    {base pid tp off len up d lo rp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [0, 0x140, pid, tp, off, len, up, d, lo, 0xa0, rp, 0x5a6bcfda] m G c)
    (paid : m.size = 768) (hb : m.wordAt 0x80 = base) (gas : c + 88 ≤ G)
    (k : ∀ t, Sh W t [tickSlot base lo, d, 0, 0x140, pid, tp, off, len, up, base + 4,
      lo, 0xa0, rp, 0x5a6bcfda] (insideScratch m base lo) G (c + 88) →
      Reach ⟨0x1670, ctx, t⟩ P) : Reach ⟨0x165a, ctx, s⟩ P := by
  have opcodes := forks_opcodes _ fork
  let ml := insideScratch m base lo
  let m1 := m.write 0 (U256.signextend 2 lo).toBytes
  have m1Size : m1.size = 768 := insideScratch_firstSize paid lo
  have mlSize : ml.size = 768 := insideScratch_size paid base lo
  have baseLoad : Bytes.toU256 (Array.sliceD m.data (U256.toNat 0x80) 32 0) = base := hb
  refine h.jumpdest hc (pc := 0x165a) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) rfl fun _ h1 => ?_
  refine h1.push hc (pc := 0x165b) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 12 < 1024; decide) 0x04 (c + 4) rfl rfl fun _ h4 => ?_
  refine h4.push hc (pc := 0x165d) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 13 < 1024; decide) 0x80 (c + 7) rfl rfl fun _ h7 => ?_
  refine h7.mload hc (pc := 0x165f) (nextAt_trie (by decide +kernel))
    (by
      change memorySizeAfterAccess m.size 128 32 = m.size
      rw [paid]; decide) (by omega) (by change 13 < 1024; decide) base baseLoad
    (c + 10) rfl fun _ h10 => ?_
  refine h10.bin hc (pc := 0x1660) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 12 < 1024; decide) (base + 4) rfl
    (c + 13) rfl fun _ h13 => ?_
  refine h13.swap hc 7 rfl (pc := 0x1661) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 16) rfl fun _ h16 => ?_
  refine h16.dup hc 9 rfl (pc := 0x1662) (nextAt_trie (by decide +kernel)) (by omega) (by change 13 < 1024; decide)
    (c + 19) rfl fun _ h19 => ?_
  refine h19.push hc (pc := 0x1663) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 14 < 1024; decide) 0x02 (c + 22) rfl rfl fun _ h22 => ?_
  refine h22.binLow hc (pc := 0x1665) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 13 < 1024; decide) (U256.signextend 2 lo) rfl
    (c + 27) rfl fun _ h27 => ?_
  refine h27.push0 hc (pc := 0x1666) (by decide) (nextAt_trie (by decide +kernel)) opcodes.1 (by omega) (by change 14 < 1024; decide)
    (c + 29) rfl fun _ h29 => ?_
  refine h29.mstore hc (pc := 0x1667) (nextAt_trie (by decide +kernel)) (k := 3)
    (by
      change Gas.veryLow + (calculateMemoryGasCost
        (memorySizeAfterAccesses m.size [(0, 32)]) - calculateMemoryGasCost m.size) = 3
      rw [paid]; decide) (by omega)
    (c + 32) rfl fun _ h32 => ?_
  refine h32.dup hc 8 rfl (pc := 0x1668) (nextAt_trie (by decide +kernel)) (by omega) (by change 13 < 1024; decide)
    (c + 35) rfl fun _ h35 => ?_
  refine h35.push hc (pc := 0x1669) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 14 < 1024; decide) 0x20 (c + 38) rfl rfl fun _ h38 => ?_
  refine h38.mstore hc (pc := 0x166b) (nextAt_trie (by decide +kernel)) (k := 3)
    (by
      change Gas.veryLow + (calculateMemoryGasCost
        (memorySizeAfterAccesses m1.size [(32, 32)]) - calculateMemoryGasCost m1.size) = 3
      rw [m1Size]; decide) (by omega)
    (c + 41) rfl fun _ h41 => ?_
  refine h41.push hc (pc := 0x166c) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 13 < 1024; decide) 0x40 (c + 44) rfl rfl fun _ h44 => ?_
  refine h44.push0 hc (pc := 0x166e) (by decide) (nextAt_trie (by decide +kernel)) opcodes.1 (by omega) (by change 14 < 1024; decide)
    (c + 46) rfl fun _ h46 => ?_
  refine h46.keccak hc (pc := 0x166f) (nextAt_trie (by decide +kernel))
    (by
      change memorySizeAfterAccess ml.size 0 64 = ml.size
      rw [mlSize]; decide) (k := 42) (by decide) (by omega) (by change 13 < 1024; decide)
    (tickSlot base lo) (insideScratch_hash m base lo)
    (c + 88) rfl fun _ h88 => ?_
  exact k _ h88

private theorem inside_upper_slot_toRead {s : Frame.State} {m : Memory} {G c : Nat}
    {base pid tp off len up d lo rp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [tickSlot base lo, d, 0, 0x140, pid, tp, off, len, up, base + 4,
      lo, 0xa0, rp, 0x5a6bcfda] (insideScratch m base lo) G (c + 88))
    (paid : m.size = 768) (hb : m.wordAt 0x80 = base) (gas : c + 166 ≤ G)
    (k : ∀ t, Sh W t [base, tickSlot base up, d, 0, 0x140, pid, tp, off, len, up,
        tickSlot base lo, lo, 0xa0, rp, 0x5a6bcfda]
        (insideScratch (insideScratch m base lo) base up) G (c + 166) →
      Reach ⟨0x1681, ctx, t⟩ P) :
    Reach ⟨0x1670, ctx, s⟩ P := by
  have opcodes := forks_opcodes _ fork
  let ml := insideScratch m base lo
  let mu := insideScratch ml base up
  let m3 := ml.write 0 (U256.signextend 2 up).toBytes
  have mlSize : ml.size = 768 := insideScratch_size paid base lo
  have m3Size : m3.size = 768 := insideScratch_firstSize mlSize up
  have muSize : mu.size = 768 := insideScratch_size mlSize base up
  have muBase : mu.wordAt 0x80 = base :=
    (insideScratch_wordAt ml base up 0x80 (by decide)).trans
      ((insideScratch_wordAt m base lo 0x80 (by decide)).trans hb)
  have upperBaseLoad : Bytes.toU256 (Array.sliceD mu.data (U256.toNat 0x80) 32 0) = base := muBase
  refine h.swap hc 8 rfl (pc := 0x1670) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 91) rfl fun _ h91 => ?_
  refine h91.dup hc 8 rfl (pc := 0x1671) (nextAt_trie (by decide +kernel)) (by omega) (by change 14 < 1024; decide)
    (c + 94) rfl fun _ h94 => ?_
  refine h94.push hc (pc := 0x1672) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 15 < 1024; decide) 0x02 (c + 97) rfl rfl fun _ h97 => ?_
  refine h97.binLow hc (pc := 0x1674) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) (U256.signextend 2 up) rfl
    (c + 102) rfl fun _ h102 => ?_
  refine h102.push0 hc (pc := 0x1675) (by decide) (nextAt_trie (by decide +kernel)) opcodes.1 (by omega) (by change 15 < 1024; decide)
    (c + 104) rfl fun _ h104 => ?_
  refine h104.mstore hc (pc := 0x1676) (nextAt_trie (by decide +kernel)) (k := 3)
    (by
      change Gas.veryLow + (calculateMemoryGasCost
        (memorySizeAfterAccesses ml.size [(0, 32)]) - calculateMemoryGasCost ml.size) = 3
      rw [mlSize]; decide) (by omega)
    (c + 107) rfl fun _ h107 => ?_
  refine h107.push hc (pc := 0x1677) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 14 < 1024; decide) 0x20 (c + 110) rfl rfl fun _ h110 => ?_
  refine h110.mstore hc (pc := 0x1679) (nextAt_trie (by decide +kernel)) (k := 3)
    (by
      change Gas.veryLow + (calculateMemoryGasCost
        (memorySizeAfterAccesses m3.size [(32, 32)]) - calculateMemoryGasCost m3.size) = 3
      rw [m3Size]; decide) (by omega)
    (c + 113) rfl fun _ h113 => ?_
  refine h113.push hc (pc := 0x167a) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 13 < 1024; decide) 0x40 (c + 116) rfl rfl fun _ h116 => ?_
  refine h116.push0 hc (pc := 0x167c) (by decide) (nextAt_trie (by decide +kernel)) opcodes.1 (by omega) (by change 14 < 1024; decide)
    (c + 118) rfl fun _ h118 => ?_
  refine h118.keccak hc (pc := 0x167d) (nextAt_trie (by decide +kernel))
    (by
      change memorySizeAfterAccess mu.size 0 64 = mu.size
      rw [muSize]; decide) (k := 42) (by decide) (by omega) (by change 13 < 1024; decide)
    (tickSlot base up) (insideScratch_hash ml base up)
    (c + 160) rfl fun _ h160 => ?_
  refine h160.push hc (pc := 0x167e) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 14 < 1024; decide) 0x80 (c + 163) rfl rfl fun _ h163 => ?_
  refine h163.mload hc (pc := 0x1680) (nextAt_trie (by decide +kernel))
    (by
      change memorySizeAfterAccess mu.size 128 32 = mu.size
      rw [muSize]; decide) (by omega) (by change 14 < 1024; decide) base upperBaseLoad
    (c + 166) rfl fun _ h166 => ?_
  exact k _ h166

private theorem inside_upper_slot_after {s : Frame.State} {m : Memory} {G c : Nat}
    {base pid tp off len up d lo rp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h2266 : Sh W s [sget W ctx base, tickSlot base up, d, 0, 0x140, pid, tp, off, len, up,
        tickSlot base lo, lo, 0xa0, rp, 0x5a6bcfda] m G c)
    (gas : c + 31 ≤ G)
    (k : ∀ t, Sh W t [0x1acf, U256.eqCheck 0 (U256.sltCheck (insideCurrentTick W ctx base) lo),
        insideCurrentTick W ctx base, tickSlot base up, d, 0, 0x140, pid, tp, off, len, up,
        tickSlot base lo, lo, 0xa0, rp, 0x5a6bcfda] m G (c + 31) →
      Reach ⟨0x1690, ctx, t⟩ P) :
    Reach ⟨0x1682, ctx, s⟩ P := by
  have opcodes := forks_opcodes _ fork
  refine h2266.push hc (pc := 0x1682) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 15 < 1024; decide) 0xa0 (c + 3) rfl rfl fun _ h2269 => ?_
  refine h2269.shrv hc (pc := 0x1684) (nextAt_trie (by decide +kernel)) opcodes.2 (by omega) (by change 14 < 1024; decide)
    (sget W ctx base >>> U256.toNat 0xa0) rfl
    (c + 6) rfl fun _ h2272 => ?_
  refine h2272.push hc (pc := 0x1685) [0x02] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 15 < 1024; decide) 0x02 (c + 9) rfl rfl fun _ h2275 => ?_
  refine h2275.binLow hc (pc := 0x1687) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 14 < 1024; decide) (insideCurrentTick W ctx base) rfl
    (c + 14) rfl fun _ h2280 => ?_
  refine h2280.dup hc 11 rfl (pc := 0x1688) (nextAt_trie (by decide +kernel)) (by omega) (by change 15 < 1024; decide)
    (c + 17) rfl fun _ h2283 => ?_
  refine h2283.dup hc 1 rfl (pc := 0x1689) (nextAt_trie (by decide +kernel)) (by omega) (by change 16 < 1024; decide)
    (c + 20) rfl fun _ h2286 => ?_
  refine h2286.bin hc (pc := 0x168a) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) (U256.sltCheck (insideCurrentTick W ctx base) lo) rfl
    (c + 23) rfl fun _ h2289 => ?_
  refine h2289.push0 hc (pc := 0x168b) (by decide) (nextAt_trie (by decide +kernel)) opcodes.1 (by omega) (by change 16 < 1024; decide)
    (c + 25) rfl fun _ h2291 => ?_
  refine h2291.bin hc (pc := 0x168c) (op := .eq) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by change 15 < 1024; decide) (U256.eqCheck 0 (U256.sltCheck (insideCurrentTick W ctx base) lo)) rfl
    (c + 28) rfl fun _ h2294 => ?_
  refine h2294.push hc (pc := 0x168d) [0x1a, 0xcf] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by change 16 < 1024; decide) 0x1acf (c + 31) rfl rfl fun _ h2297 => ?_
  exact k _ h2297


private theorem inside_upper_slot_branch {s : Frame.State} {m : Memory} {G c : Nat}
    {base pid tp off len up d lo rp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [tickSlot base lo, d, 0, 0x140, pid, tp, off, len, up, base + 4,
      lo, 0xa0, rp, 0x5a6bcfda] (insideScratch m base lo) G (c + 88))
    (paid : m.size = 768) (hb : m.wordAt 0x80 = base) (gas : c + 2297 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 2000 →
      Sh W t [0x1acf, U256.eqCheck 0 (U256.sltCheck (insideCurrentTick W ctx base) lo),
        insideCurrentTick W ctx base, tickSlot base up, d, 0, 0x140, pid, tp, off, len, up,
        tickSlot base lo, lo, 0xa0, rp, 0x5a6bcfda]
        (insideScratch (insideScratch m base lo) base up) G' (c + 2297) →
      Reach ⟨0x1690, ctx, t⟩ P) :
    Reach ⟨0x1670, ctx, s⟩ P := by
  refine inside_upper_slot_toRead hc fork h paid hb (by omega) fun _ h166 => ?_
  refine h166.sload hc (pc := 0x1681) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 14 < 1024; decide)
    (c + 2266) (by omega) fun _ G' hG hG' h2266 => ?_
  exact inside_upper_slot_after hc fork h2266 (by omega) fun t ready => k t G' hG hG' ready

/-- From the shared fee-growth entry to the first fee-growth branch. The static charge is 197
and the storage read is priced at 2100, returning any warm-read saving in `G'`. -/
theorem inside_to_first_branch {s : Frame.State} {m : Memory} {G c : Nat}
    {base pid tp off len up d lo rp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [0, 0x140, pid, tp, off, len, up, d, lo, 0xa0, rp, 0x5a6bcfda] m G c)
    (paid : m.size = 768) (hb : m.wordAt 0x80 = base) (gas : c + 2297 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G + 2000 →
      Sh W t [0x1acf, U256.eqCheck 0 (U256.sltCheck (insideCurrentTick W ctx base) lo),
        insideCurrentTick W ctx base, tickSlot base up, d, 0, 0x140, pid, tp, off, len, up,
        tickSlot base lo, lo, 0xa0, rp, 0x5a6bcfda]
        (insideScratch (insideScratch m base lo) base up) G' (c + 2297) →
      Reach ⟨0x1690, ctx, t⟩ P) :
    Reach ⟨0x165a, ctx, s⟩ P := by
  refine inside_lower_slot hc fork h paid hb (by omega) fun _ lower => ?_
  exact inside_upper_slot_branch hc fork lower paid hb gas k

/-- **`inside_to_first_branch`, priced**: with the pool's first word already read in the frame
(the head reads it at `0x3577`), its read here at `0x1681` costs `100`: `297` gas in place of
`2297`. -/
theorem inside_to_first_branch_priced {s : Frame.State} {m : Memory} {G c : Nat}
    {base pid tp off len up d lo rp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [0, 0x140, pid, tp, off, len, up, d, lo, 0xa0, rp, 0x5a6bcfda] m G c)
    (paid : m.size = 768) (hb : m.wordAt 0x80 = base)
    (hot : (ctx.recipient, base) ∈ s.accessedStorageKeys) (gas : c + 297 ≤ G)
    (k : ∀ t G', G ≤ G' → G' ≤ G →
      Sh W t [0x1acf, U256.eqCheck 0 (U256.sltCheck (insideCurrentTick W ctx base) lo),
        insideCurrentTick W ctx base, tickSlot base up, d, 0, 0x140, pid, tp, off, len, up,
        tickSlot base lo, lo, 0xa0, rp, 0x5a6bcfda]
        (insideScratch (insideScratch m base lo) base up) G' (c + 297) →
      (ctx.recipient, base) ∈ t.accessedStorageKeys →
      Reach ⟨0x1690, ctx, t⟩ P) :
    Reach ⟨0x165a, ctx, s⟩ P := by
  refine Sh.warm (pc' := 0x1681) (R := fun t => Sh W t [base, tickSlot base up, d, 0, 0x140, pid, tp,
      off, len, up, tickSlot base lo, lo, 0xa0, rp, 0x5a6bcfda]
      (insideScratch (insideScratch m base lo) base up) G (c + 166)) hot
    (fun kw => inside_lower_slot hc fork h paid hb (by omega) fun _ lower =>
      inside_upper_slot_toRead hc fork lower paid hb (by omega) kw) fun _ h166 hot166 => ?_
  refine Sh.warm (pc' := 0x1690) (R := fun t => Sh W t [0x1acf,
      U256.eqCheck 0 (U256.sltCheck (insideCurrentTick W ctx base) lo),
      insideCurrentTick W ctx base, tickSlot base up, d, 0, 0x140, pid, tp, off, len, up,
      tickSlot base lo, lo, 0xa0, rp, 0x5a6bcfda]
      (insideScratch (insideScratch m base lo) base up) G (c + 266 + 31)) hot166 ?_
    fun t ready warm => k t G (Nat.le_refl _) (Nat.le_refl _) ready warm
  intro P' kw
  refine h166.sload_warm hc (pc := 0x1681) (nextAt_trie (by decide +kernel)) fork hot166 (by omega)
    (by change 14 < 1024; decide) (c + 266) (by omega) fun _ h266 => ?_
  exact inside_upper_slot_after hc fork h266 (by omega) kw

/-- Reserve from the first fee-growth branch to the position record. -/
def insideBranchReserve (ct lo up : U256) : Nat :=
  if ct.toInt < lo.toInt then 8463 else if ct.toInt < up.toInt then 12744 else 8501

/-- The number of reads from the first fee-growth branch to the position record. -/
def insideBranchReads (ct lo up : U256) : Nat :=
  if ct.toInt < lo.toInt then 4 else if ct.toInt < up.toInt then 6 else 4

/-- From the first fee-growth branch to the position record. The known reserve charges each
read as cold and the continuation gets back any warm-read saving. -/
theorem inside_branch_to_position {s : Frame.State} {m : Memory} {G c : Nat}
    {base pid tp off len up d lo rp : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [0x1acf, U256.eqCheck 0 (U256.sltCheck (insideCurrentTick W ctx base) lo),
      insideCurrentTick W ctx base, tickSlot base up, d, 0, 0x140, pid, tp, off, len, up,
      tickSlot base lo, lo, 0xa0, rp, 0x5a6bcfda] m G c)
    (paid : m.size = 768) (hb : m.wordAt 0x80 = base)
    (gas : c + insideBranchReserve (insideCurrentTick W ctx base) lo up ≤ G)
    (k : ∀ t G', G ≤ G' →
      G' ≤ G + 2000 * insideBranchReads (insideCurrentTick W ctx base) lo up →
      Sh W t [rp, d, 0, 0x140, pid, tp, off, len, up, insideWord W ctx.recipient base lo up 1,
        lo, 0xa0, insideWord W ctx.recipient base lo up 2, 0x5a6bcfda] m G'
        (c + insideBranchReserve (insideCurrentTick W ctx base) lo up) →
      Reach ⟨0x16aa, ctx, t⟩ P) :
    Reach ⟨0x1690, ctx, s⟩ P := by
  let ct := insideCurrentTick W ctx base
  let lower := tickSlot base lo
  let upper := tickSlot base up
  change Sh W s [0x1acf, U256.eqCheck 0 (U256.sltCheck ct lo), ct, upper, d, 0, 0x140,
    pid, tp, off, len, up, lower, lo, 0xa0, rp, 0x5a6bcfda] m G c at h
  change c + insideBranchReserve ct lo up ≤ G at gas
  change ∀ t G', G ≤ G' → G' ≤ G + 2000 * insideBranchReads ct lo up →
    Sh W t [rp, d, 0, 0x140, pid, tp, off, len, up, insideWord W ctx.recipient base lo up 1,
      lo, 0xa0, insideWord W ctx.recipient base lo up 2, 0x5a6bcfda] m G'
      (c + insideBranchReserve ct lo up) → Reach ⟨0x16aa, ctx, t⟩ P at k
  have baseLoad : Bytes.toU256 (Array.sliceD m.data (U256.toNat 0x80) 32 0) = base := hb
  have insideFormula (i : U256) :
      insideWord W ctx.recipient base lo up i =
        if ct.toInt < lo.toInt then sget W ctx (lower + i) - sget W ctx (upper + i)
        else if up.toInt ≤ ct.toInt then sget W ctx (upper + i) - sget W ctx (lower + i)
        else sget W ctx (base + i) - sget W ctx (lower + i) - sget W ctx (upper + i) := rfl
  by_cases below : ct.toInt < lo.toInt
  · simp only [insideBranchReserve, insideBranchReads, ite_eq_left below] at gas k
    have fall : U256.eqCheck 0 (U256.sltCheck ct lo) = 0 := by
      rw [Blanc.Lift.WordBits.sltCheck_eq, ite_eq_left below]; decide
    refine (h.snd_eq fall).jumpi_fall hc (pc := 0x1690) (jumpAt_trie (by decide +kernel)) (by omega)
      (c + 10) rfl fun _ h10 => ?_
    refine h10.pop hc (pc := 0x1691) (nextAt_trie (by decide +kernel)) (by omega)
      (c + 12) rfl fun _ h12 => ?_
    refine h12.push hc (pc := 0x1692) [0x02] (by decide) (nextAt_trie (by decide +kernel))
      (by decide) (by omega) (by change 14 < 1024; decide) 0x02
      (c + 15) rfl rfl fun _ h15 => ?_
    refine h15.dup hc 0 rfl (pc := 0x1694) (nextAt_trie (by decide +kernel)) (by omega) (by change 15 < 1024; decide)
      (c + 18) rfl fun _ h18 => ?_
    refine h18.push hc (pc := 0x1695) [0x01] (by decide) (nextAt_trie (by decide +kernel))
      (by decide) (by omega) (by change 16 < 1024; decide) 0x01
      (c + 21) rfl rfl fun _ h21 => ?_
    refine h21.dup hc 12 rfl (pc := 0x1697) (nextAt_trie (by decide +kernel)) (by omega) (by change 17 < 1024; decide)
      (c + 24) rfl fun _ h24 => ?_
    refine h24.bin hc (pc := 0x1698) (op := .add) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by change 16 < 1024; decide) (lower + 1) rfl
      (c + 27) rfl fun _ h27 => ?_
    refine h27.sload hc (pc := 0x1699) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 16 < 1024; decide)
      (c + 2127) (by omega) fun _ G1 hG1 hG1' h2127 => ?_
    refine h2127.push hc (pc := 0x169a) [0x01] (by decide) (nextAt_trie (by decide +kernel))
      (by decide) (by omega) (by change 17 < 1024; decide) 0x01
      (c + 2130) rfl rfl fun _ h2130 => ?_
    refine h2130.dup hc 4 rfl (pc := 0x169c) (nextAt_trie (by decide +kernel)) (by omega) (by change 18 < 1024; decide)
      (c + 2133) rfl fun _ h2133 => ?_
    refine h2133.bin hc (pc := 0x169d) (op := .add) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by change 17 < 1024; decide) (upper + 1) rfl
      (c + 2136) rfl fun _ h2136 => ?_
    refine h2136.sload hc (pc := 0x169e) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 17 < 1024; decide)
      (c + 4236) (by omega) fun _ G2 hG2 hG2' h4236 => ?_
    refine h4236.swap hc 0 rfl (pc := 0x169f) (nextAt_trie (by decide +kernel)) (by omega)
      (c + 4239) rfl fun _ h4239 => ?_
    refine h4239.bin hc (pc := 0x16a0) (op := .sub) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by change 16 < 1024; decide) ((sget W ctx (lower + 1)) - (sget W ctx (upper + 1))) rfl
      (c + 4242) rfl fun _ h4242 => ?_
    refine h4242.swap hc 11 rfl (pc := 0x16a1) (nextAt_trie (by decide +kernel)) (by omega)
      (c + 4245) rfl fun _ h4245 => ?_
    refine h4245.bin hc (pc := 0x16a2) (op := .add) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by change 15 < 1024; decide) (lower + 2) rfl
      (c + 4248) rfl fun _ h4248 => ?_
    refine h4248.sload hc (pc := 0x16a3) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 15 < 1024; decide)
      (c + 6348) (by omega) fun _ G3 hG3 hG3' h6348 => ?_
    refine h6348.swap hc 1 rfl (pc := 0x16a4) (nextAt_trie (by decide +kernel)) (by omega)
      (c + 6351) rfl fun _ h6351 => ?_
    refine h6351.bin hc (pc := 0x16a5) (op := .add) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by change 14 < 1024; decide) (upper + 2) rfl
      (c + 6354) rfl fun _ h6354 => ?_
    refine h6354.sload hc (pc := 0x16a6) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 14 < 1024; decide)
      (c + 8454) (by omega) fun _ G4 hG4 hG4' h8454 => ?_
    refine h8454.swap hc 0 rfl (pc := 0x16a7) (nextAt_trie (by decide +kernel)) (by omega)
      (c + 8457) rfl fun _ h8457 => ?_
    refine h8457.bin hc (pc := 0x16a8) (op := .sub) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by change 13 < 1024; decide) ((sget W ctx (lower + 2)) - (sget W ctx (upper + 2))) rfl
      (c + 8460) rfl fun _ h8460 => ?_
    refine h8460.swap hc 11 rfl (pc := 0x16a9) (nextAt_trie (by decide +kernel)) (by omega)
      (c + 8463) rfl fun _ h8463 => ?_
    have side1 : ((sget W ctx (lower + 1)) - (sget W ctx (upper + 1))) = insideWord W ctx.recipient base lo up 1 := by
      rw [insideFormula 1, ite_eq_left below]
    have side2 : ((sget W ctx (lower + 2)) - (sget W ctx (upper + 2))) = insideWord W ctx.recipient base lo up 2 := by
      rw [insideFormula 2, ite_eq_left below]
    exact k _ G4 (by omega) (by omega) (h8463.stack_eq (by rw [side1, side2]; rfl))
  · have firstTaken : U256.eqCheck 0 (U256.sltCheck ct lo) ≠ 0 := by
      rw [Blanc.Lift.WordBits.sltCheck_eq, ite_eq_right below]; decide
    have prefixGas : c + 29 ≤ G := by
      unfold insideBranchReserve at gas
      rw [ite_eq_right below] at gas
      split at gas <;> omega
    refine h.jumpi_taken hc (pc := 0x1690) (jumpAt_trie (by decide +kernel)) firstTaken
      (by decide +kernel) (by omega) 0x1acf
      (c + 10) rfl rfl fun _ h10 => ?_
    refine h10.jumpdest hc (pc := 0x1acf) (jumpAt_trie (by decide +kernel)) (by omega)
      (c + 11) rfl fun _ h11 => ?_
    refine h11.swap hc 0 rfl (pc := 0x1ad0) (nextAt_trie (by decide +kernel)) (by omega)
      (c + 14) rfl fun _ h14 => ?_
    refine h14.swap hc 9 rfl (pc := 0x1ad1) (nextAt_trie (by decide +kernel)) (by omega)
      (c + 17) rfl fun _ h17 => ?_
    refine h17.swap hc 0 rfl (pc := 0x1ad2) (nextAt_trie (by decide +kernel)) (by omega)
      (c + 20) rfl fun _ h20 => ?_
    refine h20.dup hc 9 rfl (pc := 0x1ad3) (nextAt_trie (by decide +kernel)) (by omega) (by change 15 < 1024; decide)
      (c + 23) rfl fun _ h23 => ?_
    refine h23.bin hc (pc := 0x1ad4) (op := .sgt) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by change 14 < 1024; decide) (U256.sgtCheck up ct) rfl
      (c + 26) rfl fun _ h26 => ?_
    refine h26.push hc (pc := 0x1ad5) [0x1a, 0xf5] (by decide) (nextAt_trie (by decide +kernel))
      (by decide) (by omega) (by change 15 < 1024; decide) 0x1af5
      (c + 29) rfl rfl fun _ h29 => ?_
    by_cases inRange : ct.toInt < up.toInt
    · simp only [insideBranchReserve, insideBranchReads, ite_eq_right below, ite_eq_left inRange] at gas k
      have notAbove : ¬ up.toInt ≤ ct.toInt := Int.not_le.mpr inRange
      have secondTaken : U256.sgtCheck up ct ≠ 0 := by
        rw [Blanc.Lift.WordBits.sgtCheck_eq, ite_eq_left inRange]; decide
      refine h29.jumpi_taken hc (pc := 0x1ad8) (jumpAt_trie (by decide +kernel)) secondTaken
        (by decide +kernel) (by omega) 0x1af5
        (c + 39) rfl rfl fun _ h39 => ?_
      refine h39.jumpdest hc (pc := 0x1af5) (jumpAt_trie (by decide +kernel)) (by omega)
        (c + 40) rfl fun _ h40 => ?_
      refine h40.swap hc 8 rfl (pc := 0x1af6) (nextAt_trie (by decide +kernel)) (by omega)
        (c + 43) rfl fun _ h43 => ?_
      refine h43.push hc (pc := 0x1af7) [0x02] (by decide) (nextAt_trie (by decide +kernel))
        (by decide) (by omega) (by change 14 < 1024; decide) 0x02
        (c + 46) rfl rfl fun _ h46 => ?_
      refine h46.push hc (pc := 0x1af9) [0x01] (by decide) (nextAt_trie (by decide +kernel))
        (by decide) (by omega) (by change 15 < 1024; decide) 0x01
        (c + 49) rfl rfl fun _ h49 => ?_
      refine h49.push hc (pc := 0x1afb) [0x80] (by decide) (nextAt_trie (by decide +kernel))
        (by decide) (by omega) (by change 16 < 1024; decide) 0x80
        (c + 52) rfl rfl fun _ h52 => ?_
      refine h52.mload hc (pc := 0x1afd) (nextAt_trie (by decide +kernel))
        (by change memorySizeAfterAccess m.size 128 32 = m.size; rw [paid]; decide)
        (by omega) (by change 16 < 1024; decide) base baseLoad
        (c + 55) rfl fun _ h55 => ?_
      refine h55.bin hc (pc := 0x1afe) (op := .add) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change 15 < 1024; decide) (base + 1) rfl
        (c + 58) rfl fun _ h58 => ?_
      refine h58.sload hc (pc := 0x1aff) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 15 < 1024; decide)
        (c + 2158) (by omega) fun _ G1 hG1 hG1' h2158 => ?_
      refine h2158.push hc (pc := 0x1b00) [0x01] (by decide) (nextAt_trie (by decide +kernel))
        (by decide) (by omega) (by change 16 < 1024; decide) 0x01
        (c + 2161) rfl rfl fun _ h2161 => ?_
      refine h2161.dup hc 12 rfl (pc := 0x1b02) (nextAt_trie (by decide +kernel)) (by omega) (by change 17 < 1024; decide)
        (c + 2164) rfl fun _ h2164 => ?_
      refine h2164.bin hc (pc := 0x1b03) (op := .add) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change 16 < 1024; decide) (lower + 1) rfl
        (c + 2167) rfl fun _ h2167 => ?_
      refine h2167.sload hc (pc := 0x1b04) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 16 < 1024; decide)
        (c + 4267) (by omega) fun _ G2 hG2 hG2' h4267 => ?_
      refine h4267.swap hc 0 rfl (pc := 0x1b05) (nextAt_trie (by decide +kernel)) (by omega)
        (c + 4270) rfl fun _ h4270 => ?_
      refine h4270.bin hc (pc := 0x1b06) (op := .sub) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change 15 < 1024; decide) ((sget W ctx (base + 1)) - (sget W ctx (lower + 1))) rfl
        (c + 4273) rfl fun _ h4273 => ?_
      refine h4273.push hc (pc := 0x1b07) [0x01] (by decide) (nextAt_trie (by decide +kernel))
        (by decide) (by omega) (by change 16 < 1024; decide) 0x01
        (c + 4276) rfl rfl fun _ h4276 => ?_
      refine h4276.dup hc 3 rfl (pc := 0x1b09) (nextAt_trie (by decide +kernel)) (by omega) (by change 17 < 1024; decide)
        (c + 4279) rfl fun _ h4279 => ?_
      refine h4279.bin hc (pc := 0x1b0a) (op := .add) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change 16 < 1024; decide) (upper + 1) rfl
        (c + 4282) rfl fun _ h4282 => ?_
      refine h4282.sload hc (pc := 0x1b0b) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 16 < 1024; decide)
        (c + 6382) (by omega) fun _ G3 hG3 hG3' h6382 => ?_
      refine h6382.swap hc 0 rfl (pc := 0x1b0c) (nextAt_trie (by decide +kernel)) (by omega)
        (c + 6385) rfl fun _ h6385 => ?_
      refine h6385.bin hc (pc := 0x1b0d) (op := .sub) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change 15 < 1024; decide) (((sget W ctx (base + 1)) - (sget W ctx (lower + 1))) - (sget W ctx (upper + 1))) rfl
        (c + 6388) rfl fun _ h6388 => ?_
      refine h6388.swap hc 10 rfl (pc := 0x1b0e) (nextAt_trie (by decide +kernel)) (by omega)
        (c + 6391) rfl fun _ h6391 => ?_
      refine h6391.dup hc 1 rfl (pc := 0x1b0f) (nextAt_trie (by decide +kernel)) (by omega) (by change 16 < 1024; decide)
        (c + 6394) rfl fun _ h6394 => ?_
      refine h6394.dup hc 0 rfl (pc := 0x1b10) (nextAt_trie (by decide +kernel)) (by omega) (by change 17 < 1024; decide)
        (c + 6397) rfl fun _ h6397 => ?_
      refine h6397.push hc (pc := 0x1b11) [0x80] (by decide) (nextAt_trie (by decide +kernel))
        (by decide) (by omega) (by change 18 < 1024; decide) 0x80
        (c + 6400) rfl rfl fun _ h6400 => ?_
      refine h6400.mload hc (pc := 0x1b13) (nextAt_trie (by decide +kernel))
        (by change memorySizeAfterAccess m.size 128 32 = m.size; rw [paid]; decide)
        (by omega) (by change 18 < 1024; decide) base baseLoad
        (c + 6403) rfl fun _ h6403 => ?_
      refine h6403.bin hc (pc := 0x1b14) (op := .add) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change 17 < 1024; decide) (base + 2) rfl
        (c + 6406) rfl fun _ h6406 => ?_
      refine h6406.sload hc (pc := 0x1b15) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 17 < 1024; decide)
        (c + 8506) (by omega) fun _ G4 hG4 hG4' h8506 => ?_
      refine h8506.swap hc 1 rfl (pc := 0x1b16) (nextAt_trie (by decide +kernel)) (by omega)
        (c + 8509) rfl fun _ h8509 => ?_
      refine h8509.bin hc (pc := 0x1b17) (op := .add) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change 16 < 1024; decide) (lower + 2) rfl
        (c + 8512) rfl fun _ h8512 => ?_
      refine h8512.sload hc (pc := 0x1b18) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 16 < 1024; decide)
        (c + 10612) (by omega) fun _ G5 hG5 hG5' h10612 => ?_
      refine h10612.swap hc 0 rfl (pc := 0x1b19) (nextAt_trie (by decide +kernel)) (by omega)
        (c + 10615) rfl fun _ h10615 => ?_
      refine h10615.bin hc (pc := 0x1b1a) (op := .sub) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change 15 < 1024; decide) ((sget W ctx (base + 2)) - (sget W ctx (lower + 2))) rfl
        (c + 10618) rfl fun _ h10618 => ?_
      refine h10618.swap hc 1 rfl (pc := 0x1b1b) (nextAt_trie (by decide +kernel)) (by omega)
        (c + 10621) rfl fun _ h10621 => ?_
      refine h10621.bin hc (pc := 0x1b1c) (op := .add) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change 14 < 1024; decide) (upper + 2) rfl
        (c + 10624) rfl fun _ h10624 => ?_
      refine h10624.sload hc (pc := 0x1b1d) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 14 < 1024; decide)
        (c + 12724) (by omega) fun _ G6 hG6 hG6' h12724 => ?_
      refine h12724.swap hc 0 rfl (pc := 0x1b1e) (nextAt_trie (by decide +kernel)) (by omega)
        (c + 12727) rfl fun _ h12727 => ?_
      refine h12727.bin hc (pc := 0x1b1f) (op := .sub) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change 13 < 1024; decide) (((sget W ctx (base + 2)) - (sget W ctx (lower + 2))) - (sget W ctx (upper + 2))) rfl
        (c + 12730) rfl fun _ h12730 => ?_
      refine h12730.swap hc 11 rfl (pc := 0x1b20) (nextAt_trie (by decide +kernel)) (by omega)
        (c + 12733) rfl fun _ h12733 => ?_
      refine h12733.push hc (pc := 0x1b21) [0x16, 0xaa] (by decide) (nextAt_trie (by decide +kernel))
        (by decide) (by omega) (by change 14 < 1024; decide) 0x16aa
        (c + 12736) rfl rfl fun _ h12736 => ?_
      refine h12736.jump hc (pc := 0x1b24) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega) 0x16aa
        (c + 12744) rfl rfl fun _ h12744 => ?_
      have side1 : (((sget W ctx (base + 1)) - (sget W ctx (lower + 1))) - (sget W ctx (upper + 1))) = insideWord W ctx.recipient base lo up 1 := by
        rw [insideFormula 1, ite_eq_right below, ite_eq_right notAbove]
      have side2 : (((sget W ctx (base + 2)) - (sget W ctx (lower + 2))) - (sget W ctx (upper + 2))) = insideWord W ctx.recipient base lo up 2 := by
        rw [insideFormula 2, ite_eq_right below, ite_eq_right notAbove]
      exact k _ G6 (by omega) (by omega) (h12744.stack_eq (by rw [side1, side2]; rfl))
    · simp only [insideBranchReserve, insideBranchReads, ite_eq_right below, ite_eq_right inRange] at gas k
      have above : up.toInt ≤ ct.toInt := Int.not_lt.mp inRange
      have fallInside : U256.sgtCheck up ct = 0 := by
        rw [Blanc.Lift.WordBits.sgtCheck_eq, ite_eq_right inRange]
      refine (h29.snd_eq fallInside).jumpi_fall hc (pc := 0x1ad8) (jumpAt_trie (by decide +kernel)) (by omega)
        (c + 39) rfl fun _ h39 => ?_
      refine h39.push hc (pc := 0x1ad9) [0x02] (by decide) (nextAt_trie (by decide +kernel))
        (by decide) (by omega) (by change 14 < 1024; decide) 0x02
        (c + 42) rfl rfl fun _ h42 => ?_
      refine h42.dup hc 0 rfl (pc := 0x1adb) (nextAt_trie (by decide +kernel)) (by omega) (by change 15 < 1024; decide)
        (c + 45) rfl fun _ h45 => ?_
      refine h45.push hc (pc := 0x1adc) [0x01] (by decide) (nextAt_trie (by decide +kernel))
        (by decide) (by omega) (by change 16 < 1024; decide) 0x01
        (c + 48) rfl rfl fun _ h48 => ?_
      refine h48.dup hc 12 rfl (pc := 0x1ade) (nextAt_trie (by decide +kernel)) (by omega) (by change 17 < 1024; decide)
        (c + 51) rfl fun _ h51 => ?_
      refine h51.bin hc (pc := 0x1adf) (op := .add) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change 16 < 1024; decide) (upper + 1) rfl
        (c + 54) rfl fun _ h54 => ?_
      refine h54.sload hc (pc := 0x1ae0) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 16 < 1024; decide)
        (c + 2154) (by omega) fun _ G1 hG1 hG1' h2154 => ?_
      refine h2154.push hc (pc := 0x1ae1) [0x01] (by decide) (nextAt_trie (by decide +kernel))
        (by decide) (by omega) (by change 17 < 1024; decide) 0x01
        (c + 2157) rfl rfl fun _ h2157 => ?_
      refine h2157.dup hc 4 rfl (pc := 0x1ae3) (nextAt_trie (by decide +kernel)) (by omega) (by change 18 < 1024; decide)
        (c + 2160) rfl fun _ h2160 => ?_
      refine h2160.bin hc (pc := 0x1ae4) (op := .add) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change 17 < 1024; decide) (lower + 1) rfl
        (c + 2163) rfl fun _ h2163 => ?_
      refine h2163.sload hc (pc := 0x1ae5) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 17 < 1024; decide)
        (c + 4263) (by omega) fun _ G2 hG2 hG2' h4263 => ?_
      refine h4263.swap hc 0 rfl (pc := 0x1ae6) (nextAt_trie (by decide +kernel)) (by omega)
        (c + 4266) rfl fun _ h4266 => ?_
      refine h4266.bin hc (pc := 0x1ae7) (op := .sub) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change 16 < 1024; decide) ((sget W ctx (upper + 1)) - (sget W ctx (lower + 1))) rfl
        (c + 4269) rfl fun _ h4269 => ?_
      refine h4269.swap hc 11 rfl (pc := 0x1ae8) (nextAt_trie (by decide +kernel)) (by omega)
        (c + 4272) rfl fun _ h4272 => ?_
      refine h4272.bin hc (pc := 0x1ae9) (op := .add) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change 15 < 1024; decide) (upper + 2) rfl
        (c + 4275) rfl fun _ h4275 => ?_
      refine h4275.sload hc (pc := 0x1aea) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 15 < 1024; decide)
        (c + 6375) (by omega) fun _ G3 hG3 hG3' h6375 => ?_
      refine h6375.swap hc 1 rfl (pc := 0x1aeb) (nextAt_trie (by decide +kernel)) (by omega)
        (c + 6378) rfl fun _ h6378 => ?_
      refine h6378.bin hc (pc := 0x1aec) (op := .add) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change 14 < 1024; decide) (lower + 2) rfl
        (c + 6381) rfl fun _ h6381 => ?_
      refine h6381.sload hc (pc := 0x1aed) (nextAt_trie (by decide +kernel)) fork (by omega) (by change 14 < 1024; decide)
        (c + 8481) (by omega) fun _ G4 hG4 hG4' h8481 => ?_
      refine h8481.swap hc 0 rfl (pc := 0x1aee) (nextAt_trie (by decide +kernel)) (by omega)
        (c + 8484) rfl fun _ h8484 => ?_
      refine h8484.bin hc (pc := 0x1aef) (op := .sub) rfl (nextAt_trie (by decide +kernel))
        (by omega) (by change 13 < 1024; decide) ((sget W ctx (upper + 2)) - (sget W ctx (lower + 2))) rfl
        (c + 8487) rfl fun _ h8487 => ?_
      refine h8487.swap hc 11 rfl (pc := 0x1af0) (nextAt_trie (by decide +kernel)) (by omega)
        (c + 8490) rfl fun _ h8490 => ?_
      refine h8490.push hc (pc := 0x1af1) [0x16, 0xaa] (by decide) (nextAt_trie (by decide +kernel))
        (by decide) (by omega) (by change 14 < 1024; decide) 0x16aa
        (c + 8493) rfl rfl fun _ h8493 => ?_
      refine h8493.jump hc (pc := 0x1af4) (jumpAt_trie (by decide +kernel)) (by decide +kernel) (by omega) 0x16aa
        (c + 8501) rfl rfl fun _ h8501 => ?_
      have side1 : ((sget W ctx (upper + 1)) - (sget W ctx (lower + 1))) = insideWord W ctx.recipient base lo up 1 := by
        rw [insideFormula 1, ite_eq_right below, ite_eq_left above]
      have side2 : ((sget W ctx (upper + 2)) - (sget W ctx (lower + 2))) = insideWord W ctx.recipient base lo up 2 := by
        rw [insideFormula 2, ite_eq_right below, ite_eq_left above]
      exact k _ G4 (by omega) (by omega) (h8501.stack_eq (by rw [side1, side2]; rfl))

private theorem tickFlagsCharge_le (W : World) (ctx : CallContext) :
    tickFlagsCharge W ctx ≤ 102574 := by
  unfold tickFlagsCharge
  split <;> split <;> omega

private theorem insideBranchReserve_le (ct lo up : U256) : insideBranchReserve ct lo up ≤ 12744 := by
  unfold insideBranchReserve
  split
  · decide
  · split <;> decide

private theorem insideBranchReads_le (ct lo up : U256) : insideBranchReads ct lo up ≤ 6 := by
  unfold insideBranchReads
  split
  · decide
  · split <;> decide

/-- A fresh deployed modification reaches the position record with the fee growth computed
for the actual range. Both zero and nonzero amounts use the shared fee-growth body. -/
theorem to_position {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (initial : Sh W s [] Memory.empty G 0) :
    let delta := U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))
    let entryWorld := if delta = 0 then W else tickFlagsWorld W ctx
    let entryMemory := if delta = 0 then mm27 ctx else tickFlagsMemory W ctx
    let spent := if delta = 0 then 4523 else tickFlagsCharge W ctx
    let base := poolSlot ctx
    let lo := U256.signextend 2 (cw ctx 0xa4)
    let up := U256.signextend 2 (cw ctx 0xc4)
    (delta ≠ 0 → TickFacts W ctx) →
    (U256.eqCheck (lowerSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xa4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0) →
    (U256.eqCheck (upperSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xc4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0) →
    (if delta = 0 then 19564 else 117615) ≤ G →
    (∀ state G', G ≤ G' → G' ≤ G + 112400 →
      Sh entryWorld state [0x1c0, U256.signextend 0xf (cw ctx 0xe4), 0, 0x140, poolId ctx,
        0x280, 0x164, 0, up, insideWord entryWorld ctx.recipient base lo up 1,
        lo, 0xa0, insideWord entryWorld ctx.recipient base lo up 2, 0x5a6bcfda]
        (insideScratch (insideScratch entryMemory base lo) base up) G'
        (spent + 2297 + insideBranchReserve (insideCurrentTick entryWorld ctx base) lo up) →
      Reach ⟨0x16aa, ctx, state⟩ P) →
    Reach ⟨0, ctx, s⟩ P := by
  intro delta entryWorld entryMemory spent base lo up tickFacts lowerAligned upperAligned budget k
  have remaining : spent + 2297 + 12744 ≤ G := by
    have charges := tickFlagsCharge_le W ctx
    by_cases zero : delta = 0
    · rw [ite_eq_left zero] at budget
      dsimp only [spent]
      rw [ite_eq_left zero]
      omega
    · rw [ite_eq_right zero] at budget
      dsimp only [spent]
      rw [ite_eq_right zero]
      omega
  have headBudget : (if delta = 0 then 4523 else 102574) ≤ G := by
    by_cases zero : delta = 0
    · simp only [ite_eq_left zero] at budget ⊢
      omega
    · simp only [ite_eq_right zero] at budget ⊢
      omega
  refine to_inside R F initial tickFacts lowerAligned upperAligned headBudget
    fun state G1 headLower headUpper paid baseWord ready => ?_
  change Sh entryWorld state (tickFlagTail ctx) entryMemory G1 spent at ready
  refine inside_to_first_branch R.code R.fork (base := base) ready paid baseWord (by omega)
    fun state G2 firstLower firstUpper atBranch => ?_
  let m := insideScratch (insideScratch entryMemory base lo) base up
  have branchPaid : m.size = 768 := insideScratch_size (insideScratch_size paid base lo) base up
  have branchBase : m.wordAt 0x80 = base :=
    (insideScratch_wordAt _ _ _ 0x80 (by decide)).trans
      ((insideScratch_wordAt _ _ _ 0x80 (by decide)).trans baseWord)
  have branchReserve := insideBranchReserve_le (insideCurrentTick entryWorld ctx base) lo up
  have branchReads := insideBranchReads_le (insideCurrentTick entryWorld ctx base) lo up
  have branchGas : spent + 2297 + insideBranchReserve (insideCurrentTick entryWorld ctx base) lo up ≤ G2 := by
    omega
  refine inside_branch_to_position R.code R.fork (base := base) (lo := lo) (up := up)
    atBranch branchPaid branchBase branchGas fun state G3 branchLower branchUpper atPosition => ?_
  change G3 ≤ G2 + 2000 * insideBranchReads (insideCurrentTick entryWorld ctx base) lo up at branchUpper
  exact k state G3 (headLower.trans (firstLower.trans branchLower)) (by omega) atPosition

private theorem flipMemoryIf_wordAt (flag : U256) (m : Memory) (bitmap tick spacing : U256)
    (i : Nat) (outside : 64 ≤ i) :
    (flipMemoryIf flag m bitmap tick spacing).wordAt i = m.wordAt i := by
  unfold flipMemoryIf
  split
  · rfl
  · exact flipCaller_scratchWord m bitmap tick spacing i outside

private theorem tickFlagsMemory_wordAt (W : World) (ctx : CallContext) (i : Nat)
    (outside : 64 ≤ i) (beforeFlags : i + 32 ≤ 0x280) :
    (tickFlagsMemory W ctx).wordAt i = (mm27 ctx).wordAt i := by
  unfold tickFlagsMemory
  rw [flipMemoryIf_wordAt _ _ _ _ _ i outside, flipMemoryIf_wordAt _ _ _ _ _ i outside]
  exact (wordAt_mstore_ne _ i (U256.toNat 0x2c0) _ (Or.inr (by change i + 32 ≤ 0x2c0; omega))).trans <|
    (wordAt_mstore_ne _ i (U256.toNat 0x2e0) _ (Or.inr (by change i + 32 ≤ 0x2e0; omega))).trans <|
    (wordAt_mstore_ne _ i (U256.toNat 0x20) _ (Or.inl outside)).trans <|
    (wordAt_mstore_ne _ i (U256.toNat 0) _ (Or.inl (by change 32 ≤ i; omega))).trans <|
    (wordAt_mstore_ne _ i (U256.toNat 0x280) _ (Or.inr beforeFlags)).trans <|
    (wordAt_mstore_ne _ i (U256.toNat 0x2a0) _ (Or.inr (by change i + 32 ≤ 0x2a0; omega))).trans <|
    (wordAt_mstore_ne _ i (U256.toNat 0x20) _ (Or.inl outside)).trans <|
    wordAt_mstore_ne _ i (U256.toNat 0) _ (Or.inl (by change 32 ≤ i; omega))

private theorem mm27_free (ctx : CallContext) : (mm27 ctx).wordAt 0x40 = 0x300 := by
  unfold mm27 mm26 mm25 mm24 mm23
  iterate 4 rw [wordAt_mstore_ne _ 0x40 _ _ (by decide)]
  exact wordAt_mstore _ 0x40 _

private theorem mm27_owner (ctx : CallContext) : (mm27 ctx).wordAt 0x1c0 = ctx.caller.toU256 := by
  unfold mm27 mm26 mm25 mm24 mm23 mm22 mm21 mm20 mm19 mm18 mm17
  iterate 10 rw [wordAt_mstore_ne _ 0x1c0 _ _ (by decide)]
  exact wordAt_mstore _ 0x1c0 _

private theorem mm27_salt (ctx : CallContext) : (mm27 ctx).wordAt 0x260 = cw ctx 0x104 := by
  unfold mm27 mm26 mm25 mm24 mm23 mm22
  iterate 5 rw [wordAt_mstore_ne _ 0x260 _ _ (by decide)]
  exact wordAt_mstore _ 0x260 _

/-- Free pointer, owner and salt in the memory of the deployed zero-delta head. -/
theorem zero_mm27_positionWords (ctx : CallContext) :
    (mm27 ctx).wordAt 0x40 = 0x300 ∧
    (mm27 ctx).wordAt 0x1c0 = ctx.caller.toU256 ∧
    (mm27 ctx).wordAt 0x260 = cw ctx 0x104 :=
  ⟨mm27_free ctx, mm27_owner ctx, mm27_salt ctx⟩

private theorem positionMemory_wordAt (m : Memory) (owner : Address) (lo up salt base : U256)
    (i : Nat) (afterScratch : 64 ≤ i) (beforeHash : i + 32 ≤ 0x300) :
    (positionLoadMemory (positionKeyMemory m owner lo up salt)
      (positionKey owner lo up salt) base).wordAt i = m.wordAt i := by
  let k1 := m.write 0x326 salt.toBytes
  let k2 := k1.write 0x306 up.toBytes
  let k3 := k2.write 0x303 lo.toBytes
  let packed := positionKeyMemory m owner lo up salt
  let l1 := packed.write 0x340 (0 : U256).toBytes
  let l2 := l1.write 0x320 (0 : U256).toBytes
  let l3 := l2.write 0x300 (0 : U256).toBytes
  let l4 := l3.write 0 (positionKey owner lo up salt).toBytes
  have packedKeeps : packed.wordAt i = m.wordAt i :=
    (wordAt_mstore_ne k3 i 0x300 owner.toU256 (Or.inr beforeHash)).trans <|
    (wordAt_mstore_ne k2 i 0x303 lo (Or.inr (beforeHash.trans (by decide)))).trans <|
    (wordAt_mstore_ne k1 i 0x306 up (Or.inr (beforeHash.trans (by decide)))).trans <|
    wordAt_mstore_ne m i 0x326 salt (Or.inr (beforeHash.trans (by decide)))
  exact
    (wordAt_mstore_ne l4 i 32 (base + 6) (Or.inl afterScratch)).trans <|
    (wordAt_mstore_ne l3 i 0 (positionKey owner lo up salt)
      (Or.inl ((show 0 + 32 ≤ 64 by decide).trans afterScratch))).trans <|
    (wordAt_mstore_ne l2 i 0x300 0 (Or.inr beforeHash)).trans <|
    (wordAt_mstore_ne l1 i 0x320 0 (Or.inr (beforeHash.trans (by decide)))).trans <|
    (wordAt_mstore_ne packed i 0x340 0 (Or.inr (beforeHash.trans (by decide)))).trans
      packedKeeps

private theorem positionMemory_size {m : Memory} (paid : m.size = 768) (owner : Address)
    (lo up salt base : U256) :
    (positionLoadMemory (positionKeyMemory m owner lo up salt)
      (positionKey owner lo up salt) base).size = 864 := by
  have m1 := (size_mstore paid (by decide) 0x326 salt).trans
    (by decide : memorySizeAfterAccess 768 0x326 32 = 864)
  have m2 := (size_mstore m1 (by decide) 0x306 up).trans
    (by decide : memorySizeAfterAccess 864 0x306 32 = 864)
  have m3 := (size_mstore m2 (by decide) 0x303 lo).trans
    (by decide : memorySizeAfterAccess 864 0x303 32 = 864)
  have packed : (positionKeyMemory m owner lo up salt).size = 864 :=
    (size_mstore m3 (by decide) 0x300 owner.toU256).trans
      (by decide : memorySizeAfterAccess 864 0x300 32 = 864)
  have m5 := (size_mstore packed (by decide) 0x340 0).trans
    (by decide : memorySizeAfterAccess 864 0x340 32 = 864)
  have m6 := (size_mstore m5 (by decide) 0x320 0).trans
    (by decide : memorySizeAfterAccess 864 0x320 32 = 864)
  have m7 := (size_mstore m6 (by decide) 0x300 0).trans
    (by decide : memorySizeAfterAccess 864 0x300 32 = 864)
  have m8 := (size_mstore m7 (by decide) 0 (positionKey owner lo up salt)).trans
    (by decide : memorySizeAfterAccess 864 0 32 = 864)
  exact (size_mstore m8 (by decide) 32 (base + 6)).trans (by decide)

private theorem mm27_params_word (ctx : CallContext) (i : Nat)
    (withinParams : 0xa0 ≤ i) (beforeOwner : i + 32 ≤ 0x1c0) :
    (mm27 ctx).wordAt i = (mm15 ctx).wordAt i := by
  have afterFree : 0x40 + 32 ≤ i := (show 0x40 + 32 ≤ 0xa0 by decide).trans withinParams
  exact
    (wordAt_mstore_ne (mm26 ctx) i 0x2e0 0 (Or.inr (beforeOwner.trans (by decide)))).trans <|
    (wordAt_mstore_ne (mm25 ctx) i 0x2c0 0 (Or.inr (beforeOwner.trans (by decide)))).trans <|
    (wordAt_mstore_ne (mm24 ctx) i 0x2a0 0 (Or.inr (beforeOwner.trans (by decide)))).trans <|
    (wordAt_mstore_ne (mm23 ctx) i 0x280 0 (Or.inr (beforeOwner.trans (by decide)))).trans <|
    (wordAt_mstore_ne (mm22 ctx) i 0x40 0x300 (Or.inl afterFree)).trans <|
    (wordAt_mstore_ne (mm21 ctx) i 0x260 (cw ctx 0x104) (Or.inr (beforeOwner.trans (by decide)))).trans <|
    (wordAt_mstore_ne (mm20 ctx) i 0x240 (U256.signextend 2 (cw ctx 0x64))
      (Or.inr (beforeOwner.trans (by decide)))).trans <|
    (wordAt_mstore_ne (mm19 ctx) i 0x220 (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4)))
      (Or.inr (beforeOwner.trans (by decide)))).trans <|
    (wordAt_mstore_ne (mm18 ctx) i 0x200 (U256.signextend 2 (cw ctx 0xc4))
      (Or.inr (beforeOwner.trans (by decide)))).trans <|
    (wordAt_mstore_ne (mm17 ctx) i 0x1e0 (U256.signextend 2 (cw ctx 0xa4))
      (Or.inr (beforeOwner.trans (by decide)))).trans <|
    (wordAt_mstore_ne (mm16 ctx) i 0x1c0 ctx.caller.toU256 (Or.inr beforeOwner)).trans <|
    wordAt_mstore_ne (mm15 ctx) i 0x40 0x280 (Or.inl afterFree)

private theorem mm15_currency_word (ctx : CallContext) (i : Nat)
    (afterBase : 0xa0 ≤ i) (beforeFee : i + 32 ≤ 0xe0) :
    (mm15 ctx).wordAt i = (mm4 ctx).wordAt i := by
  have after (j : Nat) (h : j + 32 ≤ 0xa0) : j + 32 ≤ i := h.trans afterBase
  have before (j : Nat) (h : 0xe0 ≤ j) : i + 32 ≤ j := beforeFee.trans h
  exact
    (wordAt_mstore_ne (mm14 ctx) i 0x80 (poolSlot ctx) (Or.inl afterBase)).trans <|
    (wordAt_mstore_ne (mm13 ctx) i 0x20 0x6 (Or.inl (after 0x20 (by decide)))).trans <|
    (wordAt_mstore_ne (mm12 ctx) i 0 (poolId ctx) (Or.inl (after 0 (by decide)))).trans <|
    (wordAt_mstore_ne (mm11 ctx) i 0x1a0 (cw ctx 0x104) (Or.inr (before 0x1a0 (by decide)))).trans <|
    (wordAt_mstore_ne (mm10 ctx) i 0x180 (cw ctx 0xe4) (Or.inr (before 0x180 (by decide)))).trans <|
    (wordAt_mstore_ne (mm9 ctx) i 0x160 (cw ctx 0xc4) (Or.inr (before 0x160 (by decide)))).trans <|
    (wordAt_mstore_ne (mm8 ctx) i 0x140 (cw ctx 0xa4) (Or.inr (before 0x140 (by decide)))).trans <|
    (wordAt_mstore_ne (mm7 ctx) i 0x40 0x1c0 (Or.inl (after 0x40 (by decide)))).trans <|
    (wordAt_mstore_ne (mm6 ctx) i 0x120 (cw ctx 0x84) (Or.inr (before 0x120 (by decide)))).trans <|
    (wordAt_mstore_ne (mm5 ctx) i 0x100 (cw ctx 0x64) (Or.inr (before 0x100 (by decide)))).trans <|
    wordAt_mstore_ne (mm4 ctx) i 0xe0 (cw ctx 0x44) (Or.inr beforeFee)

/-- The fee-entry memory after both inside-growth reads and the position hash. -/
def positionFeeEntryMemory (ctx : CallContext) (entry : Memory) : Memory :=
  let base := poolSlot ctx
  let lo := U256.signextend 2 (cw ctx 0xa4)
  let up := U256.signextend 2 (cw ctx 0xc4)
  let salt := cw ctx 0x104
  let scratch := insideScratch (insideScratch entry base lo) base up
  positionLoadMemory (positionKeyMemory scratch ctx.caller lo up salt)
    (positionKey ctx.caller lo up salt) base

private theorem positionFeeMemory_from (ctx : CallContext) (entry : Memory)
    (paid : entry.size = 768)
    (entryKeeps : ∀ i : Nat, 64 ≤ i → i + 32 ≤ 0x280 → entry.wordAt i = (mm27 ctx).wordAt i) :
    let result := positionFeeEntryMemory ctx entry
    result.size = 864 ∧ result.wordAt 0x40 = 0x300 ∧ result.wordAt 0x80 = poolSlot ctx ∧
      result.wordAt 0x120 = cw ctx 0x84 ∧ result.wordAt 0x180 = cw ctx 0xe4 ∧
      result.wordAt 0xa0 = cw ctx 0x4 ∧ result.wordAt 0xc0 = cw ctx 0x24 := by
  intro result
  let base := poolSlot ctx
  let lo := U256.signextend 2 (cw ctx 0xa4)
  let up := U256.signextend 2 (cw ctx 0xc4)
  let salt := cw ctx 0x104
  let scratch := insideScratch (insideScratch entry base lo) base up
  have scratchPaid : scratch.size = 768 :=
    insideScratch_size (insideScratch_size paid base lo) base up
  have common (i : Nat) (outside : 64 ≤ i) (beforeFlags : i + 32 ≤ 0x280) :
      result.wordAt i = (mm27 ctx).wordAt i :=
    (positionMemory_wordAt scratch ctx.caller lo up salt base i outside
      (beforeFlags.trans (by decide))).trans <|
    (insideScratch_wordAt (insideScratch entry base lo) base up i outside).trans <|
    (insideScratch_wordAt entry base lo i outside).trans <|
    entryKeeps i outside beforeFlags
  have param (i : Nat) (afterBase : 0xa0 ≤ i) (beforeOwner : i + 32 ≤ 0x1c0) :
      result.wordAt i = (mm15 ctx).wordAt i :=
    (common i ((show 64 ≤ 0xa0 by decide).trans afterBase)
      (beforeOwner.trans (by decide))).trans (mm27_params_word ctx i afterBase beforeOwner)
  have c0 : (mm4 ctx).wordAt 0xa0 = cw ctx 0x4 :=
    (wordAt_mstore_ne (mm3 ctx) 0xa0 0xc0 (cw ctx 0x24) (by decide)).trans
      (wordAt_mstore mm2 0xa0 (cw ctx 0x4))
  have c1 : (mm4 ctx).wordAt 0xc0 = cw ctx 0x24 :=
    wordAt_mstore (mm3 ctx) 0xc0 (cw ctx 0x24)
  exact ⟨positionMemory_size scratchPaid ctx.caller lo up salt base,
    (common 0x40 (by decide) (by decide)).trans (mm27_free ctx),
    (common 0x80 (by decide) (by decide)).trans (mm27_w80 ctx),
    (param 0x120 (by decide) (by decide)).trans (mm15_w120 ctx),
    (param 0x180 (by decide) (by decide)).trans (mm15_w180 ctx),
    (param 0xa0 (by decide) (by decide)).trans
      ((mm15_currency_word ctx 0xa0 (by decide) (by decide)).trans c0),
    (param 0xc0 (by decide) (by decide)).trans
      ((mm15_currency_word ctx 0xc0 (by decide) (by decide)).trans c1)⟩

/-- The fee-entry memory retains the pool and position arguments on both deployed paths. -/
theorem positionFeeMemory_facts (W : World) (ctx : CallContext) (updated : Bool) :
    let entry := match updated with
      | false => mm27 ctx
      | true => tickFlagsMemory W ctx
    let result := positionFeeEntryMemory ctx entry
    result.size = 864 ∧ result.wordAt 0x40 = 0x300 ∧ result.wordAt 0x80 = poolSlot ctx ∧
      result.wordAt 0x120 = cw ctx 0x84 ∧ result.wordAt 0x180 = cw ctx 0xe4 ∧
      result.wordAt 0xa0 = cw ctx 0x4 ∧ result.wordAt 0xc0 = cw ctx 0x24 := by
  cases updated
  · exact positionFeeMemory_from ctx (mm27 ctx) (mm27_size ctx) (fun _ _ _ => rfl)
  · exact positionFeeMemory_from ctx (tickFlagsMemory W ctx) (tickFlagsMemory_paid W ctx).1
      (tickFlagsMemory_wordAt W ctx)

/-- **The clear flags the removal's body reads** at `0x280` and `0x2c0` of its fee-entry memory are
the two ticks' flip flags of the world it entered with: `0` exactly when the tick's gross liquidity
is zero after the removal exactly when it was before. -/
theorem positionFeeEntryMemory_flags (W : World) (ctx : CallContext) :
    (positionFeeEntryMemory ctx (tickFlagsMemory W ctx)).wordAt 0x280 =
        U256.eqCheck (lowerSame W ctx) 0 ∧
      (positionFeeEntryMemory ctx (tickFlagsMemory W ctx)).wordAt 0x2c0 =
        U256.eqCheck (upperSame W ctx) 0 := by
  let base := poolSlot ctx
  let lo := U256.signextend 2 (cw ctx 0xa4)
  let up := U256.signextend 2 (cw ctx 0xc4)
  let salt := cw ctx 0x104
  have entry (i : Nat) (outside : 64 ≤ i) (beforeHash : i + 32 ≤ 0x300) :
      (positionFeeEntryMemory ctx (tickFlagsMemory W ctx)).wordAt i =
        (mm35 W ctx).wordAt i := by
    unfold positionFeeEntryMemory
    dsimp only
    rw [positionMemory_wordAt _ ctx.caller lo up salt base i outside beforeHash,
      insideScratch_wordAt _ base up i outside, insideScratch_wordAt _ base lo i outside]
    unfold tickFlagsMemory
    dsimp only
    rw [flipMemoryIf_wordAt _ _ _ _ _ i outside, flipMemoryIf_wordAt _ _ _ _ _ i outside]
  exact ⟨(entry 0x280 (by decide) (by decide)).trans (mm35_w280 W ctx),
    (entry 0x2c0 (by decide) (by decide)).trans (mm35_w2c0 W ctx)⟩

/-- A fresh deployed call reaches the fee calculation with its position liquidity step performed.
The two successful branches either keep the existing position or update its packed liquidity
word. Both pass the original liquidity to the fee calculation. -/
theorem to_position_fees {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (initial : Sh W s [] Memory.empty G 0) :
    let d := U256.signextend 0xf (cw ctx 0xe4)
    let delta := U256.signextend 0xf d
    let entryWorld := if delta = 0 then W else tickFlagsWorld W ctx
    let entryMemory := if delta = 0 then mm27 ctx else tickFlagsMemory W ctx
    let headCharge := if delta = 0 then 4523 else tickFlagsCharge W ctx
    let base := poolSlot ctx
    let lo := U256.signextend 2 (cw ctx 0xa4)
    let up := U256.signextend 2 (cw ctx 0xc4)
    let salt := cw ctx 0x104
    let slot := positionSlot base ctx.caller lo up salt
    let old := sget entryWorld ctx slot
    let m := insideScratch (insideScratch entryMemory base lo) base up
    let written := if d = 0 then entryWorld else sstoreWorld entryWorld ctx.recipient slot
      (positionLiquidityStoreWord old (positionLiquiditySum old d))
    (delta ≠ 0 → TickFacts W ctx) →
    (U256.eqCheck (lowerSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xa4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0) →
    (U256.eqCheck (upperSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xc4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0) →
    (d = 0 → old.and mask128W ≠ 0) →
    (d ≠ 0 → positionLiquiditySum old d >>> (128 : Nat) = 0) →
    (if d = 0 then 22013 else 144367) ≤ G →
    (∀ t G', G ≤ G' → G' ≤ G + 114400 + (if d = 0 then 0 else 24100) →
      Sh written t (positionFeeStack old slot up d (poolId ctx) 0x280 0x164 0
        (insideWord entryWorld ctx.recipient base lo up 1) lo (insideWord entryWorld ctx.recipient base lo up 2))
        (positionLoadMemory (positionKeyMemory m ctx.caller lo up salt) (positionKey ctx.caller lo up salt) base)
        G' (headCharge + 2297 + insideBranchReserve (insideCurrentTick entryWorld ctx base) lo up
          + 2365 + (if d = 0 then 84 else 24387)) →
      Reach ⟨0x173e, ctx, t⟩ P) →
    Reach ⟨0, ctx, s⟩ P := by
  intro d delta entryWorld entryMemory headCharge base lo up salt slot old m written
    tickFacts lowerAligned upperAligned live fits budget k
  have sign : U256.signextend 0xf d = d := signextend_15_idem _
  have sameDelta : delta = d := sign
  have headBudget : (if delta = 0 then 19564 else 117615) ≤ G := by
    rw [sameDelta]
    by_cases zero : d = 0
    · simp only [ite_eq_left zero] at budget ⊢
      omega
    · simp only [ite_eq_right zero] at budget ⊢
      omega
  let cursor := headCharge + 2297 + insideBranchReserve (insideCurrentTick entryWorld ctx base) lo up
  have totalBudget : cursor + 2365 + (if d = 0 then 84 else 24387) ≤ G := by
    have branchBound := insideBranchReserve_le (insideCurrentTick entryWorld ctx base) lo up
    have headBound := tickFlagsCharge_le W ctx
    dsimp only [cursor, headCharge]
    rw [sameDelta]
    by_cases zero : d = 0
    · simp only [ite_eq_left zero] at budget ⊢
      omega
    · simp only [ite_eq_right zero] at budget ⊢
      omega
  have paid : m.size = 768 := by
    apply insideScratch_size (insideScratch_size ?_ _ _) _ _
    dsimp only [entryMemory]
    split
    · exact mm27_size ctx
    · exact (tickFlagsMemory_paid W ctx).1
  have wordAt (i : Nat) (outside : 64 ≤ i) (beforeFlags : i + 32 ≤ 0x280) :
      m.wordAt i = (mm27 ctx).wordAt i := by
    dsimp only [m, entryMemory]
    rw [insideScratch_wordAt _ _ _ i outside, insideScratch_wordAt _ _ _ i outside]
    split
    · rfl
    · exact tickFlagsMemory_wordAt W ctx i outside beforeFlags
  refine to_position R F initial tickFacts lowerAligned upperAligned headBudget fun t G1 low1 high1 ready => ?_
  have ready' : Sh entryWorld t [0x1c0, d, 0, 0x140, poolId ctx, 0x280, 0x164, 0, up,
      insideWord entryWorld ctx.recipient base lo up 1, lo, 0xa0,
      insideWord entryWorld ctx.recipient base lo up 2, 0x5a6bcfda] m G1 cursor := ready
  refine positionLoad_walk (owner := ctx.caller) (base := base) (salt := salt) R ready' paid
    ((wordAt 0x40 (by decide) (by decide)).trans (mm27_free ctx))
    ((wordAt 0x1c0 (by decide) (by decide)).trans (mm27_owner ctx))
    ((wordAt 0x260 (by decide) (by decide)).trans (mm27_salt ctx))
    ((wordAt 0x80 (by decide) (by decide)).trans (mm27_w80 ctx)) (by omega)
    fun _ G2 low2 high2 loaded => ?_
  refine positionUpdate_walk (slot := slot) R loaded sign live fits (by omega)
    fun t G3 low3 high3 fees => ?_
  exact k t G3 (low1.trans (low2.trans low3)) (by omega) fees

/-! ### The prefix of a removal, priced by what the walk knows

The head, the two tick updates, the bitmap tests and flips, the fee growth inside the range and
the position update, with the storage accesses the walk can price below their worst case:
both ticks' first words (`ticks_walk_priced`, `38400` less), each taken bitmap flip
(`tickFlags_walk_priced`, `2100` less each), the pool's first word re-read warm at `0x1681`
(`inside_to_first_branch_priced`, `2000` less; the head reads it at `0x3577`, `head_walk_mark`)
and the position's liquidity word (`positionLoad_walk_priced`, `positionUpdate_walk_priced`,
`21200` less). Every other stretch is the old walk's; the pool's first word's warmth is carried
across them (`Sh.warm`) and handed to the continuation, for the principal's own read of it
(`principal_nonzero_route_priced`). -/

/-- The charge through both nonzero-delta bitmap tests and any taken flips, with both ticks'
first-word writes priced warm and nonzero (`ticks_walk_priced`) and each taken flip's write warm
(`tickFlags_walk_priced`): `tickFlagsCharge` less `38400` and `2100` per taken flip. -/
def tickFlagsChargePriced (W : World) (ctx : CallContext) : Nat :=
  15292 + (if U256.eqCheck (lowerSame W ctx) 0 = 0 then 10 else 22332) +
    (if U256.eqCheck (upperSame W ctx) 0 = 0 then 29 else 22350)

theorem tickFlagsChargePriced_add (W : World) (ctx : CallContext) :
    tickFlagsChargePriced W ctx + 38400 +
        (if U256.eqCheck (lowerSame W ctx) 0 = 0 then 0 else 2100) +
        (if U256.eqCheck (upperSame W ctx) 0 = 0 then 0 else 2100) = tickFlagsCharge W ctx := by
  unfold tickFlagsChargePriced tickFlagsCharge
  split <;> split <;> omega

private theorem tickFlagsChargePriced_le (W : World) (ctx : CallContext) :
    tickFlagsChargePriced W ctx ≤ 59974 := by
  unfold tickFlagsChargePriced
  split <;> split <;> omega

/-- **`to_inside` for a nonzero delta, priced** (`tickFlagsChargePriced` in place of
`tickFlagsCharge`): from the frame's entry to the shared liquidity body, handing on the warmth of
the pool's first word. -/
theorem to_inside_priced {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (initial : Sh W s [] Memory.empty G 0)
    (T : TickFacts W ctx)
    (lowerAligned : U256.eqCheck (lowerSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xa4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0)
    (upperAligned : U256.eqCheck (upperSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xc4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0)
    (budget : 59974 ≤ G)
    (k : ∀ state G', G ≤ G' → G' ≤ G + 55800 →
      (tickFlagsMemory W ctx).size = 768 → (tickFlagsMemory W ctx).wordAt 0x80 = poolSlot ctx →
      Sh (tickFlagsWorld W ctx) state (tickFlagTail ctx) (tickFlagsMemory W ctx) G'
        (tickFlagsChargePriced W ctx) →
      (ctx.recipient, poolSlot ctx) ∈ state.accessedStorageKeys →
      Reach ⟨0x165a, ctx, state⟩ P) :
    Reach ⟨0, ctx, s⟩ P := by
  have bound := tickFlagsChargePriced_le W ctx
  refine head_walk_mark R F initial (by omega) fun state G1 headLower headUpper ready hot => ?_
  refine Sh.warm (pc' := 0x1c5e) (R := fun t => ∃ G2, G1 ≤ G2 ∧ G2 ≤ G1 + 9800 ∧
      Sh (worldTicks W ctx) t (0x1c85 :: U256.eqCheck (lowerSame W ctx) 0 :: tickFlagTail ctx)
        (mm35 W ctx) G2 15292) hot
    (fun kw => ticks_walk_priced R T ready (by omega) fun t G2 low high atFlags =>
      kw t ⟨G2, low, high, atFlags⟩) ?_
  rintro state ⟨G2, ticksLower, ticksUpper, atFlags⟩ hot
  refine Sh.warm (pc' := 0x165a) (R := fun t => ∃ G3, G2 ≤ G3 ∧ G3 ≤ G2 + 44000 ∧
      Sh (tickFlagsWorld W ctx) t (tickFlagTail ctx) (tickFlagsMemory W ctx) G3
        (tickFlagsChargePriced W ctx)) hot
    (fun kw => tickFlags_walk_priced R atFlags lowerAligned upperAligned (by omega)
      fun t G3 low high inside => kw t ⟨G3, low, high, inside⟩) ?_
  rintro state ⟨G3, flagsLower, flagsUpper, inside⟩ hot
  have paid := tickFlagsMemory_paid W ctx
  exact k state G3 (by omega) (by omega) paid.1 paid.2 inside hot

/-- **`to_position` for a nonzero delta, priced**: `to_inside_priced`, then the fee growth inside
the range, with the pool's first word re-read warm at `0x1681` (`297` in place of `2297`). -/
theorem to_position_priced {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (initial : Sh W s [] Memory.empty G 0)
    (T : TickFacts W ctx)
    (lowerAligned : U256.eqCheck (lowerSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xa4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0)
    (upperAligned : U256.eqCheck (upperSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xc4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0)
    (budget : 73015 ≤ G) :
    let base := poolSlot ctx
    let lo := U256.signextend 2 (cw ctx 0xa4)
    let up := U256.signextend 2 (cw ctx 0xc4)
    let W1 := tickFlagsWorld W ctx
    (∀ state G', G ≤ G' → G' ≤ G + 67800 →
      Sh W1 state [0x1c0, U256.signextend 0xf (cw ctx 0xe4), 0, 0x140, poolId ctx,
        0x280, 0x164, 0, up, insideWord W1 ctx.recipient base lo up 1,
        lo, 0xa0, insideWord W1 ctx.recipient base lo up 2, 0x5a6bcfda]
        (insideScratch (insideScratch (tickFlagsMemory W ctx) base lo) base up) G'
        (tickFlagsChargePriced W ctx + 297 + insideBranchReserve (insideCurrentTick W1 ctx base) lo up) →
      (ctx.recipient, base) ∈ state.accessedStorageKeys →
      Reach ⟨0x16aa, ctx, state⟩ P) →
    Reach ⟨0, ctx, s⟩ P := by
  intro base lo up W1 k
  have charges := tickFlagsChargePriced_le W ctx
  have branchReserve := insideBranchReserve_le (insideCurrentTick W1 ctx base) lo up
  refine to_inside_priced R F initial T lowerAligned upperAligned (by omega)
    fun state G1 headLower headUpper paid baseWord ready hot => ?_
  change Sh W1 state (tickFlagTail ctx) (tickFlagsMemory W ctx) G1 (tickFlagsChargePriced W ctx)
    at ready
  refine inside_to_first_branch_priced R.code R.fork (base := base) ready paid baseWord hot (by omega)
    fun state G2 firstLower firstUpper atBranch hot => ?_
  let m := insideScratch (insideScratch (tickFlagsMemory W ctx) base lo) base up
  have branchPaid : m.size = 768 := insideScratch_size (insideScratch_size paid base lo) base up
  have branchBase : m.wordAt 0x80 = base :=
    (insideScratch_wordAt _ _ _ 0x80 (by decide)).trans
      ((insideScratch_wordAt _ _ _ 0x80 (by decide)).trans baseWord)
  have branchReads := insideBranchReads_le (insideCurrentTick W1 ctx base) lo up
  have branchGas : tickFlagsChargePriced W ctx + 297 +
      insideBranchReserve (insideCurrentTick W1 ctx base) lo up ≤ G2 := by
    omega
  refine Sh.warm (pc' := 0x16aa) (R := fun t => ∃ G3, G2 ≤ G3 ∧
      G3 ≤ G2 + 2000 * insideBranchReads (insideCurrentTick W1 ctx base) lo up ∧
      Sh W1 t [0x1c0, U256.signextend 0xf (cw ctx 0xe4), 0, 0x140, poolId ctx,
        0x280, 0x164, 0, up, insideWord W1 ctx.recipient base lo up 1,
        lo, 0xa0, insideWord W1 ctx.recipient base lo up 2, 0x5a6bcfda] m G3
        (tickFlagsChargePriced W ctx + 297 + insideBranchReserve (insideCurrentTick W1 ctx base) lo up))
    hot (fun kw => inside_branch_to_position R.code R.fork (base := base) (lo := lo) (up := up)
      atBranch branchPaid branchBase branchGas fun t G3 low high atPosition =>
        kw t ⟨G3, low, high, atPosition⟩) ?_
  rintro state ⟨G3, branchLower, branchUpper, atPosition⟩ hot
  exact k state G3 (headLower.trans (firstLower.trans branchLower)) (by omega) atPosition hot

/-- **`to_position_fees` for a removal, priced**: from the frame's entry to the fee computation,
`tickFlagsChargePriced + 297 + insideBranchReserve + 2365 + 3187` (at most `78567`) in place of
`tickFlagsCharge + 2297 + insideBranchReserve + 2365 + 24387` (at most `144367`), handing on the
warmth of the pool's first word. The position word's nonzero-ness, which prices its write,
follows from the removal's own facts: the delta is negative (`TickFacts.deltaNegative`) and the
new liquidity fits (`word_ne_zero_of_neg_fits`). -/
theorem to_position_fees_priced {s : Frame.State} {G : Nat} (R : Req ctx) (F : Facts W ctx)
    (initial : Sh W s [] Memory.empty G 0) :
    let d := U256.signextend 0xf (cw ctx 0xe4)
    let W1 := tickFlagsWorld W ctx
    let base := poolSlot ctx
    let lo := U256.signextend 2 (cw ctx 0xa4)
    let up := U256.signextend 2 (cw ctx 0xc4)
    let salt := cw ctx 0x104
    let slot := positionSlot base ctx.caller lo up salt
    let old := sget W1 ctx slot
    let m := insideScratch (insideScratch (tickFlagsMemory W ctx) base lo) base up
    d ≠ 0 →
    TickFacts W ctx →
    (U256.eqCheck (lowerSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xa4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0) →
    (U256.eqCheck (upperSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (tickFlagTick ctx 0xc4)).smod (U256.signextend 2 (tickFlagSpacing ctx)) = 0) →
    positionLiquiditySum old d >>> (128 : Nat) = 0 →
    78567 ≤ G →
    (∀ t G', G ≤ G' → G' ≤ G + 67800 + 4900 →
      Sh (sstoreWorld W1 ctx.recipient slot (positionLiquidityStoreWord old (positionLiquiditySum old d)))
        t (positionFeeStack old slot up d (poolId ctx) 0x280 0x164 0
        (insideWord W1 ctx.recipient base lo up 1) lo (insideWord W1 ctx.recipient base lo up 2))
        (positionLoadMemory (positionKeyMemory m ctx.caller lo up salt) (positionKey ctx.caller lo up salt) base)
        G' (tickFlagsChargePriced W ctx + 297 + insideBranchReserve (insideCurrentTick W1 ctx base) lo up
          + 2365 + 3187) →
      (ctx.recipient, base) ∈ t.accessedStorageKeys →
      Reach ⟨0x173e, ctx, t⟩ P) →
    Reach ⟨0, ctx, s⟩ P := by
  intro d W1 base lo up salt slot old m nonzero tickFacts lowerAligned upperAligned fits budget k
  have sign : U256.signextend 0xf d = d := signextend_15_idem _
  have sameDelta : U256.signextend 0xf d = d := sign
  have neg : U256.eqCheck (U256.sltCheck d 0) 0 = 0 := by
    have h := tickFacts.deltaNegative
    change U256.eqCheck (U256.sltCheck (U256.signextend 0xf d) 0x0) 0 = 0x0 at h
    rw [sameDelta] at h
    exact h
  have held : old ≠ 0 := word_ne_zero_of_neg_fits neg fits
  have headBound := tickFlagsChargePriced_le W ctx
  let cursor := tickFlagsChargePriced W ctx + 297 +
    insideBranchReserve (insideCurrentTick W1 ctx base) lo up
  have branchBound := insideBranchReserve_le (insideCurrentTick W1 ctx base) lo up
  have totalBudget : cursor + 2365 + 3187 ≤ G := by
    dsimp only [cursor]
    omega
  have paid : m.size = 768 :=
    insideScratch_size (insideScratch_size (tickFlagsMemory_paid W ctx).1 _ _) _ _
  have wordAt (i : Nat) (outside : 64 ≤ i) (beforeFlags : i + 32 ≤ 0x280) :
      m.wordAt i = (mm27 ctx).wordAt i := by
    dsimp only [m]
    rw [insideScratch_wordAt _ _ _ i outside, insideScratch_wordAt _ _ _ i outside]
    exact tickFlagsMemory_wordAt W ctx i outside beforeFlags
  refine to_position_priced R F initial tickFacts lowerAligned upperAligned (by omega)
    fun t G1 low1 high1 ready hot => ?_
  have ready' : Sh W1 t [0x1c0, d, 0, 0x140, poolId ctx, 0x280, 0x164, 0, up,
      insideWord W1 ctx.recipient base lo up 1, lo, 0xa0,
      insideWord W1 ctx.recipient base lo up 2, 0x5a6bcfda] m G1 cursor := ready
  refine Sh.warm (pc' := 0x173e) (R := fun t => ∃ G3, G1 ≤ G3 ∧ G3 ≤ G1 + 4900 ∧
      Sh (sstoreWorld W1 ctx.recipient slot (positionLiquidityStoreWord old (positionLiquiditySum old d)))
        t (positionFeeStack old slot up d (poolId ctx) 0x280 0x164 0
        (insideWord W1 ctx.recipient base lo up 1) lo (insideWord W1 ctx.recipient base lo up 2))
        (positionLoadMemory (positionKeyMemory m ctx.caller lo up salt) (positionKey ctx.caller lo up salt) base)
        G3 (cursor + 2365 + 3187)) hot ?_ ?_
  · intro P' kw
    refine positionLoad_walk_priced (owner := ctx.caller) (base := base) (salt := salt) R ready' paid
      ((wordAt 0x40 (by decide) (by decide)).trans (mm27_free ctx))
      ((wordAt 0x1c0 (by decide) (by decide)).trans (mm27_owner ctx))
      ((wordAt 0x260 (by decide) (by decide)).trans (mm27_salt ctx))
      ((wordAt 0x80 (by decide) (by decide)).trans (mm27_w80 ctx)) (by omega)
      fun _ G2 low2 high2 loaded hot' => ?_
    refine positionUpdate_walk_priced (slot := slot) R loaded hot' sign nonzero held fits (by omega)
      fun t G3 low3 high3 fees => ?_
    exact kw t ⟨G3, low2.trans low3, by omega, fees⟩
  rintro t ⟨G3, low, high, fees⟩ hot
  exact k t G3 (low1.trans low) (by omega) fees hot

end Blanc.Lift.UniswapV4.PoolManager.GasModify
