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

end Blanc.Lift.UniswapV4.PoolManager.GasModify
