import Blanc.Lift.CallKeepRun
import Blanc.Lift.UniswapV4.PositionManager.GasCallbackNotify
import Blanc.Lift.UniswapV4.PoolManager.GasUnlock
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityFinish
import Jaune.WordFacts
import Blanc.Lift.WordBits
import Jaune.WordBits
import Jaune.KeccakSpec
import Jaune.FrameRun.Warmth
import Jaune.FrameRun.Memory

/-! The deployed packed-difference and TAKE_PAIR continuations for both subscriber branches. -/

namespace Blanc.Lift.UniswapV4.PositionManager.GasCallback

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie lockKey managerWord)

private def laneMask : U256 := 0xffffffffffffffffffffffffffffffff

/-- Minimum input `m` such that `n ≤ except64th m`. -/
def inv64 (n : Nat) : Nat := n + n / 63 + 1

theorem le_except64th_inv64 (n : Nat) : n ≤ except64th (inv64 n) := by
  unfold except64th inv64
  omega

/-- Caller gas needed at `0x39bb` for a single `TAKE_PAIR` arm to run `PoolManager.take`
and forward at least `g` gas to the nested ETH or ERC-20 transfer. -/
def takePairArmGas (g : Nat) : Nat :=
  390 + inv64 (max 39629 (37901 + inv64 g))

/-- Caller gas needed at `0x413e` for the second `TAKE_PAIR` delta lookup and transfer arm. -/
def takePairSecondGas (g1 : Nat) : Nat :=
  3928 + takePairArmGas g1

/-- Caller gas needed at `0x412c` for both `TAKE_PAIR` lookups, transfers, and loop exit. -/
def takePairBodyGas (g0 g1 : Nat) : Nat :=
  max (3943 + takePairArmGas g0) (40123 + g0 + takePairSecondGas g1)

/-- **One `TAKE_PAIR` arm's caller gas by currency** (`ether`: the currency is address zero):
`takePairArmGas` with the manager's `take` priced for an ERC-20 (`9995` to its end, `3979` of its
own before the transfer) when the currency is a token. -/
def takePairArmGasFor (ether : Bool) (g : Nat) : Nat :=
  390 + inv64 (max (if ether then 39629 else 9995) ((if ether then 37901 else 3979) + inv64 g))

/-- **One `TAKE_PAIR` arm's caller gas by currency and tariff**: `takePairArmGasFor`, with the
`36600` an ether `take` reserves for its send lowered to the send's tariff `tariff`, and the call
given at least `10206`, so that the `64`th the call keeps back covers the `162` steps after it
returns (the `take`'s own return gas is not bounded below). -/
def takePairArmGasAt (ether : Bool) (tariff g : Nat) : Nat :=
  390 + inv64 (max (max 10206 (if ether then 39629 - (36600 - tariff) else 9995))
    ((if ether then 37901 - (36600 - tariff) else 3979) + inv64 g))

/-- What the manager's `take` itself spends beyond its transfer's gas, by currency and tariff:
`35628` for ether at the worst tariff, lowered with the tariff; `4073` for a token. -/
def takeSpendAt (ether : Bool) (tariff : Nat) : Nat :=
  if ether then 1240 + 34388 - (36600 - tariff) else 4073

/-- **The second `TAKE_PAIR` arm's caller gas**: `takePairArmGasAt`, and at least `36871`, so that
the `64`th its call keeps back covers its `162` steps and the `408` to return after it. -/
def takePairSecondArmGasAt (ether : Bool) (tariff g : Nat) : Nat :=
  max (takePairArmGasAt ether tariff g) 36871

theorem takePairArmGasAt_le_second (ether : Bool) (tariff g : Nat) :
    takePairArmGasAt ether tariff g ≤ takePairSecondArmGasAt ether tariff g := le_max_left _ _

theorem le_takePairSecondArmGasAt (ether : Bool) (tariff g : Nat) :
    36871 ≤ takePairSecondArmGasAt ether tariff g := le_max_right _ _

/-- **Both `TAKE_PAIR` arms' caller gas at `0x412c`, by currency and tariff**: `takePairBodyGas`
with each arm priced by `takePairArmGasAt` and the first arm's spend (`390` steps and its take,
`takeSpendAt`, then `162` to resume) in place of the worst `36180`, and the second arm given at
least `36871`, so that the `64`th its call keeps back covers its `162` steps and the `408` to return
after it. -/
def takePairBodyGasAt (ether0 : Bool) (tariff0 : Nat) (ether1 : Bool) (tariff1 g0 g1 : Nat) : Nat :=
  max (3943 + takePairArmGasAt ether0 tariff0 g0)
    (3943 + 162 + 390 + takeSpendAt ether0 tariff0 + g0 +
      (3928 + takePairSecondArmGasAt ether1 tariff1 g1))

theorem takePairArmGasAt_worst (g : Nat) :
    takePairArmGasAt true 36600 g = takePairArmGasFor true g := by
  unfold takePairArmGasAt takePairArmGasFor
  simp only [↓reduceIte]
  congr 2

theorem takePairArmGasFor_le (ether : Bool) (g : Nat) : takePairArmGasFor ether g ≤ takePairArmGas g := by
  unfold takePairArmGasFor takePairArmGas inv64
  cases ether <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem takePairArmGasAt_le (ether : Bool) (tariff g : Nat) :
    takePairArmGasAt ether tariff g ≤ takePairArmGas g := by
  unfold takePairArmGasAt takePairArmGas inv64
  cases ether <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem takeSpendAt_le (ether : Bool) (tariff : Nat) : takeSpendAt ether tariff ≤ 35628 := by
  unfold takeSpendAt
  cases ether <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega

theorem takePairBodyGasAt_le (ether0 : Bool) (tariff0 : Nat) (ether1 : Bool) (tariff1 g0 g1 : Nat) :
    takePairBodyGasAt ether0 tariff0 ether1 tariff1 g0 g1 ≤ takePairBodyGas g0 g1 := by
  have a0 := takePairArmGasAt_le ether0 tariff0 g0
  have a1 := takePairArmGasAt_le ether1 tariff1 g1
  have sp := takeSpendAt_le ether0 tariff0
  have big : 36871 ≤ takePairArmGas g1 := by
    unfold takePairArmGas inv64
    omega
  have s1 : takePairSecondArmGasAt ether1 tariff1 g1 ≤ takePairArmGas g1 := max_le a1 big
  unfold takePairBodyGasAt takePairBodyGas takePairSecondGas
  omega

/-- The bytecode's cast returns the low 128 bits after checking their signed
interpretation is nonnegative. -/
private theorem packedNonnegativeCast {ctx : CallContext} {s : Frame.State} {W : World}
    {x ret : U256} {S : List U256} {m : Memory} {G c spent : Nat}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code) (push0 : ctx.block.rules.opcodes.push0 = true)
    (h : Sh W s (x :: ret :: S) m G c)
    (nonnegative : U256.sltCheck (U256.signextend 0xf x) 0 = 0)
    (jumpOK : jumpdestOk code ret.toNat = true)
    (gas : c + 47 ≤ G) (room : S.length + 4 < 1024) (cost : c + 47 = spent)
    (k : ∀ s', Sh W s' (U256.and laneMask x :: S) m G spent → Reach ⟨ret.toNat, ctx, s'⟩ P) :
    Reach ⟨0x593a, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x593a) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ h1 => ?_
  refine h1.push0 hc (pc := 0x593b) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 3) (by omega) fun _ h3 => ?_
  refine h3.dup hc (pc := 0x593c) 1 (v := x) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 6) (by omega) fun _ h6 => ?_
  refine h6.push hc (pc := 0x593d) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xf (c + 9) rfl (by omega) fun _ h9 => ?_
  refine h9.binLow hc (pc := 0x593f) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.signextend 0xf x) rfl (c + 14) (by omega) fun _ h14 => ?_
  refine h14.bin hc (pc := 0x5940) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0 nonnegative (c + 17) (by omega) fun _ h17 => ?_
  refine h17.push hc (pc := 0x5941) [0x50, 0x88] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x5088 (c + 20) rfl (by omega) fun _ h20 => ?_
  refine h20.jumpi_fall hc (pc := 0x5944) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 30) (by omega) fun _ h30 => ?_
  refine h30.push hc (pc := 0x5945)
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]
    (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    laneMask (c + 33) rfl (by omega) fun _ h33 => ?_
  refine h33.bin hc (pc := 0x5956) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.and laneMask x) rfl (c + 36) (by omega) fun _ h36 => ?_
  refine h36.swap hc (pc := 0x5957) 0 (S' := ret :: U256.and laneMask x :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 39) (by omega) fun _ h39 => ?_
  exact h39.jump hc (pc := 0x5958) (jumpAt_trie (by decide +kernel)) jumpOK
    (by omega) ret.toNat spent rfl (by omega) k

private theorem packedCheckUpper {ctx : CallContext} {s : Frame.State} {W : World}
    {packed m0 m1 : U256} {S : List U256} {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (push0 : ctx.block.rules.opcodes.push0 = true)
    (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (packed :: m0 :: m1 :: 0x2b5 :: 0x2b5 :: 0x379e :: S) m G c)
    (upperOK : U256.sltCheck (U256.signextend 0xf (U256.arithmeticShiftRight packed 128)) 0 = 0)
    (min0OK : U256.ltCheck (U256.and (U256.and laneMask (U256.arithmeticShiftRight packed 128))
      laneMask) (U256.and m0 laneMask) = 0)
    (gas : c + 142 ≤ G) (room : S.length + 14 < 1024)
    (k : ∀ s', Sh W s' (U256.and m0 laneMask :: packed :: m1 :: 0x2b5 ::
      U256.arithmeticShiftRight packed 128 ::
      0x2b5 :: 0x379e :: S) m G (c + 142) → Reach ⟨0x511d, ctx, s'⟩ P) :
    Reach ⟨0x435d, ctx, s⟩ P := by
  let upper := U256.arithmeticShiftRight packed 128
  refine h.jumpdest hc (pc := 0x435d) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x435e) [0x50, 0xed] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x50ed (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.jump hc (pc := 0x4361) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x50ed (c + 12) rfl (by omega) fun _ h12 => ?_
  refine h12.jumpdest hc (pc := 0x50ed) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 13) (by omega) fun _ h13 => ?_
  refine h13.swap hc (pc := 0x50ee) 2 (S' := 0x2b5 :: m0 :: m1 :: packed :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 16) (by omega) fun _ h16 => ?_
  refine h16.swap hc (pc := 0x50ef) 1 (S' := m1 :: m0 :: 0x2b5 :: packed :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 19) (by omega) fun _ h19 => ?_
  refine h19.swap hc (pc := 0x50f0) 0 (S' := m0 :: m1 :: 0x2b5 :: packed :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.swap hc (pc := 0x50f1) 2 (S' := packed :: m1 :: 0x2b5 :: m0 :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 25) (by omega) fun _ h25 => ?_
  refine h25.push hc (pc := 0x50f2) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    laneMask (c + 28) rfl (by omega) fun _ h28 => ?_
  refine h28.dup hc (pc := 0x5103) 1 (v := packed) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 31) (by omega) fun _ h31 => ?_
  refine h31.push hc (pc := 0x5104) [0x80] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x80 (c + 34) rfl (by omega) fun _ h34 => ?_
  refine h34.sar hc (pc := 0x5106) (nextAt_trie (by decide +kernel)) shifts
    (by omega) (by simp only [List.length_cons]; omega)
    upper rfl (c + 37) (by omega) fun _ h37 => ?_
  refine h37.swap hc (pc := 0x5107) 4 (S' := m0 :: laneMask :: packed :: m1 :: 0x2b5 :: upper :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 40) (by omega) fun _ h40 => ?_
  refine h40.dup hc (pc := 0x5108) 1 (v := laneMask) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 43) (by omega) fun _ h43 => ?_
  refine h43.push hc (pc := 0x5109) [0x51, 0x11] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x5111 (c + 46) rfl (by omega) fun _ h46 => ?_
  refine h46.dup hc (pc := 0x510c) 7 (v := upper) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 49) (by omega) fun _ h49 => ?_
  refine h49.push hc (pc := 0x510d) [0x59, 0x3a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x593a (c + 52) rfl (by omega) fun _ h52 => ?_
  refine h52.jump hc (pc := 0x5110) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x593a (c + 60) rfl (by omega) fun _ h60 => ?_
  refine packedNonnegativeCast (ret := 0x5111) (spent := c + 107) hc push0 h60 upperOK
    (by decide +kernel) (by omega) (by simp only [List.length_cons]; omega) (by omega) fun _ h107 => ?_
  refine h107.jumpdest hc (pc := 0x5111) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 108) (by omega) fun _ h108 => ?_
  refine h108.swap hc (pc := 0x5112) 1 (S' := m0 :: laneMask :: (U256.and laneMask upper) :: laneMask :: packed :: m1 :: 0x2b5 :: upper :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 111) (by omega) fun _ h111 => ?_
  refine h111.bin hc (pc := 0x5113) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.and m0 laneMask) rfl (c + 114) (by omega) fun _ h114 => ?_
  refine h114.swap hc (pc := 0x5114) 1 (S' := laneMask :: (U256.and laneMask upper) :: U256.and m0 laneMask :: packed :: m1 :: 0x2b5 :: upper :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 117) (by omega) fun _ h117 => ?_
  refine h117.dup hc (pc := 0x5115) 2 (v := U256.and m0 laneMask) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 120) (by omega) fun _ h120 => ?_
  refine h120.swap hc (pc := 0x5116) 1 (S' := (U256.and laneMask upper) :: laneMask :: U256.and m0 laneMask :: U256.and m0 laneMask :: packed :: m1 :: 0x2b5 :: upper :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 123) (by omega) fun _ h123 => ?_
  refine h123.bin hc (pc := 0x5117) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.and (U256.and laneMask upper) laneMask) rfl (c + 126) (by omega) fun _ h126 => ?_
  refine h126.bin hc (pc := 0x5118) (op := .lt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0 min0OK (c + 129) (by omega) fun _ h129 => ?_
  refine h129.push hc (pc := 0x5119) [0x51, 0x99] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x5199 (c + 132) rfl (by omega) fun _ h132 => ?_
  refine h132.jumpi_fall hc (pc := 0x511c) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 142) (by omega) fun _ h142 => ?_
  exact k _ h142

/-- **The two lanes of a packed difference meet the minima** as the deployed slippage check reads
them: each lane, masked to 128 bits, is not below its minimum masked likewise (`LT` gives `0`).
Minima of zero are met by every difference (`lanesMeet_zero`). -/
def LanesMeet (packed m0 m1 : U256) : Prop :=
  U256.ltCheck (U256.and (U256.and laneMask (U256.arithmeticShiftRight packed 128)) laneMask)
      (U256.and m0 laneMask) = 0 ∧
    U256.ltCheck (U256.and (U256.and laneMask (U256.signextend 0xf packed)) laneMask)
      (U256.and m1 laneMask) = 0

theorem lanesMeet_zero (packed : U256) : LanesMeet packed 0 0 := by
  have zero : U256.and (0 : U256) laneMask = 0 := by decide +kernel
  unfold LanesMeet
  rw [zero]
  exact ⟨U256.ltCheck_eq_zero_of_toNat_le (Nat.zero_le _),
    U256.ltCheck_eq_zero_of_toNat_le (Nat.zero_le _)⟩

/-- The two lanes meet the minima when each minimum's low 128 bits are at most its lane's. -/
theorem lanesMeet_of_le {packed m0 m1 : U256}
    (upper : m0.toNat % 2 ^ 128 ≤ (U256.arithmeticShiftRight packed 128).toNat % 2 ^ 128)
    (lower : m1.toNat % 2 ^ 128 ≤ (U256.signextend 0xf packed).toNat % 2 ^ 128) :
    LanesMeet packed m0 m1 := by
  have width : laneMask.toNat = 2 ^ 128 - 1 := by decide
  have right (x : U256) : (U256.and x laneMask).toNat = x.toNat % 2 ^ 128 := by
    rw [U256.toNat_and, width, Nat.and_two_pow_sub_one_eq_mod]
  have left (x : U256) : (U256.and laneMask x).toNat = x.toNat % 2 ^ 128 := by
    rw [U256.toNat_and, width, Nat.land_comm, Nat.and_two_pow_sub_one_eq_mod]
  refine ⟨U256.ltCheck_eq_zero_of_toNat_le ?_, U256.ltCheck_eq_zero_of_toNat_le ?_⟩
  · rw [right, right, left, Nat.mod_mod]
    exact upper
  · rw [right, right, left, Nat.mod_mod]
    exact lower

/-- With both signed cast checks passing and both lanes meeting the minima `m0`, `m1`
(`LanesMeet`), the packed difference reaches the next action at `0x379e` in 298 caller gas. -/
theorem packed_minima {ctx : CallContext} {s : Frame.State} {W : World}
    {packed m0 m1 : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (push0 : ctx.block.rules.opcodes.push0 = true)
    (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (packed :: m0 :: m1 :: 0x2b5 :: 0x2b5 :: 0x379e :: S) m G c)
    (upperOK : U256.sltCheck (U256.signextend 0xf (U256.arithmeticShiftRight packed 128)) 0 = 0)
    (lowerOK : U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0)
    (minima : LanesMeet packed m0 m1)
    (gas : c + 298 ≤ G) (room : S.length + 14 < 1024) :
    Reach ⟨0x435d, ctx, s⟩ fun r => r.pc = 0x379e ∧ r.context = ctx ∧ Sh W r.state S m G (c + 298) := by
  let upper := U256.arithmeticShiftRight packed 128
  let lower := U256.signextend 0xf packed
  refine packedCheckUpper hc push0 shifts h upperOK minima.1 (by omega) room fun _ h142 => ?_
  refine h142.pop hc (pc := 0x511d) (nextAt_trie (by decide +kernel))
    (by omega) (c + 144) (by omega) fun _ h144 => ?_
  refine h144.push hc (pc := 0x511e) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    laneMask (c + 147) rfl (by omega) fun _ h147 => ?_
  refine h147.swap hc (pc := 0x512f) 2 (S' := 0x2b5 :: packed :: m1 :: laneMask :: upper :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 150) (by omega) fun _ h150 => ?_
  refine h150.swap hc (pc := 0x5130) 3 (S' := upper :: packed :: m1 :: laneMask :: 0x2b5 :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 153) (by omega) fun _ h153 => ?_
  refine h153.pop hc (pc := 0x5131) (nextAt_trie (by decide +kernel))
    (by omega) (c + 155) (by omega) fun _ h155 => ?_
  refine h155.push hc (pc := 0x5132) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xf (c + 158) rfl (by omega) fun _ h158 => ?_
  refine h158.binLow hc (pc := 0x5134) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    lower rfl (c + 163) (by omega) fun _ h163 => ?_
  refine h163.swap hc (pc := 0x5135) 0 (S' := m1 :: lower :: laneMask :: 0x2b5 :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 166) (by omega) fun _ h166 => ?_
  refine h166.dup hc (pc := 0x5136) 2 (v := laneMask) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 169) (by omega) fun _ h169 => ?_
  refine h169.push hc (pc := 0x5137) [0x51, 0x3f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x513f (c + 172) rfl (by omega) fun _ h172 => ?_
  refine h172.dup hc (pc := 0x513a) 3 (v := lower) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 175) (by omega) fun _ h175 => ?_
  refine h175.push hc (pc := 0x513b) [0x59, 0x3a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x593a (c + 178) rfl (by omega) fun _ h178 => ?_
  refine h178.jump hc (pc := 0x513e) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x593a (c + 186) rfl (by omega) fun _ h186 => ?_
  refine packedNonnegativeCast (ret := 0x513f) (spent := c + 233) hc push0 h186 lowerOK
    (by decide +kernel) (by omega) (by simp only [List.length_cons]; omega) (by omega) fun _ h233 => ?_
  refine h233.jumpdest hc (pc := 0x513f) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 234) (by omega) fun _ h234 => ?_
  refine h234.swap hc (pc := 0x5140) 1 (S' := m1 :: laneMask :: (U256.and laneMask lower) :: lower :: laneMask :: 0x2b5 :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 237) (by omega) fun _ h237 => ?_
  refine h237.bin hc (pc := 0x5141) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.and m1 laneMask) rfl (c + 240) (by omega) fun _ h240 => ?_
  refine h240.swap hc (pc := 0x5142) 2 (S' := laneMask :: (U256.and laneMask lower) :: lower :: U256.and m1 laneMask :: 0x2b5 :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 243) (by omega) fun _ h243 => ?_
  refine h243.dup hc (pc := 0x5143) 3 (v := U256.and m1 laneMask) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 246) (by omega) fun _ h246 => ?_
  refine h246.swap hc (pc := 0x5144) 1 (S' := (U256.and laneMask lower) :: laneMask :: U256.and m1 laneMask :: lower ::
      U256.and m1 laneMask :: 0x2b5 :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 249) (by omega) fun _ h249 => ?_
  refine h249.bin hc (pc := 0x5145) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.and (U256.and laneMask lower) laneMask) rfl (c + 252) (by omega) fun _ h252 => ?_
  refine h252.bin hc (pc := 0x5146) (op := .lt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0 minima.2 (c + 255) (by omega) fun _ h255 => ?_
  refine h255.push hc (pc := 0x5147) [0x51, 0x4e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x514e (c + 258) rfl (by omega) fun _ h258 => ?_
  refine h258.jumpi_fall hc (pc := 0x514a) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 268) (by omega) fun _ h268 => ?_
  refine h268.pop hc (pc := 0x514b) (nextAt_trie (by decide +kernel))
    (by omega) (c + 270) (by omega) fun _ h270 => ?_
  refine h270.pop hc (pc := 0x514c) (nextAt_trie (by decide +kernel))
    (by omega) (c + 272) (by omega) fun _ h272 => ?_
  refine h272.jump hc (pc := 0x514d) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x2b5 (c + 280) rfl (by omega) fun _ h280 => ?_
  refine h280.jumpdest hc (pc := 0x2b5) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 281) (by omega) fun _ h281 => ?_
  refine h281.jump hc (pc := 0x2b6) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x2b5 (c + 289) rfl (by omega) fun _ h289 => ?_
  refine h289.jumpdest hc (pc := 0x2b5) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 290) (by omega) fun _ h290 => ?_
  refine h290.jump hc (pc := 0x2b6) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x379e (c + 298) rfl (by omega) fun _ h298 => ?_
  exact Reach.here ⟨rfl, rfl, h298⟩

/-- With both signed cast checks passing and zero minimum amounts, the packed
difference reaches the next action at `0x379e` in 298 caller gas. -/
theorem packed_zeroMinima {ctx : CallContext} {s : Frame.State} {W : World}
    {packed : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (push0 : ctx.block.rules.opcodes.push0 = true)
    (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (packed :: 0 :: 0 :: 0x2b5 :: 0x2b5 :: 0x379e :: S) m G c)
    (upperOK : U256.sltCheck (U256.signextend 0xf (U256.arithmeticShiftRight packed 128)) 0 = 0)
    (lowerOK : U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0)
    (gas : c + 298 ≤ G) (room : S.length + 14 < 1024) :
    Reach ⟨0x435d, ctx, s⟩ fun r => r.pc = 0x379e ∧ r.context = ctx ∧ Sh W r.state S m G (c + 298) :=
  packed_minima hc push0 shifts h upperOK lowerOK (lanesMeet_zero packed) gas room

/-- A successful subscriber reply runs the same packed subtraction and
zero-minimum checks, reaching the next action with 559 caller gas spent
since subscriber resumption. -/
theorem subscriberChild_toNextAction {ctx : CallContext} {s resumed : Frame.State}
    {before after : World} {callee first second packed m0 m1 : U256} {S : List U256}
    {input output : Bytes} {available charge childGas : Nat}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (returned : resumeCaller ctx.block.rules
      (subscriberChild ctx before s callee
        (0x2b5 :: 0x4a73 :: second :: first :: 0x435d :: m0 :: m1 :: 0x2b5 :: 0x2b5 :: 0x379e :: S)
        input available charge)
      ⟨.call 0 0, false⟩ (.ok (.success output childGas meter after sub trail)) = .ok resumed)
    (upperFits : let diff := U256.arithmeticShiftRight first 128 - U256.arithmeticShiftRight second 128
      U256.signextend 0xf diff = diff)
    (lowerFits : let diff := U256.signextend 0xf first - U256.signextend 0xf second
      U256.signextend 0xf diff = diff)
    (packed_eq : packed = U256.or
      ((U256.arithmeticShiftRight first 128 - U256.arithmeticShiftRight second 128) <<< (128 : Nat))
      (U256.and laneMask (U256.signextend 0xf first - U256.signextend 0xf second)))
    (upperOK : U256.sltCheck (U256.signextend 0xf (U256.arithmeticShiftRight packed 128)) 0 = 0)
    (lowerOK : U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0)
    (minima : LanesMeet packed m0 m1)
    (gas : let saved := (subscriberChild ctx before s callee
      (0x2b5 :: 0x4a73 :: second :: first :: 0x435d :: m0 :: m1 :: 0x2b5 :: 0x2b5 :: 0x379e :: S)
      input available charge).checkpoint
      559 ≤ saved.gasLeft + childGas)
    (room : S.length + 14 < 1024) :
    let saved := (subscriberChild ctx before s callee
      (0x2b5 :: 0x4a73 :: second :: first :: 0x435d :: m0 :: m1 :: 0x2b5 :: 0x2b5 :: 0x379e :: S)
      input available charge).checkpoint
    Reach ⟨0x3362, ctx, resumed⟩ fun r => r.pc = 0x379e ∧ r.context = ctx ∧
      Sh after r.state S saved.memory (saved.gasLeft + childGas) 559 := by
  dsimp only
  have opcodes := forks_opcodes _ fork
  have returnRoom :
      (second :: first :: 0x435d :: m0 :: m1 :: 0x2b5 :: 0x2b5 :: 0x379e :: S).length + 6 < 1024 := by
    simp only [List.length_cons]
    omega
  refine (subscriberChild_afterSuccess hc fork returned
    (Nat.le_trans (by decide : 47 ≤ 559) gas) returnRoom).trans ?_
  rintro ⟨pc0, ctx0, state⟩ ⟨atSubtract, sameCtx, ready⟩
  change pc0 = 0x4a73 at atSubtract
  change ctx0 = ctx at sameCtx
  subst pc0
  subst ctx0
  refine (modifyReply_subtractPacked hc opcodes.2 ready upperFits lowerFits
    (Nat.le_trans (by decide : 47 + 214 ≤ 559) gas)
    (by simp only [List.length_cons]; omega)).trans ?_
  rintro ⟨pc0, ctx0, state⟩ ⟨atChecks, sameCtx, checked⟩
  change pc0 = 0x435d at atChecks
  change ctx0 = ctx at sameCtx
  subst pc0
  subst ctx0
  have stackValue : U256.or
      ((U256.arithmeticShiftRight first 128 - U256.arithmeticShiftRight second 128) <<< (128 : Nat))
      (U256.and 0xffffffffffffffffffffffffffffffff
        (U256.signextend 0xf first - U256.signextend 0xf second)) = packed := packed_eq.symm
  exact packed_minima hc opcodes.1 opcodes.2 (checked.top_eq stackValue)
    upperOK lowerOK minima gas room

/-- The concrete unnotified modification path reaches the next action
in 841 caller gas under the same signed checks. -/
theorem modifyChild_reply64_noSubscriberNextAction {ctx : CallContext} {s returnedState : Frame.State}
    {beforeWorld afterWorld : World} {v : Vals} {L acc childGas : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail} {packed : U256}
    (R : Req ctx v) (memorySize : s.memory.size = 992) (reply : output.length = 64)
    (returned : resumeCaller ctx.block.rules (modifyChild ctx beforeWorld s v L acc)
      ⟨.call 0x240 64, false⟩ (.ok (.success output childGas meter afterWorld sub trail)) =
        .ok returnedState)
    (flag : U256.and 0xff v.info = 0)
    (upperFits :
      let diff := U256.arithmeticShiftRight (Bytes.toU256 (output.take 32)) 128 -
        U256.arithmeticShiftRight (Bytes.toU256 (output.drop 32)) 128
      U256.signextend 0xf diff = diff)
    (lowerFits :
      let diff := U256.signextend 0xf (Bytes.toU256 (output.take 32)) -
        U256.signextend 0xf (Bytes.toU256 (output.drop 32))
      U256.signextend 0xf diff = diff)
    (packed_eq :
      let first := Bytes.toU256 (output.take 32)
      let second := Bytes.toU256 (output.drop 32)
      packed = U256.or
        ((U256.arithmeticShiftRight first 128 - U256.arithmeticShiftRight second 128) <<< (128 : Nat))
        (U256.and laneMask (U256.signextend 0xf first - U256.signextend 0xf second)))
    (upperOK : U256.sltCheck (U256.signextend 0xf (U256.arithmeticShiftRight packed 128)) 0 = 0)
    (lowerOK : U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0)
    (minima : LanesMeet packed v.m0 v.m1)
    (gas : 841 ≤ (modifyChild ctx beforeWorld s v L acc).checkpoint.gasLeft + childGas) :
    Reach ⟨0x5792, ctx, returnedState⟩ fun r => r.pc = 0x379e ∧ r.context = ctx ∧
      Sh afterWorld r.state ((callRest v).drop 11)
        ((s.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes)
        ((modifyChild ctx beforeWorld s v L acc).checkpoint.gasLeft + childGas) 841 := by
  have opcodes := forks_opcodes _ R.fork
  refine (modifyChild_reply64_subtractPacked R memorySize reply returned flag upperFits lowerFits
    (Nat.le_trans (by decide : 543 ≤ 841) gas)).trans ?_
  rintro ⟨pc0, ctx0, state⟩ ⟨atChecks, sameCtx, checked⟩
  change pc0 = 0x435d at atChecks
  change ctx0 = ctx at sameCtx
  subst pc0
  subst ctx0
  have stackValue := Eq.symm packed_eq
  exact packed_minima (S := (callRest v).drop 11) R.code opcodes.1 opcodes.2
    (checked.top_eq stackValue) upperOK lowerOK minima gas (by change 22 < 1024; decide)


private theorem modifyChild_resumeSuccess {ctx : CallContext} {state : Frame.State}
    {before after : World} {v : Vals} {L acc childGas : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail} (R : Req ctx v) :
    ∃ resumed, resumeCaller ctx.block.rules (modifyChild ctx before state v L acc)
      ⟨.call 0x240 64, false⟩ (.ok (.success output childGas meter after sub trail)) =
        .ok resumed := by
  let child := modifyChild ctx before state v L acc
  let pending : Pending := ⟨.call 0x240 64, false⟩
  let result : Frame.Result := .success output childGas meter after sub trail
  have noStateGas : ctx.block.rules.stateGas = none := (forks_gas _ R.fork).2
  have room : child.checkpoint.machine.stack.length < 1024 := by
    change 19 < 1024
    decide
  have resumed := resume_success ctx.block.rules pending child.checkpoint output childGas
    meter after sub trail room (by rw [noStateGas]; intro impossible; cases impossible)
  refine ⟨resumedState ctx.block.rules pending child.checkpoint result, ?_⟩
  change resumeCaller ctx.block.rules child pending (.ok result) = .ok _
  simp only [resumeCaller, show resume ctx.block.rules pending child.checkpoint result = _ from resumed]
  rfl

/-- `callback_unnotifiedToTakePair`, keeping its one call: the modification child (`ChildCall`). -/
theorem callback_unnotifiedToTakePairKeeps {r : Frame.Running} {v : Vals}
    {before after : World} {L acc childGas : Nat} {output : Bytes}
    {modifyRunning : Frame.Running} {modifyRaw : Frame.Exit}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    {packed : U256}
    (R : Req r.context v) (paid : r.state.memory.size = 992) (reply : output.length = 64)
    (flag : U256.and 0xff v.info = 0)
    (upperFits :
      let diff := U256.arithmeticShiftRight (Bytes.toU256 (output.take 32)) 128 -
        U256.arithmeticShiftRight (Bytes.toU256 (output.drop 32)) 128
      U256.signextend 0xf diff = diff)
    (lowerFits :
      let diff := U256.signextend 0xf (Bytes.toU256 (output.take 32)) -
        U256.signextend 0xf (Bytes.toU256 (output.drop 32))
      U256.signextend 0xf diff = diff)
    (packed_eq :
      let first := Bytes.toU256 (output.take 32)
      let second := Bytes.toU256 (output.drop 32)
      packed = U256.or
        ((U256.arithmeticShiftRight first 128 - U256.arithmeticShiftRight second 128) <<< (128 : Nat))
        (U256.and laneMask (U256.signextend 0xf first - U256.signextend 0xf second)))
    (upperOK : U256.sltCheck (U256.signextend 0xf (U256.arithmeticShiftRight packed 128)) 0 = 0)
    (lowerOK : U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0)
    (minima : LanesMeet packed v.m0 v.m1)
    (spawn : step r = .ok (.spawn (modifyChild r.context before r.state v L acc)
      ⟨.call 0x240 64, false⟩ 0x5792))
    (entered : enter (modifyChild r.context before r.state v L acc) = .run modifyRunning)
    (run : Frame.Run modifyRunning (.exit (.ok modifyRaw)))
    (settled : settle (modifyChild r.context before r.state v L acc) modifyRaw =
      .ok (.success output childGas meter after sub trail))
    (gas : 841 ≤ (modifyChild r.context before r.state v L acc).checkpoint.gasLeft + childGas) :
    let m := (r.state.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes
    let G := (modifyChild r.context before r.state v L acc).checkpoint.gasLeft + childGas
    ReachKeeps r (Blanc.Chain.CallView.CallsAre · [ChildCall r.context (modifyChild r.context before r.state v L acc)]) fun q => q.pc = 0x379e ∧ q.context = r.context ∧ m.size = 992 ∧
      m.wordAt 0x40 = 0x280 ∧ Sh after q.state ((callRest v).drop 11) m G 841 := by
  dsimp only
  obtain ⟨resumed, restart⟩ := modifyChild_resumeSuccess (before := before) (after := after)
    (state := r.state) (L := L) (acc := acc) (output := output) (childGas := childGas)
    (meter := meter) (sub := sub) (trail := trail) R
  have replyPaid : (r.state.memory.write 0x240 output).size = 992 :=
    size_write_of_inside paid (by decide) 0x240 output (by rw [reply]; decide)
  have memoryPaid : ((r.state.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes).size = 992 :=
    (size_mstore replyPaid (by decide) 0x40 0x280).trans (by decide)
  exact ReachKeeps.settledRan spawn entered run settled restart
    ((modifyChild_reply64_noSubscriberNextAction R paid reply restart flag upperFits lowerFits
      packed_eq upperOK lowerOK minima gas).mono fun _ ⟨atDecode, sameContext, ready⟩ =>
        ⟨atDecode, sameContext, memoryPaid, wordAt_mstore _ _ _, ready⟩).keeps

/-- The actual unnotified modification child and its successful settlement
lead to the TAKE_PAIR decoder with the returned world, paid memory and
841 caller gas spent since resumption. -/
theorem callback_unnotifiedToTakePair {r : Frame.Running} {v : Vals}
    {before after : World} {L acc childGas : Nat} {output : Bytes}
    {modifyRunning : Frame.Running} {modifyRaw : Frame.Exit}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    {packed : U256}
    (R : Req r.context v) (paid : r.state.memory.size = 992) (reply : output.length = 64)
    (flag : U256.and 0xff v.info = 0)
    (upperFits :
      let diff := U256.arithmeticShiftRight (Bytes.toU256 (output.take 32)) 128 -
        U256.arithmeticShiftRight (Bytes.toU256 (output.drop 32)) 128
      U256.signextend 0xf diff = diff)
    (lowerFits :
      let diff := U256.signextend 0xf (Bytes.toU256 (output.take 32)) -
        U256.signextend 0xf (Bytes.toU256 (output.drop 32))
      U256.signextend 0xf diff = diff)
    (packed_eq :
      let first := Bytes.toU256 (output.take 32)
      let second := Bytes.toU256 (output.drop 32)
      packed = U256.or
        ((U256.arithmeticShiftRight first 128 - U256.arithmeticShiftRight second 128) <<< (128 : Nat))
        (U256.and laneMask (U256.signextend 0xf first - U256.signextend 0xf second)))
    (upperOK : U256.sltCheck (U256.signextend 0xf (U256.arithmeticShiftRight packed 128)) 0 = 0)
    (lowerOK : U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0)
    (minima : LanesMeet packed v.m0 v.m1)
    (spawn : step r = .ok (.spawn (modifyChild r.context before r.state v L acc)
      ⟨.call 0x240 64, false⟩ 0x5792))
    (entered : enter (modifyChild r.context before r.state v L acc) = .run modifyRunning)
    (run : Frame.Run modifyRunning (.exit (.ok modifyRaw)))
    (settled : settle (modifyChild r.context before r.state v L acc) modifyRaw =
      .ok (.success output childGas meter after sub trail))
    (gas : 841 ≤ (modifyChild r.context before r.state v L acc).checkpoint.gasLeft + childGas) :
    let m := (r.state.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes
    let G := (modifyChild r.context before r.state v L acc).checkpoint.gasLeft + childGas
    ReachAny r fun q => q.pc = 0x379e ∧ q.context = r.context ∧ m.size = 992 ∧
      m.wordAt 0x40 = 0x280 ∧ Sh after q.state ((callRest v).drop 11) m G 841 :=
  (callback_unnotifiedToTakePairKeeps R paid reply flag upperFits lowerFits packed_eq upperOK lowerOK
      minima spawn entered run settled gas).any

private theorem sub_budget_le {g a c : Nat} (h1 : g - 5362 ≤ a) (h2 : c ≤ 2600) :
    g - 7962 ≤ a - c := by
  have h0 : g - 7962 = g - 5362 - 2600 := (Nat.sub_sub g 5362 2600).symm
  rw [h0]
  exact Nat.le_trans (Nat.sub_le_sub_left h2 (g - 5362)) (Nat.sub_le_sub_right h1 c)

private theorem sub_total_le {a b c e : Nat} (h1 : a ≤ b - c) (h2 : e ≤ b - c) :
    a ≤ b - (e + c) + e := by
  omega

/-- The notified first action follows both actual successful child runs to the
second-action entry. The subscriber's settled result provides the world and
gas at that boundary, and its zero-sized output window preserves caller memory.
The requested continuation budget is checked against the actual refund. -/
theorem callback_notifiedToTakePair {r : Frame.Running} {v : Vals}
    {before after : World} {L acc childGas : Nat} {output : Bytes}
    {modifyRunning : Frame.Running} {modifyRaw : Frame.Exit}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    {packed : U256} {subscriberPost : World → Prop} {continuationGas : Nat}
    (R : Req r.context v) (paid : r.state.memory.size = 992) (reply : output.length = 64)
    (flag : U256.and 0xff v.info ≠ 0)
    (present : (after.state.get (subscriberWord after r.context v.t).toAddress).code.size.toU256 ≠ 0)
    (ordinary : getDelegatedCodeAddress
      (after.state.get (subscriberWord after r.context v.t).toAddress).code = none)
    (notStatic : r.context.isStatic = false)
    (depth : r.context.depthLeft ≠ 0)
    (upperFits :
      let diff := U256.arithmeticShiftRight (Bytes.toU256 (output.take 32)) 128 -
        U256.arithmeticShiftRight (Bytes.toU256 (output.drop 32)) 128
      U256.signextend 0xf diff = diff)
    (lowerFits :
      let diff := U256.signextend 0xf (Bytes.toU256 (output.take 32)) -
        U256.signextend 0xf (Bytes.toU256 (output.drop 32))
      U256.signextend 0xf diff = diff)
    (packed_eq :
      let first := Bytes.toU256 (output.take 32)
      let second := Bytes.toU256 (output.drop 32)
      packed = U256.or
        ((U256.arithmeticShiftRight first 128 - U256.arithmeticShiftRight second 128) <<< (128 : Nat))
        (U256.and laneMask (U256.signextend 0xf first - U256.signextend 0xf second)))
    (upperOK : U256.sltCheck (U256.signextend 0xf (U256.arithmeticShiftRight packed 128)) 0 = 0)
    (lowerOK : U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0)
    (minima : LanesMeet packed v.m0 v.m1)
    (spawn : step r = .ok (.spawn (modifyChild r.context before r.state v L acc)
      ⟨.call 0x240 64, false⟩ 0x5792))
    (entered : enter (modifyChild r.context before r.state v L acc) = .run modifyRunning)
    (run : Frame.Run modifyRunning (.exit (.ok modifyRaw)))
    (settled : settle (modifyChild r.context before r.state v L acc) modifyRaw =
      .ok (.success output childGas meter after sub trail))
    (gas : 7962 ≤ (modifyChild r.context before r.state v L acc).checkpoint.gasLeft + childGas)
    (width : (modifyChild r.context before r.state v L acc).checkpoint.gasLeft + childGas + 4500 < 2 ^ 256)
    (subscriberSuccess : ∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3361 → step site = .ok (.spawn child ⟨.call 0 0, false⟩ 0x3362) →
      except64th ((modifyChild r.context before r.state v L acc).checkpoint.gasLeft + childGas - 7962) ≤
        child.message.gas →
      (modifyChild r.context before r.state v L acc).checkpoint.gasLeft + childGas - 7962 ≤
        child.checkpoint.gasLeft + child.message.gas →
      child.message.context.depthLeft = r.context.depthLeft - 1 →
      child.message.context.isStatic = false →
      ∃ running raw reply refund stateGas W substate touches,
        enter child = .run running ∧ Nonempty (Frame.Run running (.exit (.ok raw))) ∧
        settle child raw = .ok (.success reply refund stateGas W substate touches) ∧
        subscriberPost W ∧ 559 + continuationGas ≤ child.checkpoint.gasLeft + refund) :
    ReachAny r fun site => site.pc = 0x379e ∧ site.context = r.context ∧
      ∃ W m G, subscriberPost W ∧ m.size = 992 ∧ m.wordAt 0x40 = (0x320 : Nat).toU256 ∧
        559 + continuationGas ≤ G ∧ G < 2 ^ 256 ∧
        Sh W site.state ((callRest v).drop 11) m G 559 := by
  let modify := modifyChild r.context before r.state v L acc
  let G := modify.checkpoint.gasLeft + childGas
  let first := Bytes.toU256 (output.take 32)
  let second := Bytes.toU256 (output.drop 32)
  let callee := subscriberWord after r.context v.t
  let input := [0xd8, 0x86, 0x5c, 0x27] ++ v.t.toBytes ++ (0x0 - v.x).toBytes ++ second.toBytes
  let tail := 0x2b5 :: 0x4a73 :: second :: first :: (callRest v).drop 5
  obtain ⟨resumed, restart⟩ := modifyChild_resumeSuccess
    (state := r.state) (before := before) (after := after) (L := L) (acc := acc)
    (output := output) (childGas := childGas) (meter := meter) (sub := sub) (trail := trail) R
  obtain ⟨⟨pc, actual, state⟩, ⟨notifyPath⟩, atNotify, sameContext, _, notifyPaid, free,
      available, charge, budgetLow, high, charged, left, notifySpawn⟩ :=
    modifyChild_reply64_notifyCall R paid reply restart flag present ordinary depth gas width
  change pc = 0x3361 at atNotify
  change actual = r.context at sameContext
  subst pc
  subst actual
  let child := subscriberChild r.context after state callee tail input available charge
  have actualSpawn : step ⟨0x3361, r.context, state⟩ = .ok (.spawn child ⟨.call 0 0, false⟩ 0x3362) :=
    notifySpawn
  obtain ⟨path⟩ := followSettledCall spawn entered run settled restart notifyPath.1
  have hBudget : G - 7962 ≤ available - charge := sub_budget_le budgetLow charged
  have subGasFloor : except64th (G - 7962) ≤ child.message.gas :=
    except64th_mono hBudget
  have subTotal : G - 7962 ≤ child.checkpoint.gasLeft + child.message.gas := by
    change G - 7962 ≤
      state.machine.gasLeft - (except64th (available - charge) + charge) +
        except64th (available - charge)
    rw [left]
    exact sub_total_le hBudget (Nat.sub_le _ _)
  have subDepth : child.message.context.depthLeft = r.context.depthLeft - 1 := rfl
  have subStatic : child.message.context.isStatic = false := by
    change (false || r.context.isStatic) = false
    simp only [Bool.false_or, notStatic]
  obtain ⟨running, raw, bytes, refund, stateGas, W, substate, touches, childEntered, ⟨childRun⟩,
      childSettled, post, enough⟩ :=
    subscriberSuccess _ child ⟨path⟩ rfl actualSpawn subGasFloor subTotal subDepth subStatic
  have memory : child.checkpoint.memory = state.machine.memory := by
    change state.machine.memory.extends [(0x2a0, 100), (0, 0)] = state.machine.memory
    generalize state.machine.memory = m at notifyPaid ⊢
    cases m with
    | mk data size wf =>
      change size = 992 at notifyPaid
      subst size
      have inside : memorySizeAfterAccesses 992 [(0x2a0, 100), (0, 0)] = 992 := by decide
      simp only [Memory.extends, inside]
  have reserve : child.checkpoint.gasLeft = (available - charge) / 64 := by
    change state.machine.gasLeft - (except64th (available - charge) + charge) = _
    rw [left]
    unfold except64th
    omega
  have refunded : refund ≤ except64th (available - charge) := by
    have accounted := settle_gasLe childRun.settledGasLe childSettled
    rw [enter_run_gasMeasure childEntered] at accounted
    change refund + stateGas.spilled + stateGas.committedSpill ≤
      except64th (available - charge) at accounted
    omega
  have budgetWidth : child.checkpoint.gasLeft + refund < 2 ^ 256 := by
    change available ≤ G + 4500 - 5362 at high
    change G + 4500 < 2 ^ 256 at width
    rw [reserve]
    unfold except64th at refunded
    omega
  have suffixGas : 559 ≤ child.checkpoint.gasLeft + refund := by omega
  obtain ⟨next, subscriberRestart, _, _⟩ := resumeCallSuccessNoCopy
    (ctx := r.context) (child := child) (offset := 0) (S := 0x5a6a :: callee :: tail)
    (output := bytes) (returnedGas := refund) (W := W) (meter := stateGas) (sub := substate)
    (trail := touches) R.fork rfl (by change 20 < 1024; decide)
  obtain ⟨⟨pc, actual, nextState⟩, ⟨suffix⟩, atTake, sameTakeContext, ready⟩ :=
    subscriberChild_toNextAction (S := (callRest v).drop 11) (packed := packed)
      R.code R.fork subscriberRestart upperFits lowerFits packed_eq upperOK lowerOK minima suffixGas (by change 22 < 1024; decide)
  change pc = 0x379e at atTake
  change actual = r.context at sameTakeContext
  subst pc
  subst actual
  obtain ⟨afterNotify⟩ :=
    followSettledCall actualSpawn childEntered childRun childSettled subscriberRestart suffix.1
  exact ⟨⟨0x379e, r.context, nextState⟩, ⟨Frame.Run.append path afterNotify⟩, rfl, rfl,
    W, state.machine.memory, child.checkpoint.gasLeft + refund, post, notifyPaid, free,
    enough, budgetWidth, ready.mem_eq memory⟩

private def takePairWord (ctx : CallContext) (offset : Nat) : U256 :=
  Bytes.toU256 (ctx.calldata.sliceD offset 32 0)

/-- The unaligned load at `0xa5` reads the second action byte from the
same action word already read by the first decoder. -/
private theorem takePair_actionByte {ctx : CallContext} {v : Vals} (R : Req ctx v) :
    takePairWord ctx 0xa5 >>> (248 : Nat) = 0x11 := by
  let pair := ctx.calldata.sliceD 0xa4 32 0
  let second := ctx.calldata.sliceD 0xa5 32 0
  have pairLength : pair.length = 32 := sliceD_length ..
  have secondLength : second.length = 32 := sliceD_length ..
  have pairBytes : pair =
      (0x111000000000000000000000000000000000000000000000000000000000000 : U256).toBytes :=
    (Bytes.toBytes_toU256 pair pairLength).symm.trans (congrArg U256.toBytes R.wa4)
  have same : second.getD 0 0 = pair.getD 1 0 := by
    rw [← List.getElem_eq_getD (l := second) (i := 0) (h := by rw [secondLength]; decide) 0,
      ← List.getElem_eq_getD (l := pair) (i := 1) (h := by rw [pairLength]; decide) 0]
    simp only [second, pair, List.sliceD, Jaune.Keccak.FIPS.takeD_getElem', List.getD,
      List.getElem?_drop]
  have firstByte : second.getD 0 0 = 0x11 := by
    rw [same, pairBytes]
    rfl
  let word := takePairWord ctx 0xa5
  have decoded : word.toBytes = second := Bytes.toBytes_toU256 second secondLength
  have digit := U256.toNat_getD_toBytes word 0
  rw [decoded, firstByte] at digit
  change 17 = (word.toNat >>> 248) % 256 at digit
  have bound : word.toNat >>> 248 < 256 := by
    rw [Nat.shiftRight_eq_div_pow]
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    exact U256.toNat_lt word
  apply U256.toNat_inj
  rw [U256.toNat_shiftRight]
  change word.toNat >>> 248 = 17
  rw [Nat.mod_eq_of_lt bound] at digit
  exact digit.symm

/-- Increment the action index and enter the parameter-array decoder. -/
private theorem takePair_index {ctx : CallContext} {s : Frame.State} {W : World} {v : Vals}
    {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (R : Req ctx v) (h : Sh W s [0, 1, 0x1957, 0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (gas : c + 82 ≤ G)
    (k : ∀ s', Sh W s' [0xe4, 0x2, 0x1, 0x3794, 0xa5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346] m G (c + 82) →
      Reach ⟨0x278c, ctx, s'⟩ P) :
    Reach ⟨0x379e, ctx, s⟩ P := by
  have hc := R.code
  refine h.jumpdest hc (pc := 0x379e) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.bin hc (pc := 0x379f) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x1 (by decide +kernel) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x37a0) [0x37, 0x78] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x3778 (c + 7) (by decide +kernel) (by omega) fun _ h7 => ?_
  refine h7.jump hc (pc := 0x37a3) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x3778 (c + 15) rfl (by omega) fun _ h15 => ?_
  refine h15.jumpdest hc (pc := 0x3778) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 16) (by omega) fun _ h16 => ?_
  refine h16.dup hc (pc := 0x3779) 4 (v := 0x2) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 19) (by omega) fun _ h19 => ?_
  refine h19.dup hc (pc := 0x377a) 1 (v := 0x1) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.bin hc (pc := 0x377b) (op := .lt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x1 (by decide +kernel) (c + 25) (by omega) fun _ h25 => ?_
  refine h25.un hc (pc := 0x377c) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x0 (by decide +kernel) (c + 28) (by omega) fun _ h28 => ?_
  refine h28.push hc (pc := 0x377d) [0x37, 0xa4] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x37a4 (c + 31) (by decide +kernel) (by omega) fun _ h31 => ?_
  refine h31.jumpi_fall hc (pc := 0x3780) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 41) (by omega) fun _ h41 => ?_
  refine h41.push hc (pc := 0x3781) [0x01] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x1 (c + 44) (by decide +kernel) (by omega) fun _ h44 => ?_
  refine h44.swap hc (pc := 0x3783) 0 (S' := [0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 47) (by omega) fun _ h47 => ?_
  refine h47.push hc (pc := 0x3784) [0x37, 0x9e] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x379e (c + 50) (by decide +kernel) (by omega) fun _ h50 => ?_
  refine h50.dup hc (pc := 0x3787) 1 (v := 0x1) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 53) (by omega) fun _ h53 => ?_
  refine h53.dup hc (pc := 0x3788) 5 (v := 0xa4) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 56) (by omega) fun _ h56 => ?_
  refine h56.bin hc (pc := 0x3789) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0xa5 (by decide +kernel) (c + 59) (by omega) fun _ h59 => ?_
  refine h59.push hc (pc := 0x378a) [0x37, 0x94] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x3794 (c + 62) (by decide +kernel) (by omega) fun _ h62 => ?_
  refine h62.dup hc (pc := 0x378d) 3 (v := 0x1) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 65) (by omega) fun _ h65 => ?_
  refine h65.dup hc (pc := 0x378e) 8 (v := 0x2) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 68) (by omega) fun _ h68 => ?_
  refine h68.dup hc (pc := 0x378f) 11 (v := 0xe4) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 71) (by omega) fun _ h71 => ?_
  refine h71.push hc (pc := 0x3790) [0x27, 0x8c] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x278c (c + 74) (by decide +kernel) (by omega) fun _ h74 => ?_
  refine h74.jump hc (pc := 0x3793) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x278c (c + 82) rfl (by omega) fun _ h82 => ?_
  exact k _ h82

/-- Read the second parameter offset and apply the calldata bound. -/
private theorem takePair_parameterHead {ctx : CallContext} {s : Frame.State} {W : World} {v : Vals}
    {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (R : Req ctx v) (h82 : Sh W s [0xe4, 0x2, 0x1, 0x3794, 0xa5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346] m G (c + 82))
    (gas : c + 168 ≤ G)
    (k : ∀ s', Sh W s' [0x204, 0x3794, 0xa5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346] m G (c + 168) →
      Reach ⟨0x27ca, ctx, s'⟩ P) :
    Reach ⟨0x278c, ctx, s⟩ P := by
  have hc := R.code
  have shifts := (forks_opcodes _ R.fork).2
  refine h82.jumpdest hc (pc := 0x278c) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 83) (by omega) fun _ h83 => ?_
  refine h83.swap hc (pc := 0x278d) 1 (S' := [0x1, 0x2, 0xe4, 0x3794, 0xa5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 86) (by omega) fun _ h86 => ?_
  refine h86.swap hc (pc := 0x278e) 0 (S' := [0x2, 0x1, 0xe4, 0x3794, 0xa5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 89) (by omega) fun _ h89 => ?_
  refine h89.dup hc (pc := 0x278f) 1 (v := 0x1) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 92) (by omega) fun _ h92 => ?_
  refine h92.bin hc (pc := 0x2790) (op := .lt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x1 (by decide +kernel) (c + 95) (by omega) fun _ h95 => ?_
  refine h95.un hc (pc := 0x2791) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x0 (by decide +kernel) (c + 98) (by omega) fun _ h98 => ?_
  refine h98.push hc (pc := 0x2792) [0x27, 0xec] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x27ec (c + 101) (by decide +kernel) (by omega) fun _ h101 => ?_
  refine h101.jumpi_fall hc (pc := 0x2795) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 111) (by omega) fun _ h111 => ?_
  refine h111.push hc (pc := 0x2796) [0x05] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x5 (c + 114) (by decide +kernel) (by omega) fun _ h114 => ?_
  refine h114.shl hc (pc := 0x2798) (nextAt_trie (by decide +kernel)) shifts
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x20 (by decide +kernel) (c + 117) (by omega) fun _ h117 => ?_
  refine h117.dup hc (pc := 0x2799) 1 (v := 0xe4) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 120) (by omega) fun _ h120 => ?_
  refine h120.bin hc (pc := 0x279a) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x104 (by decide +kernel) (c + 123) (by omega) fun _ h123 => ?_
  refine h123.calldataload hc (pc := 0x279b) (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    (c + 126) (by omega) fun _ loaded => ?_
  have h126 := loaded.top_eq R.w104
  refine h126.swap hc (pc := 0x279c) 0 (S' := [0xe4, 0x120, 0x3794, 0xa5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 129) (by omega) fun _ h129 => ?_
  refine h129.push hc (pc := 0x279d) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe1] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe1 (c + 132) (by decide +kernel) (by omega) fun _ h132 => ?_
  refine h132.dup hc (pc := 0x27be) 1 (v := 0xe4) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 135) (by omega) fun _ h135 => ?_
  refine h135.calldatasize hc (pc := 0x27bf) (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    (c + 137) (by omega) fun _ loaded => ?_
  have h137 := loaded.top_eq R.sizeWord
  refine h137.bin hc (pc := 0x27c0) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x1a0 (by decide +kernel) (c + 140) (by omega) fun _ h140 => ?_
  refine h140.bin hc (pc := 0x27c1) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x181 (by decide +kernel) (c + 143) (by omega) fun _ h143 => ?_
  refine h143.dup hc (pc := 0x27c2) 2 (v := 0x120) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 146) (by omega) fun _ h146 => ?_
  refine h146.bin hc (pc := 0x27c3) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x1 (by decide +kernel) (c + 149) (by omega) fun _ h149 => ?_
  refine h149.un hc (pc := 0x27c4) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x0 (by decide +kernel) (c + 152) (by omega) fun _ h152 => ?_
  refine h152.push hc (pc := 0x27c5) [0x02, 0xa6] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x2a6 (c + 155) (by decide +kernel) (by omega) fun _ h155 => ?_
  refine h155.jumpi_fall hc (pc := 0x27c8) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 165) (by omega) fun _ h165 => ?_
  refine h165.bin hc (pc := 0x27c9) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x204 (by decide +kernel) (c + 168) (by omega) fun _ h168 => ?_
  exact k _ h168

/-- Read the 96-byte parameter window and the second action byte. -/
private theorem takePair_action {ctx : CallContext} {s : Frame.State} {W : World} {v : Vals}
    {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (R : Req ctx v) (h168 : Sh W s [0x204, 0x3794, 0xa5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346] m G (c + 168))
    (gas : c + 273 ≤ G)
    (k : ∀ s', Sh W s' [0x11, 0x224, 0x60, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346] m G (c + 273) →
      Reach ⟨0x37fc, ctx, s'⟩ P) :
    Reach ⟨0x27ca, ctx, s⟩ P := by
  have hc := R.code
  have shifts := (forks_opcodes _ R.fork).2
  let actionWord := takePairWord ctx 0xa5
  have actionByte : actionWord >>> (248 : Nat) = 0x11 := takePair_actionByte R
  refine h168.swap hc (pc := 0x27ca) 0 (S' := [0x3794, 0x204, 0xa5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 171) (by omega) fun _ h171 => ?_
  refine h171.dup hc (pc := 0x27cb) 1 (v := 0x204) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 174) (by omega) fun _ h174 => ?_
  refine h174.calldataload hc (pc := 0x27cc) (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    (c + 177) (by omega) fun _ loaded => ?_
  have h177 := loaded.top_eq R.w204
  refine h177.swap hc (pc := 0x27cd) 1 (S' := [0x204, 0x3794, 0x60, 0xa5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 180) (by omega) fun _ h180 => ?_
  refine h180.push hc (pc := 0x27ce) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0xffffffffffffffff (c + 183) (by decide +kernel) (by omega) fun _ h183 => ?_
  refine h183.dup hc (pc := 0x27d7) 3 (v := 0x60) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 186) (by omega) fun _ h186 => ?_
  refine h186.bin hc (pc := 0x27d8) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x0 (by decide +kernel) (c + 189) (by omega) fun _ h189 => ?_
  refine h189.push hc (pc := 0x27d9) [0x02, 0xa6] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x2a6 (c + 192) (by decide +kernel) (by omega) fun _ h192 => ?_
  refine h192.jumpi_fall hc (pc := 0x27dc) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 202) (by omega) fun _ h202 => ?_
  refine h202.push hc (pc := 0x27dd) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x20 (c + 205) (by decide +kernel) (by omega) fun _ h205 => ?_
  refine h205.bin hc (pc := 0x27df) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x224 (by decide +kernel) (c + 208) (by omega) fun _ h208 => ?_
  refine h208.dup hc (pc := 0x27e0) 2 (v := 0x60) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 211) (by omega) fun _ h211 => ?_
  refine h211.calldatasize hc (pc := 0x27e1) (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    (c + 213) (by omega) fun _ loaded => ?_
  have h213 := loaded.top_eq R.sizeWord
  refine h213.bin hc (pc := 0x27e2) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x224 (by decide +kernel) (c + 216) (by omega) fun _ h216 => ?_
  refine h216.dup hc (pc := 0x27e3) 1 (v := 0x224) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 219) (by omega) fun _ h219 => ?_
  refine h219.bin hc (pc := 0x27e4) (op := .sgt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x0 (by decide +kernel) (c + 222) (by omega) fun _ h222 => ?_
  refine h222.push hc (pc := 0x27e5) [0x02, 0xa6] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x2a6 (c + 225) (by decide +kernel) (by omega) fun _ h225 => ?_
  refine h225.jumpi_fall hc (pc := 0x27e8) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 235) (by omega) fun _ h235 => ?_
  refine h235.swap hc (pc := 0x27e9) 1 (S' := [0x60, 0x3794, 0x224, 0xa5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 238) (by omega) fun _ h238 => ?_
  refine h238.swap hc (pc := 0x27ea) 0 (S' := [0x3794, 0x60, 0x224, 0xa5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 241) (by omega) fun _ h241 => ?_
  refine h241.jump hc (pc := 0x27eb) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x3794 (c + 249) rfl (by omega) fun _ h249 => ?_
  refine h249.jumpdest hc (pc := 0x3794) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 250) (by omega) fun _ h250 => ?_
  refine h250.swap hc (pc := 0x3795) 1 (S' := [0xa5, 0x224, 0x60, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 253) (by omega) fun _ h253 => ?_
  refine h253.calldataload hc (pc := 0x3796) (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    (c + 256) (by omega) fun _ h256 => ?_
  refine h256.push hc (pc := 0x3797) [0xf8] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0xf8 (c + 259) (by decide +kernel) (by omega) fun _ h259 => ?_
  refine h259.shrv hc (pc := 0x3799) (nextAt_trie (by decide +kernel)) shifts
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x11 actionByte (c + 262) (by omega) fun _ h262 => ?_
  refine h262.push hc (pc := 0x379a) [0x37, 0xfc] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x37fc (c + 265) (by decide +kernel) (by omega) fun _ h265 => ?_
  refine h265.jump hc (pc := 0x379d) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x37fc (c + 273) rfl (by omega) fun _ h273 => ?_
  exact k _ h273

/-- Route the second action through the large-action dispatcher. -/
private theorem takePair_largeAction {ctx : CallContext} {s : Frame.State} {W : World} {v : Vals}
    {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (R : Req ctx v) (h273 : Sh W s [0x11, 0x224, 0x60, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346] m G (c + 273))
    (gas : c + 331 ≤ G)
    (k : ∀ s', Sh W s' [0x11, 0x60, 0x224, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346] m G (c + 331) →
      Reach ⟨0x3933, ctx, s'⟩ P) :
    Reach ⟨0x37fc, ctx, s⟩ P := by
  have hc := R.code
  refine h273.jumpdest hc (pc := 0x37fc) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 274) (by omega) fun _ h274 => ?_
  refine h274.swap hc (pc := 0x37fd) 0 (S' := [0x224, 0x11, 0x60, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 277) (by omega) fun _ h277 => ?_
  refine h277.swap hc (pc := 0x37fe) 1 (S' := [0x60, 0x11, 0x224, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 280) (by omega) fun _ h280 => ?_
  refine h280.swap hc (pc := 0x37ff) 0 (S' := [0x11, 0x60, 0x224, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 283) (by omega) fun _ h283 => ?_
  refine h283.push hc (pc := 0x3800) [0x0b] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0xb (c + 286) (by decide +kernel) (by omega) fun _ h286 => ?_
  refine h286.dup hc (pc := 0x3802) 1 (v := 0x11) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 289) (by omega) fun _ h289 => ?_
  refine h289.bin hc (pc := 0x3803) (op := .lt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x0 (by decide +kernel) (c + 292) (by omega) fun _ h292 => ?_
  refine h292.un hc (pc := 0x3804) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x1 (by decide +kernel) (c + 295) (by omega) fun _ h295 => ?_
  refine h295.push hc (pc := 0x3805) [0x39, 0x17] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x3917 (c + 298) (by decide +kernel) (by omega) fun _ h298 => ?_
  refine h298.jumpi_taken hc (pc := 0x3808) (jumpAt_trie (by decide +kernel)) (by decide) (by decide +kernel)
    (by omega) 0x3917 (c + 308) rfl (by omega) fun _ h308 => ?_
  refine h308.jumpdest hc (pc := 0x3917) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 309) (by omega) fun _ h309 => ?_
  refine h309.push hc (pc := 0x3918) [0x0d] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0xd (c + 312) (by decide +kernel) (by omega) fun _ h312 => ?_
  refine h312.dup hc (pc := 0x391a) 1 (v := 0x11) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 315) (by omega) fun _ h315 => ?_
  refine h315.bin hc (pc := 0x391b) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x4 (by decide +kernel) (c + 318) (by omega) fun _ h318 => ?_
  refine h318.push hc (pc := 0x391c) [0x39, 0x33] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x3933 (c + 321) (by decide +kernel) (by omega) fun _ h321 => ?_
  refine h321.jumpi_taken hc (pc := 0x391f) (jumpAt_trie (by decide +kernel)) (by decide) (by decide +kernel)
    (by omega) 0x3933 (c + 331) rfl (by omega) fun _ h331 => ?_
  exact k _ h331

/-- Select TAKE_PAIR and enter its three-word decoder. -/
private theorem takePair_select {ctx : CallContext} {s : Frame.State} {W : World} {v : Vals}
    {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (R : Req ctx v) (h331 : Sh W s [0x11, 0x60, 0x224, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346] m G (c + 331))
    (gas : c + 382 ≤ G)
    (k : ∀ s', Sh W s' [0x224, 0x60, 0x394c, 0x3955, 0x2b5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346] m G (c + 382) →
      Reach ⟨0x3e9e, ctx, s'⟩ P) :
    Reach ⟨0x3933, ctx, s⟩ P := by
  have hc := R.code
  refine h331.jumpdest hc (pc := 0x3933) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 332) (by omega) fun _ h332 => ?_
  refine h332.push hc (pc := 0x3934) [0x11] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x11 (c + 335) (by decide +kernel) (by omega) fun _ h335 => ?_
  refine h335.dup hc (pc := 0x3936) 1 (v := 0x11) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 338) (by omega) fun _ h338 => ?_
  refine h338.bin hc (pc := 0x3937) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x0 (by decide +kernel) (c + 341) (by omega) fun _ h341 => ?_
  refine h341.push hc (pc := 0x3938) [0x39, 0x5b] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x395b (c + 344) (by decide +kernel) (by omega) fun _ h344 => ?_
  refine h344.jumpi_fall hc (pc := 0x393b) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 354) (by omega) fun _ h354 => ?_
  refine h354.pop hc (pc := 0x393c) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 356) (by omega) fun _ h356 => ?_
  refine h356.push hc (pc := 0x393d) [0x39, 0x4c] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x394c (c + 359) (by decide +kernel) (by omega) fun _ h359 => ?_
  refine h359.push hc (pc := 0x3940) [0x39, 0x55] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x3955 (c + 362) (by decide +kernel) (by omega) fun _ h362 => ?_
  refine h362.swap hc (pc := 0x3943) 1 (S' := [0x60, 0x394c, 0x3955, 0x224, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 365) (by omega) fun _ h365 => ?_
  refine h365.push hc (pc := 0x3944) [0x02, 0xb5] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x2b5 (c + 368) (by decide +kernel) (by omega) fun _ h368 => ?_
  refine h368.swap hc (pc := 0x3947) 3 (S' := [0x224, 0x60, 0x394c, 0x3955, 0x2b5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 371) (by omega) fun _ h371 => ?_
  refine h371.push hc (pc := 0x3948) [0x3e, 0x9e] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x3e9e (c + 374) (by decide +kernel) (by omega) fun _ h374 => ?_
  refine h374.jump hc (pc := 0x394b) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x3e9e (c + 382) rfl (by omega) fun _ h382 => ?_
  exact k _ h382

/-- Read the two currency words and recipient from their deployed offsets. -/
private theorem takePair_threeWords {ctx : CallContext} {s : Frame.State} {W : World} {v : Vals}
    {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (R : Req ctx v) (h382 : Sh W s [0x224, 0x60, 0x394c, 0x3955, 0x2b5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346] m G (c + 382))
    (gas : c + 449 ≤ G)
    (k : ∀ s', Sh W s' [(takePairWord ctx 0x264), (takePairWord ctx 0x244), (takePairWord ctx 0x224), 0x3955, 0x2b5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346] m G (c + 449) →
      Reach ⟨0x394c, ctx, s'⟩ P) :
    Reach ⟨0x3e9e, ctx, s⟩ P := by
  have hc := R.code
  refine h382.jumpdest hc (pc := 0x3e9e) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 383) (by omega) fun _ h383 => ?_
  refine h383.swap hc (pc := 0x3e9f) 0 (S' := [0x60, 0x224, 0x394c, 0x3955, 0x2b5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 386) (by omega) fun _ h386 => ?_
  refine h386.push hc (pc := 0x3ea0) [0x60] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x60 (c + 389) (by decide +kernel) (by omega) fun _ h389 => ?_
  refine h389.bin hc (pc := 0x3ea2) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x0 (by decide +kernel) (c + 392) (by omega) fun _ h392 => ?_
  refine h392.push hc (pc := 0x3ea3) [0x19, 0x62] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x1962 (c + 395) (by decide +kernel) (by omega) fun _ h395 => ?_
  refine h395.jumpi_fall hc (pc := 0x3ea6) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 405) (by omega) fun _ h405 => ?_
  refine h405.dup hc (pc := 0x3ea7) 0 (v := 0x224) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 408) (by omega) fun _ h408 => ?_
  refine h408.calldataload hc (pc := 0x3ea8) (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    (c + 411) (by omega) fun _ h411 => ?_
  refine h411.swap hc (pc := 0x3ea9) 1 (S' := [0x394c, 0x224, (takePairWord ctx 0x224), 0x3955, 0x2b5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 414) (by omega) fun _ h414 => ?_
  refine h414.push hc (pc := 0x3eaa) [0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x40 (c + 417) (by decide +kernel) (by omega) fun _ h417 => ?_
  refine h417.push hc (pc := 0x3eac) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0x20 (c + 420) (by decide +kernel) (by omega) fun _ h420 => ?_
  refine h420.dup hc (pc := 0x3eae) 3 (v := 0x224) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) (c + 423) (by omega) fun _ h423 => ?_
  refine h423.bin hc (pc := 0x3eaf) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x244 (by decide +kernel) (c + 426) (by omega) fun _ h426 => ?_
  refine h426.calldataload hc (pc := 0x3eb0) (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    (c + 429) (by omega) fun _ h429 => ?_
  refine h429.swap hc (pc := 0x3eb1) 2 (S' := [0x224, 0x40, 0x394c, (takePairWord ctx 0x244), (takePairWord ctx 0x224), 0x3955, 0x2b5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 432) (by omega) fun _ h432 => ?_
  refine h432.bin hc (pc := 0x3eb2) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 0x264 (by decide +kernel) (c + 435) (by omega) fun _ h435 => ?_
  refine h435.calldataload hc (pc := 0x3eb3) (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    (c + 438) (by omega) fun _ h438 => ?_
  refine h438.swap hc (pc := 0x3eb4) 0 (S' := [0x394c, (takePairWord ctx 0x264), (takePairWord ctx 0x244), (takePairWord ctx 0x224), 0x3955, 0x2b5, 0x379e, 0x1, 0x1, 0x1957, 0xa4, 0x2, 0x2, 0xe4, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 441) (by omega) fun _ h441 => ?_
  refine h441.jump hc (pc := 0x3eb5) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x394c (c + 449) rfl (by omega) fun _ h449 => ?_
  exact k _ h449


/-- The fixed two-action callback advances to its second action and decodes
the three TAKE_PAIR words at `0x224`, `0x244`, and `0x264`.
The decoder preserves the caller's memory and world. -/
theorem takePair_decode {ctx : CallContext} {s : Frame.State} {W : World} {v : Vals}
    {m : Memory} {G c : Nat} (R : Req ctx v)
    (h : Sh W s ((callRest v).drop 11) m G c) (gas : c + 449 ≤ G) :
    Reach ⟨0x379e, ctx, s⟩ fun r => r.pc = 0x394c ∧ r.context = ctx ∧
      Sh W r.state
        [takePairWord ctx 0x264, takePairWord ctx 0x244, takePairWord ctx 0x224, 0x3955,
          0x2b5, 0x379e, 1, 1, 0x1957, 0xa4, 2, 2, 0xe4, 0x91dd7346] m G (c + 449) := by
  refine takePair_index R h (by omega) fun _ h82 => ?_
  refine takePair_parameterHead R h82 (by omega) fun _ h168 => ?_
  refine takePair_action R h168 (by omega) fun _ h273 => ?_
  refine takePair_largeAction R h273 (by omega) fun _ h331 => ?_
  refine takePair_select R h331 (by omega) fun _ h382 => ?_
  exact takePair_threeWords R h382 gas fun _ h449 => Reach.here ⟨rfl, rfl, h449⟩

private def recipientMask : U256 := 0xffffffffffffffffffffffffffffffffffffffff

private def recipientTag (raw : U256) : U256 := U256.and raw recipientMask

/-- `takePairArmGasAt` for the currency word `currency`: ether iff its address is zero. -/
def takePairArmGasOf (currency : U256) (tariff g : Nat) : Nat :=
  takePairArmGasAt (decide (recipientTag currency = 0)) tariff g

/-- `takePairSecondArmGasAt` deciding ether by the currency word's tag. -/
def takePairSecondArmGasOf (currency : U256) (tariff g : Nat) : Nat :=
  takePairSecondArmGasAt (decide (recipientTag currency = 0)) tariff g

/-- `takeSpendAt` for the currency word `currency`. -/
def takeSpendOf (currency : U256) (tariff : Nat) : Nat :=
  takeSpendAt (decide (recipientTag currency = 0)) tariff

/-- `takePairBodyGasAt` for the currency words `currency0` and `currency1`. -/
def takePairBodyGasOf (currency0 currency1 : U256) (tariff0 tariff1 g0 g1 : Nat) : Nat :=
  takePairBodyGasAt (decide (recipientTag currency0 = 0)) tariff0 (decide (recipientTag currency1 = 0))
    tariff1 g0 g1

/-- The currency word's tag is its address. -/
theorem recipientTag_eq_mask (word : U256) : recipientTag word = U256.and word PoolManager.mask160 := by
  unfold recipientTag
  rw [show recipientMask = PoolManager.mask160 by decide +kernel]

theorem takePairArmGasOf_le (currency : U256) (tariff g : Nat) :
    takePairArmGasOf currency tariff g ≤ takePairArmGas g := takePairArmGasAt_le _ _ _

theorem takeSpendOf_le (currency : U256) (tariff : Nat) : takeSpendOf currency tariff ≤ 35628 :=
  takeSpendAt_le _ _

theorem takePairBodyGasOf_le (currency0 currency1 : U256) (tariff0 tariff1 g0 g1 : Nat) :
    takePairBodyGasOf currency0 currency1 tariff0 tariff1 g0 g1 ≤ takePairBodyGas g0 g1 :=
  takePairBodyGasAt_le _ _ _ _ _ _

/-- The deployed TAKE_PAIR recipient resolver interprets the two tagged
addresses through the locker and the current frame's recipient. -/
def takePairRecipient (ctx : CallContext) (W : World) (raw : U256) : U256 :=
  if recipientTag raw = 1 then (W.transientStorage.getD ctx.recipient .empty).get lockKey
  else if recipientTag raw = 2 then ctx.recipient.toU256 else raw

/-- Caller gas from the decoded tuple to its two-take helper, through
the deployed recipient resolver. -/
def takePairRecipientGas (raw : U256) : Nat :=
  if recipientTag raw = 1 then 201 else if recipientTag raw = 2 then 118 else 115

private theorem takePair_recipientPrefix {ctx : CallContext} {s : Frame.State} {W : World}
    {raw currency0 currency1 : U256} {S : List U256} {m : Memory} {G c : Nat}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code) (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (raw :: currency1 :: currency0 :: 0x3955 :: 0x2b5 :: S) m G c)
    (gas : c + 58 ≤ G) (room : S.length + 9 < 1024)
    (k : ∀ s', Sh W s'
      (0x3cfb :: (recipientTag raw - 1) :: recipientTag raw :: raw :: 0x3955 ::
        currency1 :: currency0 :: 0x2b5 :: S) m G (c + 58) → Reach ⟨0x3cd4, ctx, s'⟩ P) :
    Reach ⟨0x394c, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x394c) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x394d) 2 (S' := 0x3955 :: currency1 :: currency0 :: raw :: 0x2b5 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.swap hc (pc := 0x394e) 0 (S' := currency1 :: 0x3955 :: currency0 :: raw :: 0x2b5 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.swap hc (pc := 0x394f) 1 (S' := currency0 :: 0x3955 :: currency1 :: raw :: 0x2b5 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.swap hc (pc := 0x3950) 2 (S' := raw :: 0x3955 :: currency1 :: currency0 :: 0x2b5 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 13) (by omega) fun _ h13 => ?_
  refine h13.push hc (pc := 0x3951) [0x3c, 0xc2] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x3cc2 (c + 16) rfl (by omega) fun _ h16 => ?_
  refine h16.jump hc (pc := 0x3954) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x3cc2 (c + 24) rfl (by omega) fun _ h24 => ?_
  refine h24.jumpdest hc (pc := 0x3cc2) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 25) (by omega) fun _ h25 => ?_
  refine h25.push hc (pc := 0x3cc3) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    1 (c + 28) rfl (by omega) fun _ h28 => ?_
  refine h28.push hc (pc := 0x3cc5) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    1 (c + 31) rfl (by omega) fun _ h31 => ?_
  refine h31.push hc (pc := 0x3cc7) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xa0 (c + 34) rfl (by omega) fun _ h34 => ?_
  refine h34.shl hc (pc := 0x3cc9) (nextAt_trie (by decide +kernel)) shifts
    (by omega) (by simp only [List.length_cons]; omega)
    0x10000000000000000000000000000000000000000 (by decide +kernel) (c + 37) (by omega) fun _ h37 => ?_
  refine h37.bin hc (pc := 0x3cca) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    recipientMask (by decide +kernel) (c + 40) (by omega) fun _ h40 => ?_
  refine h40.dup hc (pc := 0x3ccb) 1 (v := raw) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 43) (by omega) fun _ h43 => ?_
  refine h43.bin hc (pc := 0x3ccc) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (recipientTag raw) rfl (c + 46) (by omega) fun _ h46 => ?_
  refine h46.push hc (pc := 0x3ccd) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    1 (c + 49) rfl (by omega) fun _ h49 => ?_
  refine h49.dup hc (pc := 0x3ccf) 1 (v := (recipientTag raw)) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 52) (by omega) fun _ h52 => ?_
  refine h52.bin hc (pc := 0x3cd0) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (recipientTag raw - 1) rfl (c + 55) (by omega) fun _ h55 => ?_
  refine h55.push hc (pc := 0x3cd1) [0x3c, 0xfb] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x3cfb (c + 58) rfl (by omega) fun _ h58 => ?_
  exact k _ h58

private theorem takePair_recipientJoin {ctx : CallContext} {s : Frame.State} {W : World}
    {selected currency0 currency1 : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (h : Sh W s (selected :: currency1 :: currency0 :: 0x2b5 :: S) m G c)
    (gas : c + 15 ≤ G) (room : S.length + 8 < 1024) :
    Reach ⟨0x3955, ctx, s⟩ fun r => r.pc = 0x412c ∧ r.context = ctx ∧
      Sh W r.state (currency0 :: currency1 :: selected :: 0x2b5 :: S) m G (c + 15) := by
  refine h.jumpdest hc (pc := 0x3955) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ h1 => ?_
  refine h1.swap hc (pc := 0x3956) 1 (S' := currency0 :: currency1 :: selected :: 0x2b5 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x3957) [0x41, 0x2c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x412c (c + 7) rfl (by omega) fun _ h7 => ?_
  refine h7.jump hc (pc := 0x395a) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x412c (c + 15) rfl (by omega) fun _ ready => ?_
  exact Reach.here ⟨rfl, rfl, ready⟩

/-- All three deployed recipient branches produce the currency pair and
resolved word used at the entrance to the two-take helper. -/
theorem takePair_resolveRecipient {ctx : CallContext} {s : Frame.State} {W : World}
    {raw currency0 currency1 : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (raw :: currency1 :: currency0 :: 0x3955 :: 0x2b5 :: S) m G c)
    (gas : c + 201 ≤ G) (room : S.length + 9 < 1024) :
    Reach ⟨0x394c, ctx, s⟩ fun r => r.pc = 0x412c ∧ r.context = ctx ∧
      Sh W r.state (currency0 :: currency1 :: takePairRecipient ctx W raw :: 0x2b5 :: S)
        m G (c + takePairRecipientGas raw) := by
  refine takePair_recipientPrefix hc (forks_opcodes _ fork).2 h (by omega) room fun _ h58 => ?_
  by_cases locker : recipientTag raw = 1
  · simp only [takePairRecipient, takePairRecipientGas, ite_eq_left locker]
    have isZero : recipientTag raw - 1 = 0 := WordBits.U256.sub_eq_zero_iff'.mpr locker
    refine (h58.snd_eq isZero).jumpi_fall hc (pc := 0x3cd4) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 68) (by omega) fun _ h68 => ?_
    refine h68.pop hc (pc := 0x3cd5) (nextAt_trie (by decide +kernel))
      (by omega) (c + 70) (by omega) fun _ h70 => ?_
    refine h70.pop hc (pc := 0x3cd6) (nextAt_trie (by decide +kernel))
      (by omega) (c + 72) (by omega) fun _ h72 => ?_
    refine h72.push hc (pc := 0x3cd7)
      [0x0a, 0xed, 0xd6, 0xbd, 0xe1, 0x0e, 0x3a, 0xa2, 0xad, 0xec, 0x09, 0x2b, 0x02, 0xa3, 0xe3, 0xe8,
        0x05, 0x79, 0x55, 0x16, 0xcd, 0xa4, 0x1f, 0x27, 0xaa, 0x14, 0x5b, 0x8f, 0x30, 0x0a, 0xf8, 0x7a]
      (by decide) (nextAt_trie (by decide +kernel))
      (by decide) (by omega) (by simp only [List.length_cons]; omega)
      lockKey (c + 75) (by decide +kernel) (by omega) fun _ h75 => ?_
    refine h75.tload hc (pc := 0x3cf8) (nextAt_trie (by decide +kernel)) (forks_access _ fork).1
      (by omega) (by simp only [List.length_cons]; omega) (c + 175) (by omega) fun _ h175 => ?_
    refine h175.swap hc (pc := 0x3cf9) 0
      (S' := 0x3955 :: (W.transientStorage.getD ctx.recipient .empty).get lockKey ::
        currency1 :: currency0 :: 0x2b5 :: S) rfl (nextAt_trie (by decide +kernel))
      (by omega) (c + 178) (by omega) fun _ h178 => ?_
    refine h178.jump hc (pc := 0x3cfa) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
      (by omega) 0x3955 (c + 186) rfl (by omega) fun _ ready => ?_
    exact takePair_recipientJoin hc ready (by omega) (by omega)
  · have notZero : recipientTag raw - 1 ≠ 0 := fun h => locker (WordBits.U256.sub_eq_zero_iff'.mp h)
    refine h58.jumpi_taken hc (pc := 0x3cd4) (jumpAt_trie (by decide +kernel)) notZero
      (by decide +kernel) (by omega) 0x3cfb (c + 68) rfl (by omega) fun _ h68 => ?_
    refine h68.jumpdest hc (pc := 0x3cfb) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 69) (by omega) fun _ h69 => ?_
    refine h69.push hc (pc := 0x3cfc) [0x02] (by decide) (nextAt_trie (by decide +kernel))
      (by decide) (by omega) (by simp only [List.length_cons]; omega)
      2 (c + 72) rfl (by omega) fun _ h72 => ?_
    refine h72.bin hc (pc := 0x3cfe) (op := .sub) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by simp only [List.length_cons]; omega)
      (2 - recipientTag raw) rfl (c + 75) (by omega) fun _ h75 => ?_
    refine h75.push hc (pc := 0x3cff) [0x03, 0x39] (by decide) (nextAt_trie (by decide +kernel))
      (by decide) (by omega) (by simp only [List.length_cons]; omega)
      0x0339 (c + 78) rfl (by omega) fun _ h78 => ?_
    by_cases ownAddress : recipientTag raw = 2
    · simp only [takePairRecipient, takePairRecipientGas, ite_eq_right locker, ite_eq_left ownAddress]
      have isZero : 2 - recipientTag raw = 0 := WordBits.U256.sub_eq_zero_iff'.mpr ownAddress.symm
      refine (h78.snd_eq isZero).jumpi_fall hc (pc := 0x3d02) (jumpAt_trie (by decide +kernel))
        (by omega) (c + 88) (by omega) fun _ h88 => ?_
      refine h88.pop hc (pc := 0x3d03) (nextAt_trie (by decide +kernel))
        (by omega) (c + 90) (by omega) fun _ h90 => ?_
      refine h90.address hc (pc := 0x3d04) (nextAt_trie (by decide +kernel))
        (by omega) (by simp only [List.length_cons]; omega) (c + 92) (by omega) fun _ h92 => ?_
      refine h92.swap hc (pc := 0x3d05) 0
        (S' := 0x3955 :: ctx.recipient.toU256 :: currency1 :: currency0 :: 0x2b5 :: S) rfl
        (nextAt_trie (by decide +kernel)) (by omega) (c + 95) (by omega) fun _ h95 => ?_
      refine h95.jump hc (pc := 0x3d06) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
        (by omega) 0x3955 (c + 103) rfl (by omega) fun _ ready => ?_
      exact takePair_recipientJoin hc ready (by omega) (by omega)
    · simp only [takePairRecipient, takePairRecipientGas, ite_eq_right locker, ite_eq_right ownAddress]
      have nonzero : 2 - recipientTag raw ≠ 0 :=
        fun h => ownAddress (WordBits.U256.sub_eq_zero_iff'.mp h).symm
      refine h78.jumpi_taken hc (pc := 0x3d02) (jumpAt_trie (by decide +kernel)) nonzero
        (by decide +kernel) (by omega) 0x0339 (c + 88) rfl (by omega) fun _ h88 => ?_
      refine h88.jumpdest hc (pc := 0x0339) (jumpAt_trie (by decide +kernel))
        (by omega) (c + 89) (by omega) fun _ h89 => ?_
      refine h89.swap hc (pc := 0x033a) 0
        (S' := 0x3955 :: raw :: currency1 :: currency0 :: 0x2b5 :: S) rfl
        (nextAt_trie (by decide +kernel)) (by omega) (c + 92) (by omega) fun _ h92 => ?_
      refine h92.jump hc (pc := 0x033b) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
        (by omega) 0x3955 (c + 100) rfl (by omega) fun _ ready => ?_
      exact takePair_recipientJoin hc ready (by omega) (by omega)

/-- With the actual second-action calldata, reach the two-take helper
with its resolved recipient and both currency words. -/
theorem takePair_toTakeHelper {ctx : CallContext} {s : Frame.State} {W : World} {v : Vals}
    {m : Memory} {G c : Nat} (R : Req ctx v)
    (h : Sh W s ((callRest v).drop 11) m G c) (gas : c + 650 ≤ G) :
    Reach ⟨0x379e, ctx, s⟩ fun r => r.pc = 0x412c ∧ r.context = ctx ∧
      Sh W r.state
        [takePairWord ctx 0x224, takePairWord ctx 0x244,
          takePairRecipient ctx W (takePairWord ctx 0x264), 0x2b5, 0x379e, 1, 1, 0x1957, 0xa4, 2, 2,
          0xe4, 0x91dd7346] m G (c + 449 + takePairRecipientGas (takePairWord ctx 0x264)) := by
  refine (takePair_decode R h (by omega)).trans ?_
  rintro ⟨pc, context, state⟩ ⟨atResolver, sameContext, decoded⟩
  change pc = 0x394c at atResolver
  change context = ctx at sameContext
  subst pc
  subst context
  exact takePair_resolveRecipient R.code R.fork decoded gas (by decide)


/-- The transient storage key requested by PositionManager for a currency delta. -/
def currencyDeltaKey (ctx : CallContext) (currency : U256) : U256 :=
  keccakTwoWords (recipientTag ctx.recipient.toU256) (recipientTag currency)

/-- PoolManager debits the same transient slot that PositionManager read,
including when the currency word is masked by the take encoder. -/
theorem takePair_debitSlot (ctx : CallContext) (currency : U256) :
    PoolManager.deltaSlotU256 ctx.recipient.toU256 (recipientTag currency) =
      currencyDeltaKey ctx currency := by
  have sameMask : recipientMask = PoolManager.mask160 := by decide +kernel
  have maskEq (word : U256) : (word &&& PoolManager.mask160) = recipientTag word := by
    change U256.and word PoolManager.mask160 = U256.and word recipientMask
    rw [sameMask]
  have masked (word : U256) : recipientTag word = word.toAddress.toU256 :=
    (maskEq word).symm.trans (PoolManager.mask160_and_toAddress_toU256 word)
  have canonical : (recipientTag currency &&& PoolManager.mask160) = recipientTag currency := by
    rw [PoolManager.mask160_and_toAddress_toU256, masked currency, toAddress_toU256]
  unfold PoolManager.deltaSlotU256 currencyDeltaKey keccakTwoWords keccakBytes
  rw [maskEq ctx.recipient.toU256, canonical]

private theorem recipientTag_toAddress (word : U256) : recipientTag word = word.toAddress.toU256 := by
  have sameMask : recipientMask = PoolManager.mask160 := by decide +kernel
  change U256.and word recipientMask = _
  rw [sameMask]
  exact PoolManager.mask160_and_toAddress_toU256 word

private def currencyDeltaSelector : U256 :=
  0xf135baaa00000000000000000000000000000000000000000000000000000000

private def currencyDeltaScratch (m : Memory) (ctx : CallContext) (currency : U256) : Memory :=
  (m.write 0 (recipientTag ctx.recipient.toU256).toBytes).write
    0x20 (recipientTag currency).toBytes

/-- Both currency branches enter the same delta routine with different
return addresses and an otherwise opaque continuation stack. -/
private theorem currencyDelta_enter {ctx : CallContext} {s : Frame.State} {W : World}
    {currency : U256} {S : List U256} {m : Memory} {G c : Nat}
    {P : Frame.Running → Prop} (hc : ctx.code = code)
    (h : Sh W s (currency :: S) m G c)
    (gas : c + 23 ≤ G) (room : S.length + 6 < 1024)
    (k : ∀ s', Sh W s' (managerWord :: ctx.recipient.toU256 :: currency :: 0x4e08 :: currency :: S)
      m G (c + 23) → Reach ⟨0x4e49, ctx, s'⟩ P) :
    Reach ⟨0x4ddd, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x4ddd) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x4dde) [0x4e, 0x08] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x4e08 (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.dup hc (pc := 0x4de1) 1 (v := currency) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.address hc (pc := 0x4de2) (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 9) (by omega) fun _ h9 => ?_
  refine h9.push hc (pc := 0x4de3) [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x44, 0x4c, 0x5d, 0xc7, 0x5c, 0xb3, 0x58, 0x38, 0x0d, 0x2e, 0x3d, 0xe0, 0x8a, 0x90] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    managerWord (c + 12) (by decide +kernel) (by omega) fun _ h12 => ?_
  refine h12.push hc (pc := 0x4e04) [0x4e, 0x49] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x4e49 (c + 15) rfl (by omega) fun _ h15 => ?_
  refine h15.jump hc (pc := 0x4e07) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x4e49 (c + 23) rfl (by omega) fun _ h23 => ?_
  exact k _ h23

/-- The first delta query passes currency0 and the PositionManager's own
address to the common query encoder, keeping the second currency on the stack. -/
private theorem takePair_firstDeltaEntry {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected : U256} {S : List U256} {m : Memory} {G c : Nat}
    {P : Frame.Running → Prop} (hc : ctx.code = code)
    (h : Sh W s (currency0 :: currency1 :: selected :: 0x2b5 :: S) m G c)
    (gas : c + 56 ≤ G) (room : S.length + 16 < 1024)
    (k : ∀ s', Sh W s'
      (managerWord :: ctx.recipient.toU256 :: currency0 :: 0x4e08 :: currency0 :: 0x39bb ::
        selected :: currency0 :: 0x413e :: selected :: currency1 :: 0x2b5 :: 0x2b5 :: S)
      m G (c + 56) → Reach ⟨0x4e49, ctx, s'⟩ P) :
    Reach ⟨0x412c, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x412c) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x412d) 1 (S' := selected :: currency1 :: currency0 :: 0x2b5 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x412e) [0x41, 0x3e] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x413e (c + 7) rfl (by omega) fun _ h7 => ?_
  refine h7.push hc (pc := 0x4131) [0x02, 0xb5] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x2b5 (c + 10) rfl (by omega) fun _ h10 => ?_
  refine h10.swap hc (pc := 0x4134) 3 (S' := currency0 :: 0x413e :: selected :: currency1 :: 0x2b5 :: 0x2b5 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 13) (by omega) fun _ h13 => ?_
  refine h13.dup hc (pc := 0x4135) 2 (v := selected) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 16) (by omega) fun _ h16 => ?_
  refine h16.push hc (pc := 0x4136) [0x39, 0xbb] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x39bb (c + 19) rfl (by omega) fun _ h19 => ?_
  refine h19.dup hc (pc := 0x4139) 2 (v := currency0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.push hc (pc := 0x413a) [0x4d, 0xdd] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x4ddd (c + 25) rfl (by omega) fun _ h25 => ?_
  refine h25.jump hc (pc := 0x413d) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x4ddd (c + 33) rfl (by omega) fun _ h33 => ?_
  exact currencyDelta_enter hc h33 (by omega) (by simp only [List.length_cons]; omega) k

/-- The continuation after the first currency requests the second currency's
delta, using the same deployed helper and the final take return address. -/
private theorem takePair_secondDeltaEntry {ctx : CallContext} {s : Frame.State} {W : World}
    {currency selected : U256} {S : List U256} {m : Memory} {G c : Nat}
    {P : Frame.Running → Prop} (hc : ctx.code = code)
    (h : Sh W s (selected :: currency :: 0x2b5 :: 0x2b5 :: S) m G c)
    (gas : c + 41 ≤ G) (room : S.length + 16 < 1024)
    (k : ∀ s', Sh W s'
      (managerWord :: ctx.recipient.toU256 :: currency :: 0x4e08 :: currency :: 0x39bb ::
        selected :: currency :: 0x2b5 :: 0x2b5 :: S)
      m G (c + 41) → Reach ⟨0x4e49, ctx, s'⟩ P) :
    Reach ⟨0x413e, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x413e) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ h1 => ?_
  refine h1.push hc (pc := 0x413f) [0x39, 0xbb] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x39bb (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.dup hc (pc := 0x4142) 2 (v := currency) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.push hc (pc := 0x4143) [0x4d, 0xdd] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x4ddd (c + 10) rfl (by omega) fun _ h10 => ?_
  refine h10.jump hc (pc := 0x4146) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x4ddd (c + 18) rfl (by omega) fun _ entered => ?_
  exact currencyDelta_enter hc entered (by omega) (by simp only [List.length_cons]; omega) k

private theorem currencyDelta_hash {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 : U256} {S : List U256} {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (managerWord :: ctx.recipient.toU256 :: currency0 :: S) m G c)
    (size : m.size = 992) (gas : c + 98 ≤ G) (room : S.length + 9 < 1024)
    (k : ∀ s', Sh W s'
      (currencyDeltaKey ctx currency0 :: 0x24 :: managerWord :: 0x20 :: recipientMask :: S)
      (currencyDeltaScratch m ctx currency0) G (c + 98) → Reach ⟨0x4e64, ctx, s'⟩ P) :
    Reach ⟨0x4e49, ctx, s⟩ P := by
  have push0 := (forks_opcodes _ fork).1
  have shifts := (forks_opcodes _ fork).2
  let account := recipientTag ctx.recipient.toU256
  let currency := recipientTag currency0
  let accountMemory := m.write 0 account.toBytes
  let scratch := currencyDeltaScratch m ctx currency0
  have accountSize : accountMemory.size = 992 :=
    (size_mstore size (by decide) 0 account).trans (by decide)
  have scratchSize : scratch.size = 992 :=
    (size_mstore accountSize (by decide) 0x20 currency).trans (by decide)
  have storeAccount : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses m.size [(0, 32)]) - calculateMemoryGasCost m.size) = 3 := by
    rw [size]
    decide
  have storeCurrency : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses accountMemory.size [(0x20, 32)]) -
        calculateMemoryGasCost accountMemory.size) = 3 := by
    rw [accountSize]
    decide
  have hashIn : memorySizeAfterAccess scratch.size 0 64 = scratch.size := by
    rw [scratchSize]
    decide
  have accountWord : scratch.wordAt 0 = account :=
    (wordAt_mstore_ne accountMemory 0 0x20 currency (Or.inr (by decide))).trans
      (wordAt_mstore m 0 account)
  have currencyWord : scratch.wordAt 0x20 = currency :=
    wordAt_mstore accountMemory 0x20 currency
  have hashed : keccakBytes (Array.sliceD scratch.data 0 64 0) = currencyDeltaKey ctx currency0 :=
    twoWords_window scratch 0 account currency accountWord currencyWord
  refine h.jumpdest hc (pc := 0x4e49) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x4e4a) [0x01] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1 (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x4e4c) [0x01] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1 (c + 7) rfl (by omega) fun _ h7 => ?_
  refine h7.push hc (pc := 0x4e4e) [0xa0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xa0 (c + 10) rfl (by omega) fun _ h10 => ?_
  refine h10.shl hc (pc := 0x4e50) (nextAt_trie (by decide +kernel)) shifts
    (by omega) (by simp only [List.length_cons]; omega) 0x10000000000000000000000000000000000000000 (by decide +kernel) (c + 13) (by omega) fun _ h13 => ?_
  refine h13.bin hc (pc := 0x4e51) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) recipientMask (by decide +kernel) (c + 16) (by omega) fun _ h16 => ?_
  refine h16.dup hc (pc := 0x4e52) 0 (v := recipientMask) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 19) (by omega) fun _ h19 => ?_
  refine h19.swap hc (pc := 0x4e53) 3 (S' := currency0 :: recipientMask :: managerWord :: ctx.recipient.toU256 :: recipientMask :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.dup hc (pc := 0x4e54) 1 (v := recipientMask) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 25) (by omega) fun _ h25 => ?_
  refine h25.push hc (pc := 0x4e55) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x20 (c + 28) rfl (by omega) fun _ h28 => ?_
  refine h28.swap hc (pc := 0x4e57) 4 (S' := ctx.recipient.toU256 :: recipientMask :: currency0 :: recipientMask :: managerWord :: 0x20 :: recipientMask :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 31) (by omega) fun _ h31 => ?_
  refine h31.bin hc (pc := 0x4e58) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (recipientTag ctx.recipient.toU256) rfl (c + 34) (by omega) fun _ h34 => ?_
  refine h34.push0 hc (pc := 0x4e59) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 36) (by omega) fun _ h36 => ?_
  refine h36.mstore hc (pc := 0x4e5a) (nextAt_trie (by decide +kernel))
    storeAccount (by omega) (c + 39) (by omega) fun _ h39 => ?_
  refine h39.bin hc (pc := 0x4e5b) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (recipientTag currency0) rfl (c + 42) (by omega) fun _ h42 => ?_
  refine h42.dup hc (pc := 0x4e5c) 2 (v := 0x20) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 45) (by omega) fun _ h45 => ?_
  refine h45.mstore hc (pc := 0x4e5d) (nextAt_trie (by decide +kernel))
    storeCurrency (by omega) (c + 48) (by omega) fun _ h48 => ?_
  refine h48.push hc (pc := 0x4e5e) [0x24] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x24 (c + 51) rfl (by omega) fun _ h51 => ?_
  refine h51.push hc (pc := 0x4e60) [0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x40 (c + 54) rfl (by omega) fun _ h54 => ?_
  refine h54.push0 hc (pc := 0x4e62) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 56) (by omega) fun _ h56 => ?_
  refine h56.keccak hc (pc := 0x4e63) (k := 42) (nextAt_trie (by decide +kernel)) hashIn (by decide)
    (by omega) (by simp only [List.length_cons]; omega)
    (currencyDeltaKey ctx currency0) hashed (c + 98) (by omega) fun _ h98 => ?_
  exact k _ h98

/-- Encode the transient storage query and obtain the operands for the
deployed STATICCALL at `0x4e96`. The input and output windows both fit
inside the callback memory on either preceding subscriber path. -/
private theorem currencyDelta_prepare {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 : U256} {S : List U256} {m : Memory} {G c p : Nat}
    {P : Frame.Running → Prop} (hc : ctx.code = code)
    (h : Sh W s
      (currencyDeltaKey ctx currency0 :: 0x24 :: managerWord :: 0x20 :: recipientMask :: S)
      (currencyDeltaScratch m ctx currency0) G c)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320 ∨ p = 0x2a0 ∨ p = 0x340) (gas : c + 47 ≤ G) (room : S.length + 10 < 1024)
    (k : ∀ s' callMemory,
      callMemory.size = 992 → callMemory.wordAt 0x40 = p.toU256 →
      Array.sliceD callMemory.data p 36 0 =
        [0xf1, 0x35, 0xba, 0xaa] ++ (currencyDeltaKey ctx currency0).toBytes →
      Sh W s' ((G - (c + 47)).toU256 :: managerWord :: p.toU256 :: 0x24 ::
        p.toU256 :: 0x20 :: p.toU256 :: S) callMemory G (c + 47) →
      Reach ⟨0x4e96, ctx, s'⟩ P) :
    Reach ⟨0x4e64, ctx, s⟩ P := by
  let account := recipientTag ctx.recipient.toU256
  let currency := recipientTag currency0
  let accountMemory := m.write 0 account.toBytes
  let scratch := currencyDeltaScratch m ctx currency0
  let header := scratch.write p currencyDeltaSelector.toBytes
  let callMemory := header.write (p + 4) (currencyDeltaKey ctx currency0).toBytes
  have accountSize : accountMemory.size = 992 :=
    (size_mstore size (by decide) 0 account).trans (by decide)
  have scratchSize : scratch.size = 992 :=
    (size_mstore accountSize (by decide) 0x20 currency).trans (by decide)
  have scratchFree : scratch.wordAt 0x40 = p.toU256 :=
    (wordAt_mstore_ne accountMemory 0x40 0x20 currency (Or.inl (by decide))).trans
      ((wordAt_mstore_ne m 0x40 0 account (Or.inl (by decide))).trans free)
  have loadIn : memorySizeAfterAccess scratch.size 0x40 32 = scratch.size := by
    rw [scratchSize]
    decide
  have loadPointer : Bytes.toU256 (Array.sliceD scratch.data 0x40 32 0) = p.toU256 :=
    scratchFree
  have wordBase : p.toU256.toNat = p := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have wordEnd : (p + 4).toU256.toNat = p + 4 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have pointerAdd : p.toU256 + (0x4 : U256) = (p + 4).toU256 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide +kernel
  have headerInside : memorySizeAfterAccess 992 p 32 = 992 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have keyInside : memorySizeAfterAccess 992 (p + 4) 32 = 992 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have headerSize : header.size = 992 :=
    (size_mstore scratchSize (by decide) p currencyDeltaSelector).trans headerInside
  have callSize : callMemory.size = 992 :=
    (size_mstore headerSize (by decide) (p + 4) (currencyDeltaKey ctx currency0)).trans keyInside
  have storeSelector : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses scratch.size [(p.toU256.toNat, 32)]) -
        calculateMemoryGasCost scratch.size) = 3 := by
    rw [scratchSize, wordBase]
    simp only [memorySizeAfterAccesses, headerInside, Nat.sub_self]
    rfl
  have storeKey : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses header.size [((p + 4).toU256.toNat, 32)]) -
        calculateMemoryGasCost header.size) = 3 := by
    rw [headerSize, wordEnd]
    simp only [memorySizeAfterAccesses, keyInside, Nat.sub_self]
    rfl
  have selectorBytes : (callMemory.read p 4).1 = [0xf1, 0x35, 0xba, 0xaa] := by
    change ((header.write (p + 4) (currencyDeltaKey ctx currency0).toBytes).read p 4).1 = _
    rw [read_write_ne header p 4 (p + 4) _ (Or.inr (Nat.le_refl _))]
    exact (read_prefix_of_wordAt header p 4 currencyDeltaSelector (by decide)
      (wordAt_mstore scratch p currencyDeltaSelector)).trans (by decide +kernel)
  have keyBytes : (callMemory.read (p + 4) 32).1 = (currencyDeltaKey ctx currency0).toBytes := by
    rw [Memory.read_wordAt_bytes, show callMemory.wordAt (p + 4) = currencyDeltaKey ctx currency0
      from wordAt_mstore header (p + 4) (currencyDeltaKey ctx currency0)]
  have callFree : callMemory.wordAt 0x40 = p.toU256 := by
    have headerDisjoint : 0x40 + 32 ≤ p := by rcases pointer with rfl | rfl | rfl | rfl <;> decide
    have keyDisjoint : 0x40 + 32 ≤ p + 4 := by omega
    exact (wordAt_mstore_ne header 0x40 (p + 4) (currencyDeltaKey ctx currency0)
      (Or.inr keyDisjoint)).trans
      ((wordAt_mstore_ne scratch 0x40 p currencyDeltaSelector
        (Or.inr headerDisjoint)).trans scratchFree)
  have calldataEq : Array.sliceD callMemory.data p 36 0 =
      [0xf1, 0x35, 0xba, 0xaa] ++ (currencyDeltaKey ctx currency0).toBytes := by
    rw [← read_fst, Memory.read_append callMemory p 4 32, selectorBytes, keyBytes]
  refine h.push hc (pc := 0x4e64) [0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x40 (c + 3) rfl (by omega) fun _ h3 => ?_
  refine h3.mload hc (pc := 0x4e66) (nextAt_trie (by decide +kernel)) loadIn
    (by omega) (by simp only [List.length_cons]; omega) p.toU256 loadPointer (c + 6) (by omega) fun _ h6 => ?_
  refine h6.swap hc (pc := 0x4e67) 4 (S' := recipientMask :: (currencyDeltaKey ctx currency0) :: 0x24 :: managerWord :: 0x20 :: p.toU256 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 9) (by omega) fun _ h9 => ?_
  refine h9.dup hc (pc := 0x4e68) 5 (v := p.toU256) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 12) (by omega) fun _ h12 => ?_
  refine h12.swap hc (pc := 0x4e69) 3 (S' := managerWord :: recipientMask :: (currencyDeltaKey ctx currency0) :: 0x24 :: p.toU256 :: 0x20 :: p.toU256 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 15) (by omega) fun _ h15 => ?_
  refine h15.dup hc (pc := 0x4e6a) 4 (v := p.toU256) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 18) (by omega) fun _ h18 => ?_
  refine h18.swap hc (pc := 0x4e6b) 2 (S' := (currencyDeltaKey ctx currency0) :: managerWord :: recipientMask :: p.toU256 :: 0x24 :: p.toU256 :: 0x20 :: p.toU256 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 21) (by omega) fun _ h21 => ?_
  refine h21.push hc (pc := 0x4e6c) [0xf1, 0x35, 0xba, 0xaa, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    currencyDeltaSelector (c + 24) (by decide +kernel) (by omega) fun _ h24 => ?_
  refine h24.dup hc (pc := 0x4e8d) 4 (v := p.toU256) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 27) (by omega) fun _ h27 => ?_
  refine h27.mstore hc (pc := 0x4e8e) (nextAt_trie (by decide +kernel))
    storeSelector (by omega) (c + 30) (by omega) fun _ h30 => ?_
  have storedHeader := h30.mem_eq (show
      scratch.write p.toU256.toNat currencyDeltaSelector.toBytes = header by rw [wordBase])
  refine storedHeader.push hc (pc := 0x4e8f) [0x04] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x4 (c + 33) rfl (by omega) fun _ h33 => ?_
  refine h33.dup hc (pc := 0x4e91) 4 (v := p.toU256) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 36) (by omega) fun _ h36 => ?_
  refine h36.bin hc (pc := 0x4e92) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (p + 4).toU256 pointerAdd (c + 39) (by omega) fun _ h39 => ?_
  refine h39.mstore hc (pc := 0x4e93) (nextAt_trie (by decide +kernel))
    storeKey (by omega) (c + 42) (by omega) fun _ h42 => ?_
  have storedCall := h42.mem_eq (show
      header.write (p + 4).toU256.toNat (currencyDeltaKey ctx currency0).toBytes = callMemory by
    rw [wordEnd])
  refine storedCall.bin hc (pc := 0x4e94) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) managerWord (by decide +kernel) (c + 45) (by omega) fun _ h45 => ?_
  refine h45.gasop hc (pc := 0x4e95) (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 47) (by omega) fun _ h47 => ?_
  exact k _ callMemory callSize callFree calldataEq h47

/-- From the deployed two-take entry, the first PoolManager lookup
prepares the `exttload(bytes32)` selector and currency0's transient key. -/
theorem takePair_firstDeltaOperands {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected : U256} {S : List U256} {m : Memory} {G c p : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (currency0 :: currency1 :: selected :: 0x2b5 :: S) m G c)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 201 ≤ G)
    (room : S.length + 20 < 1024) :
    Reach ⟨0x412c, ctx, s⟩ fun r => r.pc = 0x4e96 ∧ r.context = ctx ∧
      ∃ callMemory, callMemory.size = 992 ∧ callMemory.wordAt 0x40 = p.toU256 ∧
        Array.sliceD callMemory.data p 36 0 =
          [0xf1, 0x35, 0xba, 0xaa] ++ (currencyDeltaKey ctx currency0).toBytes ∧
        Sh W r.state ((G - (c + 201)).toU256 :: managerWord :: p.toU256 :: 0x24 ::
          p.toU256 :: 0x20 :: p.toU256 :: 0x4e08 :: currency0 :: 0x39bb ::
          selected :: currency0 :: 0x413e :: selected :: currency1 :: 0x2b5 :: 0x2b5 :: S)
          callMemory G (c + 201) := by
  refine takePair_firstDeltaEntry hc h (by omega) (by omega) fun _ entered => ?_
  refine currencyDelta_hash hc fork entered size (by omega)
    (by simp only [List.length_cons]; omega) fun _ hashed => ?_
  have pointers : p = 0x280 ∨ p = 0x320 ∨ p = 0x2a0 ∨ p = 0x340 := by
    rcases pointer with rfl | rfl <;> decide
  refine currencyDelta_prepare hc hashed size free pointers (by omega)
    (by simp only [List.length_cons]; omega) fun _ callMemory callSize callFree calldataEq ready => ?_
  exact Reach.here ⟨rfl, rfl, callMemory, callSize, callFree, calldataEq, ready⟩

/-- The second PoolManager lookup uses currency1's transient key in the
same deployed STATICCALL, with the final return label in the caller stack. -/
theorem takePair_secondDeltaOperands {ctx : CallContext} {s : Frame.State} {W : World}
    {currency selected : U256} {S : List U256} {m : Memory} {G c p : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (selected :: currency :: 0x2b5 :: 0x2b5 :: S) m G c)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x2a0 ∨ p = 0x340) (gas : c + 186 ≤ G)
    (room : S.length + 20 < 1024) :
    Reach ⟨0x413e, ctx, s⟩ fun r => r.pc = 0x4e96 ∧ r.context = ctx ∧
      ∃ callMemory, callMemory.size = 992 ∧ callMemory.wordAt 0x40 = p.toU256 ∧
        Array.sliceD callMemory.data p 36 0 = [0xf1, 0x35, 0xba, 0xaa] ++ (currencyDeltaKey ctx currency).toBytes ∧
        Sh W r.state ((G - (c + 186)).toU256 :: managerWord :: p.toU256 :: 0x24 ::
          p.toU256 :: 0x20 :: p.toU256 :: 0x4e08 :: currency :: 0x39bb ::
          selected :: currency :: 0x2b5 :: 0x2b5 :: S) callMemory G (c + 186) := by
  refine takePair_secondDeltaEntry hc h (by omega) (by omega) fun _ entered => ?_
  refine currencyDelta_hash hc fork entered size (by omega)
    (by simp only [List.length_cons]; omega) fun _ hashed => ?_
  have pointers : p = 0x280 ∨ p = 0x320 ∨ p = 0x2a0 ∨ p = 0x340 := by
    rcases pointer with rfl | rfl <;> decide
  refine currencyDelta_prepare hc hashed size free pointers (by omega)
    (by simp only [List.length_cons]; omega) fun _ memory paid free payload ready => ?_
  exact Reach.here ⟨rfl, rfl, memory, paid, free, payload, ready⟩

/-- The prepared six operands open the static PoolManager query and retain
the caller's actual access charge and EIP-150 gas grant. -/
private theorem positionLookup_staticcall_step {ctx : CallContext} {W : World} {s : Frame.State}
    {m : Memory} {b : U256} {rest : List U256} {G c : Nat}
    (h : Sh W s ((G - c).toU256 :: managerWord :: b :: 0x24 :: b :: 0x20 :: rest) m G c)
    (hc : ctx.code = code) (hf : WalkRules ctx.block.fork)
    (hnd : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none)
    (depth : ctx.depthLeft ≠ 0)
    (hext : calculateMemoryGasCost (memorySizeAfterAccesses m.size
      [(b.toNat, U256.toNat 0x24), (b.toNat, U256.toNat 0x20)]) - calculateMemoryGasCost m.size = 0)
    (gas : c + 2600 ≤ G) (width : G < 2 ^ 256) :
    ∃ access, access ≤ 2600 ∧ step ⟨0x4e96, ctx, s⟩ = .ok (.spawn
      ⟨callMessage ctx (except64th (G - c - access)) 0 ctx.recipient managerWord.toAddress
          managerWord.toAddress true true (Array.sliceD m.data b.toNat (U256.toNat 0x24) 0)
          (W.state.get managerWord.toAddress).code false,
        callCheckpoint s managerWord.toAddress rest (except64th (G - c - access) + access)
          [(b.toNat, U256.toNat 0x24), (b.toNat, U256.toNat 0x20)]⟩
      ⟨.call b.toNat (U256.toNat 0x20), false⟩ 0x4e97) := by
  have decoded : NextOp.At ctx.code 0x4e96 (.message .staticcall) :=
    dec_next hc (nextAt_trie (by decide +kernel))
  let access := ctx.block.rules.gas.accessCost managerWord.toAddress s.accessedAddresses
  have bounded : access ≤ 2600 := by
    change ctx.block.rules.gas.accessCost managerWord.toAddress s.accessedAddresses ≤ 2600
    rw [show ctx.block.rules.gas = pragueGasSchedule from (forks_gas _ hf).1]
    exact accessCost_le_cold _ _
  have payable : access + 0 ≤ s.machine.gasLeft := by rw [h.gas]; omega
  have covered : s.machine.gasLeft ≤ ((G - c).toU256).toNat := by
    rw [h.gas, U256.toNat_toU256_of_lt (by omega)]
  have quoted : MessageCall.gasCostAndChildGas 0 ((G - c).toU256).toNat s.machine.gasLeft 0 access =
      (except64th (G - c - access) + access, except64th (G - c - access)) := by
    rw [callQuote_eq (cs := Gas.callStipend) covered payable, h.gas, Nat.sub_zero]
  have expansion : calculateMemoryGasCost (memorySizeAfterAccesses s.machine.memory.size
      [(b.toNat, U256.toNat 0x24), (b.toNat, U256.toNat 0x20)]) -
      calculateMemoryGasCost s.machine.memory.size = 0 := by
    rw [h.memory]
    exact hext
  have ordinary : getDelegatedCodeAddress (s.code managerWord.toAddress) = none := by
    change getDelegatedCodeAddress (s.world.state.get managerWord.toAddress).code = none
    rw [h.world]
    exact hnd
  have spawn := Forward.step_staticcall (r := ⟨0x4e96, ctx, s⟩) decoded (forks_gas _ hf).2
    (forks_access _ hf).2 h.stack ordinary depth expansion payable quoted
  dsimp only [Frame.State.code, Frame.State.account, Frame.State.state, Nat.add_zero] at spawn
  rw [h.memory, h.world] at spawn
  exact ⟨access, bounded, spawn⟩


/-- The first TAKE_PAIR currency query opens the concrete PoolManager
static child with the selector and the actual currency0 key. -/
theorem takePair_firstDeltaCall {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected : U256} {S : List U256} {m : Memory} {G c p : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (currency0 :: currency1 :: selected :: 0x2b5 :: S) m G c)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 2801 ≤ G)
    (width : G < 2 ^ 256) (room : S.length + 20 < 1024)
    (ordinary : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none)
    (depth : ctx.depthLeft ≠ 0) :
    Reach ⟨0x412c, ctx, s⟩ fun r => r.pc = 0x4e96 ∧ r.context = ctx ∧
      ∃ charge, charge ≤ 2600 ∧
        step r = .ok (.spawn
          ⟨callMessage ctx (except64th (G - (c + 201) - charge)) 0
              ctx.recipient managerWord.toAddress managerWord.toAddress true true
              ([0xf1, 0x35, 0xba, 0xaa] ++ (currencyDeltaKey ctx currency0).toBytes)
              (W.state.get managerWord.toAddress).code false,
            callCheckpoint r.state managerWord.toAddress
              (p.toU256 :: 0x4e08 :: currency0 :: 0x39bb :: selected :: currency0 ::
                0x413e :: selected :: currency1 :: 0x2b5 :: 0x2b5 :: S)
              (except64th (G - (c + 201) - charge) + charge) [(p, 36), (p, 32)]⟩
          ⟨.call p 32, false⟩ 0x4e97) := by
  have pointerNat : p.toU256.toNat = p := by rcases pointer with rfl | rfl <;> decide
  refine (takePair_firstDeltaOperands hc fork h size free pointer (by omega) room).mono ?_
  rintro ⟨pc, context, state⟩ ⟨atStaticcall, sameContext, callMemory, callSize, _, payload, ready⟩
  change pc = 0x4e96 at atStaticcall
  change context = ctx at sameContext
  subst pc
  subst context
  have expansion : calculateMemoryGasCost
      (memorySizeAfterAccesses callMemory.size [(p.toU256.toNat, (0x24 : U256).toNat),
        (p.toU256.toNat, (0x20 : U256).toNat)]) - calculateMemoryGasCost callMemory.size = 0 := by
    rw [callSize, pointerNat]
    rcases pointer with rfl | rfl <;> decide
  obtain ⟨charge, bounded, spawn⟩ :=
    positionLookup_staticcall_step ready hc fork ordinary depth expansion (by omega) width
  have window : Array.sliceD callMemory.data p.toU256.toNat (0x24 : U256).toNat 0 =
      [0xf1, 0x35, 0xba, 0xaa] ++ (currencyDeltaKey ctx currency0).toBytes := by
    rw [pointerNat]
    exact payload
  rw [window, pointerNat] at spawn
  exact ⟨rfl, rfl, charge, bounded, spawn⟩


/-- **The position manager's `exttload` query of the manager for `currency`'s delta**: a call
made in `ctx`, whose code ran, to the manager, on `exttload`'s call data for the delta's
transient key. -/
def ExttloadQuery (ctx : CallContext) (currency : U256) (made : Blanc.Chain.CallView.Call)
    (_inside : List Blanc.Chain.CallView.Item) : Prop :=
  made.caller = some ctx ∧ made.ranCode = true ∧
  made.message.context.recipient = managerWord.toAddress ∧
  made.message.context.calldata = [0xf1, 0x35, 0xba, 0xaa] ++ (currencyDeltaKey ctx currency).toBytes

/-- The lookup's recorded message and the absence of calls in its execution. -/
def ExttloadLeaf (ctx : CallContext) (currency : U256) (made : Blanc.Chain.CallView.Call)
    (inside : List Blanc.Chain.CallView.Item) : Prop :=
  ExttloadQuery ctx currency made inside ∧
    Blanc.Chain.CallView.CallsAre (Blanc.Chain.CallView.calls inside) []

/-- What a callback proof retains about each of its two transient reads. -/
structure QueryObservation where
  holds : CallContext → U256 → Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop
  of_leaf : ∀ {ctx currency made inside}, ExttloadLeaf ctx currency made inside →
    holds ctx currency made inside

/-- Keep the query message for consumers that only read its recipient and input. -/
def QueryObservation.message : QueryObservation := ⟨ExttloadQuery, fun h => h.1⟩

/-- Keep the message and the exact empty list inside the query. -/
def QueryObservation.leaf : QueryObservation := ⟨ExttloadLeaf, fun h => h⟩

/-- The lookup call, keeping the one call it makes. -/
private theorem currencyDelta_executeWithQueries (query : QueryObservation) {ctx : CallContext} {state : Frame.State} {W : World}
    {currency : U256} {tail : List U256} {callMemory : Memory} {G c p : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (ready : Sh W state ((G - c).toU256 :: managerWord :: p.toU256 :: 0x24 ::
      p.toU256 :: 0x20 :: p.toU256 :: 0x4e08 :: tail) callMemory G c)
    (callSize : callMemory.size = 992) (callFree : callMemory.wordAt 0x40 = p.toU256)
    (payload : Array.sliceD callMemory.data p 36 0 =
      [0xf1, 0x35, 0xba, 0xaa] ++ (currencyDeltaKey ctx currency).toBytes)
    (pointer : p = 0x280 ∨ p = 0x320 ∨ p = 0x2a0 ∨ p = 0x340)
    (gas : c + 3799 ≤ G) (width : G < 2 ^ 256) (tailRoom : tail.length + 10 < 1024)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (depth : ctx.depthLeft ≠ 0) :
    let delta := (W.transientStorage.getD managerWord.toAddress .empty).get (currencyDeltaKey ctx currency)
    ReachKeeps ⟨0x4e96, ctx, state⟩ (Blanc.Chain.CallView.CallsAre · [query.holds ctx currency]) fun r => r.pc = 0x4e08 ∧ r.context = ctx ∧
      managerWord.toAddress ∈ r.state.accessedAddresses ∧
      ∃ charge finalMemory, charge ≤ 2600 ∧ finalMemory.size = 992 ∧
        finalMemory.wordAt 0x40 = (p + 32).toU256 ∧
        Sh W r.state (delta :: tail) finalMemory G (c + 1104 + charge) := by
  have ordinary : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none := by
    rw [installed]
    have sizeDiffers : PoolManager.code.size ≠ eoaDelegatedCodeLength := by decide +kernel
    unfold getDelegatedCodeAddress
    exact ite_eq_right (fun designated => sizeDiffers designated.1)
  have nonnative : ∀ f, WalkRules f →
      ¬ (Fork.ruleSet f).isPrecompile managerWord.toAddress :=
    fun _ h => h.not_precompile (by decide +kernel)
  have notPrecompile : ¬ ctx.block.rules.isPrecompile managerWord.toAddress :=
    nonnative _ fork
  let key := currencyDeltaKey ctx currency
  let delta := (W.transientStorage.getD managerWord.toAddress .empty).get key
  let output := delta.toBytes
  let input : Bytes := [0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes
  have pointerNat : p.toU256.toNat = p := by rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have extension : memorySizeAfterAccesses 992 [(p, 36), (p, 32)] = 992 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have expansion : calculateMemoryGasCost
      (memorySizeAfterAccesses callMemory.size [(p.toU256.toNat, (0x24 : U256).toNat),
        (p.toU256.toNat, (0x20 : U256).toNat)]) - calculateMemoryGasCost callMemory.size = 0 := by
    rw [callSize, pointerNat]
    change calculateMemoryGasCost (memorySizeAfterAccesses 992 [(p, 36), (p, 32)]) -
      calculateMemoryGasCost 992 = 0
    rw [extension, Nat.sub_self]
  obtain ⟨charge, bounded, spawn⟩ :=
    positionLookup_staticcall_step ready hc fork ordinary depth expansion (by omega) width
  have window : Array.sliceD callMemory.data p.toU256.toNat (0x24 : U256).toNat 0 = input := by
    rw [pointerNat]
    exact payload
  rw [window, pointerNat] at spawn
  let remaining := G - c - charge
  let grant := except64th remaining
  let child : Frame :=
    ⟨callMessage ctx grant 0 ctx.recipient managerWord.toAddress managerWord.toAddress true true
      input (W.state.get managerWord.toAddress).code false,
      callCheckpoint state managerWord.toAddress (p.toU256 :: 0x4e08 :: tail) (grant + charge)
        [(p, 36), (p, 32)]⟩
  let pending : Pending := ⟨.call p 32, false⟩
  have spawning : step ⟨0x4e96, ctx, state⟩ = .ok (.spawn child pending 0x4e97) := spawn
  have enoughGrant : 859 ≤ child.message.gas := by
    have margin : 900 ≤ remaining := by dsimp only [remaining]; omega
    exact Nat.le_trans (by decide : 859 ≤ except64th 900) (except64th_mono margin)
  have installedAtChild : child.message.context.code = PoolManager.code := installed
  obtain ⟨running, out, meter, sub, trail, entered, childKeeps, settled⟩ :=
    PoolManager.GasUnlock.exttload_callKeeps (f := child) (key := key) rfl rfl notPrecompile
      installedAtChild fork rfl rfl enoughGrant
  have savedWorld : child.checkpoint.world = W := ready.world
  rw [savedWorld] at settled childKeeps
  obtain ⟨childRun, queryQuiet⟩ := childKeeps
  have savedStack : child.checkpoint.stack = p.toU256 :: 0x4e08 :: tail := rfl
  have savedSize : child.checkpoint.memory.size = 992 := by
    change memorySizeAfterAccesses state.machine.memory.size [(p, 36), (p, 32)] = 992
    rw [ready.memory, callSize, extension]
  have savedFree : child.checkpoint.memory.wordAt 0x40 = p.toU256 := by
    change state.machine.memory.wordAt 0x40 = p.toU256
    rw [ready.memory, callFree]
  let result : Frame.Result := .success output (grant - 859) meter W sub trail
  let resumed := resumedState ctx.block.rules pending child.checkpoint result
  have noStateGas : ctx.block.rules.stateGas = none := (forks_gas _ fork).2
  have fits : child.checkpoint.machine.stack.length < 1024 := by
    change child.checkpoint.stack.length < 1024
    rw [savedStack]
    simp only [List.length_cons]
    omega
  have resumedOK := resume_success ctx.block.rules pending child.checkpoint output (grant - 859)
    meter W sub trail fits (by rw [noStateGas]; intro impossible; cases impossible)
  have success : resumeCaller ctx.block.rules child pending (.ok result) = .ok resumed := by
    simp only [resumeCaller, show resume ctx.block.rules pending child.checkpoint result = _ from resumedOK]
    rfl
  have exitResult : settle child (.finished output out) = .ok result := settled
  have restart : resumeCaller ctx.block.rules child pending
      (.ok (.finished output out) >>= settle child) = .ok resumed := by
    change resumeCaller ctx.block.rules child pending (settle child (.finished output out)) = .ok resumed
    rw [exitResult]
    exact success
  have savedWarm : managerWord.toAddress ∈ child.checkpoint.accessedAddresses :=
    Std.HashSet.mem_insert.2 (Or.inl (by rfl))
  have resumedWarm : managerWord.toAddress ∈ resumed.accessedAddresses :=
    resume_accessedAddresses resumedOK savedWarm
  have charged : child.checkpoint.gasLeft + (grant - 859) = G - (c + charge + 859) := by
    change state.machine.gasLeft - (grant + charge) + (grant - 859) = _
    rw [ready.gas]
    have fitsGrant : grant ≤ remaining := except64th_le _
    change 859 ≤ grant at enoughGrant
    dsimp only [remaining] at fitsGrant
    omega
  have enoughReply : 245 ≤ child.checkpoint.gasLeft + (grant - 859) := by rw [charged]; omega
  obtain ⟨done, ⟨continuation⟩, atGuard, sameContext, decoded⟩ :=
    currencyDelta_reply32 hc fork savedStack savedSize savedFree pointer (U256.length_toBytes delta)
      success enoughReply tailRoom
  have newCost : child.checkpoint.gasLeft + (grant - 859) - 245 = G - (c + 1104 + charge) := by
    rw [charged]
    omega
  have beforeFits : memorySizeAfterAccess 992 p output.length = 992 := by
    rw [U256.length_toBytes delta]
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have copySize : (child.checkpoint.memory.write p output).size = 992 :=
    size_write_of_inside savedSize (by decide) p output beforeFits
  have finalSize : ((child.checkpoint.memory.write p output).write 0x40 (p + 32).toU256.toBytes).size = 992 :=
    (size_mstore copySize (by decide) 0x40 (p + 32).toU256).trans (by decide)
  have finalFree := wordAt_mstore (child.checkpoint.memory.write p output) 0x40 (p + 32).toU256
  have validRead := decoded.top_eq (U256.toU256_toBytes delta)
  refine ⟨done, .callRan spawning entered childRun restart continuation.1, ?_, atGuard, sameContext,
    continuation.1.warm resumedWarm, charge, _, bounded, finalSize, finalFree, validRead.regas (by omega) newCost⟩
  have calls := Blanc.Chain.CallView.calls_tried_callRan spawning entered childRun restart
    continuation.1
  rw [Blanc.Chain.CallView.calls_tried_callFree continuation.1 continuation.2] at calls
  show Blanc.Chain.CallView.CallsAre _ _
  rw [calls]
  exact ⟨query.of_leaf ⟨⟨rfl, rfl, rfl, rfl⟩, queryQuiet⟩, trivial⟩

theorem currencyDelta_executeKeeps {ctx : CallContext} {state : Frame.State} {W : World}
    {currency : U256} {tail : List U256} {callMemory : Memory} {G c p : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (ready : Sh W state ((G - c).toU256 :: managerWord :: p.toU256 :: 0x24 ::
      p.toU256 :: 0x20 :: p.toU256 :: 0x4e08 :: tail) callMemory G c)
    (callSize : callMemory.size = 992) (callFree : callMemory.wordAt 0x40 = p.toU256)
    (payload : Array.sliceD callMemory.data p 36 0 =
      [0xf1, 0x35, 0xba, 0xaa] ++ (currencyDeltaKey ctx currency).toBytes)
    (pointer : p = 0x280 ∨ p = 0x320 ∨ p = 0x2a0 ∨ p = 0x340)
    (gas : c + 3799 ≤ G) (width : G < 2 ^ 256) (tailRoom : tail.length + 10 < 1024)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (depth : ctx.depthLeft ≠ 0) :
    let delta := (W.transientStorage.getD managerWord.toAddress .empty).get (currencyDeltaKey ctx currency)
    ReachKeeps ⟨0x4e96, ctx, state⟩ (Blanc.Chain.CallView.CallsAre · [ExttloadQuery ctx currency]) fun r => r.pc = 0x4e08 ∧ r.context = ctx ∧
      managerWord.toAddress ∈ r.state.accessedAddresses ∧
      ∃ charge finalMemory, charge ≤ 2600 ∧ finalMemory.size = 992 ∧
        finalMemory.wordAt 0x40 = (p + 32).toU256 ∧
        Sh W r.state (delta :: tail) finalMemory G (c + 1104 + charge) :=
  currencyDelta_executeWithQueries .message (ctx := ctx) (state := state) (W := W) (currency := currency)
    (tail := tail) (callMemory := callMemory) (G := G) (c := c) (p := p) hc fork ready callSize callFree
    payload pointer gas width tailRoom installed depth

/-- Run the deployed PoolManager lookup from its prepared STATICCALL and
resume the PositionManager with the transient storage word. -/
private theorem currencyDelta_execute {ctx : CallContext} {state : Frame.State} {W : World}
    {currency : U256} {tail : List U256} {callMemory : Memory} {G c p : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (ready : Sh W state ((G - c).toU256 :: managerWord :: p.toU256 :: 0x24 ::
      p.toU256 :: 0x20 :: p.toU256 :: 0x4e08 :: tail) callMemory G c)
    (callSize : callMemory.size = 992) (callFree : callMemory.wordAt 0x40 = p.toU256)
    (payload : Array.sliceD callMemory.data p 36 0 =
      [0xf1, 0x35, 0xba, 0xaa] ++ (currencyDeltaKey ctx currency).toBytes)
    (pointer : p = 0x280 ∨ p = 0x320 ∨ p = 0x2a0 ∨ p = 0x340)
    (gas : c + 3799 ≤ G) (width : G < 2 ^ 256) (tailRoom : tail.length + 10 < 1024)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (depth : ctx.depthLeft ≠ 0) :
    let delta := (W.transientStorage.getD managerWord.toAddress .empty).get (currencyDeltaKey ctx currency)
    ReachAny ⟨0x4e96, ctx, state⟩ fun r => r.pc = 0x4e08 ∧ r.context = ctx ∧
      managerWord.toAddress ∈ r.state.accessedAddresses ∧
      ∃ charge finalMemory, charge ≤ 2600 ∧ finalMemory.size = 992 ∧
        finalMemory.wordAt 0x40 = (p + 32).toU256 ∧
        Sh W r.state (delta :: tail) finalMemory G (c + 1104 + charge) :=
  (currencyDelta_executeKeeps hc fork ready callSize callFree payload pointer gas width tailRoom
    installed depth).any

/-- `takePair_firstDeltaRoundTrip`, keeping its one call: the `exttload` query. -/
private theorem takePair_firstDeltaRoundTripWithQueries (query : QueryObservation) {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected : U256} {S : List U256} {m : Memory} {G c p : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (currency0 :: currency1 :: selected :: 0x2b5 :: S) m G c)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 4000 ≤ G)
    (width : G < 2 ^ 256) (room : S.length + 20 < 1024)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (depth : ctx.depthLeft ≠ 0) :
    let delta := (W.transientStorage.getD managerWord.toAddress .empty).get (currencyDeltaKey ctx currency0)
    ReachKeeps ⟨0x412c, ctx, s⟩ (Blanc.Chain.CallView.CallsAre · [query.holds ctx currency0]) fun r => r.pc = 0x4e08 ∧ r.context = ctx ∧
      managerWord.toAddress ∈ r.state.accessedAddresses ∧
      ∃ charge finalMemory, charge ≤ 2600 ∧ finalMemory.size = 992 ∧
        finalMemory.wordAt 0x40 = (p + 32).toU256 ∧
        Sh W r.state (delta :: currency0 :: 0x39bb :: selected :: currency0 ::
          0x413e :: selected :: currency1 :: 0x2b5 :: 0x2b5 :: S)
          finalMemory G (c + 1305 + charge) := by
  have pointers : p = 0x280 ∨ p = 0x320 ∨ p = 0x2a0 ∨ p = 0x340 := by
    rcases pointer with rfl | rfl <;> decide
  refine (takePair_firstDeltaOperands hc fork h size free pointer (by omega) room).keeps.transAre ?_
  rintro ⟨pc, context, state⟩ ⟨atCall, sameContext, callMemory, callSize, callFree, payload, ready⟩
  change pc = 0x4e96 at atCall
  change context = ctx at sameContext
  subst pc
  subst context
  exact currencyDelta_executeWithQueries query hc fork ready callSize callFree payload pointers
    (by omega) width (by simp only [List.length_cons]; omega) installed depth

theorem takePair_firstDeltaRoundTripKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected : U256} {S : List U256} {m : Memory} {G c p : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (currency0 :: currency1 :: selected :: 0x2b5 :: S) m G c)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 4000 ≤ G)
    (width : G < 2 ^ 256) (room : S.length + 20 < 1024)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (depth : ctx.depthLeft ≠ 0) :
    let delta := (W.transientStorage.getD managerWord.toAddress .empty).get (currencyDeltaKey ctx currency0)
    ReachKeeps ⟨0x412c, ctx, s⟩ (Blanc.Chain.CallView.CallsAre · [ExttloadQuery ctx currency0]) fun r => r.pc = 0x4e08 ∧ r.context = ctx ∧
      managerWord.toAddress ∈ r.state.accessedAddresses ∧
      ∃ charge finalMemory, charge ≤ 2600 ∧ finalMemory.size = 992 ∧
        finalMemory.wordAt 0x40 = (p + 32).toU256 ∧
        Sh W r.state (delta :: currency0 :: 0x39bb :: selected :: currency0 ::
          0x413e :: selected :: currency1 :: 0x2b5 :: 0x2b5 :: S)
          finalMemory G (c + 1305 + charge) :=
  takePair_firstDeltaRoundTripWithQueries .message (ctx := ctx) (s := s) (W := W)
    (currency0 := currency0) (currency1 := currency1) (selected := selected) (S := S) (m := m) (G := G)
    (c := c) (p := p) hc fork h size free pointer gas width room installed depth

/-- The first lookup actually runs the deployed PoolManager code and
resumes the PositionManager's signed guard with the stored delta. -/
theorem takePair_firstDeltaRoundTrip {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected : U256} {S : List U256} {m : Memory} {G c p : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (currency0 :: currency1 :: selected :: 0x2b5 :: S) m G c)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 4000 ≤ G)
    (width : G < 2 ^ 256) (room : S.length + 20 < 1024)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (depth : ctx.depthLeft ≠ 0) :
    let delta := (W.transientStorage.getD managerWord.toAddress .empty).get (currencyDeltaKey ctx currency0)
    ReachAny ⟨0x412c, ctx, s⟩ fun r => r.pc = 0x4e08 ∧ r.context = ctx ∧
      managerWord.toAddress ∈ r.state.accessedAddresses ∧
      ∃ charge finalMemory, charge ≤ 2600 ∧ finalMemory.size = 992 ∧
        finalMemory.wordAt 0x40 = (p + 32).toU256 ∧
        Sh W r.state (delta :: currency0 :: 0x39bb :: selected :: currency0 ::
          0x413e :: selected :: currency1 :: 0x2b5 :: 0x2b5 :: S)
          finalMemory G (c + 1305 + charge) :=
  (takePair_firstDeltaRoundTripKeeps hc fork h size free pointer gas width room installed depth).any

/-- `takePair_secondDeltaRoundTrip`, keeping its one call: the `exttload` query. -/
private theorem takePair_secondDeltaRoundTripWithQueries (query : QueryObservation) {ctx : CallContext} {s : Frame.State} {W : World}
    {currency selected : U256} {S : List U256} {m : Memory} {G c p : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (selected :: currency :: 0x2b5 :: 0x2b5 :: S) m G c)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x2a0 ∨ p = 0x340) (gas : c + 3985 ≤ G)
    (width : G < 2 ^ 256) (room : S.length + 20 < 1024)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (depth : ctx.depthLeft ≠ 0) :
    let delta := (W.transientStorage.getD managerWord.toAddress .empty).get (currencyDeltaKey ctx currency)
    ReachKeeps ⟨0x413e, ctx, s⟩ (Blanc.Chain.CallView.CallsAre · [query.holds ctx currency]) fun r => r.pc = 0x4e08 ∧ r.context = ctx ∧
      managerWord.toAddress ∈ r.state.accessedAddresses ∧
      ∃ charge finalMemory, charge ≤ 2600 ∧ finalMemory.size = 992 ∧
        finalMemory.wordAt 0x40 = (p + 32).toU256 ∧
        Sh W r.state (delta :: currency :: 0x39bb :: selected :: currency :: 0x2b5 :: 0x2b5 :: S)
          finalMemory G (c + 1290 + charge) := by
  have pointers : p = 0x280 ∨ p = 0x320 ∨ p = 0x2a0 ∨ p = 0x340 := by
    rcases pointer with rfl | rfl <;> decide
  refine (takePair_secondDeltaOperands hc fork h size free pointer (by omega) room).keeps.transAre ?_
  rintro ⟨pc, context, state⟩ ⟨atCall, sameContext, callMemory, callSize, callFree, payload, ready⟩
  change pc = 0x4e96 at atCall
  change context = ctx at sameContext
  subst pc
  subst context
  exact currencyDelta_executeWithQueries query hc fork ready callSize callFree payload pointers
    (by omega) width (by simp only [List.length_cons]; omega) installed depth

theorem takePair_secondDeltaRoundTripKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {currency selected : U256} {S : List U256} {m : Memory} {G c p : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (selected :: currency :: 0x2b5 :: 0x2b5 :: S) m G c)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x2a0 ∨ p = 0x340) (gas : c + 3985 ≤ G)
    (width : G < 2 ^ 256) (room : S.length + 20 < 1024)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (depth : ctx.depthLeft ≠ 0) :
    let delta := (W.transientStorage.getD managerWord.toAddress .empty).get (currencyDeltaKey ctx currency)
    ReachKeeps ⟨0x413e, ctx, s⟩ (Blanc.Chain.CallView.CallsAre · [ExttloadQuery ctx currency]) fun r => r.pc = 0x4e08 ∧ r.context = ctx ∧
      managerWord.toAddress ∈ r.state.accessedAddresses ∧
      ∃ charge finalMemory, charge ≤ 2600 ∧ finalMemory.size = 992 ∧
        finalMemory.wordAt 0x40 = (p + 32).toU256 ∧
        Sh W r.state (delta :: currency :: 0x39bb :: selected :: currency :: 0x2b5 :: 0x2b5 :: S)
          finalMemory G (c + 1290 + charge) :=
  takePair_secondDeltaRoundTripWithQueries .message (ctx := ctx) (s := s) (W := W) (currency := currency)
    (selected := selected) (S := S) (m := m) (G := G) (c := c) (p := p) hc fork h size free pointer gas
    width room installed depth

/-- Execute the lookup for the second currency from the continuation after
the first take. The returned word is ready for the same signed guard. -/
theorem takePair_secondDeltaRoundTrip {ctx : CallContext} {s : Frame.State} {W : World}
    {currency selected : U256} {S : List U256} {m : Memory} {G c p : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (selected :: currency :: 0x2b5 :: 0x2b5 :: S) m G c)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x2a0 ∨ p = 0x340) (gas : c + 3985 ≤ G)
    (width : G < 2 ^ 256) (room : S.length + 20 < 1024)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (depth : ctx.depthLeft ≠ 0) :
    let delta := (W.transientStorage.getD managerWord.toAddress .empty).get (currencyDeltaKey ctx currency)
    ReachAny ⟨0x413e, ctx, s⟩ fun r => r.pc = 0x4e08 ∧ r.context = ctx ∧
      managerWord.toAddress ∈ r.state.accessedAddresses ∧
      ∃ charge finalMemory, charge ≤ 2600 ∧ finalMemory.size = 992 ∧
        finalMemory.wordAt 0x40 = (p + 32).toU256 ∧
        Sh W r.state (delta :: currency :: 0x39bb :: selected :: currency :: 0x2b5 :: 0x2b5 :: S)
          finalMemory G (c + 1290 + charge) :=
  (takePair_secondDeltaRoundTripKeeps hc fork h size free pointer gas width room installed depth).any

/-- The nonnegative delta branch passes the queried amount to the common
take helper without modifying the caller's memory or world. -/
theorem currencyDelta_nonnegative {ctx : CallContext} {s : Frame.State} {W : World}
    {delta currency : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (delta :: currency :: 0x39bb :: S) m G c)
    (nonnegative : 0 ≤ delta.toInt) (gas : c + 38 ≤ G) (room : S.length + 6 < 1024) :
    Reach ⟨0x4e08, ctx, s⟩ fun r => r.pc = 0x39bb ∧ r.context = ctx ∧
      Sh W r.state (delta :: S) m G (c + 38) := by
  have signedZero : (0 : U256).toInt = 0 := by decide +kernel
  have test : U256.sltCheck delta 0 = 0 :=
    U256.sltCheck_eq_zero_iff.mpr (by rw [signedZero]; omega)
  refine h.jumpdest hc (pc := 0x4e08) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x4e09) 0 (S' := currency :: delta :: 0x39bb :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push0 hc (pc := 0x4e0a) (by decide) (nextAt_trie (by decide +kernel))
    (forks_opcodes _ fork).1 (by omega) (by simp only [List.length_cons]; omega)
    (c + 6) (by omega) fun _ h6 => ?_
  refine h6.dup hc (pc := 0x4e0b) 2 (v := delta) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 9) (by omega) fun _ h9 => ?_
  refine h9.bin hc (pc := 0x4e0c) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0 test (c + 12) (by omega) fun _ h12 => ?_
  refine h12.push hc (pc := 0x4e0d) [0x4e, 0x14] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x4e14 (c + 15) rfl
    (by omega) fun _ h15 => ?_
  refine h15.jumpi_fall hc (pc := 0x4e10) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 25) (by omega) fun _ h25 => ?_
  refine h25.pop hc (pc := 0x4e11) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 27) (by omega) fun _ h27 => ?_
  refine h27.swap hc (pc := 0x4e12) 0 (S' := 0x39bb :: delta :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 30) (by omega) fun _ h30 => ?_
  refine h30.jump hc (pc := 0x4e13) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x39bb (c + 38) rfl (by omega) fun _ returned => ?_
  exact Reach.here ⟨rfl, rfl, returned⟩

/-- Arrange the take arguments and form the deployed zero-amount test. -/
private theorem takePair_testAmount {ctx : CallContext} {s : Frame.State} {W : World}
    {delta currency selected ret : U256} {S : List U256} {m : Memory} {G c : Nat}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (delta :: selected :: currency :: ret :: S) m G c)
    (gas : c + 31 ≤ G) (room : S.length + 7 < 1024)
    (k : ∀ t, Sh W t (0x3e01 :: U256.eqCheck delta 0 :: delta :: currency :: selected :: ret :: S)
      m G (c + 31) → Reach ⟨0x3ed2, ctx, t⟩ P) :
    Reach ⟨0x39bb, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x39bb) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x39bc) 1 (S' := currency :: selected :: delta :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.push hc (pc := 0x39bd) [0x3e, 0xca] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x3eca (c + 7) rfl
    (by omega) fun _ h7 => ?_
  refine h7.jump hc (pc := 0x39c0) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x3eca (c + 15) rfl (by omega) fun _ h15 => ?_
  refine h15.jumpdest hc (pc := 0x3eca) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 16) (by omega) fun _ h16 => ?_
  refine h16.swap hc (pc := 0x3ecb) 0 (S' := selected :: currency :: delta :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 19) (by omega) fun _ h19 => ?_
  refine h19.swap hc (pc := 0x3ecc) 1 (S' := delta :: currency :: selected :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.dup hc (pc := 0x3ecd) 0 (v := delta) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 25) (by omega) fun _ h25 => ?_
  refine h25.un hc (pc := 0x3ece) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (U256.eqCheck delta 0) rfl
    (c + 28) (by omega) fun _ h28 => ?_
  exact h28.push hc (pc := 0x3ecf) [0x3e, 0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega) 0x3e01 (c + 31) rfl
    (by omega) k

/-- A nonzero delta reaches the concrete manager code check and explicit
take on the falling branch of the zero-amount test. -/
theorem takePair_nonzeroDelta {ctx : CallContext} {s : Frame.State} {W : World}
    {delta currency selected ret : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (h : Sh W s (delta :: selected :: currency :: ret :: S) m G c)
    (nonzero : delta ≠ 0) (gas : c + 41 ≤ G) (room : S.length + 7 < 1024) :
    Reach ⟨0x39bb, ctx, s⟩ fun r => r.pc = 0x3ed3 ∧ r.context = ctx ∧
      Sh W r.state (delta :: currency :: selected :: ret :: S) m G (c + 41) := by
  refine takePair_testAmount hc h (by omega) room fun _ tested => ?_
  have miss := U256.eqCheck_eq_zero_iff.mpr nonzero
  exact (tested.snd_eq miss).jumpi_fall hc (pc := 0x3ed2) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 41) (by omega) fun _ ready => Reach.here ⟨rfl, rfl, ready⟩

/-- Zero credit skips the PoolManager take, returning to the supplied
bytecode continuation for either currency. -/
theorem takePair_zeroDelta {ctx : CallContext} {s : Frame.State} {W : World}
    {currency selected ret : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (h : Sh W s (0 :: selected :: currency :: ret :: S) m G c)
    (dest : jumpdestOk code ret.toNat = true) (gas : c + 56 ≤ G) (room : S.length + 7 < 1024) :
    Reach ⟨0x39bb, ctx, s⟩ fun r => r.pc = ret.toNat ∧ r.context = ctx ∧
      Sh W r.state S m G (c + 56) := by
  refine takePair_testAmount hc h (by omega) room fun _ tested => ?_
  have h31 := tested.snd_eq (show U256.eqCheck 0 0 = 1 by decide +kernel)
  refine h31.jumpi_taken hc (pc := 0x3ed2) (jumpAt_trie (by decide +kernel)) (by decide)
    (by decide +kernel) (by omega) 0x3e01 (c + 41) rfl (by omega) fun _ h41 => ?_
  refine h41.jumpdest hc (pc := 0x3e01) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 42) (by omega) fun _ h42 => ?_
  refine h42.pop hc (pc := 0x3e02) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 44) (by omega) fun _ h44 => ?_
  refine h44.pop hc (pc := 0x3e03) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 46) (by omega) fun _ h46 => ?_
  refine h46.pop hc (pc := 0x3e04) (nextAt_trie (by decide +kernel)) (by omega)
    (c + 48) (by omega) fun _ h48 => ?_
  refine h48.jump hc (pc := 0x3e05) (jumpAt_trie (by decide +kernel)) dest
    (by omega) ret.toNat (c + 56) rfl (by omega) fun _ returned => ?_
  exact Reach.here ⟨rfl, rfl, returned⟩


/-- Prepare the concrete PoolManager code-size check. -/
private theorem takePair_checkAccount {ctx : CallContext} {s : Frame.State} {W : World}
    {delta currency selected ret : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (shl : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (delta :: currency :: selected :: ret :: S) m G c)
    (gas : c + 24 ≤ G) (room : S.length + 7 < 1024) :
    Reach ⟨0x3ed3, ctx, s⟩ fun r => r.pc = 0x3efe ∧ r.context = ctx ∧
      Sh W r.state (managerWord :: managerWord :: delta :: currency :: selected :: ret :: S)
        m G (c + 24) := by
  refine h.push hc (pc := 0x3ed3) [0x01] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1 (c + 3) rfl (by omega) fun _ h3 => ?_
  refine h3.push hc (pc := 0x3ed5) [0x01] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1 (c + 6) rfl (by omega) fun _ h6 => ?_
  refine h6.push hc (pc := 0x3ed7) [0xa0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xa0 (c + 9) rfl (by omega) fun _ h9 => ?_
  refine h9.shl hc (pc := 0x3ed9) (nextAt_trie (by decide +kernel)) shl
    (by omega) (by simp only [List.length_cons]; omega) (0x10000000000000000000000000000000000000000 : U256) (by decide +kernel) (c + 12) (by omega) fun _ h12 => ?_
  refine h12.bin hc (pc := 0x3eda) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) recipientMask (by decide +kernel) (c + 15) (by omega) fun _ h15 => ?_
  refine h15.push hc (pc := 0x3edb) [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x44, 0x4c, 0x5d, 0xc7, 0x5c, 0xb3, 0x58, 0x38, 0x0d, 0x2e, 0x3d, 0xe0, 0x8a, 0x90] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    managerWord (c + 18) (by decide +kernel) (by omega) fun _ h18 => ?_
  refine h18.bin hc (pc := 0x3efc) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) managerWord (by decide +kernel) (c + 21) (by omega) fun _ h21 => ?_
  refine h21.dup hc (pc := 0x3efd) 0 (v := managerWord) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 24) (by omega) fun _ h24 => ?_
  exact Reach.here ⟨rfl, rfl, h24⟩


private theorem takeCodeSize {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (managerWord :: S) m G (c + 24))
    (gas : c + 124 ≤ G) (room : S.length < 1024)
    (warm : managerWord.toAddress ∈ s.accessedAddresses)
    (k : ∀ t, Sh W t ((W.state.get managerWord.toAddress).code.size.toU256 :: S)
      m G (c + 124) → Reach ⟨0x3eff, ctx, t⟩ P) :
    Reach ⟨0x3efe, ctx, s⟩ P := by
  have decoded : NextOp.At ctx.code 0x3efe (.plain .extcodesize) :=
    dec_plain hc (nextAt_trie (by decide +kernel))
  have enough : 100 ≤ s.machine.gasLeft := by rw [h.gas]; omega
  refine Reach.next (positionCodeSizeWarmStep decoded fork h.stack room enough warm)
    (k _ ⟨?_, h.memory, ?_, by omega, h.world⟩)
  · change (s.world.state.get managerWord.toAddress).code.size.toU256 :: S = _
    rw [h.world]
  · change s.machine.gasLeft - 100 = _
    rw [h.gas]
    omega

private def takeSelector : U256 :=
  0x0b0d9c0900000000000000000000000000000000000000000000000000000000

/-- With PoolManager code present, encode the deployed 100-byte take input
without expanding memory and supply all remaining gas to the CALL. -/
private theorem takePair_encode {ctx : CallContext} {s : Frame.State} {W : World}
    {delta currency selected ret : U256} {S : List U256} {m : Memory} {G c q : Nat}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (managerWord :: managerWord :: delta :: currency :: selected :: ret :: S)
      m G (c + 24))
    (warm : managerWord.toAddress ∈ s.accessedAddresses)
    (present : (W.state.get managerWord.toAddress).code.size.toU256 ≠ 0)
    (size : m.size = 992) (free : m.wordAt 0x40 = q.toU256)
    (pointer : q = 0x2a0 ∨ q = 0x340 ∨ q = 0x2c0 ∨ q = 0x360)
    (gas : c + 249 ≤ G) (room : S.length + 16 < 1024)
    (k : ∀ t takeMemory, takeMemory.size = 992 → takeMemory.wordAt 0x40 = q.toU256 →
      Array.sliceD takeMemory.data q 100 0 =
        [0x0b, 0x0d, 0x9c, 0x09] ++ (recipientTag currency).toBytes ++
          (recipientTag selected).toBytes ++ delta.toBytes →
      Sh W t ((G - (c + 249)).toU256 :: managerWord :: 0 :: q.toU256 :: 100 ::
        q.toU256 :: 0 :: q.toU256 :: ret :: S) takeMemory G (c + 249) →
      Reach ⟨0x3f51, ctx, t⟩ P) :
    Reach ⟨0x3efe, ctx, s⟩ P := by
  obtain ⟨push0, shl⟩ := forks_opcodes _ fork
  let takeHeader := m.write q takeSelector.toBytes
  let takeCurrency := takeHeader.write (q + 4) (recipientTag currency).toBytes
  let takeRecipient := takeCurrency.write (q + 36) (recipientTag selected).toBytes
  let takeMemory := takeRecipient.write (q + 68) delta.toBytes
  have loadIn : memorySizeAfterAccess m.size 0x40 32 = m.size := by rw [size]; decide
  have loadPointer : Bytes.toU256 (Array.sliceD m.data 0x40 32 0) = q.toU256 := free
  have wordBase : q.toU256.toNat = q := by rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have wordCurrency : (q + 4).toU256.toNat = q + 4 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have wordRecipient : (q + 36).toU256.toNat = q + 36 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have wordAmount : (q + 68).toU256.toNat = q + 68 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have addCurrency : q.toU256 + 4 = (q + 4).toU256 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide +kernel
  have addRecipient : q.toU256 + 0x24 = (q + 36).toU256 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide +kernel
  have addAmount : q.toU256 + 0x44 = (q + 68).toU256 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide +kernel
  have headerInside : memorySizeAfterAccess 992 q 32 = 992 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have currencyInside : memorySizeAfterAccess 992 (q + 4) 32 = 992 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have recipientInside : memorySizeAfterAccess 992 (q + 36) 32 = 992 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have amountInside : memorySizeAfterAccess 992 (q + 68) 32 = 992 := by
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have headerSize : takeHeader.size = 992 :=
    (size_mstore size (by decide) q takeSelector).trans headerInside
  have currencySize : takeCurrency.size = 992 :=
    (size_mstore headerSize (by decide) (q + 4) (recipientTag currency)).trans currencyInside
  have recipientSize : takeRecipient.size = 992 :=
    (size_mstore currencySize (by decide) (q + 36) (recipientTag selected)).trans recipientInside
  have memorySize : takeMemory.size = 992 :=
    (size_mstore recipientSize (by decide) (q + 68) delta).trans amountInside
  have storeHeader : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses m.size [(q.toU256.toNat, 32)]) -
        calculateMemoryGasCost m.size) = 3 := by
    rw [size, wordBase]
    simp only [memorySizeAfterAccesses, headerInside, Nat.sub_self]
    rfl
  have storeCurrency : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses takeHeader.size [((q + 4).toU256.toNat, 32)]) -
        calculateMemoryGasCost takeHeader.size) = 3 := by
    rw [headerSize, wordCurrency]
    simp only [memorySizeAfterAccesses, currencyInside, Nat.sub_self]
    rfl
  have storeRecipient : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses takeCurrency.size [((q + 36).toU256.toNat, 32)]) -
        calculateMemoryGasCost takeCurrency.size) = 3 := by
    rw [currencySize, wordRecipient]
    simp only [memorySizeAfterAccesses, recipientInside, Nat.sub_self]
    rfl
  have storeAmount : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses takeRecipient.size [((q + 68).toU256.toNat, 32)]) -
        calculateMemoryGasCost takeRecipient.size) = 3 := by
    rw [recipientSize, wordAmount]
    simp only [memorySizeAfterAccesses, amountInside, Nat.sub_self]
    rfl
  have freeBelow : 0x40 + 32 ≤ q := by rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have memoryFree : takeMemory.wordAt 0x40 = q.toU256 := by
    change (takeRecipient.write (q + 68) delta.toBytes).wordAt 0x40 = _
    rw [wordAt_mstore_ne takeRecipient 0x40 (q + 68) delta (Or.inr (by omega))]
    change (takeCurrency.write (q + 36) (recipientTag selected).toBytes).wordAt 0x40 = _
    rw [wordAt_mstore_ne takeCurrency 0x40 (q + 36) (recipientTag selected) (Or.inr (by omega))]
    change (takeHeader.write (q + 4) (recipientTag currency).toBytes).wordAt 0x40 = _
    rw [wordAt_mstore_ne takeHeader 0x40 (q + 4) (recipientTag currency) (Or.inr (by omega))]
    change (m.write q takeSelector.toBytes).wordAt 0x40 = _
    rw [wordAt_mstore_ne m 0x40 q takeSelector (Or.inr freeBelow)]
    exact free
  have selectorBytes : (takeMemory.read q 4).1 = [0x0b, 0x0d, 0x9c, 0x09] := by
    change ((takeRecipient.write (q + 68) delta.toBytes).read q 4).1 = _
    rw [read_write_ne takeRecipient q 4 (q + 68) _ (Or.inr (by omega))]
    change ((takeCurrency.write (q + 36) (recipientTag selected).toBytes).read q 4).1 = _
    rw [read_write_ne takeCurrency q 4 (q + 36) _ (Or.inr (by omega))]
    change ((takeHeader.write (q + 4) (recipientTag currency).toBytes).read q 4).1 = _
    rw [read_write_ne takeHeader q 4 (q + 4) _ (Or.inr (Nat.le_refl _))]
    exact (read_prefix_of_wordAt takeHeader q 4 takeSelector (by decide)
      (wordAt_mstore m q takeSelector)).trans (by decide +kernel)
  have currencyBytes : (takeMemory.read (q + 4) 32).1 = (recipientTag currency).toBytes := by
    change ((takeRecipient.write (q + 68) delta.toBytes).read (q + 4) 32).1 = _
    rw [read_write_ne takeRecipient (q + 4) 32 (q + 68) _ (Or.inr (by omega))]
    change ((takeCurrency.write (q + 36) (recipientTag selected).toBytes).read (q + 4) 32).1 = _
    rw [read_write_ne takeCurrency (q + 4) 32 (q + 36) _ (Or.inr (by omega))]
    rw [Memory.read_wordAt_bytes, show takeCurrency.wordAt (q + 4) = recipientTag currency from
      wordAt_mstore takeHeader (q + 4) (recipientTag currency)]
  have recipientBytes : (takeMemory.read (q + 36) 32).1 = (recipientTag selected).toBytes := by
    change ((takeRecipient.write (q + 68) delta.toBytes).read (q + 36) 32).1 = _
    rw [read_write_ne takeRecipient (q + 36) 32 (q + 68) _ (Or.inr (by omega))]
    rw [Memory.read_wordAt_bytes, show takeRecipient.wordAt (q + 36) = recipientTag selected from
      wordAt_mstore takeCurrency (q + 36) (recipientTag selected)]
  have amountBytes : (takeMemory.read (q + 68) 32).1 = delta.toBytes := by
    rw [Memory.read_wordAt_bytes, show takeMemory.wordAt (q + 68) = delta from
      wordAt_mstore takeRecipient (q + 68) delta]
  have payload : Array.sliceD takeMemory.data q 100 0 =
      [0x0b, 0x0d, 0x9c, 0x09] ++ (recipientTag currency).toBytes ++
        (recipientTag selected).toBytes ++ delta.toBytes := by
    rw [← read_fst, Memory.read_append takeMemory q 68 32,
      Memory.read_append takeMemory q 36 32, Memory.read_append takeMemory q 4 32,
      selectorBytes, currencyBytes, recipientBytes, amountBytes]
  refine takeCodeSize hc fork h (by omega) (by simp only [List.length_cons]; omega) warm
    fun _ h124 => ?_
  refine h124.un hc (pc := 0x3eff) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0 (by rw [U256.eqCheck, ite_eq_right present]) (c + 127) (by omega) fun _ h127 => ?_
  refine h127.push hc (pc := 0x3f00) [0x02, 0xa6] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x2a6 (c + 130) rfl (by omega) fun _ h130 => ?_
  refine h130.jumpi_fall hc (pc := 0x3f03) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 140) (by omega) fun _ h140 => ?_
  refine h140.push0 hc (pc := 0x3f04) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 142) (by omega) fun _ h142 => ?_
  refine h142.swap hc (pc := 0x3f05) 2
    (S' := currency :: managerWord :: delta :: 0 :: selected :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 145) (by omega) fun _ h145 => ?_
  refine h145.dup hc (pc := 0x3f06) 3 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 148) (by omega) fun _ h148 => ?_
  refine h148.push hc (pc := 0x3f07) [0x64] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x64 (c + 151) rfl (by omega) fun _ h151 => ?_
  refine h151.swap hc (pc := 0x3f09) 2
    (S' := managerWord :: 0 :: currency :: 0x64 :: delta :: 0 :: selected :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 154) (by omega) fun _ h154 => ?_
  refine h154.push hc (pc := 0x3f0a) [0x01] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1 (c + 157) rfl (by omega) fun _ h157 => ?_
  refine h157.push hc (pc := 0x3f0c) [0x01] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1 (c + 160) rfl (by omega) fun _ h160 => ?_
  refine h160.push hc (pc := 0x3f0e) [0xa0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xa0 (c + 163) rfl (by omega) fun _ h163 => ?_
  refine h163.shl hc (pc := 0x3f10) (nextAt_trie (by decide +kernel)) shl
    (by omega) (by simp only [List.length_cons]; omega) (0x10000000000000000000000000000000000000000 : U256) (by decide +kernel) (c + 166) (by omega) fun _ h166 => ?_
  refine h166.bin hc (pc := 0x3f11) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) recipientMask (by decide +kernel) (c + 169) (by omega) fun _ h169 => ?_
  refine h169.swap hc (pc := 0x3f12) 4
    (S' := delta :: managerWord :: 0 :: currency :: 0x64 :: recipientMask :: 0 :: selected :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 172) (by omega) fun _ h172 => ?_
  refine h172.dup hc (pc := 0x3f13) 5 (v := recipientMask) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 175) (by omega) fun _ h175 => ?_
  refine h175.push hc (pc := 0x3f14) [0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x40 (c + 178) rfl (by omega) fun _ h178 => ?_
  refine h178.mload hc (pc := 0x3f16) (nextAt_trie (by decide +kernel)) loadIn
    (by omega) (by simp only [List.length_cons]; omega) q.toU256 loadPointer (c + 181) (by omega) fun _ h181 => ?_
  refine h181.swap hc (pc := 0x3f17) 8
    (S' := selected :: recipientMask :: delta :: managerWord :: 0 :: currency :: 0x64 :: recipientMask :: 0 :: q.toU256 :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 184) (by omega) fun _ h184 => ?_
  refine h184.dup hc (pc := 0x3f18) 9 (v := q.toU256) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 187) (by omega) fun _ h187 => ?_
  refine h187.swap hc (pc := 0x3f19) 7
    (S' := recipientMask :: selected :: recipientMask :: delta :: managerWord :: 0 :: currency :: 0x64 :: q.toU256 :: 0 :: q.toU256 :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 190) (by omega) fun _ h190 => ?_
  refine h190.dup hc (pc := 0x3f1a) 8 (v := q.toU256) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 193) (by omega) fun _ h193 => ?_
  refine h193.swap hc (pc := 0x3f1b) 6
    (S' := currency :: recipientMask :: selected :: recipientMask :: delta :: managerWord :: 0 :: q.toU256 :: 0x64 :: q.toU256 :: 0 :: q.toU256 :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 196) (by omega) fun _ h196 => ?_
  refine h196.push hc (pc := 0x3f1c) [0x0b, 0x0d, 0x9c, 0x09, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    takeSelector (c + 199) (by decide +kernel) (by omega) fun _ h199 => ?_
  refine h199.dup hc (pc := 0x3f3d) 8 (v := q.toU256) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 202) (by omega) fun _ h202 => ?_
  refine h202.mstore hc (pc := 0x3f3e) (nextAt_trie (by decide +kernel))
    storeHeader (by omega) (c + 205) (by omega) fun _ h205 => ?_
  have stored205 := h205.mem_eq (show m.write (q.toU256).toNat takeSelector.toBytes = takeHeader by
    rw [wordBase])
  refine stored205.bin hc (pc := 0x3f3f) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (recipientTag currency) rfl (c + 208) (by omega) fun _ h208 => ?_
  refine h208.push hc (pc := 0x3f40) [0x04] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x4 (c + 211) rfl (by omega) fun _ h211 => ?_
  refine h211.dup hc (pc := 0x3f42) 7 (v := q.toU256) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 214) (by omega) fun _ h214 => ?_
  refine h214.bin hc (pc := 0x3f43) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (q + 4).toU256 addCurrency (c + 217) (by omega) fun _ h217 => ?_
  refine h217.mstore hc (pc := 0x3f44) (nextAt_trie (by decide +kernel))
    storeCurrency (by omega) (c + 220) (by omega) fun _ h220 => ?_
  have stored220 := h220.mem_eq (show takeHeader.write ((q + 4).toU256).toNat (recipientTag currency).toBytes = takeCurrency by
    rw [wordCurrency])
  refine stored220.bin hc (pc := 0x3f45) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (recipientTag selected) rfl (c + 223) (by omega) fun _ h223 => ?_
  refine h223.push hc (pc := 0x3f46) [0x24] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x24 (c + 226) rfl (by omega) fun _ h226 => ?_
  refine h226.dup hc (pc := 0x3f48) 5 (v := q.toU256) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 229) (by omega) fun _ h229 => ?_
  refine h229.bin hc (pc := 0x3f49) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (q + 36).toU256 addRecipient (c + 232) (by omega) fun _ h232 => ?_
  refine h232.mstore hc (pc := 0x3f4a) (nextAt_trie (by decide +kernel))
    storeRecipient (by omega) (c + 235) (by omega) fun _ h235 => ?_
  have stored235 := h235.mem_eq (show takeCurrency.write ((q + 36).toU256).toNat (recipientTag selected).toBytes = takeRecipient by
    rw [wordRecipient])
  refine stored235.push hc (pc := 0x3f4b) [0x44] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x44 (c + 238) rfl (by omega) fun _ h238 => ?_
  refine h238.dup hc (pc := 0x3f4d) 4 (v := q.toU256) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 241) (by omega) fun _ h241 => ?_
  refine h241.bin hc (pc := 0x3f4e) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (q + 68).toU256 addAmount (c + 244) (by omega) fun _ h244 => ?_
  refine h244.mstore hc (pc := 0x3f4f) (nextAt_trie (by decide +kernel))
    storeAmount (by omega) (c + 247) (by omega) fun _ h247 => ?_
  have stored247 := h247.mem_eq (show takeRecipient.write ((q + 68).toU256).toNat delta.toBytes = takeMemory by
    rw [wordAmount])
  refine stored247.gasop hc (pc := 0x3f50) (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 249) (by omega) fun _ h249 => ?_
  exact k _ takeMemory memorySize memoryFree payload h249

/-- The positive-amount branch opens the deployed zero-value PoolManager
take call. The already warm target costs 100 at each of the code check
and CALL, and the checkpoint retains the supplied continuation label. -/
theorem takePair_takeCall {ctx : CallContext} {s : Frame.State} {W : World}
    {delta currency selected ret : U256} {S : List U256} {m : Memory} {G c q : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (delta :: selected :: currency :: ret :: S) m G c)
    (nonzero : delta ≠ 0) (warm : managerWord.toAddress ∈ s.accessedAddresses)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (size : m.size = 992) (free : m.wordAt 0x40 = q.toU256)
    (pointer : q = 0x2a0 ∨ q = 0x340 ∨ q = 0x2c0 ∨ q = 0x360)
    (gas : c + 390 ≤ G) (width : G < 2 ^ 256) (room : S.length + 16 < 1024)
    (depth : ctx.depthLeft ≠ 0) :
    Reach ⟨0x39bb, ctx, s⟩ fun r => r.pc = 0x3f51 ∧ r.context = ctx ∧
      ∃ takeMemory, takeMemory.size = 992 ∧ takeMemory.wordAt 0x40 = q.toU256 ∧
        r.state.machine.memory = takeMemory ∧
        r.state.world = W ∧ r.state.machine.gasLeft = G - (c + 290) ∧
        step r = .ok (.spawn
          ⟨callMessage ctx (except64th (G - (c + 390))) 0 ctx.recipient
              managerWord.toAddress managerWord.toAddress true false
              ([0x0b, 0x0d, 0x9c, 0x09] ++ (recipientTag currency).toBytes ++
                (recipientTag selected).toBytes ++ delta.toBytes) PoolManager.code false,
            callCheckpoint r.state managerWord.toAddress (q.toU256 :: ret :: S)
              (except64th (G - (c + 390)) + 100) [(q, 100), (q, 0)]⟩
          ⟨.call q 0, false⟩ 0x3f52) := by
  obtain ⟨⟨pc, context, state⟩, ⟨branch⟩, atBranch, sameContext, start⟩ :=
    takePair_nonzeroDelta hc h nonzero (by omega) (by omega)
  change pc = 0x3ed3 at atBranch
  change context = ctx at sameContext
  subst pc
  subst context
  obtain ⟨⟨pc, context, checked⟩, ⟨checkPath⟩, atCheck, sameContext, checkReady⟩ :=
    takePair_checkAccount hc (forks_opcodes _ fork).2 start (by omega) (by omega)
  change pc = 0x3efe at atCheck
  change context = ctx at sameContext
  subst pc
  subst context
  have warmCheck : managerWord.toAddress ∈ checked.accessedAddresses :=
    checkPath.1.warm (branch.1.warm warm)
  have present : (W.state.get managerWord.toAddress).code.size.toU256 ≠ 0 := by
    rw [installed]
    decide +kernel
  obtain ⟨⟨pc, context, state'⟩, ⟨encoding⟩, atCall, sameContext, encoded⟩ :=
    takePair_encode hc fork checkReady warmCheck present size free pointer (by omega) room
      (P := fun r => r.pc = 0x3f51 ∧ r.context = ctx ∧
        ∃ takeMemory, takeMemory.size = 992 ∧ takeMemory.wordAt 0x40 = q.toU256 ∧
          Array.sliceD takeMemory.data q 100 0 =
            [0x0b, 0x0d, 0x9c, 0x09] ++ (recipientTag currency).toBytes ++
              (recipientTag selected).toBytes ++ delta.toBytes ∧
          Sh W r.state ((G - (c + 41 + 249)).toU256 :: managerWord :: 0 ::
            q.toU256 :: 100 :: q.toU256 :: 0 :: q.toU256 :: ret :: S)
            takeMemory G (c + 41 + 249))
      (fun _ memory paid free bytes ready => Reach.here ⟨rfl, rfl, memory, paid, free, bytes, ready⟩)
  change pc = 0x3f51 at atCall
  change context = ctx at sameContext
  subst pc
  subst context
  obtain ⟨takeMemory, paid, sameFree, payload, ready⟩ := encoded
  have warmCall : managerWord.toAddress ∈ state'.accessedAddresses := encoding.1.warm warmCheck
  have price : ctx.block.rules.gas.accessCost managerWord.toAddress state'.accessedAddresses = 100 := by
    have schedule : ctx.block.rules.gas = pragueGasSchedule := (forks_gas _ fork).1
    rw [schedule, GasSchedule.accessCost, ite_eq_left warmCall]
    rfl
  have pointerNat : q.toU256.toNat = q := by rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have noExpansion : calculateMemoryGasCost (memorySizeAfterAccesses state'.machine.memory.size
      [(q.toU256.toNat, (100 : U256).toNat), (q.toU256.toNat, (0 : U256).toNat)]) -
      calculateMemoryGasCost state'.machine.memory.size = 0 := by
    rw [ready.memory, paid, pointerNat]
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have actualCode : state'.code managerWord.toAddress = PoolManager.code := by
    change (state'.world.state.get managerWord.toAddress).code = _
    rw [ready.world, installed]
  have ordinary : getDelegatedCodeAddress (state'.code managerWord.toAddress) = none := by
    rw [actualCode]
    have length : PoolManager.code.size ≠ eoaDelegatedCodeLength := by decide +kernel
    unfold getDelegatedCodeAddress
    exact ite_eq_right (fun designated => length designated.1)
  have payable : ctx.block.rules.gas.accessCost managerWord.toAddress state'.accessedAddresses + 0 ≤
      state'.machine.gasLeft := by rw [price, ready.gas]; omega
  have covered : state'.machine.gasLeft ≤ ((G - (c + 290)).toU256).toNat := by
    rw [ready.gas, U256.toNat_toU256_of_lt (by omega)]
  have quoted : MessageCall.gasCostAndChildGas 0
      ((G - (c + 290)).toU256).toNat state'.machine.gasLeft 0
      (ctx.block.rules.gas.accessCost managerWord.toAddress state'.accessedAddresses) =
      (except64th (G - (c + 390)) + 100, except64th (G - (c + 390))) := by
    rw [callQuote_eq (cs := Gas.callStipend) covered payable, ready.gas, price, Nat.sub_zero]
    rw [show G - (c + 41 + 249) - 100 = G - (c + 390) by omega]
  have decoded : NextOp.At ctx.code 0x3f51 (.message .call) :=
    dec_next hc (nextAt_trie (by decide +kernel))
  have spawn := Forward.step_call (r := ⟨0x3f51, ctx, state'⟩) decoded (forks_gas _ fork).2
    (forks_access _ fork).2 ready.stack ordinary depth noExpansion payable quoted
  have window : Array.sliceD state'.machine.memory.data q.toU256.toNat (100 : U256).toNat 0 =
      [0x0b, 0x0d, 0x9c, 0x09] ++ (recipientTag currency).toBytes ++
        (recipientTag selected).toBytes ++ delta.toBytes := by
    rw [ready.memory, pointerNat]
    exact payload
  rw [window, pointerNat, actualCode] at spawn
  exact ⟨_, ⟨⟨Frame.Run.append branch.1 (Frame.Run.append checkPath.1 encoding.1),
    CallFree.append _ _ branch.2 (CallFree.append _ _ checkPath.2 encoding.2)⟩⟩,
    rfl, rfl, takeMemory, paid, sameFree, ready.memory, ready.world, ready.gas, spawn⟩

/-- `takePair_takeSettled`, keeping its one call: the take, with what its run tried. -/
theorem takePair_takeSettledKeeps {r running : Frame.Running} {child : Frame} {out : Frame.State}
    {W : World} {ret : U256} {S : List U256} {q gasReturned : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (hc : r.context.code = code) (fork : WalkRules r.context.block.fork)
    (spawn : step r = .ok (.spawn child ⟨.call q 0, false⟩ 0x3f52))
    (entered : enter child = .run running)
    (run : Frame.Run running (.exit (.ok (.finished output out))))
    (settled : settle child (.finished output out) = .ok (.success output gasReturned meter W sub trail))
    (checkpoint : child.checkpoint.stack = q.toU256 :: ret :: S)
    (size : child.checkpoint.memory.size = 992)
    (pointer : q = 0x2a0 ∨ q = 0x340 ∨ q = 0x2c0 ∨ q = 0x360)
    (warm : managerWord.toAddress ∈ child.checkpoint.accessedAddresses)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : 162 ≤ child.checkpoint.gasLeft + gasReturned) (room : S.length + 9 < 1024) :
    let m := child.checkpoint.memory.write 0x40 q.toU256.toBytes
    ReachKeeps r (Blanc.Chain.CallView.CallsAre · [fun made inside =>
      made = ⟨some r.context, child.message, true, running.state.world,
        .ok (.finished output out) >>= settle child⟩ ∧ inside = Blanc.Chain.CallView.tried run])
      fun e => e.pc = ret.toNat ∧ e.context = r.context ∧
      managerWord.toAddress ∈ e.state.accessedAddresses ∧
      m.size = 992 ∧ m.wordAt 0x40 = q.toU256 ∧
      Sh W e.state S m (child.checkpoint.gasLeft + gasReturned) 162 := by
  let pending : Pending := ⟨.call q 0, false⟩
  let result : Frame.Result := .success output gasReturned meter W sub trail
  let resumed := resumedState r.context.block.rules pending child.checkpoint result
  have noStateGas : r.context.block.rules.stateGas = none := (forks_gas _ fork).2
  have fits : child.checkpoint.machine.stack.length < 1024 := by
    change child.checkpoint.stack.length < 1024
    rw [checkpoint]
    simp only [List.length_cons]
    omega
  have resumedOK := resume_success r.context.block.rules pending child.checkpoint
    output gasReturned meter W sub trail fits (by rw [noStateGas]; intro impossible; cases impossible)
  have success : resumeCaller r.context.block.rules child pending (.ok result) = .ok resumed := by
    simp only [resumeCaller, show resume r.context.block.rules pending child.checkpoint result = _ from resumedOK]
    rfl
  have restart : resumeCaller r.context.block.rules child pending
      (.ok (.finished output out) >>= settle child) = .ok resumed := by
    change resumeCaller r.context.block.rules child pending (settle child (.finished output out)) = .ok resumed
    rw [settled]
    exact success
  obtain ⟨last, ⟨next⟩, atDest, sameContext, memorySize, free, ready⟩ :=
    takePair_takeReply hc fork checkpoint size pointer success dest gas room
  have stillWarm : managerWord.toAddress ∈ resumed.accessedAddresses :=
    resume_accessedAddresses resumedOK warm
  exact ReachKeeps.ranAre (Qc := fun _ => True) spawn entered ⟨run, trivial⟩ restart
    (fun c _ => ⟨rfl, by rw [Subsingleton.elim c run]⟩)
    (Reach.keeps ⟨last, ⟨next⟩, atDest, sameContext, next.1.warm stillWarm, memorySize, free, ready⟩)

/-- Compose the caller's successful take continuation with a concrete
PoolManager child run and settlement. The resumed caller uses the
world committed by the child. -/
theorem takePair_takeSettled {r running : Frame.Running} {child : Frame} {out : Frame.State}
    {W : World} {ret : U256} {S : List U256} {q gasReturned : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (hc : r.context.code = code) (fork : WalkRules r.context.block.fork)
    (spawn : step r = .ok (.spawn child ⟨.call q 0, false⟩ 0x3f52))
    (entered : enter child = .run running)
    (run : Frame.Run running (.exit (.ok (.finished output out))))
    (settled : settle child (.finished output out) = .ok (.success output gasReturned meter W sub trail))
    (checkpoint : child.checkpoint.stack = q.toU256 :: ret :: S)
    (size : child.checkpoint.memory.size = 992)
    (pointer : q = 0x2a0 ∨ q = 0x340 ∨ q = 0x2c0 ∨ q = 0x360)
    (warm : managerWord.toAddress ∈ child.checkpoint.accessedAddresses)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : 162 ≤ child.checkpoint.gasLeft + gasReturned) (room : S.length + 9 < 1024) :
    let m := child.checkpoint.memory.write 0x40 q.toU256.toBytes
    ReachAny r fun e => e.pc = ret.toNat ∧ e.context = r.context ∧
      managerWord.toAddress ∈ e.state.accessedAddresses ∧
      m.size = 992 ∧ m.wordAt 0x40 = q.toU256 ∧
      Sh W e.state S m (child.checkpoint.gasLeft + gasReturned) 162 :=
  (takePair_takeSettledKeeps hc fork spawn entered run settled checkpoint size pointer warm dest gas
    room).any

/-- The external result is supplied at the concrete CALL reached inside
the deployed PoolManager take. -/
def TakePairTransfer (child : Frame) (currency : U256) (postWorld : World → Prop) : Prop :=
  ∀ running site nested, enter child = .run running →
    Nonempty (Frame.Run.Prefix running site) →
    site.pc = (if currency = 0 then 0x3222 else 0x3341) →
    step site = .ok (.spawn nested ⟨.call 0 (if currency = 0 then 0 else 32), false⟩
      (if currency = 0 then 0x3223 else 0x3342)) →
    ∃ result : PoolManager.GasUnlock.TakeTransferReturn nested postWorld, currency ≠ 0 →
      result.output.length < 2 ^ 256 ∧
        (result.output.length = 0 ∨ 32 ≤ result.output.length ∧
          Bytes.toU256 (result.output.take 32) = 1)

/-- The external transfer witness receives the actual checkpoint world, forwarded
gas floor, depth floor, and non-staticity after the PoolManager take has written
its debit and updated its count, and returns a spend-bounded result. -/
def TakePairTransferWithPostedWorld (child : Frame) (currency : U256)
    (postedWorld : World) (gFloor dFloor : Nat) (postWorld : World → Prop) : Prop :=
  ∀ running site nested, enter child = .run running →
    Nonempty (Frame.Run.Prefix running site) →
    site.pc = (if currency = 0 then 0x3222 else 0x3341) →
    step site = .ok (.spawn nested ⟨.call 0 (if currency = 0 then 0 else 32), false⟩
      (if currency = 0 then 0x3223 else 0x3342)) →
    nested.checkpoint.world = postedWorld →
    gFloor ≤ nested.message.gas →
    dFloor ≤ nested.message.context.depthLeft →
    nested.message.context.isStatic = false →
    PoolManager.GasUnlock.TakeSpawn child currency nested.message →
    ∃ result : PoolManager.GasUnlock.TakeTransferReturn nested postWorld,
      nested.message.gas ≤ result.gas + gFloor ∧
      (currency ≠ 0 →
        result.output.length < 2 ^ 256 ∧
          (result.output.length = 0 ∨ 32 ≤ result.output.length ∧
            Bytes.toU256 (result.output.take 32) = 1))

private def TakePairTransferBounded (child : Frame) (currency : U256)
    (postedWorld : World) (gFloor spend dFloor upper : Nat) (postWorld : World → Prop) : Prop :=
  ∀ running site nested, enter child = .run running →
    Nonempty (Frame.Run.Prefix running site) →
    site.pc = (if currency = 0 then 0x3222 else 0x3341) →
    step site = .ok (.spawn nested ⟨.call 0 (if currency = 0 then 0 else 32), false⟩
      (if currency = 0 then 0x3223 else 0x3342)) →
    nested.checkpoint.world = postedWorld →
    gFloor ≤ nested.message.gas →
    nested.message.gas ≤ upper →
    dFloor ≤ nested.message.context.depthLeft →
    nested.message.context.isStatic = false →
    PoolManager.GasUnlock.TakeSpawn child currency nested.message →
    ∃ result : PoolManager.GasUnlock.TakeTransferReturn nested postWorld,
      nested.message.gas ≤ result.gas + spend ∧
      (currency ≠ 0 →
        result.output.length < 2 ^ 256 ∧
          (result.output.length = 0 ∨ 32 ≤ result.output.length ∧
            Bytes.toU256 (result.output.take 32) = 1))

private theorem takePairTransferWithPostedWorld_bounded {child : Frame} {currency : U256}
    {postedWorld : World} {gFloor dFloor upper : Nat} {postWorld : World → Prop}
    (transfer : TakePairTransferWithPostedWorld child currency postedWorld gFloor dFloor postWorld) :
    TakePairTransferBounded child currency postedWorld gFloor gFloor dFloor upper postWorld :=
  fun running site nested entered beforeCall atCall spawned posted gasFloor _ depthFloor notStatic spawn =>
    transfer running site nested entered beforeCall atCall spawned posted gasFloor depthFloor notStatic spawn

private theorem takePairTransfer_bounded {child : Frame} {currency : U256}
    {postedWorld : World} {upper : Nat} {postWorld : World → Prop}
    (transfer : TakePairTransfer child currency postWorld) :
    TakePairTransferBounded child currency postedWorld 0 upper 0 upper postWorld :=
  fun running site nested entered beforeCall atCall spawned _ _ gasUpper _ _ _ => by
    obtain ⟨result, accepted⟩ := transfer running site nested entered beforeCall atCall spawned
    exact ⟨result, by omega, accepted⟩

/-- The credit read from the selected manager slot in the actual stage world. -/
def takePairCredit (ctx : CallContext) (W : World) (currency : U256) : U256 :=
  (W.transientStorage.getD managerWord.toAddress .empty).get (currencyDeltaKey ctx currency)

/-- **The position manager's `take` of the manager**, as a TAKE_PAIR arm makes it: a call made in
`ctx` whose code ran, a plain call sent by the position manager to the manager with no value, on
`take`'s call data for the currency `currency`, the recipient `selected` and `amount` (both as
addresses), starting in `W` and returning successfully. The amount is the credit in the selected
slot in `W`. The deployed manager code makes exactly one immediate call, its transfer
(`PoolManager.GasUnlock.TakeTransferCall`), on `W` with the take's debit posted. -/
def TakeCall (ctx : CallContext) (currency selected amount : U256) (W : World)
    (made : Blanc.Chain.CallView.Call) (inside : List Blanc.Chain.CallView.Item) : Prop :=
  made.caller = some ctx ∧ made.ranCode = true ∧ made.message.kind = .call ∧
  made.message.context.caller = ctx.recipient ∧
  made.message.context.recipient = managerWord.toAddress ∧ made.message.context.value = 0 ∧
  made.message.context.calldata = PoolManager.GasUnlock.takePacket currency.toAddress.toU256
    selected.toAddress.toU256 amount ∧
  (made.start = W ∧ Blanc.Chain.CallView.succeeded made.result = true ∧
    takePairCredit ctx W currency = amount ∧ made.message.context.code = PoolManager.code ∧
    Blanc.Chain.CallView.CallsAre (Blanc.Chain.CallView.calls inside) [fun payment _ =>
      PoolManager.GasUnlock.TakeTransferBounds made.message.context currency.toAddress.toU256
        made.message.gas 1240 payment]) ∧
  Blanc.Chain.CallView.CallsAre (Blanc.Chain.CallView.calls inside)
    [PoolManager.GasUnlock.TakeTransferCall made.message.context currency.toAddress.toU256
      selected.toAddress.toU256 amount
      (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency))]

/-- **The take a TAKE_PAIR arm spawns**: a call to the manager on `take`'s call data for the
currency `currency`, the recipient `selected` and `amount` (both as addresses). -/
def TakeOfPair (currency selected amount : U256) (take : Frame) : Prop :=
  take.message.context.recipient = managerWord.toAddress ∧
    take.message.context.calldata = PoolManager.GasUnlock.takePacket currency.toAddress.toU256
      selected.toAddress.toU256 amount

/-- The caller grants a take enough gas and depth to forward both requested floors. -/
def TakeHasGasDepth (gas depth : Nat) (made : Blanc.Chain.CallView.Call) : Prop :=
  37901 + inv64 gas ≤ made.message.gas ∧ 1 + depth ≤ made.message.context.depthLeft

/-- Read the gas and depth of the raw payment against the grant of the take that made it. -/
theorem TakeCall.transferBounds {ctx : CallContext} {currency selected amount : U256} {w : World}
    {take payment : Blanc.Chain.CallView.Call} {items body : List Blanc.Chain.CallView.Item}
    {after : World}
    (observed : TakeCall ctx currency selected amount w take items)
    (found : Blanc.Chain.CallView.Item.call payment body after ∈ items) :
    PoolManager.GasUnlock.TakeTransferBounds take.message.context currency.toAddress.toU256
      take.message.gas 1240 payment := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, recorded⟩, _⟩ := observed
  exact PoolManager.GasUnlock.TakeTransferBounds.of_mem recorded found

/-- A take's grant against both requested floors supplies them to that take's actual raw
transfer. -/
theorem TakeCall.paymentFloors {ctx : CallContext} {currency selected amount : U256} {w : World}
    {take payment : Blanc.Chain.CallView.Call} {items body : List Blanc.Chain.CallView.Item}
    {after : World} {gas depth : Nat}
    (observed : TakeCall ctx currency selected amount w take items)
    (grant : TakeHasGasDepth gas depth take)
    (found : Blanc.Chain.CallView.Item.call payment body after ∈ items) :
    gas ≤ payment.message.gas ∧ depth ≤ payment.message.context.depthLeft := by
  obtain ⟨grantedGas, grantedDepth⟩ := grant
  obtain ⟨paidGas, paidDepth⟩ := observed.transferBounds found
  have floor : gas ≤ except64th (take.message.gas - 37901) :=
    (le_except64th_inv64 gas).trans (except64th_mono (Nat.le_sub_of_add_le' grantedGas))
  refine ⟨?_, by rw [paidDepth]; omega⟩
  change (if currency.toAddress.toU256 = 0 then except64th (take.message.gas - 37901) + 2300
    else except64th (take.message.gas - 3979)) ≤ payment.message.gas at paidGas
  by_cases native : currency.toAddress.toU256 = 0
  · rw [ite_eq_left native] at paidGas
    exact floor.trans ((Nat.le_add_right _ 2300).trans paidGas)
  · rw [ite_eq_right native] at paidGas
    exact floor.trans ((except64th_mono (Nat.sub_le_sub_left (by decide) _)).trans paidGas)

/-- **Every payment a take makes is given at least `gas` and `depth`**: each call at the take's
own level among `inside` (its one transfer). -/
def TakePaysFloor (gas depth : Nat) (inside : List Blanc.Chain.CallView.Item) : Prop :=
  ∀ payment body after, Blanc.Chain.CallView.Item.call payment body after ∈ inside →
    gas ≤ payment.message.gas ∧ depth ≤ payment.message.context.depthLeft

/-- **A TAKE_PAIR arm's calls**: none when the amount is zero, else the take (`TakeCall`).
A bounded arm also records that its payment is given at least the requested floors
(`TakePaysFloor`). -/
def takeCalls (ctx : CallContext) (currency selected amount : U256) (W : World)
    (floors : Option (Nat × Nat) := none) :
    List (Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop) :=
  if amount = 0 then [] else
    match floors with
    | none => [TakeCall ctx currency selected amount W]
    | some (gas, depth) => [fun made inside =>
        TakeCall ctx currency selected amount W made inside ∧ TakePaysFloor gas depth inside]

/-- **A TAKE_PAIR's calls**, in order: the `exttload` query for `currency0`'s delta, then its take
iff `credit0 ≠ 0` (starting in `W0`), then the same for `currency1` with `credit1` (starting in
`W1`, the world the first arm left). -/
def takePairCalls (ctx : CallContext) (currency0 currency1 selected credit0 credit1 : U256)
    (W0 W1 : World) : List (Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop) :=
  [ExttloadQuery ctx currency0] ++ takeCalls ctx currency0 selected credit0 W0 ++
    [ExttloadQuery ctx currency1] ++ takeCalls ctx currency1 selected credit1 W1

/-- The two query observations interleaved with their conditional takes. -/
def takePairObservedCalls (query : QueryObservation) (ctx : CallContext)
    (currency0 currency1 selected credit0 credit1 : U256) (W0 W1 : World)
    (firstFloors secondFloors : Option (Nat × Nat) := none) :
    List (Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop) :=
  [query.holds ctx currency0] ++ takeCalls ctx currency0 selected credit0 W0 firstFloors ++
    [query.holds ctx currency1] ++ takeCalls ctx currency1 selected credit1 W1 secondFloors

/-- A consumer of the take messages can forget the resource floors. -/
theorem takeCalls_forgetFloors (ctx : CallContext) (currency selected amount : U256) (W : World)
    (floors : Option (Nat × Nat)) :
    List.Forall₂ (fun P Q => ∀ made inside, P made inside → Q made inside)
      (takeCalls ctx currency selected amount W floors) (takeCalls ctx currency selected amount W) := by
  by_cases zero : amount = 0
  · simp only [takeCalls, zero, ↓reduceIte]
    exact .nil
  · cases floors with
    | none =>
      simp only [takeCalls, zero, ↓reduceIte]
      exact .cons (fun _ _ h => h) .nil
    | some floor =>
      obtain ⟨gas, depth⟩ := floor
      simp only [takeCalls, zero, ↓reduceIte]
      exact .cons (fun _ _ h => h.1) .nil

/-- Forget the resource floors on each arm while retaining all query and take observations. -/
theorem takePairObservedCalls_forgetFloors (query : QueryObservation) {items : List Blanc.Chain.CallView.Item}
    {ctx : CallContext} {currency0 currency1 selected credit0 credit1 : U256} {W0 W1 : World}
    {firstFloors secondFloors : Option (Nat × Nat)}
    (observed : Blanc.Chain.CallView.CallsAre items
      (takePairObservedCalls query ctx currency0 currency1 selected credit0 credit1 W0 W1
        firstFloors secondFloors)) :
    Blanc.Chain.CallView.CallsAre items
      (takePairObservedCalls query ctx currency0 currency1 selected credit0 credit1 W0 W1) :=
  Blanc.Chain.CallView.CallsAre.mono
    (List.rel_append
      (List.rel_append
        (List.rel_append (.cons (fun _ _ h => h) .nil)
          (takeCalls_forgetFloors ctx currency0 selected credit0 W0 firstFloors))
        (.cons (fun _ _ h => h) .nil))
      (takeCalls_forgetFloors ctx currency1 selected credit1 W1 secondFloors)) observed

/-- **A TAKE_PAIR arm's calls with their payments' floors**: none when the amount is zero, else
the take (`TakeCall`), whose payment is given at least `gas` and `depth` (`TakePaysFloor`). -/
def takeCallsAt (ctx : CallContext) (currency selected amount : U256) (W : World) (gas depth : Nat) :
    List (Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop) :=
  if amount = 0 then [] else
    [fun made inside => TakeCall ctx currency selected amount W made inside ∧ TakePaysFloor gas depth inside]

/-- The two query observations interleaved with their conditional takes, each take with its
payment's floors (`takeCallsAt`). -/
def takePairObservedCallsAt (query : QueryObservation) (ctx : CallContext)
    (currency0 currency1 selected credit0 credit1 : U256) (W0 W1 : World) (g0 d0 g1 d1 : Nat) :
    List (Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop) :=
  [query.holds ctx currency0] ++ takeCallsAt ctx currency0 selected credit0 W0 g0 d0 ++
    [query.holds ctx currency1] ++ takeCallsAt ctx currency1 selected credit1 W1 g1 d1

theorem takeCallsAt_forget (ctx : CallContext) (currency selected amount : U256) (W : World)
    (gas depth : Nat) :
    List.Forall₂ (fun P Q => ∀ made inside, P made inside → Q made inside)
      (takeCallsAt ctx currency selected amount W gas depth) (takeCalls ctx currency selected amount W) := by
  by_cases zero : amount = 0
  · simp only [takeCallsAt, takeCalls, zero, ↓reduceIte]
    exact .nil
  · simp only [takeCallsAt, takeCalls, zero, ↓reduceIte]
    exact .cons (fun _ _ h => h.1) .nil

/-- Forget the payments' floors. -/
theorem takePairObservedCallsAt_forget (query : QueryObservation) {items : List Blanc.Chain.CallView.Item}
    {ctx : CallContext} {currency0 currency1 selected credit0 credit1 : U256} {W0 W1 : World}
    {g0 d0 g1 d1 : Nat}
    (observed : Blanc.Chain.CallView.CallsAre items
      (takePairObservedCallsAt query ctx currency0 currency1 selected credit0 credit1 W0 W1 g0 d0 g1 d1)) :
    Blanc.Chain.CallView.CallsAre items
      (takePairObservedCalls query ctx currency0 currency1 selected credit0 credit1 W0 W1) :=
  Blanc.Chain.CallView.CallsAre.mono
    (List.rel_append
      (List.rel_append
        (List.rel_append (.cons (fun _ _ h => h) .nil)
          (takeCallsAt_forget ctx currency0 selected credit0 W0 g0 d0))
        (.cons (fun _ _ h => h) .nil))
      (takeCallsAt_forget ctx currency1 selected credit1 W1 g1 d1)) observed

private theorem takePairObservedCallsAt_are (query : QueryObservation) {L0 L1 L2 L3 L4 : List Blanc.Chain.CallView.Item}
    {ctx : CallContext} {currency0 currency1 selected credit0 credit1 : U256} {W0 W1 : World}
    {g0 d0 g1 d1 : Nat}
    (h0 : Blanc.Chain.CallView.CallsAre L0 [query.holds ctx currency0])
    (h1 : Blanc.Chain.CallView.CallsAre L1 (takeCallsAt ctx currency0 selected credit0 W0 g0 d0))
    (h2 : Blanc.Chain.CallView.CallsAre L2 [query.holds ctx currency1])
    (h3 : Blanc.Chain.CallView.CallsAre L3 (takeCallsAt ctx currency1 selected credit1 W1 g1 d1))
    (h4 : Blanc.Chain.CallView.CallsAre L4 []) :
    Blanc.Chain.CallView.CallsAre (L0 ++ (L1 ++ (L2 ++ (L3 ++ L4))))
      (takePairObservedCallsAt query ctx currency0 currency1 selected credit0 credit1 W0 W1 g0 d0 g1 d1) := by
  have h := Blanc.Chain.CallView.CallsAre.append h0 (Blanc.Chain.CallView.CallsAre.append h1
    (Blanc.Chain.CallView.CallsAre.append h2 (Blanc.Chain.CallView.CallsAre.append h3 h4)))
  simpa only [takePairObservedCallsAt, List.append_assoc, List.append_nil] using h

private theorem takePairObservedCalls_are (query : QueryObservation) {L0 L1 L2 L3 L4 : List Blanc.Chain.CallView.Item}
    {ctx : CallContext} {currency0 currency1 selected credit0 credit1 : U256} {W0 W1 : World}
    {firstFloors secondFloors : Option (Nat × Nat)}
    (h0 : Blanc.Chain.CallView.CallsAre L0 [query.holds ctx currency0])
    (h1 : Blanc.Chain.CallView.CallsAre L1 (takeCalls ctx currency0 selected credit0 W0 firstFloors))
    (h2 : Blanc.Chain.CallView.CallsAre L2 [query.holds ctx currency1])
    (h3 : Blanc.Chain.CallView.CallsAre L3 (takeCalls ctx currency1 selected credit1 W1 secondFloors))
    (h4 : Blanc.Chain.CallView.CallsAre L4 []) :
    Blanc.Chain.CallView.CallsAre (L0 ++ (L1 ++ (L2 ++ (L3 ++ L4))))
      (takePairObservedCalls query ctx currency0 currency1 selected credit0 credit1 W0 W1 firstFloors secondFloors) := by
  have h := Blanc.Chain.CallView.CallsAre.append h0 (Blanc.Chain.CallView.CallsAre.append h1
    (Blanc.Chain.CallView.CallsAre.append h2 (Blanc.Chain.CallView.CallsAre.append h3 h4)))
  simpa only [takePairObservedCalls, List.append_assoc, List.append_nil] using h

private theorem takePairCalls_are {L0 L1 L2 L3 L4 : List Blanc.Chain.CallView.Item}
    {ctx : CallContext} {currency0 currency1 selected credit0 credit1 : U256} {W0 W1 : World}
    (h0 : Blanc.Chain.CallView.CallsAre L0 [ExttloadQuery ctx currency0])
    (h1 : Blanc.Chain.CallView.CallsAre L1 (takeCalls ctx currency0 selected credit0 W0))
    (h2 : Blanc.Chain.CallView.CallsAre L2 [ExttloadQuery ctx currency1])
    (h3 : Blanc.Chain.CallView.CallsAre L3 (takeCalls ctx currency1 selected credit1 W1))
    (h4 : Blanc.Chain.CallView.CallsAre L4 []) :
    Blanc.Chain.CallView.CallsAre (L0 ++ (L1 ++ (L2 ++ (L3 ++ L4))))
      (takePairCalls ctx currency0 currency1 selected credit0 credit1 W0 W1) :=
  takePairObservedCalls_are .message (L0 := L0) (L1 := L1) (L2 := L2) (L3 := L3) (L4 := L4) (ctx := ctx)
    (currency0 := currency0) (currency1 := currency1) (selected := selected) (credit0 := credit0)
    (credit1 := credit1) (W0 := W0) (W1 := W1) h0 h1 h2 h3 h4

/-- `takePair_positiveDeltaWithWorldKeeps` by currency and tariff: the arm needs
`takePairArmGasOf currency T gFloor` and spends `390` and its take's `takeSpendOf currency T`,
given that an ether take's send is charged at most `T` (`tariff`). -/
private theorem takePair_positiveDeltaWithWorldKeepsAt {ctx : CallContext} {s : Frame.State} {W : World}
    {delta currency selected ret : U256} {S : List U256} {m : Memory}
    {G c q gFloor spend dFloor T : Nat} {postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (delta :: selected :: currency :: ret :: S) m G c)
    (nonzero : delta ≠ 0) (fits : delta.toNat < 2 ^ 127)
    (credit : (W.transientStorage.getD managerWord.toAddress .empty).get
      (currencyDeltaKey ctx currency) = delta)
    (distinct : currencyDeltaKey ctx currency ≠ PoolManager.countSlotU256)
    (unlocked : (W.transientStorage.getD managerWord.toAddress .empty).get
      PoolManager.GasUnlock.unlockKey ≠ 0)
    (notStatic : ctx.isStatic = false) (depth : 2 + dFloor ≤ ctx.depthLeft)
    (warm : managerWord.toAddress ∈ s.accessedAddresses)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (ordinary : recipientTag currency ≠ 0 →
      getDelegatedCodeAddress (W.state.get (recipientTag currency).toAddress).code = none)
    (funds : recipientTag currency = 0 → ¬ (W.state.get managerWord.toAddress).balance < delta)
    (size : m.size = 992) (free : m.wordAt 0x40 = q.toU256)
    (pointer : q = 0x2a0 ∨ q = 0x340 ∨ q = 0x2c0 ∨ q = 0x360)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : c + takePairArmGasOf currency T gFloor ≤ G) (width : G < 2 ^ 256) (room : S.length + 16 < 1024)
    (success : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x39bb, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call q 0, false⟩ 0x3f52) →
      child.checkpoint.stack = q.toU256 :: ret :: S → child.checkpoint.world = W →
      TakeOfPair currency selected delta child →
      TakePairTransferBounded child (recipientTag currency)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency))
        gFloor spend dFloor (G + 2300) postWorld)
    (tariff : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x39bb, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call q 0, false⟩ 0x3f52) →
      child.checkpoint.stack = q.toU256 :: ret :: S → child.checkpoint.world = W →
      TakeOfPair currency selected delta child → recipientTag currency = 0 →
      PoolManager.GasUnlock.TakeTariffWithin child selected.toAddress
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency)) T) :
    ReachKeeps ⟨0x39bb, ctx, s⟩
      (Blanc.Chain.CallView.CallsAre · [fun made inside =>
        TakeCall ctx currency selected delta W made inside ∧ TakePaysFloor gFloor dFloor inside])
      fun e => e.pc = ret.toNat ∧ e.context = ctx ∧
      managerWord.toAddress ∈ e.state.accessedAddresses ∧
      ∃ W' m' remaining, postWorld W' ∧ m'.size = 992 ∧ m'.wordAt 0x40 = q.toU256 ∧
        (G - (c + 390)) / 64 ≤ remaining ∧ G - (c + 390 + takeSpendOf currency T + spend) ≤ remaining ∧
        remaining ≤ G - (c + 390) ∧ Sh W' e.state S m' remaining 162 := by
  let A := max 10206 (if recipientTag currency = 0 then 39629 - (36600 - T) else 9995)
  let B := if recipientTag currency = 0 then 37901 - (36600 - T) else 3979
  have armEq : takePairArmGasOf currency T gFloor = 390 + inv64 (max A (B + inv64 gFloor)) := by
    unfold takePairArmGasOf takePairArmGasAt
    by_cases e : recipientTag currency = 0 <;> simp only [A, B, e, decide_true, decide_false,
      Bool.false_eq_true, ↓reduceIte]
  rw [armEq] at gas
  have takeGasMin : c + 390 ≤ G := by omega
  obtain ⟨⟨pc, actual, state⟩, ⟨before⟩, atCall, sameContext, memory, paid, free', savedMemory,
      atWorld, left, spawned⟩ :=
    takePair_takeCall hc fork h nonzero warm installed size free pointer takeGasMin width room (by omega)
  change pc = 0x3f51 at atCall
  change actual = ctx at sameContext
  subst pc
  subst actual
  let available := G - (c + 390)
  let grant := except64th available
  let child : Frame :=
    ⟨callMessage ctx grant 0 ctx.recipient managerWord.toAddress managerWord.toAddress true false
        (PoolManager.GasUnlock.takePacket (recipientTag currency) (recipientTag selected) delta)
        PoolManager.code false,
      callCheckpoint state managerWord.toAddress (q.toU256 :: ret :: S) (grant + 100) [(q, 100), (q, 0)]⟩
  let pending : Pending := ⟨.call q 0, false⟩
  have spawn : step ⟨0x3f51, ctx, state⟩ = .ok (.spawn child pending 0x3f52) := spawned
  have savedWorld : child.checkpoint.world = W := atWorld
  have ordinaryManager : ∀ f, WalkRules f →
      ¬ (Fork.ruleSet f).isPrecompile managerWord.toAddress :=
    fun _ h => h.not_precompile (by decide +kernel)
  have masked (word : U256) : recipientTag word = word.toAddress.toU256 := by
    unfold recipientTag
    rw [show recipientMask = PoolManager.mask160 by decide +kernel]
    exact PoolManager.mask160_and_toAddress_toU256 word
  have canonical (word : U256) : U256.and (recipientTag word) PoolManager.mask160 = recipientTag word := by
    change (recipientTag word &&& PoolManager.mask160) = recipientTag word
    rw [PoolManager.mask160_and_toAddress_toU256, masked word, toAddress_toU256]
  have childStatic : child.message.context.isStatic = false := by
    change (false || ctx.isStatic) = false
    simp only [Bool.false_or, notStatic]
  have childDepth : child.message.context.depthLeft ≠ 0 := by
    change ctx.depthLeft - 1 ≠ 0
    omega
  have childLock : PoolManager.GasUnlock.lockFlag child.checkpoint.world child.message.context ≠ 0 := by
    change (child.checkpoint.world.transientStorage.getD managerWord.toAddress .empty).get
      PoolManager.GasUnlock.unlockKey ≠ 0
    rw [savedWorld]
    exact unlocked
  have childDistinct : PoolManager.deltaSlotU256 child.message.context.caller.toU256
      (recipientTag currency) ≠ PoolManager.countSlotU256 := by
    change PoolManager.deltaSlotU256 ctx.recipient.toU256 (recipientTag currency) ≠ _
    rw [takePair_debitSlot]
    exact distinct
  have childCredit : (child.checkpoint.world.transientStorage.getD child.message.context.recipient .empty).get
      (PoolManager.deltaSlotU256 child.message.context.caller.toU256 (recipientTag currency)) = delta := by
    change (child.checkpoint.world.transientStorage.getD managerWord.toAddress .empty).get
      (PoolManager.deltaSlotU256 ctx.recipient.toU256 (recipientTag currency)) = _
    rw [savedWorld, takePair_debitSlot]
    exact credit
  have childOrdinary : recipientTag currency ≠ 0 → getDelegatedCodeAddress (child.checkpoint.world.state.get
      (recipientTag currency).toAddress).code = none := by
    rw [savedWorld]
    exact ordinary
  have childFunds : recipientTag currency = 0 →
      ¬ (child.checkpoint.world.state.get child.message.context.recipient).balance < delta := by
    change recipientTag currency = 0 → ¬ (child.checkpoint.world.state.get managerWord.toAddress).balance < delta
    rw [savedWorld]
    exact funds
  have grantFloor : max A (B + inv64 gFloor) ≤ grant := by
    refine (le_except64th_inv64 _).trans (except64th_mono ?_)
    dsimp only [available]
    omega
  have enough : 1240 + (if recipientTag currency = 0 then 38389 - (36600 - T) else 8755) ≤
      child.message.gas := by
    change _ ≤ grant
    have hA : A ≤ grant := (le_max_left _ _).trans grantFloor
    by_cases e : recipientTag currency = 0
    · simp only [A, e, ↓reduceIte] at hA ⊢
      omega
    · simp only [A, e, ↓reduceIte] at hA ⊢
      omega
  have selectedAddr : (recipientTag selected).toAddress = selected.toAddress := by
    rw [masked selected]
    exact toAddress_toU256 _
  have postedEq0 : PoolManager.GasUnlock.takePostedWorld child.checkpoint.world
      child.message.context.recipient
      (PoolManager.deltaSlotU256 child.message.context.caller.toU256 (recipientTag currency)) =
      PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency) := by
    rw [savedWorld]
    change PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress
      (PoolManager.deltaSlotU256 ctx.recipient.toU256 (recipientTag currency)) = _
    rw [takePair_debitSlot]
  have pairOf : TakeOfPair currency selected delta child :=
    ⟨rfl, show PoolManager.GasUnlock.takePacket (recipientTag currency) (recipientTag selected) delta = _ by
      rw [masked currency, masked selected]⟩
  have tariffAt : recipientTag currency = 0 → PoolManager.GasUnlock.TakeTariffWithin child
      (recipientTag selected).toAddress
      (PoolManager.GasUnlock.takePostedWorld child.checkpoint.world child.message.context.recipient
        (PoolManager.deltaSlotU256 child.message.context.caller.toU256 (recipientTag currency))) T := by
    intro native
    rw [selectedAddr, postedEq0]
    exact tariff _ child ⟨before.1⟩ rfl spawn rfl savedWorld pairOf native
  have grantLe : grant ≤ available := except64th_le _
  have childWidth : child.message.gas < 2 ^ 256 := by
    change grant < 2 ^ 256
    dsimp only [available] at grantLe
    omega
  obtain ⟨entry, out, meter, sub, trail, entered, ⟨walk, walkCalls⟩, settled, post, outGas⟩ :=
    PoolManager.GasUnlock.take_successfulCallWithPostedWorldKeepsAt (f := child) (spend := spend) (T := T)
      rfl rfl (ordinaryManager _ fork)
      rfl fork rfl childStatic rfl (canonical currency) (canonical selected) childLock
      nonzero fits childDistinct childCredit childOrdinary childFunds childDepth tariffAt enough childWidth
      (fun running nestedSite nested entered beforeTransfer atTransfer spawnedTransfer posted
          nestedGasFloor nestedGasUpper nestedDepth nestedStatic nestedSpawn =>
        success _ child ⟨before.1⟩ rfl spawn rfl savedWorld
          ⟨rfl, show PoolManager.GasUnlock.takePacket (recipientTag currency) (recipientTag selected) delta = _ by
            rw [masked currency, masked selected]⟩
          running nestedSite nested entered beforeTransfer atTransfer spawnedTransfer (by
            have actualPosted : nested.checkpoint.world =
                PoolManager.GasUnlock.takePostedWorld child.checkpoint.world managerWord.toAddress
                  (PoolManager.deltaSlotU256 ctx.recipient.toU256 (recipientTag currency)) := posted
            simpa only [savedWorld, takePair_debitSlot] using actualPosted)
          (by
            have floorG : gFloor ≤ except64th (grant - B) :=
              (le_except64th_inv64 gFloor).trans (except64th_mono (by
                have h2 : B + inv64 gFloor ≤ grant := (le_max_right _ _).trans grantFloor
                exact Nat.le_sub_of_add_le' h2))
            change (if recipientTag currency = 0 then except64th (grant - (37901 - (36600 - T))) + 2300
              else except64th (grant - 3979)) ≤ nested.message.gas at nestedGasFloor
            by_cases h0 : recipientTag currency = 0
            · rw [ite_eq_left h0] at nestedGasFloor
              simp only [B, h0, ↓reduceIte] at floorG
              exact floorG.trans ((Nat.le_add_right _ 2300).trans nestedGasFloor)
            · rw [ite_eq_right h0] at nestedGasFloor
              simp only [B, h0, ↓reduceIte] at floorG
              exact floorG.trans nestedGasFloor)
          (by
            change nested.message.gas ≤ grant + (if recipientTag currency = 0 then 2300 else 0)
              at nestedGasUpper
            have hgrantG : grant ≤ G := grantLe.trans (Nat.sub_le _ _)
            by_cases h0 : recipientTag currency = 0
            · rw [ite_eq_left h0] at nestedGasUpper
              exact nestedGasUpper.trans (Nat.add_le_add_right hgrantG 2300)
            · rw [ite_eq_right h0] at nestedGasUpper
              exact nestedGasUpper.trans ((Nat.add_le_add_left (Nat.zero_le 2300) _).trans
                (Nat.add_le_add_right hgrantG 2300)))
          (by
            rw [nestedDepth]
            change dFloor ≤ (ctx.depthLeft - 1) - 1
            omega)
          nestedStatic nestedSpawn)
  have savedSize : child.checkpoint.memory.size = 992 := by
    change memorySizeAfterAccesses state.machine.memory.size [(q, 100), (q, 0)] = 992
    rw [savedMemory, paid]
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have savedWarm : managerWord.toAddress ∈ child.checkpoint.accessedAddresses :=
    Std.HashSet.mem_insert.2 (Or.inl (by rfl))
  have reserve : child.checkpoint.gasLeft = available / 64 := by
    change state.machine.gasLeft - (grant + 100) = _
    change state.machine.gasLeft = G - (c + 290) at left
    rw [left]
    dsimp only [grant, available, except64th]
    omega
  have returned : out.machine.gasLeft ≤ grant := by
    have accounted := settle_gasLe walk.settledGasLe settled
    rw [enter_run_gasMeasure entered] at accounted
    change out.machine.gasLeft + meter.spilled + meter.committedSpill ≤ grant at accounted
    omega
  have suffixGas : 162 ≤ child.checkpoint.gasLeft + out.machine.gasLeft := by
    rw [reserve]
    have floorA : 10206 ≤ A := le_max_left _ _
    unfold inv64 at gas
    dsimp only [available]
    omega
  have refundLow : G - (c + 390 + takeSpendOf currency T + spend) ≤
      child.checkpoint.gasLeft + out.machine.gasLeft := by
    have outLow : grant - takeSpendOf currency T - spend ≤ out.machine.gasLeft := by
      change grant - (if recipientTag currency = 0 then 1240 + 34388 - (36600 - T) else 4073) - spend ≤
        out.machine.gasLeft at outGas
      unfold takeSpendOf takeSpendAt
      by_cases h0 : recipientTag currency = 0
      · rw [ite_eq_left h0] at outGas
        simpa only [h0, decide_true, ↓reduceIte] using outGas
      · rw [ite_eq_right h0] at outGas
        simpa only [h0, decide_false, Bool.false_eq_true, ↓reduceIte] using outGas
    have ckptEq : child.checkpoint.gasLeft = available - grant := by
      rw [reserve]
      dsimp only [grant, except64th]
      omega
    rw [ckptEq]
    dsimp only [available] at grantLe ⊢
    omega
  have remainingLe : child.checkpoint.gasLeft + out.machine.gasLeft ≤ available := by
    rw [reserve]
    dsimp only [grant, except64th] at returned
    omega
  have startWorld : entry.state.world = W := by
    have plain := enter_call (f := child) (a := managerWord.toAddress) rfl rfl rfl
      (ordinaryManager _ fork)
    cases entered.symm.trans plain
    exact (Sh.entered child).world.trans savedWorld
  rw [postedEq0, recipientTag_toAddress currency, recipientTag_toAddress selected] at walkCalls
  refine ReachKeeps.prefix before ((takePair_takeSettledKeeps hc fork spawn entered walk settled rfl
    savedSize pointer savedWarm dest suffixGas (by omega)).mono (fun _ hL =>
      Blanc.Chain.CallView.CallsAre.mono (.cons (fun made inside h => ?_) .nil) hL) ?_)
  · obtain ⟨rfl, rfl⟩ := h
    have success : Blanc.Chain.CallView.succeeded (.ok (.finished [] out) >>= settle child) = true := by
      change Blanc.Chain.CallView.succeeded (settle child (.finished [] out)) = true
      rw [settled]
      rfl
    have transfer := Blanc.Chain.CallView.CallsAre.mono (.cons (fun _ _ obs => obs.1) .nil) walkCalls
    have bounds := Blanc.Chain.CallView.CallsAre.mono (.cons (fun _ _ obs => obs.2.weaken) .nil) walkCalls
    have boundsAt := Blanc.Chain.CallView.CallsAre.mono (.cons (fun _ _ obs => obs.2) .nil) walkCalls
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ⟨startWorld, success, credit, rfl, bounds⟩, transfer⟩,
      fun payment body after found => ?_⟩
    · change PoolManager.GasUnlock.takePacket (recipientTag currency) (recipientTag selected) delta = _
      rw [recipientTag_toAddress, recipientTag_toAddress]
    · obtain ⟨paid, paidDepth⟩ := PoolManager.GasUnlock.TakeTransferBoundsAt.of_mem boundsAt found
      have hB : B + inv64 gFloor ≤ grant := (le_max_right _ _).trans grantFloor
      rw [← recipientTag_toAddress currency] at paid
      refine ⟨?_, ?_⟩
      · change (if recipientTag currency = 0 then except64th (grant - (1240 + 36661 - (36600 - T))) + 2300
          else except64th (grant - (1240 + 2739))) ≤ payment.message.gas at paid
        by_cases h0 : recipientTag currency = 0
        · rw [ite_eq_left h0] at paid
          simp only [B, h0, ↓reduceIte] at hB
          exact (le_except64th_inv64 gFloor).trans ((except64th_mono (by omega)).trans
            ((Nat.le_add_right _ 2300).trans paid))
        · rw [ite_eq_right h0] at paid
          simp only [B, h0, ↓reduceIte] at hB
          exact (le_except64th_inv64 gFloor).trans ((except64th_mono (by omega)).trans paid)
      · rw [paidDepth]
        change dFloor ≤ (ctx.depthLeft - 1) - 1
        omega
  · rintro last ⟨atDest, sameContext, stillWarm, mSize, mPointer, ready⟩
    exact ⟨atDest, sameContext, stillWarm, out.world, _, _, post, mSize, mPointer,
      (by rw [reserve]; omega), refundLow, remainingLe, ready⟩

private theorem takePair_positiveDeltaWithWorldKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {delta currency selected ret : U256} {S : List U256} {m : Memory}
    {G c q gFloor spend dFloor : Nat} {postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (delta :: selected :: currency :: ret :: S) m G c)
    (nonzero : delta ≠ 0) (fits : delta.toNat < 2 ^ 127)
    (credit : (W.transientStorage.getD managerWord.toAddress .empty).get
      (currencyDeltaKey ctx currency) = delta)
    (distinct : currencyDeltaKey ctx currency ≠ PoolManager.countSlotU256)
    (unlocked : (W.transientStorage.getD managerWord.toAddress .empty).get
      PoolManager.GasUnlock.unlockKey ≠ 0)
    (notStatic : ctx.isStatic = false) (depth : 2 + dFloor ≤ ctx.depthLeft)
    (warm : managerWord.toAddress ∈ s.accessedAddresses)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (ordinary : recipientTag currency ≠ 0 →
      getDelegatedCodeAddress (W.state.get (recipientTag currency).toAddress).code = none)
    (funds : recipientTag currency = 0 → ¬ (W.state.get managerWord.toAddress).balance < delta)
    (size : m.size = 992) (free : m.wordAt 0x40 = q.toU256)
    (pointer : q = 0x2a0 ∨ q = 0x340 ∨ q = 0x2c0 ∨ q = 0x360)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : c + takePairArmGas gFloor ≤ G) (width : G < 2 ^ 256) (room : S.length + 16 < 1024)
    (success : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x39bb, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call q 0, false⟩ 0x3f52) →
      child.checkpoint.stack = q.toU256 :: ret :: S → child.checkpoint.world = W →
      TakeOfPair currency selected delta child →
      TakePairTransferBounded child (recipientTag currency)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency))
        gFloor spend dFloor (G + 2300) postWorld) :
    ReachKeeps ⟨0x39bb, ctx, s⟩
      (Blanc.Chain.CallView.CallsAre · [fun made inside =>
        TakeCall ctx currency selected delta W made inside ∧ TakeHasGasDepth gFloor dFloor made])
      fun e => e.pc = ret.toNat ∧ e.context = ctx ∧
      managerWord.toAddress ∈ e.state.accessedAddresses ∧
      ∃ W' m' remaining, postWorld W' ∧ m'.size = 992 ∧ m'.wordAt 0x40 = q.toU256 ∧
        (G - (c + 390)) / 64 ≤ remaining ∧ G - (c + 36018 + spend) ≤ remaining ∧
        remaining ≤ G - (c + 390) ∧ Sh W' e.state S m' remaining 162 := by
  have takeGasMin : c + 390 ≤ G := by unfold takePairArmGas at gas; omega
  obtain ⟨⟨pc, actual, state⟩, ⟨before⟩, atCall, sameContext, memory, paid, free', savedMemory,
      atWorld, left, spawned⟩ :=
    takePair_takeCall hc fork h nonzero warm installed size free pointer takeGasMin width room (by omega)
  change pc = 0x3f51 at atCall
  change actual = ctx at sameContext
  subst pc
  subst actual
  let available := G - (c + 390)
  let grant := except64th available
  let child : Frame :=
    ⟨callMessage ctx grant 0 ctx.recipient managerWord.toAddress managerWord.toAddress true false
        (PoolManager.GasUnlock.takePacket (recipientTag currency) (recipientTag selected) delta)
        PoolManager.code false,
      callCheckpoint state managerWord.toAddress (q.toU256 :: ret :: S) (grant + 100) [(q, 100), (q, 0)]⟩
  let pending : Pending := ⟨.call q 0, false⟩
  have spawn : step ⟨0x3f51, ctx, state⟩ = .ok (.spawn child pending 0x3f52) := spawned
  have savedWorld : child.checkpoint.world = W := atWorld
  have ordinaryManager : ∀ f, WalkRules f →
      ¬ (Fork.ruleSet f).isPrecompile managerWord.toAddress :=
    fun _ h => h.not_precompile (by decide +kernel)
  have masked (word : U256) : recipientTag word = word.toAddress.toU256 := by
    unfold recipientTag
    rw [show recipientMask = PoolManager.mask160 by decide +kernel]
    exact PoolManager.mask160_and_toAddress_toU256 word
  have canonical (word : U256) : U256.and (recipientTag word) PoolManager.mask160 = recipientTag word := by
    change (recipientTag word &&& PoolManager.mask160) = recipientTag word
    rw [PoolManager.mask160_and_toAddress_toU256, masked word, toAddress_toU256]
  have childStatic : child.message.context.isStatic = false := by
    change (false || ctx.isStatic) = false
    simp only [Bool.false_or, notStatic]
  have childDepth : child.message.context.depthLeft ≠ 0 := by
    change ctx.depthLeft - 1 ≠ 0
    omega
  have childLock : PoolManager.GasUnlock.lockFlag child.checkpoint.world child.message.context ≠ 0 := by
    change (child.checkpoint.world.transientStorage.getD managerWord.toAddress .empty).get
      PoolManager.GasUnlock.unlockKey ≠ 0
    rw [savedWorld]
    exact unlocked
  have childDistinct : PoolManager.deltaSlotU256 child.message.context.caller.toU256
      (recipientTag currency) ≠ PoolManager.countSlotU256 := by
    change PoolManager.deltaSlotU256 ctx.recipient.toU256 (recipientTag currency) ≠ _
    rw [takePair_debitSlot]
    exact distinct
  have childCredit : (child.checkpoint.world.transientStorage.getD child.message.context.recipient .empty).get
      (PoolManager.deltaSlotU256 child.message.context.caller.toU256 (recipientTag currency)) = delta := by
    change (child.checkpoint.world.transientStorage.getD managerWord.toAddress .empty).get
      (PoolManager.deltaSlotU256 ctx.recipient.toU256 (recipientTag currency)) = _
    rw [savedWorld, takePair_debitSlot]
    exact credit
  have childOrdinary : recipientTag currency ≠ 0 → getDelegatedCodeAddress (child.checkpoint.world.state.get
      (recipientTag currency).toAddress).code = none := by
    rw [savedWorld]
    exact ordinary
  have childFunds : recipientTag currency = 0 →
      ¬ (child.checkpoint.world.state.get child.message.context.recipient).balance < delta := by
    change recipientTag currency = 0 → ¬ (child.checkpoint.world.state.get managerWord.toAddress).balance < delta
    rw [savedWorld]
    exact funds
  have grantFloor : max 39629 (37901 + inv64 gFloor) ≤ grant := by
    refine (le_except64th_inv64 _).trans (except64th_mono ?_)
    dsimp only [available]
    unfold takePairArmGas at gas
    omega
  have enough : 1240 + (if recipientTag currency = 0 then 38389 else 8755) ≤ child.message.gas := by
    change _ ≤ grant
    split <;> omega
  have grantLe : grant ≤ available := except64th_le _
  have childWidth : child.message.gas < 2 ^ 256 := by
    change grant < 2 ^ 256
    dsimp only [available] at grantLe
    omega
  obtain ⟨entry, out, meter, sub, trail, entered, ⟨walk, walkCalls⟩, settled, post, outGas⟩ :=
    PoolManager.GasUnlock.take_successfulCallWithPostedWorldKeeps (f := child) (spend := spend)
      rfl rfl (ordinaryManager _ fork)
      rfl fork rfl childStatic rfl (canonical currency) (canonical selected) childLock
      nonzero fits childDistinct childCredit childOrdinary childFunds childDepth enough childWidth
      (fun running nestedSite nested entered beforeTransfer atTransfer spawnedTransfer posted
          nestedGasFloor nestedGasUpper nestedDepth nestedStatic nestedSpawn =>
        success _ child ⟨before.1⟩ rfl spawn rfl savedWorld
          ⟨rfl, show PoolManager.GasUnlock.takePacket (recipientTag currency) (recipientTag selected) delta = _ by
            rw [masked currency, masked selected]⟩
          running nestedSite nested entered beforeTransfer atTransfer spawnedTransfer (by
            have actualPosted : nested.checkpoint.world =
                PoolManager.GasUnlock.takePostedWorld child.checkpoint.world managerWord.toAddress
                  (PoolManager.deltaSlotU256 ctx.recipient.toU256 (recipientTag currency)) := posted
            simpa only [savedWorld, takePair_debitSlot] using actualPosted)
          (by
            have floorG : gFloor ≤ except64th (grant - 37901) :=
              (le_except64th_inv64 gFloor).trans (except64th_mono (by
                have h2 : 37901 + inv64 gFloor ≤ grant := (le_max_right _ _).trans grantFloor
                exact Nat.le_sub_of_add_le' h2))
            change (if recipientTag currency = 0 then except64th (grant - 37901) + 2300
              else except64th (grant - 3979)) ≤ nested.message.gas at nestedGasFloor
            by_cases h0 : recipientTag currency = 0
            · rw [ite_eq_left h0] at nestedGasFloor
              exact floorG.trans ((Nat.le_add_right _ 2300).trans nestedGasFloor)
            · rw [ite_eq_right h0] at nestedGasFloor
              exact floorG.trans ((except64th_mono (Nat.sub_le_sub_left (by decide) grant)).trans
                nestedGasFloor))
          (by
            change nested.message.gas ≤ grant + (if recipientTag currency = 0 then 2300 else 0)
              at nestedGasUpper
            have hgrantG : grant ≤ G := grantLe.trans (Nat.sub_le _ _)
            by_cases h0 : recipientTag currency = 0
            · rw [ite_eq_left h0] at nestedGasUpper
              exact nestedGasUpper.trans (Nat.add_le_add_right hgrantG 2300)
            · rw [ite_eq_right h0] at nestedGasUpper
              exact nestedGasUpper.trans ((Nat.add_le_add_left (Nat.zero_le 2300) _).trans
                (Nat.add_le_add_right hgrantG 2300)))
          (by
            rw [nestedDepth]
            change dFloor ≤ (ctx.depthLeft - 1) - 1
            omega)
          nestedStatic nestedSpawn)
  have savedSize : child.checkpoint.memory.size = 992 := by
    change memorySizeAfterAccesses state.machine.memory.size [(q, 100), (q, 0)] = 992
    rw [savedMemory, paid]
    rcases pointer with rfl | rfl | rfl | rfl <;> decide
  have savedWarm : managerWord.toAddress ∈ child.checkpoint.accessedAddresses :=
    Std.HashSet.mem_insert.2 (Or.inl (by rfl))
  have reserve : child.checkpoint.gasLeft = available / 64 := by
    change state.machine.gasLeft - (grant + 100) = _
    change state.machine.gasLeft = G - (c + 290) at left
    rw [left]
    dsimp only [grant, available, except64th]
    omega
  have returned : out.machine.gasLeft ≤ grant := by
    have accounted := settle_gasLe walk.settledGasLe settled
    rw [enter_run_gasMeasure entered] at accounted
    change out.machine.gasLeft + meter.spilled + meter.committedSpill ≤ grant at accounted
    omega
  have suffixGas : 162 ≤ child.checkpoint.gasLeft + out.machine.gasLeft := by
    rw [reserve]
    dsimp only [available] at grantLe ⊢
    omega
  have refundLow : G - (c + 36018 + spend) ≤ child.checkpoint.gasLeft + out.machine.gasLeft := by
    have outLow : grant - 35628 - spend ≤ out.machine.gasLeft := by
      change grant - (if recipientTag currency = 0 then 35628 else 4073) - spend ≤
        out.machine.gasLeft at outGas
      by_cases h0 : recipientTag currency = 0
      · rw [ite_eq_left h0] at outGas
        exact outGas
      · rw [ite_eq_right h0] at outGas
        exact Nat.le_trans (Nat.sub_le_sub_right (Nat.sub_le_sub_left (by decide : 4073 ≤ 35628) grant) spend) outGas
    have ckptEq : child.checkpoint.gasLeft = available - grant := by
      rw [reserve]
      dsimp only [grant, except64th]
      omega
    rw [ckptEq]
    dsimp only [available] at grantLe ⊢
    omega
  have remainingLe : child.checkpoint.gasLeft + out.machine.gasLeft ≤ available := by
    rw [reserve]
    dsimp only [grant, except64th] at returned
    omega
  have startWorld : entry.state.world = W := by
    have plain := enter_call (f := child) (a := managerWord.toAddress) rfl rfl rfl
      (ordinaryManager _ fork)
    cases entered.symm.trans plain
    exact (Sh.entered child).world.trans savedWorld
  have postedEq : PoolManager.GasUnlock.takePostedWorld child.checkpoint.world
      child.message.context.recipient
      (PoolManager.deltaSlotU256 child.message.context.caller.toU256 (recipientTag currency)) =
      PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency) := by
    rw [savedWorld]
    change PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress
      (PoolManager.deltaSlotU256 ctx.recipient.toU256 (recipientTag currency)) = _
    rw [takePair_debitSlot]
  rw [postedEq, recipientTag_toAddress currency, recipientTag_toAddress selected] at walkCalls
  refine ReachKeeps.prefix before ((takePair_takeSettledKeeps hc fork spawn entered walk settled rfl
    savedSize pointer savedWarm dest suffixGas (by omega)).mono (fun _ hL =>
      Blanc.Chain.CallView.CallsAre.mono (.cons (fun made inside h => ?_) .nil) hL) ?_)
  · obtain ⟨rfl, rfl⟩ := h
    have success : Blanc.Chain.CallView.succeeded (.ok (.finished [] out) >>= settle child) = true := by
      change Blanc.Chain.CallView.succeeded (settle child (.finished [] out)) = true
      rw [settled]
      rfl
    have transfer := Blanc.Chain.CallView.CallsAre.mono (.cons (fun _ _ obs => obs.1) .nil) walkCalls
    have bounds := Blanc.Chain.CallView.CallsAre.mono (.cons (fun _ _ obs => obs.2) .nil) walkCalls
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ⟨startWorld, success, credit, rfl, bounds⟩, transfer⟩,
      (le_max_right _ _).trans grantFloor, ?_⟩
    · change PoolManager.GasUnlock.takePacket (recipientTag currency) (recipientTag selected) delta = _
      rw [recipientTag_toAddress, recipientTag_toAddress]
    · change 1 + dFloor ≤ ctx.depthLeft - 1
      omega
  · rintro last ⟨atDest, sameContext, stillWarm, mSize, mPointer, ready⟩
    exact ⟨atDest, sameContext, stillWarm, out.world, _, _, post, mSize, mPointer,
      (by rw [reserve]; omega), refundLow, remainingLe, ready⟩

/-- The positive arm gives its caller the exact world, forwarded gas floor, depth,
and refund-preserving remaining balance of the spawned take. -/
private theorem takePair_positiveDeltaWithWorld {ctx : CallContext} {s : Frame.State} {W : World}
    {delta currency selected ret : U256} {S : List U256} {m : Memory}
    {G c q gFloor spend dFloor : Nat} {postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (delta :: selected :: currency :: ret :: S) m G c)
    (nonzero : delta ≠ 0) (fits : delta.toNat < 2 ^ 127)
    (credit : (W.transientStorage.getD managerWord.toAddress .empty).get
      (currencyDeltaKey ctx currency) = delta)
    (distinct : currencyDeltaKey ctx currency ≠ PoolManager.countSlotU256)
    (unlocked : (W.transientStorage.getD managerWord.toAddress .empty).get
      PoolManager.GasUnlock.unlockKey ≠ 0)
    (notStatic : ctx.isStatic = false) (depth : 2 + dFloor ≤ ctx.depthLeft)
    (warm : managerWord.toAddress ∈ s.accessedAddresses)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (ordinary : recipientTag currency ≠ 0 →
      getDelegatedCodeAddress (W.state.get (recipientTag currency).toAddress).code = none)
    (funds : recipientTag currency = 0 → ¬ (W.state.get managerWord.toAddress).balance < delta)
    (size : m.size = 992) (free : m.wordAt 0x40 = q.toU256)
    (pointer : q = 0x2a0 ∨ q = 0x340 ∨ q = 0x2c0 ∨ q = 0x360)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : c + takePairArmGas gFloor ≤ G) (width : G < 2 ^ 256) (room : S.length + 16 < 1024)
    (success : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x39bb, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call q 0, false⟩ 0x3f52) →
      child.checkpoint.stack = q.toU256 :: ret :: S → child.checkpoint.world = W →
      TakePairTransferBounded child (recipientTag currency)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency))
        gFloor spend dFloor (G + 2300) postWorld) :
    ReachAny ⟨0x39bb, ctx, s⟩ fun e => e.pc = ret.toNat ∧ e.context = ctx ∧
      managerWord.toAddress ∈ e.state.accessedAddresses ∧
      ∃ W' m' remaining, postWorld W' ∧ m'.size = 992 ∧ m'.wordAt 0x40 = q.toU256 ∧
        (G - (c + 390)) / 64 ≤ remaining ∧ G - (c + 36018 + spend) ≤ remaining ∧
        remaining ≤ G - (c + 390) ∧ Sh W' e.state S m' remaining 162 :=
  (takePair_positiveDeltaWithWorldKeeps hc fork h nonzero fits credit distinct unlocked notStatic
    depth warm installed ordinary funds size free pointer dest gas width room
    fun site child path atCall spawn stack world _ => success site child path atCall spawn stack world).any

/-- `takePair_positiveDelta`, keeping the arm's one call: the take of the manager (`TakeCall`),
whose own one call is the take's transfer. -/
theorem takePair_positiveDeltaKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {delta currency selected ret : U256} {S : List U256} {m : Memory} {G c q : Nat}
    {postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (delta :: selected :: currency :: ret :: S) m G c)
    (nonzero : delta ≠ 0) (fits : delta.toNat < 2 ^ 127)
    (credit : (W.transientStorage.getD managerWord.toAddress .empty).get
      (currencyDeltaKey ctx currency) = delta)
    (distinct : currencyDeltaKey ctx currency ≠ PoolManager.countSlotU256)
    (unlocked : (W.transientStorage.getD managerWord.toAddress .empty).get
      PoolManager.GasUnlock.unlockKey ≠ 0)
    (notStatic : ctx.isStatic = false) (depth : 2 ≤ ctx.depthLeft)
    (warm : managerWord.toAddress ∈ s.accessedAddresses)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (ordinary : recipientTag currency ≠ 0 →
      getDelegatedCodeAddress (W.state.get (recipientTag currency).toAddress).code = none)
    (funds : recipientTag currency = 0 → ¬ (W.state.get managerWord.toAddress).balance < delta)
    (size : m.size = 992) (free : m.wordAt 0x40 = q.toU256)
    (pointer : q = 0x2a0 ∨ q = 0x340 ∨ q = 0x2c0 ∨ q = 0x360)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : c + 41000 ≤ G) (width : G < 2 ^ 256) (room : S.length + 16 < 1024)
    (success : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x39bb, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call q 0, false⟩ 0x3f52) →
      child.checkpoint.stack = q.toU256 :: ret :: S →
      TakePairTransfer child (recipientTag currency) postWorld) :
    ReachKeeps ⟨0x39bb, ctx, s⟩
      (Blanc.Chain.CallView.CallsAre · [TakeCall ctx currency selected delta W]) fun e => e.pc = ret.toNat ∧ e.context = ctx ∧
      managerWord.toAddress ∈ e.state.accessedAddresses ∧
      ∃ W' m' remaining, postWorld W' ∧ m'.size = 992 ∧ m'.wordAt 0x40 = q.toU256 ∧
        (G - (c + 390)) / 64 ≤ remaining ∧ remaining ≤ G - (c + 390) ∧
        Sh W' e.state S m' remaining 162 :=
  (takePair_positiveDeltaWithWorldKeeps (gFloor := 0) (spend := G + 2300) (dFloor := 0) hc fork h nonzero
    fits credit distinct unlocked notStatic (by omega) warm installed ordinary funds size free pointer
    dest (by unfold takePairArmGas inv64; omega) width room
    (fun site child beforeCall atCall spawn stack _ _ =>
      takePairTransfer_bounded (success site child beforeCall atCall spawn stack))).mono
    (fun _ h => Blanc.Chain.CallView.CallsAre.mono (.cons (fun _ _ record => record.1) .nil) h)
    (fun _ ⟨pc, sameCtx, stillWarm, W', m', remaining, post, paid, ptr, low, _, high, ready⟩ =>
      ⟨pc, sameCtx, stillWarm, W', m', remaining, post, paid, ptr, low, high, ready⟩)

/-- The first or second nonzero TAKE_PAIR arm calls the real PoolManager,
executes its settled take under the transfer premise, and resumes with
the world returned by the take. The caller reserve is bounded independently
of the gas returned by the take child. -/
theorem takePair_positiveDelta {ctx : CallContext} {s : Frame.State} {W : World}
    {delta currency selected ret : U256} {S : List U256} {m : Memory} {G c q : Nat}
    {postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (delta :: selected :: currency :: ret :: S) m G c)
    (nonzero : delta ≠ 0) (fits : delta.toNat < 2 ^ 127)
    (credit : (W.transientStorage.getD managerWord.toAddress .empty).get
      (currencyDeltaKey ctx currency) = delta)
    (distinct : currencyDeltaKey ctx currency ≠ PoolManager.countSlotU256)
    (unlocked : (W.transientStorage.getD managerWord.toAddress .empty).get
      PoolManager.GasUnlock.unlockKey ≠ 0)
    (notStatic : ctx.isStatic = false) (depth : 2 ≤ ctx.depthLeft)
    (warm : managerWord.toAddress ∈ s.accessedAddresses)
    (installed : (W.state.get managerWord.toAddress).code = PoolManager.code)
    (ordinary : recipientTag currency ≠ 0 →
      getDelegatedCodeAddress (W.state.get (recipientTag currency).toAddress).code = none)
    (funds : recipientTag currency = 0 → ¬ (W.state.get managerWord.toAddress).balance < delta)
    (size : m.size = 992) (free : m.wordAt 0x40 = q.toU256)
    (pointer : q = 0x2a0 ∨ q = 0x340 ∨ q = 0x2c0 ∨ q = 0x360)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : c + 41000 ≤ G) (width : G < 2 ^ 256) (room : S.length + 16 < 1024)
    (success : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x39bb, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call q 0, false⟩ 0x3f52) →
      child.checkpoint.stack = q.toU256 :: ret :: S →
      TakePairTransfer child (recipientTag currency) postWorld) :
    ReachAny ⟨0x39bb, ctx, s⟩ fun e => e.pc = ret.toNat ∧ e.context = ctx ∧
      managerWord.toAddress ∈ e.state.accessedAddresses ∧
      ∃ W' m' remaining, postWorld W' ∧ m'.size = 992 ∧ m'.wordAt 0x40 = q.toU256 ∧
        (G - (c + 390)) / 64 ≤ remaining ∧ remaining ≤ G - (c + 390) ∧
        Sh W' e.state S m' remaining 162 :=
  (takePair_positiveDeltaKeeps hc fork h nonzero fits credit distinct unlocked notStatic depth warm
    installed ordinary funds size free pointer dest gas width room success).any

/-- The return from the second take advances the callback action counter
to two, exhausts the two-action input, and reaches the ABI return routine. -/
theorem takePair_exitLoop {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G c : Nat} (hc : ctx.code = code)
    (h : Sh W s [0x2b5, 0x379e, 1, 1, 0x1957, 0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (gas : c + 81 ≤ G) :
    Reach ⟨0x2b5, ctx, s⟩ fun r => r.pc = 0x1957 ∧ r.context = ctx ∧
      Sh W r.state [0x91dd7346] m G (c + 81) := by
  refine h.jumpdest hc (pc := 0x2b5) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ h1 => ?_
  refine h1.jump hc (pc := 0x2b6) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x2b5 (c + 9) rfl (by omega) fun _ h9 => ?_
  refine h9.jumpdest hc (pc := 0x2b5) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.jump hc (pc := 0x2b6) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x379e (c + 18) rfl (by omega) fun _ h18 => ?_
  refine h18.jumpdest hc (pc := 0x379e) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 19) (by omega) fun _ h19 => ?_
  refine h19.bin hc (pc := 0x379f) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by decide) 2 (by decide +kernel) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.push hc (pc := 0x37a0) [0x37, 0x78] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by decide)
    0x3778 (c + 25) rfl (by omega) fun _ h25 => ?_
  refine h25.jump hc (pc := 0x37a3) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x3778 (c + 33) rfl (by omega) fun _ h33 => ?_
  refine h33.jumpdest hc (pc := 0x3778) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 34) (by omega) fun _ h34 => ?_
  refine h34.dup hc (pc := 0x3779) 4 (v := 2) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by decide) (c + 37) (by omega) fun _ h37 => ?_
  refine h37.dup hc (pc := 0x377a) 1 (v := 2) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by decide) (c + 40) (by omega) fun _ h40 => ?_
  refine h40.bin hc (pc := 0x377b) (op := .lt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by decide) 0 (by decide +kernel) (c + 43) (by omega) fun _ h43 => ?_
  refine h43.un hc (pc := 0x377c) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by decide) 1 (by decide +kernel) (c + 46) (by omega) fun _ h46 => ?_
  refine h46.push hc (pc := 0x377d) [0x37, 0xa4] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by decide)
    0x37a4 (c + 49) rfl (by omega) fun _ h49 => ?_
  refine h49.jumpi_taken hc (pc := 0x3780) (jumpAt_trie (by decide +kernel)) (by decide)
    (by decide +kernel) (by omega) 0x37a4 (c + 59) rfl (by omega) fun _ h59 => ?_
  refine h59.jumpdest hc (pc := 0x37a4) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 60) (by omega) fun _ h60 => ?_
  refine h60.pop hc (pc := 0x37a5) (nextAt_trie (by decide +kernel))
    (by omega) (c + 62) (by omega) fun _ h62 => ?_
  refine h62.swap hc (pc := 0x37a6) 3 (S' := [0xe4, 0xa4, 2, 2, 0x1957, 0x91dd7346]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 65) (by omega) fun _ h65 => ?_
  refine h65.pop hc (pc := 0x37a7) (nextAt_trie (by decide +kernel))
    (by omega) (c + 67) (by omega) fun _ h67 => ?_
  refine h67.pop hc (pc := 0x37a8) (nextAt_trie (by decide +kernel))
    (by omega) (c + 69) (by omega) fun _ h69 => ?_
  refine h69.pop hc (pc := 0x37a9) (nextAt_trie (by decide +kernel))
    (by omega) (c + 71) (by omega) fun _ h71 => ?_
  refine h71.pop hc (pc := 0x37aa) (nextAt_trie (by decide +kernel))
    (by omega) (c + 73) (by omega) fun _ h73 => ?_
  refine h73.jump hc (pc := 0x37ab) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x1957 (c + 81) rfl (by omega) fun _ returned => ?_
  exact Reach.here ⟨rfl, rfl, returned⟩

/-- `takePair_returnAfterLoop`, keeping its calls: none. -/
theorem takePair_returnAfterLoopKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {q : U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [0x2b5, 0x379e, 1, 1, 0x1957, 0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (size : m.size = 992) (free : m.wordAt 0x40 = q)
    (pointer : q = 0x2c0 ∨ q = 0x360) (gas : c + 408 ≤ G) :
    ∃ out, RunKeeps ⟨0x2b5, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · []) ∧
      out.world = W ∧ out.machine.gasLeft = G - (c + 408) := by
  obtain ⟨⟨pc, actual, state⟩, ⟨loop⟩, atReturn, sameContext, ready⟩ :=
    takePair_exitLoop hc h (by omega)
  change pc = 0x1957 at atReturn
  change actual = ctx at sameContext
  subst pc
  subst actual
  obtain ⟨out, returned, world, left⟩ :=
    callback_returnEmptyKeeps hc fork ready size free pointer (by omega)
  exact ⟨out, RunKeeps.prefix loop returned, world, left⟩

/-- After the second take returns, the deployed PositionManager exits the
two-action callback and returns the ABI encoding of empty bytes. -/
theorem takePair_returnAfterLoop {ctx : CallContext} {s : Frame.State} {W : World}
    {q : U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [0x2b5, 0x379e, 1, 1, 0x1957, 0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (size : m.size = 992) (free : m.wordAt 0x40 = q)
    (pointer : q = 0x2c0 ∨ q = 0x360) (gas : c + 408 ≤ G) :
    ∃ out, Nonempty (Frame.Run ⟨0x2b5, ctx, s⟩
      (.exit (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out)))) ∧
      out.world = W ∧ out.machine.gasLeft = G - (c + 408) := by
  obtain ⟨out, returned, world, left⟩ :=
    takePair_returnAfterLoopKeeps hc fork h size free pointer gas
  exact ⟨out, returned.nonempty, world, left⟩

/-- A zero-credit take needs only a successful, nonnegative lookup. A
positive take also needs the deployed manager's posting and transfer premises. -/
structure TakePairStage (ctx : CallContext) (W : World) (currency selected : U256) : Prop where
  installed : (W.state.get managerWord.toAddress).code = PoolManager.code
  nonnegative : 0 ≤ (takePairCredit ctx W currency).toInt
  fits : takePairCredit ctx W currency ≠ 0 → (takePairCredit ctx W currency).toNat < 2 ^ 127
  distinct : takePairCredit ctx W currency ≠ 0 →
    currencyDeltaKey ctx currency ≠ PoolManager.countSlotU256
  unlocked : takePairCredit ctx W currency ≠ 0 →
    (W.transientStorage.getD managerWord.toAddress .empty).get PoolManager.GasUnlock.unlockKey ≠ 0
  ordinary : takePairCredit ctx W currency ≠ 0 → recipientTag currency ≠ 0 →
    getDelegatedCodeAddress (W.state.get (recipientTag currency).toAddress).code = none
  funds : takePairCredit ctx W currency ≠ 0 → recipientTag currency = 0 →
    ¬ (W.state.get managerWord.toAddress).balance < takePairCredit ctx W currency

/-- `takePair_branchCredit`, keeping the arm's calls (`takeCalls`). -/
private theorem takePair_branchCreditKeepsAt {ctx : CallContext} {s : Frame.State} {W : World}
    {delta currency selected ret : U256} {S : List U256} {m : Memory}
    {G c q gFloor spend dFloor T : Nat} {postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (delta :: selected :: currency :: ret :: S) m G c)
    (credit : takePairCredit ctx W currency = delta)
    (stage : TakePairStage ctx W currency selected)
    (notStatic : ctx.isStatic = false) (depth : 2 + dFloor ≤ ctx.depthLeft)
    (warm : managerWord.toAddress ∈ s.accessedAddresses)
    (size : m.size = 992) (free : m.wordAt 0x40 = q.toU256)
    (pointer : q = 0x2a0 ∨ q = 0x340 ∨ q = 0x2c0 ∨ q = 0x360)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : c + takePairArmGasOf currency T gFloor ≤ G) (width : G < 2 ^ 256) (room : S.length + 16 < 1024)
    (zeroPost : takePairCredit ctx W currency = 0 → postWorld W)
    (success : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x39bb, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call q 0, false⟩ 0x3f52) →
      child.checkpoint.stack = q.toU256 :: ret :: S → child.checkpoint.world = W →
      takePairCredit ctx W currency ≠ 0 →
      TakeOfPair currency selected (takePairCredit ctx W currency) child →
      TakePairTransferBounded child (recipientTag currency)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency))
        gFloor spend dFloor (G + 2300) postWorld)
    (tariff : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x39bb, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call q 0, false⟩ 0x3f52) →
      child.checkpoint.stack = q.toU256 :: ret :: S → child.checkpoint.world = W →
      TakeOfPair currency selected (takePairCredit ctx W currency) child → recipientTag currency = 0 →
      PoolManager.GasUnlock.TakeTariffWithin child selected.toAddress
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency)) T) :
    ReachKeeps ⟨0x39bb, ctx, s⟩
      (Blanc.Chain.CallView.CallsAre · (takeCallsAt ctx currency selected delta W gFloor dFloor))
      fun e => e.pc = ret.toNat ∧ e.context = ctx ∧
      ∃ W' m' remaining, postWorld W' ∧ m'.size = 992 ∧ m'.wordAt 0x40 = q.toU256 ∧
        (G - (c + 390)) / 64 - 162 ≤ remaining ∧ G - (c + 162 + 390 + takeSpendOf currency T + spend) ≤ remaining ∧
        remaining ≤ G - c ∧ Sh W' e.state S m' remaining 0 := by
  by_cases empty : delta = 0
  · have atZero : Sh W s (0 :: selected :: currency :: ret :: S) m G c :=
      h.stack_eq (congrArg (fun d => d :: selected :: currency :: ret :: S) empty)
    have zeroGas : c + 56 ≤ G := by unfold takePairArmGasOf takePairArmGasAt at gas; omega
    obtain ⟨last, ⟨tail⟩, atDest, sameContext, ready⟩ :=
      takePair_zeroDelta hc atZero dest zeroGas (by omega)
    have lower : (G - (c + 390)) / 64 - 162 ≤ G - (c + 56) := by omega
    have refundLow : G - (c + 162 + 390 + takeSpendOf currency T + spend) ≤ G - (c + 56) := by omega
    have upper : G - (c + 56) ≤ G - c := by omega
    have rest : Sh W last.state S m (G - (c + 56)) 0 :=
      ready.regas (Nat.zero_le _) (Nat.sub_zero _).symm
    rw [takeCallsAt, ite_eq_left empty]
    exact Reach.keeps ⟨last, ⟨tail⟩, atDest, sameContext, W, m, _, zeroPost (credit.trans empty),
      size, free, lower, refundLow, upper, rest⟩
  · have nonzero : takePairCredit ctx W currency ≠ 0 := fun hzero => empty (credit.symm.trans hzero)
    have wordFits : delta.toNat < 2 ^ 127 := credit ▸ stage.fits nonzero
    have hasFunds : recipientTag currency = 0 → ¬ (W.state.get managerWord.toAddress).balance < delta :=
      credit ▸ stage.funds nonzero
    rw [takeCallsAt, ite_eq_right empty]
    obtain ⟨last, tail, calls, atDest, sameContext, _, W', m', balance, post, paid, pointerWord,
        lower, refundLow, upper, ready⟩ :=
      takePair_positiveDeltaWithWorldKeepsAt (postWorld := postWorld) (gFloor := gFloor) (spend := spend)
        (dFloor := dFloor) (T := T) hc fork h empty wordFits credit
        (stage.distinct nonzero) (stage.unlocked nonzero) notStatic depth warm stage.installed
        (stage.ordinary nonzero) hasFunds size free pointer dest gas width room
        (fun site child beforeCall atCall spawned stack checkpointWorld pair =>
          success site child beforeCall atCall spawned stack checkpointWorld nonzero (credit ▸ pair))
        (fun site child beforeCall atCall spawned stack checkpointWorld pair native =>
          tariff site child beforeCall atCall spawned stack checkpointWorld (credit ▸ pair) native)
    have more : balance - 162 ≤ G - c := by omega
    have refundLow' : G - (c + 162 + 390 + takeSpendOf currency T + spend) ≤ balance - 162 := by omega
    have rest : Sh W' last.state S m' (balance - 162) 0 :=
      ready.regas (Nat.zero_le _) (Nat.sub_zero _).symm
    exact ⟨last, tail, calls, atDest, sameContext, W', m', balance - 162,
      post, paid, pointerWord, Nat.sub_le_sub_right lower 162, refundLow', more, rest⟩

/-- `takePair_branchCredit`, keeping the arm's calls (`takeCalls`). -/
private theorem takePair_branchCreditKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {delta currency selected ret : U256} {S : List U256} {m : Memory}
    {G c q gFloor spend dFloor : Nat} {postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (delta :: selected :: currency :: ret :: S) m G c)
    (credit : takePairCredit ctx W currency = delta)
    (stage : TakePairStage ctx W currency selected)
    (notStatic : ctx.isStatic = false) (depth : 2 + dFloor ≤ ctx.depthLeft)
    (warm : managerWord.toAddress ∈ s.accessedAddresses)
    (size : m.size = 992) (free : m.wordAt 0x40 = q.toU256)
    (pointer : q = 0x2a0 ∨ q = 0x340 ∨ q = 0x2c0 ∨ q = 0x360)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : c + takePairArmGas gFloor ≤ G) (width : G < 2 ^ 256) (room : S.length + 16 < 1024)
    (zeroPost : takePairCredit ctx W currency = 0 → postWorld W)
    (success : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x39bb, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call q 0, false⟩ 0x3f52) →
      child.checkpoint.stack = q.toU256 :: ret :: S → child.checkpoint.world = W →
      takePairCredit ctx W currency ≠ 0 →
      TakeOfPair currency selected (takePairCredit ctx W currency) child →
      TakePairTransferBounded child (recipientTag currency)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency))
        gFloor spend dFloor (G + 2300) postWorld) :
    ReachKeeps ⟨0x39bb, ctx, s⟩
      (Blanc.Chain.CallView.CallsAre · (takeCalls ctx currency selected delta W (some (gFloor, dFloor))))
      fun e => e.pc = ret.toNat ∧ e.context = ctx ∧
      ∃ W' m' remaining, postWorld W' ∧ m'.size = 992 ∧ m'.wordAt 0x40 = q.toU256 ∧
        (G - (c + 390)) / 64 - 162 ≤ remaining ∧ G - (c + 36180 + spend) ≤ remaining ∧
        remaining ≤ G - c ∧ Sh W' e.state S m' remaining 0 := by
  by_cases empty : delta = 0
  · have atZero : Sh W s (0 :: selected :: currency :: ret :: S) m G c :=
      h.stack_eq (congrArg (fun d => d :: selected :: currency :: ret :: S) empty)
    have zeroGas : c + 56 ≤ G := by unfold takePairArmGas at gas; omega
    obtain ⟨last, ⟨tail⟩, atDest, sameContext, ready⟩ :=
      takePair_zeroDelta hc atZero dest zeroGas (by omega)
    have lower : (G - (c + 390)) / 64 - 162 ≤ G - (c + 56) := by omega
    have refundLow : G - (c + 36180 + spend) ≤ G - (c + 56) := by omega
    have upper : G - (c + 56) ≤ G - c := by omega
    have rest : Sh W last.state S m (G - (c + 56)) 0 :=
      ready.regas (Nat.zero_le _) (Nat.sub_zero _).symm
    rw [takeCalls, ite_eq_left empty]
    exact Reach.keeps ⟨last, ⟨tail⟩, atDest, sameContext, W, m, _, zeroPost (credit.trans empty),
      size, free, lower, refundLow, upper, rest⟩
  · have nonzero : takePairCredit ctx W currency ≠ 0 := fun hzero => empty (credit.symm.trans hzero)
    have wordFits : delta.toNat < 2 ^ 127 := credit ▸ stage.fits nonzero
    have hasFunds : recipientTag currency = 0 → ¬ (W.state.get managerWord.toAddress).balance < delta :=
      credit ▸ stage.funds nonzero
    rw [takeCalls, ite_eq_right empty]
    obtain ⟨last, tail, calls, atDest, sameContext, _, W', m', balance, post, paid, pointerWord,
        lower, refundLow, upper, ready⟩ :=
      takePair_positiveDeltaWithWorldKeeps (postWorld := postWorld) (gFloor := gFloor) (spend := spend)
        (dFloor := dFloor) hc fork h empty wordFits credit
        (stage.distinct nonzero) (stage.unlocked nonzero) notStatic depth warm stage.installed
        (stage.ordinary nonzero) hasFunds size free pointer dest gas width room
        (fun site child beforeCall atCall spawned stack checkpointWorld pair =>
          success site child beforeCall atCall spawned stack checkpointWorld nonzero (credit ▸ pair))
    have more : balance - 162 ≤ G - c := by omega
    have refundLow' : G - (c + 36180 + spend) ≤ balance - 162 := by omega
    have rest : Sh W' last.state S m' (balance - 162) 0 :=
      ready.regas (Nat.zero_le _) (Nat.sub_zero _).symm
    exact ⟨last, tail, Blanc.Chain.CallView.CallsAre.mono
      (.cons (fun _ _ h => ⟨h.1, fun _ _ _ found => h.1.paymentFloors h.2 found⟩) .nil) calls,
      atDest, sameContext, W', m', balance - 162,
      post, paid, pointerWord, Nat.sub_le_sub_right lower 162, refundLow', more, rest⟩

/-- Dispatch the checked credit and express the continuation's gas as a
fresh remaining balance for the next stage. -/
private theorem takePair_branchCredit {ctx : CallContext} {s : Frame.State} {W : World}
    {delta currency selected ret : U256} {S : List U256} {m : Memory}
    {G c q gFloor spend dFloor : Nat} {postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (delta :: selected :: currency :: ret :: S) m G c)
    (credit : takePairCredit ctx W currency = delta)
    (stage : TakePairStage ctx W currency selected)
    (notStatic : ctx.isStatic = false) (depth : 2 + dFloor ≤ ctx.depthLeft)
    (warm : managerWord.toAddress ∈ s.accessedAddresses)
    (size : m.size = 992) (free : m.wordAt 0x40 = q.toU256)
    (pointer : q = 0x2a0 ∨ q = 0x340 ∨ q = 0x2c0 ∨ q = 0x360)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : c + takePairArmGas gFloor ≤ G) (width : G < 2 ^ 256) (room : S.length + 16 < 1024)
    (zeroPost : takePairCredit ctx W currency = 0 → postWorld W)
    (success : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x39bb, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call q 0, false⟩ 0x3f52) →
      child.checkpoint.stack = q.toU256 :: ret :: S → child.checkpoint.world = W →
      takePairCredit ctx W currency ≠ 0 →
      TakePairTransferBounded child (recipientTag currency)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency))
        gFloor spend dFloor (G + 2300) postWorld) :
    ReachAny ⟨0x39bb, ctx, s⟩ fun e => e.pc = ret.toNat ∧ e.context = ctx ∧
      ∃ W' m' remaining, postWorld W' ∧ m'.size = 992 ∧ m'.wordAt 0x40 = q.toU256 ∧
        (G - (c + 390)) / 64 - 162 ≤ remaining ∧ G - (c + 36180 + spend) ≤ remaining ∧
        remaining ≤ G - c ∧ Sh W' e.state S m' remaining 0 :=
  (takePair_branchCreditKeeps hc fork h credit stage notStatic depth warm size free pointer dest gas
    width room zeroPost fun site child path atCall spawn stack world live _ =>
      success site child path atCall spawn stack world live).any

/-- `takePair_applyCredit`, keeping the arm's calls (`takeCalls`). -/
private theorem takePair_applyCreditKeepsAt {ctx : CallContext} {s : Frame.State} {W : World}
    {currency selected ret : U256} {S : List U256} {m : Memory}
    {G c q gFloor spend dFloor T : Nat} {postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (takePairCredit ctx W currency :: currency :: 0x39bb ::
      selected :: currency :: ret :: S) m G c)
    (stage : TakePairStage ctx W currency selected)
    (notStatic : ctx.isStatic = false) (depth : 2 + dFloor ≤ ctx.depthLeft)
    (warm : managerWord.toAddress ∈ s.accessedAddresses)
    (size : m.size = 992) (free : m.wordAt 0x40 = q.toU256)
    (pointer : q = 0x2a0 ∨ q = 0x340 ∨ q = 0x2c0 ∨ q = 0x360)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : c + 38 + takePairArmGasOf currency T gFloor ≤ G) (width : G < 2 ^ 256) (room : S.length + 16 < 1024)
    (zeroPost : takePairCredit ctx W currency = 0 → postWorld W)
    (success : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x4e08, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call q 0, false⟩ 0x3f52) →
      child.checkpoint.stack = q.toU256 :: ret :: S → child.checkpoint.world = W →
      takePairCredit ctx W currency ≠ 0 →
      TakeOfPair currency selected (takePairCredit ctx W currency) child →
      TakePairTransferBounded child (recipientTag currency)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency))
        gFloor spend dFloor (G + 2300) postWorld)
    (tariff : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x4e08, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call q 0, false⟩ 0x3f52) →
      child.checkpoint.stack = q.toU256 :: ret :: S → child.checkpoint.world = W →
      TakeOfPair currency selected (takePairCredit ctx W currency) child → recipientTag currency = 0 →
      PoolManager.GasUnlock.TakeTariffWithin child selected.toAddress
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency)) T) :
    ReachKeeps ⟨0x4e08, ctx, s⟩ (Blanc.Chain.CallView.CallsAre ·
      (takeCallsAt ctx currency selected (takePairCredit ctx W currency) W gFloor dFloor))
      fun e => e.pc = ret.toNat ∧ e.context = ctx ∧
      ∃ W' m' remaining, postWorld W' ∧ m'.size = 992 ∧ m'.wordAt 0x40 = q.toU256 ∧
        (G - (c + 38 + 390)) / 64 - 162 ≤ remaining ∧ G - (c + 38 + 162 + 390 + takeSpendOf currency T + spend) ≤ remaining ∧
        remaining ≤ G - (c + 38) ∧ Sh W' e.state S m' remaining 0 := by
  obtain ⟨⟨pc, actual, state⟩, ⟨guard⟩, atGuard, sameContext, ready⟩ :=
    currencyDelta_nonnegative hc fork h stage.nonnegative
      (Nat.le_trans (Nat.le_add_right (c + 38) (takePairArmGasOf currency T gFloor)) gas)
      (by simp only [List.length_cons]; omega)
  change pc = 0x39bb at atGuard
  change actual = ctx at sameContext
  subst pc
  subst actual
  obtain ⟨last, tail, calls, atDest, sameContext, W', m', remaining, post, paid, pointerWord,
      lower, refundLow, upper, returned⟩ :=
    takePair_branchCreditKeepsAt (c := c + 38) (gFloor := gFloor) (spend := spend) (dFloor := dFloor) (T := T)
      (postWorld := postWorld) hc fork ready
      (Eq.refl (takePairCredit ctx W currency)) stage notStatic depth
      (guard.1.warm warm) size free pointer dest gas width room zeroPost
      (fun site child ⟨beforeCall⟩ atCall spawn stack checkpointWorld nonzero pair =>
        success site child ⟨Frame.Run.append guard.1 beforeCall⟩ atCall spawn stack checkpointWorld nonzero
          pair)
      (fun site child ⟨beforeCall⟩ atCall spawn stack checkpointWorld pair native =>
        tariff site child ⟨Frame.Run.append guard.1 beforeCall⟩ atCall spawn stack checkpointWorld pair native)
  exact ReachKeeps.prefix guard ⟨last, tail, calls, atDest, sameContext, W', m', remaining, post, paid,
    pointerWord, lower, refundLow, upper, returned⟩

/-- `takePair_applyCredit`, keeping the arm's calls (`takeCalls`). -/
private theorem takePair_applyCreditKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {currency selected ret : U256} {S : List U256} {m : Memory}
    {G c q gFloor spend dFloor : Nat} {postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (takePairCredit ctx W currency :: currency :: 0x39bb ::
      selected :: currency :: ret :: S) m G c)
    (stage : TakePairStage ctx W currency selected)
    (notStatic : ctx.isStatic = false) (depth : 2 + dFloor ≤ ctx.depthLeft)
    (warm : managerWord.toAddress ∈ s.accessedAddresses)
    (size : m.size = 992) (free : m.wordAt 0x40 = q.toU256)
    (pointer : q = 0x2a0 ∨ q = 0x340 ∨ q = 0x2c0 ∨ q = 0x360)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : c + 38 + takePairArmGas gFloor ≤ G) (width : G < 2 ^ 256) (room : S.length + 16 < 1024)
    (zeroPost : takePairCredit ctx W currency = 0 → postWorld W)
    (success : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x4e08, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call q 0, false⟩ 0x3f52) →
      child.checkpoint.stack = q.toU256 :: ret :: S → child.checkpoint.world = W →
      takePairCredit ctx W currency ≠ 0 →
      TakeOfPair currency selected (takePairCredit ctx W currency) child →
      TakePairTransferBounded child (recipientTag currency)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency))
        gFloor spend dFloor (G + 2300) postWorld) :
    ReachKeeps ⟨0x4e08, ctx, s⟩ (Blanc.Chain.CallView.CallsAre ·
      (takeCalls ctx currency selected (takePairCredit ctx W currency) W (some (gFloor, dFloor))))
      fun e => e.pc = ret.toNat ∧ e.context = ctx ∧
      ∃ W' m' remaining, postWorld W' ∧ m'.size = 992 ∧ m'.wordAt 0x40 = q.toU256 ∧
        (G - (c + 38 + 390)) / 64 - 162 ≤ remaining ∧ G - (c + 38 + 36180 + spend) ≤ remaining ∧
        remaining ≤ G - (c + 38) ∧ Sh W' e.state S m' remaining 0 := by
  obtain ⟨⟨pc, actual, state⟩, ⟨guard⟩, atGuard, sameContext, ready⟩ :=
    currencyDelta_nonnegative hc fork h stage.nonnegative
      (Nat.le_trans (Nat.le_add_right (c + 38) (takePairArmGas gFloor)) gas)
      (by simp only [List.length_cons]; omega)
  change pc = 0x39bb at atGuard
  change actual = ctx at sameContext
  subst pc
  subst actual
  obtain ⟨last, tail, calls, atDest, sameContext, W', m', remaining, post, paid, pointerWord,
      lower, refundLow, upper, returned⟩ :=
    takePair_branchCreditKeeps (c := c + 38) (gFloor := gFloor) (spend := spend) (dFloor := dFloor)
      (postWorld := postWorld) hc fork ready
      (Eq.refl (takePairCredit ctx W currency)) stage notStatic depth
      (guard.1.warm warm) size free pointer dest gas width room zeroPost
      (fun site child ⟨beforeCall⟩ atCall spawn stack checkpointWorld nonzero pair =>
        success site child ⟨Frame.Run.append guard.1 beforeCall⟩ atCall spawn stack checkpointWorld nonzero
          pair)
  exact ReachKeeps.prefix guard ⟨last, tail, calls, atDest, sameContext, W', m', remaining, post, paid,
    pointerWord, lower, refundLow, upper, returned⟩

/-- Starting with the actual query reply, take the nonnegative guard and
dispatch the zero/positive arm. Normalize the remaining gas before the
next stage. -/
private theorem takePair_applyCredit {ctx : CallContext} {s : Frame.State} {W : World}
    {currency selected ret : U256} {S : List U256} {m : Memory}
    {G c q gFloor spend dFloor : Nat} {postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (takePairCredit ctx W currency :: currency :: 0x39bb ::
      selected :: currency :: ret :: S) m G c)
    (stage : TakePairStage ctx W currency selected)
    (notStatic : ctx.isStatic = false) (depth : 2 + dFloor ≤ ctx.depthLeft)
    (warm : managerWord.toAddress ∈ s.accessedAddresses)
    (size : m.size = 992) (free : m.wordAt 0x40 = q.toU256)
    (pointer : q = 0x2a0 ∨ q = 0x340 ∨ q = 0x2c0 ∨ q = 0x360)
    (dest : jumpdestOk code ret.toNat = true)
    (gas : c + 38 + takePairArmGas gFloor ≤ G) (width : G < 2 ^ 256) (room : S.length + 16 < 1024)
    (zeroPost : takePairCredit ctx W currency = 0 → postWorld W)
    (success : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x4e08, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call q 0, false⟩ 0x3f52) →
      child.checkpoint.stack = q.toU256 :: ret :: S → child.checkpoint.world = W →
      takePairCredit ctx W currency ≠ 0 →
      TakePairTransferBounded child (recipientTag currency)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency))
        gFloor spend dFloor (G + 2300) postWorld) :
    ReachAny ⟨0x4e08, ctx, s⟩ fun e => e.pc = ret.toNat ∧ e.context = ctx ∧
      ∃ W' m' remaining, postWorld W' ∧ m'.size = 992 ∧ m'.wordAt 0x40 = q.toU256 ∧
        (G - (c + 38 + 390)) / 64 - 162 ≤ remaining ∧ G - (c + 38 + 36180 + spend) ≤ remaining ∧
        remaining ≤ G - (c + 38) ∧ Sh W' e.state S m' remaining 0 :=
  (takePair_applyCreditKeeps hc fork h stage notStatic depth warm size free pointer dest gas width
    room zeroPost fun site child path atCall spawn stack world live _ =>
      success site child path atCall spawn stack world live).any

/-- **The two takes' native sends within tariffs `T0` and `T1`**: from `r`, at each `TAKE_PAIR` take
the first (`p + 32`) and second (`p + 64`) arms spawn, when the arm's currency is ether, the take's
send is charged at most the arm's tariff (`PoolManager.GasUnlock.TakeTariffWithin`) on the take's
posted world. -/
def PairTariffs (r : Frame.Running) (p : Nat) (currency0 currency1 selected : U256) (W : World)
    (T0 T1 : Nat) : Prop :=
  (∀ site child, Nonempty (Frame.Run.Prefix r site) → site.pc = 0x3f51 →
      step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      TakeOfPair currency0 selected (takePairCredit r.context W currency0) child →
      recipientTag currency0 = 0 →
      PoolManager.GasUnlock.TakeTariffWithin child selected.toAddress
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress
          (currencyDeltaKey r.context currency0)) T0) ∧
  (∀ site child, Nonempty (Frame.Run.Prefix r site) → site.pc = 0x3f51 →
      step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 →
      TakeOfPair currency1 selected (takePairCredit r.context child.checkpoint.world currency1) child →
      recipientTag currency1 = 0 →
      PoolManager.GasUnlock.TakeTariffWithin child selected.toAddress
        (PoolManager.GasUnlock.takePostedWorld child.checkpoint.world managerWord.toAddress
          (currencyDeltaKey r.context currency1)) T1)

/-- The worst tariffs need nothing. -/
theorem PairTariffs.worst (r : Frame.Running) (p : Nat) (currency0 currency1 selected : U256)
    (W : World) : PairTariffs r p currency0 currency1 selected W 36600 36600 :=
  ⟨fun _ _ _ _ _ _ _ _ _ => PoolManager.GasUnlock.TakeTariffWithin.worst _ _ _,
    fun _ _ _ _ _ _ _ _ => PoolManager.GasUnlock.TakeTariffWithin.worst _ _ _⟩

/-- Tariffs from `r` hold from any frame `r` runs to, in its context. -/
theorem PairTariffs.of_prefix {r : Frame.Running} {pc : Nat} {st : Frame.State} {p : Nat}
    {currency0 currency1 selected : U256} {W : World} {T0 T1 : Nat}
    (pre : Frame.Run.Prefix r ⟨pc, r.context, st⟩)
    (h : PairTariffs r p currency0 currency1 selected W T0 T1) :
    PairTariffs ⟨pc, r.context, st⟩ p currency0 currency1 selected W T0 T1 :=
  ⟨fun site child ⟨path⟩ => h.1 site child ⟨Frame.Run.append pre path⟩,
    fun site child ⟨path⟩ => h.2 site child ⟨Frame.Run.append pre path⟩⟩

private def takeTransferReturn_withPost {child : Frame} {P Q : World → Prop}
    (result : PoolManager.GasUnlock.TakeTransferReturn child P) (post : Q result.world) :
    PoolManager.GasUnlock.TakeTransferReturn child Q :=
  { output := result.output
    gas := result.gas
    meter := result.meter
    world := result.world
    sub := result.sub
    trail := result.trail
    settled := result.settled
    post := post }

private theorem takePair_finishCallbackWithMiddleCoreWithQueriesAt (query : QueryObservation) {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected : U256} {m : Memory} {G c p g0 g1 spend0 spend1 d0 d1 T0 T1 : Nat}
    {middle postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [currency0, currency1, selected, 0x2b5, 0x379e, 1, 1, 0x1957,
      0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320)
    (gas0 : c + 3943 + takePairArmGasOf currency0 T0 g0 ≤ G)
    (gas1 : c + 3943 + 162 + 390 + takeSpendOf currency0 T0 + spend0 +
        (3928 + takePairSecondArmGasOf currency1 T1 g1) ≤ G ∨
      c + 4333 + 64 * (162 + (3928 + takePairSecondArmGasOf currency1 T1 g1)) ≤ G)
    (width : G < 2 ^ 256)
    (stage0 : TakePairStage ctx W currency0 selected)
    (skip0 : takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected ∧ middle W)
    (skip1 : ∀ W', TakePairStage ctx W' currency1 selected → middle W' →
      takePairCredit ctx W' currency1 = 0 → postWorld W')
    (transfer0 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakeOfPair currency0 selected (takePairCredit ctx W currency0) child →
      TakePairTransferBounded child (recipientTag currency0)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency0))
        g0 spend0 d0 (G + 2300) (fun W' => TakePairStage ctx W' currency1 selected ∧ middle W'))
    (transfer1 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → middle child.checkpoint.world →
      takePairCredit ctx child.checkpoint.world currency1 ≠ 0 →
      TakeOfPair currency1 selected (takePairCredit ctx child.checkpoint.world currency1) child →
      TakePairTransferBounded child (recipientTag currency1)
        (PoolManager.GasUnlock.takePostedWorld child.checkpoint.world managerWord.toAddress
          (currencyDeltaKey ctx currency1))
        g1 spend1 d1 (G + 2300) postWorld)
    (tariffs : PairTariffs ⟨0x412c, ctx, s⟩ p currency0 currency1 selected W T0 T1) :
    ∃ out W1, RunKeeps ⟨0x412c, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (takePairObservedCallsAt query ctx currency0 currency1 selected
        (takePairCredit ctx W currency0) (takePairCredit ctx W1 currency1) W W1 g0 d0 g1 d1)) ∧
      TakePairStage ctx W1 currency1 selected ∧ middle W1 ∧ postWorld out.world := by
  have q1 : p + 32 = 0x2a0 ∨ p + 32 = 0x340 := by rcases pointer with rfl | rfl <;> decide
  have q2 : (p + 32) + 32 = 0x2c0 ∨ (p + 32) + 32 = 0x360 := by
    rcases pointer with rfl | rfl <;> decide
  have q2Word : ((p + 32) + 32).toU256 = 0x2c0 ∨ ((p + 32) + 32).toU256 = 0x360 := by
    rcases pointer with rfl | rfl <;> decide
  have atDepth : ctx.depthLeft ≠ 0 := by omega
  have firstQueryGas : c + 4000 ≤ G := by unfold takePairArmGasOf takePairArmGasAt inv64 at gas0; omega
  let S : List U256 := [0x379e, 1, 1, 0x1957, 0xa4, 2, 2, 0xe4, 0x91dd7346]
  have start : Sh W s (currency0 :: currency1 :: selected :: 0x2b5 :: S) m G c := h
  obtain ⟨⟨pc, actual, state⟩, query0, calls0, atReply, sameContext, warm0, charge0, memory0,
      rate0, paid0, free0, ready0⟩ :=
    takePair_firstDeltaRoundTripWithQueries query hc fork start size free pointer firstQueryGas width
      (by simp only [S, List.length_cons, List.length_nil]; decide) stage0.installed atDepth
  change pc = 0x4e08 at atReply
  change actual = ctx at sameContext
  subst pc
  subst actual
  obtain ⟨⟨pc, actual, state1⟩, take0, callsTake0, atMiddle, sameContext, W1, m1, G1,
      ⟨stage1, middle1⟩, size1, free1, lower1, refund1, upper1, ready1⟩ :=
    takePair_applyCreditKeepsAt (gFloor := g0) (spend := spend0) (dFloor := d0) (T := T0)
      (postWorld := fun W' => TakePairStage ctx W' currency1 selected ∧ middle W')
      hc fork ready0 stage0 notStatic (by omega) warm0 paid0 free0
      (q1.elim Or.inl (fun hq => Or.inr (Or.inl hq)))
      (by decide +kernel) (by omega) width (by simp only [S, List.length_cons, List.length_nil]; decide) skip0
      (fun site child ⟨beforeCall⟩ atCall spawn stack checkpointWorld nonzero pair =>
        transfer0 site child ⟨Frame.Run.append query0 beforeCall⟩ atCall spawn
          (by simp only [stack, List.getElem?_cons_succ, List.getElem?_cons_zero]) checkpointWorld nonzero pair)
      (fun site child ⟨beforeCall⟩ atCall spawn stack checkpointWorld pair native =>
        tariffs.1 site child ⟨Frame.Run.append query0 beforeCall⟩ atCall spawn
          (by simp only [stack, List.getElem?_cons_succ, List.getElem?_cons_zero]) checkpointWorld pair native)
  change pc = 0x413e at atMiddle
  change actual = ctx at sameContext
  subst pc
  subst actual
  have secondBudget : 3928 + takePairSecondArmGasOf currency1 T1 g1 ≤ G1 := by
    rcases gas1 with hRef | hRes
    · omega
    · omega
  have armBelow : takePairArmGasOf currency1 T1 g1 ≤ takePairSecondArmGasOf currency1 T1 g1 :=
    takePairArmGasAt_le_second _ _ _
  have exitFloor : 36871 ≤ takePairSecondArmGasOf currency1 T1 g1 := le_takePairSecondArmGasAt _ _ _
  have secondQueryGas : 0 + 3985 ≤ G1 := by omega
  have width1 : G1 < 2 ^ 256 := by omega
  obtain ⟨⟨pc, actual, state2⟩, query1, calls1, atReply, sameContext, warm1, charge1, memory1,
      rate1, paid1, free2, ready2⟩ :=
    takePair_secondDeltaRoundTripWithQueries query hc fork ready1 size1 free1 q1 secondQueryGas width1
      (by simp only [S, List.length_cons, List.length_nil]; decide) stage1.installed atDepth
  change pc = 0x4e08 at atReply
  change actual = ctx at sameContext
  subst pc
  subst actual
  have arm1Gas : 0 + 1290 + charge1 + 38 + takePairArmGasOf currency1 T1 g1 ≤ G1 := by
    omega
  obtain ⟨⟨pc, actual, state3⟩, take1, callsTake1, atReturn, sameContext, W2, m2, G2, post,
      size2, free3, lower2, _, _, ready3⟩ :=
    takePair_applyCreditKeepsAt (gFloor := g1) (spend := spend1) (dFloor := d1) (T := T1)
      (postWorld := postWorld) hc fork ready2 stage1 notStatic (by omega) warm1 paid1 free2
      (Or.inr (Or.inr q2)) (by decide +kernel) arm1Gas width1
      (by simp only [S, List.length_cons, List.length_nil]; decide) (skip1 W1 stage1 middle1)
      (fun site child ⟨beforeCall⟩ atCall spawn stack checkpointWorld nonzero pair => by
        intro running nestedSite nested entered beforeTransfer atTransfer spawnedTransfer posted
          nestedGasFloor nestedGasUpper nestedDepth nestedStatic nestedSpawn
        have raw := transfer1 site child
          ⟨Frame.Run.append query0 (Frame.Run.append take0 (Frame.Run.append query1 beforeCall))⟩
          atCall (by simpa only [Nat.add_assoc] using spawn)
          (by simp only [stack, List.getElem?_cons_succ, List.getElem?_cons_zero])
          (checkpointWorld.symm ▸ middle1) (checkpointWorld.symm ▸ nonzero)
          (by rw [checkpointWorld]; exact pair)
          running nestedSite nested entered beforeTransfer atTransfer spawnedTransfer
          (by simpa only [checkpointWorld] using posted)
          nestedGasFloor (nestedGasUpper.trans (Nat.add_le_add_right (upper1.trans (Nat.sub_le _ _)) 2300))
          nestedDepth nestedStatic nestedSpawn
        exact raw)
      (fun site child ⟨beforeCall⟩ atCall spawn stack checkpointWorld pair native => by
        subst checkpointWorld
        exact tariffs.2 site child
          ⟨Frame.Run.append query0 (Frame.Run.append take0 (Frame.Run.append query1 beforeCall))⟩
          atCall (by simpa only [Nat.add_assoc] using spawn)
          (by simp only [stack, List.getElem?_cons_succ, List.getElem?_cons_zero]) pair native)
  change pc = 0x2b5 at atReturn
  change actual = ctx at sameContext
  subst pc
  subst actual
  have exitGas : 0 + 408 ≤ G2 := by
    omega
  obtain ⟨out, ⟨tail, callsTail⟩, world, _⟩ :=
    takePair_returnAfterLoopKeeps hc fork ready3 size2 free3 q2Word exitGas
  refine ⟨out, W1, ⟨Frame.Run.append query0
    (Frame.Run.append take0 (Frame.Run.append query1 (Frame.Run.append take1 tail))), ?_⟩,
    stage1, middle1, world.symm ▸ post⟩
  simp only [Blanc.Chain.CallView.tried_append, Blanc.Chain.CallView.calls_append]
  exact takePairObservedCallsAt_are query calls0 callsTake0 calls1 callsTake1 callsTail

private theorem takePair_finishCallbackWithMiddleCoreWithQueries (query : QueryObservation) {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected : U256} {m : Memory} {G c p g0 g1 spend0 spend1 d0 d1 : Nat}
    {middle postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [currency0, currency1, selected, 0x2b5, 0x379e, 1, 1, 0x1957,
      0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320)
    (gas0 : c + 3943 + takePairArmGas g0 ≤ G)
    (gas1 : c + 40123 + spend0 + takePairSecondGas g1 ≤ G ∨
      c + 4333 + 64 * (162 + takePairSecondGas g1) ≤ G)
    (width : G < 2 ^ 256)
    (stage0 : TakePairStage ctx W currency0 selected)
    (skip0 : takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected ∧ middle W)
    (skip1 : ∀ W', TakePairStage ctx W' currency1 selected → middle W' →
      takePairCredit ctx W' currency1 = 0 → postWorld W')
    (transfer0 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakeOfPair currency0 selected (takePairCredit ctx W currency0) child →
      TakePairTransferBounded child (recipientTag currency0)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency0))
        g0 spend0 d0 (G + 2300) (fun W' => TakePairStage ctx W' currency1 selected ∧ middle W'))
    (transfer1 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → middle child.checkpoint.world →
      takePairCredit ctx child.checkpoint.world currency1 ≠ 0 →
      TakeOfPair currency1 selected (takePairCredit ctx child.checkpoint.world currency1) child →
      TakePairTransferBounded child (recipientTag currency1)
        (PoolManager.GasUnlock.takePostedWorld child.checkpoint.world managerWord.toAddress
          (currencyDeltaKey ctx currency1))
        g1 spend1 d1 (G + 2300) postWorld) :
    ∃ out W1, RunKeeps ⟨0x412c, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (takePairObservedCalls query ctx currency0 currency1 selected
        (takePairCredit ctx W currency0) (takePairCredit ctx W1 currency1) W W1 (some (g0, d0)) (some (g1, d1)))) ∧
      TakePairStage ctx W1 currency1 selected ∧ middle W1 ∧ postWorld out.world := by
  have q1 : p + 32 = 0x2a0 ∨ p + 32 = 0x340 := by rcases pointer with rfl | rfl <;> decide
  have q2 : (p + 32) + 32 = 0x2c0 ∨ (p + 32) + 32 = 0x360 := by
    rcases pointer with rfl | rfl <;> decide
  have q2Word : ((p + 32) + 32).toU256 = 0x2c0 ∨ ((p + 32) + 32).toU256 = 0x360 := by
    rcases pointer with rfl | rfl <;> decide
  have atDepth : ctx.depthLeft ≠ 0 := by omega
  have firstQueryGas : c + 4000 ≤ G := by unfold takePairArmGas inv64 at gas0; omega
  let S : List U256 := [0x379e, 1, 1, 0x1957, 0xa4, 2, 2, 0xe4, 0x91dd7346]
  have start : Sh W s (currency0 :: currency1 :: selected :: 0x2b5 :: S) m G c := h
  obtain ⟨⟨pc, actual, state⟩, query0, calls0, atReply, sameContext, warm0, charge0, memory0,
      rate0, paid0, free0, ready0⟩ :=
    takePair_firstDeltaRoundTripWithQueries query hc fork start size free pointer firstQueryGas width
      (by simp only [S, List.length_cons, List.length_nil]; decide) stage0.installed atDepth
  change pc = 0x4e08 at atReply
  change actual = ctx at sameContext
  subst pc
  subst actual
  obtain ⟨⟨pc, actual, state1⟩, take0, callsTake0, atMiddle, sameContext, W1, m1, G1,
      ⟨stage1, middle1⟩, size1, free1, lower1, refund1, upper1, ready1⟩ :=
    takePair_applyCreditKeeps (gFloor := g0) (spend := spend0) (dFloor := d0)
      (postWorld := fun W' => TakePairStage ctx W' currency1 selected ∧ middle W')
      hc fork ready0 stage0 notStatic (by omega) warm0 paid0 free0
      (q1.elim Or.inl (fun hq => Or.inr (Or.inl hq)))
      (by decide +kernel) (by omega) width (by simp only [S, List.length_cons, List.length_nil]; decide) skip0
      (fun site child ⟨beforeCall⟩ atCall spawn stack checkpointWorld nonzero pair =>
        transfer0 site child ⟨Frame.Run.append query0 beforeCall⟩ atCall spawn
          (by simp only [stack, List.getElem?_cons_succ, List.getElem?_cons_zero]) checkpointWorld nonzero pair)
  change pc = 0x413e at atMiddle
  change actual = ctx at sameContext
  subst pc
  subst actual
  have secondBudget : takePairSecondGas g1 ≤ G1 := by
    rcases gas1 with hRef | hRes
    · omega
    · omega
  have secondQueryGas : 0 + 3985 ≤ G1 := by unfold takePairSecondGas takePairArmGas inv64 at secondBudget; omega
  have width1 : G1 < 2 ^ 256 := by omega
  obtain ⟨⟨pc, actual, state2⟩, query1, calls1, atReply, sameContext, warm1, charge1, memory1,
      rate1, paid1, free2, ready2⟩ :=
    takePair_secondDeltaRoundTripWithQueries query hc fork ready1 size1 free1 q1 secondQueryGas width1
      (by simp only [S, List.length_cons, List.length_nil]; decide) stage1.installed atDepth
  change pc = 0x4e08 at atReply
  change actual = ctx at sameContext
  subst pc
  subst actual
  have arm1Gas : 0 + 1290 + charge1 + 38 + takePairArmGas g1 ≤ G1 := by
    unfold takePairSecondGas at secondBudget
    omega
  obtain ⟨⟨pc, actual, state3⟩, take1, callsTake1, atReturn, sameContext, W2, m2, G2, post,
      size2, free3, lower2, _, _, ready3⟩ :=
    takePair_applyCreditKeeps (gFloor := g1) (spend := spend1) (dFloor := d1)
      (postWorld := postWorld) hc fork ready2 stage1 notStatic (by omega) warm1 paid1 free2
      (Or.inr (Or.inr q2)) (by decide +kernel) arm1Gas width1
      (by simp only [S, List.length_cons, List.length_nil]; decide) (skip1 W1 stage1 middle1)
      (fun site child ⟨beforeCall⟩ atCall spawn stack checkpointWorld nonzero pair => by
        intro running nestedSite nested entered beforeTransfer atTransfer spawnedTransfer posted
          nestedGasFloor nestedGasUpper nestedDepth nestedStatic nestedSpawn
        have raw := transfer1 site child
          ⟨Frame.Run.append query0 (Frame.Run.append take0 (Frame.Run.append query1 beforeCall))⟩
          atCall (by simpa only [Nat.add_assoc] using spawn)
          (by simp only [stack, List.getElem?_cons_succ, List.getElem?_cons_zero])
          (checkpointWorld.symm ▸ middle1) (checkpointWorld.symm ▸ nonzero)
          (by rw [checkpointWorld]; exact pair)
          running nestedSite nested entered beforeTransfer atTransfer spawnedTransfer
          (by simpa only [checkpointWorld] using posted)
          nestedGasFloor (nestedGasUpper.trans (Nat.add_le_add_right (upper1.trans (Nat.sub_le _ _)) 2300))
          nestedDepth nestedStatic nestedSpawn
        exact raw)
  change pc = 0x2b5 at atReturn
  change actual = ctx at sameContext
  subst pc
  subst actual
  have exitGas : 0 + 408 ≤ G2 := by
    unfold takePairSecondGas takePairArmGas inv64 at secondBudget
    omega
  obtain ⟨out, ⟨tail, callsTail⟩, world, _⟩ :=
    takePair_returnAfterLoopKeeps hc fork ready3 size2 free3 q2Word exitGas
  refine ⟨out, W1, ⟨Frame.Run.append query0
    (Frame.Run.append take0 (Frame.Run.append query1 (Frame.Run.append take1 tail))), ?_⟩,
    stage1, middle1, world.symm ▸ post⟩
  simp only [Blanc.Chain.CallView.tried_append, Blanc.Chain.CallView.calls_append]
  exact takePairObservedCalls_are query calls0 callsTake0 calls1 callsTake1 callsTail

private theorem takePair_finishCallbackWithMiddleCoreKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected : U256} {m : Memory} {G c p g0 g1 spend0 spend1 d0 d1 : Nat}
    {middle postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [currency0, currency1, selected, 0x2b5, 0x379e, 1, 1, 0x1957,
      0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320)
    (gas0 : c + 3943 + takePairArmGas g0 ≤ G)
    (gas1 : c + 40123 + spend0 + takePairSecondGas g1 ≤ G ∨
      c + 4333 + 64 * (162 + takePairSecondGas g1) ≤ G)
    (width : G < 2 ^ 256)
    (stage0 : TakePairStage ctx W currency0 selected)
    (skip0 : takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected ∧ middle W)
    (skip1 : ∀ W', TakePairStage ctx W' currency1 selected → middle W' →
      takePairCredit ctx W' currency1 = 0 → postWorld W')
    (transfer0 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakePairTransferBounded child (recipientTag currency0)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency0))
        g0 spend0 d0 (G + 2300) (fun W' => TakePairStage ctx W' currency1 selected ∧ middle W'))
    (transfer1 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → middle child.checkpoint.world →
      takePairCredit ctx child.checkpoint.world currency1 ≠ 0 →
      TakePairTransferBounded child (recipientTag currency1)
        (PoolManager.GasUnlock.takePostedWorld child.checkpoint.world managerWord.toAddress
          (currencyDeltaKey ctx currency1))
        g1 spend1 d1 (G + 2300) postWorld) :
    ∃ out W1, RunKeeps ⟨0x412c, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (takePairCalls ctx currency0 currency1 selected
        (takePairCredit ctx W currency0) (takePairCredit ctx W1 currency1) W W1)) ∧
      TakePairStage ctx W1 currency1 selected ∧ middle W1 ∧ postWorld out.world :=
  let ⟨out, W1, run, rest⟩ := takePair_finishCallbackWithMiddleCoreWithQueries .message (ctx := ctx) (s := s) (W := W)
    (currency0 := currency0) (currency1 := currency1) (selected := selected) (m := m) (G := G) (c := c)
    (p := p) (g0 := g0) (g1 := g1) (spend0 := spend0) (spend1 := spend1) (d0 := d0) (d1 := d1)
    (middle := middle) (postWorld := postWorld) hc fork h notStatic depth size free pointer gas0 gas1 width
    stage0 skip0 skip1 (fun site child path atCall spawn stack world live _ =>
      transfer0 site child path atCall spawn stack world live)
    (fun site child path atCall spawn stack mid live _ => transfer1 site child path atCall spawn stack mid live)
  ⟨out, W1, run.mono (fun _ seen => takePairObservedCalls_forgetFloors .message seen), rest⟩

private theorem takePair_finishCallbackWithMiddleCore {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected : U256} {m : Memory} {G c p g0 g1 spend0 spend1 d0 d1 : Nat}
    {middle postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [currency0, currency1, selected, 0x2b5, 0x379e, 1, 1, 0x1957,
      0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320)
    (gas0 : c + 3943 + takePairArmGas g0 ≤ G)
    (gas1 : c + 40123 + spend0 + takePairSecondGas g1 ≤ G ∨
      c + 4333 + 64 * (162 + takePairSecondGas g1) ≤ G)
    (width : G < 2 ^ 256)
    (stage0 : TakePairStage ctx W currency0 selected)
    (skip0 : takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected ∧ middle W)
    (skip1 : ∀ W', TakePairStage ctx W' currency1 selected → middle W' →
      takePairCredit ctx W' currency1 = 0 → postWorld W')
    (transfer0 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakePairTransferBounded child (recipientTag currency0)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency0))
        g0 spend0 d0 (G + 2300) (fun W' => TakePairStage ctx W' currency1 selected ∧ middle W'))
    (transfer1 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → middle child.checkpoint.world →
      takePairCredit ctx child.checkpoint.world currency1 ≠ 0 →
      TakePairTransferBounded child (recipientTag currency1)
        (PoolManager.GasUnlock.takePostedWorld child.checkpoint.world managerWord.toAddress
          (currencyDeltaKey ctx currency1))
        g1 spend1 d1 (G + 2300) postWorld) :
    ∃ out, Nonempty (Frame.Run ⟨0x412c, ctx, s⟩
      (.exit (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out)))) ∧ postWorld out.world := by
  obtain ⟨out, _, run, _, _, post⟩ :=
    takePair_finishCallbackWithMiddleCoreKeeps (g0 := g0) (g1 := g1) (spend0 := spend0) (spend1 := spend1)
      (d0 := d0) (d1 := d1) (middle := middle) (postWorld := postWorld) hc fork h notStatic depth size
      free pointer gas0 gas1 width stage0 skip0 skip1 transfer0 transfer1
  exact ⟨out, run.nonempty, post⟩

/-- `takePair_finishCallbackWithMiddleWithQueries` by currency and tariff: both takes within
`takePairBodyGasOf currency0 currency1 T0 T1 g0 g1`, each payment given its floors (`takeCallsAt`). -/
private theorem takePair_finishCallbackWithMiddleWithQueriesAt (query : QueryObservation) {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected : U256} {m : Memory} {G c p g0 g1 d0 d1 T0 T1 : Nat}
    {middle postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [currency0, currency1, selected, 0x2b5, 0x379e, 1, 1, 0x1957,
      0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320)
    (gas : c + takePairBodyGasOf currency0 currency1 T0 T1 g0 g1 ≤ G) (width : G < 2 ^ 256)
    (stage0 : TakePairStage ctx W currency0 selected)
    (skip0 : takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected ∧ middle W)
    (skip1 : ∀ W', TakePairStage ctx W' currency1 selected → middle W' →
      takePairCredit ctx W' currency1 = 0 → postWorld W')
    (transfer0 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakeOfPair currency0 selected (takePairCredit ctx W currency0) child →
      TakePairTransferWithPostedWorld child (recipientTag currency0)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency0))
        g0 d0 (fun W' => TakePairStage ctx W' currency1 selected ∧ middle W'))
    (transfer1 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → middle child.checkpoint.world →
      takePairCredit ctx child.checkpoint.world currency1 ≠ 0 →
      TakeOfPair currency1 selected (takePairCredit ctx child.checkpoint.world currency1) child →
      TakePairTransferWithPostedWorld child (recipientTag currency1)
        (PoolManager.GasUnlock.takePostedWorld child.checkpoint.world managerWord.toAddress
          (currencyDeltaKey ctx currency1)) g1 d1 postWorld)
    (tariffs : PairTariffs ⟨0x412c, ctx, s⟩ p currency0 currency1 selected W T0 T1) :
    ∃ out W1, RunKeeps ⟨0x412c, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (takePairObservedCallsAt query ctx currency0 currency1 selected
        (takePairCredit ctx W currency0) (takePairCredit ctx W1 currency1) W W1 g0 d0 g1 d1)) ∧
      TakePairStage ctx W1 currency1 selected ∧ middle W1 ∧ postWorld out.world :=
  takePair_finishCallbackWithMiddleCoreWithQueriesAt query (T0 := T0) (T1 := T1) (g0 := g0) (g1 := g1)
    (spend0 := g0) (spend1 := g1) (d0 := d0) (d1 := d1) hc fork h notStatic depth size free pointer
    (by unfold takePairBodyGasOf takePairBodyGasAt at gas; unfold takePairArmGasOf; omega)
    (Or.inl (by
      unfold takePairBodyGasOf takePairBodyGasAt at gas
      unfold takePairSecondArmGasOf takeSpendOf
      omega))
    width stage0 skip0 skip1
    (fun site child path atCall spawn stack checkpointWorld nonzero pair =>
      takePairTransferWithPostedWorld_bounded
        (transfer0 site child path atCall spawn stack checkpointWorld nonzero pair))
    (fun site child path atCall spawn stack mid nonzero pair =>
      takePairTransferWithPostedWorld_bounded
        (transfer1 site child path atCall spawn stack mid nonzero pair))
    tariffs

/-- `takePair_finishCallbackWithMiddle`, keeping its calls: the two `exttload` queries and the takes
(`takePairCalls`), the second arm starting in the world `W1` the first left. -/
private theorem takePair_finishCallbackWithMiddleWithQueries (query : QueryObservation) {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected : U256} {m : Memory} {G c p g0 g1 d0 d1 : Nat}
    {middle postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [currency0, currency1, selected, 0x2b5, 0x379e, 1, 1, 0x1957,
      0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + takePairBodyGas g0 g1 ≤ G) (width : G < 2 ^ 256)
    (stage0 : TakePairStage ctx W currency0 selected)
    (skip0 : takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected ∧ middle W)
    (skip1 : ∀ W', TakePairStage ctx W' currency1 selected → middle W' →
      takePairCredit ctx W' currency1 = 0 → postWorld W')
    (transfer0 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakeOfPair currency0 selected (takePairCredit ctx W currency0) child →
      TakePairTransferWithPostedWorld child (recipientTag currency0)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency0))
        g0 d0 (fun W' => TakePairStage ctx W' currency1 selected ∧ middle W'))
    (transfer1 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → middle child.checkpoint.world →
      takePairCredit ctx child.checkpoint.world currency1 ≠ 0 →
      TakeOfPair currency1 selected (takePairCredit ctx child.checkpoint.world currency1) child →
      TakePairTransferWithPostedWorld child (recipientTag currency1)
        (PoolManager.GasUnlock.takePostedWorld child.checkpoint.world managerWord.toAddress
          (currencyDeltaKey ctx currency1)) g1 d1 postWorld)
    (keepFloors : Bool := false) :
    ∃ out W1, RunKeeps ⟨0x412c, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (takePairObservedCalls query ctx currency0 currency1 selected
        (takePairCredit ctx W currency0) (takePairCredit ctx W1 currency1) W W1
        (if keepFloors then some (g0, d0) else none) (if keepFloors then some (g1, d1) else none))) ∧
      TakePairStage ctx W1 currency1 selected ∧ middle W1 ∧ postWorld out.world := by
  obtain ⟨out, W1, run, rest⟩ :=
    takePair_finishCallbackWithMiddleCoreWithQueries query (g0 := g0) (g1 := g1) (spend0 := g0) (spend1 := g1)
    (d0 := d0) (d1 := d1) hc fork h notStatic depth size free pointer
    (by unfold takePairBodyGas at gas; omega)
    (Or.inl (by unfold takePairBodyGas at gas; omega))
    width stage0 skip0 skip1
    (fun site child path atCall spawn stack checkpointWorld nonzero pair =>
      takePairTransferWithPostedWorld_bounded
        (transfer0 site child path atCall spawn stack checkpointWorld nonzero pair))
    (fun site child path atCall spawn stack mid nonzero pair =>
      takePairTransferWithPostedWorld_bounded
        (transfer1 site child path atCall spawn stack mid nonzero pair))
  cases keepFloors
  · exact ⟨out, W1, run.mono (fun _ seen => takePairObservedCalls_forgetFloors query seen), rest⟩
  · exact ⟨out, W1, run, rest⟩

theorem takePair_finishCallbackWithMiddleKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected : U256} {m : Memory} {G c p g0 g1 d0 d1 : Nat}
    {middle postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [currency0, currency1, selected, 0x2b5, 0x379e, 1, 1, 0x1957,
      0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + takePairBodyGas g0 g1 ≤ G) (width : G < 2 ^ 256)
    (stage0 : TakePairStage ctx W currency0 selected)
    (skip0 : takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected ∧ middle W)
    (skip1 : ∀ W', TakePairStage ctx W' currency1 selected → middle W' →
      takePairCredit ctx W' currency1 = 0 → postWorld W')
    (transfer0 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency0)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency0))
        g0 d0 (fun W' => TakePairStage ctx W' currency1 selected ∧ middle W'))
    (transfer1 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → middle child.checkpoint.world →
      takePairCredit ctx child.checkpoint.world currency1 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency1)
        (PoolManager.GasUnlock.takePostedWorld child.checkpoint.world managerWord.toAddress
          (currencyDeltaKey ctx currency1)) g1 d1 postWorld) :
    ∃ out W1, RunKeeps ⟨0x412c, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (takePairCalls ctx currency0 currency1 selected
        (takePairCredit ctx W currency0) (takePairCredit ctx W1 currency1) W W1)) ∧
      TakePairStage ctx W1 currency1 selected ∧ middle W1 ∧ postWorld out.world :=
  takePair_finishCallbackWithMiddleWithQueries .message (ctx := ctx) (s := s) (W := W)
    (currency0 := currency0) (currency1 := currency1) (selected := selected) (m := m) (G := G) (c := c)
    (p := p) (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1) (middle := middle) (postWorld := postWorld) hc
    fork h notStatic depth size free pointer gas width stage0 skip0 skip1
    (fun site child path atCall spawn stack world live _ => transfer0 site child path atCall spawn stack world live)
    (fun site child path atCall spawn stack mid live _ => transfer1 site child path atCall spawn stack mid live)

/-- Execute the two takes while preserving a caller-selected property of the
intermediate world through the second credit's zero and positive branches. -/
theorem takePair_finishCallbackWithMiddle {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected : U256} {m : Memory} {G c p g0 g1 d0 d1 : Nat}
    {middle postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [currency0, currency1, selected, 0x2b5, 0x379e, 1, 1, 0x1957,
      0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + takePairBodyGas g0 g1 ≤ G) (width : G < 2 ^ 256)
    (stage0 : TakePairStage ctx W currency0 selected)
    (skip0 : takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected ∧ middle W)
    (skip1 : ∀ W', TakePairStage ctx W' currency1 selected → middle W' →
      takePairCredit ctx W' currency1 = 0 → postWorld W')
    (transfer0 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency0)
        (PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress (currencyDeltaKey ctx currency0))
        g0 d0 (fun W' => TakePairStage ctx W' currency1 selected ∧ middle W'))
    (transfer1 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → middle child.checkpoint.world →
      takePairCredit ctx child.checkpoint.world currency1 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency1)
        (PoolManager.GasUnlock.takePostedWorld child.checkpoint.world managerWord.toAddress
          (currencyDeltaKey ctx currency1)) g1 d1 postWorld) :
    ∃ out, Nonempty (Frame.Run ⟨0x412c, ctx, s⟩
      (.exit (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out)))) ∧ postWorld out.world :=
  let ⟨out, _, run, _, _, post⟩ := takePair_finishCallbackWithMiddleKeeps hc fork h notStatic depth
    size free pointer gas width stage0 skip0 skip1 transfer0 transfer1
  ⟨out, run.nonempty, post⟩

/-- `takePair_finishCallback`, keeping its calls (`takePairCalls`). -/
theorem takePair_finishCallbackKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected : U256} {m : Memory} {G c p : Nat} {postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [currency0, currency1, selected, 0x2b5, 0x379e, 1, 1, 0x1957,
      0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 2890093 ≤ G) (width : G < 2 ^ 256)
    (stage0 : TakePairStage ctx W currency0 selected)
    (skip0 : takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected)
    (skip1 : ∀ W', TakePairStage ctx W' currency1 selected →
      takePairCredit ctx W' currency1 = 0 → postWorld W')
    (transfer0 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e →
      TakePairTransfer child (recipientTag currency0) (fun W' => TakePairStage ctx W' currency1 selected))
    (transfer1 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 →
      TakePairTransfer child (recipientTag currency1) postWorld) :
    ∃ out W1, RunKeeps ⟨0x412c, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (takePairCalls ctx currency0 currency1 selected
        (takePairCredit ctx W currency0) (takePairCredit ctx W1 currency1) W W1)) ∧
      TakePairStage ctx W1 currency1 selected ∧ postWorld out.world := by
  refine Exists.imp (fun _ => Exists.imp fun _ ⟨run, stage1, _, post⟩ => ⟨run, stage1, post⟩)
    (takePair_finishCallbackWithMiddleCoreKeeps (g0 := 0) (g1 := 0) (spend0 := G + 2300)
      (spend1 := G + 2300) (d0 := 0) (d1 := 0) (middle := fun _ => True) hc fork h notStatic
      (by omega) size free pointer
      (by unfold takePairArmGas inv64; omega)
      (Or.inr (by unfold takePairSecondGas takePairArmGas inv64; omega))
      width stage0 (fun zero => ⟨skip0 zero, trivial⟩)
      (fun W' stage _ => skip1 W' stage) ?_ ?_)
  · intro site child beforeCall atCall spawn stack _ _ running nestedSite nested entered run
      nestedAt nestedStep _ _ gasUpper _ _ _
    obtain ⟨result, accepted⟩ :=
      transfer0 site child beforeCall atCall spawn stack running nestedSite nested entered run nestedAt nestedStep
    let marked := takeTransferReturn_withPost
      (Q := fun w => TakePairStage ctx w currency1 selected ∧ True) result ⟨result.post, trivial⟩
    exact ⟨marked, gasUpper.trans (Nat.le_add_left _ _), accepted⟩
  · intro site child beforeCall atCall spawn stack _ _
    exact takePairTransfer_bounded (transfer1 site child beforeCall atCall spawn stack)

/-- The deployed two-currency TAKE_PAIR reads the second currency in the
world committed by the first arm and exits the callback with the ABI
encoding of empty bytes. -/
theorem takePair_finishCallback {ctx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected : U256} {m : Memory} {G c p : Nat} {postWorld : World → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [currency0, currency1, selected, 0x2b5, 0x379e, 1, 1, 0x1957,
      0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 2890093 ≤ G) (width : G < 2 ^ 256)
    (stage0 : TakePairStage ctx W currency0 selected)
    (skip0 : takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected)
    (skip1 : ∀ W', TakePairStage ctx W' currency1 selected →
      takePairCredit ctx W' currency1 = 0 → postWorld W')
    (transfer0 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e →
      TakePairTransfer child (recipientTag currency0) (fun W' => TakePairStage ctx W' currency1 selected))
    (transfer1 : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 →
      TakePairTransfer child (recipientTag currency1) postWorld) :
    ∃ out, Nonempty (Frame.Run ⟨0x412c, ctx, s⟩
      (.exit (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out)))) ∧ postWorld out.world := by
  obtain ⟨out, _, run, _, post⟩ := takePair_finishCallbackKeeps hc fork h notStatic depth size free
    pointer gas width stage0 skip0 skip1 transfer0 transfer1
  exact ⟨out, run.nonempty, post⟩

/-- `takePair_decodeAndReturn`, keeping its calls (`takePairCalls`): the decoding makes none. -/
theorem takePair_decodeAndReturnKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {v : Vals} {m : Memory} {G c p : Nat} {postWorld : World → Prop}
    (R : Req ctx v) (h : Sh W s ((callRest v).drop 11) m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 650 + 2890093 ≤ G) (width : G < 2 ^ 256) :
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected) →
    (∀ W', TakePairStage ctx W' currency1 selected →
      takePairCredit ctx W' currency1 = 0 → postWorld W') →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x379e, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e →
      TakePairTransfer child (recipientTag currency0) (fun W' => TakePairStage ctx W' currency1 selected)) →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x379e, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 →
      TakePairTransfer child (recipientTag currency1) postWorld) →
    ∃ out W1, RunKeeps ⟨0x379e, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (takePairCalls ctx currency0 currency1 selected
        (takePairCredit ctx W currency0) (takePairCredit ctx W1 currency1) W W1)) ∧
      TakePairStage ctx W1 currency1 selected ∧ postWorld out.world := by
  intro currency0 currency1 selected stage0 skip0 skip1 transfer0 transfer1
  obtain ⟨⟨pc, actual, state⟩, ⟨decode⟩, atHelper, sameContext, ready⟩ :=
    takePair_toTakeHelper R h (by omega)
  change pc = 0x412c at atHelper
  change actual = ctx at sameContext
  subst pc
  subst actual
  have resolverBudget : takePairRecipientGas (takePairWord ctx 0x264) ≤ 201 := by
    unfold takePairRecipientGas
    split
    · decide
    · split <;> decide
  obtain ⟨out, W1, run, stage1, post⟩ :=
    takePair_finishCallbackKeeps (currency0 := currency0) (currency1 := currency1)
      (selected := selected) (postWorld := postWorld) R.code R.fork ready notStatic depth size free
      pointer (by omega) width stage0 skip0 skip1
      (fun site child ⟨beforeCall⟩ atCall spawn stack =>
        transfer0 site child ⟨Frame.Run.append decode beforeCall⟩ atCall spawn stack)
      (fun site child ⟨beforeCall⟩ atCall spawn stack =>
        transfer1 site child ⟨Frame.Run.append decode beforeCall⟩ atCall spawn stack)
  exact ⟨out, W1, RunKeeps.prefix decode run, stage1, post⟩

/-- Decode the deployed second action and the actual recipient from the
callback input, then execute both takes through the ABI return. -/
theorem takePair_decodeAndReturn {ctx : CallContext} {s : Frame.State} {W : World}
    {v : Vals} {m : Memory} {G c p : Nat} {postWorld : World → Prop}
    (R : Req ctx v) (h : Sh W s ((callRest v).drop 11) m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 650 + 2890093 ≤ G) (width : G < 2 ^ 256) :
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected) →
    (∀ W', TakePairStage ctx W' currency1 selected →
      takePairCredit ctx W' currency1 = 0 → postWorld W') →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x379e, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e →
      TakePairTransfer child (recipientTag currency0) (fun W' => TakePairStage ctx W' currency1 selected)) →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x379e, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 →
      TakePairTransfer child (recipientTag currency1) postWorld) →
    ∃ out, Nonempty (Frame.Run ⟨0x379e, ctx, s⟩
      (.exit (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out)))) ∧ postWorld out.world := by
  intro currency0 currency1 selected stage0 skip0 skip1 transfer0 transfer1
  obtain ⟨out, _, run, _, post⟩ := takePair_decodeAndReturnKeeps R h notStatic depth size free
    pointer gas width stage0 skip0 skip1 transfer0 transfer1
  exact ⟨out, run.nonempty, post⟩

/-- `takePair_finishFromPrefix` after a prefix that keeps its calls (`Ps`): those calls, then the
TAKE_PAIR's (`takePairCalls`). -/
theorem takePair_finishFromPrefixKeeps {r : Frame.Running}
    {Ps : List (Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop)} {W : World} {v : Vals}
    {m : Memory} {G c p : Nat} {postWorld : World → Prop}
    (R : Req r.context v)
    (reached : ReachKeeps r (Blanc.Chain.CallView.CallsAre · Ps) fun q => q.pc = 0x379e ∧ q.context = r.context ∧
      Sh W q.state ((callRest v).drop 11) m G c)
    (notStatic : r.context.isStatic = false) (depth : 2 ≤ r.context.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 650 + 2890093 ≤ G) (width : G < 2 ^ 256) :
    let ctx := r.context
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected) →
    (∀ W', TakePairStage ctx W' currency1 selected →
      takePairCredit ctx W' currency1 = 0 → postWorld W') →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e →
      TakePairTransfer child (recipientTag currency0) (fun W' => TakePairStage ctx W' currency1 selected)) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 →
      TakePairTransfer child (recipientTag currency1) postWorld) →
    ∃ out W1, RunKeeps r
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (Ps ++ takePairCalls ctx currency0 currency1 selected
        (takePairCredit ctx W currency0) (takePairCredit ctx W1 currency1) W W1)) ∧
      TakePairStage ctx W1 currency1 selected ∧ postWorld out.world := by
  intro ctx currency0 currency1 selected stage0 skip0 skip1 transfer0 transfer1
  obtain ⟨⟨pc, actual, state⟩, pre, callsPre, atTake, sameContext, ready⟩ := reached
  change pc = 0x379e at atTake
  change actual = r.context at sameContext
  subst pc
  subst actual
  obtain ⟨out, W1, ⟨tail, callsTail⟩, stage1, post⟩ := takePair_decodeAndReturnKeeps
    (postWorld := postWorld) R ready notStatic depth size free pointer gas width stage0 skip0 skip1
    (fun site child ⟨path⟩ => transfer0 site child ⟨Frame.Run.append pre path⟩)
    (fun site child ⟨path⟩ => transfer1 site child ⟨Frame.Run.append pre path⟩)
  refine ⟨out, W1, ⟨Frame.Run.append pre tail, ?_⟩, stage1, post⟩
  rw [Blanc.Chain.CallView.tried_append, Blanc.Chain.CallView.calls_append]
  exact Blanc.Chain.CallView.CallsAre.append callsPre callsTail

/-- `takePair_finishFromPrefix` after a witnessed callback prefix that may call (`ReachAny`): the
twin of `takePair_finishFromPrefix_countZeroAny`. -/
theorem takePair_finishFromPrefixAny {r : Frame.Running} {W : World} {v : Vals}
    {m : Memory} {G c p : Nat} {postWorld : World → Prop}
    (R : Req r.context v)
    (reached : ReachAny r fun q => q.pc = 0x379e ∧ q.context = r.context ∧
      Sh W q.state ((callRest v).drop 11) m G c)
    (notStatic : r.context.isStatic = false) (depth : 2 ≤ r.context.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 650 + 2890093 ≤ G) (width : G < 2 ^ 256) :
    let ctx := r.context
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected) →
    (∀ W', TakePairStage ctx W' currency1 selected →
      takePairCredit ctx W' currency1 = 0 → postWorld W') →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e →
      TakePairTransfer child (recipientTag currency0) (fun W' => TakePairStage ctx W' currency1 selected)) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 →
      TakePairTransfer child (recipientTag currency1) postWorld) →
    ∃ out, Nonempty (Frame.Run r
      (.exit (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out)))) ∧ postWorld out.world := by
  intro ctx currency0 currency1 selected stage0 skip0 skip1 transfer0 transfer1
  obtain ⟨⟨pc, actual, state⟩, ⟨pre⟩, atTake, sameContext, ready⟩ := reached
  change pc = 0x379e at atTake
  change actual = r.context at sameContext
  subst pc
  subst actual
  obtain ⟨out, ⟨tail⟩, post⟩ := takePair_decodeAndReturn (postWorld := postWorld)
    R ready notStatic depth size free pointer gas width stage0 skip0 skip1
    (fun site child ⟨path⟩ => transfer0 site child ⟨Frame.Run.append pre path⟩)
    (fun site child ⟨path⟩ => transfer1 site child ⟨Frame.Run.append pre path⟩)
  exact ⟨out, ⟨Frame.Run.append pre tail⟩, post⟩

/-- From a callback prefix ending at the deployed second action, decode
TAKE_PAIR and run it through the ABI return. The transfer premises refer
to the actual calls in the original callback execution. -/
theorem takePair_finishFromPrefix {r : Frame.Running} {W : World} {v : Vals}
    {m : Memory} {G c p : Nat} {postWorld : World → Prop}
    (R : Req r.context v)
    (reached : Reach r fun q => q.pc = 0x379e ∧ q.context = r.context ∧
      Sh W q.state ((callRest v).drop 11) m G c)
    (notStatic : r.context.isStatic = false) (depth : 2 ≤ r.context.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 650 + 2890093 ≤ G) (width : G < 2 ^ 256) :
    let ctx := r.context
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected) →
    (∀ W', TakePairStage ctx W' currency1 selected →
      takePairCredit ctx W' currency1 = 0 → postWorld W') →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e →
      TakePairTransfer child (recipientTag currency0) (fun W' => TakePairStage ctx W' currency1 selected)) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 →
      TakePairTransfer child (recipientTag currency1) postWorld) →
    ∃ out, Nonempty (Frame.Run r
      (.exit (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out)))) ∧ postWorld out.world :=
  takePair_finishFromPrefixAny R reached.any notStatic depth size free pointer gas width

/-- `callback_equalModifyWordsToTakePair`, keeping its one call: the modification child
(`ChildCall`). -/
theorem callback_equalModifyWordsToTakePairKeeps {r : Frame.Running} {v : Vals}
    {before after : World} {L acc childGas : Nat} {fees : U256}
    {modifyRunning : Frame.Running} {modifyRaw : Frame.Exit}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (R : Req r.context v) (minima : LanesMeet 0 v.m0 v.m1) (paid : r.state.memory.size = 992)
    (flag : U256.and 0xff v.info = 0)
    (spawn : step r = .ok (.spawn (modifyChild r.context before r.state v L acc)
      ⟨.call 0x240 64, false⟩ 0x5792))
    (entered : enter (modifyChild r.context before r.state v L acc) = .run modifyRunning)
    (run : Frame.Run modifyRunning (.exit (.ok modifyRaw)))
    (settled : settle (modifyChild r.context before r.state v L acc) modifyRaw =
      .ok (.success (fees.toBytes ++ fees.toBytes) childGas meter after sub trail))
    (gas : 841 ≤ (modifyChild r.context before r.state v L acc).checkpoint.gasLeft + childGas) :
    let output := fees.toBytes ++ fees.toBytes
    let m := (r.state.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes
    let G := (modifyChild r.context before r.state v L acc).checkpoint.gasLeft + childGas
    ReachKeeps r (Blanc.Chain.CallView.CallsAre · [ChildCall r.context (modifyChild r.context before r.state v L acc)]) fun q => q.pc = 0x379e ∧ q.context = r.context ∧ m.size = 992 ∧
      m.wordAt 0x40 = 0x280 ∧ Sh after q.state ((callRest v).drop 11) m G 841 := by
  let output := fees.toBytes ++ fees.toBytes
  have reply : output.length = 64 := by simp only [output, List.length_append, U256.length_toBytes]
  have first : Bytes.toU256 (output.take 32) = fees := by
    have lane : (fees.toBytes ++ fees.toBytes).take 32 = fees.toBytes :=
      List.take_left' (l₁ := fees.toBytes) (l₂ := fees.toBytes) (U256.length_toBytes fees)
    exact (congrArg Bytes.toU256 lane).trans (U256.toU256_toBytes fees)
  have second : Bytes.toU256 (output.drop 32) = fees := by
    have lane : (fees.toBytes ++ fees.toBytes).drop 32 = fees.toBytes :=
      List.drop_left' (l₁ := fees.toBytes) (l₂ := fees.toBytes) (U256.length_toBytes fees)
    exact (congrArg Bytes.toU256 lane).trans (U256.toU256_toBytes fees)
  have castZero : U256.signextend 0xf 0 = 0 := by decide
  have subSelf (x : U256) : x - x = 0 := WordBits.U256.sub_eq_zero_iff'.mpr rfl
  have packZero : (0 : U256) = U256.or ((0 : U256) <<< (128 : Nat)) (U256.and laneMask 0) := by decide
  refine callback_unnotifiedToTakePairKeeps (output := output) (packed := 0) R paid reply flag ?_ ?_ ?_
    (by decide) (by decide) minima spawn entered run settled gas
  · simp only [first, second, subSelf, castZero]
  · simp only [first, second, subSelf, castZero]
  · simpa only [first, second, subSelf] using packZero

/-- An actual successful modification with equal returned words reaches
the unnotified TAKE_PAIR continuation with zero net principal. -/
theorem callback_equalModifyWordsToTakePair {r : Frame.Running} {v : Vals}
    {before after : World} {L acc childGas : Nat} {fees : U256}
    {modifyRunning : Frame.Running} {modifyRaw : Frame.Exit}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (R : Req r.context v) (minima : LanesMeet 0 v.m0 v.m1) (paid : r.state.memory.size = 992)
    (flag : U256.and 0xff v.info = 0)
    (spawn : step r = .ok (.spawn (modifyChild r.context before r.state v L acc)
      ⟨.call 0x240 64, false⟩ 0x5792))
    (entered : enter (modifyChild r.context before r.state v L acc) = .run modifyRunning)
    (run : Frame.Run modifyRunning (.exit (.ok modifyRaw)))
    (settled : settle (modifyChild r.context before r.state v L acc) modifyRaw =
      .ok (.success (fees.toBytes ++ fees.toBytes) childGas meter after sub trail))
    (gas : 841 ≤ (modifyChild r.context before r.state v L acc).checkpoint.gasLeft + childGas) :
    let output := fees.toBytes ++ fees.toBytes
    let m := (r.state.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes
    let G := (modifyChild r.context before r.state v L acc).checkpoint.gasLeft + childGas
    ReachAny r fun q => q.pc = 0x379e ∧ q.context = r.context ∧ m.size = 992 ∧
      m.wordAt 0x40 = 0x280 ∧ Sh after q.state ((callRest v).drop 11) m G 841 :=
  (callback_equalModifyWordsToTakePairKeeps R minima paid flag spawn entered run settled gas).any

/-- Debit of a live credit removes its one contribution to the manager count. -/
private theorem takePair_countAfterDebit (W : World) (ctx : CallContext) {key remaining : U256}
    (distinct : key ≠ PoolManager.countSlotU256)
    (count : PoolManager.GasModify.tget W ctx PoolManager.countSlotU256 = 1 + remaining) :
    PoolManager.GasModify.tget (PoolManager.GasUnlock.takePostedWorld W ctx.recipient key)
      ctx PoolManager.countSlotU256 = remaining := by
  have updated := (PoolManager.GasUnlock.takePostedWorld_words W ctx.recipient distinct).2
  change ((PoolManager.GasUnlock.takePostedWorld W ctx.recipient key).transientStorage.getD ctx.recipient
    .empty).get PoolManager.countSlotU256 = remaining
  rw [updated]
  change PoolManager.GasModify.tget W ctx PoolManager.countSlotU256 + U256.max = remaining
  rw [count, U256.add_comm (xs := 1) (ys := remaining), WordBits.U256.add_assoc,
    show (1 : U256) + U256.max = 0 by decide, U256.add_zero]

private theorem takePairTransfer_mapPost {child : Frame} {currency : U256} {postedWorld : World}
    {gFloor dFloor : Nat} {P Q : World → Prop}
    (transfer : TakePairTransferWithPostedWorld child currency postedWorld gFloor dFloor P)
    (map : ∀ W, P W → Q W) :
    TakePairTransferWithPostedWorld child currency postedWorld gFloor dFloor Q := by
  intro running site nested entered path atCall spawned checkpoint gasFloor depthFloor notStatic spawn
  obtain ⟨result, spendCap, accepted⟩ :=
    transfer running site nested entered path atCall spawned checkpoint gasFloor depthFloor notStatic spawn
  let marked := takeTransferReturn_withPost (Q := Q) result (map _ result.post)
  exact ⟨marked, spendCap, accepted⟩

/-- `takePair_finishCallback_countZero`, keeping its calls: the two `exttload` queries and the takes
(`takePairCalls`) of the two observed credits, the second arm starting in the world `W1` the first
left. -/
private theorem takePair_finishCallback_countZeroFinalWithQueriesAt (query : QueryObservation) {carry final : World → Prop} {ctx managerCtx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected key0 key1 credit0 credit1 : U256} {m : Memory}
    {G c p g0 g1 d0 d1 T0 T1 : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [currency0, currency1, selected, 0x2b5, 0x379e, 1, 1, 0x1957,
      0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + takePairBodyGasOf currency0 currency1 T0 T1 g0 g1 ≤ G) (width : G < 2 ^ 256)
    (manager : managerCtx.recipient = managerWord.toAddress)
    (mapped0 : currencyDeltaKey ctx currency0 = key0) (mapped1 : currencyDeltaKey ctx currency1 = key1)
    (keys : key0 ≠ key1) (firstKey : key0 ≠ PoolManager.countSlotU256)
    (secondKey : key1 ≠ PoolManager.countSlotU256)
    (firstCredit : PoolManager.GasModify.tget W managerCtx key0 = credit0)
    (secondCredit : PoolManager.GasModify.tget W managerCtx key1 = credit1)
    (initialCount : PoolManager.GasModify.tget W managerCtx PoolManager.countSlotU256 =
      (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1))
    (skipFinal : ∀ w, carry w → final w)
    (stage0 : TakePairStage ctx W currency0 selected)
    (skip0 : takePairCredit ctx W currency0 = 0 → carry W ∧ TakePairStage ctx W currency1 selected)
    (tariffs : PairTariffs ⟨0x412c, ctx, s⟩ p currency0 currency1 selected W T0 T1) :
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakeOfPair currency0 selected (takePairCredit ctx W currency0) child →
      TakePairTransferWithPostedWorld child (recipientTag currency0) posted0 g0 d0
        (fun w => carry w ∧ TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → lowCredit child.checkpoint.world = credit1 →
      count child.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      (carry child.checkpoint.world ∧ takePairCredit ctx child.checkpoint.world currency1 ≠ 0) →
      TakeOfPair currency1 selected (takePairCredit ctx child.checkpoint.world currency1) child →
      TakePairTransferWithPostedWorld child (recipientTag currency1) (posted1 child.checkpoint.world)
        g1 d1 (fun w => final w ∧ count w = count (posted1 child.checkpoint.world))) →
    ∃ out W1, RunKeeps ⟨0x412c, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (takePairObservedCallsAt query ctx currency0 currency1 selected credit0 credit1 W W1
        g0 d0 g1 d1)) ∧
      carry W1 ∧ count W1 = (if credit1 = 0 then 0 else 1) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 ∧
      final out.world := by
  intro count lowCredit posted0 posted1 transfer0 transfer1
  have read0 : takePairCredit ctx W currency0 = credit0 := by
    unfold takePairCredit
    rw [mapped0, ← manager]
    exact firstCredit
  have read1 (w : World) : takePairCredit ctx w currency1 = lowCredit w := by
    unfold takePairCredit
    change (w.transientStorage.getD managerWord.toAddress .empty).get (currencyDeltaKey ctx currency1) =
      (w.transientStorage.getD managerCtx.recipient .empty).get key1
    rw [mapped1, manager]
  have zeroAdd (x : U256) : 0 + x = x :=
    (U256.add_comm (xs := 0) (ys := x)).trans (U256.add_zero x)
  let middle := fun w : World => carry w ∧ lowCredit w = credit1 ∧ count w = (if credit1 = 0 then 0 else 1)
  have finished := takePair_finishCallbackWithMiddleWithQueriesAt query (T0 := T0) (T1 := T1) (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1)
    (middle := middle) (postWorld := fun w => final w ∧ count w = 0)
    hc fork h notStatic depth size free pointer gas width stage0
    (fun zero => by
      have empty : credit0 = 0 := read0.symm.trans zero
      refine ⟨(skip0 zero).2, (skip0 zero).1, secondCredit, ?_⟩
      simpa only [ite_eq_left empty, zeroAdd] using initialCount)
    (fun w _ mid zero => by
      have empty : credit1 = 0 := ((read1 w).trans mid.2.1).symm.trans zero
      exact ⟨skipFinal w mid.1, by simpa only [ite_eq_left empty] using mid.2.2⟩)
    (fun site child path atCall spawn stack sameWorld live pair => by
      have highLive : credit0 ≠ 0 := fun zero => live (read0.trans zero)
      have postedEq : posted0 = PoolManager.GasUnlock.takePostedWorld W managerCtx.recipient key0 :=
        congrArg (fun a => PoolManager.GasUnlock.takePostedWorld W a key0) manager.symm
      have countBefore : count W = 1 + (if credit1 = 0 then 0 else 1) := by
        simpa only [ite_eq_right highLive] using initialCount
      have countPosted : count posted0 = (if credit1 = 0 then 0 else 1) := by
        rw [postedEq]
        exact takePair_countAfterDebit W managerCtx firstKey countBefore
      have creditPosted : lowCredit posted0 = credit1 := by
        rw [postedEq]
        have sameCredit : lowCredit (PoolManager.GasUnlock.takePostedWorld W managerCtx.recipient key0) =
            lowCredit W := PoolManager.GasUnlock.takePostedWorld_otherWord W managerCtx.recipient keys secondKey
        exact sameCredit.trans secondCredit
      rw [mapped0]
      exact takePairTransfer_mapPost (transfer0 site child path atCall spawn stack sameWorld live pair)
        (fun _ ⟨carried, stage, preservedCount, preservedCredit⟩ =>
          ⟨stage, carried, preservedCredit.trans creditPosted, preservedCount.trans countPosted⟩))
    (fun site child path atCall spawn stack mid live pair => by
      let w := child.checkpoint.world
      have lowLive : credit1 ≠ 0 := fun zero => live (((read1 w).trans mid.2.1).trans zero)
      have postedEq : posted1 w = PoolManager.GasUnlock.takePostedWorld w managerCtx.recipient key1 :=
        congrArg (fun a => PoolManager.GasUnlock.takePostedWorld w a key1) manager.symm
      have countBefore : count w = (1 : U256) + 0 := by
        rw [U256.add_zero]
        simpa only [ite_eq_right lowLive] using mid.2.2
      have countPosted : count (posted1 w) = 0 := by
        rw [postedEq]
        exact takePair_countAfterDebit w managerCtx secondKey countBefore
      rw [mapped1]
      exact takePairTransfer_mapPost
        (transfer1 site child path atCall spawn stack mid.2.1 mid.2.2 ⟨mid.1, live⟩ pair)
        (fun _ ⟨fin, preservedCount⟩ => ⟨fin, preservedCount.trans countPosted⟩))
    tariffs
  obtain ⟨out, W1, run, _, mid, zero⟩ := finished
  rw [read0, (read1 W1).trans mid.2.1] at run
  exact ⟨out, W1, run, mid.1, mid.2.2,
    by simpa only [count, PoolManager.GasModify.tget, manager] using zero.2, zero.1⟩

private theorem takePair_finishCallback_countZeroFinalWithQueries (query : QueryObservation) (keepFloors : Bool) {carry final : World → Prop} {ctx managerCtx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected key0 key1 credit0 credit1 : U256} {m : Memory}
    {G c p g0 g1 d0 d1 : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [currency0, currency1, selected, 0x2b5, 0x379e, 1, 1, 0x1957,
      0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + takePairBodyGas g0 g1 ≤ G) (width : G < 2 ^ 256)
    (manager : managerCtx.recipient = managerWord.toAddress)
    (mapped0 : currencyDeltaKey ctx currency0 = key0) (mapped1 : currencyDeltaKey ctx currency1 = key1)
    (keys : key0 ≠ key1) (firstKey : key0 ≠ PoolManager.countSlotU256)
    (secondKey : key1 ≠ PoolManager.countSlotU256)
    (firstCredit : PoolManager.GasModify.tget W managerCtx key0 = credit0)
    (secondCredit : PoolManager.GasModify.tget W managerCtx key1 = credit1)
    (initialCount : PoolManager.GasModify.tget W managerCtx PoolManager.countSlotU256 =
      (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1))
    (skipFinal : ∀ w, carry w → final w)
    (stage0 : TakePairStage ctx W currency0 selected)
    (skip0 : takePairCredit ctx W currency0 = 0 → carry W ∧ TakePairStage ctx W currency1 selected) :
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakeOfPair currency0 selected (takePairCredit ctx W currency0) child →
      TakePairTransferWithPostedWorld child (recipientTag currency0) posted0 g0 d0
        (fun w => carry w ∧ TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → lowCredit child.checkpoint.world = credit1 →
      count child.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      (carry child.checkpoint.world ∧ takePairCredit ctx child.checkpoint.world currency1 ≠ 0) →
      TakeOfPair currency1 selected (takePairCredit ctx child.checkpoint.world currency1) child →
      TakePairTransferWithPostedWorld child (recipientTag currency1) (posted1 child.checkpoint.world)
        g1 d1 (fun w => final w ∧ count w = count (posted1 child.checkpoint.world))) →
    ∃ out W1, RunKeeps ⟨0x412c, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (takePairObservedCalls query ctx currency0 currency1 selected credit0 credit1 W W1
        (if keepFloors then some (g0, d0) else none) (if keepFloors then some (g1, d1) else none))) ∧
      carry W1 ∧ count W1 = (if credit1 = 0 then 0 else 1) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 ∧
      final out.world := by
  intro count lowCredit posted0 posted1 transfer0 transfer1
  have read0 : takePairCredit ctx W currency0 = credit0 := by
    unfold takePairCredit
    rw [mapped0, ← manager]
    exact firstCredit
  have read1 (w : World) : takePairCredit ctx w currency1 = lowCredit w := by
    unfold takePairCredit
    change (w.transientStorage.getD managerWord.toAddress .empty).get (currencyDeltaKey ctx currency1) =
      (w.transientStorage.getD managerCtx.recipient .empty).get key1
    rw [mapped1, manager]
  have zeroAdd (x : U256) : 0 + x = x :=
    (U256.add_comm (xs := 0) (ys := x)).trans (U256.add_zero x)
  let middle := fun w : World => carry w ∧ lowCredit w = credit1 ∧ count w = (if credit1 = 0 then 0 else 1)
  have finished := takePair_finishCallbackWithMiddleWithQueries query (keepFloors := keepFloors) (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1)
    (middle := middle) (postWorld := fun w => final w ∧ count w = 0)
    hc fork h notStatic depth size free pointer gas width stage0
    (fun zero => by
      have empty : credit0 = 0 := read0.symm.trans zero
      refine ⟨(skip0 zero).2, (skip0 zero).1, secondCredit, ?_⟩
      simpa only [ite_eq_left empty, zeroAdd] using initialCount)
    (fun w _ mid zero => by
      have empty : credit1 = 0 := ((read1 w).trans mid.2.1).symm.trans zero
      exact ⟨skipFinal w mid.1, by simpa only [ite_eq_left empty] using mid.2.2⟩)
    (fun site child path atCall spawn stack sameWorld live pair => by
      have highLive : credit0 ≠ 0 := fun zero => live (read0.trans zero)
      have postedEq : posted0 = PoolManager.GasUnlock.takePostedWorld W managerCtx.recipient key0 :=
        congrArg (fun a => PoolManager.GasUnlock.takePostedWorld W a key0) manager.symm
      have countBefore : count W = 1 + (if credit1 = 0 then 0 else 1) := by
        simpa only [ite_eq_right highLive] using initialCount
      have countPosted : count posted0 = (if credit1 = 0 then 0 else 1) := by
        rw [postedEq]
        exact takePair_countAfterDebit W managerCtx firstKey countBefore
      have creditPosted : lowCredit posted0 = credit1 := by
        rw [postedEq]
        have sameCredit : lowCredit (PoolManager.GasUnlock.takePostedWorld W managerCtx.recipient key0) =
            lowCredit W := PoolManager.GasUnlock.takePostedWorld_otherWord W managerCtx.recipient keys secondKey
        exact sameCredit.trans secondCredit
      rw [mapped0]
      exact takePairTransfer_mapPost (transfer0 site child path atCall spawn stack sameWorld live pair)
        (fun _ ⟨carried, stage, preservedCount, preservedCredit⟩ =>
          ⟨stage, carried, preservedCredit.trans creditPosted, preservedCount.trans countPosted⟩))
    (fun site child path atCall spawn stack mid live pair => by
      let w := child.checkpoint.world
      have lowLive : credit1 ≠ 0 := fun zero => live (((read1 w).trans mid.2.1).trans zero)
      have postedEq : posted1 w = PoolManager.GasUnlock.takePostedWorld w managerCtx.recipient key1 :=
        congrArg (fun a => PoolManager.GasUnlock.takePostedWorld w a key1) manager.symm
      have countBefore : count w = (1 : U256) + 0 := by
        rw [U256.add_zero]
        simpa only [ite_eq_right lowLive] using mid.2.2
      have countPosted : count (posted1 w) = 0 := by
        rw [postedEq]
        exact takePair_countAfterDebit w managerCtx secondKey countBefore
      rw [mapped1]
      exact takePairTransfer_mapPost
        (transfer1 site child path atCall spawn stack mid.2.1 mid.2.2 ⟨mid.1, live⟩ pair)
        (fun _ ⟨fin, preservedCount⟩ => ⟨fin, preservedCount.trans countPosted⟩))
  obtain ⟨out, W1, run, _, mid, zero⟩ := finished
  rw [read0, (read1 W1).trans mid.2.1] at run
  exact ⟨out, W1, run, mid.1, mid.2.2,
    by simpa only [count, PoolManager.GasModify.tget, manager] using zero.2, zero.1⟩

/-- `takePair_finishCallback_countZeroFinalWithQueries` with no carry to the callback's exit. -/
private theorem takePair_finishCallback_countZeroWithQueries (query : QueryObservation) (keepFloors : Bool) {carry : World → Prop} {ctx managerCtx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected key0 key1 credit0 credit1 : U256} {m : Memory}
    {G c p g0 g1 d0 d1 : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [currency0, currency1, selected, 0x2b5, 0x379e, 1, 1, 0x1957,
      0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + takePairBodyGas g0 g1 ≤ G) (width : G < 2 ^ 256)
    (manager : managerCtx.recipient = managerWord.toAddress)
    (mapped0 : currencyDeltaKey ctx currency0 = key0) (mapped1 : currencyDeltaKey ctx currency1 = key1)
    (keys : key0 ≠ key1) (firstKey : key0 ≠ PoolManager.countSlotU256)
    (secondKey : key1 ≠ PoolManager.countSlotU256)
    (firstCredit : PoolManager.GasModify.tget W managerCtx key0 = credit0)
    (secondCredit : PoolManager.GasModify.tget W managerCtx key1 = credit1)
    (initialCount : PoolManager.GasModify.tget W managerCtx PoolManager.countSlotU256 =
      (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1))
    (stage0 : TakePairStage ctx W currency0 selected)
    (skip0 : takePairCredit ctx W currency0 = 0 → carry W ∧ TakePairStage ctx W currency1 selected) :
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency0) posted0 g0 d0
        (fun w => carry w ∧ TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → lowCredit child.checkpoint.world = credit1 →
      count child.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      (carry child.checkpoint.world ∧ takePairCredit ctx child.checkpoint.world currency1 ≠ 0) →
      TakePairTransferWithPostedWorld child (recipientTag currency1) (posted1 child.checkpoint.world)
        g1 d1 (fun w => count w = count (posted1 child.checkpoint.world))) →
    ∃ out W1, RunKeeps ⟨0x412c, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (takePairObservedCalls query ctx currency0 currency1 selected credit0 credit1 W W1
        (if keepFloors then some (g0, d0) else none) (if keepFloors then some (g1, d1) else none))) ∧
      carry W1 ∧ count W1 = (if credit1 = 0 then 0 else 1) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro count lowCredit posted0 posted1 transfer0 transfer1
  obtain ⟨out, W1, run, carried, counted, zero, _⟩ :=
    takePair_finishCallback_countZeroFinalWithQueries query keepFloors (final := fun _ => True)
      hc fork h notStatic depth size free pointer gas width manager mapped0 mapped1 keys firstKey
      secondKey firstCredit secondCredit initialCount (fun _ _ => trivial) stage0 skip0
      (fun site child path atCall spawn stack world live _ => transfer0 site child path atCall spawn stack world live)
      (fun site child path atCall spawn stack credit count' live _ =>
        takePairTransfer_mapPost (transfer1 site child path atCall spawn stack credit count' live)
          (fun _ preserved => ⟨trivial, preserved⟩))
  exact ⟨out, W1, run, carried, counted, zero⟩

theorem takePair_finishCallback_countZeroKeeps {ctx managerCtx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected key0 key1 credit0 credit1 : U256} {m : Memory}
    {G c p g0 g1 d0 d1 : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [currency0, currency1, selected, 0x2b5, 0x379e, 1, 1, 0x1957,
      0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + takePairBodyGas g0 g1 ≤ G) (width : G < 2 ^ 256)
    (manager : managerCtx.recipient = managerWord.toAddress)
    (mapped0 : currencyDeltaKey ctx currency0 = key0) (mapped1 : currencyDeltaKey ctx currency1 = key1)
    (keys : key0 ≠ key1) (firstKey : key0 ≠ PoolManager.countSlotU256)
    (secondKey : key1 ≠ PoolManager.countSlotU256)
    (firstCredit : PoolManager.GasModify.tget W managerCtx key0 = credit0)
    (secondCredit : PoolManager.GasModify.tget W managerCtx key1 = credit1)
    (initialCount : PoolManager.GasModify.tget W managerCtx PoolManager.countSlotU256 =
      (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1))
    (stage0 : TakePairStage ctx W currency0 selected)
    (skip0 : takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected) :
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency0) posted0 g0 d0
        (fun w => TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → lowCredit child.checkpoint.world = credit1 →
      count child.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      takePairCredit ctx child.checkpoint.world currency1 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency1) (posted1 child.checkpoint.world)
        g1 d1 (fun w => count w = count (posted1 child.checkpoint.world))) →
    ∃ out W1, RunKeeps ⟨0x412c, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (takePairCalls ctx currency0 currency1 selected credit0 credit1 W W1)) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro count lowCredit posted0 posted1 transfer0 transfer1
  have finish := takePair_finishCallback_countZeroWithQueries .message false
    (carry := fun _ => True) (ctx := ctx) (managerCtx := managerCtx) (s := s)
    (W := W) (currency0 := currency0) (currency1 := currency1) (selected := selected) (key0 := key0)
    (key1 := key1) (credit0 := credit0) (credit1 := credit1) (m := m) (G := G) (c := c) (p := p) (g0 := g0)
    (g1 := g1) (d0 := d0) (d1 := d1) hc fork h notStatic depth size free pointer gas width manager mapped0
    mapped1 keys firstKey secondKey firstCredit secondCredit initialCount stage0 (fun z => ⟨trivial, skip0 z⟩)
  simp only [true_and, takePairObservedCalls, QueryObservation.message] at finish
  obtain ⟨out, W1, run, _, zero⟩ := finish transfer0 transfer1
  exact ⟨out, W1, run, zero⟩

/-- With the two posted credits matched to the actual TAKE_PAIR keys, and the
required words preserved by the actual external transfers, the callback returns
ABI empty bytes with the manager's nonzero-delta count cleared. -/
theorem takePair_finishCallback_countZero {ctx managerCtx : CallContext} {s : Frame.State} {W : World}
    {currency0 currency1 selected key0 key1 credit0 credit1 : U256} {m : Memory}
    {G c p g0 g1 d0 d1 : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [currency0, currency1, selected, 0x2b5, 0x379e, 1, 1, 0x1957,
      0xa4, 2, 2, 0xe4, 0x91dd7346] m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + takePairBodyGas g0 g1 ≤ G) (width : G < 2 ^ 256)
    (manager : managerCtx.recipient = managerWord.toAddress)
    (mapped0 : currencyDeltaKey ctx currency0 = key0) (mapped1 : currencyDeltaKey ctx currency1 = key1)
    (keys : key0 ≠ key1) (firstKey : key0 ≠ PoolManager.countSlotU256)
    (secondKey : key1 ≠ PoolManager.countSlotU256)
    (firstCredit : PoolManager.GasModify.tget W managerCtx key0 = credit0)
    (secondCredit : PoolManager.GasModify.tget W managerCtx key1 = credit1)
    (initialCount : PoolManager.GasModify.tget W managerCtx PoolManager.countSlotU256 =
      (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1))
    (stage0 : TakePairStage ctx W currency0 selected)
    (skip0 : takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected) :
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency0) posted0 g0 d0
        (fun w => TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x412c, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → lowCredit child.checkpoint.world = credit1 →
      count child.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      takePairCredit ctx child.checkpoint.world currency1 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency1) (posted1 child.checkpoint.world)
        g1 d1 (fun w => count w = count (posted1 child.checkpoint.world))) →
    ∃ out, Nonempty (Frame.Run ⟨0x412c, ctx, s⟩
      (.exit (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out)))) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro count lowCredit posted0 posted1 transfer0 transfer1
  obtain ⟨out, _, run, zero⟩ := takePair_finishCallback_countZeroKeeps hc fork h notStatic depth
    size free pointer gas width manager mapped0 mapped1 keys firstKey secondKey firstCredit
    secondCredit initialCount stage0 skip0 transfer0 transfer1
  exact ⟨out, run.nonempty, zero⟩

/-- `takePair_decodeAndReturn_countZero`, keeping its calls (`takePairCalls` of the two observed
credits): the decoding makes none. -/
private theorem takePair_decodeAndReturn_countZeroFinalWithQueriesAt (query : QueryObservation) {carry final : World → Prop} {ctx managerCtx : CallContext} {s : Frame.State} {W : World}
    {v : Vals} {key0 key1 credit0 credit1 : U256} {m : Memory} {G c p g0 g1 d0 d1 T0 T1 : Nat}
    (R : Req ctx v) (h : Sh W s ((callRest v).drop 11) m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 650 + takePairBodyGasOf (takePairWord ctx 0x224) (takePairWord ctx 0x244) T0 T1 g0 g1 ≤ G)
    (width : G < 2 ^ 256)
    (manager : managerCtx.recipient = managerWord.toAddress)
    (mapped0 : currencyDeltaKey ctx (takePairWord ctx 0x224) = key0)
    (mapped1 : currencyDeltaKey ctx (takePairWord ctx 0x244) = key1)
    (keys : key0 ≠ key1) (firstKey : key0 ≠ PoolManager.countSlotU256)
    (secondKey : key1 ≠ PoolManager.countSlotU256)
    (firstCredit : PoolManager.GasModify.tget W managerCtx key0 = credit0)
    (secondCredit : PoolManager.GasModify.tget W managerCtx key1 = credit1)
    (initialCount : PoolManager.GasModify.tget W managerCtx PoolManager.countSlotU256 =
      (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1))
    (skipFinal : ∀ w, carry w → final w) :
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → carry W ∧ TakePairStage ctx W currency1 selected) →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x379e, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakeOfPair currency0 selected (takePairCredit ctx W currency0) child →
      TakePairTransferWithPostedWorld child (recipientTag currency0) posted0 g0 d0
        (fun w => carry w ∧ TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x379e, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → lowCredit child.checkpoint.world = credit1 →
      count child.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      (carry child.checkpoint.world ∧ takePairCredit ctx child.checkpoint.world currency1 ≠ 0) →
      TakeOfPair currency1 selected (takePairCredit ctx child.checkpoint.world currency1) child →
      TakePairTransferWithPostedWorld child (recipientTag currency1) (posted1 child.checkpoint.world)
        g1 d1 (fun w => final w ∧ count w = count (posted1 child.checkpoint.world))) →
    PairTariffs ⟨0x379e, ctx, s⟩ p currency0 currency1 selected W T0 T1 →
    ∃ out W1, RunKeeps ⟨0x379e, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (takePairObservedCallsAt query ctx currency0 currency1 selected credit0 credit1 W W1
        g0 d0 g1 d1)) ∧
      carry W1 ∧ count W1 = (if credit1 = 0 then 0 else 1) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 ∧
      final out.world := by
  intro currency0 currency1 selected count lowCredit posted0 posted1 stage0 skip0 transfer0 transfer1 tariffs
  obtain ⟨⟨pc, actual, state⟩, ⟨decode⟩, atHelper, sameContext, ready⟩ :=
    takePair_toTakeHelper R h (by omega)
  change pc = 0x412c at atHelper
  change actual = ctx at sameContext
  subst pc
  subst actual
  have resolverBudget : takePairRecipientGas (takePairWord ctx 0x264) ≤ 201 := by
    unfold takePairRecipientGas
    split
    · decide
    · split <;> decide
  obtain ⟨out, W1, run, countZero⟩ :=
    takePair_finishCallback_countZeroFinalWithQueriesAt query (T0 := T0) (T1 := T1) (currency0 := currency0) (currency1 := currency1)
      (selected := selected) (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1)
      R.code R.fork ready notStatic depth size free pointer
      (by dsimp only [currency0, currency1]; omega) width
      manager mapped0 mapped1 keys firstKey secondKey firstCredit secondCredit initialCount skipFinal
      stage0 skip0
      ⟨fun site child ⟨path⟩ => tariffs.1 site child ⟨Frame.Run.append decode path⟩,
        fun site child ⟨path⟩ => tariffs.2 site child ⟨Frame.Run.append decode path⟩⟩
      (fun site child ⟨beforeCall⟩ atCall spawn stack sameWorld live pair =>
        transfer0 site child ⟨Frame.Run.append decode beforeCall⟩ atCall spawn stack sameWorld live pair)
      (fun site child ⟨beforeCall⟩ atCall spawn stack nextCredit nextCount live pair =>
        transfer1 site child ⟨Frame.Run.append decode beforeCall⟩ atCall spawn stack nextCredit nextCount live
          pair)
  exact ⟨out, W1, RunKeeps.prefix decode run, countZero⟩

private theorem takePair_decodeAndReturn_countZeroFinalWithQueries (query : QueryObservation) (keepFloors : Bool) {carry final : World → Prop} {ctx managerCtx : CallContext} {s : Frame.State} {W : World}
    {v : Vals} {key0 key1 credit0 credit1 : U256} {m : Memory} {G c p g0 g1 d0 d1 : Nat}
    (R : Req ctx v) (h : Sh W s ((callRest v).drop 11) m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 650 + takePairBodyGas g0 g1 ≤ G)
    (width : G < 2 ^ 256)
    (manager : managerCtx.recipient = managerWord.toAddress)
    (mapped0 : currencyDeltaKey ctx (takePairWord ctx 0x224) = key0)
    (mapped1 : currencyDeltaKey ctx (takePairWord ctx 0x244) = key1)
    (keys : key0 ≠ key1) (firstKey : key0 ≠ PoolManager.countSlotU256)
    (secondKey : key1 ≠ PoolManager.countSlotU256)
    (firstCredit : PoolManager.GasModify.tget W managerCtx key0 = credit0)
    (secondCredit : PoolManager.GasModify.tget W managerCtx key1 = credit1)
    (initialCount : PoolManager.GasModify.tget W managerCtx PoolManager.countSlotU256 =
      (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1))
    (skipFinal : ∀ w, carry w → final w) :
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → carry W ∧ TakePairStage ctx W currency1 selected) →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x379e, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakeOfPair currency0 selected (takePairCredit ctx W currency0) child →
      TakePairTransferWithPostedWorld child (recipientTag currency0) posted0 g0 d0
        (fun w => carry w ∧ TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x379e, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → lowCredit child.checkpoint.world = credit1 →
      count child.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      (carry child.checkpoint.world ∧ takePairCredit ctx child.checkpoint.world currency1 ≠ 0) →
      TakeOfPair currency1 selected (takePairCredit ctx child.checkpoint.world currency1) child →
      TakePairTransferWithPostedWorld child (recipientTag currency1) (posted1 child.checkpoint.world)
        g1 d1 (fun w => final w ∧ count w = count (posted1 child.checkpoint.world))) →
    ∃ out W1, RunKeeps ⟨0x379e, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (takePairObservedCalls query ctx currency0 currency1 selected credit0 credit1 W W1
        (if keepFloors then some (g0, d0) else none) (if keepFloors then some (g1, d1) else none))) ∧
      carry W1 ∧ count W1 = (if credit1 = 0 then 0 else 1) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 ∧
      final out.world := by
  intro currency0 currency1 selected count lowCredit posted0 posted1 stage0 skip0 transfer0 transfer1
  obtain ⟨⟨pc, actual, state⟩, ⟨decode⟩, atHelper, sameContext, ready⟩ :=
    takePair_toTakeHelper R h (by omega)
  change pc = 0x412c at atHelper
  change actual = ctx at sameContext
  subst pc
  subst actual
  have resolverBudget : takePairRecipientGas (takePairWord ctx 0x264) ≤ 201 := by
    unfold takePairRecipientGas
    split
    · decide
    · split <;> decide
  obtain ⟨out, W1, run, countZero⟩ :=
    takePair_finishCallback_countZeroFinalWithQueries query keepFloors (currency0 := currency0) (currency1 := currency1)
      (selected := selected) (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1)
      R.code R.fork ready notStatic depth size free pointer (by omega) width
      manager mapped0 mapped1 keys firstKey secondKey firstCredit secondCredit initialCount skipFinal
      stage0 skip0
      (fun site child ⟨beforeCall⟩ atCall spawn stack sameWorld live pair =>
        transfer0 site child ⟨Frame.Run.append decode beforeCall⟩ atCall spawn stack sameWorld live pair)
      (fun site child ⟨beforeCall⟩ atCall spawn stack nextCredit nextCount live pair =>
        transfer1 site child ⟨Frame.Run.append decode beforeCall⟩ atCall spawn stack nextCredit nextCount live
          pair)
  exact ⟨out, W1, RunKeeps.prefix decode run, countZero⟩

/-- `takePair_decodeAndReturn_countZeroFinalWithQueries` with no carry to the callback's exit. -/
private theorem takePair_decodeAndReturn_countZeroWithQueries (query : QueryObservation) (keepFloors : Bool) {carry : World → Prop} {ctx managerCtx : CallContext} {s : Frame.State} {W : World}
    {v : Vals} {key0 key1 credit0 credit1 : U256} {m : Memory} {G c p g0 g1 d0 d1 : Nat}
    (R : Req ctx v) (h : Sh W s ((callRest v).drop 11) m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 650 + takePairBodyGas g0 g1 ≤ G)
    (width : G < 2 ^ 256)
    (manager : managerCtx.recipient = managerWord.toAddress)
    (mapped0 : currencyDeltaKey ctx (takePairWord ctx 0x224) = key0)
    (mapped1 : currencyDeltaKey ctx (takePairWord ctx 0x244) = key1)
    (keys : key0 ≠ key1) (firstKey : key0 ≠ PoolManager.countSlotU256)
    (secondKey : key1 ≠ PoolManager.countSlotU256)
    (firstCredit : PoolManager.GasModify.tget W managerCtx key0 = credit0)
    (secondCredit : PoolManager.GasModify.tget W managerCtx key1 = credit1)
    (initialCount : PoolManager.GasModify.tget W managerCtx PoolManager.countSlotU256 =
      (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1)) :
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → carry W ∧ TakePairStage ctx W currency1 selected) →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x379e, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency0) posted0 g0 d0
        (fun w => carry w ∧ TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x379e, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → lowCredit child.checkpoint.world = credit1 →
      count child.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      (carry child.checkpoint.world ∧ takePairCredit ctx child.checkpoint.world currency1 ≠ 0) →
      TakePairTransferWithPostedWorld child (recipientTag currency1) (posted1 child.checkpoint.world)
        g1 d1 (fun w => count w = count (posted1 child.checkpoint.world))) →
    ∃ out W1, RunKeeps ⟨0x379e, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (takePairObservedCalls query ctx currency0 currency1 selected credit0 credit1 W W1
        (if keepFloors then some (g0, d0) else none) (if keepFloors then some (g1, d1) else none))) ∧
      carry W1 ∧ count W1 = (if credit1 = 0 then 0 else 1) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro currency0 currency1 selected count lowCredit posted0 posted1 stage0 skip0 transfer0 transfer1
  obtain ⟨out, W1, run, carried, counted, zero, _⟩ :=
    takePair_decodeAndReturn_countZeroFinalWithQueries query keepFloors (final := fun _ => True)
      R h notStatic depth size free pointer gas width manager mapped0 mapped1 keys firstKey secondKey
      firstCredit secondCredit initialCount (fun _ _ => trivial) stage0 skip0
      (fun site child path atCall spawn stack world live _ => transfer0 site child path atCall spawn stack world live)
      (fun site child path atCall spawn stack credit count' live _ =>
        takePairTransfer_mapPost (transfer1 site child path atCall spawn stack credit count' live)
          (fun _ preserved => ⟨trivial, preserved⟩))
  exact ⟨out, W1, run, carried, counted, zero⟩

theorem takePair_decodeAndReturn_countZeroKeeps {ctx managerCtx : CallContext} {s : Frame.State} {W : World}
    {v : Vals} {key0 key1 credit0 credit1 : U256} {m : Memory} {G c p g0 g1 d0 d1 : Nat}
    (R : Req ctx v) (h : Sh W s ((callRest v).drop 11) m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 650 + takePairBodyGas g0 g1 ≤ G)
    (width : G < 2 ^ 256)
    (manager : managerCtx.recipient = managerWord.toAddress)
    (mapped0 : currencyDeltaKey ctx (takePairWord ctx 0x224) = key0)
    (mapped1 : currencyDeltaKey ctx (takePairWord ctx 0x244) = key1)
    (keys : key0 ≠ key1) (firstKey : key0 ≠ PoolManager.countSlotU256)
    (secondKey : key1 ≠ PoolManager.countSlotU256)
    (firstCredit : PoolManager.GasModify.tget W managerCtx key0 = credit0)
    (secondCredit : PoolManager.GasModify.tget W managerCtx key1 = credit1)
    (initialCount : PoolManager.GasModify.tget W managerCtx PoolManager.countSlotU256 =
      (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1)) :
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected) →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x379e, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency0) posted0 g0 d0
        (fun w => TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x379e, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → lowCredit child.checkpoint.world = credit1 →
      count child.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      takePairCredit ctx child.checkpoint.world currency1 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency1) (posted1 child.checkpoint.world)
        g1 d1 (fun w => count w = count (posted1 child.checkpoint.world))) →
    ∃ out W1, RunKeeps ⟨0x379e, ctx, s⟩
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (takePairCalls ctx currency0 currency1 selected credit0 credit1 W W1)) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro currency0 currency1 selected count lowCredit posted0 posted1 stage0 skip0 transfer0 transfer1
  have finish := takePair_decodeAndReturn_countZeroWithQueries .message false
    (carry := fun _ => True) (ctx := ctx) (managerCtx := managerCtx) (s := s)
    (W := W) (v := v) (key0 := key0) (key1 := key1) (credit0 := credit0) (credit1 := credit1) (m := m)
    (G := G) (c := c) (p := p) (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1) R h notStatic depth size free
    pointer gas width manager mapped0 mapped1 keys firstKey secondKey firstCredit secondCredit initialCount stage0 (fun z => ⟨trivial, skip0 z⟩)
  simp only [true_and, takePairObservedCalls, QueryObservation.message] at finish
  obtain ⟨out, W1, run, _, zero⟩ := finish transfer0 transfer1
  exact ⟨out, W1, run, zero⟩

/-- Decode the actual TAKE_PAIR currencies and resolve its recipient, then run the
count-tracked callback return using external witnesses scoped to the original entry. -/
theorem takePair_decodeAndReturn_countZero {ctx managerCtx : CallContext} {s : Frame.State} {W : World}
    {v : Vals} {key0 key1 credit0 credit1 : U256} {m : Memory} {G c p g0 g1 d0 d1 : Nat}
    (R : Req ctx v) (h : Sh W s ((callRest v).drop 11) m G c)
    (notStatic : ctx.isStatic = false) (depth : 2 + max d0 d1 ≤ ctx.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 650 + takePairBodyGas g0 g1 ≤ G)
    (width : G < 2 ^ 256)
    (manager : managerCtx.recipient = managerWord.toAddress)
    (mapped0 : currencyDeltaKey ctx (takePairWord ctx 0x224) = key0)
    (mapped1 : currencyDeltaKey ctx (takePairWord ctx 0x244) = key1)
    (keys : key0 ≠ key1) (firstKey : key0 ≠ PoolManager.countSlotU256)
    (secondKey : key1 ≠ PoolManager.countSlotU256)
    (firstCredit : PoolManager.GasModify.tget W managerCtx key0 = credit0)
    (secondCredit : PoolManager.GasModify.tget W managerCtx key1 = credit1)
    (initialCount : PoolManager.GasModify.tget W managerCtx PoolManager.countSlotU256 =
      (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1)) :
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected) →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x379e, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency0) posted0 g0 d0
        (fun w => TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site child, Nonempty (Frame.Run.Prefix ⟨0x379e, ctx, s⟩ site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → lowCredit child.checkpoint.world = credit1 →
      count child.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      takePairCredit ctx child.checkpoint.world currency1 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency1) (posted1 child.checkpoint.world)
        g1 d1 (fun w => count w = count (posted1 child.checkpoint.world))) →
    ∃ out, Nonempty (Frame.Run ⟨0x379e, ctx, s⟩
      (.exit (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out)))) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro currency0 currency1 selected count lowCredit posted0 posted1 stage0 skip0 transfer0 transfer1
  obtain ⟨out, _, run, countZero⟩ := takePair_decodeAndReturn_countZeroKeeps R h notStatic depth
    size free pointer gas width manager mapped0 mapped1 keys firstKey secondKey firstCredit
    secondCredit initialCount stage0 skip0 transfer0 transfer1
  exact ⟨out, run.nonempty, countZero⟩

/-- A currency word's tag is zero exactly when its address is. -/
theorem recipientTag_eq_zero_iff (word : U256) : recipientTag word = 0 ↔ word.toAddress = 0 := by
  rw [recipientTag_toAddress]
  constructor
  · exact fun h => Address.toU256_inj h
  · intro h
    rw [h]
    rfl

/-- `takePairBodyGasOf` decides ether by the currency words' addresses. -/
theorem takePairBodyGasOf_eq_toAddress (currency0 currency1 : U256) (tariff0 tariff1 g0 g1 : Nat) :
    takePairBodyGasOf currency0 currency1 tariff0 tariff1 g0 g1 =
      takePairBodyGasAt (decide (currency0.toAddress = 0)) tariff0 (decide (currency1.toAddress = 0))
        tariff1 g0 g1 := by
  unfold takePairBodyGasOf
  simp only [recipientTag_eq_zero_iff]

/-- `takePair_finishFromPrefix_countZeroFinalWithQueries` by currency and tariff: both takes run
within `takePairBodyGasOf currency0 currency1 T0 T1 g0 g1` (an ERC-20 arm priced as one, an ether
arm with its send's tariff), given the sends are charged within the tariffs (`PairTariffs`). -/
theorem takePair_finishFromPrefix_countZeroFinalWithQueriesAt (query : QueryObservation) {carry final : World → Prop} {r : Frame.Running}
    {Ps : List (Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop)}
    {managerCtx : CallContext} {W : World}
    {v : Vals} {key0 key1 credit0 credit1 : U256} {m : Memory} {G c p g0 g1 d0 d1 T0 T1 : Nat}
    (R : Req r.context v)
    (reached : ReachKeeps r (Blanc.Chain.CallView.CallsAre · Ps) fun q => q.pc = 0x379e ∧ q.context = r.context ∧
      Sh W q.state ((callRest v).drop 11) m G c)
    (notStatic : r.context.isStatic = false) (depth : 2 + max d0 d1 ≤ r.context.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 650 + takePairBodyGasOf (takePairWord r.context 0x224) (takePairWord r.context 0x244)
      T0 T1 g0 g1 ≤ G)
    (width : G < 2 ^ 256)
    (manager : managerCtx.recipient = managerWord.toAddress)
    (mapped0 : currencyDeltaKey r.context (takePairWord r.context 0x224) = key0)
    (mapped1 : currencyDeltaKey r.context (takePairWord r.context 0x244) = key1)
    (keys : key0 ≠ key1) (firstKey : key0 ≠ PoolManager.countSlotU256)
    (secondKey : key1 ≠ PoolManager.countSlotU256)
    (firstCredit : PoolManager.GasModify.tget W managerCtx key0 = credit0)
    (secondCredit : PoolManager.GasModify.tget W managerCtx key1 = credit1)
    (initialCount : PoolManager.GasModify.tget W managerCtx PoolManager.countSlotU256 =
      (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1))
    (skipFinal : ∀ w, carry w → final w) :
    let ctx := r.context
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → carry W ∧ TakePairStage ctx W currency1 selected) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakeOfPair currency0 selected (takePairCredit ctx W currency0) child →
      TakePairTransferWithPostedWorld child (recipientTag currency0) posted0 g0 d0
        (fun w => carry w ∧ TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → lowCredit child.checkpoint.world = credit1 →
      count child.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      (carry child.checkpoint.world ∧ takePairCredit ctx child.checkpoint.world currency1 ≠ 0) →
      TakeOfPair currency1 selected (takePairCredit ctx child.checkpoint.world currency1) child →
      TakePairTransferWithPostedWorld child (recipientTag currency1) (posted1 child.checkpoint.world)
        g1 d1 (fun w => final w ∧ count w = count (posted1 child.checkpoint.world))) →
    PairTariffs r p currency0 currency1 selected W T0 T1 →
    ∃ out W1, RunKeeps r
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (Ps ++
        takePairObservedCallsAt query ctx currency0 currency1 selected credit0 credit1 W W1
        g0 d0 g1 d1)) ∧
      carry W1 ∧ count W1 = (if credit1 = 0 then 0 else 1) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 ∧
      final out.world := by
  intro ctx currency0 currency1 selected count lowCredit posted0 posted1 stage0 skip0 transfer0 transfer1 tariffs
  obtain ⟨⟨pc, actual, state⟩, pre, callsPre, atTake, sameContext, ready⟩ := reached
  change pc = 0x379e at atTake
  change actual = r.context at sameContext
  subst pc
  subst actual
  obtain ⟨out, W1, ⟨tail, callsTail⟩, countZero⟩ :=
    takePair_decodeAndReturn_countZeroFinalWithQueriesAt query (T0 := T0) (T1 := T1) (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1)
      R ready notStatic depth size free pointer gas width
      manager mapped0 mapped1 keys firstKey secondKey firstCredit secondCredit initialCount skipFinal
      stage0 skip0
      (fun site child ⟨path⟩ => transfer0 site child ⟨Frame.Run.append pre path⟩)
      (fun site child ⟨path⟩ => transfer1 site child ⟨Frame.Run.append pre path⟩)
      (PairTariffs.of_prefix pre tariffs)
  refine ⟨out, W1, ⟨Frame.Run.append pre tail, ?_⟩, countZero⟩
  rw [Blanc.Chain.CallView.tried_append, Blanc.Chain.CallView.calls_append]
  exact Blanc.Chain.CallView.CallsAre.append callsPre callsTail

/-- After the prefix's calls, run both takes and clear the count. The second
take receives `carry` in its checkpoint world, from the first payment when
the first credit is positive and from the original world when it is zero. -/
theorem takePair_finishFromPrefix_countZeroFinalWithQueries (query : QueryObservation) (keepFloors : Bool) {carry final : World → Prop} {r : Frame.Running}
    {Ps : List (Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop)}
    {managerCtx : CallContext} {W : World}
    {v : Vals} {key0 key1 credit0 credit1 : U256} {m : Memory} {G c p g0 g1 d0 d1 : Nat}
    (R : Req r.context v)
    (reached : ReachKeeps r (Blanc.Chain.CallView.CallsAre · Ps) fun q => q.pc = 0x379e ∧ q.context = r.context ∧
      Sh W q.state ((callRest v).drop 11) m G c)
    (notStatic : r.context.isStatic = false) (depth : 2 + max d0 d1 ≤ r.context.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 650 + takePairBodyGas g0 g1 ≤ G)
    (width : G < 2 ^ 256)
    (manager : managerCtx.recipient = managerWord.toAddress)
    (mapped0 : currencyDeltaKey r.context (takePairWord r.context 0x224) = key0)
    (mapped1 : currencyDeltaKey r.context (takePairWord r.context 0x244) = key1)
    (keys : key0 ≠ key1) (firstKey : key0 ≠ PoolManager.countSlotU256)
    (secondKey : key1 ≠ PoolManager.countSlotU256)
    (firstCredit : PoolManager.GasModify.tget W managerCtx key0 = credit0)
    (secondCredit : PoolManager.GasModify.tget W managerCtx key1 = credit1)
    (initialCount : PoolManager.GasModify.tget W managerCtx PoolManager.countSlotU256 =
      (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1))
    (skipFinal : ∀ w, carry w → final w) :
    let ctx := r.context
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → carry W ∧ TakePairStage ctx W currency1 selected) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakeOfPair currency0 selected (takePairCredit ctx W currency0) child →
      TakePairTransferWithPostedWorld child (recipientTag currency0) posted0 g0 d0
        (fun w => carry w ∧ TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → lowCredit child.checkpoint.world = credit1 →
      count child.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      (carry child.checkpoint.world ∧ takePairCredit ctx child.checkpoint.world currency1 ≠ 0) →
      TakeOfPair currency1 selected (takePairCredit ctx child.checkpoint.world currency1) child →
      TakePairTransferWithPostedWorld child (recipientTag currency1) (posted1 child.checkpoint.world)
        g1 d1 (fun w => final w ∧ count w = count (posted1 child.checkpoint.world))) →
    ∃ out W1, RunKeeps r
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (Ps ++
        takePairObservedCalls query ctx currency0 currency1 selected credit0 credit1 W W1
        (if keepFloors then some (g0, d0) else none) (if keepFloors then some (g1, d1) else none))) ∧
      carry W1 ∧ count W1 = (if credit1 = 0 then 0 else 1) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 ∧
      final out.world := by
  intro ctx currency0 currency1 selected count lowCredit posted0 posted1 stage0 skip0 transfer0 transfer1
  obtain ⟨⟨pc, actual, state⟩, pre, callsPre, atTake, sameContext, ready⟩ := reached
  change pc = 0x379e at atTake
  change actual = r.context at sameContext
  subst pc
  subst actual
  obtain ⟨out, W1, ⟨tail, callsTail⟩, countZero⟩ :=
    takePair_decodeAndReturn_countZeroFinalWithQueries query keepFloors (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1)
      R ready notStatic depth size free pointer gas width
      manager mapped0 mapped1 keys firstKey secondKey firstCredit secondCredit initialCount skipFinal
      stage0 skip0
      (fun site child ⟨path⟩ => transfer0 site child ⟨Frame.Run.append pre path⟩)
      (fun site child ⟨path⟩ => transfer1 site child ⟨Frame.Run.append pre path⟩)
  refine ⟨out, W1, ⟨Frame.Run.append pre tail, ?_⟩, countZero⟩
  rw [Blanc.Chain.CallView.tried_append, Blanc.Chain.CallView.calls_append]
  exact Blanc.Chain.CallView.CallsAre.append callsPre callsTail

/-- `takePair_finishFromPrefix_countZeroFinalWithQueries` with no carry to the callback's exit. -/
theorem takePair_finishFromPrefix_countZeroWithQueries (query : QueryObservation) (keepFloors : Bool) {carry : World → Prop} {r : Frame.Running}
    {Ps : List (Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop)}
    {managerCtx : CallContext} {W : World}
    {v : Vals} {key0 key1 credit0 credit1 : U256} {m : Memory} {G c p g0 g1 d0 d1 : Nat}
    (R : Req r.context v)
    (reached : ReachKeeps r (Blanc.Chain.CallView.CallsAre · Ps) fun q => q.pc = 0x379e ∧ q.context = r.context ∧
      Sh W q.state ((callRest v).drop 11) m G c)
    (notStatic : r.context.isStatic = false) (depth : 2 + max d0 d1 ≤ r.context.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 650 + takePairBodyGas g0 g1 ≤ G)
    (width : G < 2 ^ 256)
    (manager : managerCtx.recipient = managerWord.toAddress)
    (mapped0 : currencyDeltaKey r.context (takePairWord r.context 0x224) = key0)
    (mapped1 : currencyDeltaKey r.context (takePairWord r.context 0x244) = key1)
    (keys : key0 ≠ key1) (firstKey : key0 ≠ PoolManager.countSlotU256)
    (secondKey : key1 ≠ PoolManager.countSlotU256)
    (firstCredit : PoolManager.GasModify.tget W managerCtx key0 = credit0)
    (secondCredit : PoolManager.GasModify.tget W managerCtx key1 = credit1)
    (initialCount : PoolManager.GasModify.tget W managerCtx PoolManager.countSlotU256 =
      (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1)) :
    let ctx := r.context
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → carry W ∧ TakePairStage ctx W currency1 selected) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency0) posted0 g0 d0
        (fun w => carry w ∧ TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → lowCredit child.checkpoint.world = credit1 →
      count child.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      (carry child.checkpoint.world ∧ takePairCredit ctx child.checkpoint.world currency1 ≠ 0) →
      TakePairTransferWithPostedWorld child (recipientTag currency1) (posted1 child.checkpoint.world)
        g1 d1 (fun w => count w = count (posted1 child.checkpoint.world))) →
    ∃ out W1, RunKeeps r
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (Ps ++
        takePairObservedCalls query ctx currency0 currency1 selected credit0 credit1 W W1
        (if keepFloors then some (g0, d0) else none) (if keepFloors then some (g1, d1) else none))) ∧
      carry W1 ∧ count W1 = (if credit1 = 0 then 0 else 1) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro ctx currency0 currency1 selected count lowCredit posted0 posted1 stage0 skip0 transfer0 transfer1
  obtain ⟨out, W1, run, carried, counted, zero, _⟩ :=
    takePair_finishFromPrefix_countZeroFinalWithQueries query keepFloors (final := fun _ => True)
      R reached notStatic depth size free pointer gas width manager mapped0 mapped1 keys firstKey
      secondKey firstCredit secondCredit initialCount (fun _ _ => trivial) stage0 skip0
      (fun site child path atCall spawn stack world live _ => transfer0 site child path atCall spawn stack world live)
      (fun site child path atCall spawn stack credit count' live _ =>
        takePairTransfer_mapPost (transfer1 site child path atCall spawn stack credit count' live)
          (fun _ preserved => ⟨trivial, preserved⟩))
  exact ⟨out, W1, run, carried, counted, zero⟩

theorem takePair_finishFromPrefix_countZeroKeeps {r : Frame.Running}
    {Ps : List (Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop)}
    {managerCtx : CallContext} {W : World}
    {v : Vals} {key0 key1 credit0 credit1 : U256} {m : Memory} {G c p g0 g1 d0 d1 : Nat}
    (R : Req r.context v)
    (reached : ReachKeeps r (Blanc.Chain.CallView.CallsAre · Ps) fun q => q.pc = 0x379e ∧ q.context = r.context ∧
      Sh W q.state ((callRest v).drop 11) m G c)
    (notStatic : r.context.isStatic = false) (depth : 2 + max d0 d1 ≤ r.context.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 650 + takePairBodyGas g0 g1 ≤ G)
    (width : G < 2 ^ 256)
    (manager : managerCtx.recipient = managerWord.toAddress)
    (mapped0 : currencyDeltaKey r.context (takePairWord r.context 0x224) = key0)
    (mapped1 : currencyDeltaKey r.context (takePairWord r.context 0x244) = key1)
    (keys : key0 ≠ key1) (firstKey : key0 ≠ PoolManager.countSlotU256)
    (secondKey : key1 ≠ PoolManager.countSlotU256)
    (firstCredit : PoolManager.GasModify.tget W managerCtx key0 = credit0)
    (secondCredit : PoolManager.GasModify.tget W managerCtx key1 = credit1)
    (initialCount : PoolManager.GasModify.tget W managerCtx PoolManager.countSlotU256 =
      (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1)) :
    let ctx := r.context
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency0) posted0 g0 d0
        (fun w => TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → lowCredit child.checkpoint.world = credit1 →
      count child.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      takePairCredit ctx child.checkpoint.world currency1 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency1) (posted1 child.checkpoint.world)
        g1 d1 (fun w => count w = count (posted1 child.checkpoint.world))) →
    ∃ out W1, RunKeeps r
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (Ps ++
        takePairCalls ctx currency0 currency1 selected credit0 credit1 W W1)) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro ctx currency0 currency1 selected count lowCredit posted0 posted1 stage0 skip0 transfer0 transfer1
  have finish := takePair_finishFromPrefix_countZeroWithQueries .message false
    (carry := fun _ => True) (r := r) (Ps := Ps) (managerCtx := managerCtx)
    (W := W) (v := v) (key0 := key0) (key1 := key1) (credit0 := credit0) (credit1 := credit1) (m := m)
    (G := G) (c := c) (p := p) (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1) R reached notStatic depth size
    free pointer gas width manager mapped0 mapped1 keys firstKey secondKey firstCredit secondCredit
    initialCount stage0 (fun z => ⟨trivial, skip0 z⟩)
  simp only [true_and, takePairObservedCalls, QueryObservation.message] at finish
  obtain ⟨out, W1, run, _, zero⟩ := finish transfer0 transfer1
  exact ⟨out, W1, run, zero⟩

/-- Finish the count-tracked TAKE_PAIR after a witnessed callback prefix that may call
(`ReachAny`).
The transfer premises are scoped to the actual spawns from the original start. -/
theorem takePair_finishFromPrefix_countZeroAny {r : Frame.Running} {managerCtx : CallContext} {W : World}
    {v : Vals} {key0 key1 credit0 credit1 : U256} {m : Memory} {G c p g0 g1 d0 d1 : Nat}
    (R : Req r.context v)
    (reached : ReachAny r fun q => q.pc = 0x379e ∧ q.context = r.context ∧
      Sh W q.state ((callRest v).drop 11) m G c)
    (notStatic : r.context.isStatic = false) (depth : 2 + max d0 d1 ≤ r.context.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 650 + takePairBodyGas g0 g1 ≤ G)
    (width : G < 2 ^ 256)
    (manager : managerCtx.recipient = managerWord.toAddress)
    (mapped0 : currencyDeltaKey r.context (takePairWord r.context 0x224) = key0)
    (mapped1 : currencyDeltaKey r.context (takePairWord r.context 0x244) = key1)
    (keys : key0 ≠ key1) (firstKey : key0 ≠ PoolManager.countSlotU256)
    (secondKey : key1 ≠ PoolManager.countSlotU256)
    (firstCredit : PoolManager.GasModify.tget W managerCtx key0 = credit0)
    (secondCredit : PoolManager.GasModify.tget W managerCtx key1 = credit1)
    (initialCount : PoolManager.GasModify.tget W managerCtx PoolManager.countSlotU256 =
      (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1)) :
    let ctx := r.context
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency0) posted0 g0 d0
        (fun w => TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → lowCredit child.checkpoint.world = credit1 →
      count child.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      takePairCredit ctx child.checkpoint.world currency1 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency1) (posted1 child.checkpoint.world)
        g1 d1 (fun w => count w = count (posted1 child.checkpoint.world))) →
    ∃ out, Nonempty (Frame.Run r
      (.exit (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out)))) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro ctx currency0 currency1 selected count lowCredit posted0 posted1 stage0 skip0 transfer0 transfer1
  obtain ⟨⟨pc, actual, state⟩, ⟨pre⟩, atTake, sameContext, ready⟩ := reached
  change pc = 0x379e at atTake
  change actual = r.context at sameContext
  subst pc
  subst actual
  obtain ⟨out, ⟨tail⟩, countZero⟩ :=
    takePair_decodeAndReturn_countZero (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1)
      R ready notStatic depth size free pointer gas width
      manager mapped0 mapped1 keys firstKey secondKey firstCredit secondCredit initialCount stage0 skip0
      (fun site child ⟨path⟩ => transfer0 site child ⟨Frame.Run.append pre path⟩)
      (fun site child ⟨path⟩ => transfer1 site child ⟨Frame.Run.append pre path⟩)
  exact ⟨out, ⟨Frame.Run.append pre tail⟩, countZero⟩

/-- Finish the count-tracked TAKE_PAIR after a witnessed callback prefix.
The transfer premises are scoped to the actual spawns from the original start. -/
theorem takePair_finishFromPrefix_countZero {r : Frame.Running} {managerCtx : CallContext} {W : World}
    {v : Vals} {key0 key1 credit0 credit1 : U256} {m : Memory} {G c p g0 g1 d0 d1 : Nat}
    (R : Req r.context v)
    (reached : Reach r fun q => q.pc = 0x379e ∧ q.context = r.context ∧
      Sh W q.state ((callRest v).drop 11) m G c)
    (notStatic : r.context.isStatic = false) (depth : 2 + max d0 d1 ≤ r.context.depthLeft)
    (size : m.size = 992) (free : m.wordAt 0x40 = p.toU256)
    (pointer : p = 0x280 ∨ p = 0x320) (gas : c + 650 + takePairBodyGas g0 g1 ≤ G)
    (width : G < 2 ^ 256)
    (manager : managerCtx.recipient = managerWord.toAddress)
    (mapped0 : currencyDeltaKey r.context (takePairWord r.context 0x224) = key0)
    (mapped1 : currencyDeltaKey r.context (takePairWord r.context 0x244) = key1)
    (keys : key0 ≠ key1) (firstKey : key0 ≠ PoolManager.countSlotU256)
    (secondKey : key1 ≠ PoolManager.countSlotU256)
    (firstCredit : PoolManager.GasModify.tget W managerCtx key0 = credit0)
    (secondCredit : PoolManager.GasModify.tget W managerCtx key1 = credit1)
    (initialCount : PoolManager.GasModify.tget W managerCtx PoolManager.countSlotU256 =
      (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1)) :
    let ctx := r.context
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let selected := takePairRecipient ctx W (takePairWord ctx 0x264)
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld W managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    TakePairStage ctx W currency0 selected →
    (takePairCredit ctx W currency0 = 0 → TakePairStage ctx W currency1 selected) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 32) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x413e → child.checkpoint.world = W →
      takePairCredit ctx W currency0 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency0) posted0 g0 d0
        (fun w => TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site child, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn child ⟨.call (p + 64) 0, false⟩ 0x3f52) →
      child.checkpoint.stack[1]? = some 0x2b5 → lowCredit child.checkpoint.world = credit1 →
      count child.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      takePairCredit ctx child.checkpoint.world currency1 ≠ 0 →
      TakePairTransferWithPostedWorld child (recipientTag currency1) (posted1 child.checkpoint.world)
        g1 d1 (fun w => count w = count (posted1 child.checkpoint.world))) →
    ∃ out, Nonempty (Frame.Run r
      (.exit (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out)))) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 :=
  takePair_finishFromPrefix_countZeroAny R reached.any notStatic depth size free pointer gas width
    manager mapped0 mapped1 keys firstKey secondKey firstCredit secondCredit initialCount

/-- The zero-delta modification posts both fee lanes at the callback’s take keys. -/
theorem zeroModify_postedTakePairCredits
    {ctx childCtx : CallContext} {W : World} {m : Memory}
    {slot in0 in1 delta : U256}
    (payer : childCtx.caller = ctx.recipient) :
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let takeKey0 := currencyDeltaKey ctx currency0
    let takeKey1 := currencyDeltaKey ctx currency1
    let events := PoolManager.GasModify.modifyEventMemory m
    let postKey0 := PoolManager.deltaSlotU256 childCtx.caller.toU256 (events.wordAt 0xa0)
    let postKey1 := PoolManager.deltaSlotU256 childCtx.caller.toU256 (events.wordAt 0xc0)
    let checkpoints := PoolManager.GasModify.positionCheckpointWorld W childCtx.recipient slot in0 in1
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let w1 := PoolManager.GasModify.accountDeltaWorld checkpoints childCtx postKey0 high
    let w2 := PoolManager.GasModify.accountDeltaWorld w1 childCtx postKey1 low
    m.wordAt 0xa0 = recipientTag currency0 →
    m.wordAt 0xc0 = recipientTag currency1 →
    takeKey0 ≠ takeKey1 →
    takeKey0 ≠ PoolManager.countSlotU256 →
    takeKey1 ≠ PoolManager.countSlotU256 →
    PoolManager.GasModify.tget W childCtx takeKey0 = 0 →
    PoolManager.GasModify.tget W childCtx takeKey1 = 0 →
    PoolManager.GasModify.tget W childCtx PoolManager.countSlotU256 = 0 →
    PoolManager.GasModify.tget w2 childCtx takeKey0 = high ∧
      PoolManager.GasModify.tget w2 childCtx takeKey1 = low ∧
      PoolManager.GasModify.tget w2 childCtx PoolManager.countSlotU256 =
        (if high = 0 then 0 else 1) + (if low = 0 then 0 else 1) := by
  intro currency0 currency1 takeKey0 takeKey1 events postKey0 postKey1 checkpoints high low w1 w2
    currencyWord0 currencyWord1 distinct firstKey secondKey old0 old1 oldCount
  have eventWord0 : events.wordAt 0xa0 = recipientTag currency0 :=
    (PoolManager.GasModify.modifyEventMemory_wordAt m 0xa0 (by decide)).trans currencyWord0
  have eventWord1 : events.wordAt 0xc0 = recipientTag currency1 :=
    (PoolManager.GasModify.modifyEventMemory_wordAt m 0xc0 (by decide)).trans currencyWord1
  have mapped0 : postKey0 = takeKey0 := calc
    postKey0 = PoolManager.deltaSlotU256 ctx.recipient.toU256 (events.wordAt 0xa0) :=
      congrArg (fun a : Address => PoolManager.deltaSlotU256 a.toU256 (events.wordAt 0xa0)) payer
    _ = PoolManager.deltaSlotU256 ctx.recipient.toU256 (recipientTag currency0) :=
      congrArg (PoolManager.deltaSlotU256 ctx.recipient.toU256) eventWord0
    _ = takeKey0 := takePair_debitSlot ctx currency0
  have mapped1 : postKey1 = takeKey1 := calc
    postKey1 = PoolManager.deltaSlotU256 ctx.recipient.toU256 (events.wordAt 0xc0) :=
      congrArg (fun a : Address => PoolManager.deltaSlotU256 a.toU256 (events.wordAt 0xc0)) payer
    _ = PoolManager.deltaSlotU256 ctx.recipient.toU256 (recipientTag currency1) :=
      congrArg (PoolManager.deltaSlotU256 ctx.recipient.toU256) eventWord1
    _ = takeKey1 := takePair_debitSlot ctx currency1
  have preCheckpoints (key : U256) :
      PoolManager.GasModify.tget checkpoints childCtx key =
        PoolManager.GasModify.tget W childCtx key := rfl
  have empty0 : PoolManager.GasModify.tget checkpoints childCtx postKey0 = 0 :=
    (preCheckpoints postKey0).trans
      ((congrArg (PoolManager.GasModify.tget W childCtx) mapped0).trans old0)
  have empty1 : PoolManager.GasModify.tget checkpoints childCtx postKey1 = 0 :=
    (preCheckpoints postKey1).trans
      ((congrArg (PoolManager.GasModify.tget W childCtx) mapped1).trans old1)
  have countEmpty : PoolManager.GasModify.tget checkpoints childCtx PoolManager.countSlotU256 = 0 :=
    (preCheckpoints _).trans oldCount
  obtain ⟨credit0, credit1, count⟩ :=
    PoolManager.GasModify.equalFees_postedWords (key0 := postKey0) (key1 := postKey1)
      (high := high) (low := low) checkpoints childCtx
      (fun eq => distinct (mapped0.symm.trans (eq.trans mapped1)))
      (fun eq => firstKey (mapped0.symm.trans eq))
      (fun eq => secondKey (mapped1.symm.trans eq))
      empty0 empty1 countEmpty
  exact ⟨(congrArg (PoolManager.GasModify.tget w2 childCtx) mapped0.symm).trans credit0,
    (congrArg (PoolManager.GasModify.tget w2 childCtx) mapped1.symm).trans credit1, count⟩

/-- `callback_zeroModifyToTakePairWithCredits`, keeping its one call: the modification child
(`ChildCall`). -/
theorem callback_zeroModifyToTakePairWithCreditsKeeps {r : Frame.Running} {v : Vals}
    {before : World} {L acc : Nat} (R : Req r.context v) (minima : LanesMeet 0 v.m0 v.m1)
    (paid : r.state.memory.size = 992) (notStatic : r.context.isStatic = false)
    (installed : (before.state.get managerWord.toAddress).code = PoolManager.code)
    (zero : v.x = 0) (flag : U256.and 0xff v.info = 0) :
    let child := modifyChild r.context before r.state v L acc
    let childCtx := child.message.context
    let W := child.checkpoint.world
    let base := PoolManager.GasModify.poolSlot childCtx
    let lo := U256.signextend 2 (PoolManager.GasModify.cw childCtx 0xa4)
    let up := U256.signextend 2 (PoolManager.GasModify.cw childCtx 0xc4)
    let slot := PoolManager.positionSlot base childCtx.caller lo up
      (PoolManager.GasModify.cw childCtx 0x104)
    let liq := (PoolManager.GasModify.sget W childCtx slot).and PoolManager.mask128W
    let in0 := PoolManager.insideWord W childCtx.recipient base lo up 1
    let in1 := PoolManager.insideWord W childCtx.recipient base lo up 2
    let m := PoolManager.GasModify.freshZeroPositionMemory childCtx
    let fees := PoolManager.feesDeltaWord
      (PoolManager.GasModify.feeMulDivWord (in0 - PoolManager.GasModify.sget W childCtx (slot + 1)) liq)
      (PoolManager.GasModify.feeMulDivWord (in1 - PoolManager.GasModify.sget W childCtx (slot + 2)) liq)
    let delta := PoolManager.feesDeltaWord (fees.arithmeticShiftRight 128) (U256.signextend 0xf fees)
    let events := PoolManager.GasModify.modifyEventMemory m
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := PoolManager.deltaSlotU256 childCtx.caller.toU256 (events.wordAt 0xa0)
    let key1 := PoolManager.deltaSlotU256 childCtx.caller.toU256 (events.wordAt 0xc0)
    let checkpoints := PoolManager.GasModify.positionCheckpointWorld W childCtx.recipient slot in0 in1
    let w1 := PoolManager.GasModify.accountDeltaWorld checkpoints childCtx key0 high
    let w2 := PoolManager.GasModify.accountDeltaWorld w1 childCtx key1 low
    let old0 := PoolManager.GasModify.tget checkpoints childCtx key0
    let old1 := PoolManager.GasModify.tget w1 childCtx key1
    let charge := PoolManager.GasModify.freshZeroPositionCharge W childCtx + 52168
      + PoolManager.GasModify.accountDeltaGas old0 high + PoolManager.GasModify.accountDeltaGas old1 low
    let output := fees.toBytes ++ fees.toBytes
    let resumeMemory := (r.state.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes
    let takeKey0 := currencyDeltaKey r.context (takePairWord r.context 0x224)
    let takeKey1 := currencyDeltaKey r.context (takePairWord r.context 0x244)
    step r = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    PoolManager.GasModify.Facts W childCtx →
    ((PoolManager.GasModify.cw childCtx 0x84).and PoolManager.mask160W).and 0x100 = 0 →
    76414 ≤ child.message.gas → liq ≠ 0 →
    (in0 - PoolManager.GasModify.sget W childCtx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - PoolManager.GasModify.sget W childCtx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    PoolManager.GasModify.cw childCtx 0x4 = recipientTag (takePairWord r.context 0x224) →
    PoolManager.GasModify.cw childCtx 0x24 = recipientTag (takePairWord r.context 0x244) →
    takeKey0 ≠ takeKey1 → takeKey0 ≠ PoolManager.countSlotU256 → takeKey1 ≠ PoolManager.countSlotU256 →
    PoolManager.GasModify.tget W childCtx takeKey0 = 0 →
    PoolManager.GasModify.tget W childCtx takeKey1 = 0 →
    PoolManager.GasModify.tget W childCtx PoolManager.countSlotU256 = 0 →
    ReachKeeps r (Blanc.Chain.CallView.CallsAre · [ChildCall r.context child]) fun q => q.pc = 0x379e ∧ q.context = r.context ∧ resumeMemory.size = 992 ∧
      resumeMemory.wordAt 0x40 = 0x280 ∧
      ∃ G', child.message.gas ≤ G' ∧ G' ≤ child.message.gas + 66200 ∧ charge ≤ 75573 ∧
        Sh w2 q.state ((callRest v).drop 11) resumeMemory (child.checkpoint.gasLeft + (G' - charge)) 841 ∧
        PoolManager.GasModify.tget w2 childCtx takeKey0 = high ∧
        PoolManager.GasModify.tget w2 childCtx takeKey1 = low ∧
        PoolManager.GasModify.tget w2 childCtx PoolManager.countSlotU256 =
          (if high = 0 then 0 else 1) + (if low = 0 then 0 else 1) := by
  intro child childCtx W base lo up slot liq in0 in1 m fees delta events high low key0 key1
    checkpoints w1 w2 old0 old1 charge output resumeMemory takeKey0 takeKey1 spawn facts disabled enough live
    fits0 fits1 guard0 guard1 matches0 matches1 distinct firstKey secondKey empty0 empty1 emptyCount
  have request : PoolManager.GasModify.Req childCtx :=
    modifyChild_req (ctx := r.context) (W := before) (s := r.state) (v := v) (L := L) (acc := acc)
      R.fork installed notStatic
  have zeroDelta : U256.signextend 0xf (PoolManager.GasModify.cw childCtx 0xe4) = 0 := by
    have arg : PoolManager.GasModify.cw childCtx 0xe4 = 0 - v.x :=
      modifyChild_deltaWord (ctx := r.context) (W := before) (s := r.state) (v := v) (L := L) (acc := acc)
    simpa only [arg, zero, U256.sub_self] using (show U256.signextend 0xf 0 = 0 by decide)
  have ordinary : ∀ f, WalkRules f →
      ¬ (Fork.ruleSet f).isPrecompile managerWord.toAddress :=
    fun _ h => h.not_precompile (by decide +kernel)
  have notPrecompile : ¬ childCtx.block.rules.isPrecompile managerWord.toAddress := ordinary _ R.fork
  have enoughChild : 75573 ≤ child.message.gas := (show 75573 ≤ 76414 by decide).trans enough
  obtain ⟨_, running, out, G', meter, sub, trail, entered, ⟨run⟩, _, lower, upper, _, bounded, settled⟩ :=
    PoolManager.GasModify.modifyZero_successfulCall (f := child) (a := managerWord.toAddress)
      rfl rfl notPrecompile request facts zeroDelta disabled enoughChild live fits0 fits1 guard0 guard1
  have repeated : delta = fees := PoolManager.GasModify.feesDeltaWord_roundtrip fees
  have bytes : delta.toBytes ++ fees.toBytes = output := congrArg (fun w : U256 => w.toBytes ++ fees.toBytes) repeated
  change Frame.Run running (.exit (.ok (.finished (delta.toBytes ++ fees.toBytes) out))) at run
  change settle child (.finished (delta.toBytes ++ fees.toBytes) out) =
    .ok (.success (delta.toBytes ++ fees.toBytes) (G' - charge) meter w2 sub trail) at settled
  have checkedRun : Frame.Run running (.exit (.ok (.finished output out))) :=
    Eq.mp (congrArg (fun b : Bytes => Frame.Run running (.exit (.ok (.finished b out)))) bytes) run
  have checkedSettlement : settle child (.finished output out) =
      .ok (.success output (G' - charge) meter w2 sub trail) :=
    Eq.mp (congrArg (fun b : Bytes => settle child (.finished b out) =
      .ok (.success b (G' - charge) meter w2 sub trail)) bytes) settled
  have chargeBound : charge ≤ 75573 := bounded
  have grantLower : child.message.gas ≤ G' := lower
  have refunded : 841 ≤ G' - charge :=
    Nat.le_sub_of_add_le ((Nat.add_le_add_left chargeBound 841).trans (enough.trans grantLower))
  have refundGas : 841 ≤ child.checkpoint.gasLeft + (G' - charge) :=
    refunded.trans (Nat.le_add_left _ _)
  obtain ⟨_, _, _, _, _, word0, word1⟩ := PoolManager.GasModify.positionFeeMemory_facts W childCtx false
  have currencyWord0 : m.wordAt 0xa0 = recipientTag (takePairWord r.context 0x224) := word0.trans matches0
  have currencyWord1 : m.wordAt 0xc0 = recipientTag (takePairWord r.context 0x244) := word1.trans matches1
  have observations := zeroModify_postedTakePairCredits (ctx := r.context) (childCtx := childCtx)
    (W := W) (m := m) (slot := slot) (in0 := in0) (in1 := in1) (delta := delta)
    rfl currencyWord0 currencyWord1 distinct firstKey secondKey empty0 empty1 emptyCount
  refine (callback_equalModifyWordsToTakePairKeeps (r := r) (v := v) (before := before) (after := w2)
    (L := L) (acc := acc) (childGas := G' - charge) (fees := fees) R minima paid flag spawn entered checkedRun
    checkedSettlement refundGas).mono (fun _ h => h) ?_
  intro q ⟨pc, sameCtx, memorySize, pointer, ready⟩
  exact ⟨pc, sameCtx, memorySize, pointer, G', lower, upper, chargeBound, ready, observations⟩

/-- The actual zero-liquidity modification runs, settles and resumes the
unnotified callback at the deployed TAKE_PAIR decoder with both fees posted. -/
theorem callback_zeroModifyToTakePairWithCredits {r : Frame.Running} {v : Vals}
    {before : World} {L acc : Nat} (R : Req r.context v) (minima : LanesMeet 0 v.m0 v.m1)
    (paid : r.state.memory.size = 992) (notStatic : r.context.isStatic = false)
    (installed : (before.state.get managerWord.toAddress).code = PoolManager.code)
    (zero : v.x = 0) (flag : U256.and 0xff v.info = 0) :
    let child := modifyChild r.context before r.state v L acc
    let childCtx := child.message.context
    let W := child.checkpoint.world
    let base := PoolManager.GasModify.poolSlot childCtx
    let lo := U256.signextend 2 (PoolManager.GasModify.cw childCtx 0xa4)
    let up := U256.signextend 2 (PoolManager.GasModify.cw childCtx 0xc4)
    let slot := PoolManager.positionSlot base childCtx.caller lo up
      (PoolManager.GasModify.cw childCtx 0x104)
    let liq := (PoolManager.GasModify.sget W childCtx slot).and PoolManager.mask128W
    let in0 := PoolManager.insideWord W childCtx.recipient base lo up 1
    let in1 := PoolManager.insideWord W childCtx.recipient base lo up 2
    let m := PoolManager.GasModify.freshZeroPositionMemory childCtx
    let fees := PoolManager.feesDeltaWord
      (PoolManager.GasModify.feeMulDivWord (in0 - PoolManager.GasModify.sget W childCtx (slot + 1)) liq)
      (PoolManager.GasModify.feeMulDivWord (in1 - PoolManager.GasModify.sget W childCtx (slot + 2)) liq)
    let delta := PoolManager.feesDeltaWord (fees.arithmeticShiftRight 128) (U256.signextend 0xf fees)
    let events := PoolManager.GasModify.modifyEventMemory m
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := PoolManager.deltaSlotU256 childCtx.caller.toU256 (events.wordAt 0xa0)
    let key1 := PoolManager.deltaSlotU256 childCtx.caller.toU256 (events.wordAt 0xc0)
    let checkpoints := PoolManager.GasModify.positionCheckpointWorld W childCtx.recipient slot in0 in1
    let w1 := PoolManager.GasModify.accountDeltaWorld checkpoints childCtx key0 high
    let w2 := PoolManager.GasModify.accountDeltaWorld w1 childCtx key1 low
    let old0 := PoolManager.GasModify.tget checkpoints childCtx key0
    let old1 := PoolManager.GasModify.tget w1 childCtx key1
    let charge := PoolManager.GasModify.freshZeroPositionCharge W childCtx + 52168
      + PoolManager.GasModify.accountDeltaGas old0 high + PoolManager.GasModify.accountDeltaGas old1 low
    let output := fees.toBytes ++ fees.toBytes
    let resumeMemory := (r.state.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes
    let takeKey0 := currencyDeltaKey r.context (takePairWord r.context 0x224)
    let takeKey1 := currencyDeltaKey r.context (takePairWord r.context 0x244)
    step r = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    PoolManager.GasModify.Facts W childCtx →
    ((PoolManager.GasModify.cw childCtx 0x84).and PoolManager.mask160W).and 0x100 = 0 →
    76414 ≤ child.message.gas → liq ≠ 0 →
    (in0 - PoolManager.GasModify.sget W childCtx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - PoolManager.GasModify.sget W childCtx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    PoolManager.GasModify.cw childCtx 0x4 = recipientTag (takePairWord r.context 0x224) →
    PoolManager.GasModify.cw childCtx 0x24 = recipientTag (takePairWord r.context 0x244) →
    takeKey0 ≠ takeKey1 → takeKey0 ≠ PoolManager.countSlotU256 → takeKey1 ≠ PoolManager.countSlotU256 →
    PoolManager.GasModify.tget W childCtx takeKey0 = 0 →
    PoolManager.GasModify.tget W childCtx takeKey1 = 0 →
    PoolManager.GasModify.tget W childCtx PoolManager.countSlotU256 = 0 →
    ReachAny r fun q => q.pc = 0x379e ∧ q.context = r.context ∧ resumeMemory.size = 992 ∧
      resumeMemory.wordAt 0x40 = 0x280 ∧
      ∃ G', child.message.gas ≤ G' ∧ G' ≤ child.message.gas + 66200 ∧ charge ≤ 75573 ∧
        Sh w2 q.state ((callRest v).drop 11) resumeMemory (child.checkpoint.gasLeft + (G' - charge)) 841 ∧
        PoolManager.GasModify.tget w2 childCtx takeKey0 = high ∧
        PoolManager.GasModify.tget w2 childCtx takeKey1 = low ∧
        PoolManager.GasModify.tget w2 childCtx PoolManager.countSlotU256 =
          (if high = 0 then 0 else 1) + (if low = 0 then 0 else 1) := by
  intro child childCtx W base lo up slot liq in0 in1 m fees delta events high low key0 key1
    checkpoints w1 w2 old0 old1 charge output resumeMemory takeKey0 takeKey1 spawn facts disabled enough live
    fits0 fits1 guard0 guard1 matches0 matches1 distinct firstKey secondKey empty0 empty1 emptyCount
  exact (callback_zeroModifyToTakePairWithCreditsKeeps (r := r) (v := v) (before := before) (L := L)
    (acc := acc) R minima paid notStatic installed zero flag spawn facts disabled enough live fits0 fits1 guard0 guard1 matches0 matches1 distinct firstKey secondKey empty0 empty1 emptyCount).any

/-- **An unnotified removal callback's calls**, in order: the removal `modifyLiquidity` child
(`ChildCall`), then the TAKE_PAIR's `exttload` queries and takes (`takePairCalls`). -/
def removalCallbackCalls (ctx : CallContext) (child : Frame)
    (currency0 currency1 selected credit0 credit1 : U256) (W0 W1 : World) :
    List (Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop) :=
  ChildCall ctx child :: takePairCalls ctx currency0 currency1 selected credit0 credit1 W0 W1

/-- The removal child followed by the observed queries and takes. -/
def removalObservedCalls (query : QueryObservation) (ctx : CallContext) (child : Frame)
    (currency0 currency1 selected credit0 credit1 : U256) (W0 W1 : World) :
    List (Blanc.Chain.CallView.Call → List Blanc.Chain.CallView.Item → Prop) :=
  ChildCall ctx child :: takePairObservedCalls query ctx currency0 currency1 selected credit0 credit1 W0 W1

/-- `callback_zeroModify_finishCountZero`, keeping the callback's calls (`removalCallbackCalls`):
the modification child, then the TAKE_PAIR's `exttload` queries and takes of the posted credits
`high` and `low`, the second arm starting in the world `W1` the first left. -/
theorem callback_zeroModify_finishCountZeroWithQueries (query : QueryObservation) {r : Frame.Running} {v : Vals}
    {before : World} {L acc g0 g1 d0 d1 : Nat} (R : Req r.context v) (minima : LanesMeet 0 v.m0 v.m1)
    (paid : r.state.memory.size = 992) (notStatic : r.context.isStatic = false)
    (depth : 2 + max d0 d1 ≤ r.context.depthLeft)
    (installed : (before.state.get managerWord.toAddress).code = PoolManager.code)
    (zero : v.x = 0) (flag : U256.and 0xff v.info = 0) :
    let child := modifyChild r.context before r.state v L acc
    let childCtx := child.message.context
    let W := child.checkpoint.world
    let base := PoolManager.GasModify.poolSlot childCtx
    let lo := U256.signextend 2 (PoolManager.GasModify.cw childCtx 0xa4)
    let up := U256.signextend 2 (PoolManager.GasModify.cw childCtx 0xc4)
    let slot := PoolManager.positionSlot base childCtx.caller lo up
      (PoolManager.GasModify.cw childCtx 0x104)
    let liq := (PoolManager.GasModify.sget W childCtx slot).and PoolManager.mask128W
    let in0 := PoolManager.insideWord W childCtx.recipient base lo up 1
    let in1 := PoolManager.insideWord W childCtx.recipient base lo up 2
    let m := PoolManager.GasModify.freshZeroPositionMemory childCtx
    let fees := PoolManager.feesDeltaWord
      (PoolManager.GasModify.feeMulDivWord (in0 - PoolManager.GasModify.sget W childCtx (slot + 1)) liq)
      (PoolManager.GasModify.feeMulDivWord (in1 - PoolManager.GasModify.sget W childCtx (slot + 2)) liq)
    let delta := PoolManager.feesDeltaWord (fees.arithmeticShiftRight 128) (U256.signextend 0xf fees)
    let events := PoolManager.GasModify.modifyEventMemory m
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := PoolManager.deltaSlotU256 childCtx.caller.toU256 (events.wordAt 0xa0)
    let key1 := PoolManager.deltaSlotU256 childCtx.caller.toU256 (events.wordAt 0xc0)
    let checkpoints := PoolManager.GasModify.positionCheckpointWorld W childCtx.recipient slot in0 in1
    let w1 := PoolManager.GasModify.accountDeltaWorld checkpoints childCtx key0 high
    let w2 := PoolManager.GasModify.accountDeltaWorld w1 childCtx key1 low
    let old0 := PoolManager.GasModify.tget checkpoints childCtx key0
    let old1 := PoolManager.GasModify.tget w1 childCtx key1
    let takeKey0 := currencyDeltaKey r.context (takePairWord r.context 0x224)
    let takeKey1 := currencyDeltaKey r.context (takePairWord r.context 0x244)
    let currency0 := takePairWord r.context 0x224
    let currency1 := takePairWord r.context 0x244
    let selected := takePairRecipient r.context w2 (takePairWord r.context 0x264)
    let count := fun w => PoolManager.GasModify.tget w childCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w childCtx takeKey1
    let posted0 := PoolManager.GasUnlock.takePostedWorld w2 managerWord.toAddress takeKey0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress takeKey1
    step r = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    PoolManager.GasModify.Facts W childCtx →
    ((PoolManager.GasModify.cw childCtx 0x84).and PoolManager.mask160W).and 0x100 = 0 →
    76414 ≤ child.message.gas → liq ≠ 0 →
    (in0 - PoolManager.GasModify.sget W childCtx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - PoolManager.GasModify.sget W childCtx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    PoolManager.GasModify.cw childCtx 0x4 = recipientTag (takePairWord r.context 0x224) →
    PoolManager.GasModify.cw childCtx 0x24 = recipientTag (takePairWord r.context 0x244) →
    takeKey0 ≠ takeKey1 → takeKey0 ≠ PoolManager.countSlotU256 → takeKey1 ≠ PoolManager.countSlotU256 →
    PoolManager.GasModify.tget W childCtx takeKey0 = 0 →
    PoolManager.GasModify.tget W childCtx takeKey1 = 0 →
    PoolManager.GasModify.tget W childCtx PoolManager.countSlotU256 = 0 →
    75573 + 841 + 650 + takePairBodyGas g0 g1 ≤ child.checkpoint.gasLeft + child.message.gas →
    child.checkpoint.gasLeft + child.message.gas + 66200 < 2 ^ 256 →
    TakePairStage r.context w2 currency0 selected →
    (takePairCredit r.context w2 currency0 = 0 → TakePairStage r.context w2 currency1 selected) →
    (∀ site take, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn take ⟨.call 0x2a0 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = w2 →
      takePairCredit r.context w2 currency0 ≠ 0 →
      TakePairTransferWithPostedWorld take (recipientTag currency0) posted0 g0 d0
        (fun w => TakePairStage r.context w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site take, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn take ⟨.call 0x2c0 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x2b5 → lowCredit take.checkpoint.world = low →
      count take.checkpoint.world = (if low = 0 then 0 else 1) →
      takePairCredit r.context take.checkpoint.world currency1 ≠ 0 →
      TakePairTransferWithPostedWorld take (recipientTag currency1) (posted1 take.checkpoint.world)
        g1 d1 (fun w => count w = count (posted1 take.checkpoint.world))) →
    ∃ out W1, RunKeeps r
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (removalObservedCalls query r.context child
        currency0 currency1 selected high low w2 W1)) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro child childCtx W base lo up slot liq in0 in1 m fees delta events high low key0 key1
    checkpoints w1 w2 old0 old1 takeKey0 takeKey1
    currency0 currency1 selected count lowCredit posted0 posted1
    spawn facts disabled enough live fits0 fits1 guard0 guard1 matches0 matches1 distinct firstKey secondKey
    empty0 empty1 emptyCount reserve width stage0 skip0 transfer0 transfer1
  let charge := PoolManager.GasModify.freshZeroPositionCharge W childCtx + 52168
    + PoolManager.GasModify.accountDeltaGas old0 high + PoolManager.GasModify.accountDeltaGas old1 low
  let output := fees.toBytes ++ fees.toBytes
  let resumeMemory := (r.state.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes
  obtain ⟨q, trace, callsTrace, atTake, sameContext, memorySize, free, G', lower, upper, chargeBound,
      ready, observed0, observed1, observedCount⟩ :=
    callback_zeroModifyToTakePairWithCreditsKeeps (r := r) (v := v) (before := before) (L := L) (acc := acc)
      R minima paid notStatic installed zero flag spawn facts disabled enough live fits0 fits1 guard0 guard1
      matches0 matches1 distinct firstKey secondKey empty0 empty1 emptyCount
  let G := child.checkpoint.gasLeft + (G' - charge)
  have reached : ReachKeeps r (Blanc.Chain.CallView.CallsAre · [ChildCall r.context child])
      fun q => q.pc = 0x379e ∧ q.context = r.context ∧
        Sh w2 q.state ((callRest v).drop 11) resumeMemory G 841 :=
    ⟨q, trace, callsTrace, atTake, sameContext, ready⟩
  have grantLower : child.message.gas ≤ G' := lower
  have grantUpper : G' ≤ child.message.gas + 66200 := upper
  have chargeLe : charge ≤ 75573 := chargeBound
  have resumedGas : 841 + 650 + takePairBodyGas g0 g1 ≤ G := by
    dsimp only [G]
    omega
  have resumedWidth : G < 2 ^ 256 := by
    dsimp only [G]
    omega
  have finish := takePair_finishFromPrefix_countZeroWithQueries query false (carry := fun _ => True)
    (managerCtx := childCtx) (key0 := takeKey0) (key1 := takeKey1) (credit0 := high) (credit1 := low)
    (p := 0x280) (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1)
    R reached notStatic depth memorySize free (Or.inl rfl) resumedGas resumedWidth
    rfl rfl rfl distinct firstKey secondKey observed0 observed1 observedCount stage0 (fun z => ⟨trivial, skip0 z⟩)
  simp only [true_and] at finish
  obtain ⟨out, W1, run, _, zero⟩ := finish transfer0 transfer1
  exact ⟨out, W1, run, zero⟩

theorem callback_zeroModify_finishCountZeroKeeps {r : Frame.Running} {v : Vals}
    {before : World} {L acc g0 g1 d0 d1 : Nat} (R : Req r.context v) (minima : LanesMeet 0 v.m0 v.m1)
    (paid : r.state.memory.size = 992) (notStatic : r.context.isStatic = false)
    (depth : 2 + max d0 d1 ≤ r.context.depthLeft)
    (installed : (before.state.get managerWord.toAddress).code = PoolManager.code)
    (zero : v.x = 0) (flag : U256.and 0xff v.info = 0) :
    let child := modifyChild r.context before r.state v L acc
    let childCtx := child.message.context
    let W := child.checkpoint.world
    let base := PoolManager.GasModify.poolSlot childCtx
    let lo := U256.signextend 2 (PoolManager.GasModify.cw childCtx 0xa4)
    let up := U256.signextend 2 (PoolManager.GasModify.cw childCtx 0xc4)
    let slot := PoolManager.positionSlot base childCtx.caller lo up
      (PoolManager.GasModify.cw childCtx 0x104)
    let liq := (PoolManager.GasModify.sget W childCtx slot).and PoolManager.mask128W
    let in0 := PoolManager.insideWord W childCtx.recipient base lo up 1
    let in1 := PoolManager.insideWord W childCtx.recipient base lo up 2
    let m := PoolManager.GasModify.freshZeroPositionMemory childCtx
    let fees := PoolManager.feesDeltaWord
      (PoolManager.GasModify.feeMulDivWord (in0 - PoolManager.GasModify.sget W childCtx (slot + 1)) liq)
      (PoolManager.GasModify.feeMulDivWord (in1 - PoolManager.GasModify.sget W childCtx (slot + 2)) liq)
    let delta := PoolManager.feesDeltaWord (fees.arithmeticShiftRight 128) (U256.signextend 0xf fees)
    let events := PoolManager.GasModify.modifyEventMemory m
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := PoolManager.deltaSlotU256 childCtx.caller.toU256 (events.wordAt 0xa0)
    let key1 := PoolManager.deltaSlotU256 childCtx.caller.toU256 (events.wordAt 0xc0)
    let checkpoints := PoolManager.GasModify.positionCheckpointWorld W childCtx.recipient slot in0 in1
    let w1 := PoolManager.GasModify.accountDeltaWorld checkpoints childCtx key0 high
    let w2 := PoolManager.GasModify.accountDeltaWorld w1 childCtx key1 low
    let old0 := PoolManager.GasModify.tget checkpoints childCtx key0
    let old1 := PoolManager.GasModify.tget w1 childCtx key1
    let takeKey0 := currencyDeltaKey r.context (takePairWord r.context 0x224)
    let takeKey1 := currencyDeltaKey r.context (takePairWord r.context 0x244)
    let currency0 := takePairWord r.context 0x224
    let currency1 := takePairWord r.context 0x244
    let selected := takePairRecipient r.context w2 (takePairWord r.context 0x264)
    let count := fun w => PoolManager.GasModify.tget w childCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w childCtx takeKey1
    let posted0 := PoolManager.GasUnlock.takePostedWorld w2 managerWord.toAddress takeKey0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress takeKey1
    step r = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    PoolManager.GasModify.Facts W childCtx →
    ((PoolManager.GasModify.cw childCtx 0x84).and PoolManager.mask160W).and 0x100 = 0 →
    76414 ≤ child.message.gas → liq ≠ 0 →
    (in0 - PoolManager.GasModify.sget W childCtx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - PoolManager.GasModify.sget W childCtx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    PoolManager.GasModify.cw childCtx 0x4 = recipientTag (takePairWord r.context 0x224) →
    PoolManager.GasModify.cw childCtx 0x24 = recipientTag (takePairWord r.context 0x244) →
    takeKey0 ≠ takeKey1 → takeKey0 ≠ PoolManager.countSlotU256 → takeKey1 ≠ PoolManager.countSlotU256 →
    PoolManager.GasModify.tget W childCtx takeKey0 = 0 →
    PoolManager.GasModify.tget W childCtx takeKey1 = 0 →
    PoolManager.GasModify.tget W childCtx PoolManager.countSlotU256 = 0 →
    75573 + 841 + 650 + takePairBodyGas g0 g1 ≤ child.checkpoint.gasLeft + child.message.gas →
    child.checkpoint.gasLeft + child.message.gas + 66200 < 2 ^ 256 →
    TakePairStage r.context w2 currency0 selected →
    (takePairCredit r.context w2 currency0 = 0 → TakePairStage r.context w2 currency1 selected) →
    (∀ site take, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn take ⟨.call 0x2a0 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = w2 →
      takePairCredit r.context w2 currency0 ≠ 0 →
      TakePairTransferWithPostedWorld take (recipientTag currency0) posted0 g0 d0
        (fun w => TakePairStage r.context w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site take, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn take ⟨.call 0x2c0 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x2b5 → lowCredit take.checkpoint.world = low →
      count take.checkpoint.world = (if low = 0 then 0 else 1) →
      takePairCredit r.context take.checkpoint.world currency1 ≠ 0 →
      TakePairTransferWithPostedWorld take (recipientTag currency1) (posted1 take.checkpoint.world)
        g1 d1 (fun w => count w = count (posted1 take.checkpoint.world))) →
    ∃ out W1, RunKeeps r
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (removalCallbackCalls r.context child
        currency0 currency1 selected high low w2 W1)) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 :=
  callback_zeroModify_finishCountZeroWithQueries .message (r := r) (v := v) (before := before) (L := L)
    (acc := acc) (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1) R minima paid notStatic depth installed zero flag

/-- Run and settle the actual zero-liquidity modification, then finish the
unnotified callback with the ABI empty-bytes reply and a clear manager count. -/
theorem callback_zeroModify_finishCountZero {r : Frame.Running} {v : Vals}
    {before : World} {L acc g0 g1 d0 d1 : Nat} (R : Req r.context v) (minima : LanesMeet 0 v.m0 v.m1)
    (paid : r.state.memory.size = 992) (notStatic : r.context.isStatic = false)
    (depth : 2 + max d0 d1 ≤ r.context.depthLeft)
    (installed : (before.state.get managerWord.toAddress).code = PoolManager.code)
    (zero : v.x = 0) (flag : U256.and 0xff v.info = 0) :
    let child := modifyChild r.context before r.state v L acc
    let childCtx := child.message.context
    let W := child.checkpoint.world
    let base := PoolManager.GasModify.poolSlot childCtx
    let lo := U256.signextend 2 (PoolManager.GasModify.cw childCtx 0xa4)
    let up := U256.signextend 2 (PoolManager.GasModify.cw childCtx 0xc4)
    let slot := PoolManager.positionSlot base childCtx.caller lo up
      (PoolManager.GasModify.cw childCtx 0x104)
    let liq := (PoolManager.GasModify.sget W childCtx slot).and PoolManager.mask128W
    let in0 := PoolManager.insideWord W childCtx.recipient base lo up 1
    let in1 := PoolManager.insideWord W childCtx.recipient base lo up 2
    let m := PoolManager.GasModify.freshZeroPositionMemory childCtx
    let fees := PoolManager.feesDeltaWord
      (PoolManager.GasModify.feeMulDivWord (in0 - PoolManager.GasModify.sget W childCtx (slot + 1)) liq)
      (PoolManager.GasModify.feeMulDivWord (in1 - PoolManager.GasModify.sget W childCtx (slot + 2)) liq)
    let delta := PoolManager.feesDeltaWord (fees.arithmeticShiftRight 128) (U256.signextend 0xf fees)
    let events := PoolManager.GasModify.modifyEventMemory m
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := PoolManager.deltaSlotU256 childCtx.caller.toU256 (events.wordAt 0xa0)
    let key1 := PoolManager.deltaSlotU256 childCtx.caller.toU256 (events.wordAt 0xc0)
    let checkpoints := PoolManager.GasModify.positionCheckpointWorld W childCtx.recipient slot in0 in1
    let w1 := PoolManager.GasModify.accountDeltaWorld checkpoints childCtx key0 high
    let w2 := PoolManager.GasModify.accountDeltaWorld w1 childCtx key1 low
    let old0 := PoolManager.GasModify.tget checkpoints childCtx key0
    let old1 := PoolManager.GasModify.tget w1 childCtx key1
    let takeKey0 := currencyDeltaKey r.context (takePairWord r.context 0x224)
    let takeKey1 := currencyDeltaKey r.context (takePairWord r.context 0x244)
    let currency0 := takePairWord r.context 0x224
    let currency1 := takePairWord r.context 0x244
    let selected := takePairRecipient r.context w2 (takePairWord r.context 0x264)
    let count := fun w => PoolManager.GasModify.tget w childCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w childCtx takeKey1
    let posted0 := PoolManager.GasUnlock.takePostedWorld w2 managerWord.toAddress takeKey0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress takeKey1
    step r = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    PoolManager.GasModify.Facts W childCtx →
    ((PoolManager.GasModify.cw childCtx 0x84).and PoolManager.mask160W).and 0x100 = 0 →
    76414 ≤ child.message.gas → liq ≠ 0 →
    (in0 - PoolManager.GasModify.sget W childCtx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - PoolManager.GasModify.sget W childCtx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    PoolManager.GasModify.cw childCtx 0x4 = recipientTag (takePairWord r.context 0x224) →
    PoolManager.GasModify.cw childCtx 0x24 = recipientTag (takePairWord r.context 0x244) →
    takeKey0 ≠ takeKey1 → takeKey0 ≠ PoolManager.countSlotU256 → takeKey1 ≠ PoolManager.countSlotU256 →
    PoolManager.GasModify.tget W childCtx takeKey0 = 0 →
    PoolManager.GasModify.tget W childCtx takeKey1 = 0 →
    PoolManager.GasModify.tget W childCtx PoolManager.countSlotU256 = 0 →
    75573 + 841 + 650 + takePairBodyGas g0 g1 ≤ child.checkpoint.gasLeft + child.message.gas →
    child.checkpoint.gasLeft + child.message.gas + 66200 < 2 ^ 256 →
    TakePairStage r.context w2 currency0 selected →
    (takePairCredit r.context w2 currency0 = 0 → TakePairStage r.context w2 currency1 selected) →
    (∀ site take, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn take ⟨.call 0x2a0 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = w2 →
      takePairCredit r.context w2 currency0 ≠ 0 →
      TakePairTransferWithPostedWorld take (recipientTag currency0) posted0 g0 d0
        (fun w => TakePairStage r.context w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site take, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn take ⟨.call 0x2c0 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x2b5 → lowCredit take.checkpoint.world = low →
      count take.checkpoint.world = (if low = 0 then 0 else 1) →
      takePairCredit r.context take.checkpoint.world currency1 ≠ 0 →
      TakePairTransferWithPostedWorld take (recipientTag currency1) (posted1 take.checkpoint.world)
        g1 d1 (fun w => count w = count (posted1 take.checkpoint.world))) →
    ∃ out, Nonempty (Frame.Run r
      (.exit (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out)))) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro child childCtx W base lo up slot liq in0 in1 m fees delta events high low key0 key1
    checkpoints w1 w2 old0 old1 takeKey0 takeKey1
    currency0 currency1 selected count lowCredit posted0 posted1
    spawn facts disabled enough live fits0 fits1 guard0 guard1 matches0 matches1 distinct firstKey secondKey
    empty0 empty1 emptyCount reserve width stage0 skip0 transfer0 transfer1
  obtain ⟨out, _, run, countZero⟩ := callback_zeroModify_finishCountZeroKeeps (r := r) (v := v)
    (before := before) (L := L) (acc := acc) (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1)
    R minima paid notStatic depth installed zero flag spawn facts disabled enough live fits0 fits1 guard0
    guard1 matches0 matches1 distinct firstKey secondKey empty0 empty1 emptyCount reserve width
    stage0 skip0 transfer0 transfer1
  exact ⟨out, run.nonempty, countZero⟩

/-- Reading the two ABI words returned by a removal gives the same lane checks as the
decoded delta and fees used to account for the position. -/
theorem modifyReply_twoWordChecks (delta fees packed : U256) :
    let output := delta.toBytes ++ fees.toBytes
    let upper := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
    let lower := U256.signextend 0xf delta - U256.signextend 0xf fees
    let first := Bytes.toU256 (output.take 32)
    let second := Bytes.toU256 (output.drop 32)
    let upperRead := first.arithmeticShiftRight 128 - second.arithmeticShiftRight 128
    let lowerRead := U256.signextend 0xf first - U256.signextend 0xf second
    U256.signextend 0xf upper = upper →
    U256.signextend 0xf lower = lower →
    packed = U256.or (upper <<< (128 : Nat)) (U256.and laneMask lower) →
    output.length = 64 ∧
      U256.signextend 0xf upperRead = upperRead ∧
      U256.signextend 0xf lowerRead = lowerRead ∧
      packed = U256.or (upperRead <<< (128 : Nat)) (U256.and laneMask lowerRead) := by
  intro output upper lower first second upperRead lowerRead upperFits lowerFits packedEq
  have readFirst : first = delta :=
    (congrArg Bytes.toU256
      (List.take_left' (l₁ := delta.toBytes) (l₂ := fees.toBytes) (U256.length_toBytes delta))).trans
        (U256.toU256_toBytes delta)
  have readSecond : second = fees :=
    (congrArg Bytes.toU256
      (List.drop_left' (l₁ := delta.toBytes) (l₂ := fees.toBytes) (U256.length_toBytes delta))).trans
        (U256.toU256_toBytes fees)
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (delta.toBytes ++ fees.toBytes).length = 64
    simp only [List.length_append, U256.length_toBytes]
  · simpa only [upperRead, readFirst, readSecond] using upperFits
  · simpa only [lowerRead, readFirst, readSecond] using lowerFits
  · simpa only [upperRead, lowerRead, readFirst, readSecond] using packedEq

/-- `callback_negativeModify_finishCountZero`, keeping the callback's calls
(`removalCallbackCalls`): the modification child, then the TAKE_PAIR's `exttload` queries and takes
of the observed credits, the second arm starting in the world `W1` the first left. -/
theorem callback_negativeModify_finishCountZeroWithQueries (query : QueryObservation)
    {r : Frame.Running} {v : Vals} {before after : World} {L acc childGas g0 g1 d0 d1 : Nat}
    {delta fees packed : U256} {modifyRunning : Frame.Running} {modifyOut : Frame.State}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (R : Req r.context v) (paid : r.state.memory.size = 992)
    (notStatic : r.context.isStatic = false) (depth : 2 + max d0 d1 ≤ r.context.depthLeft)
    (flag : U256.and 0xff v.info = 0)
    (spawn : step r = .ok (.spawn (modifyChild r.context before r.state v L acc)
      ⟨.call 0x240 64, false⟩ 0x5792))
    (entered : enter (modifyChild r.context before r.state v L acc) = .run modifyRunning)
    (run : Frame.Run modifyRunning
      (.exit (.ok (.finished (delta.toBytes ++ fees.toBytes) modifyOut))))
    (settled : settle (modifyChild r.context before r.state v L acc)
      (.finished (delta.toBytes ++ fees.toBytes) modifyOut) =
      .ok (.success (delta.toBytes ++ fees.toBytes) childGas meter after sub trail)) :
    let ctx := r.context
    let child := modifyChild ctx before r.state v L acc
    let managerCtx := child.message.context
    let output := delta.toBytes ++ fees.toBytes
    let _m := (r.state.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes
    let G := child.checkpoint.gasLeft + childGas
    let upperDiff := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
    let lowerDiff := U256.signextend 0xf delta - U256.signextend 0xf fees
    let credit0 := delta.arithmeticShiftRight 128
    let credit1 := U256.signextend 0xf delta
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let key0 := currencyDeltaKey ctx currency0
    let key1 := currencyDeltaKey ctx currency1
    let selected := takePairRecipient ctx after (takePairWord ctx 0x264)
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld after managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    U256.signextend 0xf upperDiff = upperDiff →
    U256.signextend 0xf lowerDiff = lowerDiff →
    packed = U256.or (upperDiff <<< (128 : Nat)) (U256.and laneMask lowerDiff) →
    U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 →
    U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 →
    LanesMeet packed v.m0 v.m1 →
    841 + 650 + takePairBodyGas g0 g1 ≤ G → G < 2 ^ 256 →
    key0 ≠ key1 → key0 ≠ PoolManager.countSlotU256 → key1 ≠ PoolManager.countSlotU256 →
    PoolManager.GasModify.tget after managerCtx key0 = credit0 →
    lowCredit after = credit1 →
    count after = (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1) →
    TakePairStage ctx after currency0 selected →
    (takePairCredit ctx after currency0 = 0 → TakePairStage ctx after currency1 selected) →
    (∀ site take, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn take ⟨.call 0x2a0 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = after →
      takePairCredit ctx after currency0 ≠ 0 →
      TakePairTransferWithPostedWorld take (recipientTag currency0) posted0 g0 d0
        (fun w => TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site take, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn take ⟨.call 0x2c0 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x2b5 → lowCredit take.checkpoint.world = credit1 →
      count take.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      takePairCredit ctx take.checkpoint.world currency1 ≠ 0 →
      TakePairTransferWithPostedWorld take (recipientTag currency1) (posted1 take.checkpoint.world)
        g1 d1 (fun w => count w = count (posted1 take.checkpoint.world))) →
    ∃ out W1, RunKeeps r
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (removalObservedCalls query r.context child
        currency0 currency1 selected credit0 credit1 after W1)) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro ctx child managerCtx output m G upperDiff lowerDiff credit0 credit1 currency0 currency1 key0 key1
    selected count lowCredit posted0 posted1 upperFits lowerFits packedEq upperOK lowerOK minima
    gas width keys firstKey secondKey firstCredit secondCredit initialCount stage0 skip0 transfer0 transfer1
  obtain ⟨reply, upperWordFits, lowerWordFits, packedWordEq⟩ :=
    modifyReply_twoWordChecks delta fees packed upperFits lowerFits packedEq
  have resumeGas : 841 ≤ G := by omega
  have decoder : ReachKeeps r (Blanc.Chain.CallView.CallsAre · [ChildCall r.context child]) fun q => q.pc = 0x379e ∧ q.context = r.context ∧
      m.size = 992 ∧ m.wordAt 0x40 = 0x280 ∧ Sh after q.state ((callRest v).drop 11) m G 841 :=
    callback_unnotifiedToTakePairKeeps
      (r := r) (v := v) (before := before) (after := after) (L := L) (acc := acc) (childGas := childGas)
      (output := output) (modifyRunning := modifyRunning) (modifyRaw := .finished output modifyOut)
      (meter := meter) (sub := sub) (trail := trail) (packed := packed)
      R paid reply flag upperWordFits lowerWordFits packedWordEq upperOK lowerOK minima
      spawn entered run settled resumeGas
  obtain ⟨q, trace, callsTrace, atTake, sameContext, size, free, ready⟩ := decoder
  have reached : ReachKeeps r (Blanc.Chain.CallView.CallsAre · [ChildCall r.context child])
      fun q => q.pc = 0x379e ∧ q.context = r.context ∧
        Sh after q.state ((callRest v).drop 11) m G 841 :=
    ⟨q, trace, callsTrace, atTake, sameContext, ready⟩
  have finish := takePair_finishFromPrefix_countZeroWithQueries query false (carry := fun _ => True)
    (r := r) (v := v) (managerCtx := managerCtx) (W := after) (m := m) (G := G) (c := 841) (p := 0x280)
    (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1)
    (key0 := key0) (key1 := key1) (credit0 := credit0) (credit1 := credit1)
    R reached notStatic depth size free (Or.inl rfl) gas width rfl rfl rfl
    keys firstKey secondKey firstCredit secondCredit initialCount stage0 (fun z => ⟨trivial, skip0 z⟩)
  simp only [true_and] at finish
  obtain ⟨out, W1, run, _, zero⟩ := finish transfer0 transfer1
  exact ⟨out, W1, run, zero⟩

theorem callback_negativeModify_finishCountZeroKeeps
    {r : Frame.Running} {v : Vals} {before after : World} {L acc childGas g0 g1 d0 d1 : Nat}
    {delta fees packed : U256} {modifyRunning : Frame.Running} {modifyOut : Frame.State}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (R : Req r.context v) (paid : r.state.memory.size = 992)
    (notStatic : r.context.isStatic = false) (depth : 2 + max d0 d1 ≤ r.context.depthLeft)
    (flag : U256.and 0xff v.info = 0)
    (spawn : step r = .ok (.spawn (modifyChild r.context before r.state v L acc)
      ⟨.call 0x240 64, false⟩ 0x5792))
    (entered : enter (modifyChild r.context before r.state v L acc) = .run modifyRunning)
    (run : Frame.Run modifyRunning
      (.exit (.ok (.finished (delta.toBytes ++ fees.toBytes) modifyOut))))
    (settled : settle (modifyChild r.context before r.state v L acc)
      (.finished (delta.toBytes ++ fees.toBytes) modifyOut) =
      .ok (.success (delta.toBytes ++ fees.toBytes) childGas meter after sub trail)) :
    let ctx := r.context
    let child := modifyChild ctx before r.state v L acc
    let managerCtx := child.message.context
    let output := delta.toBytes ++ fees.toBytes
    let _m := (r.state.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes
    let G := child.checkpoint.gasLeft + childGas
    let upperDiff := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
    let lowerDiff := U256.signextend 0xf delta - U256.signextend 0xf fees
    let credit0 := delta.arithmeticShiftRight 128
    let credit1 := U256.signextend 0xf delta
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let key0 := currencyDeltaKey ctx currency0
    let key1 := currencyDeltaKey ctx currency1
    let selected := takePairRecipient ctx after (takePairWord ctx 0x264)
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld after managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    U256.signextend 0xf upperDiff = upperDiff →
    U256.signextend 0xf lowerDiff = lowerDiff →
    packed = U256.or (upperDiff <<< (128 : Nat)) (U256.and laneMask lowerDiff) →
    U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 →
    U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 →
    LanesMeet packed v.m0 v.m1 →
    841 + 650 + takePairBodyGas g0 g1 ≤ G → G < 2 ^ 256 →
    key0 ≠ key1 → key0 ≠ PoolManager.countSlotU256 → key1 ≠ PoolManager.countSlotU256 →
    PoolManager.GasModify.tget after managerCtx key0 = credit0 →
    lowCredit after = credit1 →
    count after = (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1) →
    TakePairStage ctx after currency0 selected →
    (takePairCredit ctx after currency0 = 0 → TakePairStage ctx after currency1 selected) →
    (∀ site take, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn take ⟨.call 0x2a0 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = after →
      takePairCredit ctx after currency0 ≠ 0 →
      TakePairTransferWithPostedWorld take (recipientTag currency0) posted0 g0 d0
        (fun w => TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site take, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn take ⟨.call 0x2c0 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x2b5 → lowCredit take.checkpoint.world = credit1 →
      count take.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      takePairCredit ctx take.checkpoint.world currency1 ≠ 0 →
      TakePairTransferWithPostedWorld take (recipientTag currency1) (posted1 take.checkpoint.world)
        g1 d1 (fun w => count w = count (posted1 take.checkpoint.world))) →
    ∃ out W1, RunKeeps r
      (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
      (Blanc.Chain.CallView.CallsAre · (removalCallbackCalls r.context child
        currency0 currency1 selected credit0 credit1 after W1)) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 :=
  callback_negativeModify_finishCountZeroWithQueries .message (r := r) (v := v) (before := before)
    (after := after) (L := L) (acc := acc) (childGas := childGas) (g0 := g0) (g1 := g1) (d0 := d0)
    (d1 := d1) (delta := delta) (fees := fees) (packed := packed) (modifyRunning := modifyRunning)
    (modifyOut := modifyOut) (meter := meter) (sub := sub) (trail := trail) R paid notStatic depth flag
    spawn entered run settled

/-- Continue an unnotified negative modification through the actual two TAKE_PAIR
arms and return with the manager's nonzero-delta count cleared. -/
theorem callback_negativeModify_finishCountZero
    {r : Frame.Running} {v : Vals} {before after : World} {L acc childGas g0 g1 d0 d1 : Nat}
    {delta fees packed : U256} {modifyRunning : Frame.Running} {modifyOut : Frame.State}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (R : Req r.context v) (paid : r.state.memory.size = 992)
    (notStatic : r.context.isStatic = false) (depth : 2 + max d0 d1 ≤ r.context.depthLeft)
    (flag : U256.and 0xff v.info = 0)
    (spawn : step r = .ok (.spawn (modifyChild r.context before r.state v L acc)
      ⟨.call 0x240 64, false⟩ 0x5792))
    (entered : enter (modifyChild r.context before r.state v L acc) = .run modifyRunning)
    (run : Frame.Run modifyRunning
      (.exit (.ok (.finished (delta.toBytes ++ fees.toBytes) modifyOut))))
    (settled : settle (modifyChild r.context before r.state v L acc)
      (.finished (delta.toBytes ++ fees.toBytes) modifyOut) =
      .ok (.success (delta.toBytes ++ fees.toBytes) childGas meter after sub trail)) :
    let ctx := r.context
    let child := modifyChild ctx before r.state v L acc
    let managerCtx := child.message.context
    let output := delta.toBytes ++ fees.toBytes
    let _m := (r.state.memory.write 0x240 output).write 0x40 (0x280 : U256).toBytes
    let G := child.checkpoint.gasLeft + childGas
    let upperDiff := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
    let lowerDiff := U256.signextend 0xf delta - U256.signextend 0xf fees
    let credit0 := delta.arithmeticShiftRight 128
    let credit1 := U256.signextend 0xf delta
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let key0 := currencyDeltaKey ctx currency0
    let key1 := currencyDeltaKey ctx currency1
    let selected := takePairRecipient ctx after (takePairWord ctx 0x264)
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let posted0 := PoolManager.GasUnlock.takePostedWorld after managerWord.toAddress key0
    let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
    U256.signextend 0xf upperDiff = upperDiff →
    U256.signextend 0xf lowerDiff = lowerDiff →
    packed = U256.or (upperDiff <<< (128 : Nat)) (U256.and laneMask lowerDiff) →
    U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 →
    U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 →
    LanesMeet packed v.m0 v.m1 →
    841 + 650 + takePairBodyGas g0 g1 ≤ G → G < 2 ^ 256 →
    key0 ≠ key1 → key0 ≠ PoolManager.countSlotU256 → key1 ≠ PoolManager.countSlotU256 →
    PoolManager.GasModify.tget after managerCtx key0 = credit0 →
    lowCredit after = credit1 →
    count after = (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1) →
    TakePairStage ctx after currency0 selected →
    (takePairCredit ctx after currency0 = 0 → TakePairStage ctx after currency1 selected) →
    (∀ site take, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn take ⟨.call 0x2a0 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = after →
      takePairCredit ctx after currency0 ≠ 0 →
      TakePairTransferWithPostedWorld take (recipientTag currency0) posted0 g0 d0
        (fun w => TakePairStage ctx w currency1 selected ∧
          count w = count posted0 ∧ lowCredit w = lowCredit posted0)) →
    (∀ site take, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3f51 → step site = .ok (.spawn take ⟨.call 0x2c0 0, false⟩ 0x3f52) →
      take.checkpoint.stack[1]? = some 0x2b5 → lowCredit take.checkpoint.world = credit1 →
      count take.checkpoint.world = (if credit1 = 0 then 0 else 1) →
      takePairCredit ctx take.checkpoint.world currency1 ≠ 0 →
      TakePairTransferWithPostedWorld take (recipientTag currency1) (posted1 take.checkpoint.world)
        g1 d1 (fun w => count w = count (posted1 take.checkpoint.world))) →
    ∃ out, Nonempty (Frame.Run r
      (.exit (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out)))) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro ctx child managerCtx output m G upperDiff lowerDiff credit0 credit1 currency0 currency1 key0 key1
    selected count lowCredit posted0 posted1 upperFits lowerFits packedEq upperOK lowerOK minima
    gas width keys firstKey secondKey firstCredit secondCredit initialCount stage0 skip0 transfer0 transfer1
  obtain ⟨out, _, run, countZero⟩ := callback_negativeModify_finishCountZeroKeeps (g0 := g0)
    (g1 := g1) (d0 := d0) (d1 := d1) R paid notStatic depth flag spawn entered run settled
    upperFits lowerFits packedEq upperOK lowerOK minima gas width keys firstKey secondKey firstCredit
    secondCredit initialCount stage0 skip0 transfer0 transfer1
  exact ⟨out, run.nonempty, countZero⟩

/-- Finish the notified negative-modification callback after its actual two-word
settlement. The subscriber's actual reply preserves the observed credits and
count, and the two subsequent TAKE_PAIR transfers run from their witnessed
call sites. -/
theorem callback_negativeModify_notifiedFinishCountZero
    {r : Frame.Running} {v : Vals} {before after : World}
    {L acc childGas g0 g1 gs d0 d1 ds : Nat}
    {delta fees : U256} {modifyRunning : Frame.Running} {modifyOut : Frame.State}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (R : Req r.context v) (paid : r.state.memory.size = 992)
    (notStatic : r.context.isStatic = false) (depth : max (2 + max d0 d1) (1 + ds) ≤ r.context.depthLeft)
    (flag : U256.and 0xff v.info ≠ 0)
    (present : (after.state.get (subscriberWord after r.context v.t).toAddress).code.size.toU256 ≠ 0)
    (ordinary : getDelegatedCodeAddress
      (after.state.get (subscriberWord after r.context v.t).toAddress).code = none) :
    let child := modifyChild r.context before r.state v L acc
    let managerCtx := child.message.context
    let output := delta.toBytes ++ fees.toBytes
    let credit0 := delta.arithmeticShiftRight 128
    let credit1 := U256.signextend 0xf delta
    let upper := credit0 - fees.arithmeticShiftRight 128
    let lower := credit1 - U256.signextend 0xf fees
    let packed := U256.or (upper <<< (128 : Nat)) (U256.and laneMask lower)
    let currency0 := takePairWord r.context 0x224
    let currency1 := takePairWord r.context 0x244
    let key0 := currencyDeltaKey r.context currency0
    let key1 := currencyDeltaKey r.context currency1
    let highCredit := fun w => PoolManager.GasModify.tget w managerCtx key0
    let lowCredit := fun w => PoolManager.GasModify.tget w managerCtx key1
    let count := fun w => PoolManager.GasModify.tget w managerCtx PoolManager.countSlotU256
    let subscriberPost := fun returned : World =>
      let selected := takePairRecipient r.context returned (takePairWord r.context 0x264)
      let posted0 := PoolManager.GasUnlock.takePostedWorld returned managerWord.toAddress key0
      let posted1 := fun w => PoolManager.GasUnlock.takePostedWorld w managerWord.toAddress key1
      highCredit returned = highCredit after ∧ lowCredit returned = lowCredit after ∧
      count returned = count after ∧
      TakePairStage r.context returned currency0 selected ∧
      (takePairCredit r.context returned currency0 = 0 →
        TakePairStage r.context returned currency1 selected) ∧
      (∀ site take, Nonempty (Frame.Run.Prefix r site) →
        site.pc = 0x3f51 → step site = .ok (.spawn take ⟨.call 0x340 0, false⟩ 0x3f52) →
        take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = returned →
        takePairCredit r.context returned currency0 ≠ 0 →
        TakePairTransferWithPostedWorld take (recipientTag currency0) posted0 g0 d0
          (fun w => TakePairStage r.context w currency1 selected ∧
            count w = count posted0 ∧ lowCredit w = lowCredit posted0)) ∧
      (∀ site take, Nonempty (Frame.Run.Prefix r site) →
        site.pc = 0x3f51 → step site = .ok (.spawn take ⟨.call 0x360 0, false⟩ 0x3f52) →
        take.checkpoint.stack[1]? = some 0x2b5 → lowCredit take.checkpoint.world = credit1 →
        count take.checkpoint.world = (if credit1 = 0 then 0 else 1) →
        takePairCredit r.context take.checkpoint.world currency1 ≠ 0 →
        TakePairTransferWithPostedWorld take (recipientTag currency1) (posted1 take.checkpoint.world)
          g1 d1 (fun w => count w = count (posted1 take.checkpoint.world)))
    U256.signextend 0xf upper = upper →
    U256.signextend 0xf lower = lower →
    U256.sltCheck (U256.signextend 0xf (U256.arithmeticShiftRight packed 128)) 0 = 0 →
    U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 →
    LanesMeet packed v.m0 v.m1 →
    step r = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    enter child = .run modifyRunning →
    Frame.Run modifyRunning (.exit (.ok (.finished output modifyOut))) →
    settle child (.finished output modifyOut) = .ok (.success output childGas meter after sub trail) →
    7962 + max (inv64 gs) (gs + 559 + 650 + takePairBodyGas g0 g1) ≤
      child.checkpoint.gasLeft + childGas →
    child.checkpoint.gasLeft + childGas + 4500 < 2 ^ 256 →
    key0 ≠ key1 → key0 ≠ PoolManager.countSlotU256 → key1 ≠ PoolManager.countSlotU256 →
    highCredit after = credit0 → lowCredit after = credit1 →
    count after = (if credit0 = 0 then 0 else 1) + (if credit1 = 0 then 0 else 1) →
    (∀ site subscriber, Nonempty (Frame.Run.Prefix r site) →
      site.pc = 0x3361 → step site = .ok (.spawn subscriber ⟨.call 0 0, false⟩ 0x3362) →
      gs ≤ subscriber.message.gas →
      ds ≤ subscriber.message.context.depthLeft →
      subscriber.message.context.isStatic = false →
      ∃ running raw reply refund stateGas returned substate touches,
        enter subscriber = .run running ∧ Nonempty (Frame.Run running (.exit (.ok raw))) ∧
        settle subscriber raw = .ok (.success reply refund stateGas returned substate touches) ∧
        subscriber.message.gas ≤ refund + gs ∧ subscriberPost returned) →
    ∃ out, Nonempty (Frame.Run r (.exit (.ok (.finished modifyLiquiditiesUnlockReply out)))) ∧
      (out.world.transientStorage.getD managerWord.toAddress .empty).get PoolManager.countSlotU256 = 0 := by
  intro child managerCtx output credit0 credit1 upper lower packed currency0 currency1 key0 key1
    highCredit lowCredit count subscriberPost upperFits lowerFits upperOK lowerOK minima
    spawn entered run settled gas width keys firstKey secondKey observed0 observed1 observedCount
    subscriberSuccess
  obtain ⟨bytes, upperWordFits, lowerWordFits, packedEq⟩ :=
    modifyReply_twoWordChecks delta fees packed upperFits lowerFits
      (show packed = U256.or (upper <<< (128 : Nat)) (U256.and laneMask lower) from rfl)
  dsimp only [child] at gas width
  obtain ⟨q, path, atTake, sameContext, returned, m, G, subscriberKept,
      size, free, remaining, fits, ready⟩ :=
    callback_notifiedToTakePair (r := r) (v := v) (before := before) (after := after)
      (L := L) (acc := acc) (childGas := childGas) (output := output) (packed := packed)
      (modifyRunning := modifyRunning) (modifyRaw := .finished output modifyOut)
      (meter := meter) (sub := sub) (trail := trail)
      (subscriberPost := subscriberPost) (continuationGas := 650 + takePairBodyGas g0 g1)
      R paid bytes flag present ordinary notStatic (by omega)
      upperWordFits lowerWordFits packedEq upperOK lowerOK minima spawn entered run settled (by omega) width
      (fun site subscriber prefixRun atSub subSpawn subGasFloor subTotal subDepth subStatic => by
        have subFloor : gs ≤ subscriber.message.gas :=
          (le_except64th_inv64 gs).trans ((except64th_mono (by omega)).trans subGasFloor)
        have subDepthFloor : ds ≤ subscriber.message.context.depthLeft := by
          rw [subDepth]
          omega
        obtain ⟨running, raw, reply, refund, stateGas, retWorld, substate, touches,
            subEntered, subRun, subSettled, spendCap, post⟩ :=
          subscriberSuccess site subscriber prefixRun atSub subSpawn subFloor subDepthFloor subStatic
        exact ⟨running, raw, reply, refund, stateGas, retWorld, substate, touches,
          subEntered, subRun, subSettled, post, by omega⟩)
  have reached : ReachAny r fun site => site.pc = 0x379e ∧ site.context = r.context ∧
      Sh returned site.state ((callRest v).drop 11) m G 559 :=
    ⟨q, path, atTake, sameContext, ready⟩
  dsimp only [subscriberPost] at subscriberKept
  obtain ⟨same0, same1, sameCount, stage0, skip0, transfer0, transfer1⟩ := subscriberKept
  exact takePair_finishFromPrefix_countZeroAny
    (managerCtx := managerCtx) (key0 := key0) (key1 := key1) (credit0 := credit0) (credit1 := credit1)
    (p := 0x320) (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1)
    R reached notStatic (by omega) size free (Or.inr rfl) (by omega) fits
    rfl rfl rfl keys firstKey secondKey
    (same0.trans observed0) (same1.trans observed1) (sameCount.trans observedCount)
    stage0 skip0 transfer0 transfer1

/-- Observe the two TAKE_PAIR credits and count after a negative modification's
caller postings. The packed position write, fee-growth words and active store
are symbolic, while the clear branches select the actual event memory and world. -/
private theorem negativeModify_postedTakePairCredits
    {ctx childCtx : CallContext} {W : World} {m : Memory}
    {slot packed growth0 growth1 base lo up tick liquidityKey liquidityWord delta : U256}
    (payer : childCtx.caller = ctx.recipient) (paid : m.size = 864) :
    let currency0 := takePairWord ctx 0x224
    let currency1 := takePairWord ctx 0x244
    let takeKey0 := currencyDeltaKey ctx currency0
    let takeKey1 := currencyDeltaKey ctx currency1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let m1 := if lower = 0 then m else PoolManager.GasModify.insideScratch m base lo
    let m2 := if upper = 0 then m1 else PoolManager.GasModify.insideScratch m1 base up
    let events := PoolManager.GasModify.modifyEventMemory m2
    let postKey0 := PoolManager.deltaSlotU256 childCtx.caller.toU256 (events.wordAt 0xa0)
    let postKey1 := PoolManager.deltaSlotU256 childCtx.caller.toU256 (events.wordAt 0xc0)
    let tickWorld := PoolManager.GasModify.tickFlagsWorld W childCtx
    let written := sstoreWorld tickWorld childCtx.recipient slot packed
    let checkpoints := PoolManager.GasModify.positionCheckpointWorld written childCtx.recipient
      slot growth0 growth1
    let W1 := if lower = 0 then checkpoints else
      PoolManager.GasModify.clearTickWorld checkpoints childCtx.recipient (PoolManager.tickSlot base lo)
    let W2 := if upper = 0 then W1 else
      PoolManager.GasModify.clearTickWorld W1 childCtx.recipient (PoolManager.tickSlot base up)
    let beforePosts := if tick.toInt < lo.toInt then W2 else if tick.toInt < up.toInt then
      sstoreWorld W2 childCtx.recipient liquidityKey liquidityWord else W2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let w1 := PoolManager.GasModify.accountDeltaWorld beforePosts childCtx postKey0 high
    let w2 := PoolManager.GasModify.accountDeltaWorld w1 childCtx postKey1 low
    m.wordAt 0xa0 = recipientTag currency0 →
    m.wordAt 0xc0 = recipientTag currency1 →
    takeKey0 ≠ takeKey1 →
    takeKey0 ≠ PoolManager.countSlotU256 →
    takeKey1 ≠ PoolManager.countSlotU256 →
    PoolManager.GasModify.tget W childCtx takeKey0 = 0 →
    PoolManager.GasModify.tget W childCtx takeKey1 = 0 →
    PoolManager.GasModify.tget W childCtx PoolManager.countSlotU256 = 0 →
    PoolManager.GasModify.tget w2 childCtx takeKey0 = high ∧
      PoolManager.GasModify.tget w2 childCtx takeKey1 = low ∧
      PoolManager.GasModify.tget w2 childCtx PoolManager.countSlotU256 =
        (if high = 0 then 0 else 1) + (if low = 0 then 0 else 1) := by
  intro currency0 currency1 takeKey0 takeKey1 lower upper m1 m2 events postKey0 postKey1
    tickWorld written checkpoints W1 W2 beforePosts high low w1 w2
    currencyWord0 currencyWord1 distinct firstKey secondKey old0 old1 oldCount
  obtain ⟨_, keeps⟩ := PoolManager.GasModify.clearTicks_memory_keeps (m := m) base lo up paid
  change ∀ i : Nat, 64 ≤ i → m2.wordAt i = m.wordAt i at keeps
  have mapWord (offset : Nat) (currency : U256) (outside : 64 ≤ offset)
      (beforeEvent : offset + 32 ≤ 0x300)
      (word : m.wordAt offset = recipientTag currency) :
      PoolManager.deltaSlotU256 childCtx.caller.toU256 (events.wordAt offset) =
        currencyDeltaKey ctx currency := by
    have eventWord : events.wordAt offset = recipientTag currency :=
      (PoolManager.GasModify.modifyEventMemory_wordAt m2 offset beforeEvent).trans
        ((keeps offset outside).trans word)
    calc
      PoolManager.deltaSlotU256 childCtx.caller.toU256 (events.wordAt offset) =
          PoolManager.deltaSlotU256 ctx.recipient.toU256 (events.wordAt offset) :=
        congrArg (fun a : Address => PoolManager.deltaSlotU256 a.toU256 (events.wordAt offset)) payer
      _ = PoolManager.deltaSlotU256 ctx.recipient.toU256 (recipientTag currency) :=
        congrArg (PoolManager.deltaSlotU256 ctx.recipient.toU256) eventWord
      _ = currencyDeltaKey ctx currency := takePair_debitSlot ctx currency
  have mapped0 : postKey0 = takeKey0 :=
    mapWord 0xa0 currency0 (by decide) (by decide) currencyWord0
  have mapped1 : postKey1 = takeKey1 :=
    mapWord 0xc0 currency1 (by decide) (by decide) currencyWord1
  have preserved : beforePosts.transientStorage = W.transientStorage :=
    PoolManager.GasModify.modifyNegative_storagePrefix_transientStorage W childCtx
      slot packed growth0 growth1 base lo up lower upper tick liquidityKey liquidityWord
  have beforePosting (key : U256) :
      PoolManager.GasModify.tget beforePosts childCtx key =
        PoolManager.GasModify.tget W childCtx key :=
    congrArg (fun rows : TransientStorage => (rows.getD childCtx.recipient .empty).get key) preserved
  have empty0 : PoolManager.GasModify.tget beforePosts childCtx postKey0 = 0 :=
    (beforePosting postKey0).trans
      ((congrArg (PoolManager.GasModify.tget W childCtx) mapped0).trans old0)
  have empty1 : PoolManager.GasModify.tget beforePosts childCtx postKey1 = 0 :=
    (beforePosting postKey1).trans
      ((congrArg (PoolManager.GasModify.tget W childCtx) mapped1).trans old1)
  have countEmpty : PoolManager.GasModify.tget beforePosts childCtx PoolManager.countSlotU256 = 0 :=
    (beforePosting _).trans oldCount
  obtain ⟨credit0, credit1, count⟩ :=
    PoolManager.GasModify.equalFees_postedWords (key0 := postKey0) (key1 := postKey1)
      (high := high) (low := low) beforePosts childCtx
      (fun eq => distinct (mapped0.symm.trans (eq.trans mapped1)))
      (fun eq => firstKey (mapped0.symm.trans eq))
      (fun eq => secondKey (mapped1.symm.trans eq))
      empty0 empty1 countEmpty
  exact ⟨(congrArg (PoolManager.GasModify.tget w2 childCtx) mapped0.symm).trans credit0,
    (congrArg (PoolManager.GasModify.tget w2 childCtx) mapped1.symm).trans credit1, count⟩

def NegativeModifyCallbackReceipt
    (r : Frame.Running) (child : Frame) (delta fees : U256) (after : World)
    (finalCharge : Nat) : Prop :=
  let childCtx := child.message.context
  let key0 := currencyDeltaKey r.context (takePairWord r.context 0x224)
  let key1 := currencyDeltaKey r.context (takePairWord r.context 0x244)
  let high := delta.arithmeticShiftRight 128
  let low := U256.signextend 0xf delta
  let output := delta.toBytes ++ fees.toBytes
  step r = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) ∧
    PoolManager.GasModify.tget after childCtx key0 = high ∧
    PoolManager.GasModify.tget after childCtx key1 = low ∧
    PoolManager.GasModify.tget after childCtx PoolManager.countSlotU256 =
      (if high = 0 then 0 else 1) + (if low = 0 then 0 else 1) ∧
    ∃ running out G' meter sub trail, enter child = .run running ∧
      Nonempty (Frame.Run running (.exit (.ok (.finished output out)))) ∧
      settle child (.finished output out) =
        .ok (.success output (G' - finalCharge) meter after sub trail) ∧
      child.message.gas ≤ G' ∧ G' ≤ child.message.gas + 347400 ∧ finalCharge ≤ 363165

/-- The removal child settles with its two credits and makes no calls of its own. -/
theorem callback_negativeModify_settlesWithCreditsKeeps
    {r : Frame.Running} {v : Vals} {before : World} {L acc : Nat} {pLo pUp a0 a1 : U256}
    (R : Req r.context v) (notStatic : r.context.isStatic = false)
    (installed : (before.state.get managerWord.toAddress).code = PoolManager.code)
    (negativeInput : (U256.signextend 0xf (0 - v.x)).toInt < 0) :
    let child := modifyChild r.context before r.state v L acc
    let ctx := child.message.context
    let W := child.checkpoint.world
    let d := U256.signextend 0xf (PoolManager.GasModify.cw ctx 0xe4)
    let base := PoolManager.GasModify.poolSlot ctx
    let lo := U256.signextend 2 (PoolManager.GasModify.cw ctx 0xa4)
    let up := U256.signextend 2 (PoolManager.GasModify.cw ctx 0xc4)
    let salt := PoolManager.GasModify.cw ctx 0x104
    let slot := PoolManager.positionSlot base ctx.caller lo up salt
    let tickWorld := PoolManager.GasModify.tickFlagsWorld W ctx
    let tickMemory := PoolManager.GasModify.tickFlagsMemory W ctx
    let old := PoolManager.GasModify.sget tickWorld ctx slot
    let liq := old.and PoolManager.mask128W
    let in0 := PoolManager.insideWord tickWorld ctx.recipient base lo up 1
    let in1 := PoolManager.insideWord tickWorld ctx.recipient base lo up 2
    let scratch := PoolManager.GasModify.insideScratch (PoolManager.GasModify.insideScratch tickMemory base lo) base up
    let m := PoolManager.GasModify.positionLoadMemory (PoolManager.GasModify.positionKeyMemory scratch ctx.caller lo up salt)
      (PoolManager.positionKey ctx.caller lo up salt) base
    let written := sstoreWorld tickWorld ctx.recipient slot
      (PoolManager.GasModify.positionLiquidityStoreWord old (PoolManager.GasModify.positionLiquiditySum old d))
    let spent := PoolManager.GasModify.tickFlagsCharge W ctx + 2297 +
      PoolManager.GasModify.insideBranchReserve (PoolManager.GasModify.insideCurrentTick tickWorld ctx base) lo up + 2365 + 24387
    let fees := PoolManager.feesDeltaWord (PoolManager.GasModify.feeMulDivWord (in0 - PoolManager.GasModify.sget written ctx (slot + 1)) liq)
      (PoolManager.GasModify.feeMulDivWord (in1 - PoolManager.GasModify.sget written ctx (slot + 2)) liq)
    let checkpoints := PoolManager.GasModify.positionCheckpointWorld written ctx.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints else PoolManager.GasModify.clearTickWorld checkpoints ctx.recipient (PoolManager.tickSlot base lo)
    let m1 := if lower = 0 then m else PoolManager.GasModify.insideScratch m base lo
    let W2 := if upper = 0 then W1 else PoolManager.GasModify.clearTickWorld W1 ctx.recipient (PoolManager.tickSlot base up)
    let m2 := if upper = 0 then m1 else PoolManager.GasModify.insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 66461
    let upperCost := if upper = 0 then 20 else 66455
    let slot0 := PoolManager.GasModify.sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and PoolManager.mask160W
    let key := PoolManager.poolLiquiditySlot (m2.wordAt 0x80)
    let current := PoolManager.GasModify.sget W2 ctx key
    let new := PoolManager.GasModify.positionLiquiditySum current d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then PoolManager.feesDeltaWord a0 a1 else PoolManager.mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (PoolManager.GasModify.positionLiquidityStoreWord current new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        2361 + PoolManager.amount0NegativeGas pLo pUp (U256.signextend 0xf d) + PoolManager.tickMathGas lo + PoolManager.tickMathGas up
      else if tick.toInt < up.toInt then
        29256 + PoolManager.tickMathGas up + PoolManager.tickMathGas lo + PoolManager.amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 2730 + PoolManager.tickMathGas lo + PoolManager.tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    let delta := PoolManager.joinDeltaWord principal fees
    let events := PoolManager.GasModify.modifyEventMemory m2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := PoolManager.deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := PoolManager.deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := PoolManager.GasModify.accountDeltaWorld finalWorld ctx key0 high
    let w2 : World := PoolManager.GasModify.accountDeltaWorld w1 ctx key1 low
    let old0 := PoolManager.GasModify.tget finalWorld ctx key0
    let old1 := PoolManager.GasModify.tget w1 ctx key1
    let finalCharge : Nat :=
      spent + 48924 + charge + 3217 + PoolManager.GasModify.accountDeltaGas old0 high + PoolManager.GasModify.accountDeltaGas old1 low
    let takeKey0 := currencyDeltaKey r.context (takePairWord r.context 0x224)
    let takeKey1 := currencyDeltaKey r.context (takePairWord r.context 0x244)
    step r = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    PoolManager.GasModify.Facts W ctx →
    PoolManager.GasModify.TickFacts W ctx →
    (U256.eqCheck (PoolManager.GasModify.lowerSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (PoolManager.GasModify.cw ctx 0xa4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (PoolManager.GasModify.cw ctx 0x64)))) = 0) →
    (U256.eqCheck (PoolManager.GasModify.upperSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (PoolManager.GasModify.cw ctx 0xc4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (PoolManager.GasModify.cw ctx 0x64)))) = 0) →
    ((PoolManager.GasModify.cw ctx 0x84).and PoolManager.mask160W).and 0x100 = 0 →
    363165 ≤ child.message.gas →
    PoolManager.GasModify.positionLiquiditySum old d >>> (128 : Nat) = 0 →
    U256.gtCheck (PoolManager.c164A lo) (Bytes.toU256 [13, 137, 232]) = 0 →
    U256.gtCheck (PoolManager.c164A up) (Bytes.toU256 [13, 137, 232]) = 0 →
    Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat →
    Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat →
    (in0 - PoolManager.GasModify.sget written ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - PoolManager.GasModify.sget written ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 →
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    PoolManager.GasModify.cw ctx 0x4 = recipientTag (takePairWord r.context 0x224) →
    PoolManager.GasModify.cw ctx 0x24 = recipientTag (takePairWord r.context 0x244) →
    takeKey0 ≠ takeKey1 →
    takeKey0 ≠ PoolManager.countSlotU256 →
    takeKey1 ≠ PoolManager.countSlotU256 →
    PoolManager.GasModify.tget W ctx takeKey0 = 0 →
    PoolManager.GasModify.tget W ctx takeKey1 = 0 →
    PoolManager.GasModify.tget W ctx PoolManager.countSlotU256 = 0 →
    NegativeModifyCallbackReceipt r child delta fees w2 finalCharge ∧
      ChildKeeps child (Blanc.Chain.CallView.CallsAre · []) := by
  intro child ctx W d base lo up salt slot tickWorld tickMemory old liq in0 in1 scratch m written spent
    fees checkpoints lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key
    current new principal finalWorld routeCharge charge delta events high low key0 key1 w1 w2 old0 old1
    finalCharge takeKey0 takeKey1 spawn facts ticks lowerAligned upperAligned disabled childGasFloor
    positionFits loValid upValid loPrice upPrice fits0 fits1 belowMath insideMath aboveMath highFits lowFits
    guard0 guard1 matches0 matches1 distinct firstKey secondKey empty0 empty1 emptyCount
  let bytes : Bytes := delta.toBytes ++ fees.toBytes
  have request : PoolManager.GasModify.Req ctx :=
    modifyChild_req (ctx := r.context) (W := before) (s := r.state) (v := v) (L := L) (acc := acc)
      R.fork installed notStatic
  have rawArg : PoolManager.GasModify.cw ctx 0xe4 = 0 - v.x :=
    modifyChild_deltaWord (ctx := r.context) (W := before) (s := r.state) (v := v) (L := L) (acc := acc)
  have negativeChild : (U256.signextend 0xf (PoolManager.GasModify.cw ctx 0xe4)).toInt < 0 :=
    Eq.mp (congrArg (fun word : U256 => (U256.signextend 0xf word).toInt < 0) rawArg.symm) negativeInput
  have ordinary : ∀ f, WalkRules f →
      ¬ (Fork.ruleSet f).isPrecompile managerWord.toAddress :=
    fun _ h => h.not_precompile (by decide +kernel)
  have notPrecompile : ¬ ctx.block.rules.isPrecompile managerWord.toAddress := ordinary _ R.fork
  obtain ⟨_, running, out, G', meter, sub, trail, entered, run, _, lowerGas, upperGas, _, chargeBound, settled⟩ :=
    PoolManager.GasModify.modifyNegative_successfulCallKeeps (f := child) (a := managerWord.toAddress)
      (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1)
      rfl rfl notPrecompile request facts negativeChild ticks lowerAligned upperAligned disabled
      childGasFloor positionFits loValid upValid loPrice upPrice fits0 fits1 belowMath insideMath
      aboveMath highFits lowFits guard0 guard1
  have sameMemory : PoolManager.GasModify.positionFeeEntryMemory ctx tickMemory = m := rfl
  obtain ⟨memorySize, _, _, _, _, word0, word1⟩ :=
    PoolManager.GasModify.positionFeeMemory_facts W ctx true
  have memoryPaid : m.size = 864 :=
    Eq.mp (congrArg (fun memory : Memory => memory.size = 864) sameMemory) memorySize
  have currencyWord0 : m.wordAt 0xa0 = PoolManager.GasModify.cw ctx 0x4 :=
    Eq.mp (congrArg
      (fun memory : Memory => memory.wordAt 0xa0 = PoolManager.GasModify.cw ctx 0x4) sameMemory) word0
  have currencyWord1 : m.wordAt 0xc0 = PoolManager.GasModify.cw ctx 0x24 :=
    Eq.mp (congrArg
      (fun memory : Memory => memory.wordAt 0xc0 = PoolManager.GasModify.cw ctx 0x24) sameMemory) word1
  obtain ⟨observed0, observed1, observedCount⟩ :=
    negativeModify_postedTakePairCredits (ctx := r.context) (childCtx := ctx) (W := W) (m := m)
      (slot := slot) (packed := PoolManager.GasModify.positionLiquidityStoreWord old
        (PoolManager.GasModify.positionLiquiditySum old d))
      (growth0 := in0) (growth1 := in1) (base := base) (lo := lo) (up := up)
      (tick := tick) (liquidityKey := key)
      (liquidityWord := PoolManager.GasModify.positionLiquidityStoreWord current new) (delta := delta)
      rfl memoryPaid (currencyWord0.trans matches0) (currencyWord1.trans matches1)
      distinct firstKey secondKey empty0 empty1 emptyCount
  change RunKeeps running (.ok (.finished bytes out)) (Blanc.Chain.CallView.CallsAre · []) at run
  change settle child (.finished bytes out) =
    .ok (.success bytes (G' - finalCharge) meter w2 sub trail) at settled
  change finalCharge ≤ 363165 at chargeBound
  change PoolManager.GasModify.tget w2 ctx takeKey0 = high at observed0
  change PoolManager.GasModify.tget w2 ctx takeKey1 = low at observed1
  change PoolManager.GasModify.tget w2 ctx PoolManager.countSlotU256 =
    (if high = 0 then 0 else 1) + (if low = 0 then 0 else 1) at observedCount
  refine ⟨?_, run.childKeeps entered⟩
  exact ⟨spawn, observed0, observed1, observedCount, running, out, G', meter, sub, trail,
    entered, run.nonempty, settled, lowerGas, upperGas, chargeBound⟩

/-- Settle the actual negative modification child with its two ABI words and
observe the two TAKE_PAIR credits and count in the settled world. -/
theorem callback_negativeModify_settlesWithCredits
    {r : Frame.Running} {v : Vals} {before : World} {L acc : Nat} {pLo pUp a0 a1 : U256}
    (R : Req r.context v) (notStatic : r.context.isStatic = false)
    (installed : (before.state.get managerWord.toAddress).code = PoolManager.code)
    (negativeInput : (U256.signextend 0xf (0 - v.x)).toInt < 0) :
    let child := modifyChild r.context before r.state v L acc
    let ctx := child.message.context
    let W := child.checkpoint.world
    let d := U256.signextend 0xf (PoolManager.GasModify.cw ctx 0xe4)
    let base := PoolManager.GasModify.poolSlot ctx
    let lo := U256.signextend 2 (PoolManager.GasModify.cw ctx 0xa4)
    let up := U256.signextend 2 (PoolManager.GasModify.cw ctx 0xc4)
    let salt := PoolManager.GasModify.cw ctx 0x104
    let slot := PoolManager.positionSlot base ctx.caller lo up salt
    let tickWorld := PoolManager.GasModify.tickFlagsWorld W ctx
    let tickMemory := PoolManager.GasModify.tickFlagsMemory W ctx
    let old := PoolManager.GasModify.sget tickWorld ctx slot
    let liq := old.and PoolManager.mask128W
    let in0 := PoolManager.insideWord tickWorld ctx.recipient base lo up 1
    let in1 := PoolManager.insideWord tickWorld ctx.recipient base lo up 2
    let scratch := PoolManager.GasModify.insideScratch (PoolManager.GasModify.insideScratch tickMemory base lo) base up
    let m := PoolManager.GasModify.positionLoadMemory (PoolManager.GasModify.positionKeyMemory scratch ctx.caller lo up salt)
      (PoolManager.positionKey ctx.caller lo up salt) base
    let written := sstoreWorld tickWorld ctx.recipient slot
      (PoolManager.GasModify.positionLiquidityStoreWord old (PoolManager.GasModify.positionLiquiditySum old d))
    let spent := PoolManager.GasModify.tickFlagsCharge W ctx + 2297 +
      PoolManager.GasModify.insideBranchReserve (PoolManager.GasModify.insideCurrentTick tickWorld ctx base) lo up + 2365 + 24387
    let fees := PoolManager.feesDeltaWord (PoolManager.GasModify.feeMulDivWord (in0 - PoolManager.GasModify.sget written ctx (slot + 1)) liq)
      (PoolManager.GasModify.feeMulDivWord (in1 - PoolManager.GasModify.sget written ctx (slot + 2)) liq)
    let checkpoints := PoolManager.GasModify.positionCheckpointWorld written ctx.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints else PoolManager.GasModify.clearTickWorld checkpoints ctx.recipient (PoolManager.tickSlot base lo)
    let m1 := if lower = 0 then m else PoolManager.GasModify.insideScratch m base lo
    let W2 := if upper = 0 then W1 else PoolManager.GasModify.clearTickWorld W1 ctx.recipient (PoolManager.tickSlot base up)
    let m2 := if upper = 0 then m1 else PoolManager.GasModify.insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 66461
    let upperCost := if upper = 0 then 20 else 66455
    let slot0 := PoolManager.GasModify.sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and PoolManager.mask160W
    let key := PoolManager.poolLiquiditySlot (m2.wordAt 0x80)
    let current := PoolManager.GasModify.sget W2 ctx key
    let new := PoolManager.GasModify.positionLiquiditySum current d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then PoolManager.feesDeltaWord a0 a1 else PoolManager.mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (PoolManager.GasModify.positionLiquidityStoreWord current new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        2361 + PoolManager.amount0NegativeGas pLo pUp (U256.signextend 0xf d) + PoolManager.tickMathGas lo + PoolManager.tickMathGas up
      else if tick.toInt < up.toInt then
        29256 + PoolManager.tickMathGas up + PoolManager.tickMathGas lo + PoolManager.amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 2730 + PoolManager.tickMathGas lo + PoolManager.tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    let delta := PoolManager.joinDeltaWord principal fees
    let events := PoolManager.GasModify.modifyEventMemory m2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := PoolManager.deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := PoolManager.deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := PoolManager.GasModify.accountDeltaWorld finalWorld ctx key0 high
    let w2 : World := PoolManager.GasModify.accountDeltaWorld w1 ctx key1 low
    let old0 := PoolManager.GasModify.tget finalWorld ctx key0
    let old1 := PoolManager.GasModify.tget w1 ctx key1
    let finalCharge : Nat :=
      spent + 48924 + charge + 3217 + PoolManager.GasModify.accountDeltaGas old0 high + PoolManager.GasModify.accountDeltaGas old1 low
    let takeKey0 := currencyDeltaKey r.context (takePairWord r.context 0x224)
    let takeKey1 := currencyDeltaKey r.context (takePairWord r.context 0x244)
    step r = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    PoolManager.GasModify.Facts W ctx →
    PoolManager.GasModify.TickFacts W ctx →
    (U256.eqCheck (PoolManager.GasModify.lowerSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (PoolManager.GasModify.cw ctx 0xa4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (PoolManager.GasModify.cw ctx 0x64)))) = 0) →
    (U256.eqCheck (PoolManager.GasModify.upperSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (PoolManager.GasModify.cw ctx 0xc4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (PoolManager.GasModify.cw ctx 0x64)))) = 0) →
    ((PoolManager.GasModify.cw ctx 0x84).and PoolManager.mask160W).and 0x100 = 0 →
    363165 ≤ child.message.gas →
    PoolManager.GasModify.positionLiquiditySum old d >>> (128 : Nat) = 0 →
    U256.gtCheck (PoolManager.c164A lo) (Bytes.toU256 [13, 137, 232]) = 0 →
    U256.gtCheck (PoolManager.c164A up) (Bytes.toU256 [13, 137, 232]) = 0 →
    Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat →
    Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat →
    (in0 - PoolManager.GasModify.sget written ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - PoolManager.GasModify.sget written ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 →
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    PoolManager.GasModify.cw ctx 0x4 = recipientTag (takePairWord r.context 0x224) →
    PoolManager.GasModify.cw ctx 0x24 = recipientTag (takePairWord r.context 0x244) →
    takeKey0 ≠ takeKey1 →
    takeKey0 ≠ PoolManager.countSlotU256 →
    takeKey1 ≠ PoolManager.countSlotU256 →
    PoolManager.GasModify.tget W ctx takeKey0 = 0 →
    PoolManager.GasModify.tget W ctx takeKey1 = 0 →
    PoolManager.GasModify.tget W ctx PoolManager.countSlotU256 = 0 →
    NegativeModifyCallbackReceipt r child delta fees w2 finalCharge := by
  intro child ctx W d base lo up salt slot tickWorld tickMemory old liq in0 in1 scratch m written spent
    fees checkpoints lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key
    current new principal finalWorld routeCharge charge delta events high low key0 key1 w1 w2 old0 old1
    finalCharge takeKey0 takeKey1 spawn facts ticks lowerAligned upperAligned disabled childGasFloor
    positionFits loValid upValid loPrice upPrice fits0 fits1 belowMath insideMath aboveMath highFits lowFits
    guard0 guard1 matches0 matches1 distinct firstKey secondKey empty0 empty1 emptyCount
  exact (callback_negativeModify_settlesWithCreditsKeeps (L := L) (acc := acc)
    (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1) R notStatic installed negativeInput
    spawn facts ticks lowerAligned upperAligned disabled childGasFloor positionFits loValid upValid
    loPrice upPrice fits0 fits1 belowMath insideMath aboveMath highFits lowFits guard0 guard1
    matches0 matches1 distinct firstKey secondKey empty0 empty1 emptyCount).1


/-- **The removal child's receipt, its charge within `M`.** As `NegativeModifyCallbackReceipt`, with
the child's whole charge at most `M` (the gas its branch needs) in place of `363165`. -/
def NegativeModifyCallbackReceiptAt (M : Nat)
    (r : Frame.Running) (child : Frame) (delta fees : U256) (after : World)
    (finalCharge : Nat) : Prop :=
  let childCtx := child.message.context
  let key0 := currencyDeltaKey r.context (takePairWord r.context 0x224)
  let key1 := currencyDeltaKey r.context (takePairWord r.context 0x244)
  let high := delta.arithmeticShiftRight 128
  let low := U256.signextend 0xf delta
  let output := delta.toBytes ++ fees.toBytes
  step r = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) ∧
    PoolManager.GasModify.tget after childCtx key0 = high ∧
    PoolManager.GasModify.tget after childCtx key1 = low ∧
    PoolManager.GasModify.tget after childCtx PoolManager.countSlotU256 =
      (if high = 0 then 0 else 1) + (if low = 0 then 0 else 1) ∧
    ∃ running out G' meter sub trail, enter child = .run running ∧
      Nonempty (Frame.Run running (.exit (.ok (.finished output out)))) ∧
      settle child (.finished output out) =
        .ok (.success output (G' - finalCharge) meter after sub trail) ∧
      child.message.gas ≤ G' ∧ G' ≤ child.message.gas + 347400 ∧ finalCharge ≤ M

theorem NegativeModifyCallbackReceiptAt.receipt {M : Nat} {r : Frame.Running} {child : Frame}
    {delta fees : U256} {after : World} {finalCharge : Nat}
    (h : NegativeModifyCallbackReceiptAt M r child delta fees after finalCharge) (within : M ≤ 363165) :
    NegativeModifyCallbackReceipt r child delta fees after finalCharge := by
  obtain ⟨spawn, c0, c1, cc, running, out, G', meter, sub, trail, entered, run, settled, lo, hi, charge⟩ := h
  exact ⟨spawn, c0, c1, cc, running, out, G', meter, sub, trail, entered, run, settled, lo, hi,
    charge.trans within⟩

/-- **The removal child settles with its two credits, within the gas its branch needs.** As
`callback_negativeModify_settlesWithCreditsKeeps`, for a child given at least `M` gas, where `M`
covers the priced prefix's costliest `78567` and the branch's need (`negativeModifyBudget`); the
child's whole charge, priced by what the walk knows (`modifyNegative_successfulCallKeepsAtPriced`),
is then at most `M`. -/
theorem callback_negativeModify_settlesWithCreditsKeepsAt
    {r : Frame.Running} {v : Vals} {before : World} {L acc : Nat} {pLo pUp a0 a1 : U256} {M : Nat}
    (rules : WalkRules r.context.block.fork) (notStatic : r.context.isStatic = false)
    (installed : (before.state.get managerWord.toAddress).code = PoolManager.code)
    (negativeInput : (U256.signextend 0xf (0 - v.x)).toInt < 0) :
    let child := modifyChild r.context before r.state v L acc
    let ctx := child.message.context
    let W := child.checkpoint.world
    let d := U256.signextend 0xf (PoolManager.GasModify.cw ctx 0xe4)
    let base := PoolManager.GasModify.poolSlot ctx
    let lo := U256.signextend 2 (PoolManager.GasModify.cw ctx 0xa4)
    let up := U256.signextend 2 (PoolManager.GasModify.cw ctx 0xc4)
    let salt := PoolManager.GasModify.cw ctx 0x104
    let slot := PoolManager.positionSlot base ctx.caller lo up salt
    let tickWorld := PoolManager.GasModify.tickFlagsWorld W ctx
    let tickMemory := PoolManager.GasModify.tickFlagsMemory W ctx
    let old := PoolManager.GasModify.sget tickWorld ctx slot
    let liq := old.and PoolManager.mask128W
    let in0 := PoolManager.insideWord tickWorld ctx.recipient base lo up 1
    let in1 := PoolManager.insideWord tickWorld ctx.recipient base lo up 2
    let scratch := PoolManager.GasModify.insideScratch (PoolManager.GasModify.insideScratch tickMemory base lo) base up
    let m := PoolManager.GasModify.positionLoadMemory (PoolManager.GasModify.positionKeyMemory scratch ctx.caller lo up salt)
      (PoolManager.positionKey ctx.caller lo up salt) base
    let written := sstoreWorld tickWorld ctx.recipient slot
      (PoolManager.GasModify.positionLiquidityStoreWord old (PoolManager.GasModify.positionLiquiditySum old d))
    let spent := PoolManager.GasModify.tickFlagsChargePriced W ctx + 297 +
      PoolManager.GasModify.insideBranchReserve (PoolManager.GasModify.insideCurrentTick tickWorld ctx base) lo up + 2365 + 3187
    let fees := PoolManager.feesDeltaWord (PoolManager.GasModify.feeMulDivWord (in0 - PoolManager.GasModify.sget written ctx (slot + 1)) liq)
      (PoolManager.GasModify.feeMulDivWord (in1 - PoolManager.GasModify.sget written ctx (slot + 2)) liq)
    let checkpoints := PoolManager.GasModify.positionCheckpointWorld written ctx.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints else PoolManager.GasModify.clearTickWorld checkpoints ctx.recipient (PoolManager.tickSlot base lo)
    let m1 := if lower = 0 then m else PoolManager.GasModify.insideScratch m base lo
    let W2 := if upper = 0 then W1 else PoolManager.GasModify.clearTickWorld W1 ctx.recipient (PoolManager.tickSlot base up)
    let m2 := if upper = 0 then m1 else PoolManager.GasModify.insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 15161
    let upperCost := if upper = 0 then 20 else 15155
    let slot0 := PoolManager.GasModify.sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and PoolManager.mask160W
    let key := PoolManager.poolLiquiditySlot (m2.wordAt 0x80)
    let current := PoolManager.GasModify.sget W2 ctx key
    let new := PoolManager.GasModify.positionLiquiditySum current d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then PoolManager.feesDeltaWord a0 a1 else PoolManager.mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (PoolManager.GasModify.positionLiquidityStoreWord current new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        361 + PoolManager.amount0NegativeGas pLo pUp (U256.signextend 0xf d) + PoolManager.tickMathGas lo + PoolManager.tickMathGas up
      else if tick.toInt < up.toInt then
        6056 + PoolManager.tickMathGas up + PoolManager.tickMathGas lo + PoolManager.amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 730 + PoolManager.tickMathGas lo + PoolManager.tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    let delta := PoolManager.joinDeltaWord principal fees
    let events := PoolManager.GasModify.modifyEventMemory m2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := PoolManager.deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := PoolManager.deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := PoolManager.GasModify.accountDeltaWorld finalWorld ctx key0 high
    let w2 : World := PoolManager.GasModify.accountDeltaWorld w1 ctx key1 low
    let old0 := PoolManager.GasModify.tget finalWorld ctx key0
    let old1 := PoolManager.GasModify.tget w1 ctx key1
    let finalCharge : Nat :=
      spent + 44724 + charge + 3217 + PoolManager.GasModify.accountDeltaGas old0 high + PoolManager.GasModify.accountDeltaGas old1 low
    let takeKey0 := currencyDeltaKey r.context (takePairWord r.context 0x224)
    let takeKey1 := currencyDeltaKey r.context (takePairWord r.context 0x244)
    step r = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    PoolManager.GasModify.Facts W ctx →
    PoolManager.GasModify.TickFacts W ctx →
    (U256.eqCheck (PoolManager.GasModify.lowerSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (PoolManager.GasModify.cw ctx 0xa4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (PoolManager.GasModify.cw ctx 0x64)))) = 0) →
    (U256.eqCheck (PoolManager.GasModify.upperSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (PoolManager.GasModify.cw ctx 0xc4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (PoolManager.GasModify.cw ctx 0x64)))) = 0) →
    ((PoolManager.GasModify.cw ctx 0x84).and PoolManager.mask160W).and 0x100 = 0 →
    78567 ≤ M → M ≤ child.message.gas → PoolManager.GasModify.negativeModifyBudget W ctx ≤ M →
    PoolManager.GasModify.positionLiquiditySum old d >>> (128 : Nat) = 0 →
    U256.gtCheck (PoolManager.c164A lo) (Bytes.toU256 [13, 137, 232]) = 0 →
    U256.gtCheck (PoolManager.c164A up) (Bytes.toU256 [13, 137, 232]) = 0 →
    Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat →
    Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat →
    (in0 - PoolManager.GasModify.sget written ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - PoolManager.GasModify.sget written ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 →
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    PoolManager.GasModify.cw ctx 0x4 = recipientTag (takePairWord r.context 0x224) →
    PoolManager.GasModify.cw ctx 0x24 = recipientTag (takePairWord r.context 0x244) →
    takeKey0 ≠ takeKey1 →
    takeKey0 ≠ PoolManager.countSlotU256 →
    takeKey1 ≠ PoolManager.countSlotU256 →
    PoolManager.GasModify.tget W ctx takeKey0 = 0 →
    PoolManager.GasModify.tget W ctx takeKey1 = 0 →
    PoolManager.GasModify.tget W ctx PoolManager.countSlotU256 = 0 →
    NegativeModifyCallbackReceiptAt M r child delta fees w2 finalCharge ∧
      ChildKeeps child (Blanc.Chain.CallView.CallsAre · []) := by
  intro child ctx W d base lo up salt slot tickWorld tickMemory old liq in0 in1 scratch m written spent
    fees checkpoints lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key
    current new principal finalWorld routeCharge charge delta events high low key0 key1 w1 w2 old0 old1
    finalCharge takeKey0 takeKey1 spawn facts ticks lowerAligned upperAligned disabled prefixGas childGas
    budget positionFits loValid upValid loPrice upPrice fits0 fits1 belowMath insideMath aboveMath highFits lowFits
    guard0 guard1 matches0 matches1 distinct firstKey secondKey empty0 empty1 emptyCount
  let bytes : Bytes := delta.toBytes ++ fees.toBytes
  have request : PoolManager.GasModify.Req ctx :=
    modifyChild_req (ctx := r.context) (W := before) (s := r.state) (v := v) (L := L) (acc := acc)
      rules installed notStatic
  have rawArg : PoolManager.GasModify.cw ctx 0xe4 = 0 - v.x :=
    modifyChild_deltaWord (ctx := r.context) (W := before) (s := r.state) (v := v) (L := L) (acc := acc)
  have negativeChild : (U256.signextend 0xf (PoolManager.GasModify.cw ctx 0xe4)).toInt < 0 :=
    Eq.mp (congrArg (fun word : U256 => (U256.signextend 0xf word).toInt < 0) rawArg.symm) negativeInput
  have ordinary : ∀ f, WalkRules f →
      ¬ (Fork.ruleSet f).isPrecompile managerWord.toAddress :=
    fun _ h => h.not_precompile (by decide +kernel)
  have notPrecompile : ¬ ctx.block.rules.isPrecompile managerWord.toAddress := ordinary _ rules
  obtain ⟨_, running, out, G', meter, sub, trail, entered, run, _, lowerGas, upperGas, _, chargeBound, settled⟩ :=
    PoolManager.GasModify.modifyNegative_successfulCallKeepsAtPriced (f := child) (a := managerWord.toAddress)
      (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1)
      rfl rfl notPrecompile request facts negativeChild ticks lowerAligned upperAligned disabled
      prefixGas childGas budget positionFits loValid upValid loPrice upPrice fits0 fits1 belowMath insideMath
      aboveMath highFits lowFits guard0 guard1
  have sameMemory : PoolManager.GasModify.positionFeeEntryMemory ctx tickMemory = m := rfl
  obtain ⟨memorySize, _, _, _, _, word0, word1⟩ :=
    PoolManager.GasModify.positionFeeMemory_facts W ctx true
  have memoryPaid : m.size = 864 :=
    Eq.mp (congrArg (fun memory : Memory => memory.size = 864) sameMemory) memorySize
  have currencyWord0 : m.wordAt 0xa0 = PoolManager.GasModify.cw ctx 0x4 :=
    Eq.mp (congrArg
      (fun memory : Memory => memory.wordAt 0xa0 = PoolManager.GasModify.cw ctx 0x4) sameMemory) word0
  have currencyWord1 : m.wordAt 0xc0 = PoolManager.GasModify.cw ctx 0x24 :=
    Eq.mp (congrArg
      (fun memory : Memory => memory.wordAt 0xc0 = PoolManager.GasModify.cw ctx 0x24) sameMemory) word1
  obtain ⟨observed0, observed1, observedCount⟩ :=
    negativeModify_postedTakePairCredits (ctx := r.context) (childCtx := ctx) (W := W) (m := m)
      (slot := slot) (packed := PoolManager.GasModify.positionLiquidityStoreWord old
        (PoolManager.GasModify.positionLiquiditySum old d))
      (growth0 := in0) (growth1 := in1) (base := base) (lo := lo) (up := up)
      (tick := tick) (liquidityKey := key)
      (liquidityWord := PoolManager.GasModify.positionLiquidityStoreWord current new) (delta := delta)
      rfl memoryPaid (currencyWord0.trans matches0) (currencyWord1.trans matches1)
      distinct firstKey secondKey empty0 empty1 emptyCount
  change RunKeeps running (.ok (.finished bytes out)) (Blanc.Chain.CallView.CallsAre · []) at run
  change settle child (.finished bytes out) =
    .ok (.success bytes (G' - finalCharge) meter w2 sub trail) at settled
  change finalCharge ≤ M at chargeBound
  change PoolManager.GasModify.tget w2 ctx takeKey0 = high at observed0
  change PoolManager.GasModify.tget w2 ctx takeKey1 = low at observed1
  change PoolManager.GasModify.tget w2 ctx PoolManager.countSlotU256 =
    (if high = 0 then 0 else 1) + (if low = 0 then 0 else 1) at observedCount
  refine ⟨?_, run.childKeeps entered⟩
  exact ⟨spawn, observed0, observed1, observedCount, running, out, G', meter, sub, trail,
    entered, run.nonempty, settled, lowerGas, upperGas, chargeBound⟩

/-- As `callback_negativeModify_settlesWithCredits`, within the gas the branch needs, `M`. -/
theorem callback_negativeModify_settlesWithCreditsAt
    {r : Frame.Running} {v : Vals} {before : World} {L acc : Nat} {pLo pUp a0 a1 : U256} {M : Nat}
    (R : Req r.context v) (notStatic : r.context.isStatic = false)
    (installed : (before.state.get managerWord.toAddress).code = PoolManager.code)
    (negativeInput : (U256.signextend 0xf (0 - v.x)).toInt < 0) :
    let child := modifyChild r.context before r.state v L acc
    let ctx := child.message.context
    let W := child.checkpoint.world
    let d := U256.signextend 0xf (PoolManager.GasModify.cw ctx 0xe4)
    let base := PoolManager.GasModify.poolSlot ctx
    let lo := U256.signextend 2 (PoolManager.GasModify.cw ctx 0xa4)
    let up := U256.signextend 2 (PoolManager.GasModify.cw ctx 0xc4)
    let salt := PoolManager.GasModify.cw ctx 0x104
    let slot := PoolManager.positionSlot base ctx.caller lo up salt
    let tickWorld := PoolManager.GasModify.tickFlagsWorld W ctx
    let tickMemory := PoolManager.GasModify.tickFlagsMemory W ctx
    let old := PoolManager.GasModify.sget tickWorld ctx slot
    let liq := old.and PoolManager.mask128W
    let in0 := PoolManager.insideWord tickWorld ctx.recipient base lo up 1
    let in1 := PoolManager.insideWord tickWorld ctx.recipient base lo up 2
    let scratch := PoolManager.GasModify.insideScratch (PoolManager.GasModify.insideScratch tickMemory base lo) base up
    let m := PoolManager.GasModify.positionLoadMemory (PoolManager.GasModify.positionKeyMemory scratch ctx.caller lo up salt)
      (PoolManager.positionKey ctx.caller lo up salt) base
    let written := sstoreWorld tickWorld ctx.recipient slot
      (PoolManager.GasModify.positionLiquidityStoreWord old (PoolManager.GasModify.positionLiquiditySum old d))
    let spent := PoolManager.GasModify.tickFlagsChargePriced W ctx + 297 +
      PoolManager.GasModify.insideBranchReserve (PoolManager.GasModify.insideCurrentTick tickWorld ctx base) lo up + 2365 + 3187
    let fees := PoolManager.feesDeltaWord (PoolManager.GasModify.feeMulDivWord (in0 - PoolManager.GasModify.sget written ctx (slot + 1)) liq)
      (PoolManager.GasModify.feeMulDivWord (in1 - PoolManager.GasModify.sget written ctx (slot + 2)) liq)
    let checkpoints := PoolManager.GasModify.positionCheckpointWorld written ctx.recipient slot in0 in1
    let lower := m.wordAt 0x280
    let upper := m.wordAt 0x2c0
    let W1 := if lower = 0 then checkpoints else PoolManager.GasModify.clearTickWorld checkpoints ctx.recipient (PoolManager.tickSlot base lo)
    let m1 := if lower = 0 then m else PoolManager.GasModify.insideScratch m base lo
    let W2 := if upper = 0 then W1 else PoolManager.GasModify.clearTickWorld W1 ctx.recipient (PoolManager.tickSlot base up)
    let m2 := if upper = 0 then m1 else PoolManager.GasModify.insideScratch m1 base up
    let lowerCost := if lower = 0 then 26 else 15161
    let upperCost := if upper = 0 then 20 else 15155
    let slot0 := PoolManager.GasModify.sget W2 ctx base
    let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
    let sqrtP := slot0.and PoolManager.mask160W
    let key := PoolManager.poolLiquiditySlot (m2.wordAt 0x80)
    let current := PoolManager.GasModify.sget W2 ctx key
    let new := PoolManager.GasModify.positionLiquiditySum current d
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then PoolManager.feesDeltaWord a0 a1 else PoolManager.mask128W.and a1
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then
        sstoreWorld W2 ctx.recipient key (PoolManager.GasModify.positionLiquidityStoreWord current new)
      else W2
    let routeCharge := if tick.toInt < lo.toInt then
        361 + PoolManager.amount0NegativeGas pLo pUp (U256.signextend 0xf d) + PoolManager.tickMathGas lo + PoolManager.tickMathGas up
      else if tick.toInt < up.toInt then
        6056 + PoolManager.tickMathGas up + PoolManager.tickMathGas lo + PoolManager.amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
      else 730 + PoolManager.tickMathGas lo + PoolManager.tickMathGas up
    let charge := lowerCost + upperCost + 15 + routeCharge
    let delta := PoolManager.joinDeltaWord principal fees
    let events := PoolManager.GasModify.modifyEventMemory m2
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let key0 := PoolManager.deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xa0)
    let key1 := PoolManager.deltaSlotU256 ctx.caller.toU256 (events.wordAt 0xc0)
    let w1 := PoolManager.GasModify.accountDeltaWorld finalWorld ctx key0 high
    let w2 : World := PoolManager.GasModify.accountDeltaWorld w1 ctx key1 low
    let old0 := PoolManager.GasModify.tget finalWorld ctx key0
    let old1 := PoolManager.GasModify.tget w1 ctx key1
    let finalCharge : Nat :=
      spent + 44724 + charge + 3217 + PoolManager.GasModify.accountDeltaGas old0 high + PoolManager.GasModify.accountDeltaGas old1 low
    let takeKey0 := currencyDeltaKey r.context (takePairWord r.context 0x224)
    let takeKey1 := currencyDeltaKey r.context (takePairWord r.context 0x244)
    step r = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    PoolManager.GasModify.Facts W ctx →
    PoolManager.GasModify.TickFacts W ctx →
    (U256.eqCheck (PoolManager.GasModify.lowerSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (PoolManager.GasModify.cw ctx 0xa4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (PoolManager.GasModify.cw ctx 0x64)))) = 0) →
    (U256.eqCheck (PoolManager.GasModify.upperSame W ctx) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (PoolManager.GasModify.cw ctx 0xc4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (PoolManager.GasModify.cw ctx 0x64)))) = 0) →
    ((PoolManager.GasModify.cw ctx 0x84).and PoolManager.mask160W).and 0x100 = 0 →
    78567 ≤ M → M ≤ child.message.gas → PoolManager.GasModify.negativeModifyBudget W ctx ≤ M →
    PoolManager.GasModify.positionLiquiditySum old d >>> (128 : Nat) = 0 →
    U256.gtCheck (PoolManager.c164A lo) (Bytes.toU256 [13, 137, 232]) = 0 →
    U256.gtCheck (PoolManager.c164A up) (Bytes.toU256 [13, 137, 232]) = 0 →
    Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat →
    Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat →
    (in0 - PoolManager.GasModify.sget written ctx (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (in1 - PoolManager.GasModify.sget written ctx (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 →
    (tick.toInt < lo.toInt → 0 < min pLo.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) →
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < min sqrtP.toNat pUp.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) →
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) →
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 →
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees →
    (high ≠ 0 → old0.sltCheck 0 = (old0 + high).sltCheck high) →
    (low ≠ 0 → old1.sltCheck 0 = (old1 + low).sltCheck low) →
    PoolManager.GasModify.cw ctx 0x4 = recipientTag (takePairWord r.context 0x224) →
    PoolManager.GasModify.cw ctx 0x24 = recipientTag (takePairWord r.context 0x244) →
    takeKey0 ≠ takeKey1 →
    takeKey0 ≠ PoolManager.countSlotU256 →
    takeKey1 ≠ PoolManager.countSlotU256 →
    PoolManager.GasModify.tget W ctx takeKey0 = 0 →
    PoolManager.GasModify.tget W ctx takeKey1 = 0 →
    PoolManager.GasModify.tget W ctx PoolManager.countSlotU256 = 0 →
    NegativeModifyCallbackReceiptAt M r child delta fees w2 finalCharge := by
  intro child ctx W d base lo up salt slot tickWorld tickMemory old liq in0 in1 scratch m written spent
    fees checkpoints lower upper W1 m1 W2 m2 lowerCost upperCost slot0 tick sqrtP key
    current new principal finalWorld routeCharge charge delta events high low key0 key1 w1 w2 old0 old1
    finalCharge takeKey0 takeKey1 spawn facts ticks lowerAligned upperAligned disabled prefixGas childGas
    budget positionFits loValid upValid loPrice upPrice fits0 fits1 belowMath insideMath aboveMath highFits lowFits
    guard0 guard1 matches0 matches1 distinct firstKey secondKey empty0 empty1 emptyCount
  exact (callback_negativeModify_settlesWithCreditsKeepsAt (L := L) (acc := acc)
    (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1) R.fork notStatic installed negativeInput
    spawn facts ticks lowerAligned upperAligned disabled prefixGas childGas budget positionFits loValid upValid
    loPrice upPrice fits0 fits1 belowMath insideMath aboveMath highFits lowFits guard0 guard1
    matches0 matches1 distinct firstKey secondKey empty0 empty1 emptyCount).1

end Blanc.Lift.UniswapV4.PositionManager.GasCallback
