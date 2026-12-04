import Blanc.Lift.UniswapV4.PositionManager.GasCallbackNotify
import Jaune.WordFacts

/-! The deployed packed-difference continuation used by both subscriber branches. -/

namespace Blanc.Lift.UniswapV4.PositionManager.GasCallback

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie)

private def laneMask : U256 := 0xffffffffffffffffffffffffffffffff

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
    {packed : U256} {S : List U256} {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (push0 : ctx.block.rules.opcodes.push0 = true)
    (shifts : ctx.block.rules.opcodes.shifts = true)
    (h : Sh W s (packed :: 0 :: 0 :: 0x2b5 :: 0x2b5 :: 0x379e :: S) m G c)
    (upperOK : U256.sltCheck (U256.signextend 0xf (U256.arithmeticShiftRight packed 128)) 0 = 0)
    (gas : c + 142 ≤ G) (room : S.length + 14 < 1024)
    (k : ∀ s', Sh W s' (0 :: packed :: 0 :: 0x2b5 :: U256.arithmeticShiftRight packed 128 ::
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
  refine h13.swap hc (pc := 0x50ee) 2 (S' := 0x2b5 :: 0 :: 0 :: packed :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 16) (by omega) fun _ h16 => ?_
  refine h16.swap hc (pc := 0x50ef) 1 (S' := 0 :: 0 :: 0x2b5 :: packed :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 19) (by omega) fun _ h19 => ?_
  refine h19.swap hc (pc := 0x50f0) 0 (S' := 0 :: 0 :: 0x2b5 :: packed :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.swap hc (pc := 0x50f1) 2 (S' := packed :: 0 :: 0x2b5 :: 0 :: 0x2b5 :: 0x379e :: S) rfl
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
  refine h37.swap hc (pc := 0x5107) 4 (S' := 0 :: laneMask :: packed :: 0 :: 0x2b5 :: upper :: 0x2b5 :: 0x379e :: S) rfl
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
  refine h108.swap hc (pc := 0x5112) 1 (S' := 0 :: laneMask :: (U256.and laneMask upper) :: laneMask :: packed :: 0 :: 0x2b5 :: upper :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 111) (by omega) fun _ h111 => ?_
  refine h111.bin hc (pc := 0x5113) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0 (by decide +kernel) (c + 114) (by omega) fun _ h114 => ?_
  refine h114.swap hc (pc := 0x5114) 1 (S' := laneMask :: (U256.and laneMask upper) :: 0 :: packed :: 0 :: 0x2b5 :: upper :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 117) (by omega) fun _ h117 => ?_
  refine h117.dup hc (pc := 0x5115) 2 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 120) (by omega) fun _ h120 => ?_
  refine h120.swap hc (pc := 0x5116) 1 (S' := (U256.and laneMask upper) :: laneMask :: 0 :: 0 :: packed :: 0 :: 0x2b5 :: upper :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 123) (by omega) fun _ h123 => ?_
  refine h123.bin hc (pc := 0x5117) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.and (U256.and laneMask upper) laneMask) rfl (c + 126) (by omega) fun _ h126 => ?_
  refine h126.bin hc (pc := 0x5118) (op := .lt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0 (U256.ltCheck_eq_zero_of_toNat_le (Nat.zero_le _)) (c + 129) (by omega) fun _ h129 => ?_
  refine h129.push hc (pc := 0x5119) [0x51, 0x99] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x5199 (c + 132) rfl (by omega) fun _ h132 => ?_
  refine h132.jumpi_fall hc (pc := 0x511c) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 142) (by omega) fun _ h142 => ?_
  exact k _ h142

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
    Reach ⟨0x435d, ctx, s⟩ fun r => r.pc = 0x379e ∧ r.context = ctx ∧ Sh W r.state S m G (c + 298) := by
  let upper := U256.arithmeticShiftRight packed 128
  let lower := U256.signextend 0xf packed
  refine packedCheckUpper hc push0 shifts h upperOK (by omega) room fun _ h142 => ?_
  refine h142.pop hc (pc := 0x511d) (nextAt_trie (by decide +kernel))
    (by omega) (c + 144) (by omega) fun _ h144 => ?_
  refine h144.push hc (pc := 0x511e) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    laneMask (c + 147) rfl (by omega) fun _ h147 => ?_
  refine h147.swap hc (pc := 0x512f) 2 (S' := 0x2b5 :: packed :: 0 :: laneMask :: upper :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 150) (by omega) fun _ h150 => ?_
  refine h150.swap hc (pc := 0x5130) 3 (S' := upper :: packed :: 0 :: laneMask :: 0x2b5 :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 153) (by omega) fun _ h153 => ?_
  refine h153.pop hc (pc := 0x5131) (nextAt_trie (by decide +kernel))
    (by omega) (c + 155) (by omega) fun _ h155 => ?_
  refine h155.push hc (pc := 0x5132) [0x0f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0xf (c + 158) rfl (by omega) fun _ h158 => ?_
  refine h158.binLow hc (pc := 0x5134) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    lower rfl (c + 163) (by omega) fun _ h163 => ?_
  refine h163.swap hc (pc := 0x5135) 0 (S' := 0 :: lower :: laneMask :: 0x2b5 :: 0x2b5 :: 0x379e :: S) rfl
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
  refine h234.swap hc (pc := 0x5140) 1 (S' := 0 :: laneMask :: (U256.and laneMask lower) :: lower :: laneMask :: 0x2b5 :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 237) (by omega) fun _ h237 => ?_
  refine h237.bin hc (pc := 0x5141) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0 (by decide +kernel) (c + 240) (by omega) fun _ h240 => ?_
  refine h240.swap hc (pc := 0x5142) 2 (S' := laneMask :: (U256.and laneMask lower) :: lower :: 0 :: 0x2b5 :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 243) (by omega) fun _ h243 => ?_
  refine h243.dup hc (pc := 0x5143) 3 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 246) (by omega) fun _ h246 => ?_
  refine h246.swap hc (pc := 0x5144) 1 (S' := (U256.and laneMask lower) :: laneMask :: 0 :: lower :: 0 :: 0x2b5 :: 0x2b5 :: 0x379e :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 249) (by omega) fun _ h249 => ?_
  refine h249.bin hc (pc := 0x5145) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    (U256.and (U256.and laneMask lower) laneMask) rfl (c + 252) (by omega) fun _ h252 => ?_
  refine h252.bin hc (pc := 0x5146) (op := .lt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0 (U256.ltCheck_eq_zero_of_toNat_le (Nat.zero_le _)) (c + 255) (by omega) fun _ h255 => ?_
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

/-- A successful subscriber reply runs the same packed subtraction and
zero-minimum checks, reaching the next action with 559 caller gas spent
since subscriber resumption. -/
theorem subscriberChild_toNextAction {ctx : CallContext} {s resumed : Frame.State}
    {before after : World} {callee first second packed : U256} {S : List U256}
    {input output : Bytes} {available charge childGas : Nat}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (hc : ctx.code = code) (fork : ctx.block.fork ∈ Blanc.Chain.forks)
    (returned : resumeCaller ctx.block.rules
      (subscriberChild ctx before s callee
        (0x2b5 :: 0x4a73 :: second :: first :: 0x435d :: 0 :: 0 :: 0x2b5 :: 0x2b5 :: 0x379e :: S)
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
    (gas : let saved := (subscriberChild ctx before s callee
      (0x2b5 :: 0x4a73 :: second :: first :: 0x435d :: 0 :: 0 :: 0x2b5 :: 0x2b5 :: 0x379e :: S)
      input available charge).checkpoint
      559 ≤ saved.gasLeft + childGas)
    (room : S.length + 14 < 1024) :
    let saved := (subscriberChild ctx before s callee
      (0x2b5 :: 0x4a73 :: second :: first :: 0x435d :: 0 :: 0 :: 0x2b5 :: 0x2b5 :: 0x379e :: S)
      input available charge).checkpoint
    Reach ⟨0x3362, ctx, resumed⟩ fun r => r.pc = 0x379e ∧ r.context = ctx ∧
      Sh after r.state S saved.memory (saved.gasLeft + childGas) 559 := by
  dsimp only
  have opcodes := forks_opcodes _ fork
  have returnRoom :
      (second :: first :: 0x435d :: 0 :: 0 :: 0x2b5 :: 0x2b5 :: 0x379e :: S).length + 6 < 1024 := by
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
  exact packed_zeroMinima hc opcodes.1 opcodes.2 (checked.top_eq stackValue)
    upperOK lowerOK gas room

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
  exact packed_zeroMinima (S := (callRest v).drop 11) R.code opcodes.1 opcodes.2
    (checked.top_eq stackValue) upperOK lowerOK gas (by change 22 < 1024; decide)

end Blanc.Lift.UniswapV4.PositionManager.GasCallback
