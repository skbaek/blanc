import Blanc.Lift.UniswapV4.PoolManager.SwapBitmapWords
import Blanc.CL.TickMathRevert

/-!
# Slice 3 (`swap`): `TickMath.getSqrtPriceAtTick` on the bytes (`c164`)

`c164` (pc `0x4158`) is `getSqrtPriceAtTick(int24 tick)`: the absolute tick through `sar`/`xor`, the
domain check (revert `InvalidTick`), then one conditional `price = price * c >> 128` per bit of the
absolute tick, chained through the entries `c63`–`c80` (one per bit), the inversion for a positive
tick (`c81`) and the rounding shift (`c82`). Its run returns `getSqrtPriceAtTick` of
`Blanc.CL.TickMath` (`c164_spec`), through the statement-by-statement word transcription
`Blanc.CL.TickMath.getSqrtPriceAtTickW` and its theorem `getSqrtPriceAtTick_eq_word`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation
open Blanc.CL.TickMath (Word w fwdStepsW getSqrtPriceAtTickW)

/-- One bit of the forward ladder as the bytes compute it: `if (absTick & bit != 0)
price = price * c >> 128`. -/
def fwdStepU (A : U256) (p : U256) (bc : U256 × U256) : U256 :=
  if U256.and A bc.1 = 0 then p else (bc.2 * p) >>> (Bytes.toU256 [0x80]).toNat

/-- The ladder over a list of `(bit, constant)` words. -/
def fwdStepsU (A : U256) (bcs : List (U256 × U256)) (p : U256) : U256 :=
  bcs.foldl (fwdStepU A) p

/-- The `(bit, constant)` words of the ladder from bit `i` on. -/
def ladderPairs : List Nat → Nat → List (U256 × U256)
  | [], _ => []
  | c :: cs, i => (Nat.toU256 (2 ^ i), Nat.toU256 c) :: ladderPairs cs (i + 1)

theorem encode_toU256_of_lt {n : Nat} (h : n < 2 ^ 256) : encode (Nat.toU256 n) = w n := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_toNat, U256.toNat_toU256_of_lt h, Blanc.CL.TickMath.toNat_w_of_lt h]

theorem fwdStepsU_encode (A : U256) :
    ∀ (cs : List Nat) (i : Nat) (p : U256), i + cs.length ≤ 256 → (∀ c ∈ cs, c < 2 ^ 256) →
      encode (fwdStepsU A (ladderPairs cs i) p) = fwdStepsW (encode A) cs i (encode p)
  | [], _, _, _, _ => rfl
  | c :: cs, i, p, hl, hc => by
    have hi : i < 256 := by simp only [List.length_cons] at hl; omega
    have hc0 : c < 2 ^ 256 := hc c List.mem_cons_self
    change encode (fwdStepsU A (ladderPairs cs (i + 1)) (fwdStepU A p (Nat.toU256 (2 ^ i), Nat.toU256 c))) =
      fwdStepsW (encode A) cs (i + 1)
        (if encode A &&& w (2 ^ i) ≠ 0 then (encode p * w c) >>> 128 else encode p)
    rw [fwdStepsU_encode A cs (i + 1) _ (by simp only [List.length_cons] at hl; omega)
      (fun c' h' => hc c' (List.mem_cons_of_mem _ h'))]
    congr 1
    unfold fwdStepU
    have hb : 2 ^ i < 2 ^ 256 := Nat.pow_lt_pow_right (by omega) hi
    have hand : (U256.and A (Nat.toU256 (2 ^ i)) = 0) ↔ ¬ (encode A &&& w (2 ^ i) ≠ 0) := by
      rw [not_not, ← encode_eq_zero, encode_and, encode_toU256_of_lt hb]
    by_cases h : U256.and A (Nat.toU256 (2 ^ i)) = 0
    · rw [if_pos h, if_neg (hand.mp h)]
    · rw [if_neg h, if_pos (not_not.mp (mt hand.mpr h)), show (Bytes.toU256 [0x80]).toNat =
        (Nat.toU256 128).toNat by decide, encode_shiftRight, encode_mul,
        encode_toU256_of_lt hc0, show (encode (Nat.toU256 128)).toNat = 128 by decide, BitVec.mul_comm]

/-! ### One bit of the ladder on the bytes -/

/-- **One bit**: from `push(bit) dup2 and push(dest) jumpi`, the zero branch continues in the next
entry's tree and the other multiplies and jumps to it; both reach `nextT` with the price stepped. -/
theorem bitStep_cps {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {mem : Memory}
    {bitB dB cB pB : Bytes} {h1 : bitB.length ≤ 32} {h2 : dB.length ≤ 32} {h3 : cB.length ≤ 32}
    {h4 : ([0x80] : Bytes).length ≤ 32} {h5 : pB.length ≤ 32} {nextT : SFunc} {j : Nat}
    {A t p : U256} {rest : List U256} (bN cN : Nat)
    (hbit : bitB.toU256 = Nat.toU256 bN) (hcB : cB.toU256 = Nat.toU256 cN)
    (hj : cert.prog[j]? = some nextT)
    (hs : SFunc.RunSpine cert nd (.next (.push bitB h1) (.next (.plain (.dup 1))
      (.next (.plain .and) (.next (.push dB h2) (.branch nextT
        (.dest (.next (.plain (.swap 1)) (.next (.push cB h3) (.next (.plain .mul)
          (.next (.push [0x80] h4) (.next (.plain .shr) (.next (.plain (.swap 1))
            (.next (.push pB h5) (.jump j)))))))))))))) endN)
    (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = A :: t :: p :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine cert nx nextT endN → nx.start.context = ctx →
      nx.start.state.stack = A :: t :: fwdStepU A p (Nat.toU256 bN, Nat.toU256 cN) :: rest →
      nx.start.state.memory.ByteEq mem → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx h0 hs hc hst hm
    refine k nx hs hc ?_ hm
    rw [hst]
    unfold fwdStepU
    rw [← hbit, if_pos h0]
  · intro nx h0 hs hc hst hm
    step_cps_all
    apply cps_jump hs hc hst hm
    intro nx g hg hs hc hst hm
    rw [hj] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    refine k nx hs hc ?_ hm
    norm_stack hst
    rw [hst]
    unfold fwdStepU
    rw [← hbit, ← hcB, if_neg h0]

theorem toU256_mul_comm (x y : U256) : x * y = y * x := by
  change (x.toNat * y.toNat).toU256 = (y.toNat * x.toNat).toU256
  rw [Nat.mul_comm]

/-- The bit whose multiplying branch reorders the stack with `swap1 swap3` (`c79`). -/
theorem bitStepB_cps {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {mem : Memory}
    {bitB dB cB pB : Bytes} {h1 : bitB.length ≤ 32} {h2 : dB.length ≤ 32} {h3 : cB.length ≤ 32}
    {h4 : ([0x80] : Bytes).length ≤ 32} {h5 : pB.length ≤ 32} {nextT : SFunc} {j : Nat}
    {A t p : U256} {rest : List U256} (bN cN : Nat)
    (hbit : bitB.toU256 = Nat.toU256 bN) (hcB : cB.toU256 = Nat.toU256 cN)
    (hj : cert.prog[j]? = some nextT)
    (hs : SFunc.RunSpine cert nd (.next (.push bitB h1) (.next (.plain (.dup 1))
      (.next (.plain .and) (.next (.push dB h2) (.branch nextT
        (.dest (.next (.push cB h3) (.next (.plain (.swap 0)) (.next (.plain (.swap 2))
          (.next (.plain .mul) (.next (.push [0x80] h4) (.next (.plain .shr)
            (.next (.plain (.swap 1)) (.next (.push pB h5) (.jump j))))))))))))))) endN)
    (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = A :: t :: p :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine cert nx nextT endN → nx.start.context = ctx →
      nx.start.state.stack = A :: t :: fwdStepU A p (Nat.toU256 bN, Nat.toU256 cN) :: rest →
      nx.start.state.memory.ByteEq mem → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx h0 hs hc hst hm
    refine k nx hs hc ?_ hm
    rw [hst]
    unfold fwdStepU
    rw [← hbit, if_pos h0]
  · intro nx h0 hs hc hst hm
    step_cps_all
    apply cps_jump hs hc hst hm
    intro nx g hg hs hc hst hm
    rw [hj] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    refine k nx hs hc ?_ hm
    norm_stack hst
    rw [hst]
    unfold fwdStepU
    rw [← hbit, ← hcB, if_neg h0, toU256_mul_comm]

/-- The words `c164` computes from its argument `x`: the `int24` tick, the mask, the absolute
tick and the first price. -/
def c164T (x : U256) : U256 := U256.signextend (Bytes.toU256 [2]) x
def c164M (x : U256) : U256 := (c164T x).arithmeticShiftRight (Bytes.toU256 [255]).toNat
def c164A (x : U256) : U256 := U256.xor (c164M x + c164T x) (c164M x)
def c164p0 (x : U256) : U256 :=
  U256.xor (Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
    (Bytes.toU256 [1, 255, 252, 185, 51, 189, 111, 173, 55, 170, 45, 22, 45, 26, 89, 64, 1] *
      U256.and (c164A x) (Bytes.toU256 [1]))

/-- The words `c164` computes, read as `getSqrtPriceAtTickW` of the `int24` the input holds. -/
theorem c164_value (x : U256)
    (hA : U256.gtCheck (c164A x) (Bytes.toU256 [13, 137, 232]) = 0) {p19 p20 : U256}
    (e19 : p19 = fwdStepsU (c164A x) (ladderPairs Blanc.CL.TickMath.tickConsts.tail 1) (c164p0 x))
    (e20 : p20 = if U256.sltCheck (Bytes.toU256 []) (c164T x) = 0 then p19
      else Bytes.toU256 (List.replicate 32 255) / p19) :
    Blanc.CL.TickMath.getSqrtPriceAtTick ((x.toInt).bmod (2 ^ 24)) =
      some ((p20 + Bytes.toU256 [255, 255, 255, 255]) >>> (Bytes.toU256 [32]).toNat).toNat := by
  have eM : c164M x = (c164T x).arithmeticShiftRight (Bytes.toU256 [255]).toNat := rfl
  have eA : c164A x = U256.xor (c164M x + c164T x) (c164M x) := rfl
  have e0 : c164p0 x = U256.xor (Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0])
      (Bytes.toU256 [1, 255, 252, 185, 51, 189, 111, 173, 55, 170, 45, 22, 45, 26, 89, 64, 1] *
        U256.and (c164A x) (Bytes.toU256 [1])) := rfl
  have htT : (c164T x).toInt = (x.toInt).bmod (2 ^ 24) := toInt_sx2 x
  generalize c164T x = T at eM eA e20 htT
  generalize c164M x = M at eM eA
  generalize c164A x = A at eA e0 hA e19
  generalize c164p0 x = p0 at e0 e19
  have hAx := hA
  clear hA
  have hb := bmod24_bounds (x.toInt)
  generalize (x.toInt).bmod (2 ^ 24) = t at hb htT ⊢
  have hT : encode T = BitVec.ofInt 256 t := by
    rw [← htT, toInt_eq_encode, BitVec.ofInt_toInt]
  rw [← Blanc.CL.TickMath.getSqrtPriceAtTick_eq_word (by omega) (by omega)]
  unfold getSqrtPriceAtTickW
  dsimp only
  rw [Blanc.CL.TickMath.signExtend_tick (by omega) (by omega), ← hT]
  have hM : (encode T).sshiftRight 255 = encode M := by
    rw [eM, encode_sar, show (Bytes.toU256 [255]).toNat = 255 by decide]
  have hAe : encode M ^^^ (encode M + encode T) = encode A := by
    rw [eA, encode_xor, encode_add, BitVec.xor_comm]
  rw [hM, hAe]
  have hA' : ¬ (encode A).toNat > 887272 := by
    rw [encode_toNat]
    intro h
    apply absurd hAx
    unfold U256.gtCheck
    rw [if_pos (show Bytes.toU256 [13, 137, 232] < A by
      rw [U256.lt_iff_toNat_lt_toNat, show (Bytes.toU256 [13, 137, 232]).toNat = 887272 by decide]
      exact h)]
    decide
  rw [if_neg hA']
  have hp0 : encode p0 =
      w 1 <<< 128 ^^^ ((w 1 <<< 128 ^^^ w 0xfffcb933bd6fad37aa2d162d1a594001) * (encode A &&& w 1)) := by
    rw [e0, encode_xor, encode_mul, encode_and,
      show encode (Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]) = w 1 <<< 128 by decide,
      show encode (Bytes.toU256 [1, 255, 252, 185, 51, 189, 111, 173, 55, 170, 45, 22, 45, 26, 89, 64, 1]) =
        (w 1 <<< 128 ^^^ w 0xfffcb933bd6fad37aa2d162d1a594001) by decide,
      show encode (Bytes.toU256 [1]) = w 1 by decide]
  rw [← hp0, ← fwdStepsU_encode A _ 1 p0 (by decide) (by decide), ← e19]
  have hslt : (w 0).slt (encode T) = true ↔ U256.sltCheck (Bytes.toU256 []) T ≠ 0 := by
    rw [sltCheck_eq, BitVec.slt_iff_toInt_lt, ← toInt_eq_encode T, show (w 0).toInt = (Bytes.toU256 []).toInt by decide]
    by_cases h : (Bytes.toU256 []).toInt < T.toInt
    · rw [if_pos h]; exact ⟨fun _ => by decide, fun _ => h⟩
    · rw [if_neg h]; exact ⟨fun h' => absurd h' h, fun h' => absurd rfl h'⟩
  have hp20 : (if (w 0).slt (encode T) = true then ~~~(w 0) / encode p19 else encode p19) = encode p20 := by
    rw [e20]
    by_cases h : U256.sltCheck (Bytes.toU256 []) T = 0
    · rw [if_neg (fun h' => (hslt.mp h') h), if_pos h]
    · rw [if_pos (hslt.mpr h), if_neg h, encode_div,
        show encode (Bytes.toU256 (List.replicate 32 255)) = ~~~(w 0) by decide]
  rw [hp20]
  simp only [Option.map_some]
  congr 1
  rw [← encode_toNat, show (Bytes.toU256 [32]).toNat = (Nat.toU256 32).toNat by decide, encode_shiftRight,
    encode_add, show encode (Bytes.toU256 [255, 255, 255, 255]) = (w 1 <<< 32) - w 1 by decide,
    show (encode (Nat.toU256 32)).toNat = 32 by decide]

/-- **`getSqrtPriceAtTick` on the bytes**: `c164` with the tick word `x` on the stack returns the
price of `Blanc/CL`'s `TickMath.getSqrtPriceAtTick` at the `int24` the word holds, and reverts
where that function reverts (`|tick| > MAX_TICK`). Memory is unchanged and no `SSTORE` runs. -/
theorem c164_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {P : Frame.Run.Node → Prop}
    {ctx : CallContext} {x retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_4158_c164 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: retAddr :: rest) (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P
      (fun mid => ∃ r : U256,
        Blanc.CL.TickMath.getSqrtPriceAtTick ((x.toInt).bmod (2 ^ 24)) = some r.toNat ∧
        mid.start.state.stack = r :: rest ∧ mid.start.state.memory.ByteEq mem)
      nd endN := by
  dsimp only [t_4158_c164] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx hA hs hc hst hm
    dsimp only [t_416f_c164, t_4482_c164] at hs
    iterate 11 step_cps
    norm_stack hst
    refine bitStep_cps (2 ^ 1) 0xfff97272373d413259a46990580e213a (by decide) (by decide)
      (show cert.prog[63]? = some t_41a9_c63 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 2 (`c63`)
    dsimp only [t_41a9_c63, t_4466_c63] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    refine bitStep_cps (2 ^ 2) 0xfff2e50f5f656932ef12357cf3c7fdcc (by decide) (by decide)
      (show cert.prog[64]? = some t_41b2_c64 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 3 (`c64`)
    dsimp only [t_41b2_c64, t_444a_c64] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    refine bitStep_cps (2 ^ 3) 0xffe5caca7e10e4e61c3624eaa0941cd0 (by decide) (by decide)
      (show cert.prog[65]? = some t_41bb_c65 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 4 (`c65`)
    dsimp only [t_41bb_c65, t_442e_c65] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    refine bitStep_cps (2 ^ 4) 0xffcb9843d60f6159c9db58835c926644 (by decide) (by decide)
      (show cert.prog[66]? = some t_41c4_c66 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 5 (`c66`)
    dsimp only [t_41c4_c66, t_4412_c66] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    refine bitStep_cps (2 ^ 5) 0xff973b41fa98c081472e6896dfb254c0 (by decide) (by decide)
      (show cert.prog[67]? = some t_41cd_c67 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 6 (`c67`)
    dsimp only [t_41cd_c67, t_43f6_c67] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    refine bitStep_cps (2 ^ 6) 0xff2ea16466c96a3843ec78b326b52861 (by decide) (by decide)
      (show cert.prog[68]? = some t_41d6_c68 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 7 (`c68`)
    dsimp only [t_41d6_c68, t_43da_c68] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    refine bitStep_cps (2 ^ 7) 0xfe5dee046a99a2a811c461f1969c3053 (by decide) (by decide)
      (show cert.prog[69]? = some t_41df_c69 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 8 (`c69`)
    dsimp only [t_41df_c69, t_43be_c69] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    refine bitStep_cps (2 ^ 8) 0xfcbe86c7900a88aedcffc83b479aa3a4 (by decide) (by decide)
      (show cert.prog[70]? = some t_41e9_c70 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 9 (`c70`)
    dsimp only [t_41e9_c70, t_43a2_c70] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    refine bitStep_cps (2 ^ 9) 0xf987a7253ac413176f2b074cf7815e54 (by decide) (by decide)
      (show cert.prog[71]? = some t_41f3_c71 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 10 (`c71`)
    dsimp only [t_41f3_c71, t_4386_c71] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    refine bitStep_cps (2 ^ 10) 0xf3392b0822b70005940c7a398e4b70f3 (by decide) (by decide)
      (show cert.prog[72]? = some t_41fd_c72 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 11 (`c72`)
    dsimp only [t_41fd_c72, t_436a_c72] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    refine bitStep_cps (2 ^ 11) 0xe7159475a2c29b7443b29c7fa6e889d9 (by decide) (by decide)
      (show cert.prog[73]? = some t_4207_c73 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 12 (`c73`)
    dsimp only [t_4207_c73, t_434e_c73] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    refine bitStep_cps (2 ^ 12) 0xd097f3bdfd2022b8845ad8f792aa5825 (by decide) (by decide)
      (show cert.prog[74]? = some t_4211_c74 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 13 (`c74`)
    dsimp only [t_4211_c74, t_4332_c74] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    refine bitStep_cps (2 ^ 13) 0xa9f746462d870fdf8a65dc1f90e061e5 (by decide) (by decide)
      (show cert.prog[75]? = some t_421b_c75 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 14 (`c75`)
    dsimp only [t_421b_c75, t_4316_c75] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    refine bitStep_cps (2 ^ 14) 0x70d869a156d2a1b890bb3df62baf32f7 (by decide) (by decide)
      (show cert.prog[76]? = some t_4225_c76 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 15 (`c76`)
    dsimp only [t_4225_c76, t_42fa_c76] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    refine bitStep_cps (2 ^ 15) 0x31be135f97d08fd981231505542fcfa6 (by decide) (by decide)
      (show cert.prog[77]? = some t_422f_c77 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 16 (`c77`)
    dsimp only [t_422f_c77, t_42de_c77] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    refine bitStep_cps (2 ^ 16) 0x9aa508b5b7a84e1c677de54f3e99bc9 (by decide) (by decide)
      (show cert.prog[78]? = some t_423a_c78 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 17 (`c78`)
    dsimp only [t_423a_c78, t_42c3_c78] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    refine bitStep_cps (2 ^ 17) 0x5d6af8dedb81196699c329225ee604 (by decide) (by decide)
      (show cert.prog[79]? = some t_4245_c79 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 18 (`c79`)
    dsimp only [t_4245_c79, t_42a8_c79] at hs
    apply cps_dest hs hc hst hm; intro nx hs hc hst hm
    refine bitStepB_cps (2 ^ 18) 0x2216e584f5fa1ea926041bedfe98 (by decide) (by decide)
      (show cert.prog[80]? = some t_4250_c80 from rfl) hs hc hst hm fun nx hs hc hst hm => ?_
    -- bit 19 (`c80`), then the inversion (`c81`) and the rounding shift (`c82`)
    have h19 : Bytes.toU256 [0x08, 0x00, 0x00] = Nat.toU256 (2 ^ 19) := by decide
    have hc19 : Bytes.toU256 [0x04, 0x8a, 0x17, 0x03, 0x91, 0xf7, 0xdc, 0x42, 0x44, 0x4e, 0x8f, 0xa2] =
      Nat.toU256 0x48a170391f7dc42444e8fa2 := by decide
    dsimp only [t_4250_c80, t_428f_c80] at hs
    step_cps_all
    have tail2 : ∀ (nx : Frame.Run.Node) (p20 : U256), SFunc.RunSpine cert nx t_4261_c82 endN →
        nx.start.context = ctx →
        nx.start.state.stack = p20 :: Bytes.toU256 [255, 255, 255, 255] :: retAddr :: rest →
        nx.start.state.memory.ByteEq mem →
        Blanc.CL.TickMath.getSqrtPriceAtTick ((x.toInt).bmod (2 ^ 24)) =
          some ((p20 + Bytes.toU256 [255, 255, 255, 255]) >>> (Bytes.toU256 [32]).toNat).toNat →
        SpineSeg P (fun mid => ∃ r : U256,
          Blanc.CL.TickMath.getSqrtPriceAtTick ((x.toInt).bmod (2 ^ 24)) = some r.toNat ∧
          mid.start.state.stack = r :: rest ∧ mid.start.state.memory.ByteEq mem) nx endN := by
      intro nx p20 hs hc hst hm hv
      dsimp only [t_4261_c82] at hs
      step_cps_all
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      norm_stack hst'
      exact ⟨_, hv, hst', hm'⟩
    have tail1 : ∀ (nx : Frame.Run.Node) (p19 : U256), SFunc.RunSpine cert nx t_425a_c81 endN →
        nx.start.context = ctx →
        nx.start.state.stack = c164T x :: p19 :: Bytes.toU256 [255, 255, 255, 255] :: retAddr :: rest →
        nx.start.state.memory.ByteEq mem →
        p19 = fwdStepsU (c164A x) (ladderPairs Blanc.CL.TickMath.tickConsts.tail 1) (c164p0 x) →
        SpineSeg P (fun mid => ∃ r : U256,
          Blanc.CL.TickMath.getSqrtPriceAtTick ((x.toInt).bmod (2 ^ 24)) = some r.toNat ∧
          mid.start.state.stack = r :: rest ∧ mid.start.state.memory.ByteEq mem) nx endN := by
      intro nx p19 hs hc hst hm e19
      dsimp only [t_425a_c81, t_4268_c81] at hs
      step_cps_all
      apply cps_branch hs hc hst hm
      · intro nx hz hs hc hst hm
        exact tail2 nx _ hs hc hst hm (c164_value x hA e19 (by rw [if_pos hz]))
      · intro nx hz hs hc hst hm
        step_cps_all
        apply cps_jump hs hc hst hm
        intro nx g hg hs hc hst hm
        rw [show cert.prog[82]? = some t_4261_c82 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact tail2 nx _ hs hc hst hm (c164_value x hA e19 (by rw [if_neg hz]; rfl))
    apply cps_branch hs hc hst hm
    · intro nx h0 hs hc hst hm
      refine tail1 nx _ hs hc hst hm ?_
      have h0' : U256.and (c164A x) (Nat.toU256 (2 ^ 19)) = 0 := by
        rw [← h19]; exact (U256.and_comm _ _).trans h0
      refine (show ∀ q, fwdStepU (c164A x) q (Nat.toU256 (2 ^ 19), Nat.toU256 0x48a170391f7dc42444e8fa2) = q
        from fun q => by unfold fwdStepU; rw [if_pos h0']) _ |>.symm.trans ?_
      rfl
    · intro nx h0 hs hc hst hm
      step_cps_all
      apply cps_jump hs hc hst hm
      intro nx g hg hs hc hst hm
      rw [show cert.prog[81]? = some t_425a_c81 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      norm_stack hst
      refine tail1 nx _ hs hc hst hm ?_
      have h0' : U256.and (c164A x) (Nat.toU256 (2 ^ 19)) ≠ 0 := by
        rw [← h19]; exact fun h => h0 ((U256.and_comm _ _).trans h)
      refine (show ∀ q, fwdStepU (c164A x) q (Nat.toU256 (2 ^ 19), Nat.toU256 0x48a170391f7dc42444e8fa2) =
        (q * Bytes.toU256 [0x04, 0x8a, 0x17, 0x03, 0x91, 0xf7, 0xdc, 0x42, 0x44, 0x4e, 0x8f, 0xa2]) >>>
          (Bytes.toU256 [0x80]).toNat
        from fun q => by unfold fwdStepU; rw [if_neg h0', hc19, toU256_mul_comm]) _ |>.symm.trans ?_
      rfl
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

end Blanc.Lift.UniswapV4.PoolManager
