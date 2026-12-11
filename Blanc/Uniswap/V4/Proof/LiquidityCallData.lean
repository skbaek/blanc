import Blanc.Uniswap.V4.Proof.LiquidityCallRequest
import Blanc.Uniswap.V4.Proof.LiquidityCallBytes
import Blanc.Uniswap.V4.Proof.IntegrityPosmStep
import Blanc.Lift.StaticStepStorage

/-! # The liquidity call's data at the request level

Goal `blanc-uniswap-line-v1`, the `AsksOnce` clause of the addition and removal headlines. In a
frame of the position manager entered with a request `pay.before ++ a :: pay.after` whose payment
only settles and whose one other action `a` is an increase, a decrease or a mint, given as the
headline's parameters, every `modifyLiquidity` spawn on the frame's spine carries
(`request_liqCall`):

* for a decrease or an increase of token `t`, the call bytes `posmCall` of the position manager's
  storage at a node `y` of the frame where the position read at `0x2669` starts for `t`
  (`PosmKeyAt`), with the call's node on `y`'s spine;
* for a mint, `addCalldata` of the position named with the salt `T` the mint's token number takes
  from `nextTokenId` (`MintSlotAt`), which is also the call's word `8`.

The corollaries read the call as the headline's encoding: `request_removeCall` and
`request_increaseCall` against `Lp.position W0 t`, given that the four words the position read
loads are, at every such read node before the call, those of `W0` (`ReadsAsAt`); the mint's
(`request_mintCall`) against `(Addition.mint key lo hi owner).pos W0`, given that the call's salt
word is `nextPositionNumber W0`.

The loop is walked with one obligation for every round (`LiqC`). The settling rounds meet it by
their static bodies (`SendsSafe`); the liquidity action's round, which `round_low` identifies with
`a`, meets it by the walks with every byte of the call (`increaseWalkP`, `decreaseWalkP`,
`mintFrontAtOfN` then `mintCallP`), the parameters' words read through the request's slices.
-/

namespace Blanc.V4.Proof.LiquidityCallData

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager (cert cert_check t_0000_c0 t_4a0e_c265 t_4b63_c262 t_478a_c268)
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (BodySpec2 ActionSpecsAtH2 actionCode
  paramOff IncDecArgsH MintArgsH hookOff hookLen hookRel mask32 hookLen_lt)
open Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall (callBytes tickWord mask160 keyWords
  posmCall PosmKeyAt)
open Blanc.Lift.UniswapV4.PositionManager.HandlerFmp (keySlot)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMint (MintSlotAt signextend_two_twice)
open Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall (cdKey)
open Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall (selBytes)
open Blanc.Lift.UniswapV4.PositionManager.SubscribeWalk (word)
open Blanc.Lift.UniswapV4.PositionManager.CallbackActions (callbackData callbackCount callbackParams)
open Blanc.Lift.UniswapV4.PositionManager.ShellLoop (wuActions wuCount wuParams)
open Blanc.Lift.UniswapV4.PositionManager.HandlerKit (SendsSafe StaticPrefix)
open Blanc.Lift.UniswapV4.PositionManager.ActionBodies
  (body0b body0d body0e body11 body12 body13 body14 body15 body16)
open Blanc.Lift.UniswapV4.PoolManager (tickOf intW intW_tickOf tickOf_intW intW_toBytes)
open Blanc.V4.Proof.SlippageRequest (code_toNat)
open Blanc.V4.Proof.LiquidityCallRequest (NoMod noMod_of_head noMod_d8 round_low)

/-! ### The storage words the position read loads -/

/-- **The four storage words the position read at `0x2669` loads for token `t`**: the token's
record word (`positionInfo[t]`, slot `keccak(t, 9)`) and the three words of the pool key filed
under the record's pool id (`keySlot info + 0, 1, 2`). -/
def posmKeySlots (st : U256 → U256) (t : U256) : List U256 :=
  [keccakTwoWords t (Bytes.toU256 [9]), keySlot (st (keccakTwoWords t (Bytes.toU256 [9]))),
    keySlot (st (keccakTwoWords t (Bytes.toU256 [9]))) + Bytes.toU256 [1],
    keySlot (st (keccakTwoWords t (Bytes.toU256 [9]))) + Bytes.toU256 [2]]

/-- **The position read for token `t` before the call at `x` reads the words of `W0`**: at every
node `y` of `F` where the position read at `0x2669` starts for `t` (`PosmKeyAt`) and from which
the frame reaches `x`, the running account's storage holds, on the four words the read loads
(`posmKeySlots`), what the position manager's storage holds in `W0`. -/
def ReadsAsAt (F x : Frame.Run.Node) (t : U256) (W0 : World) : Prop :=
  ∀ y, PosmKeyAt F y t → x ∈ Frame.Run.spine y.run →
    ∀ k ∈ posmKeySlots (word F.start.context y.start.state.world) t,
      word F.start.context y.start.state.world k = Posm.word W0 k

/-- **The call bytes read storage only at the four words of the position read.** -/
theorem posmCall_congr {st st' : U256 → U256} {t l : U256} {d : Bytes}
    (h : ∀ k ∈ posmKeySlots st t, st k = st' k) : posmCall st t l d = posmCall st' t l d := by
  have h0 := h _ (List.mem_cons_self ..)
  have h1 := h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have h2 := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  have h3 := h _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_self ..))))
  unfold posmCall keyWords
  rw [← h0, ← h1, ← h2, ← h3]

/-! ### Words of the parameters -/

/-- A sum of offsets below `2^256` is the offset of the sum. -/
theorem toNat_add_of_lt {p k : U256} (h : p.toNat + k.toNat < 2 ^ 256) :
    (p + k).toNat = p.toNat + k.toNat := by
  rw [U256.toNat_add, Nat.lowBits_eq_of_lt h]

/-- **A piece `W` of the parameters, at byte `X.length` of the slice the call data holds at
`p`.** -/
theorem sliceD_split {cd P X W Y : Bytes} {p : U256} {q : Nat}
    (pre : P <+: cd.drop p.toNat) (split : P = X ++ W ++ Y) (hq : q = p.toNat + X.length) :
    cd.sliceD q W.length 0 = W := by
  obtain ⟨R, eq⟩ := pre
  have e : cd.drop q = W ++ (Y ++ R) := by
    rw [hq, ← List.drop_drop, ← eq, split, List.append_assoc, List.append_assoc, List.drop_left]
  unfold List.sliceD
  rw [e, List.takeD_eq_take 0 (by rw [List.length_append]; omega), List.take_left]

/-- **A word of the parameters at an offset `k` from the slice's start** `p`. -/
theorem word_at {cd P X W Y : Bytes} {p k : U256}
    (pre : P <+: cd.drop p.toNat) (short : cd.length < 2 ^ 32) (split : P = X ++ W ++ Y)
    (hW : W.length = 32) (hk : k.toNat = X.length) :
    Bytes.toU256 (cd.sliceD (p + k).toNat 32 0) = Bytes.toU256 W := by
  have le := pre.length_le
  rw [List.length_drop, split, List.length_append, List.length_append] at le
  rw [← hW, sliceD_split pre split (by rw [toNat_add_of_lt (by omega), hk])]

/-- A value below `2^b` is unchanged by the mask `2^b - 1`. -/
theorem and_low {n b : Nat} {m : U256} (hm : m.toNat = 2 ^ b - 1) (h : n < 2 ^ b)
    (hb : b ≤ 256) : U256.and (Nat.toU256 n) m = Nat.toU256 n := by
  have n256 : n < 2 ^ 256 := Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hb)
  apply U256.toNat_inj
  rw [U256.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod, U256.toNat_toU256_of_lt n256,
    Nat.mod_eq_of_lt h]

/-- **The hook data the decoder hands is the parameters' `bytes` field**: parameters `A`, then
the field's offset `n = |A| + 32`, then the hook data `d` ABI-encoded, read from the call data at
`p` with the field's word at `w = |A|`. -/
theorem hook_of_prefix {cd A d : Bytes} {p w : U256} {n : Nat}
    (pre : A ++ wordOf n ++ Lp.abiBytes d <+: cd.drop p.toNat) (short : cd.length < 2 ^ 32)
    (hn : n = A.length + 32) (hw : w.toNat = A.length) (hd : d.length < 2 ^ 32) :
    cd.sliceD (hookOff cd p w).toNat (hookLen cd p w).toNat 0 = d := by
  have le := pre.length_le
  simp only [List.length_append, List.length_drop, Lp.abiBytes, wordOf, U256.length_toBytes,
    List.length_replicate] at le
  have m32 : mask32.toNat = 2 ^ 32 - 1 := by decide
  have rel : hookRel cd p w = Nat.toU256 n := by
    unfold hookRel
    rw [word_at pre short rfl (U256.length_toBytes _) hw]
    unfold wordOf
    rw [U256.toU256_toBytes]
    exact and_low m32 (by omega) (by decide)
  have n256 : n < 2 ^ 256 := by omega
  have relN : (hookRel cd p w).toNat = n := by rw [rel, U256.toNat_toU256_of_lt n256]
  have len : hookLen cd p w = Nat.toU256 d.length := by
    unfold hookLen
    rw [word_at (W := wordOf d.length) pre short (X := A ++ wordOf n)
      (by unfold Lp.abiBytes; simp only [List.append_assoc]; rfl) (U256.length_toBytes _)
      (by rw [relN, List.length_append, wordOf, U256.length_toBytes, hn])]
    unfold wordOf
    rw [U256.toU256_toBytes]
    exact and_low m32 hd (by decide)
  have lenN : (hookLen cd p w).toNat = d.length := by
    rw [len, U256.toNat_toU256_of_lt (by omega)]
  have off : (hookOff cd p w).toNat = p.toNat + (A ++ wordOf n ++ wordOf d.length).length := by
    unfold hookOff
    have c32 : (Bytes.toU256 [32]).toNat = 32 := by decide
    rw [toNat_add_of_lt (by rw [c32, toNat_add_of_lt (by omega), relN]; omega), c32,
      toNat_add_of_lt (by omega), relN]
    simp only [List.length_append, wordOf, U256.length_toBytes]
    omega
  rw [lenN]
  exact sliceD_split pre (by unfold Lp.abiBytes; simp only [List.append_assoc]; rfl) off

/-- **The increase's and the decrease's arguments from the headline's parameters**: the token, the
liquidity word and the hook data. -/
theorem incDec_of_params {cd d : Bytes} {p t : U256} {l m0 m1 : Nat}
    (pre : wordOf t.toNat ++ wordOf l ++ wordOf m0 ++ wordOf m1 ++ wordOf 160 ++ Lp.abiBytes d <+:
      cd.drop p.toNat)
    (short : cd.length < 2 ^ 32) (hd : d.length < 2 ^ 32) :
    Bytes.toU256 (cd.sliceD p.toNat 32 0) = t ∧
      Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [32]).toNat 32 0) = Nat.toU256 l ∧
      cd.sliceD (hookOff cd p (Bytes.toU256 [128])).toNat
        (hookLen cd p (Bytes.toU256 [128])).toNat 0 = d := by
  have w0 : Bytes.toU256 (cd.sliceD p.toNat 32 0) = t := by
    rw [← U256.length_toBytes (Nat.toU256 t.toNat),
      sliceD_split pre (X := []) (by simp only [List.nil_append, List.append_assoc]; rfl) (q := p.toNat) rfl]
    rw [U256.toU256_toBytes, toU256_toNat]
  have w1 : Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [32]).toNat 32 0) = Nat.toU256 l := by
    rw [word_at pre short (X := wordOf t.toNat) (W := wordOf l)
      (by simp only [List.append_assoc]; rfl) (U256.length_toBytes _)
      (by rw [wordOf, U256.length_toBytes]; decide)]
    unfold wordOf
    rw [U256.toU256_toBytes]
  refine ⟨w0, w1, hook_of_prefix pre short rfl ?_ hd⟩
  simp only [List.length_append, wordOf, U256.length_toBytes]
  decide

/-- An `int24` word is unchanged by `SIGNEXTEND 2`. -/
theorem signextend_intW (x : TickIndex) :
    (Bytes.toU256 [2]).signextend (intW x.val) = intW x.val := by
  rw [show Bytes.toU256 [2] = 2 from by decide, ← intW_tickOf, tickOf_intW]

/-- The word an `intWord` lays. -/
theorem toU256_intWord (x : Int) : Bytes.toU256 (intWord x) = intW x := by
  rw [← intW_toBytes, U256.toU256_toBytes]

/-- The word a `wordOf` lays. -/
theorem toU256_wordOf (n : Nat) : Bytes.toU256 (wordOf n) = Nat.toU256 n :=
  U256.toU256_toBytes _

/-- **The mint's call is the headline's encoding of the minting**: from the headline's parameters
at `p`, the key words the decoder copies, the ticks of the record word `I` (whose bit fields are
those of the parameters' ticks), the liquidity word `L` the parameters name, any salt `T` and the
hook data the decoder hands make `addCalldata` of the position in the key and range named, owned
by the position manager, with salt `T`. -/
theorem mint_join {cd : Bytes} {p I L T : U256} {key : PoolKey} {lo hi : TickIndex}
    {owner : Address} {ask : AddAsk}
    (pre : mintParams key lo hi owner ask <+: cd.drop p.toNat) (short : cd.length < 2 ^ 32)
    (t8 : (I >>> (Bytes.toU256 [8]).toNat).toNat % 2 ^ 24 =
      (Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [160]).toNat 32 0)).toNat % 2 ^ 24)
    (t32 : (I >>> (Bytes.toU256 [32]).toNat).toNat % 2 ^ 24 =
      (Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [192]).toNat 32 0)).toNat % 2 ^ 24)
    (hL : L = Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [224]).toNat 32 0)) :
    callBytes (cdKey cd p) (tickWord I (Bytes.toU256 [8]).toNat)
        (tickWord I (Bytes.toU256 [32]).toNat) L T
        (cd.sliceD (hookOff cd p (Bytes.toU256 [1, 96])).toNat
          (hookLen cd p (Bytes.toU256 [1, 96])).toNat 0) =
      addCalldata ⟨key, Posm.addr, lo, hi, T⟩ ask := by
  have sp : ∀ {X W Y : Bytes}, mintParams key lo hi owner ask = X ++ W ++ Y →
      ∀ {k : U256}, W.length = 32 → k.toNat = X.length →
      Bytes.toU256 (cd.sliceD (p + k).toNat 32 0) = Bytes.toU256 W :=
    fun split _ hW hk => word_at pre short split hW hk
  have L32 : ∀ a : Address, (addrWord a).length = 32 := fun _ => U256.length_toBytes _
  have W32 : ∀ n : Nat, (wordOf n).length = 32 := fun _ => U256.length_toBytes _
  have I32 : ∀ x : Int, (intWord x).length = 32 := fun _ => U256.length_toBytes _
  have k0 : Bytes.toU256 (cd.sliceD p.toNat 32 0) = key.currency0.toU256 := by
    rw [← L32 key.currency0, sliceD_split pre (X := [])
      (by unfold mintParams PoolKey.idPre; simp only [List.nil_append, List.append_assoc]; rfl) (q := p.toNat) rfl,
      toU256_addrWord]
  have k1 : Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [32]).toNat 32 0) = key.currency1.toU256 := by
    rw [sp (X := addrWord key.currency0) (W := addrWord key.currency1)
      (by unfold mintParams PoolKey.idPre; simp only [List.append_assoc]; rfl) (L32 _)
      (by rw [L32]; decide), toU256_addrWord]
  have k2 : Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [64]).toNat 32 0) = Nat.toU256 key.fee := by
    rw [sp (X := addrWord key.currency0 ++ addrWord key.currency1) (W := wordOf key.fee)
      (by unfold mintParams PoolKey.idPre; simp only [List.append_assoc]; rfl) (W32 _)
      (by rw [List.length_append, L32, L32]; decide), toU256_wordOf]
  have k3 : Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [96]).toNat 32 0) =
      intW key.tickSpacing.val := by
    rw [sp (X := addrWord key.currency0 ++ addrWord key.currency1 ++ wordOf key.fee)
      (W := intWord key.tickSpacing)
      (by unfold mintParams PoolKey.idPre; simp only [List.append_assoc]; rfl) (I32 _)
      (by rw [List.length_append, List.length_append, L32, L32, W32]; decide), toU256_intWord]
  have k4 : Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [128]).toNat 32 0) = key.hooks.toU256 := by
    rw [sp (X := addrWord key.currency0 ++ addrWord key.currency1 ++ wordOf key.fee ++
        intWord key.tickSpacing) (W := addrWord key.hooks)
      (by unfold mintParams PoolKey.idPre; simp only [List.append_assoc]; rfl) (L32 _)
      (by rw [List.length_append, List.length_append, List.length_append, L32, L32, W32, I32];
          decide), toU256_addrWord]
  have w5 : Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [160]).toNat 32 0) = intW lo.val := by
    rw [sp (X := key.idPre) (W := intWord lo)
      (by unfold mintParams; simp only [List.append_assoc]; rfl) (I32 _)
      (by unfold PoolKey.idPre; rw [List.length_append, List.length_append, List.length_append,
        List.length_append, L32, L32, W32, I32, L32]; decide), toU256_intWord]
  have w6 : Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [192]).toNat 32 0) = intW hi.val := by
    rw [sp (X := key.idPre ++ intWord lo) (W := intWord hi)
      (by unfold mintParams; simp only [List.append_assoc]; rfl) (I32 _)
      (by unfold PoolKey.idPre; rw [List.length_append, List.length_append, List.length_append,
        List.length_append, List.length_append, L32, L32, W32, I32, L32, I32]; decide),
      toU256_intWord]
  have w7 : Bytes.toU256 (cd.sliceD (p + Bytes.toU256 [224]).toNat 32 0) =
      Nat.toU256 ask.liquidity.val := by
    rw [sp (X := key.idPre ++ intWord lo ++ intWord hi) (W := wordOf ask.liquidity.val)
      (by unfold mintParams; simp only [List.append_assoc]; rfl) (W32 _)
      (by unfold PoolKey.idPre; rw [List.length_append, List.length_append, List.length_append,
        List.length_append, List.length_append, List.length_append, L32, L32, W32, I32, L32, I32,
        I32]; decide),
      toU256_wordOf]
  have hook : cd.sliceD (hookOff cd p (Bytes.toU256 [1, 96])).toNat
      (hookLen cd p (Bytes.toU256 [1, 96])).toNat 0 = ask.hookData := by
    refine hook_of_prefix (A := key.idPre ++ intWord lo ++ intWord hi ++ wordOf ask.liquidity.val ++
      wordOf ask.max0.val ++ wordOf ask.max1.val ++ addrWord owner) pre short ?_ ?_ ask.hookDataFits
    · unfold PoolKey.idPre
      simp only [List.length_append, L32, W32, I32]
    · unfold PoolKey.idPre
      simp only [List.length_append, L32, W32, I32]
      decide
  have m : mask160 = addrMask := by decide +kernel
  have f24 : U256.and (Nat.toU256 key.fee) (Bytes.toU256 [255, 255, 255]) = Nat.toU256 key.fee :=
    and_low (b := 24) (by decide) key.fee.isLt (by decide)
  have tick8 : tickWord I (Bytes.toU256 [8]).toNat = intW lo.val := by
    unfold tickWord
    rw [signextend_two_twice (t8.trans (by rw [w5])), signextend_intW]
  have tick32 : tickWord I (Bytes.toU256 [32]).toNat = intW hi.val := by
    unfold tickWord
    rw [signextend_two_twice (t32.trans (by rw [w6])), signextend_intW]
  have hsel : (wordOf selModifyLiquidity).drop 28 = selBytes := by decide +kernel
  have off : Bytes.toU256 [1, 64] = Nat.toU256 0x140 := by decide +kernel
  unfold cdKey callBytes addCalldata
  rw [k0, k1, k2, k3, k4, m, and_mask160_addr, and_mask160_addr, and_mask160_addr, f24,
    signextend_intW, tick8, tick32, hL, w7, hook, hsel, off]
  unfold PoolKey.idPre Lp.abiBytes intWord addrWord wordOf
  rw [toU256_toNat]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.flatten_cons,
    List.flatten_nil, List.append_nil, List.append_assoc]
  rfl

/-! ### The obligation -/

/-- **What a `modifyLiquidity` call with data `cd` at node `x` of `F` carries for the action `a`**,
by the action's form: for a decrease or an increase of `t`, the call bytes of the running
account's storage at a read node `y` for `t` from which `F` reaches `x`; for a mint, the
headline's encoding of the position named with the salt `T` the mint takes from `nextTokenId`. -/
def LiqCall (F : Frame.Run.Node) (a : PosmAction) (x : Frame.Run.Node) (cd : Bytes) : Prop :=
  (∀ t (ask : RemoveAsk), a = ⟨0x01, decreaseParamsFor t ask⟩ →
    ∃ y, PosmKeyAt F y t ∧ StaticPrefix y x ∧
      cd = posmCall (word F.start.context y.start.state.world) t
        (Bytes.toU256 [] - Nat.toU256 ask.liquidity.val) ask.hookData) ∧
  (∀ t (ask : AddAsk), a = ⟨0x00, increaseParams t ask⟩ →
    ∃ y, PosmKeyAt F y t ∧ StaticPrefix y x ∧
      cd = posmCall (word F.start.context y.start.state.world) t
        (Nat.toU256 ask.liquidity.val) ask.hookData) ∧
  (∀ key lo hi owner (ask : AddAsk), a = ⟨0x02, mintParams key lo hi owner ask⟩ →
    ∃ g T, MintSlotAt F g T ∧ calldataWord cd 8 = T.toNat ∧
      cd = addCalldata ⟨key, Posm.addr, lo, hi, T⟩ ask)

/-- **The obligation at a spawn**: if it carries `modifyLiquidity`, its data is `LiqCall`. -/
def LiqC (F : Frame.Run.Node) (a : PosmAction) (x : Frame.Run.Node) (s : Spawn) : Prop :=
  calldataSelector s.child.message.context.calldata = selModifyLiquidity →
    LiqCall F a x s.child.message.context.calldata

theorem liqC_of_noMod {F x : Frame.Run.Node} {a : PosmAction} {s : Spawn} (h : NoMod x s) :
    LiqC F a x s := fun sel => (h sel).elim

theorem liqC_sendsSafe {F : Frame.Run.Node} {a : PosmAction} : SendsSafe (LiqC F a) :=
  fun _ _ _ h5a _ _ => liqC_of_noMod (noMod_of_head h5a)

/-- **What the loop must know of round `r`**: its code and parameters are those of the request's
action `r`. -/
def RoundP (cd : Bytes) (acts : List PosmAction) (r : Nat) (c p : U256) : Prop :=
  ∃ act, acts[r]? = some act ∧ c = Nat.toU256 act.code.toNat ∧ act.params <+: cd.drop p.toNat

/-! ### The liquidity handlers at the obligation -/

section

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {a : PosmAction} {p : U256}

/-- **The increase at the obligation**, its parameters those of `a` (code `0x00`). -/
theorem increaseSpecL (rules : F.start.context.block.rules.stateGas = none)
    (short : F.start.context.calldata.length < 2 ^ 32) (c : a.code.toNat = 0x00)
    (pre : a.params <+: F.start.context.calldata.drop p.toNat) :
    BodySpec2 F S (LiqC F a) (LiqC F a) t_4b63_c262 6
      (IncDecArgsH F.start.context.calldata p) := by
  intro nd ek M args ret rest _ hargs fmp hs hc hst hm k
  rw [hargs] at hst
  refine Blanc.Lift.UniswapV4.PositionManager.HandlerSlippageWalks.increaseWalkP rules ?_
    (fun x s sp h => liqC_of_noMod (noMod_d8 x s sp h)) fmp (hookLen_lt _ _ _) hs hc hst hm rfl
    fun mid M' same hc hst hm f _ => k mid M' same hc hst hm f
  intro _ x s _ _ _ _ _ _ _ _ _ hy _ _ _
  refine ⟨fun t ask e => ?_, fun t ask e => ?_, fun key lo hi owner ask e => ?_⟩
  · rw [e] at c; exact absurd c (by simp only [UInt8.toNat_ofNat]; decide)
  · subst e
    obtain ⟨w0, w1, hk⟩ := incDec_of_params pre short ask.hookDataFits
    obtain ⟨y, ky, mem, eq⟩ := hy
    rw [w0] at ky
    exact ⟨y, ky, mem, by rw [eq, w0, w1, hk]⟩
  · rw [e] at c; exact absurd c (by simp only [UInt8.toNat_ofNat]; decide)

/-- **The decrease at the obligation**, its parameters those of `a` (code `0x01`). -/
theorem decreaseSpecL (rules : F.start.context.block.rules.stateGas = none)
    (short : F.start.context.calldata.length < 2 ^ 32) (c : a.code.toNat = 0x01)
    (pre : a.params <+: F.start.context.calldata.drop p.toNat) :
    BodySpec2 F S (LiqC F a) (LiqC F a) t_4a0e_c265 6
      (IncDecArgsH F.start.context.calldata p) := by
  intro nd ek M args ret rest _ hargs fmp hs hc hst hm k
  rw [hargs] at hst
  refine Blanc.Lift.UniswapV4.PositionManager.HandlerSlippageWalks.decreaseWalkP rules ?_
    (fun x s sp h => liqC_of_noMod (noMod_d8 x s sp h)) fmp (hookLen_lt _ _ _) hs hc hst hm rfl
    fun mid M' same hc hst hm f _ => k mid M' same hc hst hm f
  intro _ x s _ _ _ _ _ _ _ _ _ hy _ _ _
  refine ⟨fun t ask e => ?_, fun t ask e => ?_, fun key lo hi owner ask e => ?_⟩
  · subst e
    obtain ⟨w0, w1, hk⟩ := incDec_of_params pre short ask.hookDataFits
    obtain ⟨y, ky, mem, eq⟩ := hy
    rw [w0] at ky
    exact ⟨y, ky, mem, by rw [eq, w0, w1, hk]⟩
  · rw [e] at c; exact absurd c (by simp only [UInt8.toNat_ofNat]; decide)
  · rw [e] at c; exact absurd c (by simp only [UInt8.toNat_ofNat]; decide)

/-- **The mint at the obligation**, its parameters those of `a` (code `0x02`). -/
theorem mintSpecL (rules : F.start.context.block.rules.stateGas = none)
    (short : F.start.context.calldata.length < 2 ^ 32) (c : a.code.toNat = 0x02)
    (pre : a.params <+: F.start.context.calldata.drop p.toNat) (hS : ∀ x, S x) :
    BodySpec2 F S (LiqC F a) (LiqC F a) t_478a_c268 9
      (MintArgsH F.start.context.calldata p) := by
  intro nd ek M args ret rest _ ⟨_, hargs⟩ fmp hs hc hst hm k
  rw [hargs] at hst
  refine Blanc.Lift.UniswapV4.PositionManager.HandlerMint.mintFrontAtOfN (fun x _ => hS x)
    hs hc hst hm rfl fmp ?_
  intro nx g T L I M' W' _ _ hs hc hst hm hw f low t8 t32 _ hL slot
  refine Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall.mintCallP rules ?_
    (hookLen_lt _ _ _) low f hs hc hst hm hw fun mid M' same hc hst hm f => k mid M' same hc hst hm f
  intro x s _ _ _ _ _ _ _ w8 _ _ full _ _ _
  refine ⟨fun t ask e => ?_, fun t ask e => ?_, fun key lo hi owner ask e => ?_⟩
  · rw [e] at c; exact absurd c (by simp only [UInt8.toNat_ofNat]; decide)
  · rw [e] at c; exact absurd c (by simp only [UInt8.toNat_ofNat]; decide)
  · subst e
    exact ⟨g, T, slot, w8, by rw [full]; exact mint_join pre short t8 t32 hL⟩

end

/-! ### The rounds -/

/-- **Every round's walk at the obligation**: the settling rounds by their static bodies, the
liquidity action's round (`round_low`) by the walks with every byte of the call. -/
theorem liqSpecs {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} (frame : PosmFrame F)
    {pay : Payment} (settles : pay.Settles) {a : PosmAction} (low : a.code.toNat ≤ 0x02)
    (mintS : a.code.toNat = 0x02 → ∀ x, S x) (short : F.start.context.calldata.length < 2 ^ 32)
    (r : Nat) :
    ActionSpecsAtH2 F S (LiqC F a) (LiqC F a)
      (RoundP F.start.context.calldata (pay.before ++ a :: pay.after) r) :=
  have rules := frame.noStateGas
  have liq : ∀ {k : Nat} {p : U256}, k ≤ 0x05 → k < 256 →
      RoundP F.start.context.calldata (pay.before ++ a :: pay.after) r (Nat.toU256 k) p →
      a.code.toNat = k ∧ a.params <+: F.start.context.calldata.drop p.toNat :=
    fun {k p} hk k256 ⟨act, get, code, pre⟩ => by
      have c := code_toNat k256 code
      obtain ⟨-, rfl⟩ := round_low settles get (by omega)
      exact ⟨c, pre⟩
  have safe : ∀ {body : Blanc.Lift.SFunc} {n : Nat} {P : List U256 → Prop},
      Blanc.Lift.UniswapV4.PositionManager.HandlerEntry.BodySpec F S (LiqC F a)
        body n P → BodySpec2 F S (LiqC F a) (LiqC F a) body n P :=
    fun h => h
  { increase := fun _ h => by
      obtain ⟨c, pre⟩ := liq (k := 0x00) (by decide) (by decide) h
      exact increaseSpecL rules short c pre
    decrease := fun _ h => by
      obtain ⟨c, pre⟩ := liq (k := 0x01) (by decide) (by decide) h
      exact decreaseSpecL rules short c pre
    mint := fun _ h => by
      obtain ⟨c, pre⟩ := liq (k := 0x02) (by decide) (by decide) h
      exact mintSpecL rules short c pre (mintS c)
    burn := fun _ h => absurd (liq (k := 0x03) (by decide) (by decide) h).1 (by omega)
    increaseDeltas := fun _ h => absurd (liq (k := 0x04) (by decide) (by decide) h).1 (by omega)
    mintDeltas := fun _ h => absurd (liq (k := 0x05) (by decide) (by decide) h).1 (by omega)
    settle := fun _ _ _ => safe ((body0b rules liqC_sendsSafe).mono fun _ _ => trivial)
    settlePair := fun _ _ _ => safe ((body0d rules liqC_sendsSafe).mono fun _ _ => trivial)
    take := fun _ _ _ => safe ((body0e rules liqC_sendsSafe).mono fun _ _ => trivial)
    takePair := fun _ _ _ => safe ((body11 rules liqC_sendsSafe).mono fun _ _ => trivial)
    closeCurrency := fun _ _ _ => safe ((body12 rules liqC_sendsSafe).mono fun _ _ => trivial)
    clearOrTake := fun _ _ _ => safe ((body13 rules liqC_sendsSafe).mono fun _ _ => trivial)
    sweep := fun _ _ _ => safe ((body14 rules liqC_sendsSafe).mono fun _ _ => trivial)
    wrap := fun _ _ _ => safe ((body15 rules liqC_sendsSafe).mono fun _ _ => trivial)
    unwrap := fun _ _ _ => safe ((body16 rules liqC_sendsSafe).mono fun _ _ => trivial) }

/-! ### The frames -/

theorem withoutUnlock_liq {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} (frame : PosmFrame F)
    (sized : FrameSized F) {pay : Payment} (settles : pay.Settles) {a : PosmAction}
    (low : a.code.toNat ≤ 0x02) (mintS : a.code.toNat = 0x02 → ∀ x, S x)
    (e : F.start.context.calldata = actionsRequest .withoutUnlock (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ∀ x ∈ Frame.Run.spine F.run, (IsSStoreNode x → S x) ∧ ∀ s, nodeSpawn x = some s → LiqC F a x s := by
  have sel : entrySelector F = 0x4afe393c := by
    unfold entrySelector
    rw [e, actionsRequest,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0x4afe393c : Nat).toU256 =
    Blanc.Lift.UniswapV4.PositionManager.ShellLock.Shell.selector .withoutUnlock by
      decide +kernel] at word
  have four := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x4a, 0xfe, 0x39, 0x3c]) rfl (by decide) (sel.trans (by decide +kernel))
  have ok : ∀ j : U256, j.toNat < (wuCount F.start.context.calldata).toNat →
      RoundP F.start.context.calldata (pay.before ++ a :: pay.after) j.toNat
        (actionCode F.start.context.calldata (wuActions F.start.context.calldata) j)
        (paramOff F.start.context.calldata (wuParams F.start.context.calldata) j) := by
    intro j lt
    rw [e] at lt ⊢
    obtain ⟨hj, code, pre⟩ := withoutUnlock_slices _ (by rw [← e]; exact short) j lt
    exact ⟨_, List.getElem?_eq_getElem hj, code, pre⟩
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  exact Blanc.Lift.UniswapV4.PositionManager.ShellLoop.withoutUnlockFrameAtI
    (Cs := fun _ => LiqC F a) (liqSpecs frame settles low mintS short) ok word four sized.1 spine rfl
    frame.entered.stack memory rfl List.suffix_rfl

theorem callback_liq {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} (frame : PosmFrame F)
    (sized : FrameSized F) {pay : Payment} (settles : pay.Settles) {a : PosmAction}
    (low : a.code.toNat ≤ 0x02) (mintS : a.code.toNat = 0x02 → ∀ x, S x)
    (e : F.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ∀ x ∈ Frame.Run.spine F.run, (IsSStoreNode x → S x) ∧ ∀ s, nodeSpawn x = some s → LiqC F a x s := by
  have sel : entrySelector F = 0x91dd7346 := by
    unfold entrySelector
    rw [e, callbackRequest, List.append_assoc,
      calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
    decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector sel (by decide)
  rw [show (0x91dd7346 : Nat).toU256 = Bytes.toU256 [0x91, 0xdd, 0x73, 0x46] by
    decide +kernel] at word
  have four := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0x91, 0xdd, 0x73, 0x46]) rfl (by decide) (sel.trans (by decide +kernel))
  have ok : ∀ j : U256, j.toNat < (callbackCount F.start.context.calldata).toNat →
      RoundP F.start.context.calldata (pay.before ++ a :: pay.after) j.toNat
        (actionCode F.start.context.calldata (callbackData F.start.context.calldata + Bytes.toU256 [96]) j)
        (paramOff F.start.context.calldata (callbackParams F.start.context.calldata) j) := by
    intro j lt
    rw [e] at lt ⊢
    obtain ⟨hj, code, pre⟩ := callback_slices _ (by rw [← e]; exact short) j lt
    exact ⟨_, List.getElem?_eq_getElem hj, code, pre⟩
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  exact Blanc.Lift.UniswapV4.PositionManager.CallbackActions.callbackFrameOkAtI
    (Cs := fun _ => LiqC F a) (liqSpecs frame settles low mintS short) ok word four sized.1 spine rfl
    frame.entered.stack memory rfl List.suffix_rfl

/-! ### The request -/

/-- **The liquidity call's data at the request level, with the static stretch from the read**:
as `request_liqCall`, the read node `y` reaching the call's node `x` with only static calls between
(`StaticPrefix y x`). In a frame of the position manager
entered with a request `pay.before ++ a :: pay.after` (`modifyLiquidities`,
`modifyLiquiditiesWithoutUnlock` or `unlockCallback`) whose payment only settles and whose action
`a` is an increase, a decrease or a mint (code at most `0x02`), every `modifyLiquidity` spawn on
the frame's spine at node `x` carries, by the action's form as the headline's parameters:

1. for a decrease of `t` by `ask`, the call bytes of the running account's storage at a node `y`
   where the position read at `0x2669` starts for `t` and from which the frame reaches `x`, with
   the negated amount and the hook data asked;
2. for an increase of `t` by `ask`, the same with the figure asked;
3. for a minting, the headline's encoding of the position in the key and range named, owned by
   the position manager, with the salt `T` the mint takes from `nextTokenId` (`MintSlotAt`), which
   is the call's word `8`.

`short` bounds the frame's own call data. Entered with `modifyLiquidities` the frame makes no such
call (`modify_spawn_head`). -/
theorem request_liqCallS {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    (entry : Headline.Entry) {pay : Payment} (settles : pay.Settles) {a : PosmAction}
    (low : a.code.toNat ≤ 0x02)
    (data : F.start.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      (∀ t (ask : RemoveAsk), a = ⟨0x01, decreaseParamsFor t ask⟩ →
        ∃ y, PosmKeyAt F y t ∧ StaticPrefix y x ∧
          s.child.message.context.calldata = posmCall (word F.start.context y.start.state.world) t
            (Bytes.toU256 [] - Nat.toU256 ask.liquidity.val) ask.hookData) ∧
      (∀ t (ask : AddAsk), a = ⟨0x00, increaseParams t ask⟩ →
        ∃ y, PosmKeyAt F y t ∧ StaticPrefix y x ∧
          s.child.message.context.calldata = posmCall (word F.start.context y.start.state.world) t
            (Nat.toU256 ask.liquidity.val) ask.hookData) ∧
      (∀ key lo hi owner (ask : AddAsk), a = ⟨0x02, mintParams key lo hi owner ask⟩ →
        ∃ g T, MintSlotAt F g T ∧ calldataWord s.child.message.context.calldata 8 = T.toNat ∧
          s.child.message.context.calldata = addCalldata ⟨key, Posm.addr, lo, hi, T⟩ ask) := by
  have liq : ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s → LiqC F a x s := by
    rcases data with e | e
    · cases entry with
      | unlocking deadline =>
        have selE : entrySelector F = selModifyLiquidities := by
          unfold entrySelector
          rw [e, actionsRequest, List.append_assoc, List.append_assoc,
            calldataSelector_append_four (by simp only [List.length_drop, wordOf, U256.length_toBytes])]
          decide +kernel
        intro x hx s sp
        exact liqC_of_noMod (noMod_of_head (by rw [modify_spawn_head selE frame sized x hx s sp]; decide))
      | withoutUnlock => exact fun x hx =>
          (withoutUnlock_liq (S := fun _ => True) frame sized settles low (fun _ _ => trivial) e short
            x hx).2
    · exact fun x hx =>
        (callback_liq (S := fun _ => True) frame sized settles low (fun _ _ => trivial) e short x hx).2
  exact liq

/-- **The liquidity call's data at the request level.** In a frame of the position manager
entered with a request `pay.before ++ a :: pay.after` (`modifyLiquidities`,
`modifyLiquiditiesWithoutUnlock` or `unlockCallback`) whose payment only settles and whose action
`a` is an increase, a decrease or a mint (code at most `0x02`), every `modifyLiquidity` spawn on
the frame's spine at node `x` carries, by the action's form as the headline's parameters:

1. for a decrease of `t` by `ask`, the call bytes of the running account's storage at a node `y`
   where the position read at `0x2669` starts for `t` and from which the frame reaches `x`, with
   the negated amount and the hook data asked;
2. for an increase of `t` by `ask`, the same with the figure asked;
3. for a minting, the headline's encoding of the position in the key and range named, owned by
   the position manager, with the salt `T` the mint takes from `nextTokenId` (`MintSlotAt`), which
   is the call's word `8`.

`short` bounds the frame's own call data. Entered with `modifyLiquidities` the frame makes no such
call (`modify_spawn_head`). -/
theorem request_liqCall {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    (entry : Headline.Entry) {pay : Payment} (settles : pay.Settles) {a : PosmAction}
    (low : a.code.toNat ≤ 0x02)
    (data : F.start.context.calldata = actionsRequest entry (pay.before ++ a :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      (∀ t (ask : RemoveAsk), a = ⟨0x01, decreaseParamsFor t ask⟩ →
        ∃ y, PosmKeyAt F y t ∧ x ∈ Frame.Run.spine y.run ∧
          s.child.message.context.calldata = posmCall (word F.start.context y.start.state.world) t
            (Bytes.toU256 [] - Nat.toU256 ask.liquidity.val) ask.hookData) ∧
      (∀ t (ask : AddAsk), a = ⟨0x00, increaseParams t ask⟩ →
        ∃ y, PosmKeyAt F y t ∧ x ∈ Frame.Run.spine y.run ∧
          s.child.message.context.calldata = posmCall (word F.start.context y.start.state.world) t
            (Nat.toU256 ask.liquidity.val) ask.hookData) ∧
      (∀ key lo hi owner (ask : AddAsk), a = ⟨0x02, mintParams key lo hi owner ask⟩ →
        ∃ g T, MintSlotAt F g T ∧ calldataWord s.child.message.context.calldata 8 = T.toNat ∧
          s.child.message.context.calldata = addCalldata ⟨key, Posm.addr, lo, hi, T⟩ ask) := by
  intro x hx s sp sel
  obtain ⟨d, i, m⟩ := request_liqCallS frame sized entry settles low data short x hx s sp sel
  refine ⟨fun t ask e => ?_, fun t ask e => ?_, m⟩
  · obtain ⟨y, ky, pre, eq⟩ := d t ask e
    exact ⟨y, ky, pre.mem, eq⟩
  · obtain ⟨y, ky, pre, eq⟩ := i t ask e
    exact ⟨y, ky, pre.mem, eq⟩

/-- **A request whose liquidity action is an increase or a decrease stores nothing in the
position manager's frame**: in a frame entered with `modifyLiquiditiesWithoutUnlock` or
`unlockCallback` and a request `pay.before ++ a :: pay.after` whose payment only settles, with `a`
of code at most `0x01`, no node of the frame's spine is an `SSTORE`. -/
theorem request_noStore {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    {pay : Payment} (settles : pay.Settles) {a : PosmAction} (low : a.code.toNat ≤ 0x01)
    (data : F.start.context.calldata = actionsRequest .withoutUnlock (pay.before ++ a :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ a :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) :
    ∀ x ∈ Frame.Run.spine F.run, ¬ IsSStoreNode x := by
  rcases data with e | e
  · exact fun x hx => (withoutUnlock_liq (S := fun _ => False) frame sized settles (by omega)
      (fun c => absurd c (by omega)) e short x hx).1
  · exact fun x hx => (callback_liq (S := fun _ => False) frame sized settles (by omega)
      (fun c => absurd c (by omega)) e short x hx).1

/-! ### The calls as the headline's encodings -/

/-- **A removal's call is the headline's removal encoding of the position as `W0` files it**, when
the position read before the call reads `W0`'s words (`ReadsAsAt`). -/
theorem request_removeCall {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    (entry : Headline.Entry) {pay : Payment} (settles : pay.Settles) {t : U256} {ask : RemoveAsk}
    (data : F.start.context.calldata =
        actionsRequest entry (pay.before ++ ⟨0x01, decreaseParamsFor t ask⟩ :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ ⟨0x01, decreaseParamsFor t ask⟩ :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) {x : Frame.Run.Node} {s : Spawn}
    (hx : x ∈ Frame.Run.spine F.run) (sp : nodeSpawn x = some s)
    (sel : calldataSelector s.child.message.context.calldata = selModifyLiquidity) {W0 : World}
    (reads : ReadsAsAt F x t W0) :
    s.child.message.context.calldata = removeCalldata (Lp.position W0 t) ask := by
  obtain ⟨y, ky, mem, eq⟩ :=
    (request_liqCall frame sized entry settles (by simp only [UInt8.toNat_ofNat]; decide) data short x hx s sp sel).1 t ask rfl
  rw [eq, posmCall_congr (reads y ky mem), posmCall_remove]

/-- **An increase's call is the headline's addition encoding of the position as `W0` files it**,
when the position read before the call reads `W0`'s words (`ReadsAsAt`). -/
theorem request_increaseCall {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    (entry : Headline.Entry) {pay : Payment} (settles : pay.Settles) {t : U256} {ask : AddAsk}
    (data : F.start.context.calldata =
        actionsRequest entry (pay.before ++ ⟨0x00, increaseParams t ask⟩ :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ ⟨0x00, increaseParams t ask⟩ :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) {x : Frame.Run.Node} {s : Spawn}
    (hx : x ∈ Frame.Run.spine F.run) (sp : nodeSpawn x = some s)
    (sel : calldataSelector s.child.message.context.calldata = selModifyLiquidity) {W0 : World}
    (reads : ReadsAsAt F x t W0) :
    s.child.message.context.calldata = addCalldata (Lp.position W0 t) ask := by
  obtain ⟨y, ky, mem, eq⟩ :=
    (request_liqCall frame sized entry settles (by simp only [UInt8.toNat_ofNat]; decide) data short x hx s sp sel).2.1 t ask rfl
  rw [eq, posmCall_congr (reads y ky mem), posmCall_add]

/-- **A minting's call is the headline's addition encoding of the position it asks for in `W0`**
(`Addition.pos`: the key and range named, owned by the position manager, salt
`nextPositionNumber W0`), when the call's salt word is `nextPositionNumber W0`. -/
theorem request_mintCall {F : Frame.Run.Node} (frame : PosmFrame F) (sized : FrameSized F)
    (entry : Headline.Entry) {pay : Payment} (settles : pay.Settles) {key : PoolKey}
    {lo hi : TickIndex} {owner : Address} {ask : AddAsk}
    (data : F.start.context.calldata =
        actionsRequest entry (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after) ∨
      F.start.context.calldata =
        callbackRequest (pay.before ++ ⟨0x02, mintParams key lo hi owner ask⟩ :: pay.after))
    (short : F.start.context.calldata.length < 2 ^ 32) {x : Frame.Run.Node} {s : Spawn}
    (hx : x ∈ Frame.Run.spine F.run) (sp : nodeSpawn x = some s)
    (sel : calldataSelector s.child.message.context.calldata = selModifyLiquidity) {W0 : World}
    (salt : calldataWord s.child.message.context.calldata 8 = (nextPositionNumber W0).toNat) :
    s.child.message.context.calldata = addCalldata ((Addition.mint key lo hi owner).pos W0) ask := by
  obtain ⟨g, T, -, w8, eq⟩ :=
    (request_liqCall frame sized entry settles (by simp only [UInt8.toNat_ofNat]; decide) data short x hx s sp sel).2.2
      key lo hi owner ask rfl
  have hT : T = nextPositionNumber W0 := by
    apply U256.toNat_inj
    exact w8.symm.trans salt
  rw [eq, hT]
  rfl

/-! ### The calls against the world at the call -/

/-- **The read before the call reads the world at the call**: in a frame of the position manager
holding code where it starts, with no `SSTORE` on the frame's spine, the running account's storage
at a read node `y` for `t` from which only static calls lead to `x` is, word for word, the position
manager's storage at `x`. -/
theorem word_at_call {F x y : Frame.Run.Node} {t : U256} (frame : PosmFrame F)
    (coded : (F.start.state.world.state.get Posm.addr).code.size ≠ 0)
    (noStore : ∀ z ∈ Frame.Run.spine F.run, ¬ IsSStoreNode z) (ky : PosmKeyAt F y t)
    (pre : StaticPrefix y x) (k : U256) :
    word F.start.context y.start.state.world k = Posm.word (nodeWorldN x) k := by
  have recip : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  obtain ⟨P, eq, static⟩ := pre
  have inF : ∀ z ∈ P, z ∈ Frame.Run.spine F.run := fun z hz =>
    (spine_suffix_of_mem ky.1).subset (eq ▸ List.mem_append_left _ hz)
  unfold word Posm.word nodeWorldN
  rw [recip]
  exact (storage_of_static_stretch P y x eq (fun z hz => noStore z (inF z hz)) static
    (spine_coded coded y ky.1) k).symm

/-- **A removal request's liquidity call is the headline's removal encoding of the position as
the world at the call files it** (the antecedent `DecreaseCallNamed` of the removals assembly): in
a frame of the position manager holding code where it starts, entered with
`modifyLiquiditiesWithoutUnlock` or `unlockCallback` and the removal request, every
`modifyLiquidity` spawn at node `x` carries `removeCalldata (Lp.position (nodeWorldN x) t) ask`. -/
theorem decreaseCallNamed : ∀ (F : Frame.Run.Node) (pay : Payment) (t : U256) (ask : RemoveAsk),
    PosmFrame F → FrameSized F → (F.start.state.world.state.get Posm.addr).code.size ≠ 0 →
    pay.Settles →
    (F.start.context.calldata =
        actionsRequest .withoutUnlock (pay.before ++ ⟨0x01, decreaseParamsFor t ask⟩ :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ ⟨0x01, decreaseParamsFor t ask⟩ :: pay.after)) →
    F.start.context.calldata.length < 2 ^ 32 → Frame.rawFinished F.exit = true →
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      s.child.message.context.calldata = removeCalldata (Lp.position (nodeWorldN x) t) ask := by
  intro F pay t ask frame sized coded settles data short _ x hx s sp sel
  have noStore := request_noStore frame sized settles (by simp only [UInt8.toNat_ofNat]; decide) data short
  obtain ⟨y, ky, pre, eq⟩ :=
    (request_liqCallS frame sized .withoutUnlock settles (by simp only [UInt8.toNat_ofNat]; decide)
      data short x hx s sp sel).1 t ask rfl
  rw [eq, posmCall_congr fun k _ => word_at_call frame coded noStore ky pre k, posmCall_remove]

/-- **An increase request's liquidity call is the headline's addition encoding of the position as
the world at the call files it**: as `decreaseCallNamed`, for `⟨0x00, increaseParams t ask⟩` and
`addCalldata`. -/
theorem increaseCallNamed : ∀ (F : Frame.Run.Node) (pay : Payment) (t : U256) (ask : AddAsk),
    PosmFrame F → FrameSized F → (F.start.state.world.state.get Posm.addr).code.size ≠ 0 →
    pay.Settles →
    (F.start.context.calldata =
        actionsRequest .withoutUnlock (pay.before ++ ⟨0x00, increaseParams t ask⟩ :: pay.after) ∨
      F.start.context.calldata = callbackRequest (pay.before ++ ⟨0x00, increaseParams t ask⟩ :: pay.after)) →
    F.start.context.calldata.length < 2 ^ 32 → Frame.rawFinished F.exit = true →
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = selModifyLiquidity →
      s.child.message.context.calldata = addCalldata (Lp.position (nodeWorldN x) t) ask := by
  intro F pay t ask frame sized coded settles data short _ x hx s sp sel
  have noStore := request_noStore frame sized settles (by simp only [UInt8.toNat_ofNat]; decide) data short
  obtain ⟨y, ky, pre, eq⟩ :=
    (request_liqCallS frame sized .withoutUnlock settles (by simp only [UInt8.toNat_ofNat]; decide)
      data short x hx s sp sel).2.1 t ask rfl
  rw [eq, posmCall_congr fun k _ => word_at_call frame coded noStore ky pre k, posmCall_add]

end Blanc.V4.Proof.LiquidityCallData
