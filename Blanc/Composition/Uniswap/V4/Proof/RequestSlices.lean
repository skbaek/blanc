import Blanc.Composition.Lift.UniswapV4.PositionManager.ShellLoop
import Blanc.Composition.Uniswap.V4.Proof.IntegrityRequestSpares

/-!
# The action loop's slices of a plain request

Goal `blanc-uniswap-line-v1`, W2 (`Proof/ConductInterface.lean`). The action loop hands the `j`-th
action its code, the byte at `a0 + j`, and its parameter slice, at `paramOff cd a2 j`
(`HandlerEntry.slice184`). On a request in the plain encoding (`callbackRequest acts`, or
`actionsRequest .withoutUnlock acts`) the decoders' `a0`, the count and `a2` are those of the
encoding, so the `j`-th code is the code of `acts[j]` and the call data from the slice's offset on
begins with `acts[j].params` (`callback_slices`, `withoutUnlock_slices`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.HandlerEntry (actionCode elemAt paramOff)
open Blanc.Lift.UniswapV4.PositionManager.CallbackActions (callbackData callbackCount callbackParams)
open Blanc.Lift.UniswapV4.PositionManager.ShellLoop (wuActions wuCount wuParams)

/-! ### The offsets of a `bytes[]` -/

/-- The offset of the `j`-th element of a `bytes[]` from its offsets table: past the table, past the
encodings of the elements before it. -/
def elemOffset (encoded : List Bytes) (j : Nat) : Nat :=
  32 * encoded.length + ((encoded.take j).map List.length).sum

theorem offsets_foldl (encoded : List Bytes) (acc : List Nat) (s : Nat) :
    encoded.foldl (fun (acc : List Nat × Nat) e => (acc.1 ++ [acc.2], acc.2 + e.length)) (acc, s) =
      (acc ++ (List.range encoded.length).map
        (fun j => s + ((encoded.take j).map List.length).sum), s + (encoded.map List.length).sum) := by
  induction encoded generalizing acc s with
  | nil => simp only [List.foldl_nil, List.length_nil, List.range_zero, List.map_nil,
      List.append_nil, List.sum_nil, Nat.add_zero]
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.take_zero, List.map_nil, List.sum_nil, Nat.add_zero, List.append_assoc,
      List.singleton_append, List.sum_cons, Prod.mk.injEq]
    refine ⟨?_, by omega⟩
    congr 2
    apply List.map_congr_left
    intro j _
    simp only [Function.comp, List.take_succ_cons, List.map_cons, List.sum_cons]
    omega

/-- **A `bytes[]`, split**: its length word, its offsets table (one word per element, the `j`-th
`elemOffset`), the encoded elements. -/
theorem bytesArray_split (elems : List Bytes) :
    bytesArray elems = wordOf elems.length ++
      (((List.range elems.length).map fun j => wordOf (elemOffset (elems.map Lp.abiBytes) j))).flatten ++
        (elems.map Lp.abiBytes).flatten := by
  unfold bytesArray
  simp only []
  rw [offsets_foldl]
  simp only [List.nil_append, List.length_map, List.map_map, Function.comp_def, elemOffset]

/-- Dropping whole words off a list of words. -/
theorem drop_flatten_words (ws : List Bytes) (hw : ∀ w ∈ ws, w.length = 32) (j : Nat) :
    ws.flatten.drop (32 * j) = (ws.drop j).flatten := by
  induction ws generalizing j with
  | nil => simp only [List.flatten_nil, List.drop_nil]
  | cons w ws ih =>
    cases j with
    | zero => simp only [Nat.mul_zero, List.drop_zero]
    | succ j =>
      rw [List.flatten_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop,
        List.drop_left' (hw w List.mem_cons_self), ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)),
        List.drop_succ_cons]

/-- Dropping the elements before the `j`-th off a flattened list. -/
theorem drop_flatten_take (es : List Bytes) (j : Nat) :
    es.flatten.drop ((es.take j).map List.length).sum = (es.drop j).flatten := by
  induction es generalizing j with
  | nil => simp only [List.take_nil, List.map_nil, List.sum_nil, List.drop_nil, List.flatten_nil]
  | cons e es ih =>
    cases j with
    | zero => simp only [List.take_zero, List.map_nil, List.sum_nil, List.drop_zero]
    | succ j =>
      rw [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons, ← List.drop_drop,
        List.drop_left, ih, List.drop_succ_cons]

/-- **Word alignment by mask**: below `2^32`, masking with `0xffffffe0` rounds down to a word. -/
theorem and_align32 {m : Nat} (h : m < 2 ^ 32) : m &&& 0xffffffe0 = m / 32 * 32 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show m / 32 * 32 = (m >>> 5) <<< 5 by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow], Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight]
  by_cases hi : i < 32
  · by_cases h5 : 5 ≤ i
    · have hb : Nat.testBit 0xffffffe0 i = true :=
        (by decide : ∀ k < 32, 5 ≤ k → Nat.testBit 0xffffffe0 k = true) i hi h5
      rw [hb, show 5 + (i - 5) = i by omega, Bool.and_true]
      simp only [ge_iff_le, h5, decide_true, Bool.true_and]
    · have hb : Nat.testBit 0xffffffe0 i = false :=
        (by decide : ∀ k < 5, Nat.testBit 0xffffffe0 k = false) i (by omega)
      rw [hb, Bool.and_false]
      simp only [ge_iff_le, h5, decide_false, Bool.false_and]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 0xffffffe0 < 2 ^ 32)
        (Nat.pow_le_pow_right (by omega) (by omega))), Bool.false_and]
    by_cases h5 : i ≥ 5
    · rw [show 5 + (i - 5) = i by omega, Nat.testBit_lt_two_pow
        (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega))), Bool.and_false]
    · simp only [h5, decide_false, Bool.false_and]

/-- A word read where the call data holds `wordOf x` is `x`. -/
theorem word_at {cd Y : Bytes} {m x : Nat} (h : cd.drop m = wordOf x ++ Y) :
    Bytes.toU256 (cd.sliceD m 32 0) = x.toU256 := by
  unfold List.sliceD
  rw [h, List.takeD_eq_take 0 (by rw [List.length_append, wordOf, U256.length_toBytes]; omega),
    List.take_append_of_le_length (by rw [wordOf, U256.length_toBytes]),
    List.take_of_length_le (by rw [wordOf, U256.length_toBytes]), wordOf, U256.toU256_toBytes]

/-- A window read where a list of at least 32 bytes begins reads its first 32. -/
theorem sliceD_of_drop {cd X Y : Bytes} {m : Nat} (h : cd.drop m = X ++ Y) (hX : 32 ≤ X.length) :
    cd.sliceD m 32 0 = X.take 32 := by
  unfold List.sliceD
  rw [h, List.takeD_eq_take 0 (by rw [List.length_append]; omega),
    List.take_append_of_le_length hX]

/-- Dropping past the first of two lists. -/
theorem drop_past {A B : Bytes} {m : Nat} (h : A.length = m) (k : Nat) :
    (A ++ B).drop (m + k) = B.drop k := by
  rw [← List.drop_drop, List.drop_left' h]

/-- A list of words is 32 bytes a word long. -/
theorem length_flatten_words (ws : List Bytes) (hw : ∀ w ∈ ws, w.length = 32) :
    ws.flatten.length = 32 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatten_cons, List.length_append, hw w List.mem_cons_self,
      ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)), List.length_cons]
    omega

/-- **The `j`-th slice of a `bytes[]` in the call data.** With the call data a prefix `pre`, the
encoded `elems`, and anything after, and the slicer's table pointer `base` just past the array's
length word, the call data from the `j`-th slice's offset on begins with the `j`-th element. -/
theorem bytesArray_slice (pre post : Bytes) (elems : List Bytes) {base j : U256}
    (hbase : base.toNat = pre.length + 32) (hj : j.toNat < elems.length)
    (sized : (pre ++ bytesArray elems ++ post).length < 2 ^ 32) :
    elems[j.toNat] <+: (pre ++ bytesArray elems ++ post).drop
      (paramOff (pre ++ bytesArray elems ++ post) base j).toNat := by
  set cd := pre ++ bytesArray elems ++ post with hcd
  set enc := elems.map Lp.abiBytes with henc
  set n := elems.length with hn
  set words := (List.range n).map fun i => wordOf (elemOffset enc i) with hwords
  have hw : ∀ w ∈ words, w.length = 32 := by
    intro w hw
    rw [hwords, List.mem_map] at hw
    obtain ⟨_, _, rfl⟩ := hw
    exact U256.length_toBytes _
  have wordsCount : words.length = n := by rw [hwords, List.length_map, List.length_range]
  have wordsLen : words.flatten.length = 32 * n := by rw [length_flatten_words words hw, wordsCount]
  have encLen : enc.length = n := by rw [henc, List.length_map]
  have wordLen : ∀ x : Nat, (wordOf x).length = 32 := fun _ => U256.length_toBytes _
  set S := ((enc.take j.toNat).map List.length).sum with hS
  have takeLe : S ≤ enc.flatten.length := by
    rw [hS, List.length_flatten]
    conv_rhs => rw [← List.take_append_drop j.toNat enc]
    rw [List.map_append, List.sum_append]
    omega
  have split : cd = pre ++ (wordOf n ++ (words.flatten ++ (enc.flatten ++ post))) := by
    rw [hcd, bytesArray_split]
    simp only [List.append_assoc, hwords, henc, hn]
  have dropT : cd.drop (pre.length + 32) = words.flatten ++ (enc.flatten ++ post) := by
    rw [split, drop_past rfl, List.drop_left' (wordLen n)]
  have offEq : elemOffset enc j.toNat = 32 * n + S := by rw [elemOffset, encLen]
  have cdLen : cd.length = pre.length + 32 + 32 * n + enc.flatten.length + post.length := by
    rw [split]
    simp only [List.length_append, wordsLen, wordLen]
    omega
  -- the offset word of the `j`-th element
  have shl : (j <<< (Bytes.toU256 [5]).toNat).toNat = 32 * j.toNat := by
    rw [U256.toNat_shiftLeft, show (Bytes.toU256 [5]).toNat = 5 from rfl, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega)]
    omega
  have at32 : (base + j <<< (Bytes.toU256 [5]).toNat).toNat = pre.length + 32 + 32 * j.toNat := by
    rw [Blanc.Lift.toNat_add_small (by omega), hbase, shl]
  have wj : words[j.toNat]'(by omega) = wordOf (elemOffset enc j.toNat) := by
    simp only [hwords, List.getElem_map, List.getElem_range]
  have word : Bytes.toU256 (cd.sliceD (base + j <<< (Bytes.toU256 [5]).toNat).toNat 32 0) =
      (elemOffset enc j.toNat).toU256 := by
    have hdrop : cd.drop (pre.length + 32 + 32 * j.toNat) =
        wordOf (elemOffset enc j.toNat) ++ ((words.drop (j.toNat + 1)).flatten ++ (enc.flatten ++ post)) := by
      rw [← List.drop_drop, dropT, List.drop_append_of_le_length (by omega),
        drop_flatten_words words hw, List.drop_eq_getElem_cons (by omega), List.flatten_cons,
        List.append_assoc, wj]
    rw [at32, sliceD_of_drop hdrop (by rw [wordLen]),
      List.take_of_length_le (by rw [wordLen]), wordOf, U256.toU256_toBytes]
  have offNat : (elemOffset enc j.toNat).toU256.toNat = elemOffset enc j.toNat :=
    U256.toNat_toU256_of_lt (by omega)
  have h32 : (Bytes.toU256 [32]).toNat = 32 := rfl
  have inner : (base + (elemOffset enc j.toNat).toU256).toNat = pre.length + 32 + elemOffset enc j.toNat := by
    rw [Blanc.Lift.toNat_add_small (by rw [hbase, offNat]; omega), hbase, offNat]
  have param : (paramOff cd base j).toNat = pre.length + 32 + elemOffset enc j.toNat + 32 := by
    unfold paramOff elemAt
    rw [word, Blanc.Lift.toNat_add_small (by rw [inner, h32]; omega), inner, h32]
    omega
  rw [param]
  have hjenc : j.toNat < enc.length := by omega
  have hdrop : cd.drop (pre.length + 32 + elemOffset enc j.toNat + 32) =
      elems[j.toNat] ++ (List.replicate ((32 - elems[j.toNat].length % 32) % 32) 0 ++
        ((enc.drop (j.toNat + 1)).flatten ++ post)) := by
    rw [show pre.length + 32 + elemOffset enc j.toNat + 32 =
        pre.length + 32 + (words.flatten.length + (S + 32)) by rw [offEq, wordsLen]; omega,
      ← List.drop_drop, dropT, drop_past rfl, ← List.drop_drop,
      List.drop_append_of_le_length takeLe, hS, drop_flatten_take, List.drop_eq_getElem_cons hjenc,
      List.flatten_cons, List.append_assoc]
    have ej : enc[j.toNat] = Lp.abiBytes elems[j.toNat] := by
      simp only [henc, List.getElem_map]
    rw [ej, Lp.abiBytes, List.append_assoc, List.append_assoc, List.drop_left' (wordLen _)]
  rw [hdrop]
  exact List.prefix_append _ _

/-! ### The callback's request -/

/-- The callback's request, split around its parameters' `bytes[]`. -/
theorem callbackRequest_params (acts : List PosmAction) :
    callbackRequest acts =
      ((wordOf selCallbackEntry).drop 28 ++ wordOf 32 ++ wordOf (encodeActions acts).length ++ wordOf 64 ++
        wordOf (64 + (Lp.abiBytes (acts.map (·.code))).length) ++ Lp.abiBytes (acts.map (·.code))) ++
      bytesArray (acts.map (·.params)) ++
      List.replicate ((32 - (encodeActions acts).length % 32) % 32) 0 := by
  simp only [callbackRequest, encodeActions, Lp.abiBytes, List.append_assoc]

/-- **`unlockCallback`'s request counts its actions**: on `callbackRequest acts` (under `2^32`
bytes), the action loop's count is the number of actions. -/
theorem callbackCount_request (acts : List PosmAction) (sized : (callbackRequest acts).length < 2 ^ 32) :
    (callbackCount (callbackRequest acts)).toNat = acts.length := by
  have hw : ∀ x, (wordOf x).length = 32 := fun _ => U256.length_toBytes _
  have hs4 : ((wordOf selCallbackEntry).drop 28).length = 4 := by
    simp only [List.length_drop, wordOf, U256.length_toBytes]
  have word4 : Bytes.toU256 ((callbackRequest acts).sliceD (Bytes.toU256 [4]).toNat 32 0) =
      Nat.toU256 32 := by
    rw [show (Bytes.toU256 [4]).toNat = 4 by decide, callbackRequest,
      bytes_window_left (by rw [List.length_append, hs4, hw]), sliceD_append_right hs4 (hw _), wordOf,
      U256.toU256_toBytes]
  have data : callbackData (callbackRequest acts) = Nat.toU256 68 := by
    rw [callbackData, word4]
    decide
  obtain ⟨H, rest, hH, eq⟩ := callbackRequest_split acts
  have hn : acts.length + 164 ≤ (callbackRequest acts).length := by
    have := congrArg List.length eq
    simp only [List.length_append, List.length_map, hw] at this
    omega
  have count : (callbackCount (callbackRequest acts)).toNat = acts.length := by
    rw [callbackCount, data, show (Nat.toU256 68 + Bytes.toU256 [64]).toNat = 132 by decide, eq,
      ← List.append_assoc, bytes_window_left (by rw [List.length_append, hH, hw]),
      sliceD_append_right hH (hw _), wordOf, U256.toU256_toBytes, U256.toNat_and,
      U256.toNat_toU256_of_lt (by omega), show (Bytes.toU256 [255, 255, 255, 255]).toNat = 2 ^ 32 - 1 by
        decide, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]
  exact count

/-- **The callback reads each action's code and parameters**: on `callbackRequest acts` (under
`2^32` bytes), the `j`-th round of the action loop (`j` below `callbackCount`) reads the code of
`acts[j]`, and the call data from its parameters' offset on begins with `acts[j].params`. -/
theorem callback_slices (acts : List PosmAction) (sized : (callbackRequest acts).length < 2 ^ 32) :
    ∀ j : U256, j.toNat < (callbackCount (callbackRequest acts)).toNat →
      ∃ hj : j.toNat < acts.length,
        actionCode (callbackRequest acts) (callbackData (callbackRequest acts) + Bytes.toU256 [96]) j =
          Nat.toU256 acts[j.toNat].code.toNat ∧
        acts[j.toNat].params <+: (callbackRequest acts).drop
          (paramOff (callbackRequest acts) (callbackParams (callbackRequest acts)) j).toNat := by
  intro j lt
  have hw : ∀ x, (wordOf x).length = 32 := fun _ => U256.length_toBytes _
  have hs4 : ((wordOf selCallbackEntry).drop 28).length = 4 := by
    simp only [List.length_drop, wordOf, U256.length_toBytes]
  have word4 : Bytes.toU256 ((callbackRequest acts).sliceD (Bytes.toU256 [4]).toNat 32 0) =
      Nat.toU256 32 := by
    rw [show (Bytes.toU256 [4]).toNat = 4 by decide, callbackRequest,
      bytes_window_left (by rw [List.length_append, hs4, hw]), sliceD_append_right hs4 (hw _), wordOf,
      U256.toU256_toBytes]
  have data : callbackData (callbackRequest acts) = Nat.toU256 68 := by
    rw [callbackData, word4]
    decide
  obtain ⟨H, rest, hH, eq⟩ := callbackRequest_split acts
  have hn : acts.length + 164 ≤ (callbackRequest acts).length := by
    have := congrArg List.length eq
    simp only [List.length_append, List.length_map, hw] at this
    omega
  have count := callbackCount_request acts sized
  have hj : j.toNat < acts.length := by omega
  refine ⟨hj, ?_, ?_⟩
  · unfold actionCode
    rw [toU256_shr_248 (b := List.sliceD _ _ 32 0) (List.takeD_length _ _ _), sliceD_getD_zero, data,
      show Nat.toU256 68 + Bytes.toU256 [96] = Nat.toU256 164 by decide,
      toNat_add_small (by rw [U256.toNat_toU256_of_lt (by omega)]; omega),
      U256.toNat_toU256_of_lt (by omega), eq, show 164 + j.toNat = H.length + (32 + j.toNat) by omega,
      List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
      List.getD_append_right _ _ _ _ (by rw [hw]; omega), hw, Nat.add_sub_cancel_left,
      List.getD_append _ _ _ _ (by rw [List.length_map]; exact hj), List.getD_eq_getElem _ _
        (by rw [List.length_map]; exact hj), List.getElem_map]
  · have hp := callbackRequest_params acts
    have hjp : j.toNat < (acts.map (·.params)).length := by rw [List.length_map]; exact hj
    have base : (callbackParams (callbackRequest acts)).toNat =
        ((wordOf selCallbackEntry).drop 28 ++ wordOf 32 ++ wordOf (encodeActions acts).length ++
          wordOf 64 ++ wordOf (64 + (Lp.abiBytes (acts.map (·.code))).length) ++
          Lp.abiBytes (acts.map (·.code))).length + 32 := by
      have h31 : (callbackCount (callbackRequest acts) + Bytes.toU256 [31]).toNat = acts.length + 31 := by
        rw [toNat_add_small (by rw [count, show (Bytes.toU256 [31]).toNat = 31 from rfl]; omega), count]
        rfl
      have hr : ((callbackCount (callbackRequest acts) + Bytes.toU256 [31]).and
          (Bytes.toU256 [255, 255, 255, 224])).toNat = (acts.length + 31) / 32 * 32 := by
        rw [U256.toNat_and, h31, show (Bytes.toU256 [255, 255, 255, 224]).toNat = 0xffffffe0 by decide,
          and_align32 (by omega)]
      have h68 : (Nat.toU256 68).toNat = 68 := rfl
      rw [callbackParams, data, toNat_add_small (by
          rw [toNat_add_small (by rw [hr, h68]; omega), hr, h68,
            show (Bytes.toU256 [128]).toNat = 128 from rfl]; omega),
        toNat_add_small (by rw [hr, h68]; omega), hr, h68, show (Bytes.toU256 [128]).toNat = 128 from rfl]
      simp only [List.length_append, List.length_drop, hw, Lp.abiBytes, List.length_replicate,
        List.length_map]
      omega
    have := bytesArray_slice _ _ (acts.map (·.params)) base hjp (hp ▸ sized)
    rw [← hp, List.getElem_map] at this
    exact this

/-! ### `modifyLiquiditiesWithoutUnlock`'s request -/

/-- **`modifyLiquiditiesWithoutUnlock`'s request counts its actions**: on
`actionsRequest .withoutUnlock acts` (under `2^32` bytes), the action loop's count is the number of
actions. -/
theorem wuCount_request (acts : List PosmAction)
    (sized : (actionsRequest .withoutUnlock acts).length < 2 ^ 32) :
    (wuCount (actionsRequest .withoutUnlock acts)).toNat = acts.length := by
  have hw : ∀ x, (wordOf x).length = 32 := fun _ => U256.length_toBytes _
  have hs4 : ((wordOf selModifyLiquiditiesWithoutUnlock).drop 28).length = 4 := by
    simp only [List.length_drop, wordOf, U256.length_toBytes]
  have codesLen : (acts.map (·.code)).length = acts.length := List.length_map _
  have hab : (Lp.abiBytes (acts.map (·.code))).length = 32 + acts.length + (32 - acts.length % 32) % 32 := by
    simp only [Lp.abiBytes, List.length_append, hw, List.length_replicate, codesLen]
  have eq : actionsRequest .withoutUnlock acts =
      (wordOf selModifyLiquiditiesWithoutUnlock).drop 28 ++ (wordOf 64 ++
        (wordOf (64 + (Lp.abiBytes (acts.map (·.code))).length) ++ (wordOf (acts.map (·.code)).length ++
          (acts.map (·.code) ++ (List.replicate ((32 - (acts.map (·.code)).length % 32) % 32) 0 ++
            bytesArray (acts.map (·.params))))))) := by
    simp only [actionsRequest, encodeActions, Lp.abiBytes, List.append_assoc]
  have hlen := congrArg List.length eq
  simp only [List.length_append, hs4, hw, codesLen] at hlen
  have word4 : Bytes.toU256 ((actionsRequest .withoutUnlock acts).sliceD (Bytes.toU256 [4]).toNat 32 0) =
      Nat.toU256 64 := by
    rw [show (Bytes.toU256 [4]).toNat = 4 by decide]
    exact word_at (by rw [eq, List.drop_left' hs4])
  have count : (wuCount (actionsRequest .withoutUnlock acts)).toNat = acts.length := by
    rw [wuCount, word4, show (Bytes.toU256 [4] + Nat.toU256 64).toNat = 4 + (32 + 32) by decide,
      word_at (by rw [eq, drop_past hs4, drop_past (hw _), List.drop_left' (hw _)]),
      U256.toNat_toU256_of_lt (by omega), codesLen]
  exact count

/-- **`modifyLiquiditiesWithoutUnlock` reads each action's code and parameters**: on
`actionsRequest .withoutUnlock acts` (under `2^32` bytes), the `j`-th round of the action loop (`j`
below `wuCount`) reads the code of `acts[j]`, and the call data from its parameters' offset on
begins with `acts[j].params`. -/
theorem withoutUnlock_slices (acts : List PosmAction)
    (sized : (actionsRequest .withoutUnlock acts).length < 2 ^ 32) :
    ∀ j : U256, j.toNat < (wuCount (actionsRequest .withoutUnlock acts)).toNat →
      ∃ hj : j.toNat < acts.length,
        actionCode (actionsRequest .withoutUnlock acts) (wuActions (actionsRequest .withoutUnlock acts)) j =
          Nat.toU256 acts[j.toNat].code.toNat ∧
        acts[j.toNat].params <+: (actionsRequest .withoutUnlock acts).drop
          (paramOff (actionsRequest .withoutUnlock acts) (wuParams (actionsRequest .withoutUnlock acts)) j).toNat := by
  intro j lt
  have hw : ∀ x, (wordOf x).length = 32 := fun _ => U256.length_toBytes _
  have hs4 : ((wordOf selModifyLiquiditiesWithoutUnlock).drop 28).length = 4 := by
    simp only [List.length_drop, wordOf, U256.length_toBytes]
  have codesLen : (acts.map (·.code)).length = acts.length := List.length_map _
  have hab : (Lp.abiBytes (acts.map (·.code))).length = 32 + acts.length + (32 - acts.length % 32) % 32 := by
    simp only [Lp.abiBytes, List.length_append, hw, List.length_replicate, codesLen]
  have eq : actionsRequest .withoutUnlock acts =
      (wordOf selModifyLiquiditiesWithoutUnlock).drop 28 ++ (wordOf 64 ++
        (wordOf (64 + (Lp.abiBytes (acts.map (·.code))).length) ++ (wordOf (acts.map (·.code)).length ++
          (acts.map (·.code) ++ (List.replicate ((32 - (acts.map (·.code)).length % 32) % 32) 0 ++
            bytesArray (acts.map (·.params))))))) := by
    simp only [actionsRequest, encodeActions, Lp.abiBytes, List.append_assoc]
  have hlen := congrArg List.length eq
  simp only [List.length_append, hs4, hw, codesLen] at hlen
  have word4 : Bytes.toU256 ((actionsRequest .withoutUnlock acts).sliceD (Bytes.toU256 [4]).toNat 32 0) =
      Nat.toU256 64 := by
    rw [show (Bytes.toU256 [4]).toNat = 4 by decide]
    exact word_at (by rw [eq, List.drop_left' hs4])
  have word36 : Bytes.toU256 ((actionsRequest .withoutUnlock acts).sliceD (Bytes.toU256 [36]).toNat 32 0) =
      Nat.toU256 (64 + (Lp.abiBytes (acts.map (·.code))).length) := by
    rw [show (Bytes.toU256 [36]).toNat = 4 + 32 by decide]
    exact word_at (by rw [eq, drop_past hs4, List.drop_left' (hw _)])
  have act : wuActions (actionsRequest .withoutUnlock acts) = Nat.toU256 100 := by
    rw [wuActions, word4]
    decide
  have count := wuCount_request acts sized
  have hj : j.toNat < acts.length := by omega
  refine ⟨hj, ?_, ?_⟩
  · unfold actionCode
    have hd : (actionsRequest .withoutUnlock acts).drop (100 + j.toNat) =
        (acts.map fun a : PosmAction => a.code).drop j.toNat ++
          (List.replicate ((32 - (acts.map fun a : PosmAction => a.code).length % 32) % 32) 0 ++
            bytesArray (acts.map fun a : PosmAction => a.params)) := by
      rw [eq, show 100 + j.toNat = 4 + (32 + (32 + (32 + j.toNat))) by omega, drop_past hs4,
        drop_past (hw _), drop_past (hw _), drop_past (hw _), List.drop_append_of_le_length (by omega)]
    rw [toU256_shr_248 (b := List.sliceD _ _ 32 0) (List.takeD_length _ _ _), sliceD_getD_zero, act,
      toNat_add_small (by rw [U256.toNat_toU256_of_lt (by omega)]; omega),
      U256.toNat_toU256_of_lt (by omega), List.getD_eq_getElem?_getD, ← Nat.add_zero (100 + j.toNat),
      ← List.getElem?_drop, hd, List.getElem?_append_left (by rw [List.length_drop]; omega),
      List.getElem?_drop, Nat.add_zero, List.getElem?_map, List.getElem?_eq_getElem hj]
    rfl
  · have hp : actionsRequest .withoutUnlock acts =
        ((wordOf selModifyLiquiditiesWithoutUnlock).drop 28 ++ wordOf 64 ++
          wordOf (64 + (Lp.abiBytes (acts.map (·.code))).length) ++ wordOf (acts.map (·.code)).length ++
          acts.map (·.code) ++ List.replicate ((32 - (acts.map (·.code)).length % 32) % 32) 0) ++
        bytesArray (acts.map (·.params)) ++ [] := by
      rw [eq]
      simp only [List.append_assoc, List.append_nil]
    have hjp : j.toNat < (acts.map (·.params)).length := by rw [List.length_map]; exact hj
    have base : (wuParams (actionsRequest .withoutUnlock acts)).toNat =
        ((wordOf selModifyLiquiditiesWithoutUnlock).drop 28 ++ wordOf 64 ++
          wordOf (64 + (Lp.abiBytes (acts.map (fun a : PosmAction => a.code))).length) ++ wordOf (acts.map (fun a : PosmAction => a.code)).length ++
          acts.map (fun a : PosmAction => a.code) ++ List.replicate ((32 - (acts.map (fun a : PosmAction => a.code)).length % 32) % 32) 0).length + 32 := by
      have h1 : (Bytes.toU256 [4] + Nat.toU256 (64 + (Lp.abiBytes (acts.map (·.code))).length)).toNat =
          4 + (64 + (Lp.abiBytes (acts.map (·.code))).length) := by
        rw [toNat_add_small (by rw [U256.toNat_toU256_of_lt (by omega)]; rw [show (Bytes.toU256 [4]).toNat = 4 from rfl]; omega),
          U256.toNat_toU256_of_lt (by omega)]
        rfl
      rw [wuParams, word36, toNat_add_small (by rw [h1, show (Bytes.toU256 [32]).toNat = 32 from rfl]; omega),
        h1, show (Bytes.toU256 [32]).toNat = 32 from rfl]
      simp only [List.length_append, hs4, hw, List.length_replicate, codesLen]
      omega
    have := bytesArray_slice _ _ (acts.map (·.params)) base hjp (hp ▸ sized)
    rw [← hp, List.getElem_map] at this
    exact this

end Blanc.V4.Proof
