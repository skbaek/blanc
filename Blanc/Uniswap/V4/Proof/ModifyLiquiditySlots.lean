import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityModel
import Blanc.Uniswap.V4.Proof.PoolSlotsApart
import Blanc.CL.Model.ModifyBuild

/-!
# The slots `modifyLiquidity` writes, and what it keeps

The walk of `modifyLiquidity` (`Blanc.Lift.UniswapV4.PoolManager.LiquidityJoinAtB`) states each
step's world frame as `WorldKeeps` over the lift's `U256` keys. This module reads those keys as
record words of the layout's preimages (`*_toNat`), composes the frames (`WorldKeeps.append`,
the conditional `FlipAt.keeps`, `ClearAt.keeps`), and reads a kept word back through
`sload` under hash separation (`sload_kept_of_keeps`). It also reads `flipTick`'s word position
and mask as the model's bitmap word and bit (`flip_word`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

/-! ## Frames -/

theorem _root_.Blanc.Lift.UniswapV4.PoolManager.WorldKeeps.append {a : Address} {ks ks' : List U256} {W X Y : World}
    (h1 : WorldKeeps a ks W X) (h2 : WorldKeeps a ks' X Y) : WorldKeeps a (ks ++ ks') W Y :=
  liquidityKeeps_trans (h1.widen fun _ hk => List.mem_append_left _ hk)
    (h2.widen fun _ hk => List.mem_append_right _ hk)

theorem _root_.Blanc.Lift.UniswapV4.PoolManager.WorldKeeps.of_eq {a : Address} {ks : List U256} {W W' : World} (h : W' = W) :
    WorldKeeps a ks W W' := h ▸ WorldKeeps.refl a ks W

theorem _root_.Blanc.Lift.UniswapV4.PoolManager.FlipAt.keeps {a : Address} {flag base tick spacing : U256} {W W' : World}
    (h : FlipAt a flag base tick spacing W W') :
    WorldKeeps a (if flag = 0 then [] else [tickBitmapSlot base (flipWordPos tick spacing)]) W W' := by
  by_cases zero : flag = 0
  · rw [ite_eq_left zero]
    exact WorldKeeps.of_eq (h.1 zero)
  · rw [ite_eq_right zero]
    exact (h.2 zero).2.2

theorem _root_.Blanc.Lift.UniswapV4.PoolManager.ClearAt.keeps {a : Address} {pool : PoolKey} {flag tick : U256} {W W' : World}
    (h : ClearAt a pool flag tick W W') :
    WorldKeeps a (if flag = 0 then [] else
      [liquidityTickKey pool tick, liquidityTickKey pool tick + 1, liquidityTickKey pool tick + 2]) W W' := by
  by_cases zero : flag = 0
  · rw [ite_eq_left zero]
    exact WorldKeeps.of_eq (h.1 zero)
  · rw [ite_eq_right zero]
    exact (h.2 zero).2.2.2

theorem _root_.Blanc.Lift.UniswapV4.PoolManager.PositionLiquidityAt.keeps {a : Address} {slot d liq : U256} {W W' : World}
    (h : PositionLiquidityAt a slot d liq W W') : WorldKeeps a [slot] W W' := by
  by_cases zero : d = 0
  · exact WorldKeeps.of_eq (h.1 zero).2.2
  · exact (h.2 zero).2.2

theorem _root_.Blanc.Lift.UniswapV4.PoolManager.UpperOutsideAt.keeps {pool : PoolKey} {p : ModifyLiquidityParams} {W W' : World}
    (h : UpperOutsideAt pool p W W') :
    WorldKeeps manager [keccakBytes (tickPre pool p.tickUpper.toInt) + 1,
      keccakBytes (tickPre pool p.tickUpper.toInt) + 2] W W' := by
  by_cases c : (sget W manager (keccakBytes (tickPre pool p.tickUpper.toInt))).and mask128W = 0 ∧
      p.tickUpper.toInt ≤ tick W pool
  · exact (h.1 c).1
  · exact WorldKeeps.of_eq (h.2 c)

/-! ## Words read through `sload` -/

theorem sload_eq_sget (W : World) (n : Nat) : sload manager W n = (sget W manager (Nat.toU256 n)).toNat := rfl

/-- **A word kept by a frame**: a record word of a listed preimage that no written key names, under
hash separation, when every written key is a record word of a listed preimage. -/
theorem sload_kept_of_keeps {T : List Bytes} (apart : PreApart (T ++ constantPres)) {ks : List U256}
    {W W' : World} (h : WorldKeeps manager ks W W') {Q : Bytes → Nat → Prop}
    (hks : ∀ k ∈ ks, ∃ x ∈ T, ∃ j ∈ slotOffsets, Q x j ∧ k.toNat = hashSlot x j)
    {y : Bytes} (hy : y ∈ T) {i : Nat} (hi : i ∈ slotOffsets) (hq : ∀ x j, Q x j → x ≠ y ∨ j ≠ i) :
    sload manager W' (hashSlot y i) = sload manager W (hashSlot y i) := by
  rw [sload_eq_sget, sload_eq_sget]
  refine congrArg U256.toNat (h.storage _ fun mem => ?_)
  obtain ⟨x, hx, j, hj, q, e⟩ := hks _ mem
  rw [U256.toNat_toU256_of_lt (hashSlot_lt _ _)] at e
  obtain ⟨rfl, rfl⟩ := apart.1 _ (List.mem_append_left _ hy) _ (List.mem_append_left _ hx) _ hi _ hj e
  exact (hq _ _ q).elim (fun n => n rfl) (fun n => n rfl)

/-! ## The written keys as record words -/

theorem tickKey_toNat (pool : PoolKey) (tick u : U256) {j : Nat} (hu : u.toNat = j) :
    (keccakBytes (tickPre pool tick.toInt) + u).toNat = hashSlot (tickPre pool tick.toInt) j := by
  unfold hashSlot keccakN
  rw [U256.toNat_add, Nat.lowBits_eq, hu]
  rfl

theorem tickKey0_toNat (pool : PoolKey) (tick : U256) :
    (keccakBytes (tickPre pool tick.toInt)).toNat = hashSlot (tickPre pool tick.toInt) 0 := by
  rw [← tickKey_toNat pool tick 0 (j := 0) rfl, U256.add_zero]

theorem positionKey_toNat (pool : PoolKey) (owner : Address) (lo up salt u : U256) {j : Nat} (hj : j < 3)
    (hu : u.toNat = j) :
    (positionSlot (liftBase pool) owner lo up salt + u).toNat =
      hashSlot (positionPre (toPos pool owner lo up salt)) j := by
  have e : u = Nat.toU256 (⟨j, hj⟩ : Fin 3).val :=
    U256.toNat_inj _ _ (by rw [hu, U256.toNat_toU256_of_lt (by omega)])
  rw [e]
  exact positionWord_eq pool owner lo up salt ⟨j, hj⟩

theorem positionKey0_toNat (pool : PoolKey) (owner : Address) (lo up salt : U256) :
    (positionSlot (liftBase pool) owner lo up salt).toNat =
      hashSlot (positionPre (toPos pool owner lo up salt)) 0 := by
  rw [← positionKey_toNat pool owner lo up salt 0 (j := 0) (by decide) rfl, U256.add_zero]

theorem baseKey_toNat (pool : PoolKey) (u : U256) {j : Nat} (hj : j < 2 ^ 256) (hu : u.toNat = j) :
    (liftBase pool + u).toNat = hashSlot (poolPre pool) j := by
  have e : u = Nat.toU256 j := U256.toNat_inj _ _ (by rw [hu, U256.toNat_toU256_of_lt hj])
  rw [e, ← Blanc.Lift.UniswapV4.PoolManager.poolBase_add pool hj]
  exact Blanc.V4.Proof.poolBase_add pool j

theorem baseKey0_toNat (pool : PoolKey) : (liftBase pool).toNat = hashSlot (poolPre pool) 0 := by
  rw [← baseKey_toNat pool 0 (j := 0) (by decide) rfl, U256.add_zero]

/-! ## `flipTick`'s word and bit -/

/-- **`flipTick`'s word position and mask are the model's bitmap word and bit**: an aligned
`int24` tick over a spacing in `[1, 32767]` is `(256·w + b)·spacing` with `b < 256`, the word
position reads `w` (an `int16`), and the mask is `2^b`. -/
theorem flip_word {tick spacing : U256} {sp : Int}
    (hsp : ((Bytes.toU256 [2]).signextend spacing).toInt = sp) (one : 1 ≤ sp) (most : sp ≤ 32767)
    (low : -(2 : Int) ^ 23 ≤ tick.toInt) (high : tick.toInt < 2 ^ 23)
    (aligned : ((Bytes.toU256 [2]).signextend tick).smod ((Bytes.toU256 [2]).signextend spacing) = 0) :
    ∃ w : Int, ∃ b : Nat, b < 256 ∧ Blanc.CL.InI 16 w ∧ tick.toInt = (w * 256 + b) * sp ∧
      (flipWordPos tick spacing).toInt = w ∧ (flipMask tick spacing).toNat = 2 ^ b := by
  have two : Bytes.toU256 [2] = (2 : U256) := by decide
  have ht : ((Bytes.toU256 [2]).signextend tick).toInt = tick.toInt := by
    rw [two]; exact tickOf_val_of_range low high
  generalize hA : (Bytes.toU256 [2]).signextend tick = A at ht aligned
  generalize hB : (Bytes.toU256 [2]).signextend spacing = B at hsp aligned
  generalize hT : tick.toInt = t at ht low high ⊢
  have rem : t.tmod sp = 0 := by
    have e := congrArg U256.toInt aligned
    rw [U256.toInt_smod, ht, hsp, ite_eq_right (by omega), show (0 : U256).toInt = 0 by decide] at e
    exact e
  have hC : (flipCompressed tick spacing).toInt = t.tdiv sp := by
    unfold flipCompressed
    rw [hA, hB, U256.toInt_sdiv, ht, hsp, ite_eq_right (by omega)]
  generalize hq : t.tdiv sp = q at hC
  have split : t = q * sp := by
    have := Int.tdiv_mul_cancel_of_tmod_eq_zero rem
    rw [hq] at this
    exact this.symm
  have qBound : -(2 : Int) ^ 23 ≤ q ∧ q < 2 ^ 23 := by
    rw [split] at low high
    constructor
    · by_contra h
      have : q * sp ≤ q := by nlinarith
      omega
    · by_contra h
      have : q ≤ q * sp := by nlinarith
      omega
  have word : (flipWordPos tick spacing).toInt = q / 256 := by
    unfold flipWordPos
    rw [U256.toInt_arithmeticShiftRight, hC, Int.shiftRight_eq_div_pow]
    rfl
  generalize hCw : flipCompressed tick spacing = C at hC word
  have nat : (C.toNat : Int) % 256 = q % 256 := by
    have := U256.toNat_lt C
    unfold U256.toInt at hC
    split at hC <;> omega
  have bit : (C.and (Bytes.toU256 [255])).toNat = (q % 256).toNat := by
    rw [U256.toNat_and, show (Bytes.toU256 [255]).toNat = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
    omega
  refine ⟨q / 256, (q % 256).toNat, by omega, ⟨by norm_num only; omega, by norm_num only; omega⟩, ?_, ?_, ?_⟩
  · rw [split]
    congr 1
    omega
  · exact word
  · unfold flipMask
    rw [hCw, bit, U256.toNat_shiftLeft, show (Bytes.toU256 [1]).toNat = 1 by decide, Nat.shiftLeft_eq,
      Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]

/-! ## Packed tick words and flip flags -/

/-- A packed tick word reads back its gross (low 128 bits) and signed net (high 128 bits). -/
theorem packed_decode {g n : U256} (small : g.toNat < 2 ^ 128) (fits : Blanc.CL.InI 128 n.toInt) :
    ((g.and mask128W).or (n <<< 128)).toNat % 2 ^ 128 = g.toNat ∧
      (((g.and mask128W).or (n <<< 128)).arithmeticShiftRight 128).toInt = n.toInt := by
  let w := (g.and mask128W).or (n <<< 128)
  have shift : (n <<< 128).toNat = (n.toNat % 2 ^ 128) <<< 128 := by
    rw [U256.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  have packed : w.toNat = n.toNat % 2 ^ 128 * 2 ^ 128 + g.toNat := by
    unfold w
    rw [U256.toNat_or, toNat_and_mask128, Nat.mod_eq_of_lt small, shift, Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt small, Nat.shiftLeft_eq]
  have hi : bits w.toNat 128 128 = n.toNat % 2 ^ 128 := by unfold bits; rw [packed]; omega
  refine ⟨by rw [packed]; omega, ?_⟩
  change (w.arithmeticShiftRight 128).toInt = n.toInt
  rw [← wrapI128_high, hi, wrapI_eq_bmod (by decide), Int.natCast_mod]
  rw [Int.emod_bmod, bmod_toNat_eq n (by decide)]
  exact bmod_eq_self (k := 128) (by decide) fits.1 fits.2

theorem and_mask128_eq_zero_iff (x : U256) : x.and mask128W = 0 ↔ x.toNat % 2 ^ 128 = 0 := by
  rw [← toNat_and_mask128]
  exact ⟨fun h => by rw [h]; rfl, fun h => U256.toNat_inj _ _ (h.trans rfl)⟩

/-- **The flip flag** is set exactly when the gross liquidity changes between zero and nonzero. -/
theorem liquidityFlipWord_ne_zero_iff (before after : U256) :
    liquidityFlipWord before after ≠ 0 ↔
      ¬ (after.toNat % 2 ^ 128 = 0 ↔ before.toNat % 2 ^ 128 = 0) := by
  unfold liquidityFlipWord
  rw [U256.eqCheck_ne_zero_iff, U256.eqCheck_eq_zero_iff, ← and_mask128_eq_zero_iff,
    ← and_mask128_eq_zero_iff]
  generalize after.and mask128W = A
  generalize before.and mask128W = B
  unfold U256.eqCheck
  by_cases a : A = 0 <;> by_cases b : B = 0 <;> simp only [a, b, ite_true, ite_false, ne_eq,
    not_true_eq_false, not_false_eq_true, iff_true, iff_false, U256.one_ne_zero, U256.zero_ne_one]

/-! ## The pool's own record preimages apart -/

theorem hashSlot_offset_ne (P : Bytes) {i j : Nat} (hi : i < 8) (hj : j < 8) (h : i ≠ j) :
    hashSlot P i ≠ hashSlot P j := by
  unfold hashSlot
  omega

private theorem wordAt_intWord_pre (t : Int) (b : Nat) : wordAt (mapPre (intWord t) b) 0 = Blanc.CL.wrapU 256 t := by
  unfold mapPre intWord wordOf
  rw [wordAt_toBytes_append, U256.toNat_toU256_of_lt (Blanc.CL.wrapU_lt 256 t)]

private theorem intWord_pre_ne {t t' : Int} (lo : -(2 : Int) ^ 255 ≤ t) (hi : t < 2 ^ 255)
    (lo' : -(2 : Int) ^ 255 ≤ t') (hi' : t' < 2 ^ 255) (ne : t ≠ t') (b b' : Nat) :
    mapPre (intWord t) b ≠ mapPre (intWord t') b' := fun e => by
  have w := congrArg (wordAt · 0) e
  rw [wordAt_intWord_pre, wordAt_intWord_pre] at w
  have a := Blanc.CL.wrapU_emod 256 t
  have c := Blanc.CL.wrapU_emod 256 t'
  rw [w] at a
  omega

theorem tickPre_ne_of_ne {key : PoolKey} {t t' : Int} (wt : Blanc.CL.InI 24 t) (wt' : Blanc.CL.InI 24 t')
    (ne : t ≠ t') : tickPre key t ≠ tickPre key t' := by
  unfold Blanc.CL.InI at wt wt'
  norm_num only at wt wt'
  exact intWord_pre_ne (by omega) (by omega) (by omega) (by omega) ne _ _

theorem bitmapPre_ne_of_ne {key : PoolKey} {w w' : Int} (ww : Blanc.CL.InI 16 w) (ww' : Blanc.CL.InI 16 w')
    (ne : w ≠ w') : bitmapPre key w ≠ bitmapPre key w' := by
  unfold Blanc.CL.InI at ww ww'
  norm_num only at ww ww'
  exact intWord_pre_ne (by omega) (by omega) (by omega) (by omega) ne _ _

theorem tickPre_ne_bitmapPre (key : PoolKey) (t w : Int) : tickPre key t ≠ bitmapPre key w := fun e => by
  have := (preBase_tickPre key t).symm.trans ((congrArg (wordAt · 1) e).trans (preBase_bitmapPre key w))
  exact hashSlot_offset_ne _ (by decide) (by decide) (by decide) this

theorem tickPre_ne_positionPre (key : PoolKey) (t : Int) {p : Pos} (hp : p.key = key) :
    tickPre key t ≠ positionPre p := fun e => by
  have := (preBase_tickPre key t).symm.trans ((congrArg (wordAt · 1) e).trans (preBase_positionPre p))
  rw [hp] at this
  exact hashSlot_offset_ne _ (by decide) (by decide) (by decide) this

theorem bitmapPre_ne_positionPre (key : PoolKey) (w : Int) {p : Pos} (hp : p.key = key) :
    bitmapPre key w ≠ positionPre p := fun e => by
  have := (preBase_bitmapPre key w).symm.trans ((congrArg (wordAt · 1) e).trans (preBase_positionPre p))
  rw [hp] at this
  exact hashSlot_offset_ne _ (by decide) (by decide) (by decide) this

/-! ## Written keys named by listed records -/

/-- A written key is word `j` of a listed preimage satisfying `Q`. -/
def HashedBy (T : List Bytes) (Q : Bytes → Nat → Prop) (k : U256) : Prop :=
  ∃ x ∈ T, ∃ j ∈ slotOffsets, Q x j ∧ k.toNat = hashSlot x j

theorem HashedBy.mono {T : List Bytes} {Q Q' : Bytes → Nat → Prop} (h : ∀ x j, Q x j → Q' x j) {k : U256}
    (hk : HashedBy T Q k) : HashedBy T Q' k := by
  obtain ⟨x, hx, j, hj, q, e⟩ := hk
  exact ⟨x, hx, j, hj, h x j q, e⟩

theorem hashedBy_append {T : List Bytes} {Q : Bytes → Nat → Prop} {ks ks' : List U256}
    (h : ∀ k ∈ ks, HashedBy T Q k) (h' : ∀ k ∈ ks', HashedBy T Q k) : ∀ k ∈ ks ++ ks', HashedBy T Q k :=
  fun k hk => (List.mem_append.mp hk).elim (h k) (h' k)

theorem hashedBy_nil {T : List Bytes} {Q : Bytes → Nat → Prop} : ∀ k ∈ ([] : List U256), HashedBy T Q k :=
  fun _ hk => absurd hk List.not_mem_nil

/-- The three words of a listed tick record. -/
theorem tickKeys_hashed {T : List Bytes} (key : PoolKey) (tickW : U256) (seen : tickPre key tickW.toInt ∈ T) :
    ∀ k ∈ [keccakBytes (tickPre key tickW.toInt), keccakBytes (tickPre key tickW.toInt) + 1,
      keccakBytes (tickPre key tickW.toInt) + 2],
      HashedBy T (fun x j => x = tickPre key tickW.toInt ∧ j < 3) k := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · exact ⟨_, seen, 0, mem_slotOffsets (by decide), ⟨rfl, by decide⟩, tickKey0_toNat key tickW⟩
  · exact ⟨_, seen, 1, mem_slotOffsets (by decide), ⟨rfl, by decide⟩, tickKey_toNat key tickW 1 rfl⟩
  · exact ⟨_, seen, 2, mem_slotOffsets (by decide), ⟨rfl, by decide⟩, tickKey_toNat key tickW 2 rfl⟩

theorem hashedBy_sub {T : List Bytes} {Q : Bytes → Nat → Prop} {ks ks' : List U256}
    (h : ∀ k ∈ ks, HashedBy T Q k) (sub : ∀ k ∈ ks', k ∈ ks) : ∀ k ∈ ks', HashedBy T Q k :=
  fun k hk => h k (sub k hk)

/-- A conditional bitmap flip's key, when the flipped word is listed. -/
theorem flipKey_hashed {T : List Bytes} (key : PoolKey) {flag tickW spW : U256}
    (seen : flag ≠ 0 → bitmapPre key (flipWordPos tickW spW).toInt ∈ T) :
    ∀ k ∈ (if flag = 0 then [] else [tickBitmapSlot (liftBase key) (flipWordPos tickW spW)]),
      HashedBy T (fun x j => (∃ w, x = bitmapPre key w) ∧ j = 0) k := by
  by_cases zero : flag = 0
  · rw [ite_eq_left zero]; exact hashedBy_nil
  · rw [ite_eq_right zero]
    intro k hk
    rw [List.mem_singleton.mp hk]
    exact ⟨_, seen zero, 0, mem_slotOffsets (by decide), ⟨⟨_, rfl⟩, rfl⟩, tickBitmapSlot_eq key _⟩

end Blanc.V4.Proof
