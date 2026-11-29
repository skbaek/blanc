import Blanc.Uniswap.V4.Proof.ModifyLiquidityCharge

/-!
# `modifyLiquidity` after its tick updates: the position, the clears, the active liquidity

`positionTail_refinesOn`: from the masked store at the shared fee-growth-inside entry refining the
model's pool after `updateTicks` (`s1`), the walk from there to the delta join (the position's
liquidity step, the fees owed and the new snapshots, the conditional tick clears, the principal
amounts and the active liquidity) gives every intermediate value `modifyLiquidity_of` asks for,
the model's charge as the two checked sums the body posts, and the masked store at the join
refining the model's result.

The walk lists the position record's preimage (`posSeen`) and the packed position key it hashes
(`keySeen`); the masked store reads the record for a model key only when both are listed, and two
model keys with listed packed keys name distinct records (`posKey_eq_of_positionPre`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

section

variable {T : List Bytes} {key : PoolKey} {caller : Address} {lo up salt : U256}

theorem posLiq_sget (W : World) :
    positionLiquidity W (toPos key caller lo up salt) =
      (sget W manager (positionSlot (liftBase key) caller lo up salt)).toNat % 2 ^ 128 := by
  unfold positionLiquidity bits
  rw [sload_of_key (positionKey0_toNat key caller lo up salt), Nat.pow_zero, Nat.div_one]

theorem posLast_sget (W : World) (j : Fin 2) :
    positionLast W (toPos key caller lo up salt) j =
      (sget W manager (positionSlot (liftBase key) caller lo up salt + outKey j)).toNat := by
  unfold positionLast
  exact sload_of_key (positionKey_toNat key caller lo up salt (outKey j) (by omega) (outKey_toNat j))

theorem viewGlobal_eq {W : World} (base : poolPre key ∈ T) (j : Fin 2) :
    (poolStoreOn T W key).view.feeGrowthGlobal j = feeGrowthGlobal W key j := by
  unfold poolStoreOn viewOn Blanc.CL.PoolView.feeGrowthGlobal
  dsimp only
  by_cases h : j = 0
  · rw [ite_eq_left h, ite_eq_left base, h]
  · rw [ite_eq_right h, ite_eq_left base, show j = 1 by omega]

/-- **The growth inside the walk computes is the model's**, wrapped. -/
theorem inside_model {W : World} {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s) (base : poolPre key ∈ T)
    (lowSeen : tickPre key lo.toInt ∈ T) (upSeen : tickPre key up.toInt ∈ T)
    (widthL : Blanc.CL.InI 24 lo.toInt) (widthU : Blanc.CL.InI 24 up.toInt) (j : Fin 2) :
    (insideWord W manager (liftBase key) lo up (Nat.toU256 (1 + j.val))).toNat =
      Blanc.CL.wrapU 256 (s.insideU j lo.toInt up.toInt) := by
  unfold Blanc.CL.InI at widthL widthU
  norm_num only at widthL widthU
  have hl : ((tickOf lo : TickIndex) : Int) = lo.toInt := tickOf_val_of_range (by omega) (by omega)
  have hu : ((tickOf up : TickIndex) : Int) = up.toInt := tickOf_val_of_range (by omega) (by omega)
  rw [insideWord_toNat W key j hl hu]
  unfold feeGrowthInsideAt
  rw [hl, hu, ← R.inside j (by unfold Blanc.CL.InI; norm_num only; omega) (by unfold Blanc.CL.InI; norm_num only; omega),
    viewGlobal_eq base]
  unfold poolStoreOn viewOn
  dsimp only
  rw [ite_eq_left base, ite_eq_left lowSeen, ite_eq_left upSeen]

theorem toInt_eq_zero_iff (d : U256) : d = 0 ↔ d.toInt = 0 :=
  ⟨fun e => by rw [e]; rfl, fun e => Blanc.Lift.WordBits.U256.toInt_inj (e.trans (by decide))⟩

/-- **The position step and the fees owed are the model's** `positionUpdate` and `feeDelta`, from a
model pool the masked store at the step's start refines. -/
theorem positionStep_model {W Wn Wf : World} {s : Blanc.CL.Model.Pool Blanc.CL.Model.V4KeyW}
    {k : Blanc.CL.Model.V4KeyW} {d liq c0 c1 : U256}
    (R : Blanc.CL.Model.Refines (poolStoreOn T W key) s) (base : poolPre key ∈ T)
    (lowSeen : tickPre key lo.toInt ∈ T) (upSeen : tickPre key up.toInt ∈ T)
    (widthL : Blanc.CL.InI 24 lo.toInt) (widthU : Blanc.CL.InI 24 up.toInt)
    (posSeen : positionPre (toPos key caller lo up salt) ∈ T) (keySeen : (toPos key caller lo up salt).keyPre ∈ T)
    (hk : posOf key k = toPos key caller lo up salt)
    (step : PositionLiquidityAt manager (positionSlot (liftBase key) caller lo up salt) d liq W Wn)
    (fees : FeesOwedAt manager (positionSlot (liftBase key) caller lo up salt)
      ((sget W manager (positionSlot (liftBase key) caller lo up salt)).and mask128W)
      (insideWord W manager (liftBase key) lo up (Bytes.toU256 [1]))
      (insideWord W manager (liftBase key) lo up (Bytes.toU256 [2])) c0 c1 Wn Wf) :
    Blanc.CL.positionUpdate (s.pos k).liquidity d.toInt (Blanc.CL.wrapU 256 (s.insideU 0 lo.toInt up.toInt))
        (Blanc.CL.wrapU 256 (s.insideU 1 lo.toInt up.toInt)) (Blanc.CL.wrapU 256 (s.pos k).last0)
        (Blanc.CL.wrapU 256 (s.pos k).last1) =
      some ((if d = 0 then (s.pos k).liquidity else liq.toNat), c0.toNat, c1.toNat) ∧
    Blanc.CL.feeDelta c0.toNat c1.toNat = some ((c0.toNat : Int), (c1.toNat : Int)) ∧
    c0.toNat < 2 ^ 127 ∧ c1.toNat < 2 ^ 127 := by
  have posR := R.positionOn k (by rw [hk]; exact ⟨posSeen, keySeen⟩)
  rw [hk] at posR
  have hL : (sget W manager (positionSlot (liftBase key) caller lo up salt)).toNat % 2 ^ 128 = (s.pos k).liquidity := by
    rw [← posLiq_sget, posR.liquidity]
  have small : (s.pos k).liquidity < 2 ^ 128 := hL ▸ Nat.mod_lt _ (by decide)
  have hLw : ((sget W manager (positionSlot (liftBase key) caller lo up salt)).and mask128W).toNat =
      (s.pos k).liquidity := by rw [toNat_and_mask128, hL]
  have inside (j : Fin 2) (u : U256) (hu : u = Nat.toU256 (1 + j.val)) :
      (insideWord W manager (liftBase key) lo up u).toNat = Blanc.CL.wrapU 256 (s.insideU j lo.toInt up.toInt) := by
    rw [hu]; exact inside_model R base lowSeen upSeen widthL widthU j
  have last (j : Fin 2) :
      (sget Wn manager (positionSlot (liftBase key) caller lo up salt + outKey j)).toNat =
        Blanc.CL.wrapU 256 ((s.pos k).last j) := by
    have ne : positionSlot (liftBase key) caller lo up salt + outKey j ∉ [positionSlot (liftBase key) caller lo up salt] :=
      fun m => by
        have := congrArg U256.toNat (List.mem_singleton.mp m)
        rw [positionKey_toNat key caller lo up salt (outKey j) (by omega) (outKey_toNat j), positionKey0_toNat] at this
        exact hashSlot_offset_ne _ (by omega) (by decide) (by omega) this
    rw [step.keeps.storage _ ne, ← posLast_sget]
    unfold Blanc.CL.wrapU
    rw [← posR.last j]
    rfl
  obtain ⟨m0, m1, f0, f1, -, -, -⟩ := fees
  have o0 : outKey 0 = 1 := by decide
  have o1 : outKey 1 = 2 := by decide
  have l0 := last 0
  have l1 := last 1
  rw [o0] at l0
  rw [o1] at l1
  rw [toNat_sub_eq_subW, inside 0 _ (by decide), l0, hLw, Blanc.CL.mulDiv_feesOwed small, Option.some.injEq] at m0
  rw [toNat_sub_eq_subW, inside 1 _ (by decide), l1, hLw, Blanc.CL.mulDiv_feesOwed small, Option.some.injEq] at m1
  have p0 : (s.pos k).last 0 = (s.pos k).last0 := rfl
  have p1 : (s.pos k).last 1 = (s.pos k).last1 := rfl
  rw [p0] at m0
  rw [p1] at m1
  refine ⟨?_, ?_, f0, f1⟩
  · unfold Blanc.CL.positionUpdate
    dsimp only
    rw [m0, m1]
    by_cases zero : d = 0
    · have z := (toInt_eq_zero_iff d).mp zero
      obtain ⟨nonempty, -, -⟩ := step.1 zero
      have pos : (s.pos k).liquidity ≠ 0 := by
        rw [← hLw]; exact fun e => nonempty (U256.toNat_inj _ _ (e.trans rfl))
      rw [ite_eq_left z, ite_eq_right pos, ite_eq_left zero]
    · have nz : d.toInt ≠ 0 := fun e => zero ((toInt_eq_zero_iff d).mpr e)
      obtain ⟨add, -, -⟩ := step.2 zero
      rw [hL] at add
      rw [ite_eq_right nz, add, ite_eq_right zero]
      rfl
  · unfold Blanc.CL.feeDelta Blanc.CL.toInt128U
    rw [ite_eq_left f0, ite_eq_left f1]

end

/-! ## The tail's frame -/

/-- The keys the position step, the fees owed and the clears may write. -/
def tailKeys (key : PoolKey) (caller : Address) (p : ModifyLiquidityParams) : List U256 :=
  [positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt] ++
  ([positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt + 1,
    positionSlot (liftBase key) caller p.tickLower p.tickUpper p.salt + 2] ++
  ([keccakBytes (tickPre key p.tickLower.toInt), keccakBytes (tickPre key p.tickLower.toInt) + 1,
    keccakBytes (tickPre key p.tickLower.toInt) + 2] ++
  [keccakBytes (tickPre key p.tickUpper.toInt), keccakBytes (tickPre key p.tickUpper.toInt) + 1,
    keccakBytes (tickPre key p.tickUpper.toInt) + 2]))

/-- What the tail writes before the active liquidity: the position's record and both tick records. -/
def TailWrites (key : PoolKey) (caller : Address) (p : ModifyLiquidityParams) (x : Bytes) (j : Nat) : Prop :=
  (x = positionPre (toPos key caller p.tickLower p.tickUpper p.salt) ∧ j < 3) ∨
    ((x = tickPre key p.tickLower.toInt ∨ x = tickPre key p.tickUpper.toInt) ∧ j < 3)

theorem tailKeys_hashed {T : List Bytes} (key : PoolKey) (caller : Address) (p : ModifyLiquidityParams)
    (posSeen : positionPre (toPos key caller p.tickLower p.tickUpper p.salt) ∈ T)
    (lowSeen : tickPre key p.tickLower.toInt ∈ T) (upSeen : tickPre key p.tickUpper.toInt ∈ T) :
    ∀ k ∈ tailKeys key caller p, HashedBy T (TailWrites key caller p) k := by
  intro k hk
  unfold tailKeys at hk
  rcases List.mem_append.mp hk with hk | hk
  · rw [List.mem_singleton.mp hk]
    exact ⟨_, posSeen, 0, mem_slotOffsets (by decide), Or.inl ⟨rfl, by decide⟩, positionKey0_toNat _ _ _ _ _⟩
  rcases List.mem_append.mp hk with hk | hk
  · rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨_, posSeen, 1, mem_slotOffsets (by decide), Or.inl ⟨rfl, by decide⟩,
        positionKey_toNat _ _ _ _ _ 1 (by decide) rfl⟩
    · rw [List.mem_singleton.mp hk]
      exact ⟨_, posSeen, 2, mem_slotOffsets (by decide), Or.inl ⟨rfl, by decide⟩,
        positionKey_toNat _ _ _ _ _ 2 (by decide) rfl⟩
  rcases List.mem_append.mp hk with hk | hk
  · exact (tickKeys_hashed key p.tickLower lowSeen k hk).mono fun _ _ q => Or.inr ⟨Or.inl q.1, q.2⟩
  · exact (tickKeys_hashed key p.tickUpper upSeen k hk).mono fun _ _ q => Or.inr ⟨Or.inr q.1, q.2⟩

theorem liquidityKey_hashed {T : List Bytes} (key : PoolKey) (base : poolPre key ∈ T) :
    ∀ k ∈ [liftBase key + 3], HashedBy T (fun x j => x = poolPre key ∧ j = 3) k := fun k hk => by
  rw [List.mem_singleton.mp hk]
  exact ⟨_, base, 3, mem_slotOffsets (by decide), ⟨rfl, rfl⟩, baseKey_toNat key 3 (by decide) rfl⟩

/-- **A conditional clear against the masked records**: the flagged tick reads the cleared record,
every other listed tick keeps its record. -/
theorem _root_.Blanc.Lift.UniswapV4.PoolManager.ClearAt.tickInfo_of {T : List Bytes}
    (apart : PreApart (T ++ constantPres)) {key : PoolKey} {flag tickW : U256}
    {W W' : World} (h : ClearAt manager key flag tickW W W') (seen : tickPre key tickW.toInt ∈ T)
    (width : Blanc.CL.InI 24 tickW.toInt) {t : Int} (tw : Blanc.CL.InI 24 t) (listed : tickPre key t ∈ T) :
    tickInfo W' key t = if flag ≠ 0 ∧ t = tickW.toInt then default else tickInfo W key t := by
  by_cases zero : flag = 0
  · rw [ite_eq_right (fun c => c.1 zero), h.kept zero]
  by_cases same : t = tickW.toInt
  · subst same
    rw [ite_eq_left ⟨zero, rfl⟩, h.tickInfo zero]
  rw [ite_eq_right (fun c => same c.2)]
  have keeps := h.keeps
  rw [ite_eq_right zero] at keeps
  have kept : ∀ j < 8, sload manager W' (hashSlot (tickPre key t) j) = sload manager W (hashSlot (tickPre key t) j) :=
    fun j hj => sload_kept_of_keeps apart keeps (tickKeys_hashed key tickW seen) listed (mem_slotOffsets hj)
      fun x j' q => by obtain ⟨rfl, -⟩ := q; exact Or.inl (tickPre_ne_of_ne width tw (Ne.symm same))
  unfold tickInfo
  rw [kept 0 (by decide), kept 1 (by decide), kept 2 (by decide)]

end Blanc.V4.Proof
