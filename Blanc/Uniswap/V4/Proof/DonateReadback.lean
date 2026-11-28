import Blanc.Lift.UniswapV4.PoolManager.DonateBodyGrowth
import Blanc.Uniswap.V4.Proof.Interface

/-! Read the deployed donation body's two storage writes through the frozen pool view. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift.UniswapV4.PoolManager

private theorem donation_tick_pre_ne {S : List Bytes} {key : V4.PoolKey}
    (hA : PreApart S) (hp : poolPre key ∈ S) (t : Int) :
    tickPre key t ≠ poolPre key := by
  intro he
  unfold tickPre poolPre mapPre at he
  have hw := (List.append_inj he (by simp only [intWord, wordOf, U256.length_toBytes])).2
  have hn := congrArg (fun b : Bytes => (Bytes.toU256 b).toNat) hw
  unfold wordOf at hn
  rw [U256.toU256_toBytes, U256.toU256_toBytes, U256.toNat_toU256_of_lt
    (Nat.mod_lt _ (by decide)), show (Nat.toU256 6).toNat = 6 by decide] at hn
  have hbase : poolBase key < 2 ^ 256 := Nat.mod_lt _ (by decide)
  have hbad : poolBase key = 2 := by omega
  exact hA.2 _ hp 0 (mem_slotOffsets_of_lt (by decide)) 2 (by decide) hbad

private theorem donation_base_offset_toNat (key : V4.PoolKey) {i : Nat} (hi : i < 2 ^ 256) :
    (liftBase key + Nat.toU256 i).toNat = hashSlot (poolPre key) i := by
  rw [← poolBase_add _ hi]
  unfold poolBase hashSlot
  rw [Nat.add_zero, Nat.mod_add_mod]

private theorem donation_tick_slot_ne {S : List Bytes} {key : V4.PoolKey} {t : Int}
    (hA : PreApart S) (hp : poolPre key ∈ S) (ht : tickPre key t ∈ S)
    {j i : Nat} (hj : j < 3) (hi : i < 3) :
    Nat.toU256 (hashSlot (tickPre key t) j) ≠ liftBase key + Nat.toU256 i := by
  intro he
  have hn := congrArg U256.toNat he
  have hb : hashSlot (tickPre key t) j < 2 ^ 256 := Nat.mod_lt _ (by decide)
  rw [U256.toNat_toU256_of_lt hb, donation_base_offset_toNat _ (by omega)] at hn
  exact donation_tick_pre_ne hA hp t (hA.1 _ ht _ hp _
    (mem_slotOffsets_of_lt (by omega)) _ (mem_slotOffsets_of_lt (by omega)) hn).1

private theorem donation_base_ne_offset (base : U256) {i : Nat} (h : 0 < i) (hi : i < 3) :
    base ≠ base + Nat.toU256 i := by
  intro he
  have hn := congrArg U256.toNat he
  rw [toNat_add_toU256 _ (by omega)] at hn
  have hb := U256.toNat_lt base
  omega

/-- Exact body readback gives the credit, wrapped growth, stored tick, and all the observed
tick records of the calldata pool. -/
theorem donation_growth_readback {S : List Bytes} {key : V4.PoolKey} {before after : World}
    {a₀ a₁ : U256} (hA : PreApart S) (hp : poolPre key ∈ S)
    (h₀ : a₀.toNat < 2 ^ 127) (h₁ : a₁.toNat < 2 ^ 127)
    (hL : ((sget before manager (liftBase key + 3)).and mask128W) ≠ 0)
    (h : DonationGrowth manager (liftBase key) a₀ a₁
      ((sget before manager (liftBase key + 3)).and mask128W) before after)
    (i : Fin 2) :
    ∃ cr, Blanc.CL.donateCredit (poolView before key) a₀.toNat a₁.toNat i = some cr ∧
      (poolView after key).feeGrowthGlobal i =
        ((poolView before key).feeGrowthGlobal i + cr.growth) % 2 ^ 256 ∧
      (poolView after key).tick = (poolView before key).tick ∧
      ∀ t, tickPre key t ∈ S → (poolView after key).ticks t = (poolView before key).ticks t := by
  let L := (sget before manager (liftBase key + 3)).and mask128W
  have hv : (poolView before key).liquidity = L.toNat := liquidity_eq _ _
  have htick : (poolView after key).tick = (poolView before key).tick := by
    have h0 := h.other (liftBase key) (donation_base_ne_offset _ (i := 1) (by decide) (by decide))
      (donation_base_ne_offset _ (i := 2) (by decide) (by decide))
    change liftWord after (liftBase key) = liftWord before (liftBase key) at h0
    simp only [poolView]
    rw [tick_eq, tick_eq, h0]
  have hticks (t : Int) (ht : tickPre key t ∈ S) :
      (poolView after key).ticks t = (poolView before key).ticks t := by
    have hword (j : Nat) (hj : j < 3) :
        sload manager after (hashSlot (tickPre key t) j) = sload manager before (hashSlot (tickPre key t) j) :=
      congrArg U256.toNat (h.other _ (donation_tick_slot_ne hA hp ht hj (i := 1) (by decide))
        (donation_tick_slot_ne hA hp ht hj (i := 2) (by decide)))
    simp only [poolView]
    unfold tickInfo
    rw [hword 0 (by decide), hword 1 (by decide), hword 2 (by decide)]
  refine ⟨_, donate_credit_word hL hv h₀ h₁ i, ?_, htick, hticks⟩
  have hi : i = 0 ∨ i = 1 := by
    have h : i.val = 0 ∨ i.val = 1 := by have := i.isLt; omega
    exact h.elim (fun h => .inl (Fin.ext h)) (fun h => .inr (Fin.ext h))
  rcases hi with rfl | rfl
  · simp only [Blanc.CL.PoolView.feeGrowthGlobal, poolView, ite_true]
    rw [feeGrowthGlobal_eq after key 0, feeGrowthGlobal_eq before key 0]
    change (sget after manager (liftBase key + 1)).toNat =
      ((sget before manager (liftBase key + 1)).toNat + ((a₀ <<< 128) / L).toNat) % 2 ^ 256
    rw [h.first, Blanc.Lift.WordBits.toNat_add_lt]
  · have hn : (1 : Fin 2) ≠ 0 := by decide
    simp only [Blanc.CL.PoolView.feeGrowthGlobal, hn, ↓reduceIte, poolView]
    rw [feeGrowthGlobal_eq after key 1, feeGrowthGlobal_eq before key 1]
    change (sget after manager (liftBase key + 2)).toNat =
      ((sget before manager (liftBase key + 2)).toNat + ((a₁ <<< 128) / L).toNat) % 2 ^ 256
    rw [h.second, Blanc.Lift.WordBits.toNat_add_lt]

end Blanc.V4.Proof
