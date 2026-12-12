import Blanc.Composition.Uniswap.V4.Proof.WithdrawalExact
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalModifyCalldata
import Blanc.Composition.Uniswap.V4.Proof.IntegrityInterface
import Blanc.Composition.Uniswap.V4.Headline.Withdrawal

/-!
# T3: the final liquidity word, the position identity and the subscriber byte

Goal `blanc-uniswap-line-v1`, piece T3 of the withdrawal join. `WithdrawnIn` parts 4, 5 and 6 read
the position at the world the removal starts in (`W`), the world it returns in (`A`, which is the
world the callback resumes in, `withdrawalCallback_removal_after`), and the world the request's call
returns in (`w'`). This module reduces the three facts to word-level transport between those
worlds, and composes them.

* `Lp.RecordFlagKept ref t w`: the position manager's words of token `t` as at `ref`: the record
  word above its flag byte and the three filed key words (`RecordKept`, the carry's grain), and the
  flag byte itself (bits 0 to 7, which `RecordKept` leaves out on purpose).
* `Lp.PositionKept ref t w`: that, and the low 128 bits of the manager's word for the position
  `Lp.position ref t` (its liquidity).

Both are preorders (`refl`, `trans`) and read only the state, so a transient write (the take's
posted debit, the locks) keeps them (`of_state`). `RecordKept` fixes the named position
(`Lp.position_eq_of_recordKept`): the tick range and pool id prefix are bits of the record above
the flag byte, and the filed key is read at the slots `RecordKept` names.

`withdrawalEndpoints_of_kept` composes: from `Lp.RemovedExactly` at `A`, no subscriber at `W`, the
position manager's words kept by the removal (`W` to `A`), the position kept from `A` to `w'`, and
both ticks still referenced at `A` when liquidity remains, it concludes the body of the join's
`Lp.WithdrawalEndpoints`.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Proof

/-! ## The words carried -/

/-- **The position manager's words of token `t` are as at `ref`**: the record word above its flag
byte and the three filed key words (`RecordKept`), and the flag byte. -/
def Lp.RecordFlagKept (ref : World) (t : U256) (w : World) : Prop :=
  RecordKept ref t w ∧ bits (Posm.info w t) 0 8 = bits (Posm.info ref t) 0 8

/-- **Position `t` is kept as at `ref`**: the position manager's words of `t` (`Lp.RecordFlagKept`)
and the liquidity the manager records for the position `t` names at `ref`. -/
def Lp.PositionKept (ref : World) (t : U256) (w : World) : Prop :=
  positionLiquidity w (Lp.position ref t) = positionLiquidity ref (Lp.position ref t) ∧
    Lp.RecordFlagKept ref t w

/-- **Both ticks of the position `t` names at `W` are still referenced at `after`**: neither
record was cleared, so the growth inside the range reads after as at `W`
(`Lp.RemovedExactly.growthKept`). -/
def Lp.TicksLive (W : World) (t : U256) (after : World) : Prop :=
  (tickInfo after (Lp.poolKey W t) (Lp.position W t).lo).liquidityGross ≠ 0 ∧
    (tickInfo after (Lp.poolKey W t) (Lp.position W t).hi).liquidityGross ≠ 0

/-! ## Bits above the flag byte -/

private theorem div_eq_of_div8 {x y : Nat} (h : x / 2 ^ 8 = y / 2 ^ 8) (k : Nat) :
    x / 2 ^ (8 + k) = y / 2 ^ (8 + k) := by
  rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

private theorem bits_eq_of_div8 {x y : Nat} (h : x / 2 ^ 8 = y / 2 ^ 8) (k n : Nat) :
    bits x (8 + k) n = bits y (8 + k) n := by
  unfold bits
  rw [div_eq_of_div8 h k]

/-- The filed key slots, read at the same id prefix. -/
private theorem filedSlot_succ (ref : World) (t : U256) (j : Nat) :
    (filedSlot ref t 0 + j) % 2 ^ 256 = filedSlot ref t j := by
  unfold filedSlot hashSlot
  rw [Nat.add_zero, Nat.mod_add_mod]

/-- **`RecordKept` fixes the position**: the pool key filed under the record's id prefix, the
tick range and the salt all read at `w` as at `ref`. -/
theorem Lp.position_eq_of_recordKept {ref w : World} {t : U256} (kept : RecordKept ref t w) :
    Lp.position w t = Lp.position ref t := by
  obtain ⟨info, filed⟩ := kept
  have pre : bits (Posm.info w t) 56 200 = bits (Posm.info ref t) 56 200 :=
    bits_eq_of_div8 info 48 200
  have lo : bits (Posm.info w t) 8 24 = bits (Posm.info ref t) 8 24 := bits_eq_of_div8 info 0 24
  have hi : bits (Posm.info w t) 32 24 = bits (Posm.info ref t) 32 24 := bits_eq_of_div8 info 24 24
  have word (j : Nat) (hj : j < 3) :
      sload Posm.addr w ((filedSlot ref t 0 + j) % 2 ^ 256) =
        sload Posm.addr ref ((filedSlot ref t 0 + j) % 2 ^ 256) := by
    rw [filedSlot_succ]; exact filed j hj
  have word0 : sload Posm.addr w (filedSlot ref t 0) = sload Posm.addr ref (filedSlot ref t 0) :=
    filed 0 (by decide)
  have key : Lp.poolKey w t = Lp.poolKey ref t := by
    unfold Lp.poolKey filedUnder
    rw [pre]
    change ({ currency0 := wordAddr (sload Posm.addr w (filedSlot ref t 0))
              currency1 := wordAddr (sload Posm.addr w ((filedSlot ref t 0 + 1) % 2 ^ 256))
              fee := ⟨bits (sload Posm.addr w ((filedSlot ref t 0 + 1) % 2 ^ 256)) 160 24,
                Nat.mod_lt _ (Nat.two_pow_pos 24)⟩
              tickSpacing := TickIndex.ofInt (Blanc.CL.wrapI 24
                (bits (sload Posm.addr w ((filedSlot ref t 0 + 1) % 2 ^ 256)) 184 24))
              hooks := wordAddr (sload Posm.addr w ((filedSlot ref t 0 + 2) % 2 ^ 256)) } : PoolKey) =
      { currency0 := wordAddr (sload Posm.addr ref (filedSlot ref t 0))
        currency1 := wordAddr (sload Posm.addr ref ((filedSlot ref t 0 + 1) % 2 ^ 256))
        fee := ⟨bits (sload Posm.addr ref ((filedSlot ref t 0 + 1) % 2 ^ 256)) 160 24,
          Nat.mod_lt _ (Nat.two_pow_pos 24)⟩
        tickSpacing := TickIndex.ofInt (Blanc.CL.wrapI 24
          (bits (sload Posm.addr ref ((filedSlot ref t 0 + 1) % 2 ^ 256)) 184 24))
        hooks := wordAddr (sload Posm.addr ref ((filedSlot ref t 0 + 2) % 2 ^ 256)) }
    rw [word0, word 1 (by decide), word 2 (by decide)]
  unfold Lp.position Posm.decodePosition
  rw [key, lo, hi]

/-! ## The preorders -/

theorem RecordKept.refl' (ref : World) (t : U256) : RecordKept ref t ref := ⟨rfl, fun _ _ => rfl⟩

/-- The filed key slots depend on the record only above its flag byte. -/
private theorem filedSlot_eq_of_info {a b : World} {t : U256} (h : Posm.info b t / 2 ^ 8 = Posm.info a t / 2 ^ 8)
    (j : Nat) : filedSlot b t j = filedSlot a t j := by
  unfold filedSlot Posm.poolKeyPre
  rw [bits_eq_of_div8 h 48 200]

theorem RecordKept.trans' {a b c : World} {t : U256} (ab : RecordKept a t b) (bc : RecordKept b t c) :
    RecordKept a t c := by
  obtain ⟨i1, f1⟩ := ab
  obtain ⟨i2, f2⟩ := bc
  refine ⟨i2.trans i1, fun j hj => ?_⟩
  have := f2 j hj
  rw [filedSlot_eq_of_info i1] at this
  exact this.trans (f1 j hj)

theorem Lp.RecordFlagKept.refl (ref : World) (t : U256) : Lp.RecordFlagKept ref t ref :=
  ⟨RecordKept.refl' ref t, rfl⟩

theorem Lp.RecordFlagKept.trans {a b c : World} {t : U256} (ab : Lp.RecordFlagKept a t b)
    (bc : Lp.RecordFlagKept b t c) : Lp.RecordFlagKept a t c :=
  ⟨RecordKept.trans' ab.1 bc.1, bc.2.trans ab.2⟩

theorem Lp.PositionKept.refl (ref : World) (t : U256) : Lp.PositionKept ref t ref :=
  ⟨rfl, Lp.RecordFlagKept.refl ref t⟩

theorem Lp.PositionKept.trans {a b c : World} {t : U256} (ab : Lp.PositionKept a t b)
    (bc : Lp.PositionKept b t c) : Lp.PositionKept a t c := by
  have same := Lp.position_eq_of_recordKept ab.2.1
  refine ⟨?_, ab.2.trans bc.2⟩
  have := bc.1
  rw [same] at this
  exact this.trans ab.1

/-! ## Only the state is read -/

theorem Lp.RecordFlagKept.of_state {ref w w2 : World} {t : U256} (same : w2.state = w.state)
    (kept : Lp.RecordFlagKept ref t w) : Lp.RecordFlagKept ref t w2 := by
  obtain ⟨⟨i, f⟩, flag⟩ := kept
  refine ⟨⟨?_, fun j hj => ?_⟩, ?_⟩
  · unfold Posm.info sload at i ⊢; rw [same]; exact i
  · have := f j hj; unfold sload at this ⊢; rw [same]; exact this
  · unfold Posm.info sload at flag ⊢; rw [same]; exact flag

theorem Lp.PositionKept.of_state {ref w w2 : World} {t : U256} (same : w2.state = w.state)
    (kept : Lp.PositionKept ref t w) : Lp.PositionKept ref t w2 := by
  refine ⟨?_, kept.2.of_state same⟩
  have := kept.1
  unfold positionLiquidity sload at this ⊢
  rw [same]; exact this

/-- A changed reference with the same state names the same words. -/
theorem Lp.PositionKept.of_ref_state {ref ref2 w : World} {t : U256} (same : ref2.state = ref.state)
    (kept : Lp.PositionKept ref t w) : Lp.PositionKept ref2 t w := by
  have back : Lp.PositionKept ref2 t ref := Lp.PositionKept.of_state same.symm (Lp.PositionKept.refl ref2 t)
  exact (Lp.PositionKept.trans back kept)

/-- The take's posted debit is a transient write: the carried words are kept across it. -/
theorem Lp.PositionKept.takePosted {ref w : World} {t : U256} {a : Address} {key : U256}
    (kept : Lp.PositionKept ref t w) :
    Lp.PositionKept ref t (Blanc.Lift.UniswapV4.PoolManager.GasUnlock.takePostedWorld w a key) := by
  have same : (Blanc.Lift.UniswapV4.PoolManager.GasUnlock.takePostedWorld w a key).state = w.state := by
    unfold Blanc.Lift.UniswapV4.PoolManager.GasUnlock.takePostedWorld Blanc.Lift.tstoreWorld
    exact Eq.refl _
  exact Lp.PositionKept.of_state same kept

/-- The callback is entered with only the two locks written. -/
theorem Lp.hasSubscriber_callbackWorld (W : World) (a : Address) (t : U256) :
    Lp.hasSubscriber (Lp.callbackWorld W a) t = Lp.hasSubscriber W t := by
  unfold Lp.hasSubscriber Posm.info sload
  rw [Lp.callbackWorld_state]

/-- **No subscriber where the withdrawal starts**, from the request walk's own premise: the flag
byte of the record word the walk reads (`Lp.vals`) is zero. -/
theorem Lp.hasSubscriber_of_flag {W : World} {a : Address} {t : U256} {x : Nat}
    (flag : U256.and 0xff (Lp.vals W a t x).info = 0) : Lp.hasSubscriber W t = false := by
  have h0 : (U256.and 0xff (Lp.vals W a t x).info).toNat = 0 := by rw [flag]; rfl
  have mask : (0xff : U256).toNat = 2 ^ 8 - 1 := rfl
  rw [U256.toNat_and, mask, Nat.land_comm, Nat.and_two_pow_sub_one_eq_mod] at h0
  have e : Posm.info W t = (Lp.vals W a t x).info.toNat := Posm.info_eq W t
  unfold Lp.hasSubscriber bits
  rw [e, Nat.pow_zero, Nat.div_one, h0]
  decide

/-! ## The readings at the final world -/

/-- **The liquidity at `w`** is the manager's word for the position as named at `ref`. -/
theorem Lp.liquidity_of_positionKept {ref w : World} {t : U256} (kept : Lp.PositionKept ref t w) :
    Lp.liquidity w t = Lp.liquidity ref t := by
  unfold Lp.liquidity
  rw [Lp.position_eq_of_recordKept kept.2.1]
  exact kept.1

theorem Lp.hasSubscriber_of_recordFlagKept {ref w : World} {t : U256} (kept : Lp.RecordFlagKept ref t w) :
    Lp.hasSubscriber w t = Lp.hasSubscriber ref t := by
  unfold Lp.hasSubscriber
  rw [kept.2]

/-- **Fees count afresh from the removal** when both ticks are still referenced where it returns. -/
theorem feesCountAfresh_of_removedExactly {removal : CallMade} {t : U256} {x : Nat}
    (removed : Lp.RemovedExactly removal.call.start t x removal.after)
    (live : Lp.TicksLive removal.call.start t removal.after) : FeesCountAfresh removal t := by
  dsimp only [FeesCountAfresh]
  intro side
  exact (removed.snapshot side.idx).trans (removed.growthKept live.1 live.2 side.idx).symm

/-! ## The composition -/

/-- **What T3 still takes**, for a removal and the world `w'` the request's call returns in:

1. `unsubscribed`: the token has no subscriber where the removal starts;
2. `removalKeeps`: the removal (a manager call that makes no call) leaves the position manager's
   words of the token as they were;
3. `payoutKeeps`: from where the removal returns to `w'` (both payments, their zero-credit skips,
   the callback's return, the manager's `unlock` return and the request's return), the position
   the token names at the removal's return is kept: its liquidity word and the position manager's
   words;
4. `ticksLive`: if liquidity remains, neither tick of the range was cleared by the removal. -/
def Lp.WithdrawalKeeps (t : U256) (x : Nat) (removal : CallMade) (w' : World) : Prop :=
  Lp.hasSubscriber removal.call.start t = false ∧
    Lp.RecordFlagKept removal.call.start t removal.after ∧
    Lp.PositionKept removal.after t w' ∧
    (x < Lp.liquidity removal.call.start t → Lp.TicksLive removal.call.start t removal.after)

/-- **T3, composed.** From the exact removal and `Lp.WithdrawalKeeps`, the three endpoint facts
of `WithdrawnIn` (parts 4 to 6): the body of the join's `Lp.WithdrawalEndpoints held ask removal w'`. -/
theorem withdrawalEndpoints_of_kept {held : Holding} {ask : Ask} {removal : CallMade} {w' : World}
    (removed : Lp.RemovedExactly removal.call.start held.t ask.amount removal.after)
    (keeps : Lp.WithdrawalKeeps held.t ask.amount removal w') :
    (ask.amount < Lp.liquidity removal.call.start held.t → FeesCountAfresh removal held.t) ∧
      Lp.liquidity w' held.t = Lp.liquidity removal.call.start held.t - ask.amount ∧
      Lp.hasSubscriber w' held.t = false := by
  obtain ⟨unsubscribed, removalKeeps, payoutKeeps, ticksLive⟩ := keeps
  refine ⟨fun remains => feesCountAfresh_of_removedExactly removed (ticksLive remains), ?_, ?_⟩
  · have atAfter : Lp.liquidity removal.after held.t =
        positionLiquidity removal.after (Lp.position removal.call.start held.t) := by
      unfold Lp.liquidity
      rw [Lp.position_eq_of_recordKept removalKeeps.1]
    rw [Lp.liquidity_of_positionKept payoutKeeps, atAfter]
    exact removed.liquidity
  · rw [Lp.hasSubscriber_of_recordFlagKept payoutKeeps.2, Lp.hasSubscriber_of_recordFlagKept removalKeeps]
    exact unsubscribed

end Blanc.V4.Headline
