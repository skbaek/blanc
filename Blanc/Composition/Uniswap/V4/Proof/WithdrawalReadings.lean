import Blanc.Composition.Uniswap.V4.Proof.WithdrawalExactReads
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalExactOwed

/-!
# The words of a withdrawal's `modifyLiquidity` frame, in the statements' vocabulary

The gas walk of the withdrawal's `modifyLiquidity` call states its conditions over the frame's own
words: the pool slot it hashes from its call data, the two sign-extended ticks, the position
record's slot, and the storage words it reads there. The token supplies the key, tick range and salt.
The caller supplies the owner in the position slot. The deployed position manager is the
default caller for the withdrawal proofs. This module states the
dictionary between the two once, for the proofs that read the walk's world back
(`WithdrawalExact.lean`, `WithdrawalExactZero.lean`) and those that derive the walk's conditions
from the books (`WithdrawalBooksCore.lean`, `WithdrawalBooksZero.lean`).

* `Lp.ModifyWords`, `Lp.modifyWords`: the frame's call-data words and its pool slot, as the token's
  position names them.
* `Lp.ModifyWords.liquidity_eq`, `last0_eq`, `last1_eq`, `growth_eq`, `price`: the statements'
  readers of a position and of its pool, as storage words of the frame's account.
* `Lp.ModifyWords.sget_tickFlagsWorld`, `sget_cleared`: the record's words read through the
  walk's tick updates and through its storage writes, when the removal's words are apart
  (`Lp.WordsApart`).
* `Lp.FeeReads`, `Lp.ModifyWords.feeReads_at`, `feeReads_ticks`: the liquidity word, the two
  growth-inside words and the two checkpoints a removal computes its fees from, read as the
  token's liquidity and the fees owed to it.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager (intW)
open Blanc.Lift.UniswapV4.PoolManager.GasModify
open Blanc.Lift.UniswapV4.PositionManager.GasCallback

/-! ### The words -/

/-- The manager caller's position with the token's pool, ticks and salt. -/
abbrev Lp.positionFor (W : World) (t : U256) (o : Address) : Pos :=
  { Lp.position W t with owner := o }

/-- Fees for this owner on a specified side, using its checkpoint and liquidity. -/
def Lp.feesFor (W : World) (t : U256) (o : Address) (i : Fin 2) : Nat :=
  let p := Lp.positionFor W t o
  Blanc.CL.feesOwed (feeGrowthInsideAt W p.key i p.lo p.hi) (positionLast W p i)
    (positionLiquidity W p)

/-- Principal for the amount removed plus fees at the manager caller's checkpoint. -/
def Lp.owedFor (W : World) (t : U256) (o : Address) (x : Nat) (i : Fin 2) : Nat :=
  Lp.principal W t x i + Lp.feesFor W t o i

/-- **The thirteen storage words a removal reads and writes for the token's position**: the pool
record's first four (price and tick, the two global fee growths, the active liquidity), the three
of each tick's record, and the three of the position's record. -/
def Lp.recordWords (W : World) (t : U256) (o : Address) : List U256 :=
  let p := Lp.positionFor W t o
  let base := PoolManager.liftBase p.key
  let tl := PoolManager.tickSlot base (intW p.lo.val)
  let tu := PoolManager.tickSlot base (intW p.hi.val)
  let slot := PoolManager.positionSlot base p.owner (intW p.lo.val) (intW p.hi.val) t
  [base, base + 1, base + 2, base + 3, tl, tl + 1, tl + 2, tu, tu + 1, tu + 2,
    slot, slot + 1, slot + 2]

/-- The bitmap word `flipTick` writes for a tick of the token's pool. -/
def Lp.bitmapWord (W : World) (t : U256) (tick : TickIndex) : U256 :=
  PoolManager.tickBitmapSlot (PoolManager.liftBase (Lp.poolKey W t))
    (PoolManager.flipWordPos (intW tick.val) (intW (Lp.poolKey W t).tickSpacing.val))

/-- **The removal's words are apart**: the thirteen record words are distinct, and the bitmap word
of either tick of the range is none of them. -/
structure Lp.WordsApart (W : World) (t : U256) (o : Address := Posm.addr) : Prop where
  records : (Lp.recordWords W t o).Nodup
  lower : Lp.bitmapWord W t (Lp.position W t).lo ∉ Lp.recordWords W t o
  upper : Lp.bitmapWord W t (Lp.position W t).hi ∉ Lp.recordWords W t o

/-! ### The frame's words -/

/-- The position record's slot, as the manager's `modifyLiquidity` frame computes it from its call
data. -/
abbrev Lp.frameSlot (C : CallContext) : U256 :=
  PoolManager.positionSlot (poolSlot C) C.caller (U256.signextend 2 (cw C 0xa4))
    (U256.signextend 2 (cw C 0xc4)) (cw C 0x104)

/-- The thirteen record words (`Lp.recordWords`), as the frame computes them, in the same
order. -/
abbrev Lp.frameWords (C : CallContext) : List U256 :=
  [poolSlot C, poolSlot C + 1, poolSlot C + 2, poolSlot C + 3,
    PoolManager.tickSlot (poolSlot C) (U256.signextend 2 (cw C 0xa4)),
    PoolManager.tickSlot (poolSlot C) (U256.signextend 2 (cw C 0xa4)) + 1,
    PoolManager.tickSlot (poolSlot C) (U256.signextend 2 (cw C 0xa4)) + 2,
    PoolManager.tickSlot (poolSlot C) (U256.signextend 2 (cw C 0xc4)),
    PoolManager.tickSlot (poolSlot C) (U256.signextend 2 (cw C 0xc4)) + 1,
    PoolManager.tickSlot (poolSlot C) (U256.signextend 2 (cw C 0xc4)) + 2,
    Lp.frameSlot C, Lp.frameSlot C + 1, Lp.frameSlot C + 2]

/-- The pool slot the frame computes is the token's pool's. -/
theorem Lp.modify_poolSlot {ctx : CallContext} {W : World} {t : U256} {x : Nat}
    (hcd : ctx.calldata = Lp.modifyCalldata W t x) :
    poolSlot ctx = PoolManager.liftBase (Lp.poolKey W t) := by
  change keccakTwoWords
    (hash5 (cw ctx 0x4) (cw ctx 0x24) (cw ctx 0x44) (cw ctx 0x64) (cw ctx 0x84)) 0x6 = _
  rw [Lp.modify_cw W t x hcd 0x4 0 _ (by decide +kernel) rfl,
    Lp.modify_cw W t x hcd 0x24 1 _ (by decide +kernel) rfl,
    Lp.modify_cw W t x hcd 0x44 2 _ (by decide +kernel) rfl,
    Lp.modify_cw W t x hcd 0x64 3 _ (by decide +kernel) rfl,
    Lp.modify_cw W t x hcd 0x84 4 _ (by decide +kernel) rfl]
  rfl

/-- **The words of the manager's `modifyLiquidity` frame, as the token's position names them**:
the frame runs as the manager, called by the position owner, and its call data holds the pool's
key, the range, the delta `−x` and the token as salt. -/
structure Lp.ModifyWords (W : World) (t : U256) (x : Nat) (C : CallContext)
    (o : Address := Posm.addr) : Prop where
  caller : C.caller = o
  recipient : C.recipient = manager
  lo : U256.signextend 2 (cw C 0xa4) = intW (Lp.position W t).lo.val
  hi : U256.signextend 2 (cw C 0xc4) = intW (Lp.position W t).hi.val
  spacing : U256.signextend 2 (U256.signextend 2 (cw C 0x64)) =
    intW (Lp.poolKey W t).tickSpacing.val
  salt : cw C 0x104 = t
  delta : cw C 0xe4 = intW (-(x : Int))
  currency0 : cw C 0x4 = (Lp.poolKey W t).currency0.toU256
  currency1 : cw C 0x24 = (Lp.poolKey W t).currency1.toU256
  base : poolSlot C = PoolManager.liftBase (Lp.poolKey W t)

/-- The frame's words, from its caller, its account and its call data. -/
theorem Lp.modifyWords {o : Address} {C : CallContext} {W : World} {t : U256} {x : Nat}
    (caller : C.caller = o) (recipient : C.recipient = manager)
    (hcd : C.calldata = Lp.modifyCalldata W t x) : Lp.ModifyWords W t x C o where
  caller := caller
  recipient := recipient
  lo := by rw [Lp.modify_cw W t x hcd 0xa4 5 _ (by decide +kernel) rfl, signextend_intW]
  hi := by rw [Lp.modify_cw W t x hcd 0xc4 6 _ (by decide +kernel) rfl, signextend_intW]
  spacing := by
    rw [Lp.modify_cw W t x hcd 0x64 3 _ (by decide +kernel) rfl, signextend_intW,
      signextend_intW]
  salt := Lp.modify_cw W t x hcd 0x104 8 _ (by decide +kernel) rfl
  delta := Lp.modify_cw W t x hcd 0xe4 7 _ (by decide +kernel) rfl
  currency0 := Lp.modify_cw W t x hcd 0x4 0 _ (by decide +kernel) rfl
  currency1 := Lp.modify_cw W t x hcd 0x24 1 _ (by decide +kernel) rfl
  base := Lp.modify_poolSlot hcd

/-- A storage word of the frame's account reads the same in two worlds with the same accounts. -/
theorem sget_of_state_eq {V W : World} (h : V.state = W.state) (C : CallContext) (s : U256) :
    sget V C s = sget W C s := by
  unfold sget
  rw [h]

section
variable {o : Address} {W : World} {t : U256} {x : Nat} {C : CallContext}

/-- The frame's position slot is the slot of the token's position. -/
theorem Lp.ModifyWords.slot (R : Lp.ModifyWords W t x C o) :
    Lp.frameSlot C = PoolManager.positionSlot (PoolManager.liftBase (Lp.poolKey W t)) o
      (intW (Lp.position W t).lo.val) (intW (Lp.position W t).hi.val) t := by
  unfold Lp.frameSlot
  rw [R.lo, R.hi, R.salt, R.base, R.caller]

/-- The frame's thirteen words are the thirteen record words of the token's position. -/
theorem Lp.ModifyWords.words (R : Lp.ModifyWords W t x C o) :
    Lp.frameWords C = Lp.recordWords W t o := by
  unfold Lp.frameWords
  rw [R.slot, R.lo, R.hi, R.base]
  rfl

/-- Two of the frame's thirteen words at different places differ, when the removal's words are
apart. -/
theorem Lp.ModifyWords.ne (R : Lp.ModifyWords W t x C o) (apart : Lp.WordsApart W t o) (i j : Nat)
    {u v : U256} (hi : (Lp.frameWords C)[i]? = some u) (hj : (Lp.frameWords C)[j]? = some v)
    (hij : i ≠ j) : u ≠ v := by
  have nodup : (Lp.frameWords C).Nodup := by
    rw [R.words]
    exact apart.records
  exact ne_of_nodup nodup i j hi hj hij

/-- **The record's words through the two tick updates**: each of the frame's thirteen words but
the two ticks' first words reads after the walk's tick updates and bitmap flips as before them,
when the removal's words are apart. -/
theorem Lp.ModifyWords.sget_tickFlagsWorld (R : Lp.ModifyWords W t x C o)
    (apart : Lp.WordsApart W t o) (V : World) (i : Nat) {s : U256}
    (hi : (Lp.frameWords C)[i]? = some s) (h4 : i ≠ 4) (h7 : i ≠ 7) :
    sget (tickFlagsWorld V C) C s = sget V C s := by
  have notL : keccakTwoWords (PoolManager.flipWordPos (U256.signextend 2 (cw C 0xa4))
      (U256.signextend 2 (U256.signextend 2 (cw C 0x64)))) (poolSlot C + 5) ∉ Lp.frameWords C := by
    have e : keccakTwoWords (PoolManager.flipWordPos (U256.signextend 2 (cw C 0xa4))
        (U256.signextend 2 (U256.signextend 2 (cw C 0x64)))) (poolSlot C + 5) =
        Lp.bitmapWord W t (Lp.position W t).lo := by
      rw [R.spacing, R.lo, R.base]
      rfl
    rw [e, R.words]
    exact apart.lower
  have notU : keccakTwoWords (PoolManager.flipWordPos (U256.signextend 2 (cw C 0xc4))
      (U256.signextend 2 (U256.signextend 2 (cw C 0x64)))) (poolSlot C + 5) ∉ Lp.frameWords C := by
    have e : keccakTwoWords (PoolManager.flipWordPos (U256.signextend 2 (cw C 0xc4))
        (U256.signextend 2 (U256.signextend 2 (cw C 0x64)))) (poolSlot C + 5) =
        Lp.bitmapWord W t (Lp.position W t).hi := by
      rw [R.spacing, R.hi, R.base]
      rfl
    rw [e, R.words]
    exact apart.upper
  exact sget_tickFlagsWorld_ne V C (R.ne apart i 4 hi rfl h4) (R.ne apart i 7 hi rfl h7)
    (fun _ => ne_of_not_mem notL i hi) (fun _ => ne_of_not_mem notU i hi)

/-- **The pool record's four words through the removal's storage writes**: the position's new
liquidity, its two checkpoints and the two conditional tick clears leave each of the pool's first
four words as where the withdrawal starts, when the removal's words are apart. -/
theorem Lp.ModifyWords.sget_cleared (R : Lp.ModifyWords W t x C o) (apart : Lp.WordsApart W t o)
    {V : World} (hV : V.state = W.state) (v in0 in1 : U256) (p q : Prop) [Decidable p]
    [Decidable q] (i : Nat) {s : U256} (hi : (Lp.frameWords C)[i]? = some s) (h4 : i < 4) :
    let checkpoints := positionCheckpointWorld
      (sstoreWorld (tickFlagsWorld V C) C.recipient (Lp.frameSlot C) v) C.recipient
      (Lp.frameSlot C) in0 in1
    let W1 := if p then checkpoints
      else clearTickWorld checkpoints C.recipient
        (PoolManager.tickSlot (poolSlot C) (U256.signextend 2 (cw C 0xa4)))
    let W2 := if q then W1
      else clearTickWorld W1 C.recipient
        (PoolManager.tickSlot (poolSlot C) (U256.signextend 2 (cw C 0xc4)))
    sget W2 C s = sget W C s := by
  intro checkpoints W1 W2
  have N := R.ne apart
  have e4 : sget W2 C s = sget W1 C s :=
    sget_ite_clearTickWorld_ne q W1 C (fun _ =>
      ⟨N i 7 hi rfl (by omega), N i 8 hi rfl (by omega), N i 9 hi rfl (by omega)⟩)
  have e5 : sget W1 C s = sget checkpoints C s :=
    sget_ite_clearTickWorld_ne p checkpoints C (fun _ =>
      ⟨N i 4 hi rfl (by omega), N i 5 hi rfl (by omega), N i 6 hi rfl (by omega)⟩)
  have e6 : sget checkpoints C s = sget (sstoreWorld (tickFlagsWorld V C) C.recipient
      (Lp.frameSlot C) v) C s :=
    sget_positionCheckpointWorld_ne _ C (N i 11 hi rfl (by omega)) (N i 12 hi rfl (by omega))
      in0 in1
  have e7 : sget (sstoreWorld (tickFlagsWorld V C) C.recipient (Lp.frameSlot C) v) C s =
      sget (tickFlagsWorld V C) C s :=
    sget_sstoreWorld_ne (tickFlagsWorld V C) C (N i 10 hi rfl (by omega)) _
  exact e4.trans (e5.trans (e6.trans (e7.trans
    ((R.sget_tickFlagsWorld apart V i hi (by omega) (by omega)).trans
      (sget_of_state_eq hV C s)))))

/-! ### The statements' readers, as words of the frame's account -/

/-- A storage word of the manager is the word of the frame's account. -/
theorem Lp.ModifyWords.liftWord (R : Lp.ModifyWords W t x C o) (w : World) (s : U256) :
    PoolManager.liftWord w s = sget w C s := by
  unfold PoolManager.liftWord sget
  rw [R.recipient]

/-- The position's liquidity is the low half of the record's first word. -/
theorem Lp.ModifyWords.liquidity_eq (R : Lp.ModifyWords W t x C o) (w : World) :
    positionLiquidity w (Lp.positionFor W t o) = (sget w C (Lp.frameSlot C)).toNat % 2 ^ 128 := by
  have h := PoolManager.positionLiquidity_eq w (Lp.poolKey W t) o
    (intW (Lp.position W t).lo.val) (intW (Lp.position W t).hi.val) t
  have toPos : PoolManager.toPos (Lp.poolKey W t) o (intW (Lp.position W t).lo.val)
      (intW (Lp.position W t).hi.val) t = Lp.positionFor W t o :=
    PoolManager.toPos_intW (Lp.positionFor W t o)
  rw [toPos] at h
  rw [h, PoolManager.toNat_and_lowMask _ (by decide), R.liftWord, R.slot]
  unfold PoolManager.positionWord
  rw [show Nat.toU256 (0 : Fin 3).val = (0 : U256) from rfl, U256.add_zero]

/-- The position's checkpoint on a side is the record's word after the first, by side. -/
theorem Lp.ModifyWords.last_eq (R : Lp.ModifyWords W t x C o) (w : World) (i : Fin 2) :
    positionLast w (Lp.positionFor W t o) i =
      (sget w C (Lp.frameSlot C + Nat.toU256 (1 + i.val))).toNat := by
  have h := PoolManager.positionLast_eq w (Lp.poolKey W t) o
    (intW (Lp.position W t).lo.val) (intW (Lp.position W t).hi.val) t i
  have toPos : PoolManager.toPos (Lp.poolKey W t) o (intW (Lp.position W t).lo.val)
      (intW (Lp.position W t).hi.val) t = Lp.positionFor W t o :=
    PoolManager.toPos_intW (Lp.positionFor W t o)
  rw [toPos] at h
  rw [h, R.liftWord, R.slot]
  rfl

/-- The position's checkpoint on side 0 is the record's second word. -/
theorem Lp.ModifyWords.last0_eq (R : Lp.ModifyWords W t x C o) (w : World) :
    positionLast w (Lp.positionFor W t o) 0 = (sget w C (Lp.frameSlot C + 1)).toNat :=
  R.last_eq w 0

/-- The position's checkpoint on side 1 is the record's third word. -/
theorem Lp.ModifyWords.last1_eq (R : Lp.ModifyWords W t x C o) (w : World) :
    positionLast w (Lp.positionFor W t o) 1 = (sget w C (Lp.frameSlot C + 2)).toNat :=
  R.last_eq w 1

/-- The fee growth inside the token's range is the frame's growth-inside word. -/
theorem Lp.ModifyWords.growth_eq (R : Lp.ModifyWords W t x C o) (w : World) (j : Fin 2) :
    (PoolManager.insideWord w C.recipient (poolSlot C) (U256.signextend 2 (cw C 0xa4))
      (U256.signextend 2 (cw C 0xc4)) (Nat.toU256 (1 + j.val))).toNat =
    feeGrowthInsideAt w (Lp.poolKey W t) j (Lp.position W t).lo (Lp.position W t).hi := by
  rw [R.recipient, R.base, R.lo, R.hi]
  have h := PoolManager.insideWord_toNat w (Lp.poolKey W t)
    (lo := intW (Lp.position W t).lo.val) (up := intW (Lp.position W t).hi.val) j
    (by rw [PoolManager.tickOf_intW, toInt_intW_tick])
    (by rw [PoolManager.tickOf_intW, toInt_intW_tick])
  rw [PoolManager.tickOf_intW, PoolManager.tickOf_intW] at h
  exact h

/-- **The fee growth inside the token's range reads the same in two worlds** that agree on the
pool's first three words and on the two ticks' outside growths. -/
theorem Lp.ModifyWords.growth_congr (R : Lp.ModifyWords W t x C o) {w w' : World}
    (keeps : ∀ (i : Nat) (s : U256), (Lp.frameWords C)[i]? = some s →
      (i < 3 ∨ i = 5 ∨ i = 6 ∨ i = 8 ∨ i = 9) → sget w' C s = sget w C s) (i : Fin 2) :
    feeGrowthInsideAt w' (Lp.poolKey W t) i (Lp.position W t).lo (Lp.position W t).hi =
      feeGrowthInsideAt w (Lp.poolKey W t) i (Lp.position W t).lo (Lp.position W t).hi := by
  have e0 : PoolManager.insideWord w' C.recipient (poolSlot C) (U256.signextend 2 (cw C 0xa4))
        (U256.signextend 2 (cw C 0xc4)) 1 =
      PoolManager.insideWord w C.recipient (poolSlot C) (U256.signextend 2 (cw C 0xa4))
        (U256.signextend 2 (cw C 0xc4)) 1 :=
    insideWord_congr (W := w) (W' := w') (ctx := C)
      (keeps 0 _ rfl (by decide)) (keeps 5 _ rfl (by decide))
      (keeps 8 _ rfl (by decide)) (keeps 1 _ rfl (by decide))
  have e1 : PoolManager.insideWord w' C.recipient (poolSlot C) (U256.signextend 2 (cw C 0xa4))
        (U256.signextend 2 (cw C 0xc4)) 2 =
      PoolManager.insideWord w C.recipient (poolSlot C) (U256.signextend 2 (cw C 0xa4))
        (U256.signextend 2 (cw C 0xc4)) 2 :=
    insideWord_congr (W := w) (W' := w') (ctx := C)
      (keeps 0 _ rfl (by decide)) (keeps 6 _ rfl (by decide))
      (keeps 9 _ rfl (by decide)) (keeps 2 _ rfl (by decide))
  revert i
  refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [← R.growth_eq w' 0, ← R.growth_eq w 0]
    exact congrArg U256.toNat e0
  · rw [← R.growth_eq w' 1, ← R.growth_eq w 1]
    exact congrArg U256.toNat e1

/-- **The pool's first word, read as the statements read it**: the stored tick, and the stored
price, below `2^160`. -/
theorem Lp.ModifyWords.price (R : Lp.ModifyWords W t x C o) {slot0 : U256}
    (h : slot0 = sget W C (poolSlot C)) :
    (U256.signextend 2 (slot0 >>> (160 : Nat))).toInt = Blanc.V4.tick W (Lp.poolKey W t) ∧
      (slot0.and PoolManager.mask160W).toNat = sqrtPrice W (Lp.poolKey W t) ∧
      (slot0.and PoolManager.mask160W).toNat < 2 ^ 160 := by
  have slot0L : slot0 = PoolManager.liftWord W (PoolManager.liftBase (Lp.poolKey W t)) := by
    rw [h, R.liftWord, R.base]
  have sqrtN : (slot0.and PoolManager.mask160W).toNat = slot0.toNat % 2 ^ 160 :=
    PoolManager.toNat_and_mask160 slot0
  refine ⟨?_, ?_, ?_⟩
  · rw [PoolManager.tick_eq, ← slot0L]
  · rw [PoolManager.sqrtPrice_eq, ← slot0L, PoolManager.toNat_and_lowMask _ (by decide)]
    exact sqrtN
  · rw [sqrtN]
    exact Nat.mod_lt _ (by decide)

/-- The frame's two ticks read, signed, as the range's. -/
theorem Lp.ModifyWords.ticks (R : Lp.ModifyWords W t x C o) :
    (U256.signextend 2 (cw C 0xa4)).toInt = (Lp.position W t).lo.val ∧
      (U256.signextend 2 (cw C 0xc4)).toInt = (Lp.position W t).hi.val := by
  rw [R.lo, R.hi, toInt_intW_tick, toInt_intW_tick]
  exact ⟨rfl, rfl⟩

/-- **The frame's liquidity delta is the word of `−x`**, for `x ≤ 2^127`, and reads as `−x`
through the `int128` cast. -/
theorem Lp.ModifyWords.removed (R : Lp.ModifyWords W t x C o) (small : x ≤ 2 ^ 127) :
    U256.signextend 0xf (cw C 0xe4) = intW (-(x : Int)) ∧
      (U256.signextend 0xf (cw C 0xe4)).toInt.bmod (2 ^ 128) = -(x : Int) := by
  have e : U256.signextend 0xf (cw C 0xe4) = intW (-(x : Int)) := by
    rw [R.delta, signextend_intW128 (by omega) (by omega)]
  refine ⟨e, ?_⟩
  rw [e, toInt_intW (by omega) (by omega)]
  exact PoolManager.bmod_eq_self (k := 128) (by decide) (by norm_num only; omega)
    (by norm_num only; omega)

end

/-- The word of a tick's square-root price reads as the price, for a tick inside the bounds. -/
theorem sqrtPriceWord_toNat {tk : Int} (h1 : -887272 ≤ tk) (h2 : tk ≤ 887272) :
    (Nat.toU256 (Blanc.CL.TickMath.sqrtPriceAtTick tk)).toNat =
      Blanc.CL.TickMath.sqrtPriceAtTick tk :=
  U256.toNat_toU256_of_lt (lt_trans (Blanc.CL.TickMath.sqrtPriceAtTick_lt_two_pow_160 h1 h2)
    (Nat.pow_lt_pow_right (by decide) (by decide)))

/-! ### The words a removal computes its fees from -/

/-- **The five words a removal computes the token's fees from, read as the statements read
them**: the low half of the liquidity word `old` is the token's liquidity, the two growth-inside
words are the fee growth inside its range, and with the two checkpoints `last0`, `last1` they give
the fees owed, all at the world `W` the withdrawal starts in. -/
structure Lp.FeeReads (W : World) (t : U256) (old in0 in1 last0 last1 : U256)
    (o : Address := Posm.addr) : Prop where
  liquidity : (old.and PoolManager.mask128W).toNat = positionLiquidity W (Lp.positionFor W t o)
  growth0 : in0.toNat =
    feeGrowthInsideAt W (Lp.poolKey W t) 0 (Lp.position W t).lo (Lp.position W t).hi
  growth1 : in1.toNat =
    feeGrowthInsideAt W (Lp.poolKey W t) 1 (Lp.position W t).lo (Lp.position W t).hi
  fee0 : Blanc.CL.feesOwed in0.toNat last0.toNat (old.and PoolManager.mask128W).toNat =
    Lp.feesFor W t o 0
  fee1 : Blanc.CL.feesOwed in1.toNat last1.toNat (old.and PoolManager.mask128W).toNat =
    Lp.feesFor W t o 1

section
variable {o : Address} {W : World} {t : U256} {x : Nat} {C : CallContext} {old in0 in1 last0 last1 : U256}

/-- The fee words read as the statements read them, where each is the word of the world the
withdrawal starts in. -/
theorem Lp.ModifyWords.feeReads (R : Lp.ModifyWords W t x C o)
    (hold : old = sget W C (Lp.frameSlot C))
    (h0 : in0 = PoolManager.insideWord W C.recipient (poolSlot C)
      (U256.signextend 2 (cw C 0xa4)) (U256.signextend 2 (cw C 0xc4)) 1)
    (h1 : in1 = PoolManager.insideWord W C.recipient (poolSlot C)
      (U256.signextend 2 (cw C 0xa4)) (U256.signextend 2 (cw C 0xc4)) 2)
    (hl0 : last0 = sget W C (Lp.frameSlot C + 1)) (hl1 : last1 = sget W C (Lp.frameSlot C + 2)) :
    Lp.FeeReads W t old in0 in1 last0 last1 o := by
  have liq : (old.and PoolManager.mask128W).toNat = positionLiquidity W (Lp.positionFor W t o) := by
    rw [R.liquidity_eq W, hold]
    exact PoolManager.toNat_and_mask128 _
  have g0 : in0.toNat =
      feeGrowthInsideAt W (Lp.poolKey W t) 0 (Lp.position W t).lo (Lp.position W t).hi := by
    rw [h0]
    exact R.growth_eq W 0
  have g1 : in1.toNat =
      feeGrowthInsideAt W (Lp.poolKey W t) 1 (Lp.position W t).lo (Lp.position W t).hi := by
    rw [h1]
    exact R.growth_eq W 1
  have pl0 : last0.toNat = positionLast W (Lp.positionFor W t o) 0 := by
    rw [hl0]
    exact (R.last0_eq W).symm
  have pl1 : last1.toNat = positionLast W (Lp.positionFor W t o) 1 := by
    rw [hl1]
    exact (R.last1_eq W).symm
  refine ⟨liq, g0, g1, ?_, ?_⟩
  · rw [g0, pl0, liq]
    rfl
  · rw [g1, pl1, liq]
    rfl

/-- **The fee words of a removal that writes no tick**, read at the world `V` its frame starts
in, whose accounts are those of the world the withdrawal starts in. -/
theorem Lp.ModifyWords.feeReads_at (R : Lp.ModifyWords W t x C o) {V : World}
    (hV : V.state = W.state) :
    Lp.FeeReads W t (sget V C (Lp.frameSlot C))
      (PoolManager.insideWord V C.recipient (poolSlot C) (U256.signextend 2 (cw C 0xa4))
        (U256.signextend 2 (cw C 0xc4)) 1)
      (PoolManager.insideWord V C.recipient (poolSlot C) (U256.signextend 2 (cw C 0xa4))
        (U256.signextend 2 (cw C 0xc4)) 2)
      (sget V C (Lp.frameSlot C + 1)) (sget V C (Lp.frameSlot C + 2)) o :=
  have hVs := sget_of_state_eq hV C
  R.feeReads (hVs _)
    (insideWord_congr (W := W) (W' := V) (ctx := C) (hVs _) (hVs _) (hVs _) (hVs _))
    (insideWord_congr (W := W) (W' := V) (ctx := C) (hVs _) (hVs _) (hVs _) (hVs _))
    (hVs _) (hVs _)

/-- **The fee words of a removal that updates both ticks**, read after the tick updates and, for
the two checkpoints, after the position's new liquidity `v` is stored, when the removal's words
are apart. -/
theorem Lp.ModifyWords.feeReads_ticks (R : Lp.ModifyWords W t x C o) (apart : Lp.WordsApart W t o)
    {V : World} (hV : V.state = W.state) (v : U256) :
    Lp.FeeReads W t (sget (tickFlagsWorld V C) C (Lp.frameSlot C))
      (PoolManager.insideWord (tickFlagsWorld V C) C.recipient (poolSlot C)
        (U256.signextend 2 (cw C 0xa4)) (U256.signextend 2 (cw C 0xc4)) 1)
      (PoolManager.insideWord (tickFlagsWorld V C) C.recipient (poolSlot C)
        (U256.signextend 2 (cw C 0xa4)) (U256.signextend 2 (cw C 0xc4)) 2)
      (sget (sstoreWorld (tickFlagsWorld V C) C.recipient (Lp.frameSlot C) v) C
        (Lp.frameSlot C + 1))
      (sget (sstoreWorld (tickFlagsWorld V C) C.recipient (Lp.frameSlot C) v) C
        (Lp.frameSlot C + 2)) o := by
  have hVs := sget_of_state_eq hV C
  have tw : ∀ (i : Nat) (s : U256), (Lp.frameWords C)[i]? = some s → i ≠ 4 → i ≠ 7 →
      sget (tickFlagsWorld V C) C s = sget W C s := fun i s hi h4 h7 =>
    (R.sget_tickFlagsWorld apart V i hi h4 h7).trans (hVs s)
  exact R.feeReads (tw 10 _ rfl (by decide) (by decide))
    (insideWord_congr (W := W) (W' := tickFlagsWorld V C) (ctx := C)
      (tw 0 _ rfl (by decide) (by decide)) (tw 5 _ rfl (by decide) (by decide))
      (tw 8 _ rfl (by decide) (by decide)) (tw 1 _ rfl (by decide) (by decide)))
    (insideWord_congr (W := W) (W' := tickFlagsWorld V C) (ctx := C)
      (tw 0 _ rfl (by decide) (by decide)) (tw 6 _ rfl (by decide) (by decide))
      (tw 9 _ rfl (by decide) (by decide)) (tw 2 _ rfl (by decide) (by decide)))
    ((sget_sstoreWorld_ne (tickFlagsWorld V C) C
      (R.ne apart 11 10 rfl rfl (by decide)) v).trans (tw 11 _ rfl (by decide) (by decide)))
    ((sget_sstoreWorld_ne (tickFlagsWorld V C) C
      (R.ne apart 12 10 rfl rfl (by decide)) v).trans (tw 12 _ rfl (by decide) (by decide)))

/-- The token's liquidity is the low half of the liquidity word. -/
theorem Lp.FeeReads.liquidity_mod (F : Lp.FeeReads W t old in0 in1 last0 last1 o) :
    positionLiquidity W (Lp.positionFor W t o) = old.toNat % 2 ^ 128 :=
  F.liquidity.symm.trans (PoolManager.toNat_and_mask128 old)

/-- **The walk's two fee bounds**, where the fees owed to the token are below `2^127` on both
sides. -/
theorem Lp.FeeReads.fits (F : Lp.FeeReads W t old in0 in1 last0 last1 o)
    (bound : ∀ i : Fin 2, Lp.feesFor W t o i < 2 ^ 127) :
    (in0 - last0).toNat * (old.and PoolManager.mask128W).toNat / 2 ^ 128 < 2 ^ 127 ∧
      (in1 - last1).toNat * (old.and PoolManager.mask128W).toNat / 2 ^ 128 < 2 ^ 127 := by
  have e : ∀ inside last : U256,
      (inside - last).toNat * (old.and PoolManager.mask128W).toNat / 2 ^ 128 =
        Blanc.CL.feesOwed inside.toNat last.toNat (old.and PoolManager.mask128W).toNat := by
    intro inside last
    rw [PoolManager.toNat_sub_eq_subW]
    rfl
  constructor
  · rw [e, F.fee0]
    exact bound 0
  · rw [e, F.fee1]
    exact bound 1

/-- **The packed fee word of a removal, read half by half as the fees owed** to the token. -/
theorem Lp.FeeReads.word (F : Lp.FeeReads W t old in0 in1 last0 last1 o)
    (fits0 : (in0 - last0).toNat * (old.and PoolManager.mask128W).toNat / 2 ^ 128 < 2 ^ 127)
    (fits1 : (in1 - last1).toNat * (old.and PoolManager.mask128W).toNat / 2 ^ 128 < 2 ^ 127)
    {fees : U256}
    (hf : fees = PoolManager.feesDeltaWord
      (feeMulDivWord (in0 - last0) (old.and PoolManager.mask128W))
      (feeMulDivWord (in1 - last1) (old.and PoolManager.mask128W))) :
    (fees.arithmeticShiftRight 128).toInt = (Lp.feesFor W t o 0 : Int) ∧
      (U256.signextend 0xf fees).toInt = (Lp.feesFor W t o 1 : Int) ∧
      Blanc.CL.InI 128 (fees.arithmeticShiftRight 128).toInt := by
  subst hf
  obtain ⟨f0Int, f0In⟩ := removalFee_toInt fits0
  obtain ⟨f1Int, f1In⟩ := removalFee_toInt fits1
  have high := packedHigh_toInt (a := feeMulDivWord (in0 - last0) (old.and PoolManager.mask128W))
    (feeMulDivWord (in1 - last1) (old.and PoolManager.mask128W)) f0In
  refine ⟨high.trans (f0Int.trans (congrArg (fun n : Nat => (n : Int)) F.fee0)),
    (packedLow_toInt _ f1In).trans (f1Int.trans (congrArg (fun n : Nat => (n : Int)) F.fee1)), ?_⟩
  rw [high]
  exact f0In

/-- **The position's checkpoints after a removal are the fee growth inside its range when the
removal starts**, at a world whose two checkpoint words are the removal's growth-inside words. -/
theorem Lp.FeeReads.snapshot (F : Lp.FeeReads W t old in0 in1 last0 last1 o)
    (R : Lp.ModifyWords W t x C o) {w : World} (c0 : sget w C (Lp.frameSlot C + 1) = in0)
    (c1 : sget w C (Lp.frameSlot C + 2) = in1) (i : Fin 2) :
    positionLast w (Lp.positionFor W t o) i =
      feeGrowthInsideAt W (Lp.poolKey W t) i (Lp.position W t).lo (Lp.position W t).hi := by
  revert i
  exact Fin.forall_fin_two.mpr
    ⟨(R.last0_eq w).trans ((congrArg U256.toNat c0).trans F.growth0),
      (R.last1_eq w).trans ((congrArg U256.toNat c1).trans F.growth1)⟩

end

end Blanc.V4
