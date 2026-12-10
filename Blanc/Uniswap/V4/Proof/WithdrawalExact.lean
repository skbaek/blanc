import Blanc.Uniswap.V4.Proof.WithdrawalExactReads
import Blanc.Uniswap.V4.Proof.WithdrawalExactOwed
import Blanc.Uniswap.V4.Proof.DeltaPosting

/-!
# What a withdrawal's removal leaves, word for word

The gas walk of the withdrawal's `modifyLiquidity` call (`Lp.NegativeModifyCore`,
`WithdrawalModifyGas.lean`) names the world the call returns in by the writes that make it. This
module reads that world back in the statements' vocabulary (`Blanc/Uniswap/V4/Layout.lean`,
`Withdrawal.lean`), for the position `Lp.position W t` the token names at the world `W` the
withdrawal starts from (`Lp.RemovedExactly`):

* the position's liquidity is `x` less, and `x` was at most the liquidity;
* the position's two fee-growth checkpoints are the fee growth inside its range at `W`;
* the fee growth inside the range reads after the removal as at `W`, when neither tick's record
  was cleared (a cleared record's outside growth is zero, so the reading changes then);
* the manager's delta for the position manager in each currency is `Lp.owed W t x`.

## The hash premise

A storage word is told from another only by the hashes that place them. `Lp.WordsApart` asks, as
inequalities of words, that the thirteen words the removal reads and writes — four of the pool's
record, three of each tick's, three of the position's — are distinct, and that the two bitmap words
the removal may flip are none of them. `WithdrawalExactSlots.lean` derives it from the statements'
`PreApart` over the preimages.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager (intW)
open Blanc.Lift.UniswapV4.PoolManager.GasModify
open Blanc.Lift.UniswapV4.PositionManager.GasCallback

/-! ### The words -/

/-- **The thirteen storage words a removal reads and writes for the token's position**: the pool
record's first four (price and tick, the two global fee growths, the active liquidity), the three
of each tick's record, and the three of the position's record. -/
def Lp.recordWords (W : World) (t : U256) : List U256 :=
  let p := Lp.position W t
  let base := PoolManager.liftBase p.key
  let tl := PoolManager.tickSlot base (intW p.lo.val)
  let tu := PoolManager.tickSlot base (intW p.hi.val)
  let slot := PoolManager.positionSlot base Posm.addr (intW p.lo.val) (intW p.hi.val) t
  [base, base + 1, base + 2, base + 3, tl, tl + 1, tl + 2, tu, tu + 1, tu + 2,
    slot, slot + 1, slot + 2]

/-- The bitmap word `flipTick` writes for a tick of the token's pool. -/
def Lp.bitmapWord (W : World) (t : U256) (tick : TickIndex) : U256 :=
  PoolManager.tickBitmapSlot (PoolManager.liftBase (Lp.poolKey W t))
    (PoolManager.flipWordPos (intW tick.val) (intW (Lp.poolKey W t).tickSpacing.val))

/-- **The removal's words are apart**: the thirteen record words are distinct, and the bitmap word
of either tick of the range is none of them. -/
structure Lp.WordsApart (W : World) (t : U256) : Prop where
  records : (Lp.recordWords W t).Nodup
  lower : Lp.bitmapWord W t (Lp.position W t).lo ∉ Lp.recordWords W t
  upper : Lp.bitmapWord W t (Lp.position W t).hi ∉ Lp.recordWords W t

/-- **What the removal of `x` leaves of the token's position**, at the world `after` the
manager's `modifyLiquidity` returns in, against the world `W` the withdrawal starts from. -/
structure Lp.RemovedExactly (W : World) (t : U256) (x : Nat) (after : World) : Prop where
  /-- The position held at least `x`. -/
  enough : x ≤ Lp.liquidity W t
  /-- The position's liquidity is `x` less. -/
  liquidity : positionLiquidity after (Lp.position W t) = Lp.liquidity W t - x
  /-- The position's checkpoints are the fee growth inside its range when the removal starts. -/
  snapshot : ∀ i : Fin 2, positionLast after (Lp.position W t) i =
    feeGrowthInsideAt W (Lp.poolKey W t) i (Lp.position W t).lo (Lp.position W t).hi
  /-- With neither tick's record cleared, the fee growth inside the range reads as it did. -/
  growthKept : (tickInfo after (Lp.poolKey W t) (Lp.position W t).lo).liquidityGross ≠ 0 →
    (tickInfo after (Lp.poolKey W t) (Lp.position W t).hi).liquidityGross ≠ 0 →
    ∀ i : Fin 2,
      feeGrowthInsideAt after (Lp.poolKey W t) i (Lp.position W t).lo (Lp.position W t).hi =
        feeGrowthInsideAt W (Lp.poolKey W t) i (Lp.position W t).lo (Lp.position W t).hi
  /-- The manager's delta for the position manager, in each currency, is what the token is owed
  for `x`: the principal rounded down plus the fees owed, at the world the removal starts from. -/
  credit : ∀ i : Fin 2, delta after Posm.addr (Lp.currency W t i) = (Lp.owed W t x i : Int)

/-! ### The liquidity word -/

/-- **The stored liquidity after removing `x`**: the checked sum of the position's liquidity and
`−x` fits 128 bits only when `x` is at most the liquidity, and the word stored then holds the
difference in its low half. -/
theorem removedLiquidity_toNat {old d : U256} {x : Nat} (hx : x ≤ 2 ^ 127)
    (hd : d = intW (-(x : Int)))
    (fits : positionLiquiditySum old d >>> (128 : Nat) = 0) :
    x ≤ old.toNat % 2 ^ 128 ∧
      (positionLiquidityStoreWord old (positionLiquiditySum old d)).toNat % 2 ^ 128 =
        old.toNat % 2 ^ 128 - x := by
  have hsum : (positionLiquiditySum old d).toNat = (old.toNat % 2 ^ 128 + d.toNat) % 2 ^ 256 := by
    unfold positionLiquiditySum
    rw [WordBits.toNat_add_lt, PoolManager.toNat_and_mask128, PoolManager.toNat_and_mask128,
      Nat.mod_mod]
  have hdn : (d.toNat : Int) = (-(x : Int)) % 2 ^ 256 := by
    rw [hd, PoolManager.intW_toNat]
    exact Blanc.CL.wrapU_emod 256 _
  have hlt : (positionLiquiditySum old d).toNat < 2 ^ 128 := by
    have h := congrArg U256.toNat fits
    rw [U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow] at h
    have h0 : (0 : U256).toNat = 0 := rfl
    omega
  have hpk := PoolManager.packedLow128_toNat old (positionLiquiditySum old d)
  unfold positionLiquidityStoreWord
  rw [hpk]
  have := U256.toNat_lt d
  omega

/-! ### The removal, read back -/

/-- **The world a removal returns in, read as the statements read it.** The walk's conditions for
the withdrawal's `modifyLiquidity` call (`Lp.NegativeModifyCore`) hold with `Lp.RemovedExactly`
added to what they say of the world the call returns in, when the removal's words are apart; and
any word whose two halves are the two credits posted there (as the word the call returns is) reads,
half by half, as what the token is owed. -/
theorem Lp.NegativeModifyCore.exact
    {W : World} {a : Address} {t : U256} {x : Nat} {recipient : Address}
    {site : Frame.Running} {access : Nat}
    {tail : Frame → World → U256 → Nat → Prop}
    (hx : 0 < x) (apart : Lp.WordsApart W t)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldata t x (Lp.currency W t 0) (Lp.currency W t 1) recipient) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.vals W a t x) site.state.machine.gasLeft access
    child.message.context.caller = Posm.addr →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t x →
    child.checkpoint.world = Lp.callbackWorld W a →
    Lp.NegativeModifyCore W a t x site access tail →
    Lp.NegativeModifyCore W a t x site access fun child' after low finalCharge =>
      (Lp.RemovedExactly W t x after ∧
        ∀ word : U256,
          tget after child'.message.context
            (currencyDeltaKey site.context (cw site.context 0x224)) =
              word.arithmeticShiftRight 128 →
          tget after child'.message.context
            (currencyDeltaKey site.context (cw site.context 0x244)) =
              U256.signextend 0xf word →
          ∀ i : Fin 2, balanceDeltaPart word.toNat i = (Lp.owed W t x i : Int)) ∧
      tail child' after low finalCharge := by
  intro child childCaller childRec childPacket childWorld core
  unfold Lp.NegativeModifyCore at core
  let C := child.message.context
  let V := child.checkpoint.world
  let d := U256.signextend 0xf (cw C 0xe4)
  let base := poolSlot C
  let lo := U256.signextend 2 (cw C 0xa4)
  let up := U256.signextend 2 (cw C 0xc4)
  let salt := cw C 0x104
  let slot := PoolManager.positionSlot base C.caller lo up salt
  let tickWorld := tickFlagsWorld V C
  let tickMemory := tickFlagsMemory V C
  let old := sget tickWorld C slot
  let liq := old.and PoolManager.mask128W
  let in0 := PoolManager.insideWord tickWorld C.recipient base lo up 1
  let in1 := PoolManager.insideWord tickWorld C.recipient base lo up 2
  let scratch := insideScratch (insideScratch tickMemory base lo) base up
  let m := positionLoadMemory (positionKeyMemory scratch C.caller lo up salt)
    (PoolManager.positionKey C.caller lo up salt) base
  let written := sstoreWorld tickWorld C.recipient slot
    (positionLiquidityStoreWord old (positionLiquiditySum old d))
  let fees := PoolManager.feesDeltaWord
    (feeMulDivWord (in0 - sget written C (slot + 1)) liq)
    (feeMulDivWord (in1 - sget written C (slot + 2)) liq)
  let checkpoints := positionCheckpointWorld written C.recipient slot in0 in1
  let lower := m.wordAt 0x280
  let upper := m.wordAt 0x2c0
  let W1 := if lower = 0 then checkpoints
    else clearTickWorld checkpoints C.recipient (PoolManager.tickSlot base lo)
  let m1 := if lower = 0 then m else insideScratch m base lo
  let W2 := if upper = 0 then W1
    else clearTickWorld W1 C.recipient (PoolManager.tickSlot base up)
  let m2 := if upper = 0 then m1 else insideScratch m1 base up
  let slot0 := sget W2 C base
  let tickW := U256.signextend 2 (slot0 >>> (160 : Nat))
  let sqrtP := slot0.and PoolManager.mask160W
  let key := PoolManager.poolLiquiditySlot (m2.wordAt 0x80)
  let current := sget W2 C key
  let new := positionLiquiditySum current d
  let pLo := Nat.toU256 (Blanc.CL.TickMath.sqrtPriceAtTick (Lp.position W t).lo.val)
  let pUp := Nat.toU256 (Blanc.CL.TickMath.sqrtPriceAtTick (Lp.position W t).hi.val)
  let finalWorld := if tickW.toInt < lo.toInt then W2
    else if tickW.toInt < up.toInt then
      sstoreWorld W2 C.recipient key (positionLiquidityStoreWord current new)
    else W2
  let events := modifyEventMemory m2
  let key0 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0)
  let key1 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0)
  let currency0 := cw site.context 0x224
  let currency1 := cw site.context 0x244
  let takeKey0 := currencyDeltaKey site.context currency0
  let takeKey1 := currencyDeltaKey site.context currency1
  obtain ⟨a0, a1, owed, ticks, lowerAligned, upperAligned, positionFits, fits0, fits1,
      belowMath, insideMath, aboveMath, highFits, lowFits, keys, keyCount0, keyCount1,
      empty0, empty1, countEmpty, tailGoal⟩ := core
  let principal := if tickW.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
    else if tickW.toInt < up.toInt then PoolManager.feesDeltaWord a0 a1
    else PoolManager.mask128W.and a1
  let deltaW := PoolManager.joinDeltaWord principal fees
  let high := deltaW.arithmeticShiftRight 128
  let low := U256.signextend 0xf deltaW
  let w1 := accountDeltaWorld finalWorld C key0 high
  let w2 := accountDeltaWorld w1 C key1 low
  -- The frame's words, as the statements' position names them.
  have hrec : C.recipient = manager := childRec
  have hVState : V.state = W.state := by
    change V = Lp.callbackWorld W a at childWorld
    rw [childWorld, Lp.callbackWorld_state]
  have hVs : ∀ s : U256, sget V C s = sget W C s := by
    intro s
    unfold sget
    rw [hVState]
  have loEq : lo = intW (Lp.position W t).lo.val := by
    dsimp only [lo]
    rw [Lp.modify_cw W t x childPacket 0xa4 5 _ (by decide +kernel) rfl, signextend_intW]
  have upEq : up = intW (Lp.position W t).hi.val := by
    dsimp only [up]
    rw [Lp.modify_cw W t x childPacket 0xc4 6 _ (by decide +kernel) rfl, signextend_intW]
  have saltEq : salt = t := Lp.modify_cw W t x childPacket 0x104 8 _ (by decide +kernel) rfl
  have spEq : U256.signextend 2 (U256.signextend 2 (cw C 0x64)) =
      intW (Lp.poolKey W t).tickSpacing.val := by
    rw [Lp.modify_cw W t x childPacket 0x64 3 _ (by decide +kernel) rfl, signextend_intW,
      signextend_intW]
  have hbase : base = PoolManager.liftBase (Lp.poolKey W t) := by
    change keccakTwoWords
      (hash5 (cw C 0x4) (cw C 0x24) (cw C 0x44) (cw C 0x64) (cw C 0x84)) 0x6 = _
    rw [Lp.modify_cw W t x childPacket 0x4 0 _ (by decide +kernel) rfl,
      Lp.modify_cw W t x childPacket 0x24 1 _ (by decide +kernel) rfl,
      Lp.modify_cw W t x childPacket 0x44 2 _ (by decide +kernel) rfl,
      Lp.modify_cw W t x childPacket 0x64 3 _ (by decide +kernel) rfl,
      Lp.modify_cw W t x childPacket 0x84 4 _ (by decide +kernel) rfl]
    rfl
  have hslot : slot = PoolManager.positionSlot (PoolManager.liftBase (Lp.poolKey W t)) Posm.addr
      (intW (Lp.position W t).lo.val) (intW (Lp.position W t).hi.val) t := by
    change PoolManager.positionSlot base C.caller lo up salt = _
    rw [hbase, loEq, upEq, saltEq, show C.caller = Posm.addr from childCaller]
  let tl := PoolManager.tickSlot base lo
  let tu := PoolManager.tickSlot base up
  have htl : tl = PoolManager.tickSlot (PoolManager.liftBase (Lp.poolKey W t))
      (intW (Lp.position W t).lo.val) := by
    change PoolManager.tickSlot base lo = _
    rw [hbase, loEq]
  have htu : tu = PoolManager.tickSlot (PoolManager.liftBase (Lp.poolKey W t))
      (intW (Lp.position W t).hi.val) := by
    change PoolManager.tickSlot base up = _
    rw [hbase, upEq]
  let words : List U256 := [base, base + 1, base + 2, base + 3, tl, tl + 1, tl + 2,
    tu, tu + 1, tu + 2, slot, slot + 1, slot + 2]
  have ewords : words = Lp.recordWords W t := by
    change ([base, base + 1, base + 2, base + 3, tl, tl + 1, tl + 2,
      tu, tu + 1, tu + 2, slot, slot + 1, slot + 2] : List U256) = _
    rw [hslot, htl, htu, hbase]
    rfl
  have nodup' : words.Nodup := by rw [ewords]; exact apart.records
  let blw := keccakTwoWords (PoolManager.flipWordPos (U256.signextend 2 (cw C 0xa4))
    (U256.signextend 2 (U256.signextend 2 (cw C 0x64)))) (poolSlot C + 5)
  let buw := keccakTwoWords (PoolManager.flipWordPos (U256.signextend 2 (cw C 0xc4))
    (U256.signextend 2 (U256.signextend 2 (cw C 0x64)))) (poolSlot C + 5)
  have notL : blw ∉ words := by
    have e : blw = Lp.bitmapWord W t (Lp.position W t).lo := by
      change keccakTwoWords (PoolManager.flipWordPos lo
        (U256.signextend 2 (U256.signextend 2 (cw C 0x64)))) (base + 5) = _
      rw [spEq, loEq, hbase]
      rfl
    rw [e, ewords]
    exact apart.lower
  have notU : buw ∉ words := by
    have e : buw = Lp.bitmapWord W t (Lp.position W t).hi := by
      change keccakTwoWords (PoolManager.flipWordPos up
        (U256.signextend 2 (U256.signextend 2 (cw C 0x64)))) (base + 5) = _
      rw [spEq, upEq, hbase]
      rfl
    rw [e, ewords]
    exact apart.upper
  have N : ∀ (i j : Nat) {u v : U256}, words[i]? = some u → words[j]? = some v → i ≠ j →
      u ≠ v := fun i j _ _ hi hj hij => ne_of_nodup nodup' i j hi hj hij
  -- The memory word the active-liquidity store reads its slot from is the pool's base.
  have sameMemory : positionFeeEntryMemory C tickMemory = m := rfl
  obtain ⟨memorySize, _, baseWord, _, _, word0, word1⟩ := positionFeeMemory_facts V C true
  have memoryPaid : m.size = 864 :=
    Eq.mp (congrArg (fun mem : Memory => mem.size = 864) sameMemory) memorySize
  have mBase : m.wordAt 0x80 = base :=
    Eq.mp (congrArg (fun mem : Memory => mem.wordAt 0x80 = poolSlot C) sameMemory) baseWord
  obtain ⟨_, keeps⟩ := clearTicks_memory_keeps (m := m) base lo up memoryPaid
  change ∀ i : Nat, 64 ≤ i → m2.wordAt i = m.wordAt i at keeps
  have hkey : key = base + 3 := by
    change PoolManager.poolLiquiditySlot (m2.wordAt 0x80) = _
    rw [keeps 0x80 (by decide), mBase]
    rfl
  -- Reading through the walk's writes.
  have tw : ∀ (i : Nat) (s : U256), words[i]? = some s → i ≠ 4 → i ≠ 7 →
      sget tickWorld C s = sget V C s := by
    intro i s hi h4 h7
    exact sget_tickFlagsWorld_ne V C (N i 4 hi rfl h4) (N i 7 hi rfl h7)
      (fun _ => ne_of_not_mem notL i hi) (fun _ => ne_of_not_mem notU i hi)
  have toW2 : ∀ s : U256, s ≠ base + 3 → sget w2 C s = sget W2 C s := by
    intro s hk
    have e2 : sget w2 C s = sget finalWorld C s :=
      (sget_accountDeltaWorld w1 C C key1 low s).trans
        (sget_accountDeltaWorld finalWorld C C key0 high s)
    have e3 : sget finalWorld C s = sget W2 C s :=
      sget_activeStore_ne _ _ W2 C (by rw [hkey]; exact hk) _
    exact e2.trans e3
  have toW1 : ∀ s : U256, s ≠ base + 3 →
      (¬ upper = 0 → s ≠ tu ∧ s ≠ tu + 1 ∧ s ≠ tu + 2) → sget w2 C s = sget W1 C s := by
    intro s hk hu
    have e4 : sget W2 C s = sget W1 C s := sget_ite_clearTickWorld_ne (upper = 0) W1 C hu
    exact (toW2 s hk).trans e4
  have through : ∀ s : U256, s ≠ base + 3 →
      (¬ lower = 0 → s ≠ tl ∧ s ≠ tl + 1 ∧ s ≠ tl + 2) →
      (¬ upper = 0 → s ≠ tu ∧ s ≠ tu + 1 ∧ s ≠ tu + 2) →
      sget w2 C s = sget checkpoints C s := by
    intro s hk hl hu
    have e5 : sget W1 C s = sget checkpoints C s :=
      sget_ite_clearTickWorld_ne (lower = 0) checkpoints C hl
    exact (toW1 s hk hu).trans e5
  have throughI : ∀ (i : Nat) (s : U256), words[i]? = some s → (i < 3 ∨ 9 < i) →
      sget w2 C s = sget checkpoints C s := by
    intro i s hi hr
    exact through s (N i 3 hi rfl (by omega))
      (fun _ => ⟨N i 4 hi rfl (by omega), N i 5 hi rfl (by omega), N i 6 hi rfl (by omega)⟩)
      (fun _ => ⟨N i 7 hi rfl (by omega), N i 8 hi rfl (by omega), N i 9 hi rfl (by omega)⟩)
  have keptI : lower = 0 → upper = 0 → ∀ (i : Nat) (s : U256), words[i]? = some s →
      (i ≠ 3 ∧ i ≠ 4 ∧ i ≠ 7 ∧ i ≠ 10 ∧ i ≠ 11 ∧ i ≠ 12) → sget w2 C s = sget W C s := by
    intro hl0 hu0 i s hi hne
    obtain ⟨n3, n4, n7, n10, n11, n12⟩ := hne
    have e1 := through s (N i 3 hi rfl n3) (fun h => absurd hl0 h) (fun h => absurd hu0 h)
    have e2 : sget checkpoints C s = sget written C s :=
      sget_positionCheckpointWorld_ne written C (N i 11 hi rfl n11) (N i 12 hi rfl n12) in0 in1
    have e3 : sget written C s = sget tickWorld C s :=
      sget_sstoreWorld_ne tickWorld C (N i 10 hi rfl n10) _
    exact e1.trans (e2.trans (e3.trans ((tw i s hi n4 n7).trans (hVs s))))
  -- The position's words.
  have liqWord : sget w2 C slot =
      positionLiquidityStoreWord old (positionLiquiditySum old d) :=
    (throughI 10 slot rfl (by decide)).trans
      ((sget_positionCheckpointWorld_ne written C (N 10 11 rfl rfl (by decide))
        (N 10 12 rfl rfl (by decide)) in0 in1).trans (sget_sstoreWorld_self tickWorld C slot _))
  have last0 : sget w2 C (slot + 1) = in0 :=
    (throughI 11 (slot + 1) rfl (by decide)).trans
      (sget_positionCheckpointWorld_one written C slot in0 in1)
  have last1 : sget w2 C (slot + 2) = in1 :=
    (throughI 12 (slot + 2) rfl (by decide)).trans
      (sget_positionCheckpointWorld_two written C slot in0 in1)
  have oldEq : old = sget W C slot := (tw 10 slot rfl (by decide) (by decide)).trans (hVs slot)
  have in0W : in0 = PoolManager.insideWord W manager (PoolManager.liftBase (Lp.poolKey W t))
      (intW (Lp.position W t).lo.val) (intW (Lp.position W t).hi.val) 1 := by
    have e : in0 = PoolManager.insideWord W C.recipient base lo up 1 :=
      insideWord_congr (W := W) (W' := tickWorld) (ctx := C)
        ((tw 0 base rfl (by decide) (by decide)).trans (hVs base))
        ((tw 5 (tl + 1) rfl (by decide) (by decide)).trans (hVs _))
        ((tw 8 (tu + 1) rfl (by decide) (by decide)).trans (hVs _))
        ((tw 1 (base + 1) rfl (by decide) (by decide)).trans (hVs _))
    rw [e, hrec, hbase, loEq, upEq]
  have in1W : in1 = PoolManager.insideWord W manager (PoolManager.liftBase (Lp.poolKey W t))
      (intW (Lp.position W t).lo.val) (intW (Lp.position W t).hi.val) 2 := by
    have e : in1 = PoolManager.insideWord W C.recipient base lo up 2 :=
      insideWord_congr (W := W) (W' := tickWorld) (ctx := C)
        ((tw 0 base rfl (by decide) (by decide)).trans (hVs base))
        ((tw 6 (tl + 2) rfl (by decide) (by decide)).trans (hVs _))
        ((tw 9 (tu + 2) rfl (by decide) (by decide)).trans (hVs _))
        ((tw 2 (base + 2) rfl (by decide) (by decide)).trans (hVs _))
    rw [e, hrec, hbase, loEq, upEq]
  -- The statements' readers, as words of the frame's account.
  have hlw : ∀ (w : World) (s : U256), PoolManager.liftWord w s = sget w C s := by
    intro w s
    unfold PoolManager.liftWord sget
    rw [hrec]
  have toPos : PoolManager.toPos (Lp.poolKey W t) Posm.addr (intW (Lp.position W t).lo.val)
      (intW (Lp.position W t).hi.val) t = Lp.position W t :=
    PoolManager.toPos_intW (Lp.position W t)
  have posLiq : ∀ w : World,
      positionLiquidity w (Lp.position W t) = (sget w C slot).toNat % 2 ^ 128 := by
    intro w
    have h := PoolManager.positionLiquidity_eq w (Lp.poolKey W t) Posm.addr
      (intW (Lp.position W t).lo.val) (intW (Lp.position W t).hi.val) t
    rw [toPos] at h
    rw [h, PoolManager.toNat_and_lowMask _ (by decide), hlw, hslot]
    unfold PoolManager.positionWord
    rw [show Nat.toU256 (0 : Fin 3).val = (0 : U256) from rfl, U256.add_zero]
  have posLast : ∀ (w : World) (i : Fin 2), positionLast w (Lp.position W t) i =
      (sget w C (slot + Nat.toU256 (1 + i.val))).toNat := by
    intro w i
    have h := PoolManager.positionLast_eq w (Lp.poolKey W t) Posm.addr
      (intW (Lp.position W t).lo.val) (intW (Lp.position W t).hi.val) t i
    rw [toPos] at h
    rw [h, hlw, hslot]
    rfl
  have grow : ∀ (w : World) (j : Fin 2),
      (PoolManager.insideWord w manager (PoolManager.liftBase (Lp.poolKey W t))
        (intW (Lp.position W t).lo.val) (intW (Lp.position W t).hi.val)
        (Nat.toU256 (1 + j.val))).toNat =
      feeGrowthInsideAt w (Lp.poolKey W t) j (Lp.position W t).lo (Lp.position W t).hi := by
    intro w j
    have h := PoolManager.insideWord_toNat w (Lp.poolKey W t)
      (lo := intW (Lp.position W t).lo.val) (up := intW (Lp.position W t).hi.val) j
      (by rw [PoolManager.tickOf_intW, toInt_intW_tick])
      (by rw [PoolManager.tickOf_intW, toInt_intW_tick])
    rw [PoolManager.tickOf_intW, PoolManager.tickOf_intW] at h
    exact h
  have hdeq : d = intW (-(x : Int)) := by
    have hdw : cw C 0xe4 = intW (-(x : Int)) :=
      Lp.modify_cw W t x childPacket 0xe4 7 _ (by decide +kernel) rfl
    dsimp only [d]
    rw [hdw, signextend_intW128 (by have := owed.small; omega) (by omega)]
  have loHi : (Lp.position W t).lo.val ≤ 887272 :=
    le_of_lt (lt_of_lt_of_le owed.ordered owed.hiMax)
  have upLo : -887272 ≤ (Lp.position W t).hi.val :=
    le_of_lt (lt_of_le_of_lt owed.loMin owed.ordered)
  have hdI : d.toInt.bmod (2 ^ 128) = -(x : Int) := by
    have small := owed.small
    rw [hdeq, toInt_intW (by omega) (by omega)]
    exact PoolManager.bmod_eq_self (k := 128) (by decide) (by norm_num only; omega)
      (by norm_num only; omega)
  obtain ⟨hle, hnew⟩ := removedLiquidity_toNat owed.small hdeq positionFits
  have liqW : Lp.liquidity W t = old.toNat % 2 ^ 128 := by
    unfold Lp.liquidity
    rw [posLiq W, oldEq]
  -- A cleared tick's first word is zero.
  have grossAt : ∀ (w : World) (tk : TickIndex) (s : U256),
      s = PoolManager.tickSlot (PoolManager.liftBase (Lp.poolKey W t)) (intW tk.val) →
      sget w C s = 0 → (tickInfo w (Lp.poolKey W t) tk).liquidityGross = 0 := by
    intro w tk s hs hz
    rw [PoolManager.tickInfo_intW, PoolManager.tickInfo_eq]
    change (PoolManager.liftWord w (PoolManager.tickWord _ _ 0) &&& PoolManager.lowMask 128).toNat
      = 0
    unfold PoolManager.tickWord
    rw [show Nat.toU256 (0 : Fin 3).val = (0 : U256) from rfl, U256.add_zero, hlw, ← hs, hz]
    decide
  have lowerKept : (tickInfo w2 (Lp.poolKey W t) (Lp.position W t).lo).liquidityGross ≠ 0 →
      lower = 0 := by
    intro hg
    by_contra hl
    refine hg (grossAt w2 _ tl htl ?_)
    have e1 := toW1 tl (N 4 3 rfl rfl (by decide))
      (fun _ => ⟨N 4 7 rfl rfl (by decide), N 4 8 rfl rfl (by decide), N 4 9 rfl rfl (by decide)⟩)
    exact e1.trans (sget_ite_clearTickWorld_self (lower = 0) checkpoints C tl hl)
  have upperKept : (tickInfo w2 (Lp.poolKey W t) (Lp.position W t).hi).liquidityGross ≠ 0 →
      upper = 0 := by
    intro hg
    by_contra hu
    refine hg (grossAt w2 _ tu htu ?_)
    exact (toW2 tu (N 7 3 rfl rfl (by decide))).trans
      (sget_ite_clearTickWorld_self (upper = 0) W1 C tu hu)
  have snap : ∀ i : Fin 2, positionLast w2 (Lp.position W t) i =
      feeGrowthInsideAt W (Lp.poolKey W t) i (Lp.position W t).lo (Lp.position W t).hi := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [posLast w2 0, ← grow W 0]
      exact congrArg U256.toNat (last0.trans in0W)
    · rw [posLast w2 1, ← grow W 1]
      exact congrArg U256.toNat (last1.trans in1W)
  have keptGrowth : lower = 0 → upper = 0 → ∀ i : Fin 2,
      feeGrowthInsideAt w2 (Lp.poolKey W t) i (Lp.position W t).lo (Lp.position W t).hi =
        feeGrowthInsideAt W (Lp.poolKey W t) i (Lp.position W t).lo (Lp.position W t).hi := by
    intro hl0 hu0
    have k := keptI hl0 hu0
    have e0 : PoolManager.insideWord w2 C.recipient base lo up 1 =
        PoolManager.insideWord W C.recipient base lo up 1 :=
      insideWord_congr (W := W) (W' := w2) (ctx := C)
        (k 0 base rfl (by decide)) (k 5 (tl + 1) rfl (by decide))
        (k 8 (tu + 1) rfl (by decide)) (k 1 (base + 1) rfl (by decide))
    have e1 : PoolManager.insideWord w2 C.recipient base lo up 2 =
        PoolManager.insideWord W C.recipient base lo up 2 :=
      insideWord_congr (W := W) (W' := w2) (ctx := C)
        (k 0 base rfl (by decide)) (k 6 (tl + 2) rfl (by decide))
        (k 9 (tu + 2) rfl (by decide)) (k 2 (base + 2) rfl (by decide))
    rw [hrec, hbase, loEq, upEq] at e0 e1
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [← grow w2 0, ← grow W 0]
      exact congrArg U256.toNat e0
    · rw [← grow w2 1, ← grow W 1]
      exact congrArg U256.toNat e1
  -- The two credits, as the transient words the manager posts.
  have callbackWord0 : currency0 = (Lp.poolKey W t).currency0.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x224) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_word t x _ _ recipient 0x224 17 _ (by decide +kernel) rfl
  have callbackWord1 : currency1 = (Lp.poolKey W t).currency1.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x244) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_word t x _ _ recipient 0x244 18 _ (by decide +kernel) rfl
  have cur0 : cw C 0x4 = (Lp.poolKey W t).currency0.toU256 :=
    Lp.modify_cw W t x childPacket 0x4 0 _ (by decide +kernel) rfl
  have cur1 : cw C 0x24 = (Lp.poolKey W t).currency1.toU256 :=
    Lp.modify_cw W t x childPacket 0x24 1 _ (by decide +kernel) rfl
  have event0 : events.wordAt 0xa0 = (Lp.poolKey W t).currency0.toU256 :=
    (modifyEventMemory_wordAt m2 0xa0 (by decide)).trans ((keeps 0xa0 (by decide)).trans
      ((Eq.mp (congrArg (fun mem : Memory => mem.wordAt 0xa0 = cw C 0x4) sameMemory) word0).trans
        cur0))
  have event1 : events.wordAt 0xc0 = (Lp.poolKey W t).currency1.toU256 :=
    (modifyEventMemory_wordAt m2 0xc0 (by decide)).trans ((keeps 0xc0 (by decide)).trans
      ((Eq.mp (congrArg (fun mem : Memory => mem.wordAt 0xc0 = cw C 0x24) sameMemory) word1).trans
        cur1))
  have payer : C.caller = site.context.recipient := rfl
  have mapped0 : key0 = takeKey0 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0) = _
    rw [payer, event0, show (Lp.poolKey W t).currency0.toU256 = currency0.and addrMask from by
      rw [callbackWord0, and_mask160_addr]]
    exact PositionManager.GasCallback.takePair_debitSlot site.context currency0
  have mapped1 : key1 = takeKey1 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0) = _
    rw [payer, event1, show (Lp.poolKey W t).currency1.toU256 = currency1.and addrMask from by
      rw [callbackWord1, and_mask160_addr]]
    exact PositionManager.GasCallback.takePair_debitSlot site.context currency1
  have preserved : finalWorld.transientStorage = V.transientStorage :=
    modifyNegative_storagePrefix_transientStorage V C slot
      (positionLiquidityStoreWord old (positionLiquiditySum old d)) in0 in1 base lo up lower upper
      tickW key (positionLiquidityStoreWord current new)
  have beforePost (k : U256) : tget finalWorld C k = tget V C k :=
    congrArg (fun rows : TransientStorage => (rows.getD C.recipient .empty).get k) preserved
  have posted := equalFees_postedWords (key0 := key0) (key1 := key1) (high := high) (low := low)
    finalWorld C
    (fun eq => keys (mapped0.symm.trans (eq.trans mapped1)))
    (fun eq => keyCount0 (mapped0.symm.trans eq))
    (fun eq => keyCount1 (mapped1.symm.trans eq))
    ((beforePost key0).trans ((congrArg (tget V C) mapped0).trans empty0))
    ((beforePost key1).trans ((congrArg (tget V C) mapped1).trans empty1))
    ((beforePost _).trans countEmpty)
  have credit0w : tget w2 C key0 = high := posted.1
  have credit1w : tget w2 C key1 = low := posted.2.1
  have hk0 : key0 = PoolManager.deltaSlotU256 Posm.addr.toU256
      (Lp.poolKey W t).currency0.toU256 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0) = _
    rw [event0, show C.caller = Posm.addr from childCaller]
  have hk1 : key1 = PoolManager.deltaSlotU256 Posm.addr.toU256
      (Lp.poolKey W t).currency1.toU256 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0) = _
    rw [event1, show C.caller = Posm.addr from childCaller]
  have deltaAt : ∀ (c : Address) (k : U256),
      k = PoolManager.deltaSlotU256 Posm.addr.toU256 c.toU256 →
      Blanc.V4.delta w2 Posm.addr c = (tget w2 C k).toInt := by
    intro c k hk
    have ht : tget w2 C k = (w2.transientStorage.getD manager Storage.empty).get k := by
      unfold tget
      rw [hrec]
    unfold Blanc.V4.delta tload
    rw [← Blanc.V4.Proof.deltaSlotU256_eq, ← hk, ht]
    exact wrapI256_word _
  -- The numbers the two credits hold.
  have slot0Eq : slot0 = sget W C base := by
    have e4 : sget W2 C base = sget W1 C base :=
      sget_ite_clearTickWorld_ne (upper = 0) W1 C (fun _ =>
        ⟨N 0 7 rfl rfl (by decide), N 0 8 rfl rfl (by decide), N 0 9 rfl rfl (by decide)⟩)
    have e5 : sget W1 C base = sget checkpoints C base :=
      sget_ite_clearTickWorld_ne (lower = 0) checkpoints C (fun _ =>
        ⟨N 0 4 rfl rfl (by decide), N 0 5 rfl rfl (by decide), N 0 6 rfl rfl (by decide)⟩)
    have e6 : sget checkpoints C base = sget written C base :=
      sget_positionCheckpointWorld_ne written C (N 0 11 rfl rfl (by decide))
        (N 0 12 rfl rfl (by decide)) in0 in1
    have e7 : sget written C base = sget tickWorld C base :=
      sget_sstoreWorld_ne tickWorld C (N 0 10 rfl rfl (by decide)) _
    exact e4.trans (e5.trans (e6.trans (e7.trans
      ((tw 0 base rfl (by decide) (by decide)).trans (hVs base)))))
  have slot0L : slot0 = PoolManager.liftWord W (PoolManager.liftBase (Lp.poolKey W t)) := by
    rw [slot0Eq, hlw, hbase]
  have tickEq : tickW.toInt = Blanc.V4.tick W (Lp.poolKey W t) := by
    rw [PoolManager.tick_eq, ← slot0L]
  have sqrtN : sqrtP.toNat = slot0.toNat % 2 ^ 160 := PoolManager.toNat_and_mask160 slot0
  have sqrtEq : sqrtP.toNat = sqrtPrice W (Lp.poolKey W t) := by
    rw [PoolManager.sqrtPrice_eq, ← slot0L, PoolManager.toNat_and_lowMask _ (by decide)]
    exact sqrtN
  have sqrtLt : sqrtP.toNat < 2 ^ 160 := by
    rw [sqrtN]
    exact Nat.mod_lt _ (by decide)
  have hpLo : pLo.toNat = Blanc.CL.TickMath.sqrtPriceAtTick (Lp.position W t).lo.val :=
    U256.toNat_toU256_of_lt (lt_trans
      (Blanc.CL.TickMath.sqrtPriceAtTick_lt_two_pow_160 owed.loMin loHi) (Nat.pow_lt_pow_right (by decide) (by decide)))
  have hpUp : pUp.toNat = Blanc.CL.TickMath.sqrtPriceAtTick (Lp.position W t).hi.val :=
    U256.toNat_toU256_of_lt (lt_trans
      (Blanc.CL.TickMath.sqrtPriceAtTick_lt_two_pow_160 upLo owed.hiMax) (Nat.pow_lt_pow_right (by decide) (by decide)))
  have loI : lo.toInt = (Lp.position W t).lo.val := by rw [loEq, toInt_intW_tick]
  have upI : up.toInt = (Lp.position W t).hi.val := by rw [upEq, toInt_intW_tick]
  have prin := removalPrincipal_toInt hx owed.small owed.loMin owed.ordered owed.hiMax hpLo hpUp
    hdI loI upI sqrtLt belowMath
    (fun h1 h2 => ⟨(insideMath h1 h2).1, (insideMath h1 h2).2.1, (insideMath h1 h2).2.2.1,
      (insideMath h1 h2).2.2.2.1, (insideMath h1 h2).2.2.2.2.1⟩) aboveMath
  obtain ⟨pIn, pHigh, pLow⟩ := prin
  have pHigh' : (principal.arithmeticShiftRight 128).toInt =
      (Blanc.CL.principalDown 0 x (Lp.position W t).lo (Lp.position W t).hi
        (sqrtPrice W (Lp.poolKey W t)) (Blanc.V4.tick W (Lp.poolKey W t)) : Int) := by
    rw [← sqrtEq, ← tickEq]
    exact pHigh
  have pLow' : (U256.signextend 0xf principal).toInt =
      (Blanc.CL.principalDown 1 x (Lp.position W t).lo (Lp.position W t).hi
        (sqrtPrice W (Lp.poolKey W t)) (Blanc.V4.tick W (Lp.poolKey W t)) : Int) := by
    rw [← sqrtEq, ← tickEq]
    exact pLow
  have l0 : sget written C (slot + 1) = sget W C (slot + 1) :=
    (sget_sstoreWorld_ne tickWorld C (N 11 10 rfl rfl (by decide)) _).trans
      ((tw 11 (slot + 1) rfl (by decide) (by decide)).trans (hVs _))
  have l1 : sget written C (slot + 2) = sget W C (slot + 2) :=
    (sget_sstoreWorld_ne tickWorld C (N 12 10 rfl rfl (by decide)) _).trans
      ((tw 12 (slot + 2) rfl (by decide) (by decide)).trans (hVs _))
  have liqN : liq.toNat = Lp.liquidity W t := by
    rw [liqW]
    exact PoolManager.toNat_and_mask128 old
  have fee0 : Blanc.CL.feesOwed in0.toNat (sget written C (slot + 1)).toNat liq.toNat =
      Lp.feesOwed W t 0 := by
    have g : in0.toNat = feeGrowthInsideAt W (Lp.poolKey W t) 0 (Lp.position W t).lo
        (Lp.position W t).hi := by
      rw [in0W]
      exact grow W 0
    have pl : (sget written C (slot + 1)).toNat = positionLast W (Lp.position W t) 0 := by
      rw [posLast W 0, l0]
      rfl
    rw [g, pl, liqN]
    rfl
  have fee1 : Blanc.CL.feesOwed in1.toNat (sget written C (slot + 2)).toNat liq.toNat =
      Lp.feesOwed W t 1 := by
    have g : in1.toNat = feeGrowthInsideAt W (Lp.poolKey W t) 1 (Lp.position W t).lo
        (Lp.position W t).hi := by
      rw [in1W]
      exact grow W 1
    have pl : (sget written C (slot + 2)).toNat = positionLast W (Lp.position W t) 1 := by
      rw [posLast W 1, l1]
      rfl
    rw [g, pl, liqN]
    rfl
  obtain ⟨f0Int, f0In⟩ := removalFee_toInt fits0
  obtain ⟨f1Int, f1In⟩ := removalFee_toInt fits1
  have fHigh : (fees.arithmeticShiftRight 128).toInt = (Lp.feesOwed W t 0 : Int) :=
    (packedHigh_toInt _ f0In).trans (f0Int.trans (congrArg (fun n : Nat => (n : Int)) fee0))
  have fLow : (U256.signextend 0xf fees).toInt = (Lp.feesOwed W t 1 : Int) :=
    (packedLow_toInt _ f1In).trans (f1Int.trans (congrArg (fun n : Nat => (n : Int)) fee1))
  have fIn : Blanc.CL.InI 128 (fees.arithmeticShiftRight 128).toInt := by
    have e : (fees.arithmeticShiftRight 128).toInt = _ := packedHigh_toInt _ f0In
    rw [e]
    exact f0In
  have highInt : high.toInt = (Lp.owed W t x 0 : Int) := by
    have h : high.toInt = (principal.arithmeticShiftRight 128).toInt +
        (fees.arithmeticShiftRight 128).toInt := joinDelta_high_toInt highFits pIn fIn
    rw [h, pHigh', fHigh]
    exact (Nat.cast_add _ _).symm
  have lowInt : low.toInt = (Lp.owed W t x 1 : Int) := by
    have h : low.toInt = (U256.signextend 0xf principal).toInt +
        (U256.signextend 0xf fees).toInt := joinDelta_low_toInt lowFits
    rw [h, pLow', fLow]
    exact (Nat.cast_add _ _).symm
  have credit : ∀ i : Fin 2,
      Blanc.V4.delta w2 Posm.addr (Lp.currency W t i) = (Lp.owed W t x i : Int) := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [show Lp.currency W t 0 = (Lp.poolKey W t).currency0 from ite_eq_left rfl,
        deltaAt _ key0 hk0, credit0w]
      exact highInt
    · rw [show Lp.currency W t 1 = (Lp.poolKey W t).currency1 from ite_eq_right (by decide),
        deltaAt _ key1 hk1, credit1w]
      exact lowInt
  have tie : ∀ word : U256, tget w2 C takeKey0 = word.arithmeticShiftRight 128 →
      tget w2 C takeKey1 = U256.signextend 0xf word →
      ∀ i : Fin 2, balanceDeltaPart word.toNat i = (Lp.owed W t x i : Int) := by
    intro word h0 h1
    have e0 : word.arithmeticShiftRight 128 = high :=
      h0.symm.trans ((congrArg (tget w2 C) mapped0.symm).trans credit0w)
    have e1 : U256.signextend 0xf word = low :=
      h1.symm.trans ((congrArg (tget w2 C) mapped1.symm).trans credit1w)
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · exact (balanceDeltaPart_word word).1.trans ((congrArg U256.toInt e0).trans highInt)
    · exact (balanceDeltaPart_word word).2.trans ((congrArg U256.toInt e1).trans lowInt)
  have exactly : Lp.RemovedExactly W t x w2 :=
    ⟨by rw [liqW]; exact hle, by rw [posLiq w2, liqWord, hnew, liqW], snap,
      fun gl gu => keptGrowth (lowerKept gl) (upperKept gu), credit⟩
  exact ⟨a0, a1, owed, ticks, lowerAligned, upperAligned, positionFits, fits0, fits1,
    belowMath, insideMath, aboveMath, highFits, lowFits, keys, keyCount0, keyCount1,
    empty0, empty1, countEmpty, ⟨exactly, tie⟩, tailGoal⟩

end Blanc.V4
