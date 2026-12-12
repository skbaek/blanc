import Blanc.Composition.Uniswap.V4.Proof.WithdrawalBooksWords
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalExact

/-!
# The walk's accounting conditions for a removal, assembled from the books

`Lp.NegativeModifyCore` (`WithdrawalModifyGas.lean`) is what the gas walk of a withdrawal's
`modifyLiquidity` call takes of the manager's books, stated over the frame's own words. This
module proves all of it but its tail (the two takes' transfers) from the books at the world the
withdrawal starts in.

* `Lp.negativeModifyCore_of_booked`: from `PositionBooked`, the lock facts at a locked world, an
  amount `0 < x` at most the token's liquidity, and `Lp.owed W t x i < 2^127` on both sides.
* `Lp.negativeModifyCore_of_books`: the same from a ghost related to the world (`Proof.RelOn`)
  over preimages that list the position's.
* `Lp.owed_lt_of_solvent`: the bound on what the token is owed, where balances below `2^127`
  cover the obligations in the pool's two currencies.
* `Lp.NegativeModifyCore.imp`: the conditions are monotone in their tail.
-/

namespace Blanc.CL

open TickMath

/-- The principal of a range the stored tick is below: all of it on side 0. -/
theorem principalDown_below (x : Nat) {lo : Int} (hi : Int) (sp : Nat) {tk : Int} (h : tk < lo) :
    principalDown 0 x lo hi sp tk = amount0Down x (sqrtPriceAtTick lo) (sqrtPriceAtTick hi) ∧
      principalDown 1 x lo hi sp tk = 0 := by
  constructor
  · unfold principalDown
    dsimp only
    rw [ite_eq_left rfl, ite_eq_left h]
  · unfold principalDown
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_left h]

/-- The principal of a range the stored tick is in: split at the stored price. -/
theorem principalDown_inside (x : Nat) {lo hi : Int} (sp : Nat) {tk : Int} (h1 : ¬ tk < lo)
    (h2 : tk < hi) :
    principalDown 0 x lo hi sp tk = amount0Down x sp (sqrtPriceAtTick hi) ∧
      principalDown 1 x lo hi sp tk = amount1Down x (sqrtPriceAtTick lo) sp := by
  constructor
  · unfold principalDown
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_left h2]
  · unfold principalDown
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_right h1, ite_eq_left h2]

/-- The principal of a range the stored tick is above: all of it on side 1. -/
theorem principalDown_above (x : Nat) {lo hi : Int} (sp : Nat) {tk : Int} (h1 : ¬ tk < lo)
    (h2 : ¬ tk < hi) :
    principalDown 0 x lo hi sp tk = 0 ∧
      principalDown 1 x lo hi sp tk = amount1Down x (sqrtPriceAtTick lo) (sqrtPriceAtTick hi) := by
  constructor
  · unfold principalDown
    dsimp only
    rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_right h2]
  · unfold principalDown
    dsimp only
    rw [ite_eq_right (by decide), ite_eq_right h1, ite_eq_right h2]

end Blanc.CL

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager (intW)
open Blanc.Lift.UniswapV4.PoolManager.GasModify
open Blanc.Lift.UniswapV4.PositionManager.GasCallback

/-! ### Words -/

/-- A word that reads as an `int128` is its own sign extension from sixteen bytes. -/
theorem signextend_of_inI128 {w : U256} (h : Blanc.CL.InI 128 w.toInt) :
    U256.signextend 0xf w = w := by
  apply WordBits.U256.toInt_inj
  have e := PoolManager.toInt_sx15 w
  rw [show Bytes.toU256 [15] = (0xf : U256) from by decide] at e
  rw [e]
  exact PoolManager.bmod_eq_self (k := 128) (by decide) h.1 h.2

/-- The word of a number below `2^127` reads as the number, signed, and passes the `int128`
cast. -/
theorem smallWord {n : Nat} (h : n < 2 ^ 127) :
    (Nat.toU256 n).toInt = (n : Int) ∧
      Blanc.CL.toInt128 (Nat.toU256 n).toInt = some (Nat.toU256 n).toInt := by
  have hw : (Nat.toU256 n).toNat = n := U256.toNat_toU256_of_lt (by omega)
  obtain ⟨hi, hin⟩ := toInt_of_lt_127 (w := Nat.toU256 n) (by rw [hw]; exact h)
  refine ⟨by rw [hi, hw], ?_⟩
  unfold Blanc.CL.toInt128
  rw [ite_eq_left hin]

/-- **The contract's token-0 amount for removing `x`**, where the formula amount is below
`2^127`: it is the formula amount, and the `int128` cast passes. -/
theorem removalAmount0 {x p q n : Nat} (hx : 0 < x) (small : x < 2 ^ 128) (hA : 0 < min p q)
    (hn : n = Blanc.CL.amount0Down x p q) (fit : n < 2 ^ 127) :
    Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned p q (-(x : Int)) = some (Nat.toU256 n).toInt ∧
      Blanc.CL.toInt128 (Nat.toU256 n).toInt = some (Nat.toU256 n).toInt := by
  obtain ⟨hi, cast⟩ := smallWord fit
  refine ⟨?_, cast⟩
  have e : Blanc.CL.SqrtPriceMath.amount0Floor x (min p q) (max p q) = n := hn.symm
  unfold Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned
  rw [ite_eq_left (by omega : -(x : Int) < 0), Int.natAbs_neg, Int.natAbs_natCast,
    Blanc.CL.SqrtPriceMath.getAmount0Delta_down_eq small hA, e, hi]
  change Blanc.CL.toInt256 n = some (n : Int)
  unfold Blanc.CL.toInt256
  rw [ite_eq_left (by omega : n < 2 ^ 255)]

/-- **The contract's token-1 amount for removing `x`**, where the formula amount is below
`2^127`: it is the formula amount, and the `int128` cast passes. -/
theorem removalAmount1 {x p q n : Nat} (hx : 0 < x) (small : x < 2 ^ 128) (hp : p < 2 ^ 160)
    (hq : q < 2 ^ 160) (hn : n = Blanc.CL.amount1Down x p q) (fit : n < 2 ^ 127) :
    Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned p q (-(x : Int)) = some (Nat.toU256 n).toInt ∧
      Blanc.CL.toInt128 (Nat.toU256 n).toInt = some (Nat.toU256 n).toInt := by
  obtain ⟨hi, cast⟩ := smallWord fit
  refine ⟨?_, cast⟩
  have e : Blanc.CL.SqrtPriceMath.amount1Floor x (min p q) (max p q) = n := hn.symm
  unfold Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned
  rw [ite_eq_left (by omega : -(x : Int) < 0), Int.natAbs_neg, Int.natAbs_natCast,
    Blanc.CL.SqrtPriceMath.getAmount1Delta_down_eq small hp hq, e, hi]
  change Blanc.CL.toInt256 n = some (n : Int)
  unfold Blanc.CL.toInt256
  rw [ite_eq_left (by omega : n < 2 ^ 255)]

/-- **The checked sum of a liquidity word and `−x` fits 128 bits** when the liquidity covers
`x`. -/
theorem liquiditySum_fits {old d : U256} {x : Nat} (hd : d.toNat = 2 ^ 256 - x)
    (enough : x ≤ old.toNat % 2 ^ 128) : positionLiquiditySum old d >>> (128 : Nat) = 0 := by
  apply shiftRight_eq_zero_of_lt
  unfold positionLiquiditySum
  rw [WordBits.toNat_add_lt, PoolManager.toNat_and_mask128, PoolManager.toNat_and_mask128,
    Nat.mod_mod, hd]
  omega

/-! ### What the token is owed -/

/-- **What the token is owed is below `2^127` on both sides**, where balances below `2^127` cover
the manager's obligations in the pool's two currencies, to positions that list the token's. -/
theorem Lp.owed_lt_of_solvent {W : World} {t : U256} {x : Nat} {holders : Finset Address}
    {positions : Finset Pos} {balance : Fin 2 → Nat}
    (solvent : ∀ i : Fin 2,
      obligations W (Lp.currency W t i) holders positions ≤ balance i)
    (limit : ∀ i : Fin 2, balance i < 2 ^ 127)
    (listed : Lp.position W t ∈ positions)
    (distinct : (Lp.poolKey W t).currency0 ≠ (Lp.poolKey W t).currency1)
    (part : x ≤ Lp.liquidity W t) : ∀ i : Fin 2, Lp.owed W t x i < 2 ^ 127 := by
  have side : ∀ i : Fin 2, (Lp.position W t).key.side (Lp.currency W t i) = some i := by
    have key : (Lp.position W t).key = Lp.poolKey W t := rfl
    have cur0 : Lp.currency W t 0 = (Lp.poolKey W t).currency0 := ite_eq_left rfl
    have cur1 : Lp.currency W t 1 = (Lp.poolKey W t).currency1 := ite_eq_right (by decide)
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [cur0]
      unfold PoolKey.side
      rw [key, ite_eq_left rfl]
    · rw [cur1]
      unfold PoolKey.side
      rw [key, ite_eq_right (show ¬ (Lp.poolKey W t).currency1 = (Lp.poolKey W t).currency0 from
        fun same => distinct same.symm), ite_eq_left rfl]
  intro i
  exact Headline.owed_lt_limit (solvent i) (limit i) listed (side i) part

/-! ### The conditions, monotone in their tail -/

/-- **The walk's conditions are monotone in their tail.** -/
theorem Lp.NegativeModifyCore.imp {W : World} {a o : Address} {t : U256} {x min0 min1 : Nat}
    {site : Frame.Running} {access : Nat} {tail tail' : Frame → World → U256 → Nat → Prop}
    (weaker : ∀ (child : Frame) (after : World) (low : U256) (charge : Nat),
      tail child after low charge → tail' child after low charge)
    (core : Lp.NegativeModifyCore (o := o) W a t x min0 min1 site access tail) :
    Lp.NegativeModifyCore (o := o) W a t x min0 min1 site access tail' := by
  unfold Lp.NegativeModifyCore at core
  obtain ⟨a0, a1, owed, ticks, lowerAligned, upperAligned, positionFits, fits0, fits1,
      belowMath, insideMath, aboveMath, highFits, lowFits, keys, keyCount0, keyCount1,
      empty0, empty1, countEmpty, tailGoal⟩ := core
  exact ⟨a0, a1, owed, ticks, lowerAligned, upperAligned, positionFits, fits0, fits1,
    belowMath, insideMath, aboveMath, highFits, lowFits, keys, keyCount0, keyCount1,
    empty0, empty1, countEmpty, weaker _ _ _ _ tailGoal⟩

/-! ### The assembly -/

/-- **The walk's accounting conditions for a removal, from the books.** For a token whose
position the books hold with liquidity (`PositionBooked`), an amount `0 < x` at most that
liquidity, what the token is owed for `x` below `2^127` on both sides, and a locked world that
carries the lock facts over preimages that list the position manager's two deltas: every
condition of `Lp.NegativeModifyCore` but its tail holds, with the two principal amounts the
statements' `Blanc.CL.principalDown`. -/
theorem Lp.negativeModifyCore_of_booked
    {S : List Bytes} {W : World} {a o : Address} {t : U256} {x min0 min1 : Nat} {recipient : Address}
    {site : Frame.Running} {access : Nat}
    (separate : o ≠ manager) (hx : 0 < x) (part : x ≤ positionLiquidity W (Lp.positionFor W t o))
    (booked : PositionBooked W (Lp.positionFor W t o))
    (fits : ∀ i : Fin 2, Lp.owedFor W t o x i < 2 ^ 127)
    (facts : Headline.LockFactsOn S W) (locked : Locked W)
    (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre o (Lp.poolKey W t).currency0 ∈ S)
    (tracked1 : deltaPre o (Lp.poolKey W t).currency1 ∈ S)
    (apart : Lp.WordsApart W t o)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient) :
    let child := modifyChild site.context (Lp.callbackWorld W a o) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    child.message.context.caller = o →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t x →
    child.checkpoint.world = Lp.callbackWorld W a o →
    Lp.NegativeModifyCore (o := o) W a t x min0 min1 site access fun _ _ _ _ => True := by
  intro child childCaller childRec childPacket childWorld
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
  let takeKey0 := currencyDeltaKey site.context (cw site.context 0x224)
  let takeKey1 := currencyDeltaKey site.context (cw site.context 0x244)
  -- The statements' amounts, and the two words that hold them.
  let P0 := Blanc.CL.principalDown 0 x (Lp.position W t).lo.val (Lp.position W t).hi.val
    (sqrtPrice W (Lp.poolKey W t)) (Blanc.V4.tick W (Lp.poolKey W t))
  let P1 := Blanc.CL.principalDown 1 x (Lp.position W t).lo.val (Lp.position W t).hi.val
    (sqrtPrice W (Lp.poolKey W t)) (Blanc.V4.tick W (Lp.poolKey W t))
  let a0 := Nat.toU256 P0
  let a1 := Nat.toU256 P1
  let principal := if tickW.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
    else if tickW.toInt < up.toInt then PoolManager.feesDeltaWord a0 a1
    else PoolManager.mask128W.and a1
  have owedEq : ∀ i : Fin 2, Lp.owedFor W t o x i =
      Blanc.CL.principalDown i x (Lp.position W t).lo.val (Lp.position W t).hi.val
        (sqrtPrice W (Lp.poolKey W t)) (Blanc.V4.tick W (Lp.poolKey W t)) +
        Lp.feesFor W t o i := fun _ => rfl
  have P0lt : P0 < 2 ^ 127 := by
    have h := fits 0
    rw [owedEq 0] at h
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  have P1lt : P1 < 2 ^ 127 := by
    have h := fits 1
    rw [owedEq 1] at h
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h
  have feeLt : ∀ i : Fin 2, Lp.feesFor W t o i < 2 ^ 127 := by
    intro i
    have h := fits i
    rw [owedEq i] at h
    exact Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h
  -- The frame's words, as the statements' position names them.
  have R : Lp.ModifyWords W t x C o := Lp.modifyWords childCaller childRec childPacket
  have hV : V = Lp.callbackWorld W a o := childWorld
  have hVState : V.state = W.state := by rw [hV, Lp.callbackWorld_state W a o]
  have owed : Lp.ModifyOwed W a t x C o := Lp.modifyOwed_of_booked booked part childPacket childRec
  have small : x ≤ 2 ^ 127 := owed.small
  have ticks : TickFacts V C := by
    rw [hV]
    exact Lp.tickFacts_of_booked booked hx part apart childPacket childRec
  have aligned := Lp.modify_aligned (x := x) booked childPacket
  have hbase : base = PoolManager.liftBase (Lp.poolKey W t) := R.base
  -- The memory word the active-liquidity store reads its slot from is the pool's base.
  have sameMemory : positionFeeEntryMemory C tickMemory = m := rfl
  obtain ⟨memorySize, _, baseWord, _, _, _, _⟩ := positionFeeMemory_facts V C true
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
  have rd : ∀ (i : Nat) (s : U256), (Lp.frameWords C)[i]? = some s → i < 4 →
      sget W2 C s = sget W C s := fun i s hi h4 =>
    R.sget_cleared apart hVState _ in0 in1 (lower = 0) (upper = 0) i hi h4
  have F : Lp.FeeReads W t old in0 in1 (sget written C (slot + 1)) (sget written C (slot + 2)) o :=
    R.feeReads_ticks apart hVState _
  have hdeq : d = intW (-(x : Int)) := (R.removed small).1
  have dNat : d.toNat = 2 ^ 256 - x := by
    rw [hdeq]
    exact (negWord_facts hx small).2.1
  have loHi : (Lp.position W t).lo.val ≤ 887272 :=
    le_of_lt (lt_of_lt_of_le owed.ordered owed.hiMax)
  have upLo : -887272 ≤ (Lp.position W t).hi.val :=
    le_of_lt (lt_of_le_of_lt owed.loMin owed.ordered)
  have hdI : d.toInt.bmod (2 ^ 128) = -(x : Int) := (R.removed small).2
  have liqW : positionLiquidity W (Lp.positionFor W t o) = old.toNat % 2 ^ 128 := F.liquidity_mod
  -- The position's liquidity covers the amount.
  have positionFits : positionLiquiditySum old d >>> (128 : Nat) = 0 :=
    liquiditySum_fits dNat (by rw [← liqW]; exact part)
  -- The pool's price, tick and active liquidity.
  have slot0Eq : slot0 = sget W C base := rd 0 base rfl (by decide)
  have tickEq : tickW.toInt = Blanc.V4.tick W (Lp.poolKey W t) := (R.price slot0Eq).1
  have sqrtEq : sqrtP.toNat = sqrtPrice W (Lp.poolKey W t) := (R.price slot0Eq).2.1
  have sqrtLt : sqrtP.toNat < 2 ^ 160 := (R.price slot0Eq).2.2
  have sqrtLt' : sqrtPrice W (Lp.poolKey W t) < 2 ^ 160 := by
    rw [← sqrtEq]
    exact sqrtLt
  have sqrtPos : 0 < sqrtPrice W (Lp.poolKey W t) :=
    Nat.lt_of_lt_of_le (by decide : 0 < Blanc.CL.TickMath.minSqrtPrice) booked.price.1
  have loLt : Blanc.CL.TickMath.sqrtPriceAtTick (Lp.position W t).lo.val < 2 ^ 160 :=
    Blanc.CL.TickMath.sqrtPriceAtTick_lt_two_pow_160 owed.loMin loHi
  have hiLt : Blanc.CL.TickMath.sqrtPriceAtTick (Lp.position W t).hi.val < 2 ^ 160 :=
    Blanc.CL.TickMath.sqrtPriceAtTick_lt_two_pow_160 upLo owed.hiMax
  have hpLo : pLo.toNat = Blanc.CL.TickMath.sqrtPriceAtTick (Lp.position W t).lo.val :=
    sqrtPriceWord_toNat owed.loMin loHi
  have hpUp : pUp.toNat = Blanc.CL.TickMath.sqrtPriceAtTick (Lp.position W t).hi.val :=
    sqrtPriceWord_toNat upLo owed.hiMax
  have loI : lo.toInt = (Lp.position W t).lo.val := R.ticks.1
  have upI : up.toInt = (Lp.position W t).hi.val := R.ticks.2
  have currentEq : current = sget W C (base + 3) := by
    change sget W2 C key = _
    rw [hkey]
    exact rd 3 (base + 3) rfl (by decide)
  have activeW : Blanc.V4.liquidity W (Lp.poolKey W t) = current.toNat % 2 ^ 128 := by
    rw [PoolManager.liquidity_eq, PoolManager.toNat_and_lowMask _ (by decide), R.liftWord,
      currentEq, hbase]
    rfl
  -- The fees.
  obtain ⟨fits0, fits1⟩ := F.fits feeLt
  -- The three routes' amounts.
  have lt1 : tickW.toInt < lo.toInt ↔
      Blanc.V4.tick W (Lp.poolKey W t) < (Lp.position W t).lo.val := by rw [tickEq, loI]
  have lt2 : tickW.toInt < up.toInt ↔
      Blanc.V4.tick W (Lp.poolKey W t) < (Lp.position W t).hi.val := by rw [tickEq, upI]
  have x128 : x < 2 ^ 128 := by omega
  have belowMath : tickW.toInt < lo.toInt →
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat
          (d.toInt.bmod (2 ^ 128)) = some a0.toInt ∧
        Blanc.CL.toInt128 a0.toInt = some a0.toInt := by
    intro h1
    rw [hdI, hpLo, hpUp]
    exact removalAmount0 hx x128
      (lt_min (Blanc.CL.TickMath.sqrtPriceAtTick_pos _) (Blanc.CL.TickMath.sqrtPriceAtTick_pos _))
      (Blanc.CL.principalDown_below x _ _ (lt1.mp h1)).1 P0lt
  have insideMath : ¬ tickW.toInt < lo.toInt → tickW.toInt < up.toInt →
      0 < sqrtP.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat
        (d.toInt.bmod (2 ^ 128)) = some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat
        (d.toInt.bmod (2 ^ 128)) = some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0 := by
    intro h1 h2
    have n1 : ¬ Blanc.V4.tick W (Lp.poolKey W t) < (Lp.position W t).lo.val :=
      fun h => h1 (lt1.mpr h)
    obtain ⟨e0, e1⟩ := Blanc.CL.principalDown_inside x (sqrtPrice W (Lp.poolKey W t)) n1
      (lt2.mp h2)
    have m0 := removalAmount0 hx x128
      (lt_min sqrtPos (Blanc.CL.TickMath.sqrtPriceAtTick_pos _)) e0 P0lt
    have m1 := removalAmount1 hx x128 loLt sqrtLt' e1 P1lt
    have covers : positionLiquidity W (Lp.positionFor W t o) ≤
        Blanc.V4.liquidity W (Lp.poolKey W t) := booked.active (Int.not_lt.mp n1) (lt2.mp h2)
    have liq : x ≤ positionLiquidity W (Lp.positionFor W t o) := part
    have newFits : new >>> (128 : Nat) = 0 :=
      liquiditySum_fits dNat (by rw [← activeW]; omega)
    rw [hdI, hpLo, hpUp, sqrtEq]
    exact ⟨sqrtPos, m0.1, m1.1, m0.2, m1.2, newFits⟩
  have aboveMath : ¬ tickW.toInt < lo.toInt → ¬ tickW.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat
          (d.toInt.bmod (2 ^ 128)) = some a1.toInt ∧
        Blanc.CL.toInt128 a1.toInt = some a1.toInt := by
    intro h1 h2
    rw [hdI, hpLo, hpUp]
    exact removalAmount1 hx x128 loLt hiLt
      (Blanc.CL.principalDown_above x (sqrtPrice W (Lp.poolKey W t))
        (fun h => h1 (lt1.mpr h)) (fun h => h2 (lt2.mpr h))).2 P1lt
  -- The two halves of the principal and of the fees, as the statements' amounts.
  have prin := removalPrincipal_toInt hx small owed.loMin owed.ordered owed.hiMax hpLo hpUp
    hdI loI upI sqrtLt belowMath
    (fun h1 h2 => ⟨(insideMath h1 h2).1, (insideMath h1 h2).2.1, (insideMath h1 h2).2.2.1,
      (insideMath h1 h2).2.2.2.1, (insideMath h1 h2).2.2.2.2.1⟩) aboveMath
  obtain ⟨pIn, pHigh, pLow⟩ := prin
  have pHigh' : (principal.arithmeticShiftRight 128).toInt = (P0 : Int) := by
    dsimp only [P0]
    rw [← sqrtEq, ← tickEq]
    exact pHigh
  have pLow' : (U256.signextend 0xf principal).toInt = (P1 : Int) := by
    dsimp only [P1]
    rw [← sqrtEq, ← tickEq]
    exact pLow
  obtain ⟨fHigh, fLow, fIn⟩ := F.word (fees := fees) fits0 fits1 rfl
  have sum0 : P0 + Lp.feesFor W t o 0 < 2 ^ 127 := by
    have h := fits 0
    rw [owedEq 0] at h
    exact h
  have sum1 : P1 + Lp.feesFor W t o 1 < 2 ^ 127 := by
    have h := fits 1
    rw [owedEq 1] at h
    exact h
  have highFits : U256.signextend 0xf
        (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 := by
    apply signextend_of_inI128
    rw [Proof.toInt_add_small pIn fIn, pHigh', fHigh]
    unfold Blanc.CL.InI
    rw [show (128 : Nat) - 1 = 127 from rfl]
    constructor <;> omega
  have lowFits : U256.signextend 0xf
        (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees := by
    apply signextend_of_inI128
    rw [Proof.toInt_add_small (inI128_signextend principal) (inI128_signextend fees), pLow',
      fLow]
    unfold Blanc.CL.InI
    rw [show (128 : Nat) - 1 = 127 from rfl]
    constructor <;> omega
  -- The two slots TAKE_PAIR reads.
  have siteRec : site.context.recipient = o := childCaller
  obtain ⟨tk0, tk1⟩ := Lp.takeKey_eq (W := W) siteRec sitePacket
  have distinct : (Lp.poolKey W t).currency0 ≠ (Lp.poolKey W t).currency1 := by
    intro same
    have h : (Lp.poolKey W t).currency0.toU256.toNat < (Lp.poolKey W t).currency1.toU256.toNat :=
      booked.currencies
    rw [same] at h
    exact Nat.lt_irrefl _ h
  obtain ⟨k01, k0c, k1c⟩ := Lp.takeKeys_apart preApart tracked0 tracked1 distinct
  have keys : takeKey0 ≠ takeKey1 := fun e => k01 (tk0.symm.trans (e.trans tk1))
  have keyCount0 : takeKey0 ≠ PoolManager.countSlotU256 := fun e => k0c (tk0.symm.trans e)
  have keyCount1 : takeKey1 ≠ PoolManager.countSlotU256 := fun e => k1c (tk1.symm.trans e)
  have empty0 : tget V C takeKey0 = 0 := by
    rw [hV]
    exact (congrArg (tget (Lp.callbackWorld W a o) C) tk0).trans
      (Lp.callbackWorld_delta_clear separate facts locked preApart childRec tracked0)
  have empty1 : tget V C takeKey1 = 0 := by
    rw [hV]
    exact (congrArg (tget (Lp.callbackWorld W a o) C) tk1).trans
      (Lp.callbackWorld_delta_clear separate facts locked preApart childRec tracked1)
  have countEmpty : tget V C PoolManager.countSlotU256 = 0 := by
    rw [hV]
    exact Lp.callbackWorld_count_clear separate facts locked childRec
  exact ⟨a0, a1, owed, ticks, fun _ => aligned.1, fun _ => aligned.2, positionFits, fits0,
    fits1, belowMath, insideMath, aboveMath, highFits, lowFits, keys, keyCount0, keyCount1,
    empty0, empty1, countEmpty, True.intro⟩

/-- **The walk's accounting conditions for a removal, from a ghost related to the world.** As
`Lp.negativeModifyCore_of_booked`, with the books' facts of the token's position read off the
model refinement (`Proof.RelOn`) over preimages that list the position's. -/
theorem Lp.negativeModifyCore_of_books
    {S : List Bytes} {G : Proof.Ghost} {W : World} {a o : Address} {t : U256} {x min0 min1 : Nat}
    {recipient : Address} {site : Frame.Running} {access : Nat}
    (separate : o ≠ manager) (hx : 0 < x) (part : x ≤ positionLiquidity W (Lp.positionFor W t o))
    (related : Proof.RelOn S W G) (listed : ∀ pre ∈ (Lp.positionFor W t o).readPre, pre ∈ S)
    (fits : ∀ i : Fin 2, Lp.owedFor W t o x i < 2 ^ 127)
    (facts : Headline.LockFactsOn S W) (locked : Locked W)
    (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre o (Lp.poolKey W t).currency0 ∈ S)
    (tracked1 : deltaPre o (Lp.poolKey W t).currency1 ∈ S)
    (apart : Lp.WordsApart W t o)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient) :
    let child := modifyChild site.context (Lp.callbackWorld W a o) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    child.message.context.caller = o →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t x →
    child.checkpoint.world = Lp.callbackWorld W a o →
    Lp.NegativeModifyCore (o := o) W a t x min0 min1 site access fun _ _ _ _ => True :=
  Lp.negativeModifyCore_of_booked separate hx part
    (positionBooked_of_relOn related listed (Nat.lt_of_lt_of_le hx part)) fits facts locked
    preApart tracked0 tracked1 apart sitePacket

end Blanc.V4
