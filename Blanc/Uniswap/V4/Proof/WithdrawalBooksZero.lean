import Blanc.Uniswap.V4.Proof.WithdrawalBooksCore

/-!
# The walk's accounting conditions for a zero-amount removal, from the books

A withdrawal of amount `0` collects the token's fees. The gas walk of its `modifyLiquidity` call
takes `Lp.ZeroModifyContinuation` (`WithdrawalModifyGas.lean`): ten conditions on the manager's
books, then four on the two takes' transfers. `Lp.ZeroModifyBooks` names the first ten;
`Lp.zeroModifyBooks_of_booked` proves them from the books at the world the withdrawal starts in,
and `Lp.ZeroModifyContinuation.books` shows they are the walk's own.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager (intW)
open Blanc.Lift.UniswapV4.PoolManager.GasModify
open Blanc.Lift.UniswapV4.PositionManager.GasCallback

/-- **What the walk of a zero-amount removal takes of the manager's books**: the ten conditions of
`Lp.ZeroModifyContinuation` that precede the two takes' transfers, over the same words. -/
def Lp.ZeroModifyBooks (W : World) (a : Address) (t : U256) (site : Frame.Running)
    (access : Nat) : Prop :=
  let child := modifyChild site.context (Lp.callbackWorld W a) site.state
    (Lp.vals W a t 0) site.state.machine.gasLeft access
  let C := child.message.context
  let V := child.checkpoint.world
  let base := poolSlot C
  let lo := U256.signextend 2 (cw C 0xa4)
  let hi := U256.signextend 2 (cw C 0xc4)
  let slot := PoolManager.positionSlot base C.caller lo hi (cw C 0x104)
  let liq := (sget V C slot).and PoolManager.mask128W
  let growth0 := PoolManager.insideWord V C.recipient base lo hi 1
  let growth1 := PoolManager.insideWord V C.recipient base lo hi 2
  let key0 := currencyDeltaKey site.context (cw site.context 0x224)
  let key1 := currencyDeltaKey site.context (cw site.context 0x244)
  Lp.ModifyOwed W a t 0 C ∧ liq ≠ 0 ∧
  (growth0 - sget V C (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 ∧
  (growth1 - sget V C (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 ∧
  key0 ≠ key1 ∧ key0 ≠ PoolManager.countSlotU256 ∧ key1 ≠ PoolManager.countSlotU256 ∧
  tget V C key0 = 0 ∧ tget V C key1 = 0 ∧ tget V C PoolManager.countSlotU256 = 0

/-- The book conditions are the walk's own: its first ten. -/
theorem Lp.ZeroModifyContinuation.books {W : World} {a : Address} {t : U256}
    {site : Frame.Running} {access g0 g1 d0 d1 : Nat}
    (inputs : Lp.ZeroModifyContinuation W a t site access g0 g1 d0 d1) :
    Lp.ZeroModifyBooks W a t site access := by
  unfold Lp.ZeroModifyContinuation at inputs
  obtain ⟨owed, held, fits0, fits1, keys, keyCount0, keyCount1, empty0, empty1, countEmpty, _⟩ :=
    inputs
  exact ⟨owed, held, fits0, fits1, keys, keyCount0, keyCount1, empty0, empty1, countEmpty⟩

/-- **The walk's book conditions for a zero-amount removal, from the books.** For a token whose
position the books hold with liquidity (`PositionBooked`), the fees owed to it below `2^127` on
both sides, and a locked world that carries the lock facts over preimages that list the position
manager's two deltas. -/
theorem Lp.zeroModifyBooks_of_booked
    {S : List Bytes} {W : World} {a : Address} {t : U256} {recipient : Address}
    {site : Frame.Running} {access : Nat}
    (holds : 0 < Lp.liquidity W t)
    (booked : PositionBooked W (Lp.position W t))
    (fits : ∀ i : Fin 2, Lp.feesOwed W t i < 2 ^ 127)
    (facts : Headline.LockFactsOn S W) (locked : Locked W)
    (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre Posm.addr (Lp.poolKey W t).currency0 ∈ S)
    (tracked1 : deltaPre Posm.addr (Lp.poolKey W t).currency1 ∈ S)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.vals W a t 0) site.state.machine.gasLeft access
    child.message.context.caller = Posm.addr →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t 0 →
    child.checkpoint.world = Lp.callbackWorld W a →
    Lp.ZeroModifyBooks W a t site access := by
  intro child childCaller childRec childPacket childWorld
  let C := child.message.context
  let V := child.checkpoint.world
  let base := poolSlot C
  let lo := U256.signextend 2 (cw C 0xa4)
  let up := U256.signextend 2 (cw C 0xc4)
  let slot := PoolManager.positionSlot base C.caller lo up (cw C 0x104)
  let liq := (sget V C slot).and PoolManager.mask128W
  let growth0 := PoolManager.insideWord V C.recipient base lo up 1
  let growth1 := PoolManager.insideWord V C.recipient base lo up 2
  let key0 := currencyDeltaKey site.context (cw site.context 0x224)
  let key1 := currencyDeltaKey site.context (cw site.context 0x244)
  -- The frame's words, as the statements' position names them.
  have R : Lp.ModifyWords W t 0 C := Lp.modifyWords childCaller childRec childPacket
  have hV : V = Lp.callbackWorld W a := childWorld
  have hVState : V.state = W.state := by rw [hV, Lp.callbackWorld_state]
  have owed : Lp.ModifyOwed W a t 0 C :=
    Lp.modifyOwed_of_booked booked (Nat.zero_le _) childPacket childRec
  have F : Lp.FeeReads W t (sget V C slot) growth0 growth1 (sget V C (slot + 1))
      (sget V C (slot + 2)) := R.feeReads_at hVState
  have held : liq ≠ 0 := by
    intro zero
    have h := congrArg U256.toNat zero
    rw [F.liquidity, show (0 : U256).toNat = 0 from rfl] at h
    omega
  obtain ⟨fits0, fits1⟩ := F.fits fits
  -- The two slots TAKE_PAIR reads.
  have siteRec : site.context.recipient = Posm.addr := childCaller
  obtain ⟨tk0, tk1⟩ := Lp.takeKey_eq (W := W) siteRec sitePacket
  have distinct : (Lp.poolKey W t).currency0 ≠ (Lp.poolKey W t).currency1 := by
    intro same
    have h : (Lp.poolKey W t).currency0.toU256.toNat < (Lp.poolKey W t).currency1.toU256.toNat :=
      booked.currencies
    rw [same] at h
    exact Nat.lt_irrefl _ h
  obtain ⟨k01, k0c, k1c⟩ := Lp.takeKeys_apart preApart tracked0 tracked1 distinct
  have keys : key0 ≠ key1 := fun e => k01 (tk0.symm.trans (e.trans tk1))
  have keyCount0 : key0 ≠ PoolManager.countSlotU256 := fun e => k0c (tk0.symm.trans e)
  have keyCount1 : key1 ≠ PoolManager.countSlotU256 := fun e => k1c (tk1.symm.trans e)
  have empty0 : tget V C key0 = 0 := by
    rw [hV]
    exact (congrArg (tget (Lp.callbackWorld W a) C) tk0).trans
      (Lp.callbackWorld_delta_clear facts locked preApart childRec tracked0)
  have empty1 : tget V C key1 = 0 := by
    rw [hV]
    exact (congrArg (tget (Lp.callbackWorld W a) C) tk1).trans
      (Lp.callbackWorld_delta_clear facts locked preApart childRec tracked1)
  have countEmpty : tget V C PoolManager.countSlotU256 = 0 := by
    rw [hV]
    exact Lp.callbackWorld_count_clear facts locked childRec
  exact ⟨owed, held, fits0, fits1, keys, keyCount0, keyCount1, empty0, empty1, countEmpty⟩

/-- **The walk's book conditions for a zero-amount removal, from a ghost related to the world.**
As `Lp.zeroModifyBooks_of_booked`, with the books' facts of the token's position read off the
model refinement (`Proof.RelOn`) over preimages that list the position's. -/
theorem Lp.zeroModifyBooks_of_books
    {S : List Bytes} {G : Proof.Ghost} {W : World} {a : Address} {t : U256} {recipient : Address}
    {site : Frame.Running} {access : Nat}
    (holds : 0 < Lp.liquidity W t)
    (related : Proof.RelOn S W G) (listed : ∀ pre ∈ (Lp.position W t).readPre, pre ∈ S)
    (fits : ∀ i : Fin 2, Lp.feesOwed W t i < 2 ^ 127)
    (facts : Headline.LockFactsOn S W) (locked : Locked W)
    (preApart : Proof.PreApart (S ++ constantPres))
    (tracked0 : deltaPre Posm.addr (Lp.poolKey W t).currency0 ∈ S)
    (tracked1 : deltaPre Posm.addr (Lp.poolKey W t).currency1 ∈ S)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.vals W a t 0) site.state.machine.gasLeft access
    child.message.context.caller = Posm.addr →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t 0 →
    child.checkpoint.world = Lp.callbackWorld W a →
    Lp.ZeroModifyBooks W a t site access :=
  Lp.zeroModifyBooks_of_booked holds (positionBooked_of_relOn related listed holds) fits facts
    locked preApart tracked0 tracked1 sitePacket

end Blanc.V4
