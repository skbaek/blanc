import Blanc.Uniswap.V4.Proof.WithdrawalPaymentFloors
import Blanc.Uniswap.V4.Proof.WithdrawalCommittedTakes

/-! # Take grants recorded in the funded withdrawal callback -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback

private theorem take_currency_of_packet {a b x y v u : U256}
    (same : PoolManager.GasUnlock.takePacket a x v = PoolManager.GasUnlock.takePacket b y u) :
    a = b := by
  have read (c r z : U256) :
      Bytes.toU256 (((PoolManager.GasUnlock.takePacket c r z).drop 4).take 32) = c := by
    unfold PoolManager.GasUnlock.takePacket
    change Bytes.toU256 ((([0x0b, 0x0d, 0x9c, 0x09] ++ c.toBytes ++ r.toBytes ++ z.toBytes).drop
      ([0x0b, 0x0d, 0x9c, 0x09] : Bytes).length).take 32) = c
    rw [List.append_assoc, List.append_assoc, List.drop_left, ← U256.length_toBytes c,
      List.take_left, U256.toU256_toBytes]
  exact (read a x v).symm.trans ((congrArg (fun bytes : Bytes => Bytes.toU256 ((bytes.drop 4).take 32)) same).trans
    (read b y u))

private theorem selector_of_take {c : Call} {inside : List Item} {ctx : CallContext} {currency selected amount : U256}
    {w : World} (take : TakeCall ctx currency selected amount w c inside) :
    calldataSelector c.message.context.calldata = selTake := by
  rw [take.2.2.2.2.2.2.1]
  simp only [PoolManager.GasUnlock.takePacket, List.append_assoc,
    calldataSelector_append_four (by rfl : ([0x0b, 0x0d, 0x9c, 0x09] : Bytes).length = 4)]
  decide +kernel

/-- A raw positive token take is the second arm. The actual manager call therefore carries
the grant and the depth checked in that arm, including when the native arm also ran. -/
theorem funded_token_take_grant {min0 min1 : Nat} {P : World → Prop} {g0 d0 gas depth : Nat}
    {W : World} {a recipient token : Address} {t : U256} {x : Nat} {items : List Item}
    {ctx : CallContext} {arm : CallMade} {amount : U256}
    (recorded : Lp.WithdrawalFundedCalls P g0 d0 gas depth W a t x min0 min1 recipient items)
    (admitted : Lp.Admits recipient) (native : Lp.currency W t 0 = 0)
    (currency : Lp.currency W t 1 = token) (nonzero : token ≠ 0)
    (found : Item.call arm.call arm.inside arm.after ∈ items)
    (take : TakeCall ctx token.toU256 recipient.toU256 amount arm.call.start arm.call arm.inside) :
    TakeHasGasDepth gas depth arm.call := by
  obtain ⟨site, access, after, middle, delta, fees, _, packet, rows⟩ := recorded
  obtain ⟨row, member, atArm⟩ := CallsAre.row_of_mem rows found
  have sel := selector_of_take take
  have tokenPacket := take.2.2.2.2.2.2.1
  obtain ⟨first, second, chosen⟩ := withdrawalCallback_paymentWords (after := after) packet admitted native currency
  rcases List.mem_cons.mp member with rfl | rest
  · rw [atArm.1.2.1] at sel
    change calldataSelector (modifyCalldata _) = selTake at sel
    simp only [modifyCalldata, List.append_assoc,
      calldataSelector_append_four (by rfl : ([0x5a, 0x6b, 0xcf, 0xda] : Bytes).length = 4)] at sel
    exact ((by decide +kernel : (0x5a6bcfda : Nat) ≠ selTake) sel).elim
  · simp only [takePairObservedCalls, QueryObservation.leaf, List.mem_append, List.mem_singleton] at rest
    rcases rest with ((rfl | left) | rfl) | right
    · rw [atArm.1.2.2.2, calldataSelector_append_four
        (by rfl : ([0xf1, 0x35, 0xba, 0xaa] : Bytes).length = 4)] at sel
      exact ((by decide +kernel : (0xf135baaa : Nat) ≠ selTake) sel).elim
    · by_cases zero : delta.arithmeticShiftRight 128 = 0
      · rw [takeCalls, ite_eq_left zero] at left
        exact (List.not_mem_nil left).elim
      · rw [takeCalls, ite_eq_right zero] at left
        obtain rfl := List.mem_singleton.mp left
        have otherPacket := atArm.1.2.2.2.2.2.2.1
        rw [first] at otherPacket
        have eq := take_currency_of_packet (tokenPacket.symm.trans otherPacket)
        rw [toAddress_toU256] at eq
        exact (nonzero (Address.toU256_inj eq)).elim
    · rw [atArm.1.2.2.2, calldataSelector_append_four
        (by rfl : ([0xf1, 0x35, 0xba, 0xaa] : Bytes).length = 4)] at sel
      exact ((by decide +kernel : (0xf135baaa : Nat) ≠ selTake) sel).elim
    · by_cases zero : U256.signextend 0xf delta = 0
      · rw [takeCalls, ite_eq_left zero] at right
        exact (List.not_mem_nil right).elim
      · rw [takeCalls, ite_eq_right zero] at right
        obtain rfl := List.mem_singleton.mp right
        exact atArm.2

end Blanc.V4.Headline
