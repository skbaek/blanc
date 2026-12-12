import Blanc.Composition.Uniswap.V4.Usdc.V1SupplyLedger
import Blanc.Uniswap.V4.Usdc.V2Guards
import Blanc.Composition.Uniswap.V4.Usdc.V2TransferBody

/-! # Burning USDC under V2 and V2.1

The caller balance is read before the supply update. Both subtractions
therefore use the starting world, with the same amount on both sides. -/

namespace Blanc.V4.Usdc.RawBurn

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.SolcPush (tag byte)
open Blanc.Lift.Usdc.ImplV2 (t_23ac_c45)

structure Tags where
  minter : UInt8 × UInt8
  caller : UInt8 × UInt8
  balance : UInt8 × UInt8
  enough : UInt8 × UInt8
  supply : UInt8 × UInt8
  writeSupply : UInt8 × UInt8
  store : UInt8 × UInt8
  debit : UInt8 × UInt8
  subIndex : Nat
  paused : SFunc
  nonMinter : SFunc
  blocked : SFunc
  zero : SFunc
  low : SFunc

variable (t : Tags)

def writeSupply : SFunc :=
  (.dest (.next (byte 0x0b) (.next (.plain .sstore)
    (.next (tag t.store) (.next (.plain (.dup 1)) (.next (.plain (.dup 4))
    (.next (tag t.debit) (.callNext t.subIndex t_23ac_c45))))))))

def supply : SFunc :=
  (.dest (.next (byte 0x0b) (.next (.plain .sload)
    (.next (tag t.writeSupply) (.next (.plain (.swap 0)) (.next (.plain (.dup 4))
    (.next (tag t.debit) (.callNext t.subIndex (writeSupply t)))))))))

def enough : SFunc :=
  (.dest (.next (.plain (.dup 2)) (.next (.plain (.dup 1))
    (.next (.plain .lt) (.next (.plain .iszero) (.next (tag t.supply) (.branch t.low (supply t))))))))

def readBalance : SFunc :=
  (.dest (.next (.plain .caller) (.next (byte 0x00)
    (.next (.plain (.swap 0)) (.next (.plain (.dup 1)) (.next (.plain .mstore)
    (.next (byte 0x09) (.next (byte 0x20) (.next (.plain .mstore)
    (.next (byte 0x40) (.next (.plain (.swap 0)) (.next (.plain .keccak256)
    (.next (.plain .sload) (.next (.plain (.dup 2)) (.next (tag t.enough) (.branch t.zero (enough t)))))))))))))))))

def minter : SFunc :=
  Guards.minter t.caller t.nonMinter (Guards.caller t.balance t.blocked (readBalance t))

def handler : SFunc :=
  (.dest (.next (byte 0x01) (.next (.plain .sload)
    (.next Guards.shift (.next (.plain (.swap 0)) (.next (.plain .div)
    (.next (byte 0xff) (.next (.plain .and) (.next (.plain .iszero)
    (.next (tag t.minter) (.branch t.paused (minter t))))))))))))

structure Failures : Prop where
  paused : t.paused.alwaysHalts = true
  nonMinter : t.nonMinter.alwaysHalts = true
  blocked : t.blocked.alwaysHalts = true
  zero : t.zero.alwaysHalts = true
  low : t.low.alwaysHalts = true

variable {F x y : Frame.Run.Node} {c : Cert} {w : World} {addIndex : Nat}
    {bal amount d u : U256} {rest : List U256}

private theorem storeBalance {debit : U256}
    (hs : SFunc.RunSpine c x t_23ac_c45 (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = debit :: bal :: u :: amount :: d :: rest)
    (hw : x.start.state.world = w) :
    LocatedReturn F (fun r => r.start.state.stack = rest ∧
      V1BalanceStore F.start.context.caller debit.toNat w r.start.state.world ∧
      (mapPre (addrWord F.start.context.caller) 9, 0) ∈ usdcFrameRefs F) x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_23ac_c45 at hs
  step_to_hash
  refine LocatedReturn.hashPair hs hc hst hm hw (v1MappingInput x.start.state.memory F.start.context.caller) ?_
  intro nx hs hc hst hm hw seen
  step_spine_all
  refine LocatedReturn.store hs hc hst hm hw (v1BalanceKey_toNat F.start.context.caller) ?_
  intro nx post hs hc hst hm hw written
  rw [asUsdc] at written
  step_spine_all
  refine LocatedReturn.logTopics (topics := [_, _]) hs hc hst rfl hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine LocatedReturn.logThree hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ out _ world _ last same
  cases Option.some.inj (ended.symm.trans same)
  rw [world]
  exact ⟨out, ⟨written.writes, written.other⟩, frameHashSeen (beq_iff_eq.mpr asUsdc) seen⟩

private theorem storeTotal {total : U256}
    (arith : Arithmetic c addIndex t.subIndex)
    (hs : SFunc.RunSpine c x (writeSupply t) (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = total :: bal :: u :: amount :: d :: rest)
    (hw : x.start.state.world = w)
    (loaded : bal.toNat = usdcWord w F.start.context.caller)
    (decrease : total.toNat + amount.toNat = sload usdc w 11) :
    LocatedReturn F (fun r => r.start.state.stack = rest ∧
      V1SupplyEffect F F.start.context.caller w r.start.state.world) x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold writeSupply at hs
  step_spine_all
  refine LocatedReturn.store hs hc hst hm hw (show (Bytes.toU256 [11]).toNat = 11 from rfl) ?_
  intro nx mid hs hc hst hm hw first
  rw [asUsdc] at first
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ cont back
  obtain ⟨less, returned, kept⟩ := arith.sub load run stack world
  intro loc last eq
  obtain ⟨out, second, seen⟩ := storeBalance cont back asUsdc returned kept loc last eq
  refine ⟨out, mid, _, _, first, second, seen, ?_⟩
  intro _
  omega

theorem run (arith : Arithmetic c addIndex t.subIndex) (fail : Failures t)
    (hs : SFunc.RunSpine c x (handler t) (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = amount :: d :: rest)
    (hw : x.start.state.world = w) :
    LocatedReturn F (fun r => r.start.state.stack = rest ∧
      V1SupplyEffect F F.start.context.caller w r.start.state.world) x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold handler at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts fail.paused).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold minter Guards.minter Guards.caller at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts fail.nonMinter).elim) ?_
  intro nx _ hs hc hst hm hw
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts fail.blocked).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold readBalance at hs
  step_to_hash
  refine LocatedReturn.hashPair hs hc hst hm hw (v1MappingInput _ F.start.context.caller) ?_
  intro nx hs hc hst hm hw _
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts fail.zero).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold enough at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts fail.low).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold supply at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ cont back
  rw [asUsdc] at stack
  obtain ⟨less, returned, kept⟩ := arith.sub load run stack world
  exact storeTotal t arith cont back asUsdc returned kept (sload_balance _ _) less

open Blanc.Lift.Usdc.ImplV2 in
def v2 : Tags :=
  ⟨(0x22, 0x02), (0x22, 0x6a), (0x22, 0xd3), (0x23, 0x39),
    (0x23, 0x92), (0x23, 0x9f), (0x23, 0xac), (0x41, 0x23), 78,
    t_219c_c45, t_221a_c45, t_2283_c45, t_22e9_c45, t_2342_c45⟩

theorem v2Failures : Failures v2 := by
  constructor <;> decide +kernel

open Blanc.Lift.Usdc.ImplV2_1 in
def v21 : Tags :=
  ⟨(0x21, 0x78), (0x21, 0xe0), (0x22, 0x49), (0x22, 0xaf),
    (0x23, 0x08), (0x23, 0x15), (0x23, 0x22), (0x3d, 0x4c), 76,
    t_2112_c47, t_2190_c47, t_21f9_c47, t_225f_c47, t_22b8_c47⟩

theorem v21Failures : Failures v21 := by
  constructor <;> decide +kernel

end Blanc.V4.Usdc.RawBurn
