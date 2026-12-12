import Blanc.Lift.LocatedWordStore
import Blanc.Composition.Uniswap.V4.Usdc.V1MintBody
import Blanc.Uniswap.V4.Usdc.V2Guards
import Blanc.Composition.Uniswap.V4.Usdc.V2TransferBody

/-! # Mint in FiatToken V2 and V2.1

The two credits use the same amount. The balance read follows the supply
write, and the last write reduces the caller's quota. -/

namespace Blanc.V4.Usdc.RawMint

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline V1Walk
open Blanc.Lift.SolcPush (tag byte addressMask)
open Blanc.Lift.Usdc.ImplV2 (t_20c0_c44)

variable {c : Cert} {F x y : Frame.Run.Node} {target : Address}
  {u v p quota amount d : U256} {rest : List U256} {w : World}

/-- The observed minter quota write. -/
def Quota (F : Frame.Run.Node) (before after : World) : Prop :=
  (mapPre (addrWord F.start.context.caller) 13, 0) ∈ usdcFrameRefs F ∧
    ∃ value, LocatedWordStore F usdc (hashSlot (mapPre (addrWord F.start.context.caller) 13) 0)
      value before after

theorem Quota.effect {after : World} (h : Quota F w after) :
    V1QuotaEffect F F.start.context.caller w after := by
  obtain ⟨seen, value, write⟩ := h
  exact ⟨seen, value, write.toWordStore⟩

/-- The final quota store and two logs are shared by V2 through V2.2. -/
theorem quotaStore {remaining : U256}
    (hs : SFunc.RunSpine c x t_20c0_c44 (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = remaining :: quota :: u :: v :: p :: amount :: target.toU256 ::
      d :: rest)
    (hw : x.start.state.world = w) :
    LocatedReturn F (fun r => (∃ b, r.start.state.stack = b :: rest) ∧
      Quota F w r.start.state.world) x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_20c0_c44 at hs
  step_to_hash
  refine LocatedReturn.hashPair hs hc hst hm hw
    (show _ = mapPre (addrWord F.start.context.caller) 13 from
      readMapping x.start.state.memory F.start.context.caller.toU256 13) ?_
  intro nx hs hc hst hm hw seen
  step_spine_all
  refine LocatedReturn.storeAt hs hc hst hm hw
    (hashSlot_zero (mapPre (addrWord F.start.context.caller) 13)).symm ?_
  intro nx post hs hc hst hm hw written site
  rw [asUsdc] at written
  step_spine_all
  refine LocatedReturn.logThree hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine LocatedReturn.logThree hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ out _ world _ last same
  cases Option.some.inj (ended.symm.trans same)
  rw [world]
  exact ⟨⟨_, out⟩, frameHashSeen (beq_iff_eq.mpr asUsdc) seen, _, written, _, site⟩

structure Tags where
  minter : UInt8 × UInt8
  checkCaller : UInt8 × UInt8
  checkTarget : UInt8 × UInt8
  checkRecipient : UInt8 × UInt8
  checkAmount : UInt8 × UInt8
  checkQuota : UInt8 × UInt8
  readSupply : UInt8 × UInt8
  supply : UInt8 × UInt8
  balance : UInt8 × UInt8
  quotaStore : UInt8 × UInt8
  credit : UInt8 × UInt8
  debit : UInt8 × UInt8
  addIndex : Nat
  subIndex : Nat
  paused : SFunc
  nonMinter : SFunc
  callerBlocked : SFunc
  targetBlocked : SFunc
  noRecipient : SFunc
  noAmount : SFunc
  low : SFunc

variable (t : Tags)

def balance : SFunc :=
  (.dest (.next addressMask (.next (.plain (.dup 7))
    (.next (.plain .and) (.next (byte 0x00) (.next (.plain (.swap 0))
    (.next (.plain (.dup 1)) (.next (.plain .mstore) (.next (byte 0x09)
    (.next (byte 0x20) (.next (.plain .mstore) (.next (byte 0x40)
    (.next (.plain (.swap 0)) (.next (.plain .keccak256) (.next (.plain .sstore)
    (.next (tag t.quotaStore) (.next (.plain (.dup 1)) (.next (.plain (.dup 6))
    (.next (tag t.debit) (.callNext t.subIndex t_20c0_c44))))))))))))))))))))

def supply : SFunc :=
  (.dest (.next (byte 0x0b) (.next (.plain .sstore)
    (.next addressMask (.next (.plain (.dup 6)) (.next (.plain .and)
    (.next (byte 0x00) (.next (.plain (.swap 0)) (.next (.plain (.dup 1))
    (.next (.plain .mstore) (.next (byte 0x09) (.next (byte 0x20)
    (.next (.plain .mstore) (.next (byte 0x40) (.next (.plain (.swap 0))
    (.next (.plain .keccak256) (.next (.plain .sload) (.next (tag t.balance)
    (.next (.plain (.swap 0)) (.next (.plain (.dup 6)) (.next (tag t.credit)
    (.callNext t.addIndex (balance t)))))))))))))))))))))))

def readSupply : SFunc :=
  (.dest (.next (byte 0x0b) (.next (.plain .sload)
    (.next (tag t.supply) (.next (.plain (.swap 0)) (.next (.plain (.dup 6))
    (.next (tag t.credit) (.callNext t.addIndex (supply t)))))))))

def checkQuota : SFunc :=
  (.dest (.next (.plain .caller) (.next (byte 0x00)
    (.next (.plain (.swap 0)) (.next (.plain (.dup 1)) (.next (.plain .mstore)
    (.next (byte 0x0d) (.next (byte 0x20) (.next (.plain .mstore)
    (.next (byte 0x40) (.next (.plain (.swap 0)) (.next (.plain .keccak256)
    (.next (.plain .sload) (.next (.plain (.dup 0)) (.next (.plain (.dup 5))
    (.next (.plain .gt) (.next (.plain .iszero) (.next (tag t.readSupply) (.branch t.low (readSupply t))))))))))))))))))))

def checkAmount : SFunc :=
  (.dest (.next (byte 0x00) (.next (.plain (.dup 4))
    (.next (.plain .gt) (.next (tag t.checkQuota) (.branch t.noAmount (checkQuota t)))))))

def checkRecipient : SFunc :=
  (.dest (.next addressMask (.next (.plain (.dup 5))
    (.next (.plain .and) (.next (tag t.checkAmount) (.branch t.noRecipient (checkAmount t)))))))

def checkCaller : SFunc :=
  Guards.caller t.checkTarget t.callerBlocked
    (Guards.account 4 t.checkRecipient t.targetBlocked (checkRecipient t))

def minter : SFunc := Guards.minter t.checkCaller t.nonMinter (checkCaller t)

def handler : SFunc := Guards.pause t.minter t.paused (minter t)

private theorem storeBalance {credit : U256}
    (arith : Arithmetic c t.addIndex t.subIndex)
    (hs : SFunc.RunSpine c x (balance t) (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = credit :: quota :: u :: v :: p :: amount :: target.toU256 ::
      d :: rest)
    (hw : x.start.state.world = w) :
    LocatedReturn F (fun r => (∃ b, r.start.state.stack = b :: rest) ∧
      ∃ post, V1BalanceStore target credit.toNat w post ∧
        (mapPre (addrWord target) 9, 0) ∈ usdcFrameRefs F ∧
        V1QuotaEffect F F.start.context.caller post r.start.state.world) x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold balance at hs
  step_to_hash
  change Memory.ByteEq _ ((x.start.state.memory.write 0 (target.toU256 &&& encodedMask).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [show target.toU256 &&& encodedMask = target.toU256 from Address.toU256_and_mask160 target] at hm
  refine LocatedReturn.hashPair hs hc hst hm hw (v1MappingInput _ target) ?_
  intro nx hs hc hst hm hw seen
  refine LocatedReturn.store hs hc hst hm hw (v1BalanceKey_toNat target) ?_
  intro nx post hs hc hst hm hw written
  rw [asUsdc] at written
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ cont back
  obtain ⟨_, returned, kept⟩ := arith.sub load run stack world
  intro loc last eq
  obtain ⟨out, updated⟩ := quotaStore cont back asUsdc returned kept loc last eq
  exact ⟨out, post, ⟨written.writes, written.other⟩, frameHashSeen (beq_iff_eq.mpr asUsdc) seen,
    updated.effect⟩

private theorem storeSupply {total : U256}
    (arith : Arithmetic c t.addIndex t.subIndex)
    (hs : SFunc.RunSpine c x (supply t) (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = total :: quota :: u :: v :: p :: amount :: target.toU256 ::
      d :: rest)
    (hw : x.start.state.world = w)
    (increase : total.toNat = sload usdc w 11 + amount.toNat) :
    LocatedReturn F (fun r => (∃ b, r.start.state.stack = b :: rest) ∧
      V1MintEffect F target F.start.context.caller w r.start.state.world) x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold supply at hs
  step_spine_all
  refine LocatedReturn.store hs hc hst hm hw (show (Bytes.toU256 [11]).toNat = 11 from rfl) ?_
  intro nx mid hs hc hst hm hw first
  rw [asUsdc] at first
  step_to_hash
  change Memory.ByteEq _ ((x.start.state.memory.write 0 (target.toU256 &&& encodedMask).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [show target.toU256 &&& encodedMask = target.toU256 from Address.toU256_and_mask160 target] at hm
  refine LocatedReturn.hashPair hs hc hst hm hw (v1MappingInput _ target) ?_
  intro nx hs hc hst hm hw _
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ cont back
  rw [asUsdc] at stack
  obtain ⟨more, returned, kept⟩ := arith.add load run stack world
  rw [sload_balance] at more
  intro loc last eq
  obtain ⟨out, post, second, seen, updated⟩ := storeBalance t arith cont back asUsdc returned kept loc last eq
  refine ⟨out, post, ⟨mid, _, _, first, second, seen, ?_⟩, updated⟩
  intro diff
  have same : usdcWord mid target = usdcWord w target :=
    first.other _ (Nat.mod_lt _ (by decide)) (Ne.symm diff)
  rw [same] at more
  omega

structure Failures : Prop where
  paused : t.paused.alwaysHalts = true
  nonMinter : t.nonMinter.alwaysHalts = true
  callerBlocked : t.callerBlocked.alwaysHalts = true
  targetBlocked : t.targetBlocked.alwaysHalts = true
  noRecipient : t.noRecipient.alwaysHalts = true
  noAmount : t.noAmount.alwaysHalts = true
  low : t.low.alwaysHalts = true

theorem run (arith : Arithmetic c t.addIndex t.subIndex) (fail : Failures t)
    (hs : SFunc.RunSpine c x (handler t) (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = amount :: target.toU256 :: d :: rest)
    (hw : x.start.state.world = w) :
    LocatedReturn F (fun r => (∃ b, r.start.state.stack = b :: rest) ∧
      V1MintEffect F target F.start.context.caller w r.start.state.world) x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold handler Guards.pause at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts fail.paused).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold minter Guards.minter at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts fail.nonMinter).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold checkCaller Guards.caller Guards.account at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts fail.callerBlocked).elim) ?_
  intro nx _ hs hc hst hm hw
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts fail.targetBlocked).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold checkRecipient at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts fail.noRecipient).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold checkAmount at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts fail.noAmount).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold checkQuota at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts fail.low).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold readSupply at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ cont back
  rw [asUsdc] at stack
  obtain ⟨more, returned, kept⟩ := arith.add load run stack world
  exact storeSupply t arith cont back asUsdc returned kept more

open Blanc.Lift.Usdc.ImplV2 in
def v2 : Tags :=
  ⟨(0x1d, 0xd0), (0x1e, 0x38), (0x1e, 0xa1), (0x1f, 0x22), (0x1f, 0x8e),
    (0x1f, 0xe7), (0x20, 0x50), (0x20, 0x5d), (0x20, 0x90), (0x20, 0xc0),
    (0x41, 0xfd), (0x41, 0x23), 77, 78,
    t_1d6a_c44, t_1de8_c44, t_1e51_c44, t_1ed2_c44,
    t_1f3e_c44, t_1f97_c44, t_2000_c44⟩

theorem v2Failures : Failures v2 := by
  constructor <;> decide +kernel

open Blanc.Lift.Usdc.ImplV2_1 in
def v21 : Tags :=
  ⟨(0x1d, 0x46), (0x1d, 0xae), (0x1e, 0x17), (0x1e, 0x98), (0x1f, 0x04),
    (0x1f, 0x5d), (0x1f, 0xc6), (0x1f, 0xd3), (0x20, 0x06), (0x20, 0x36),
    (0x3e, 0x26), (0x3d, 0x4c), 75, 76,
    t_1ce0_c46, t_1d5e_c46, t_1dc7_c46, t_1e48_c46,
    t_1eb4_c46, t_1f0d_c46, t_1f76_c46⟩

theorem v21Failures : Failures v21 := by
  constructor <;> decide +kernel

end Blanc.V4.Usdc.RawMint
