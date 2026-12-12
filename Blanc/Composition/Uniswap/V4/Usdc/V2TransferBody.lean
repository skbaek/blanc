import Blanc.Lift.LocatedReturn
import Blanc.Lift.SpineArguments
import Blanc.Lift.SolcPush
import Blanc.Composition.Uniswap.V4.Usdc.V1TransferBody
import Blanc.Uniswap.V4.Usdc.V2Arithmetic
import Blanc.Composition.Uniswap.V4.Usdc.V2RoleFrame

/-! # Returning transfer bodies in FiatToken V2 and V2.1

Both implementations store the debit before reading the recipient's balance.
They use the full balance word, so the resulting effect feeds the V1 ledger. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline V1Walk
open Blanc.Lift.Usdc.ImplV2 (t_40ba_c74)

open Blanc.Lift.SolcPush (tag byte addressMask)

namespace RawTransfer

structure Tags where
  target : UInt8 × UInt8
  balance : UInt8 × UInt8
  debit : UInt8 × UInt8
  debitRet : UInt8 × UInt8
  sub : UInt8 × UInt8
  creditRet : UInt8 × UInt8
  add : UInt8 × UInt8
  addIdx : Nat
  subIdx : Nat
  failSource : SFunc
  failTarget : SFunc
  failBalance : SFunc

variable (t : Tags)

def writeDebit : SFunc :=
  (.dest (.next addressMask (.next (.plain (.dup 0))
    (.next (.plain (.dup 5)) (.next (.plain .and) (.next (byte 0x00)
    (.next (.plain (.swap 0)) (.next (.plain (.dup 1)) (.next (.plain .mstore)
    (.next (byte 0x09) (.next (byte 0x20) (.next (.plain .mstore)
    (.next (byte 0x40) (.next (.plain (.dup 0)) (.next (.plain (.dup 2))
    (.next (.plain .keccak256) (.next (.plain (.swap 3)) (.next (.plain (.swap 0))
    (.next (.plain (.swap 3)) (.next (.plain .sstore) (.next (.plain (.swap 0))
    (.next (.plain (.dup 4)) (.next (.plain .and) (.next (.plain (.dup 1))
    (.next (.plain .mstore) (.next (.plain .keccak256) (.next (.plain .sload)
    (.next (tag t.creditRet) (.next (.plain (.swap 0)) (.next (.plain (.dup 2))
    (.next (tag t.add) (.callNext t.addIdx t_40ba_c74))))))))))))))))))))))))))))))))

def readDebit : SFunc :=
  (.dest (.next addressMask (.next (.plain (.dup 3))
    (.next (.plain .and) (.next (byte 0x00) (.next (.plain (.swap 0))
    (.next (.plain (.dup 1)) (.next (.plain .mstore) (.next (byte 0x09)
    (.next (byte 0x20) (.next (.plain .mstore) (.next (byte 0x40)
    (.next (.plain (.swap 0)) (.next (.plain .keccak256) (.next (.plain .sload)
    (.next (tag t.debitRet) (.next (.plain (.swap 0)) (.next (.plain (.dup 2))
    (.next (tag t.sub) (.callNext t.subIdx (writeDebit t)))))))))))))))))))))

def checkBalance : SFunc :=
  (.dest (.next addressMask (.next (.plain (.dup 3))
    (.next (.plain .and) (.next (byte 0x00) (.next (.plain (.swap 0))
    (.next (.plain (.dup 1)) (.next (.plain .mstore) (.next (byte 0x09)
    (.next (byte 0x20) (.next (.plain .mstore) (.next (byte 0x40)
    (.next (.plain (.swap 0)) (.next (.plain .keccak256) (.next (.plain .sload)
    (.next (.plain (.dup 1)) (.next (.plain .gt) (.next (.plain .iszero)
    (.next (tag t.debit) (.branch t.failBalance (readDebit t)))))))))))))))))))))

def checkTarget : SFunc :=
  (.dest (.next addressMask (.next (.plain (.dup 2))
    (.next (.plain .and) (.next (tag t.balance) (.branch t.failTarget (checkBalance t)))))))

def body : SFunc :=
  (.dest (.next addressMask (.next (.plain (.dup 3))
    (.next (.plain .and) (.next (tag t.target) (.branch t.failSource (checkTarget t)))))))

variable {c : Cert} {F x mid : Frame.Run.Node}
    {amount : U256} {rest : List U256} {w : World}

section Words

variable {source target : U256}

private theorem afterCredit {credit : U256}
    (hs : SFunc.RunSpine c x t_40ba_c74 (some mid))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack =
      credit :: amount :: target :: source :: rest)
    (hw : x.start.state.world = w) :
    LocatedReturn F (fun y => y.start.state.stack = rest.tail ∧
      V1BalanceStore target.toAddress credit.toNat w y.start.state.world ∧
      (mapPre (addrWord target.toAddress) 9, 0) ∈ usdcFrameRefs F) x (some mid) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_40ba_c74 at hs
  step_to_hash
  change Memory.ByteEq _ ((x.start.state.memory.write 0 (target &&& encodedMask).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [show target &&& encodedMask = target.toAddress.toU256 from
    Blanc.Lift.UniswapV4.PoolManager.mask160_and_toAddress_toU256 target] at hm
  refine LocatedReturn.hashPair hs hc hst hm hw (v1MappingInput _ target.toAddress) ?_
  intro nx hs hc hst hm hw seen
  step_spine_all
  refine LocatedReturn.store hs hc hst hm hw (v1BalanceKey_toNat target.toAddress) ?_
  intro nx post hs hc hst hm hw first
  rw [asUsdc] at first
  step_spine_all
  refine LocatedReturn.logThree hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  intro _ z same
  cases Option.some.inj same
  obtain ⟨stack, world⟩ := hs.ret_tail
  rw [hst] at stack
  rw [world, hw]
  exact ⟨stack, ⟨first.writes, first.other⟩, frameHashSeen (beq_iff_eq.mpr asUsdc) seen⟩

private theorem afterDebit {debit : U256} (arith : Arithmetic c t.addIdx t.subIdx)
    (hs : SFunc.RunSpine c x (writeDebit t) (some mid))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack =
      debit :: amount :: target :: source :: rest)
    (hw : x.start.state.world = w) (less : debit.toNat + amount.toNat = usdcWord w source.toAddress) :
    LocatedReturn F (fun y => y.start.state.stack = rest.tail ∧
      V1TransferEffect F w y.start.state.world source.toAddress target.toAddress amount.toNat) x (some mid) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold writeDebit at hs
  step_to_hash
  change Memory.ByteEq _ ((x.start.state.memory.write 0 (source &&& encodedMask).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [show source &&& encodedMask = source.toAddress.toU256 from
    Blanc.Lift.UniswapV4.PoolManager.mask160_and_toAddress_toU256 source] at hm
  refine LocatedReturn.hashPair hs hc hst hm hw (v1MappingInput _ source.toAddress) ?_
  intro nx hs hc hst hm hw seen
  step_spine_all
  refine LocatedReturn.store hs hc hst hm hw (v1BalanceKey_toNat source.toAddress) ?_
  intro nx post hs hc hst hm hw first
  rw [asUsdc] at first
  step_to_hash
  let m := x.start.state.memory.write 0 source.toAddress.toU256.toBytes
  change Memory.ByteEq _ (((m.write 32 (9 : U256).toBytes).write 0
    (target &&& encodedMask).toBytes)) at hm
  rw [show target &&& encodedMask = target.toAddress.toU256 from
    Blanc.Lift.UniswapV4.PoolManager.mask160_and_toAddress_toU256 target] at hm
  have rekey : (((m.write 32 (9 : U256).toBytes).write 0 target.toAddress.toU256.toBytes).read 0 64).1 =
      mapPre (addrWord target.toAddress) 9 := readMappingKeyLast m target.toAddress.toU256 9
  refine LocatedReturn.hashPair hs hc hst hm hw rekey ?_
  intro nx hs hc hst hm hw _
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner y got subrun _ stack world _ cont back
  rw [asUsdc] at stack
  obtain ⟨more, returned, preserved⟩ := arith.add got subrun stack world
  rw [sload_balance] at more
  intro loc z eq
  obtain ⟨out, second, hashed⟩ := afterCredit cont back asUsdc returned preserved loc z eq
  exact ⟨out, ⟨post, _, _, ⟨first.writes, first.other⟩, second, less, more⟩,
    frameHashSeen (beq_iff_eq.mpr asUsdc) seen, hashed⟩

private theorem debitCredit (arith : Arithmetic c t.addIdx t.subIdx)
    (hs : SFunc.RunSpine c x (readDebit t) (some mid))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = amount :: target :: source :: rest)
    (hw : x.start.state.world = w) :
    LocatedReturn F (fun y => y.start.state.stack = rest.tail ∧
      V1TransferEffect F w y.start.state.world source.toAddress target.toAddress amount.toNat) x (some mid) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold readDebit at hs
  step_to_hash
  change Memory.ByteEq _ ((x.start.state.memory.write 0 (source &&& encodedMask).toBytes).write 32
    (9 : U256).toBytes) at hm
  rw [show source &&& encodedMask = source.toAddress.toU256 from
    Blanc.Lift.UniswapV4.PoolManager.mask160_and_toAddress_toU256 source] at hm
  refine LocatedReturn.hashPair hs hc hst hm hw (v1MappingInput _ source.toAddress) ?_
  intro nx hs hc hst hm hw _
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner y got subrun _ stack world _ cont back
  rw [asUsdc] at stack
  obtain ⟨less, returned, preserved⟩ := arith.sub got subrun stack world
  rw [sload_balance] at less
  exact afterDebit t arith cont back asUsdc returned preserved less

theorem runWords (arith : Arithmetic c t.addIdx t.subIdx)
    (noSource : t.failSource.alwaysHalts = true) (noTarget : t.failTarget.alwaysHalts = true)
    (noBalance : t.failBalance.alwaysHalts = true)
    (hs : SFunc.RunSpine c x (body t) (some mid))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = amount :: target :: source :: rest)
    (hw : x.start.state.world = w) :
    LocatedReturn F (fun y => y.start.state.stack = rest.tail ∧
      V1TransferEffect F w y.start.state.world source.toAddress target.toAddress amount.toNat) x (some mid) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold body at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts noSource).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold checkTarget at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts noTarget).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold checkBalance at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts noBalance).elim) ?_
  intro nx _ hs hc hst hm hw
  exact debitCredit t arith hs hc asUsdc hst hw

end Words

variable {source target : Address} {ret : U256}

theorem run (arith : Arithmetic c t.addIdx t.subIdx)
    (noSource : t.failSource.alwaysHalts = true) (noTarget : t.failTarget.alwaysHalts = true)
    (noBalance : t.failBalance.alwaysHalts = true)
    (hs : SFunc.RunSpine c x (body t) (some mid))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = amount :: target.toU256 :: source.toU256 :: ret :: rest)
    (hw : x.start.state.world = w) :
    LocatedReturn F (fun y => y.start.state.stack = rest ∧
      V1TransferEffect F w y.start.state.world source target amount.toNat) x (some mid) := by
  exact fun loc z eq => by
    have h := runWords t arith noSource noTarget noBalance hs hc asUsdc
      (source := source.toU256) (target := target.toU256) (rest := ret :: rest) hst hw loc z eq
    rw [toAddress_toU256, toAddress_toU256] at h
    exact h

def v2 : Tags :=
  ⟨(0x3f, 0x64), (0x3f, 0xd0), (0x40, 0x4e), (0x40, 0x7e), (0x41, 0x23),
    (0x40, 0xba), (0x41, 0xfd), 77, 78, Blanc.Lift.Usdc.ImplV2.t_3f14_c74,
    Blanc.Lift.Usdc.ImplV2.t_3f80_c74, Blanc.Lift.Usdc.ImplV2.t_3ffe_c74⟩

def v21 : Tags :=
  ⟨(0x3b, 0x8d), (0x3b, 0xf9), (0x3c, 0x77), (0x3c, 0xa7), (0x3d, 0x4c),
    (0x3c, 0xe3), (0x3e, 0x26), 75, 76, Blanc.Lift.Usdc.ImplV2_1.t_3b3d_c73,
    Blanc.Lift.Usdc.ImplV2_1.t_3ba9_c73, Blanc.Lift.Usdc.ImplV2_1.t_3c27_c73⟩

def Effect (cert : Cert) (i : Nat) : Prop :=
  ∀ {F x y : Frame.Run.Node} {source target : Address} {amount ret : U256}
    {rest : List U256} {w : World} {f : SFunc}, cert.prog[i]? = some f →
    SFunc.RunSpine cert x f (some y) → x.start.context = F.start.context →
    F.start.context.recipient = usdc →
    x.start.state.stack = amount :: target.toU256 :: source.toU256 :: ret :: rest →
    x.start.state.world = w → (⟨some F⟩ : SpineOrigin).At x →
    y.start.state.stack = rest ∧ V1TransferEffect F w y.start.state.world source target amount.toNat

theorem v2Effect : Effect Blanc.Lift.Usdc.ImplV2.cert 74 := by
  intro F x y source target amount ret rest w f got hs hc asUsdc hst hw loc
  have found : Blanc.Lift.Usdc.ImplV2.cert.prog[74]? = some (body v2) := rfl
  cases Option.some.inj (got.symm.trans found)
  exact run v2 v2Arithmetic (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hs hc asUsdc hst hw loc y rfl

theorem v21Effect : Effect Blanc.Lift.Usdc.ImplV2_1.cert 73 := by
  intro F x y source target amount ret rest w f got hs hc asUsdc hst hw loc
  have found : Blanc.Lift.Usdc.ImplV2_1.cert.prog[73]? = some (body v21) := rfl
  cases Option.some.inj (got.symm.trans found)
  exact run v21 v21Arithmetic (by decide +kernel) (by decide +kernel) (by decide +kernel)
    hs hc asUsdc hst hw loc y rfl

end RawTransfer
end Blanc.V4.Usdc
