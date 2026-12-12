import Blanc.Composition.Uniswap.V4.Usdc.V1SpendBody
import Blanc.Uniswap.V4.Usdc.V2Guards
import Blanc.Composition.Uniswap.V4.Usdc.V2TransferBody

/-! # The USDC V2 and V2.1 transferFrom sequence

The final allowance is computed from the word read after both balance stores.
The owner and the frame caller determine the two mapping hashes. -/

namespace Blanc.V4.Usdc.RawSpend

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline V1Walk
open Blanc.Lift.SolcPush (tag byte addressMask)
open Blanc.Lift.Usdc.ImplV2 (t_14b8_c59)

variable {c : Cert} {F x y : Frame.Run.Node} {source target : Address}
  {u v z p amount d : U256} {rest : List U256} {w : World}

/-- Retain the exact store after both balance changes. -/
structure Debit (F : Frame.Run.Node) (owner spender : Address) (left : Nat)
    (before after : World) : Prop extends AllowanceStore F owner spender left before after where
  site : ∃ n, StoreSite F (hashSlot (usdcAllowancePre owner spender) 0) left before after n

private theorem writeAllowance {value : U256}
    (hs : SFunc.RunSpine c x t_14b8_c59 (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = value :: u :: v :: z :: p :: amount :: target.toU256 ::
      source.toU256 :: d :: rest)
    (hw : x.start.state.world = w) :
    LocatedReturn F (fun r => (∃ b, r.start.state.stack = b :: rest) ∧
      Debit F source F.start.context.caller value.toNat w r.start.state.world) x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_14b8_c59 at hs
  step_to_hash
  change Memory.ByteEq _ ((x.start.state.memory.write 0 (source.toU256 &&& encodedMask).toBytes).write 32
    (10 : U256).toBytes) at hm
  rw [show source.toU256 &&& encodedMask = source.toU256 from Address.toU256_and_mask160 source] at hm
  refine LocatedReturn.hashPair hs hc hst hm hw
    (show _ = mapPre (addrWord source) 10 from readMapping _ source.toU256 10) ?_
  intro nx hs hc hst hm hw ownerSeen
  step_to_hash
  let m := (x.start.state.memory.write 0 source.toU256.toBytes).write 32 (10 : U256).toBytes
  refine LocatedReturn.hashPair hs hc hst hm hw (allowanceInput m source F.start.context.caller) ?_
  intro nx hs hc hst hm hw slotSeen
  refine LocatedReturn.storeAt hs hc hst hm hw
    (hashSlot_zero (usdcAllowancePre source F.start.context.caller)).symm ?_
  intro nx post hs hc hst hm hw written site
  rw [asUsdc] at written
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ out _ world _ last same
  cases Option.some.inj (ended.symm.trans same)
  rw [world]
  exact ⟨⟨_, out⟩, ⟨frameHashSeen (beq_iff_eq.mpr asUsdc) ownerSeen,
    frameHashSeen (beq_iff_eq.mpr asUsdc) slotSeen, written⟩, _, site⟩

structure Tags where
  unpaused : UInt8 × UInt8
  allowed : UInt8 × UInt8
  owner : UInt8 × UInt8
  target : UInt8 × UInt8
  pay : UInt8 × UInt8
  paid : UInt8 × UInt8
  transfer : UInt8 × UInt8
  store : UInt8 × UInt8
  sub : UInt8 × UInt8
  transferIndex : Nat
  subIndex : Nat
  paused : SFunc
  callerBlocked : SFunc
  ownerBlocked : SFunc
  targetBlocked : SFunc
  insufficient : SFunc

variable (t : Tags)

def readAllowance (tail : SFunc) : SFunc :=
  .dest (.next addressMask (.next (.plain (.dup 7)) (.next (.plain .and)
    (.next (byte 0) (.next (.plain (.swap 0)) (.next (.plain (.dup 1)) (.next (.plain .mstore)
    (.next (byte 10) (.next (byte 32) (.next (.plain (.swap 0)) (.next (.plain (.dup 1))
    (.next (.plain .mstore) (.next (byte 64) (.next (.plain (.dup 0)) (.next (.plain (.dup 3))
    (.next (.plain .keccak256) (.next (.plain .caller) (.next (.plain (.dup 4)) (.next (.plain .mstore)
    (.next (.plain (.swap 0)) (.next (.plain (.swap 1)) (.next (.plain .mstore) (.next (.plain (.swap 0))
    (.next (.plain .keccak256) (.next (.plain .sload) tail)))))))))))))))))))))))))

def debitAllowance (storeTag subTag : UInt8 × UInt8) (index : Nat) : SFunc :=
  readAllowance (.next (tag storeTag) (.next (.plain (.swap 0)) (.next (.plain (.dup 6))
    (.next (tag subTag) (.callNext index t_14b8_c59)))))

def subtract : SFunc := debitAllowance t.store t.sub t.subIndex

def pay : SFunc :=
  .dest (.next (tag t.paid) (.next (.plain (.dup 7)) (.next (.plain (.dup 7))
    (.next (.plain (.dup 7)) (.next (tag t.transfer) (.callNext t.transferIndex (subtract t)))))))

def requireAllowance : SFunc :=
  readAllowance (.next (.plain (.dup 5)) (.next (.plain .gt) (.next (.plain .iszero)
    (.next (tag t.pay) (.branch t.insufficient (pay t))))))

def handler : SFunc :=
  Guards.pause t.unpaused t.paused (Guards.caller t.allowed t.callerBlocked
    (Guards.account 5 t.owner t.ownerBlocked (Guards.account 5 t.target t.targetBlocked
      (requireAllowance t))))

/-- V2, V2.1 and V2.2 make the same allowance update after the transfer,
independently of the balance reader used for the transfer. -/
theorem afterPayment (storeTag subTag : UInt8 × UInt8) {addIndex subIndex : Nat}
    (arith : Arithmetic c addIndex subIndex)
    (hs : SFunc.RunSpine c x (debitAllowance storeTag subTag subIndex) (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = u :: v :: z :: p :: amount :: target.toU256 ::
      source.toU256 :: d :: rest)
    (hw : x.start.state.world = w) :
    LocatedReturn F (fun r => (∃ b, r.start.state.stack = b :: rest) ∧
      ∃ left, Debit F source F.start.context.caller left w r.start.state.world ∧
        left + amount.toNat = usdcBook.allowance w source F.start.context.caller)
      x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold debitAllowance readAllowance at hs
  step_to_hash
  change Memory.ByteEq _ ((x.start.state.memory.write 0 (source.toU256 &&& encodedMask).toBytes).write 32
    (10 : U256).toBytes) at hm
  rw [show source.toU256 &&& encodedMask = source.toU256 from Address.toU256_and_mask160 source] at hm
  refine LocatedReturn.hashPair hs hc hst hm hw
    (show _ = mapPre (addrWord source) 10 from readMapping _ source.toU256 10) ?_
  intro nx hs hc hst hm hw _
  step_to_hash
  let m := (x.start.state.memory.write 0 source.toU256.toBytes).write 32 (10 : U256).toBytes
  refine LocatedReturn.hashPair hs hc hst hm hw (allowanceInput m source F.start.context.caller) ?_
  intro nx hs hc hst hm hw _
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ cont back
  rw [asUsdc] at stack
  obtain ⟨less, returned, kept⟩ := arith.sub load run stack world
  rw [sload_allowance] at less
  intro loc last eq
  obtain ⟨out, store⟩ := writeAllowance cont back asUsdc returned kept loc last eq
  exact ⟨out, _, store, less⟩

theorem run {addIndex : Nat}
    (arith : Arithmetic c addIndex t.subIndex) (funds : RawTransfer.Effect c t.transferIndex)
    (pause : t.paused.alwaysHalts = true) (caller : t.callerBlocked.alwaysHalts = true)
    (owner : t.ownerBlocked.alwaysHalts = true) (recipient : t.targetBlocked.alwaysHalts = true)
    (low : t.insufficient.alwaysHalts = true)
    (hs : SFunc.RunSpine c x (handler t) (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = amount :: target.toU256 :: source.toU256 :: d :: rest)
    (hw : x.start.state.world = w) :
    LocatedReturn F (fun r => (∃ b, r.start.state.stack = b :: rest) ∧
      V1SpendEffect F w r.start.state.world source target F.start.context.caller amount.toNat)
      x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold handler Guards.pause Guards.caller Guards.account at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts pause).elim) ?_
  intro nx _ hs hc hst hm hw
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts caller).elim) ?_
  intro nx _ hs hc hst hm hw
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts owner).elim) ?_
  intro nx _ hs hc hst hm hw
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts recipient).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold requireAllowance readAllowance at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts low).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold pay at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run ctx stack before member cont back
  obtain ⟨returned, effect⟩ := funds load run ctx asUsdc stack before member
  intro loc last eq
  obtain ⟨out, left, store, less⟩ :=
    afterPayment t.store t.sub arith cont back asUsdc returned rfl loc last eq
  exact ⟨out, _, left, effect, store.toAllowanceStore, less⟩

def Effect (c : Cert) (i : Nat) : Prop :=
  ∀ {F x y : Frame.Run.Node} {source target : Address} {amount d : U256}
    {rest : List U256} {w : World} {f : SFunc}, c.prog[i]? = some f →
    SFunc.RunSpine c x f (some y) → x.start.context = F.start.context →
    F.start.context.recipient = usdc →
    x.start.state.stack = amount :: target.toU256 :: source.toU256 :: d :: rest →
    x.start.state.world = w → (⟨some F⟩ : SpineOrigin).At x →
    (∃ b, y.start.state.stack = b :: rest) ∧
      V1SpendEffect F w y.start.state.world source target F.start.context.caller amount.toNat

open Blanc.Lift.Usdc.ImplV2 in
def v2 : Tags :=
  ⟨(0x12, 0x7e), (0x12, 0xe7), (0x13, 0x68), (0x13, 0xe9), (0x14, 0x72),
    (0x14, 0x7d), (0x3e, 0xf8), (0x14, 0xb8), (0x41, 0x23), 74, 78,
    t_1218_c59, t_1297_c59, t_1318_c59, t_1399_c59, t_1422_c59⟩

open Blanc.Lift.Usdc.ImplV2 in
theorem v2Effect : Effect cert 59 := by
  intro F x y source target amount d rest w f got hs hc asUsdc hst hw loc
  have found : cert.prog[59]? = some (handler v2) := rfl
  cases Option.some.inj (got.symm.trans found)
  exact run v2 v2Arithmetic RawTransfer.v2Effect (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hs hc asUsdc hst hw loc y rfl

open Blanc.Lift.Usdc.ImplV2_1 in
def v21 : Tags :=
  ⟨(0x11, 0x76), (0x11, 0xdf), (0x12, 0x60), (0x12, 0xe1), (0x13, 0x6a),
    (0x13, 0x75), (0x3b, 0x21), (0x13, 0xb0), (0x3d, 0x4c), 73, 76,
    t_1110_c58, t_118f_c58, t_1210_c58, t_1291_c58, t_131a_c58⟩

open Blanc.Lift.Usdc.ImplV2_1 in
theorem v21Effect : Effect cert 58 := by
  intro F x y source target amount d rest w f got hs hc asUsdc hst hw loc
  have found : cert.prog[58]? = some (handler v21) := rfl
  cases Option.some.inj (got.symm.trans found)
  exact run v21 v21Arithmetic RawTransfer.v21Effect (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) hs hc asUsdc hst hw loc y rfl

end Blanc.V4.Usdc.RawSpend
