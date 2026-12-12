import Blanc.Composition.Uniswap.V4.Usdc.V22SignedPayBody

/-! # The fixed-width V2.2 payment signatures

Both fixed-width routes pack r, s and v in the same 65-byte string. They
then resume at the same entries as the routes that accept a byte string.
-/

namespace Blanc.V4.Usdc.Authorization.SignedPay22

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline SolcPush
open Blanc.Lift.Usdc.Impl Signature Permit22

variable {F x y : Frame.Run.Node} {fork : Fork} {m : Memory}
  {sig ptr s r v nonce expiry start value recipient raw : U256} {rest : List U256}

inductive PaymentBody : Nat → Prop where
  | transfer : PaymentBody 90
  | receivePay : PaymentBody 95

theorem verified {i : Nat} {g : SFunc} (target : PaymentBody i)
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .pay) (got : cert.prog[i]? = some g)
    (hs : SFunc.RunSpine cert x g (some y)) (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = sig :: nonce :: expiry :: start :: value :: recipient :: raw :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m) (room : ptr.toNat ≤ 2 ^ 65) :
    LocatedReturn F (fun _ => Accepted F raw.toAddress ∧ TransferSite F raw.toAddress) x (some y) := by
  cases target with
  | transfer => exact transfer scope frame guard got hs hc hst hm ok room
  | receivePay => exact receivePay scope frame guard got hs hc hst hm ok room

def pack (dest : UInt8 × UInt8) (i : Nat) : SFunc :=
  .dest <| .next (tag (0x2d, 0x6f)) <|
    .next (.plain (.dup 9)) <| .next (.plain (.dup 9)) <| .next (.plain (.dup 9)) <|
    .next (.plain (.dup 9)) <| .next (.plain (.dup 9)) <| .next (.plain (.dup 9)) <|
    .next (.plain (.dup 8)) <| .next (.plain (.dup 8)) <| .next (.plain (.dup 11)) <|
    .next (byte 64) <| .next (.plain .mload) <| .next (byte 32) <| .next (.plain .add) <|
    .next (.plain (.dup 0)) <| .next (.plain (.dup 4)) <| .next (.plain (.dup 1)) <|
    .next (.plain .mstore) <| .next (byte 32) <| .next (.plain .add) <|
    .next (.plain (.dup 3)) <| .next (.plain (.dup 1)) <| .next (.plain .mstore) <|
    .next (byte 32) <| .next (.plain .add) <| .next (.plain (.dup 2)) <|
    .next (byte 255) <| .next (.plain .and) <| .next (byte 248) <| .next (.plain .shl) <|
    .next (.plain (.dup 1)) <| .next (.plain .mstore) <| .next (byte 1) <| .next (.plain .add) <|
    .next (.plain (.swap 3)) <| .next (.plain .pop) <| .next (.plain .pop) <|
    .next (.plain .pop) <| .next (.plain .pop) <| .next (byte 64) <| .next (.plain .mload) <|
    .next (byte 32) <| .next (.plain (.dup 1)) <| .next (.plain (.dup 3)) <|
    .next (.plain .sub) <| .next (.plain .sub) <| .next (.plain (.dup 1)) <|
    .next (.plain .mstore) <| .next (.plain (.swap 0)) <| .next (byte 64) <|
    .next (.plain .mstore) <| .next (tag dest) <| .callNext i t_2d6f_c84

theorem packed {dest : UInt8 × UInt8} {i : Nat} (target : PaymentBody i)
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .pay) (hs : SFunc.RunSpine cert x (pack dest i) (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = s :: r :: v :: nonce :: expiry :: start :: value :: recipient :: raw :: rest)
    (hm : x.start.state.memory.ByteEq m) (base : m.wordAt 64 = 128) :
    LocatedReturn F (fun _ => Accepted F raw.toAddress ∧ TransferSite F raw.toAddress) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold pack byte tag at hs
  step_spine_all
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, base,
    show Bytes.toU256 [32] = 32 from rfl] at hst hm
  iterate 3 rw [Memory.wordAt_write_disjoint _ 64 _ _ (.inr (by decide))] at hst hm
  rw [base] at hst hm
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro f inner n entry run context stack mem _ loc _ _
  have ok := verified (ptr := 225) target scope frame guard entry run context stack mem
    ⟨by decide, by decide, by
      rw [Memory.wordAt_write_disjoint _ _ _ _ (.inl (by rw [U256.length_toBytes]; decide)),
        Memory.wordAt_write_self]
      decide +kernel, by rw [Memory.wordAt_write_self]; rfl⟩ (by decide) loc n rfl
  exact fun _ _ _ => ok

end Blanc.V4.Usdc.Authorization.SignedPay22
