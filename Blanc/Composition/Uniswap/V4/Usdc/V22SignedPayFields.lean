import Blanc.Composition.Uniswap.V4.Usdc.V22SignedPayCheck
import Blanc.Composition.Uniswap.V4.Usdc.V22SignedPayTime

/-! # Both signed payment encoders carry the checked owner into the transfer -/

namespace Blanc.V4.Usdc.Authorization.SignedPay22

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl
open Signature Permit22

variable {F x y : Frame.Run.Node} {fork : Fork} {m : Memory}
  {sig ptr raw nonce expiry start value recipient ret : U256} {rest : List U256}

open SolcPush

/-- The resumed transfer is on the same frame's spine. Its source argument
is the account whose signature was accepted. -/
def TransferSite (F : Frame.Run.Node) (a : Address) : Prop :=
  ∃ (n z : Frame.Run.Node) (sig nonce expiry start value recipient raw : U256) (rest : List U256),
    (⟨some F⟩ : SpineOrigin).At n ∧ SFunc.RunSpine cert n t_467d_c90 (some z) ∧
    n.start.state.stack = sig :: nonce :: expiry :: start :: value :: recipient :: raw :: rest ∧
    raw.toAddress = a

private def finish : SFunc :=
  (.next (.plain (.dup 3)) (.next (.plain .mload) (.next (.plain (.dup 0))
    (.next (.plain (.dup 4)) (.next (.plain .sub) (.next (.plain (.swap 0))
    (.next (.plain (.swap 1)) (.next (.plain .add) (.next (.plain (.dup 1))
    (.next (.plain .mstore) (.next (tag (0x01,0x00)) (.next (.plain (.swap 0))
    (.next (.plain (.swap 2)) (.next (.plain .add) (.next (.plain (.swap 0))
    (.next (.plain (.swap 2)) (.next (.plain .mstore) (.next (.plain (.dup 0))
    (.next (.plain .mload) (.next (.plain (.swap 1)) (.next (.plain .add)
    (.next (.plain .keccak256) (.next (tag (0x46,0x7d)) (.next (.plain (.swap 0))
    (.next (.plain (.dup 8)) (.next (.plain (.swap 0)) (.next (.plain (.dup 3))
    (.next (tag (0x4e,0x88)) (.callNext 111 t_467d_c90)))))))))))))))))))))))))))))

private theorem sign (scope : fork.ruleSet.stateGas = none)
    (frame : UsdcFrame mainnetCodes .v22 fork F) (guard : Guard F .v22 .pay)
    (hs : SFunc.RunSpine cert x finish (some y)) (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = 224 :: 32 :: ptr :: 64 :: sig :: nonce :: expiry :: start ::
      value :: recipient :: raw :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m) (room : ptr.toNat ≤ 2 ^ 65) :
    LocatedReturn F (fun _ => Accepted F raw.toAddress ∧ TransferSite F raw.toAddress) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold finish tag at hs
  step_spine_all
  rw [show (64 : U256).toNat = 64 from rfl, ok.free] at hm hst
  have moved : (ptr + Bytes.toU256 [1, 0]).toNat = ptr.toNat + 256 := by
    rw [U256.toNat_add, show (Bytes.toU256 [1, 0]).toNat = 256 from rfl, Nat.lowBits_eq_of_lt (by omega)]
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro g inner n got run ctx stack mem _ loc cont _
  have saved : Saved sig (ptr + Bytes.toU256 [1, 0]) inner.start.state.memory := by
    refine Saved.of_eq (Saved.advance (ptr := ptr) ?_ (by omega)) mem
    exact ok.keep _ ok.allocated
  obtain ⟨accepted, tail⟩ := checkSignature scope frame guard got run ctx stack
    (fun _ => rfl) saved (by omega) loc n rfl
  intro atN _ _
  exact ⟨accepted, n, y, sig, nonce, expiry, start, value, recipient, raw, rest,
    atN, cont, tail, rfl⟩

def fields : SFunc :=
  (.next (byte 32) (.next (.plain (.dup 0)) (.next (.plain (.dup 3)) (.next (.plain .add)
    (.next (.plain (.swap 1)) (.next (.plain (.swap 0)) (.next (.plain (.swap 1))
    (.next (.plain .mstore) (.next addressMask (.next (.plain (.dup 0)) (.next (.plain (.dup 11))
    (.next (.plain .and) (.next (.plain (.dup 3)) (.next (.plain (.dup 5)) (.next (.plain .add)
    (.next (.plain .mstore) (.next (.plain (.dup 9)) (.next (.plain .and) (.next (byte 96)
    (.next (.plain (.dup 3)) (.next (.plain .add) (.next (.plain .mstore) (.next (byte 128)
    (.next (.plain (.dup 2)) (.next (.plain .add) (.next (.plain (.dup 8))
    (.next (.plain (.swap 0)) (.next (.plain .mstore) (.next (byte 160) (.next (.plain (.dup 2))
    (.next (.plain .add) (.next (.plain (.dup 7)) (.next (.plain (.swap 0))
    (.next (.plain .mstore) (.next (byte 192) (.next (.plain (.dup 2)) (.next (.plain .add)
    (.next (.plain (.dup 6)) (.next (.plain (.swap 0)) (.next (.plain .mstore) (.next (byte 224)
    (.next (.plain (.dup 0)) (.next (.plain (.dup 3)) (.next (.plain .add)
    (.next (.plain (.dup 6)) (.next (.plain (.swap 0)) (.next (.plain .mstore) finish)))))))))))))))))))))))))))))))))))))))))))))))

theorem fieldsChecked {typeHash : U256} (scope : fork.ruleSet.stateGas = none)
    (frame : UsdcFrame mainnetCodes .v22 fork F) (guard : Guard F .v22 .pay)
    (hs : SFunc.RunSpine cert x fields (some y)) (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = typeHash :: ptr :: 64 :: sig :: nonce :: expiry :: start ::
      value :: recipient :: raw :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m) (room : ptr.toNat ≤ 2 ^ 65) :
    LocatedReturn F (fun _ => Accepted F raw.toAddress ∧ TransferSite F raw.toAddress) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold fields byte addressMask at hs
  generalize fin : finish = f at hs
  step_spine_all
  subst f
  have big : ptr.toNat ≤ 2 ^ 255 + 2 ^ 128 := by omega
  refine sign scope frame guard hs hc hst hm ?_ room
  iterate 5 refine Saved.keepRight ?_ _ big (by decide)
  refine Saved.keepLeft ?_ _ big (by decide)
  exact ok.keepRight _ big (by decide)

end Blanc.V4.Usdc.Authorization.SignedPay22
