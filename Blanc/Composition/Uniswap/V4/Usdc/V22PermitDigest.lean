import Blanc.Composition.Uniswap.V4.Usdc.V22DomainName
import Blanc.Composition.Uniswap.V4.Usdc.V2PermitBody

/-! # The V2.2 permit digest and nonce update preserve the signature -/

namespace Blanc.V4.Usdc.Authorization.Permit22

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F x y : Frame.Run.Node} {m : Memory} {fork : Fork}
  {sig ptr ret u v w a b d : U256} {rest : List U256}

open SolcPush Signature

variable {nonce masked mask separator owner tmp : U256}

theorem digest {g : SFunc} (got : cert.prog[79]? = some g)
    (hs : SFunc.RunSpine cert x g (some y))
    (hst : x.start.state.stack = a :: b :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m)
    (room : ptr.toNat < 2 ^ 255 + 2 ^ 128) :
    AtReturn (fun z => (∃ h, z.start.state.stack = h :: rest) ∧ Saved sig ptr z.start.state.memory)
      x (some y) := by
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  cases Option.some.inj (got.symm.trans (show cert.prog[79]? = some t_508b_c79 from rfl))
  unfold t_508b_c79 at hs
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro n ended _ stack mem _ node eq
  cases Option.some.inj (ended.symm.trans eq)
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, ok.free] at mem
  refine ⟨⟨_, stack⟩, Saved.of_eq ?_ mem⟩
  iterate 2 refine Saved.keepRight ?_ _ room.le (by decide)
  exact ok.keep _ ok.allocated

private def finish : SFunc :=
  (.next (.plain (.dup 1)) (.next (.plain .mload) (.next (.plain (.dup 0))
    (.next (.plain (.dup 4)) (.next (.plain .sub) (.next (.plain (.swap 0))
    (.next (.plain (.swap 1)) (.next (.plain .add) (.next (.plain (.dup 1))
    (.next (.plain .mstore) (.next (byte 224) (.next (.plain (.swap 0))
    (.next (.plain (.swap 2)) (.next (.plain .add) (.next (.plain (.swap 0))
    (.next (.plain .mstore) (.next (.plain (.dup 0)) (.next (.plain .mload)
    (.next (.plain (.swap 1)) (.next (.plain .add) (.next (.plain .keccak256)
    (.next (tag (0x50,0x8b)) (.callNext 79 t_47d3_c8)))))))))))))))))))))))

private theorem finishDigest (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .grant) (hs : SFunc.RunSpine cert x finish (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = 192 :: 64 :: ptr :: 32 :: separator :: ret :: tmp ::
      sig :: u :: v :: w :: owner :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m)
    (room : ptr.toNat ≤ 2 ^ 255 + 2 ^ 100) :
    LocatedReturn F (fun _ => Accepted F owner.toAddress) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold finish at hs
  step_spine_all
  rw [show (64 : U256).toNat = 64 from rfl, ok.free] at hm
  have big : ptr.toNat ≤ 2 ^ 255 + 2 ^ 128 := by omega
  have allocated := ok.allocated
  have top : (ptr + Bytes.toU256 [224]).toNat = ptr.toNat + 224 := by
    rw [U256.toNat_add, show (Bytes.toU256 [224]).toNat = 224 from rfl, Nat.lowBits_eq_of_lt (by omega)]
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro g inner z got run _ stack mem _ _ cont context
  have safe : Saved sig (ptr + Bytes.toU256 [224]) inner.start.state.memory := by
    refine Saved.of_eq (Saved.advance (ptr := ptr) ?_ (by omega)) mem
    refine Saved.keep ?_ _ allocated
    exact ok
  obtain ⟨⟨h, words⟩, saved⟩ := digest got run stack (fun _ => rfl) safe (by omega) z rfl
  have lo := saved.low
  exact encodeCheck scope frame guard cont context words (fun _ => rfl) saved.free
    (by omega) (by omega) saved.allocated saved.length

private def fields : SFunc :=
  (.next (.plain (.dup 2)) (.next (.plain .mload) (.next Permit.permitType
    (.next (.plain (.dup 1)) (.next (.plain (.dup 4)) (.next (.plain .add)
    (.next (.plain .mstore) (.next (.plain (.dup 0)) (.next (.plain (.dup 4))
    (.next (.plain .add) (.next (.plain (.swap 4)) (.next (.plain (.swap 0))
    (.next (.plain (.swap 4)) (.next (.plain .mstore) (.next (.plain (.swap 3))
    (.next (.plain (.dup 11)) (.next (.plain .and) (.next (byte 96)
    (.next (.plain (.dup 4)) (.next (.plain .add) (.next (.plain .mstore) (.next (byte 128)
    (.next (.plain (.dup 3)) (.next (.plain .add) (.next (.plain (.dup 10))
    (.next (.plain (.swap 0)) (.next (.plain .mstore) (.next (byte 160)
    (.next (.plain (.dup 3)) (.next (.plain .add) (.next (.plain (.swap 3))
    (.next (.plain (.swap 0)) (.next (.plain (.swap 3)) (.next (.plain .mstore)
    (.next (byte 192) (.next (.plain (.dup 0)) (.next (.plain (.dup 3))
    (.next (.plain .add) (.next (.plain (.dup 9)) (.next (.plain (.swap 0))
    (.next (.plain .mstore) finish)))))))))))))))))))))))))))))))))))))))))

private theorem encode (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .grant) (hs : SFunc.RunSpine cert x fields (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = nonce :: 32 :: 64 :: masked :: mask :: separator :: ret :: tmp ::
      sig :: u :: v :: w :: owner :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m)
    (room : ptr.toNat ≤ 2 ^ 255 + 2 ^ 100) :
    LocatedReturn F (fun _ => Accepted F owner.toAddress) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold fields Permit.permitType at hs
  generalize fin : finish = f at hs
  step_spine_all
  subst f
  rw [show (64 : U256).toNat = 64 from rfl, ok.free] at hst hm
  have big : ptr.toNat ≤ 2 ^ 255 + 2 ^ 128 := by omega
  refine finishDigest scope frame guard hs hc hst hm ?_ room
  iterate 4 refine Saved.keepRight ?_ _ big (by decide)
  iterate 2 refine Saved.keepLeft ?_ _ big (by decide)
  exact ok

theorem withNonce (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .grant) (hs : SFunc.RunSpine cert x t_4738_c8 (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = separator :: ret :: tmp :: sig :: u :: v :: w :: owner :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m)
    (room : ptr.toNat ≤ 2 ^ 255 + 2 ^ 100) :
    LocatedReturn F (fun _ => Accepted F owner.toAddress) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_4738_c8 at hs
  step_spine_all
  refine LocatedReturn.store hs hc hst hm hw rfl ?_
  intro z world run context stack mem _ _
  exact encode scope frame guard run context stack mem
    ((ok.scratch (i := 0) _ (by decide)).scratch (i := 32) _ (by decide)) room

theorem withDomain (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .grant) (hs : SFunc.RunSpine cert x t_472b_c8 (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = sig :: u :: v :: w :: owner :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m) (room : ptr.toNat ≤ 2 ^ 65) :
    LocatedReturn F (fun _ => Accepted F owner.toAddress) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_472b_c8 at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro g inner n got run _ stack mem _ loc cont context
  obtain ⟨sep, top, words, saved, bound⟩ := domain got run stack mem ok (by omega) loc n rfl
  exact withNonce scope frame guard cont context words (fun _ => rfl) saved bound

end Blanc.V4.Usdc.Authorization.Permit22
