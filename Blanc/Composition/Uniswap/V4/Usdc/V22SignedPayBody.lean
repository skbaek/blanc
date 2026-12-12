import Blanc.Composition.Uniswap.V4.Usdc.V22SignedPayFields

/-! # Transfer and receive with authorization differ in a caller check and a type hash -/

namespace Blanc.V4.Usdc.Authorization.SignedPay22

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl
open Signature Permit22

variable {F x y : Frame.Run.Node} {fork : Fork} {m : Memory}
  {sig ptr raw nonce expiry start value recipient ret : U256} {rest : List U256}

open SolcPush

private def body (pc : UInt8 × UInt8) (hash : Bytes) (fits : hash.length ≤ 32) : SFunc :=
  (.dest (.next (tag pc) (.next (.plain (.dup 7)) (.next (.plain (.dup 3))
    (.next (.plain (.dup 6)) (.next (.plain (.dup 6))
    (.next (tag (0x4d,0xc8)) (.callNext 112
      (.dest (.next (byte 64) (.next (.plain (.dup 0)) (.next (.plain .mload)
      (.next (.push hash fits) fields)))))))))))))

private theorem checkedBody {pc : UInt8 × UInt8} {hash : Bytes} {fits : hash.length ≤ 32}
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .pay) (hs : SFunc.RunSpine cert x (body pc hash fits) (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = sig :: nonce :: expiry :: start :: value :: recipient :: raw :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m) (room : ptr.toNat ≤ 2 ^ 65) :
    LocatedReturn F (fun _ => Accepted F raw.toAddress ∧ TransferSite F raw.toAddress) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold body at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro g inner n got run _ stack mem _ loc hs hc
  obtain ⟨hst, saved⟩ := window got run stack mem ok (F := F) loc n rfl
  have hw : n.start.state.world = n.start.state.world := rfl
  have hm : n.start.state.memory.ByteEq n.start.state.memory := fun _ => rfl
  generalize tail : fields = f at hs
  step_spine_all
  subst f
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, saved.free] at hst
  exact fieldsChecked scope frame guard hs hc hst hm saved room

theorem transfer {g : SFunc}
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .pay) (got : cert.prog[90]? = some g)
    (hs : SFunc.RunSpine cert x g (some y)) (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = sig :: nonce :: expiry :: start :: value :: recipient :: raw :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m) (room : ptr.toNat ≤ 2 ^ 65) :
    LocatedReturn F (fun _ => Accepted F raw.toAddress ∧ TransferSite F raw.toAddress) x (some y) := by
  cases Option.some.inj (got.symm.trans (show cert.prog[90]? = some t_4b49_c90 from rfl))
  exact checkedBody (pc := (0x4b,0x55))
    (hash := [0x7c, 0x7c, 0x6c, 0xdb, 0x67, 0xa1, 0x87, 0x43, 0xf4, 0x9e,
      0xc6, 0xfa, 0x9b, 0x35, 0xf5, 0x0d, 0x52, 0xed, 0x05, 0xcb,
      0xed, 0x4c, 0xc5, 0x92, 0xe1, 0x3b, 0x44, 0x50, 0x1c, 0x1a,
      0x22, 0x67])
    (fits := by decide) scope frame guard hs hc hst hm ok room

theorem receivePay {g : SFunc}
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .pay) (got : cert.prog[95]? = some g)
    (hs : SFunc.RunSpine cert x g (some y)) (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = sig :: nonce :: expiry :: start :: value :: recipient :: raw :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m) (room : ptr.toNat ≤ 2 ^ 65) :
    LocatedReturn F (fun _ => Accepted F raw.toAddress ∧ TransferSite F raw.toAddress) x (some y) := by
  cases Option.some.inj (got.symm.trans (show cert.prog[95]? = some t_4571_c95 from rfl))
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_4571_c95 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw ?_ ?_
  · intro _ _ run _ _ _ _
    exact (run.noRet_some_false noReturnTable rfl).elim
  intro n _ hs hc hst hm _
  exact checkedBody (pc := (0x45,0xeb))
    (hash := [0xd0, 0x99, 0xcc, 0x98, 0xef, 0x71, 0x10, 0x7a, 0x61, 0x6c,
      0x4f, 0x0f, 0x94, 0x1f, 0x04, 0xc3, 0x22, 0xd8, 0xe2, 0x54,
      0xfe, 0x26, 0xb3, 0xc6, 0x66, 0x8d, 0xb8, 0x7a, 0xae, 0x41,
      0x3d, 0xe8])
    (fits := by decide) scope frame guard hs hc hst hm ok room

end Blanc.V4.Usdc.Authorization.SignedPay22
