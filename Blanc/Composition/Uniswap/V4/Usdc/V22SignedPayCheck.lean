import Blanc.Composition.Uniswap.V4.Usdc.V22PermitDigest

/-! # From the signed payment digest to authentication of the source account

The return stack connects the account in the library call to the later debit.
The name and domain buffers can move the free memory pointer. -/

namespace Blanc.V4.Usdc.Authorization.SignedPay22

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl
open Signature Permit22

variable {F x y : Frame.Run.Node} {fork : Fork} {m : Memory}
  {sig ptr raw nonce expiry start value recipient ret : U256} {rest : List U256}

open Blanc.Lift.UniswapV4.PoolManager (mask160 mask160_and_toAddress)

private theorem encode {h separator tag : U256}
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .pay) (hs : SFunc.RunSpine cert x t_4eb4_c111 (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = h :: raw :: tag :: usdcSignatureChecker.toU256 ::
      sig :: separator :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m)
    (room : ptr.toNat ≤ 2 ^ 255 + 2 ^ 100) :
    LocatedReturn F (fun z => Accepted F raw.toAddress ∧ z.start.state.stack = rest) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  have hs := hs.toPrefix
  unfold t_4eb4_c111 at hs
  iterate 54 step_spine
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, ok.free,
    show Bytes.toU256 [4] = 4 from rfl, show Bytes.toU256 [32] = 32 from rfl] at hst hm
  have plus {p k : U256} {n i : Nat} (hp : p.toNat = ptr.toNat + n)
      (hk : k.toNat = i) (sum : n + i ≤ 132) :
      (k + p).toNat = ptr.toNat + (n + i) := by
    rw [U256.toNat_add, hp, hk, Nat.lowBits_eq_of_lt (by omega)]
    omega
  have base : ptr.toNat = ptr.toNat + 0 := rfl
  have first := plus base (show (4 : U256).toNat = 4 from rfl) (by decide)
  have second := plus first (show (32 : U256).toNat = 32 from rfl) (by decide)
  have third := plus second (show (32 : U256).toNat = 32 from rfl) (by decide)
  have fourth := plus third (show (32 : U256).toNat = 32 from rfl) (by decide)
  have dest := plus fourth (show (32 : U256).toNat = 32 from rfl) (by decide)
  have low := ok.low
  have allocated := ok.allocated
  have size := ok.length
  iterate 5 rw [Memory.wordAt_write_disjoint _ sig.toNat _ _ (.inr (by omega))] at hst
  refine payCopyCheck (ptr := ptr) scope frame guard hs hc hst hm ?_ (by omega) (by omega)
  iterate 3 refine Arguments.keep ?_ _ (by omega)
  refine ⟨by omega, ?_, ?_⟩
  · iterate 2 rw [Memory.wordAt_write_disjoint _ 64 _ _ (.inr (by omega))]
    exact ok.free
  rw [first, Memory.wordAt_write_self]
  change (mask160 &&& raw).toAddress = _
  rw [WordBits.U256.and_comm, mask160_and_toAddress]

theorem checkSignature {hash : U256} {g : SFunc}
    (scope : fork.ruleSet.stateGas = none) (frame : UsdcFrame mainnetCodes .v22 fork F)
    (guard : Guard F .v22 .pay) (got : cert.prog[111]? = some g)
    (hs : SFunc.RunSpine cert x g (some y)) (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = sig :: hash :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m) (room : ptr.toNat ≤ 2 ^ 66) :
    LocatedReturn F (fun z => Accepted F raw.toAddress ∧ z.start.state.stack = rest) x (some y) := by
  cases Option.some.inj (got.symm.trans (show cert.prog[111]? = some t_4e88_c111 from rfl))
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_4e88_c111 at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro g inner n got run _ stack mem _ loc hs hc
  obtain ⟨sep, top, hst, saved, bound⟩ := domain got run stack mem ok room loc n rfl
  have hm : n.start.state.memory.ByteEq n.start.state.memory := fun _ => rfl
  have hw : n.start.state.world = n.start.state.world := rfl
  unfold t_4eae_c111 at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro f j z entry body _ words memory _ _ cont context
  obtain ⟨⟨h, stack⟩, kept⟩ := Permit22.digest entry body words memory saved (by omega) z rfl
  exact encode scope frame guard cont context stack (fun _ => rfl) kept bound

end Blanc.V4.Usdc.Authorization.SignedPay22
