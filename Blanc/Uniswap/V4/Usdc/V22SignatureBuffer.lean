import Blanc.Uniswap.V4.Usdc.V22SignatureResult

/-! # Decoding the signature into the library's first dynamic buffer -/

namespace Blanc.V4.Usdc.Authorization.Signature

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.Usdc.Lib

variable {F x : Frame.Run.Node} {e : Option Frame.Run.Node}
  {len src a b c digest raw ret : U256} {rest : List U256}

private def advance (len : U256) := 128 + (32 + (((31 + len) / 32) * 32))

private theorem room (bound : len.toNat ≤ 2 ^ 32) :
    128 ≤ (advance len).toNat ∧ (advance len).toNat ≤ 2 ^ 65 := by
  unfold advance
  rw [U256.toNat_add, U256.toNat_add, U256.toNat_mul, U256.toNat_div (by decide),
    U256.toNat_add, show (31 : U256).toNat = 31 from rfl,
    show (32 : U256).toNat = 32 from rfl, show (128 : U256).toNat = 128 from rfl]
  rw [Nat.lowBits_eq_of_lt (show 31 + len.toNat < 2 ^ 256 by omega),
    Nat.lowBits_eq_of_lt (show (31 + len.toNat) / 32 * 32 < 2 ^ 256 by omega),
    Nat.lowBits_eq_of_lt (show 32 + (31 + len.toNat) / 32 * 32 < 2 ^ 256 by omega),
    Nat.lowBits_eq_of_lt (by omega)]
  omega

private def decoded (len : U256) (bs : Bytes) :=
  ((((initial.write 64 (advance len).toBytes).write 128 len.toBytes).write 160 bs).write
    (160 + len).toNat (0 : U256).toBytes)

private theorem ready (bs : Bytes) (bound : len.toNat ≤ 2 ^ 32) :
    Buffer (advance len) (decoded len bs) ∧ (decoded len bs).wordAt 128 = len := by
  have above : 160 ≤ (160 + len).toNat := by
    rw [U256.toNat_add, show (160 : U256).toNat = 160 from rfl, Nat.lowBits_eq_of_lt (by omega)]
    omega
  unfold decoded
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · iterate 3 rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega))]
    rw [Memory.wordAt_write_self]
  · unfold initial
    iterate 5 rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega))]
    rfl
  · unfold initial
    iterate 3 rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega))]
    iterate 2 rw [Memory.wordAt_write_disjoint _ _ _ _ (.inl (by rw [U256.length_toBytes]))]
    rfl
  · iterate 2 rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega))]
    rw [Memory.wordAt_write_self]

theorem decode (scope : UsdcForkScope F.start.context.block.fork)
    (legacy : F.start.context.block.rules.stateGas = none) (asUsdc : RunsAs usdc F.start.context = true)
    (positive : Positive F) (hs : SFunc.RunPrefix cert x t_00c1_c13 e)
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = a :: len :: src :: b :: c :: digest :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq initial) (bound : len.toNat ≤ 2 ^ 32) :
    LocatedClaim F (Accepted F raw.toAddress) x e := by
  have : SpineStep (fun n e => LocatedClaim F (Accepted F raw.toAddress) n e) :=
    inferInstanceAs (SpineStep (LocatedClaim F (Accepted F raw.toAddress)))
  have : SpineCut (fun n e => LocatedClaim F (Accepted F raw.toAddress) n e) :=
    inferInstanceAs (SpineCut (LocatedClaim F (Accepted F raw.toAddress)))
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_00c1_c13 at hs
  step_spine_all
  refine cpsPre_calldatacopy hs hc hst hm hw ?_
  intro z hs hc hst hm hw
  step_spine_all
  have ptr : initial.wordAt 64 = 128 := by
    unfold initial
    rw [Memory.wordAt_write_self]
    rfl
  change _ = _ :: initial.wordAt 64 :: _ at hst
  rw [ptr] at hst
  obtain ⟨base, size⟩ := ready (F.start.context.calldata.sliceD src.toNat len.toNat 0) bound
  refine invoke scope legacy asUsdc positive hs hc hst ?_ base (room bound).1 (room bound).2 ?_
  · rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, ptr,
      show Bytes.toU256 [32] + 128 = 160 from rfl] at hm
    exact hm
  rw [size]
  omega

end Blanc.V4.Usdc.Authorization.Signature
