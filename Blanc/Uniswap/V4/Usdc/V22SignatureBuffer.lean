import Blanc.Uniswap.V4.Usdc.V22SignatureResult

/-! # Decoding the signature into the library's first dynamic buffer -/

namespace Blanc.V4.Usdc.Authorization.Signature

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.Usdc.Lib

variable {F x : Frame.Run.Node} {e : Option Frame.Run.Node}
  {len src a b c digest raw ret : U256} {rest : List U256}

def advance (len : U256) := 128 + (32 + (((31 + len) / 32) * 32))

private theorem room (bound : len.toNat ≤ 2 ^ 32) :
    160 ≤ (advance len).toNat ∧ (advance len).toNat ≤ 2 ^ 65 := by
  unfold advance
  rw [U256.toNat_add, U256.toNat_add, U256.toNat_mul, U256.toNat_div (by decide),
    U256.toNat_add, show (31 : U256).toNat = 31 from rfl,
    show (32 : U256).toNat = 32 from rfl, show (128 : U256).toNat = 128 from rfl]
  rw [Nat.lowBits_eq_of_lt (show 31 + len.toNat < 2 ^ 256 by omega),
    Nat.lowBits_eq_of_lt (show (31 + len.toNat) / 32 * 32 < 2 ^ 256 by omega),
    Nat.lowBits_eq_of_lt (show 32 + (31 + len.toNat) / 32 * 32 < 2 ^ 256 by omega),
    Nat.lowBits_eq_of_lt (by omega)]
  omega

def decoded (len : U256) (bs : Bytes) :=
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

/-- Both the signature library and the dynamic permit allocate the
first payload at 128 and use the same rounded free pointer. -/
theorem allocation (bs : Bytes) (bound : len.toNat ≤ 2 ^ 32) :
    ∃ top : U256, 160 ≤ top.toNat ∧ top.toNat ≤ 2 ^ 65 ∧
      Buffer top (decoded len bs) ∧ (decoded len bs).wordAt 128 = len :=
  ⟨advance len, (room bound).1, (room bound).2, ready bs bound⟩

open SolcPush

/-- The library and the permit handler use the same signature copy routine. -/
def decoder (target : UInt8 × UInt8) (i : Nat) (f : SFunc) : SFunc :=
  (.dest (.next (.plain (.swap 1)) (.next (.plain (.swap 0)) (.next (.plain (.dup 0))
    (.next (.plain (.dup 0)) (.next (byte 31) (.next (.plain .add) (.next (byte 32)
    (.next (.plain (.dup 0)) (.next (.plain (.swap 1)) (.next (.plain .div)
    (.next (.plain .mul) (.next (byte 32) (.next (.plain .add) (.next (byte 64)
    (.next (.plain .mload) (.next (.plain (.swap 0)) (.next (.plain (.dup 1))
    (.next (.plain .add) (.next (byte 64) (.next (.plain .mstore) (.next (.plain (.dup 0))
    (.next (.plain (.swap 3)) (.next (.plain (.swap 2)) (.next (.plain (.swap 1))
    (.next (.plain (.swap 0)) (.next (.plain (.dup 1)) (.next (.plain (.dup 1))
    (.next (.plain .mstore) (.next (byte 32) (.next (.plain .add) (.next (.plain (.dup 3))
    (.next (.plain (.dup 3)) (.next (.plain (.dup 0)) (.next (.plain (.dup 2))
    (.next (.plain (.dup 4)) (.next (.plain .calldatacopy) (.next (byte 0)
    (.next (.plain (.swap 2)) (.next (.plain .add) (.next (.plain (.swap 1))
    (.next (.plain (.swap 0)) (.next (.plain (.swap 1)) (.next (.plain .mstore)
    (.next (.plain .pop) (.next (.plain (.swap 2)) (.next (.plain (.swap 5))
    (.next (.plain .pop) (.next (tag target) (.next (.plain (.swap 4)) (.next (.plain .pop)
    (.next (.plain .pop) (.next (.plain .pop) (.next (.plain .pop) (.next (.plain .pop) (.callNext i f))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem decodeAt {codeCert : Cert} {target : UInt8 × UInt8} {i : Nat} {f : SFunc} {Q : Prop}
    (hs : SFunc.RunPrefix codeCert x (decoder target i f) e)
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = a :: len :: src :: b :: c :: digest :: raw :: rest)
    (hm : x.start.state.memory.ByteEq initial) (bound : len.toNat ≤ 2 ^ 32)
    (k : ∀ y d top m, SFunc.RunPrefix codeCert y (.callNext i f) e →
      y.start.context = F.start.context →
      y.start.state.stack = d :: 128 :: digest :: raw :: rest →
      y.start.state.memory.ByteEq m → Buffer top m → 160 ≤ top.toNat → top.toNat ≤ 2 ^ 65 →
      (m.wordAt 128).toNat ≤ 2 ^ 64 → LocatedClaim F Q y e) :
    LocatedClaim F Q x e := by
  have : SpineStep (fun n e => LocatedClaim F Q n e) :=
    inferInstanceAs (SpineStep (LocatedClaim F Q))
  have : SpineCut (fun n e => LocatedClaim F Q n e) :=
    inferInstanceAs (SpineCut (LocatedClaim F Q))
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold decoder at hs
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
  obtain ⟨top, low, high, base, size⟩ :=
    allocation (F.start.context.calldata.sliceD src.toNat len.toNat 0) bound
  refine k _ _ top _ hs hc hst ?_ base low high ?_
  · rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, ptr,
      show Bytes.toU256 [32] + 128 = 160 from rfl] at hm
    exact hm
  rw [size]
  omega

theorem decode (scope : UsdcForkScope F.start.context.block.fork)
    (legacy : F.start.context.block.rules.stateGas = none) (asUsdc : RunsAs usdc F.start.context = true)
    (positive : Positive F) (hs : SFunc.RunPrefix cert x t_00c1_c13 e)
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = a :: len :: src :: b :: c :: digest :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq initial) (bound : len.toNat ≤ 2 ^ 32) :
    LocatedClaim F (Accepted F raw.toAddress) x e := by
  refine decodeAt (target := (1, 0x16)) (i := 6) (f := t_0102_c13) hs hc hst hm bound ?_
  intro y d top m run context stack memory base low high size
  exact invoke scope legacy asUsdc positive run context stack memory base (by omega) high size

end Blanc.V4.Usdc.Authorization.Signature
