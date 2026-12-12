import Blanc.Composition.Uniswap.V4.Usdc.V2Signer

/-! # The EIP-712 digest helper returns the recovered address -/

namespace Blanc.V4.Usdc.Authorization.Recover

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline SolcPush SolcRecovery
open Blanc.Lift.Usdc.ImplV2 (t_4d93_c84)

structure Digest where
  resume : UInt8 × UInt8
  dest : UInt8 × UInt8
  index : Nat

def eip712 : NextOp := .push (0x19 :: 1 :: List.replicate 30 0) (by decide)

def digest (j : Digest) : SFunc :=
  (.dest (.next (.plain (.dup 0)) (.next (.plain .mload) (.next (byte 32)
    (.next (.plain (.dup 0)) (.next (.plain (.dup 3)) (.next (.plain .add)
    (.next (.plain (.swap 1)) (.next (.plain (.swap 0)) (.next (.plain (.swap 1))
    (.next (.plain .keccak256) (.next (byte 64) (.next (.plain (.dup 0))
    (.next (.plain .mload) (.next eip712 (.next (.plain (.dup 1))
    (.next (.plain (.dup 5)) (.next (.plain .add) (.next (.plain .mstore) (.next (byte 34)
    (.next (.plain (.dup 1)) (.next (.plain .add) (.next (.plain (.dup 9))
    (.next (.plain (.swap 0)) (.next (.plain .mstore) (.next (byte 66)
    (.next (.plain (.dup 0)) (.next (.plain (.dup 2)) (.next (.plain .add)
    (.next (.plain (.swap 3)) (.next (.plain (.swap 0)) (.next (.plain (.swap 3))
    (.next (.plain .mstore) (.next (.plain (.dup 1)) (.next (.plain .mload)
    (.next (.plain (.dup 0)) (.next (.plain (.dup 2)) (.next (.plain .sub)
    (.next (.plain (.swap 0)) (.next (.plain (.swap 3)) (.next (.plain .add)
    (.next (.plain (.dup 3)) (.next (.plain .mstore) (.next (byte 98) (.next (.plain .add)
    (.next (.plain (.swap 0)) (.next (.plain .mstore) (.next (.plain (.dup 0))
    (.next (.plain .mload) (.next (.plain (.swap 1)) (.next (.plain .add)
    (.next (.plain .keccak256) (.next (byte 0) (.next (.plain (.swap 0))
    (.next (tag j.resume) (.next (.plain (.dup 1)) (.next (.plain (.dup 7))
    (.next (.plain (.dup 7)) (.next (.plain (.dup 7)) (.next (tag j.dest) (.callNext j.index t_4d93_c84)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

variable {F x mid : Frame.Run.Node} {c : Cert} {j : Digest} {i : Nat}
  {h : Checks} {mask : List Bool} {ctx : CallContext} {m : Memory}
  {a b u d v ret : U256} {rest : List U256}

open Blanc.Lift.Usdc.ImplV2 in
theorem digestV2 : cert.prog[84]? = some (digest ⟨(0x4d, 0x93), (0x4f, 0xbb), 91⟩) := rfl

open Blanc.Lift.Usdc.ImplV2_1 in
theorem digestV21 : cert.prog[83]? = some (digest ⟨(0x47, 0x1c), (0x49, 0x44), 89⟩) := rfl

private theorem enough {p : U256} (low : 96 ≤ p.toNat) (high : p.toNat ≤ 2 ^ 64) :
    Room (98 + p) := by
  unfold Room
  rw [U256.toNat_add, show (98 : U256).toNat = 98 from rfl, Nat.lowBits_eq_of_lt (by omega)]
  constructor <;> omega

theorem digestResult {g : SFunc}
    (found : c.prog[i]? = some (digest j)) (checked : Checked c j.index h mask)
    (scope : UsdcForkScope ctx.block.fork) (legacy : ctx.block.rules.stateGas = none)
    (asUsdc : RunsAs usdc ctx = true) (got : c.prog[i]? = some g)
    (hs : SFunc.RunSpine c x g (some mid)) (hc : x.start.context = ctx)
    (hst : x.start.state.stack = a :: b :: u :: d :: v :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m)
    (low : 96 ≤ (m.wordAt 64).toNat) (high : (m.wordAt 64).toNat ≤ 2 ^ 64) :
    LocatedReturn F (Signer F rest) x (some mid) := by
  have : SpineStep (fun n e => LocatedReturn F (Signer F rest) n e) :=
    inferInstanceAs (SpineStep (LocatedReturn F (Signer F rest)))
  have hw : x.start.state.world = x.start.state.world := rfl
  cases Option.some.inj (got.symm.trans found)
  unfold digest at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro inner start y lookup run context stack memory _ loc hs hc
  obtain ⟨⟨signer, hst, witness⟩, _⟩ := checked.result scope legacy asUsdc lookup run context stack memory
    (by
      rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, Memory.wordAt_write_self]
      exact enough low high) (F := F) loc y rfl
  have hm : y.start.state.memory.ByteEq y.start.state.memory := fun _ => rfl
  have hw : y.start.state.world = y.start.state.world := rfl
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ stack _ _ _ node eq
  cases Option.some.inj (ended.symm.trans eq)
  exact ⟨signer, stack, witness⟩

end Blanc.V4.Usdc.Authorization.Recover
