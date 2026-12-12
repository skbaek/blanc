import Blanc.Composition.Uniswap.V4.Usdc.V2GrantTime
import Blanc.Composition.Uniswap.V4.Usdc.V2PermitBody

/-! # Signed changes of allowance in V2

The three encoders differ in the type hash and the jump destinations.
Each leaves the same masked owner beneath the digest call. -/

namespace Blanc.V4.Usdc.Authorization.Grant

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline SolcPush
open Blanc.Lift.Usdc.ImplV2

structure Encoding where
  beginHash : UInt8 × UInt8
  typeHash : Bytes
  fits : typeHash.length ≤ 32
  resume : UInt8 × UInt8
  accept : UInt8 × UInt8
  denied : SFunc
  passed : SFunc

def encode (t : Encoding) : SFunc :=
  (.dest (.next (byte 64) (.next (.plain (.dup 0)) (.next (.plain .mload)
    (.next (.push t.typeHash t.fits) (.next (byte 32) (.next (.plain (.dup 2)) (.next (.plain .add)
    (.next (.plain .mstore) (.next addressMask (.next (.plain (.dup 0))
    (.next (.plain (.dup 12)) (.next (.plain .and) (.next (.plain (.dup 2))
    (.next (.plain (.dup 4)) (.next (.plain .add) (.next (.plain (.dup 1))
    (.next (.plain (.swap 0)) (.next (.plain .mstore) (.next (.plain (.swap 0))
    (.next (.plain (.dup 11)) (.next (.plain .and) (.next (byte 96)
    (.next (.plain (.dup 3)) (.next (.plain .add) (.next (.plain .mstore) (.next (byte 128)
    (.next (.plain (.dup 2)) (.next (.plain .add) (.next (.plain (.dup 10))
    (.next (.plain (.swap 0)) (.next (.plain .mstore) (.next (byte 160)
    (.next (.plain (.dup 2)) (.next (.plain .add) (.next (.plain (.dup 9))
    (.next (.plain (.swap 0)) (.next (.plain .mstore) (.next (byte 192)
    (.next (.plain (.dup 2)) (.next (.plain .add) (.next (.plain (.dup 8))
    (.next (.plain (.swap 0)) (.next (.plain .mstore) (.next (byte 224)
    (.next (.plain (.dup 0)) (.next (.plain (.dup 3)) (.next (.plain .add)
    (.next (.plain (.dup 8)) (.next (.plain (.swap 0)) (.next (.plain .mstore)
    (.next (.plain (.dup 3)) (.next (.plain .mload) (.next (.plain (.dup 0))
    (.next (.plain (.dup 4)) (.next (.plain .sub) (.next (.plain (.swap 0))
    (.next (.plain (.swap 1)) (.next (.plain .add) (.next (.plain (.dup 1))
    (.next (.plain .mstore) (.next (tag (1,0)) (.next (.plain (.swap 0))
    (.next (.plain (.swap 2)) (.next (.plain .add) (.next (.plain (.swap 0))
    (.next (.plain (.swap 2)) (.next (.plain .mstore) (.next (byte 15)
    (.next (.plain .sload) (.next (.plain (.swap 0)) (.next (.plain (.swap 1))
    (.next (.plain (.swap 0)) (.next (tag t.resume) (.next (.plain (.swap 0))
    (.next (.plain (.dup 6)) (.next (.plain (.dup 6)) (.next (.plain (.dup 6))
    (.next (.plain (.dup 6)) (.next (tag (0x4d,0x2c)) (.callNext 84
      (Permit.compareSigner t.accept t.denied t.passed))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def signed (t : Encoding) : SFunc :=
  (.dest (.next (tag t.beginHash) (.next (.plain (.dup 9)) (.next (.plain (.dup 5))
    (.next (.plain (.dup 8)) (.next (.plain (.dup 8)) (.next (tag (0x4d,0x9e)) (.callNext 83 (encode t)))))))))

variable {F x y : Frame.Run.Node} {m : Memory} {t : Encoding}
  {s r v nonce before after amount spender who ret : U256} {rest : List U256}

theorem signedResult {g : SFunc} {i : Nat} {fork : Fork}
    (entry : cert.prog[i]? = some (signed t)) (denied : noRet (List.replicate cert.prog.length false)
      t.denied = true)
    (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes .v2 fork F)
    (got : cert.prog[i]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = s :: r :: v :: nonce :: before :: after :: amount ::
      spender :: who :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (base : m.wordAt 64 = 128) :
    LocatedReturn F (fun _ => RecoveredTo F who.toAddress) x (some y) := by
  have : SpineStep (fun n e => LocatedReturn F (fun _ => RecoveredTo F who.toAddress) n e) :=
    inferInstanceAs (SpineStep (LocatedReturn F (fun _ => RecoveredTo F who.toAddress)))
  have hw : x.start.state.world = x.start.state.world := rfl
  cases Option.some.inj (got.symm.trans entry)
  unfold signed at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro g inner z lookup run _ stack mem _ loc hs hc
  obtain ⟨hst, n, hm, ptr⟩ := window lookup run stack mem base (F := F) loc z rfl
  have hw : z.start.state.world = z.start.state.world := rfl
  unfold encode at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro g inner resumed got run ctx stack mem _ loc hs _
  obtain ⟨signer, hst, witness⟩ := Recover.digestResult Recover.digestV2 Recover.v2
    (frame.fork.symm ▸ scope) (legacy scope frame.toUsdcRuns (spine_self_mem F))
    frame.runsAs got run ctx stack mem (by
      rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, Memory.wordAt_write_self, ptr]
      decide) (by
      rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, Memory.wordAt_write_self, ptr]
      decide) loc resumed rfl
  exact Permit.signerMatches Recover.v2.table denied hs hst witness

def encoding66 : Encoding :=
  ⟨(0x49, 0x82),
    [0x80, 0x8c, 0x10, 0x40, 0x7a, 0x79, 0x6f, 0x3e, 0xf2, 0xc7, 0xea, 0x38, 0xc0, 0x63, 0x8e, 0xa9,
     0xd2, 0xb8, 0xa1, 0xc6, 0x3e, 0x3c, 0xa9, 0xe1, 0xf5, 0x6c, 0xe8, 0x4a, 0xe5, 0x9d, 0xf7, 0x3c],
    by decide, (0x4a, 0x15), (0x4a, 0x97), t_4a31_c66, t_4a97_c66⟩

theorem signed66 : cert.prog[66]? = some (signed encoding66) := rfl

def encoding70 : Encoding :=
  ⟨(0x46, 0x31),
    [0x42, 0x42, 0x22, 0xbb, 0x05, 0x0a, 0x1f, 0x7f, 0x14, 0x01, 0x72, 0x32, 0xa5, 0x67, 0x1f, 0x26,
     0x80, 0xa2, 0xd3, 0x42, 0x0f, 0x50, 0x4b, 0xd5, 0x65, 0xcf, 0x03, 0x03, 0x5c, 0x53, 0x19, 0x8a],
    by decide, (0x46, 0xc4), (0x47, 0x46), t_46e0_c70, t_4746_c70⟩

theorem signed70 : cert.prog[70]? = some (signed encoding70) := rfl

def encoding72 : Encoding :=
  ⟨(0x44, 0x62),
    [0xb7, 0x05, 0x59, 0xe9, 0x4c, 0xbd, 0xa9, 0x19, 0x58, 0xeb, 0xec, 0x07, 0xf9, 0xb6, 0x5b, 0x3b,
     0x49, 0x00, 0x97, 0xc8, 0xd2, 0x5c, 0x8d, 0xac, 0xd7, 0x11, 0x05, 0xdf, 0x10, 0x15, 0xb6, 0xd8],
    by decide, (0x44, 0xf5), (0x45, 0x77), t_4511_c72, t_4577_c72⟩

theorem signed72 : cert.prog[72]? = some (signed encoding72) := rfl

end Blanc.V4.Usdc.Authorization.Grant
