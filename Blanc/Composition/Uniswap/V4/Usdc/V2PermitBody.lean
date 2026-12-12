import Blanc.Lift.SpineContext
import Blanc.Composition.Uniswap.V4.Usdc.V2Digest
import Blanc.Composition.Uniswap.V4.Usdc.V2GrantOwner

/-! # A returning V2 permit has matched the recovered signer to its owner -/

namespace Blanc.V4.Usdc.Authorization.Permit

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline SolcPush
open Blanc.Lift.UniswapV4.PoolManager (mask160 mask160_and_toAddress_toU256)

structure Tags where
  valid : UInt8 × UInt8
  resume : UInt8 × UInt8
  hash : UInt8 × UInt8
  accept : UInt8 × UInt8
  index : Nat
  expired : SFunc
  denied : SFunc
  passed : SFunc

def permitType : NextOp := .push
  [0x6e, 0x71, 0xed, 0xae, 0x12, 0xb1, 0xb9, 0x7f, 0x4d, 0x1f, 0x60, 0x37, 0x0f, 0xef, 0x10, 0x10,
   0x5f, 0xa2, 0xfa, 0xae, 0x01, 0x26, 0x11, 0x4a, 0x16, 0x9c, 0x64, 0x84, 0x5d, 0x61, 0x26, 0xc9]
  (by decide)

def compareSigner (accept : UInt8 × UInt8) (bad pass : SFunc) : SFunc :=
  (.dest (.next addressMask (.next (.plain .and) (.next (.plain .eq)
    (.next (tag accept) (.branch bad pass))))))

def encode (t : Tags) : SFunc :=
  (.dest (.next addressMask (.next (.plain (.dup 0)) (.next (.plain (.dup 8))
    (.next (.plain .and) (.next (byte 0) (.next (.plain (.dup 1)) (.next (.plain (.dup 1))
    (.next (.plain .mstore) (.next (byte 17) (.next (byte 32) (.next (.plain (.swap 0))
    (.next (.plain (.dup 1)) (.next (.plain .mstore) (.next (byte 64)
    (.next (.plain (.swap 1)) (.next (.plain (.dup 2)) (.next (.plain (.swap 0))
    (.next (.plain .keccak256) (.next (.plain (.dup 0)) (.next (.plain .sload)
    (.next (byte 1) (.next (.plain (.dup 1)) (.next (.plain .add) (.next (.plain (.swap 0))
    (.next (.plain (.swap 1)) (.next (.plain .sstore) (.next (.plain (.dup 2))
    (.next (.plain .mload) (.next permitType (.next (.plain (.swap 2))
    (.next (.plain (.dup 1)) (.next (.plain .add) (.next (.plain (.swap 2))
    (.next (.plain (.swap 0)) (.next (.plain (.swap 2)) (.next (.plain .mstore)
    (.next (.plain (.dup 1)) (.next (.plain (.dup 3)) (.next (.plain .add)
    (.next (.plain (.dup 4)) (.next (.plain (.swap 0)) (.next (.plain .mstore)
    (.next (.plain (.swap 3)) (.next (.plain (.dup 10)) (.next (.plain .and)
    (.next (byte 96) (.next (.plain (.dup 2)) (.next (.plain .add) (.next (.plain .mstore)
    (.next (byte 128) (.next (.plain (.dup 1)) (.next (.plain .add)
    (.next (.plain (.dup 9)) (.next (.plain (.swap 0)) (.next (.plain .mstore)
    (.next (byte 160) (.next (.plain (.dup 1)) (.next (.plain .add)
    (.next (.plain (.swap 3)) (.next (.plain (.swap 0)) (.next (.plain (.swap 3))
    (.next (.plain .mstore) (.next (byte 192) (.next (.plain (.dup 0))
    (.next (.plain (.dup 4)) (.next (.plain .add) (.next (.plain (.dup 8))
    (.next (.plain (.swap 0)) (.next (.plain .mstore) (.next (.plain (.dup 1))
    (.next (.plain .mload) (.next (.plain (.dup 0)) (.next (.plain (.dup 5))
    (.next (.plain .sub) (.next (.plain (.swap 0)) (.next (.plain (.swap 1))
    (.next (.plain .add) (.next (.plain (.dup 1)) (.next (.plain .mstore) (.next (byte 224)
    (.next (.plain (.swap 0)) (.next (.plain (.swap 3)) (.next (.plain .add)
    (.next (.plain (.swap 0)) (.next (.plain .mstore) (.next (byte 15)
    (.next (.plain .sload) (.next (tag t.resume) (.next (.plain (.swap 0))
    (.next (.plain (.dup 6)) (.next (.plain (.dup 6)) (.next (.plain (.dup 6))
    (.next (.plain (.dup 6)) (.next (tag t.hash) (.callNext t.index (compareSigner t.accept t.denied t.passed)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

def body (t : Tags) : SFunc :=
  (.dest (.next (.plain .timestamp) (.next (.plain (.dup 4)) (.next (.plain .lt)
    (.next (.plain .iszero) (.next (tag t.valid) (.branch t.expired (encode t))))))))

variable {F x mid : Frame.Run.Node} {c : Cert} {t : Tags} {j : Recover.Digest}
  {h : Recover.Checks} {mask : List Bool} {ctx : CallContext} {m : Memory}
  {s r v deadline amount spender owner ret : U256} {rest : List U256}

open Blanc.Lift.Usdc.ImplV2 in
def v2 : Tags :=
  ⟨(0x47, 0xca), (0x48, 0x6d), (0x4d, 0x2c), (0x48, 0xef), 84,
    t_4764_c71, t_4889_c71, t_48ef_c71⟩

open Blanc.Lift.Usdc.ImplV2_1 in
def v21 : Tags :=
  ⟨(0x41, 0x7b), (0x42, 0x1e), (0x46, 0xb5), (0x42, 0xa0), 83,
    t_4115_c71, t_423a_c71, t_42a0_c71⟩

open Blanc.Lift.Usdc.ImplV2 in
theorem bodyV2 : cert.prog[71]? = some (body v2) := rfl

open Blanc.Lift.Usdc.ImplV2_1 in
theorem bodyV21 : cert.prog[71]? = some (body v21) := rfl

private theorem scratch (a b : U256) (base : m.wordAt 64 = 128) :
    ((m.write (Bytes.toU256 [0]).toNat a.toBytes).write (Bytes.toU256 [32]).toNat b.toBytes).wordAt 64 = 128 := by
  change ((m.write 0 a.toBytes).write 32 b.toBytes).wordAt 64 = 128
  rw [Memory.wordAt_write_disjoint _ _ _ _ (.inl (Nat.le_refl 64)),
    Memory.wordAt_write_disjoint _ _ _ _ (.inl (show 32 ≤ 64 by decide)), base]

/-- The V2 grant handlers compare the masked digest result with the
masked owner kept on the stack by the ABI encoder. -/
theorem signerMatches {signer : Address} {accept : UInt8 × UInt8} {bad pass : SFunc}
    (table : entriesNoRet c.prog mask = true) (denied : noRet mask bad = true)
    (hs : SFunc.RunSpine c x (compareSigner accept bad pass) (some mid))
    (hst : x.start.state.stack = signer.toU256 :: (owner &&& mask160) :: rest)
    (witness : RecoveredTo F signer) :
    LocatedReturn F (fun _ => RecoveredTo F owner.toAddress) x (some mid) := by
  have : SpineStep (fun n e => LocatedReturn F (fun _ => RecoveredTo F owner.toAddress) n e) :=
    inferInstanceAs (SpineStep (LocatedReturn F (fun _ => RecoveredTo F owner.toAddress)))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold compareSigner at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw (fun _ _ run _ _ _ _ =>
    (run.noRet_some_false table denied).elim) ?_
  intro z nz _ _ _ _ _
  have same := U256.eqCheck_ne_zero_iff.mp nz
  change mask160 &&& signer.toU256 = owner &&& mask160 at same
  rw [WordBits.U256.and_comm mask160, mask160_and_toAddress_toU256, toAddress_toU256,
    mask160_and_toAddress_toU256] at same
  have eq := congrArg U256.toAddress same
  rw [toAddress_toU256, toAddress_toU256] at eq
  exact fun _ _ _ => eq ▸ witness

theorem result {g : SFunc}
    (entry : c.prog[71]? = some (body t)) (found : c.prog[t.index]? = some (Recover.digest j))
    (checked : Recover.Checked c j.index h mask)
    (expired : noRet mask t.expired = true) (denied : noRet mask t.denied = true)
    (scope : UsdcForkScope ctx.block.fork) (legacy : ctx.block.rules.stateGas = none)
    (asUsdc : RunsAs usdc ctx = true) (got : c.prog[71]? = some g)
    (hs : SFunc.RunSpine c x g (some mid)) (hc : x.start.context = ctx)
    (hst : x.start.state.stack = s :: r :: v :: deadline :: amount :: spender :: owner :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (base : m.wordAt 64 = 128) :
    LocatedReturn F (fun _ => RecoveredTo F owner.toAddress) x (some mid) := by
  have : SpineStep (fun n e => LocatedReturn F (fun _ => RecoveredTo F owner.toAddress) n e) :=
    inferInstanceAs (SpineStep (LocatedReturn F (fun _ => RecoveredTo F owner.toAddress)))
  have hw : x.start.state.world = x.start.state.world := rfl
  cases Option.some.inj (got.symm.trans entry)
  unfold body at hs
  step_spine_all
  refine cpsStep_contextWord (by decide) (word := fun cx => cx.block.timestamp)
    (step_contextRead (op := .timestamp) (cost := Gas.base) (word := fun cx => cx.block.timestamp) rfl)
    hs hc hst hm hw ?_
  intro y hs hc hst hm hw
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw (fun _ _ run _ _ _ _ =>
    (run.noRet_some_false checked.table expired).elim) ?_
  intro z _ hs hc hst hm hw
  unfold encode at hs
  step_spine_all
  refine LocatedReturn.store hs hc hst hm hw rfl ?_
  intro a post hs hc hst hm hw _
  unfold permitType at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro inner start y lookup run context stack memory _ loc hs hc
  obtain ⟨signer, hst, witness⟩ := Recover.digestResult found checked scope legacy asUsdc lookup run
    context stack memory (by
      rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, Memory.wordAt_write_self,
        scratch _ _ base]
      decide) (by
      rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, Memory.wordAt_write_self,
        scratch _ _ base]
      decide) (F := F) loc y rfl
  exact signerMatches checked.table denied hs hst witness

end Blanc.V4.Usdc.Authorization.Permit
