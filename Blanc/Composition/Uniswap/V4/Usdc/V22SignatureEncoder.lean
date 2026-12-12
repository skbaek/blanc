import Blanc.Composition.Uniswap.V4.Usdc.V22SignaturePacket

/-! # Encoding the V2.2 library's contract signature call

The library uses the address it was given for the signature check. It
packs the ERC-1271 selector over the head of the encoded arguments. -/

namespace Blanc.V4.Usdc.Authorization.Signature

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.Usdc.Lib
open Blanc.Lift.UniswapV4.PoolManager (mask160 mask160_and_toAddress)

variable {F x y : Frame.Run.Node} {m : Memory} {ctx : CallContext}
  {p digest raw ret a b stop pad free : U256} {rest : List U256}

structure Buffer (free : U256) (m : Memory) : Prop where
  ptr : m.wordAt 64 = free
  scratch : m.wordAt 0 = 0
  empty : m.wordAt 96 = 0

private theorem Buffer.keep (base : Buffer free m) {j : Nat} (w : U256)
    (above : 128 ≤ j) : Buffer free (m.write j w.toBytes) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega)), base.ptr]
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega)), base.scratch]
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega)), base.empty]

private def magicHead : U256 := Nat.toU256 (0x1626ba7e * 2 ^ 224)

private theorem packed (legacy : ctx.block.rules.stateGas = none) (asUsdc : RunsAs usdc ctx = true)
    (hs : SFunc.RunPrefix cert x t_029c_c2 (some y)) (hc : x.start.context = ctx)
    (hst : x.start.state.stack = pad :: stop :: a :: b :: p :: digest :: magicHead ::
      U256.and mask160 raw :: 96 :: 0 :: 0 :: p :: digest :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (base : Buffer free m)
    (low : 128 ≤ free.toNat) (high : stop.toNat < 2 ^ 128)
    (long : free.toNat + 132 ≤ stop.toNat) :
    LocatedReturn F (Answer F raw.toAddress rest) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  have src : (free + 32).toNat = free.toNat + 32 := by
    rw [U256.toNat_add, show (32 : U256).toNat = 32 from rfl, Nat.lowBits_eq_of_lt (by omega)]
  have num : (stop - free).toNat = stop.toNat - free.toNat :=
    U256.toNat_sub_eq_of_le _ _ (U256.le_of_toNat_le_toNat (by omega))
  have size := SolcAbiCopy.subWord (stop - free) (by omega)
  unfold t_029c_c2 at hs
  iterate 50 step_spine
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, base.ptr, SolcAbiCopy.minusWord,
    show Bytes.toU256 [32] = 32 from rfl] at hst hm
  have addr : (U256.and mask160 raw).toAddress = raw.toAddress := by
    change (mask160 &&& raw).toAddress = _
    rw [WordBits.U256.and_comm, mask160_and_toAddress]
  let len := stop - free + Nat.toU256 (2 ^ 256 - 32)
  let tmp := (m.write free.toNat len.toBytes).write 64 stop.toBytes
  have saved : Buffer stop tmp := by
    have h := base.keep len low
    refine ⟨Memory.wordAt_write_self _ _ _, ?_, ?_⟩
    · exact (Memory.wordAt_write_disjoint _ _ _ _ (.inr (show 32 ≤ 64 by decide))).trans h.scratch
    · exact (Memory.wordAt_write_disjoint _ _ _ _ (.inl (by rw [U256.length_toBytes]))).trans h.empty
  have stored : tmp.wordAt free.toNat = len := by
    unfold tmp
    rw [Memory.wordAt_write_disjoint _ _ _ _ (.inl (by rw [U256.length_toBytes]; omega)),
      Memory.wordAt_write_self]
  have above : free.toNat + 32 ≤ (free + 32).toNat := src.ge
  rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr above), stored,
    Memory.wordAt_write_disjoint _ _ _ _ (.inr (show 64 + 32 ≤ (free + 32).toNat by omega)),
    saved.ptr] at hst
  refine packetCall legacy asUsdc addr hs hc hst hm ?_ (by omega) ?_ ?_ ?_ ?_ ?_
  · rw [Memory.wordAt_write_self]
    exact (selector_high_bytes magicHead (tmp.wordAt (free + 32).toNat)).trans (by decide +kernel)
  · exact (saved.keep _ (by omega)).ptr
  · exact (saved.keep _ (by omega)).scratch
  · exact (saved.keep _ (by omega)).empty
  · exact show 32 ≤ len.toNat by unfold len; omega
  · exact show stop.toNat + len.toNat < 2 ^ 256 by unfold len; omega

private def copyTags : SolcAbiCopy.Tags :=
  ⟨(2, 0x57), (2, 0x6f), (2, 0x9c), 12, 2, t_029c_c2⟩

private theorem entries : SolcAbiCopy.Entries cert copyTags := ⟨rfl, rfl⟩

/-- Given the library's decoded signature at byte 128, its contract
branch returns true only with the recorded approval by the supplied address. -/
theorem contract (legacy : ctx.block.rules.stateGas = none) (asUsdc : RunsAs usdc ctx = true)
    (hs : SFunc.RunSpine cert x t_0203_c10 (some y)) (hc : x.start.context = ctx)
    (hst : x.start.state.stack = 128 :: digest :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (base : Buffer free m)
    (low : 128 ≤ free.toNat) (high : free.toNat ≤ 2 ^ 65)
    (size : (m.wordAt 128).toNat ≤ 2 ^ 64) :
    LocatedReturn F (Answer F raw.toAddress rest) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  have hs := hs.toPrefix
  unfold t_0203_c10 at hs
  iterate 50 step_spine
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, base.ptr,
    show Bytes.toU256 [36] = 36 from rfl, show Bytes.toU256 [32] = 32 from rfl] at hst hm
  have first : (36 + free).toNat = 36 + free.toNat := by
    rw [U256.toNat_add, show (36 : U256).toNat = 36 from rfl, Nat.lowBits_eq_of_lt (by omega)]
  have second : (32 + (36 + free)).toNat = 68 + free.toNat := by
    rw [U256.toNat_add, show (32 : U256).toNat = 32 from rfl, first, Nat.lowBits_eq_of_lt (by omega)]
    omega
  have third : (32 + (32 + (36 + free))).toNat = 100 + free.toNat := by
    rw [U256.toNat_add, show (32 : U256).toNat = 32 from rfl, second, Nat.lowBits_eq_of_lt (by omega)]
    omega
  have dst : (32 + (32 + (32 + (36 + free)))).toNat = 132 + free.toNat := by
    rw [U256.toNat_add, show (32 : U256).toNat = 32 from rfl, third, Nat.lowBits_eq_of_lt (by omega)]
    omega
  rw [show (128 : U256).toNat = 128 from rfl,
    Memory.wordAt_write_disjoint _ _ _ _ (.inr (show 128 + 32 ≤ (32 + (32 + (36 + free))).toNat by omega)),
    Memory.wordAt_write_disjoint _ _ _ _ (.inr (show 128 + 32 ≤ (32 + (36 + free)).toNat by omega)),
    Memory.wordAt_write_disjoint _ _ _ _ (.inr (show 128 + 32 ≤ (36 + free).toNat by omega))] at hst
  refine SolcAbiCopy.copy (P := Buffer free) entries ?_ ?_ ?_ hs hc hst hm hw ?_
  · intro n j v keep above
    exact keep.keep v (by omega)
  · exact ((base.keep _ (by omega)).keep _ (by omega)).keep _ (by omega)
  · omega
  · intro z mem q endPtr run context stack memory _ kept lo hi
    rw [show Bytes.toU256 [22, 38, 186, 126] <<< (Bytes.toU256 [224]).toNat = magicHead
      by decide +kernel] at stack
    exact packed legacy asUsdc run context stack memory kept low (by omega) (by omega)

/-- At the library's signature check either path must establish the
owner's authorization before returning a nonzero result. -/
theorem checked {g : SFunc}
    (legacy : ctx.block.rules.stateGas = none) (asUsdc : RunsAs usdc ctx = true)
    (got : cert.prog[6]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (hc : x.start.context = ctx) (hst : x.start.state.stack = 128 :: digest :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (base : Buffer free m)
    (low : 128 ≤ free.toNat) (high : free.toNat ≤ 2 ^ 65)
    (size : (m.wordAt 128).toNat ≤ 2 ^ 64) :
    LocatedReturn F (fun z => Accepted F raw.toAddress ∨ Answer F raw.toAddress rest z) x (some y) := by
  refine check legacy asUsdc got hs hc hst hm ?_ ?_
  · rw [base.ptr]
    exact ⟨by omega, by omega⟩
  · intro a b d tail run context stack memory
    exact contract legacy asUsdc run context stack memory base low high size

end Blanc.V4.Usdc.Authorization.Signature
