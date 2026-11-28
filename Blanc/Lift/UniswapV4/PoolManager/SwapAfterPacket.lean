import Blanc.Lift.UniswapV4.PoolManager.SwapAfterDispatch
import Blanc.Lift.UniswapV4.PoolManager.SwapHookPacket

/-! The selector of the afterSwap callback on the actual manager spine. -/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

private def afterSelectorBytes : Bytes := [0xb4,0x7b,0x2f,0xb1]

private def afterSelectorAt (M : Memory) (base : U256) : Prop :=
  (M.read (base.toNat + 32) 4).1 = afterSelectorBytes

private theorem after_store_offset (base k : U256) (bound : base.toNat + 512 < 2^256)
    (lo : 36 ≤ k.toNat) (hi : k.toNat ≤ 512) : base.toNat + 36 ≤ (base + k).toNat := by
  rw [WordBits.toNat_add_lt, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem after_packet_store {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {f : SFunc} {ctx : CallContext} {M : Memory}
    {i x base : U256} {rest : List U256} {W : World}
    (hs : SFunc.RunSpine cert nd (.next (.plain .mstore) f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = i :: x :: rest) (hm : nd.start.state.memory.ByteEq M)
    (hw : nd.start.state.world = W) (prefixBytes : afterSelectorAt M base) (above : base.toNat + 36 ≤ i.toNat)
    (k : ∀ nx N, SFunc.RunSpine cert nx f endN → nx.start.context = ctx → nx.start.state.stack = rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W → afterSelectorAt N base → R nx endN) : R nd endN := by
  apply cpsStep_mstore_opaque hs hc hst hm hw
  intro nx N hs hc hst hm hw eq
  exact k _ _ hs hc hst hm hw ((Memory.read_eq_of_agreeOn (i := base.toNat + 32) (sz := 4) (Memory.agreeOn_of_byteEq_left eq
    (Memory.agreeOn_write_of_ge _ _ _ _ _ above))).trans prefixBytes)

local macro "after_argument_store" : tactic => do
  let hs := Lean.mkIdent `hs
  let hc := Lean.mkIdent `hc
  let hst := Lean.mkIdent `hst
  let hm := Lean.mkIdent `hm
  let hw := Lean.mkIdent `hw
  let hp := Lean.mkIdent `hp
  let bound := Lean.mkIdent `bound
  `(tactic|
    (apply after_packet_store $hs $hc $hst $hm $hw $hp (by
         try rw [WordBits.U256.add_assoc]
         exact after_store_offset _ _ $bound (by decide) (by decide))
     ; intro _ _ $hs $hc $hst $hm $hw $hp))

private theorem afterSwap_params_packet {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {params len off hook delta ret base : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3c16_c197 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = params :: Bytes.toU256 [0x3e,0xe1] :: len :: off :: Bytes.toU256 [0x38,0xef] :: base :: Bytes.toU256 [0x3e,0xfc] ::
        base :: hook :: Bytes.toU256 [0x18,0xed] :: Bytes.toU256 [0x3f,0x08] :: 0 :: Bytes.toU256 [0x3f,0x0e] ::
        0 :: delta :: ret :: params :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (hp : afterSelectorAt M base) (bound : base.toNat + 512 < 2^256)
    (k : ∀ nx N, SFunc.RunSpine cert nx (.callNext 44 t_38ef_c203) endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 [0x30,0x6c] :: off :: len :: (base + Bytes.toU256 [0x01,0x84]) ::
        Bytes.toU256 [0x38,0xef] :: base :: Bytes.toU256 [0x3e,0xfc] :: base :: hook :: Bytes.toU256 [0x18,0xed] ::
        Bytes.toU256 [0x3f,0x08] :: 0 :: Bytes.toU256 [0x3f,0x0e] :: 0 :: delta :: ret :: params :: rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W →
      (N.read (base.toNat + 32) 4).1 = [0xb4,0x7b,0x2f,0xb1] → R nx endN) : R nd endN := by
  dsimp only [t_3c16_c197] at hs
  iterate 8 step_spine
  try norm_stack hst
  after_argument_store
  iterate 7 step_spine
  try norm_stack hst
  after_argument_store
  iterate 8 step_spine
  try norm_stack hst
  after_argument_store
  try norm_stack hst
  apply cpsStep_jump (f := t_3ee1_c203) rfl hs hc hst hm hw
  intro nx hs hc hst hm hw
  dsimp only [t_3ee1_c203] at hs
  iterate 5 step_spine
  try norm_stack hst
  after_argument_store
  iterate 4 step_spine
  try norm_stack hst
  after_argument_store
  iterate 5 step_spine
  try norm_stack hst
  exact k _ _ hs hc hst hm hw hp

/-- Starting at the enabled callback encoder, all fixed ABI fields are stored after
the four selector bytes. The dynamic bytes copy starts at base plus 388. -/
theorem afterSwap_fixed_packet {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [SpineStep R]
    {nd : Frame.Run.Node} {endN : Option Frame.Run.Node} {ctx : CallContext} {M : Memory} {W : World}
    {params len off key hook delta ret base : U256} {rest : List U256}
    (hs : SFunc.RunSpine cert nd t_3e40_c156 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = params :: len :: off :: key :: hook :: 0 :: 0 :: delta :: ret :: params :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (free : M.wordAt 64 = base) (bound : base.toNat + 512 < 2^256)
    (k : ∀ nx N, SFunc.RunSpine cert nx (.callNext 44 t_38ef_c203) endN → nx.start.context = ctx →
      nx.start.state.stack = Bytes.toU256 [0x30,0x6c] :: off :: len :: (base + Bytes.toU256 [0x01,0x84]) ::
        Bytes.toU256 [0x38,0xef] :: base :: Bytes.toU256 [0x3e,0xfc] :: base :: hook :: Bytes.toU256 [0x18,0xed] ::
        Bytes.toU256 [0x3f,0x08] :: 0 :: Bytes.toU256 [0x3f,0x0e] :: 0 :: delta :: ret :: params :: rest →
      nx.start.state.memory.ByteEq N → nx.start.state.world = W →
      (N.read (base.toNat + 32) 4).1 = [0xb4,0x7b,0x2f,0xb1] → R nx endN) : R nd endN := by
  dsimp only [t_3e40_c156] at hs
  iterate 16 step_spine
  try norm_stack hst
  rw [show (Bytes.toU256 [64]).toNat = 64 by decide, free] at hst
  iterate 7 step_spine
  try norm_stack hst
  apply cpsStep_mstore_opaque hs hc hst hm hw
  intro nx N hs hc hst hm hw eq
  have addr : (base + Bytes.toU256 [32]).toNat = base.toNat + 32 := by
    rw [WordBits.toNat_add_lt, show (Bytes.toU256 [32]).toNat = 32 by decide, Nat.mod_eq_of_lt (by omega)]
  rw [addr] at eq
  have hp : afterSelectorAt N base := (Memory.read_eq_of_byteEq' eq _ 4).trans
    ((hookSelector_write _ _ _).trans (by decide))
  try norm_stack hst
  iterate 4 step_spine
  try norm_stack hst
  after_argument_store
  iterate 13 step_spine
  try norm_stack hst
  after_argument_store
  iterate 9 step_spine
  try norm_stack hst
  after_argument_store
  iterate 9 step_spine
  try norm_stack hst
  after_argument_store
  iterate 9 step_spine
  try norm_stack hst
  after_argument_store
  iterate 5 step_spine
  try norm_stack hst
  after_argument_store
  try norm_stack hst
  apply cpsStep_jump (f := t_3c16_c197) rfl hs hc hst hm hw
  intro nx hs hc hst hm hw
  exact afterSwap_params_packet hs hc hst hm hw hp bound k

end Blanc.Lift.UniswapV4.PoolManager
