import Blanc.Lift.LocatedPrefix
import Blanc.Lift.SolcAbiCopy
import Blanc.Lift.SelectorMemory
import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureCopy

/-! # The ERC-1271 packet sent by the V2.2 signature library

The first whole word carries the selector. The rest of the copy preserves
that word, the free pointer and the empty array at byte 96. -/

namespace Blanc.V4.Usdc.Authorization.Signature

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.Usdc.Lib

variable {F x y : Frame.Run.Node} {m : Memory} {ctx : CallContext}
  {p digest raw ret addr a b u src dst n size stop : U256} {rest : List U256}

private structure Packet (m : Memory) (stop : U256) : Prop where
  ptr : m.wordAt 64 = stop
  scratch : m.wordAt 0 = 0
  empty : m.wordAt 96 = 0
  start : 128 ≤ stop.toNat
  top : (m.wordAt stop.toNat).toNat >>> 224 = 0x1626ba7e

private theorem Packet.keep (h : Packet m stop) {j : Nat} (w : U256)
    (above : stop.toNat + 32 ≤ j) : Packet (m.write j w.toBytes) stop := by
  have := h.start
  refine ⟨?_, ?_, ?_, h.start, ?_⟩
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega)), h.ptr]
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega)), h.scratch]
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega)), h.empty]
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr above), h.top]

private theorem send (legacy : ctx.block.rules.stateGas = none) (asUsdc : RunsAs usdc ctx = true)
    (recipient : addr.toAddress = raw.toAddress)
    (hs : SFunc.RunPrefix cert x t_0369_c2 (some y))
    (hc : x.start.context = ctx)
    (hst : x.start.state.stack = src :: dst :: n :: size :: a :: stop :: u :: b :: addr ::
      96 :: 0 :: 0 :: p :: digest :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (packet : Packet m stop)
    (full : 32 ≤ size.toNat) (room : stop.toNat + size.toNat < 2 ^ 256)
    (above : stop.toNat + 32 ≤ dst.toNat) :
    LocatedReturn F (Answer F raw.toAddress rest) x (some y) := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_0369_c2 at hs
  step_spine_all
  refine cpsPre_exp hs hc hst hm hw ?_
  intro n hs hc hst hm hw
  step_spine_all
  refine cpsPre_gas hs hc hst hm hw ?_
  intro nx gas run context stack memory _
  refine staticResult run.toSpine (context ▸ legacy) (context ▸ asUsdc) stack memory recipient ?_ ?_ ?_ ?_ ?_
  · have sum : (size + stop).toNat = size.toNat + stop.toNat := by
      rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
    rw [selIsValidSignature, Blanc.V4.Proof.isValidSignature_selector_eq]
    rw [show (Bytes.toU256 [64]).toNat = 64 from rfl]
    refine Memory.selector_of_wordAt _ ?_ (by decide) ?_
    · rw [(packet.keep _ above).ptr, U256.toNat_sub_eq_of_le _ _ (U256.le_of_toNat_le_toNat (by omega))]
      omega
    · rw [(packet.keep _ above).ptr]
      exact (packet.keep _ above).top
  · rw [(packet.keep _ above).ptr]
    exact packet.start
  · rw [(packet.keep _ above).ptr]
    omega
  · exact (packet.keep _ above).scratch
  · exact (packet.keep _ above).empty

private def Copied (m : Memory) (src dst n stop : U256) : Prop :=
  (dst = stop ∧ 32 ≤ n.toNat ∧ (m.wordAt src.toNat).toNat >>> 224 = 0x1626ba7e ∧
    128 ≤ stop.toNat ∧ m.wordAt 64 = stop ∧ m.wordAt 0 = 0 ∧ m.wordAt 96 = 0) ∨
  (stop.toNat + 32 ≤ dst.toNat ∧ Packet m stop)

private theorem Copied.step (ready : Copied m src dst n stop) :
    stop.toNat ≤ dst.toNat ∧ Packet (m.write dst.toNat (m.wordAt src.toNat).toBytes) stop := by
  rcases ready with ⟨rfl, _, top, start, ptr, scratch, empty⟩ | ⟨above, packet⟩
  · refine ⟨Nat.le_refl _, ?_, ?_, ?_, start, ?_⟩
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega)), ptr]
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega)), scratch]
    · rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega)), empty]
    · rw [Memory.wordAt_write_self, top]
  · exact ⟨by omega, packet.keep _ above⟩

private theorem words (legacy : ctx.block.rules.stateGas = none) (asUsdc : RunsAs usdc ctx = true)
    (recipient : addr.toAddress = raw.toAddress)
    (full : 32 ≤ size.toNat) (room : stop.toNat + size.toNat < 2 ^ 256)
    (fuel : Nat) (hs : SFunc.RunPrefix cert x t_032c_c2 (some y))
    (hc : x.start.context = ctx)
    (hst : x.start.state.stack = src :: dst :: n :: size :: a :: stop :: u :: b :: addr ::
      96 :: 0 :: 0 :: p :: digest :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (ready : Copied m src dst n stop)
    (safe : dst.toNat + n.toNat < 2 ^ 256) (left : n.toNat < fuel) :
    LocatedReturn F (Answer F raw.toAddress rest) x (some y) := by
  induction fuel generalizing x src dst n m with
  | zero => omega
  | succ fuel ih =>
    have hw : x.start.state.world = x.start.state.world := rfl
    unfold t_032c_c2 at hs
    step_spine_all
    refine cpsPre_branch hs hc hst hm hw ?_ ?_
    · intro u ge hs hc hst hm hw
      have enough : 32 ≤ n.toNat := Nat.le_of_not_lt fun h =>
        U256.ltCheck_eq_zero_iff.mp ge (U256.lt_of_toNat_lt_toNat h)
      obtain ⟨le, packet⟩ := ready.step
      have offset : (32 + dst).toNat = 32 + dst.toNat := by
        rw [U256.toNat_add, show (32 : U256).toNat = 32 from rfl, Nat.lowBits_eq_of_lt (by omega)]
      have sub := SolcAbiCopy.subWord n enough
      unfold t_0335_c2 at hs
      step_spine_all
      refine cpsPre_jump (show cert.prog[7]? = some t_032c_c2 from rfl) hs hc hst hm hw ?_
      intro v run context stack mem _
      rw [show Bytes.toU256 [32] = 32 from rfl, SolcAbiCopy.minusWord] at stack
      refine ih (src := 32 + src) (dst := 32 + dst) (n := n + Nat.toU256 (2 ^ 256 - 32))
        run context stack mem (.inr ⟨by omega, packet⟩) (by omega) (by omega)
    intro u lt run context stack mem _
    have small : n.toNat < 32 := U256.toNat_lt_toNat (U256.ltCheck_ne_zero_iff.mp lt)
    rcases ready with ⟨_, bad, _⟩ | ⟨above, packet⟩
    · omega
    exact send legacy asUsdc recipient run context stack mem packet full room above

theorem packetCall (legacy : ctx.block.rules.stateGas = none) (asUsdc : RunsAs usdc ctx = true)
    (recipient : addr.toAddress = raw.toAddress)
    (hs : SFunc.RunPrefix cert x t_032c_c2 (some y))
    (hc : x.start.context = ctx)
    (hst : x.start.state.stack = src :: stop :: size :: size :: src :: stop :: u :: b :: addr ::
      96 :: 0 :: 0 :: p :: digest :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m)
    (top : (m.wordAt src.toNat).toNat >>> 224 = 0x1626ba7e)
    (start : 128 ≤ stop.toNat) (ptr : m.wordAt 64 = stop) (scratch : m.wordAt 0 = 0)
    (empty : m.wordAt 96 = 0)
    (full : 32 ≤ size.toNat) (room : stop.toNat + size.toNat < 2 ^ 256) :
    LocatedReturn F (Answer F raw.toAddress rest) x (some y) :=
  words legacy asUsdc recipient full room (size.toNat + 1) hs hc hst hm
    (.inl ⟨rfl, full, top, start, ptr, scratch, empty⟩) room (by omega)

end Blanc.V4.Usdc.Authorization.Signature
