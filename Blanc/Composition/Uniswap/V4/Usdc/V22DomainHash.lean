import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureCall
import Blanc.Composition.Lift.UniswapV4.PositionManager.PermitKit

/-! # The V2.2 domain hash keeps the permit signature available -/

namespace Blanc.V4.Usdc.Authorization.Permit22

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F x y : Frame.Run.Node} {m : Memory} {fork : Fork}
  {sig ptr ret u v w a b d : U256} {rest : List U256}

/-- The signature length stays in the allocated part of memory.
The permit and domain hashes are built above it. -/
structure Saved (sig ptr : U256) (m : Memory) : Prop where
  low : 128 ≤ sig.toNat
  allocated : sig.toNat + 32 ≤ ptr.toNat
  length : (m.wordAt sig.toNat).toNat ≤ 2 ^ 64
  free : m.wordAt 64 = ptr

theorem Saved.keep (ok : Saved sig ptr m) {i : Nat} (v : U256) (above : sig.toNat + 32 ≤ i) :
    Saved sig ptr (m.write i v.toBytes) := by
  have := ok.low
  refine ⟨ok.low, ok.allocated, ?_, ?_⟩
  · rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr above)]
    exact ok.length
  rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega)), ok.free]

theorem Saved.keepLeft {k : U256} (ok : Saved sig ptr m) (v : U256)
    (room : ptr.toNat ≤ 2 ^ 255 + 2 ^ 128) (off : k.toNat ≤ 256) :
    Saved sig ptr (m.write (k + ptr).toNat v.toBytes) := by
  apply ok.keep
  rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
  exact ok.allocated.trans (Nat.le_add_left _ _)

theorem Saved.keepRight {k : U256} (ok : Saved sig ptr m) (v : U256)
    (room : ptr.toNat ≤ 2 ^ 255 + 2 ^ 128) (off : k.toNat ≤ 256) :
    Saved sig ptr (m.write (ptr + k).toNat v.toBytes) := by
  apply ok.keep
  rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
  exact ok.allocated.trans (Nat.le_add_right _ _)

theorem Saved.advance (ok : Saved sig ptr m) {next : U256} (le : ptr.toNat ≤ next.toNat) :
    Saved sig next (m.write 64 next.toBytes) := by
  have := ok.low
  refine ⟨ok.low, ok.allocated.trans le, ?_, Memory.wordAt_write_self _ _ _⟩
  rw [Memory.wordAt_write_disjoint _ _ _ _ (.inl (by rw [U256.length_toBytes]; omega))]
  exact ok.length

theorem Saved.of_eq {n : Memory} (ok : Saved sig ptr m) (same : n.ByteEq m) : Saved sig ptr n := by
  refine ⟨ok.low, ok.allocated, ?_, ?_⟩
  · rw [Memory.wordAt_eq_of_agreeOn (same.agreeOn _ _)]
    exact ok.length
  rw [Memory.wordAt_eq_of_agreeOn (same.agreeOn _ _), ok.free]

def Hashed (sig : U256) (rest : List U256) (n : Frame.Run.Node) : Prop :=
  ∃ value top, n.start.state.stack = value :: rest ∧ Saved sig top n.start.state.memory ∧
    top.toNat ≤ 2 ^ 255 + 2 ^ 100

open SolcPush in
private def finishHash : SFunc :=
  (.next (.plain .address) (.next (byte 160) (.next (.plain (.dup 0))
    (.next (.plain (.dup 4)) (.next (.plain .add) (.next (.plain (.swap 1))
    (.next (.plain (.swap 0)) (.next (.plain (.swap 1)) (.next (.plain .mstore)
    (.next (.plain (.dup 1)) (.next (.plain .mload) (.next (.plain (.dup 0))
    (.next (.plain (.dup 4)) (.next (.plain .sub) (.next (.plain (.swap 0))
    (.next (.plain (.swap 1)) (.next (.plain .add) (.next (.plain (.dup 1))
    (.next (.plain .mstore) (.next (byte 192) (.next (.plain (.swap 0))
    (.next (.plain (.swap 2)) (.next (.plain .add) (.next (.plain (.swap 0))
    (.next (.plain .mstore) (.next (.plain (.dup 0)) (.next (.plain .mload)
    (.next (.plain (.swap 1)) (.next (.plain .add) (.next (.plain .keccak256)
    (.next (.plain (.swap 0)) .ret)))))))))))))))))))))))))))))))

private theorem finish (hs : SFunc.RunSpine cert x finishHash (some y))
    (hst : x.start.state.stack = 64 :: ptr :: 32 :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m)
    (room : ptr.toNat ≤ 2 ^ 255 + 2 ^ 95) :
    AtReturn (Hashed sig rest) x (some y) := by
  have : SpineStep (fun n e => AtReturn (Hashed sig rest) n e) :=
    inferInstanceAs (SpineStep (AtReturn (Hashed sig rest)))
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold finishHash at hs
  refine cpsStep_contextWord (by decide) (word := fun cx => cx.recipient.toU256)
    step_address hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro n ended _ stack mem _ node eq
  cases Option.some.inj (ended.symm.trans eq)
  have before := ok.allocated
  have top : (ptr + Bytes.toU256 [192]).toNat = ptr.toNat + 192 := by
    rw [U256.toNat_add, show (Bytes.toU256 [192]).toNat = 192 from rfl, Nat.lowBits_eq_of_lt (by omega)]
  have big : ptr.toNat ≤ 2 ^ 255 + 2 ^ 128 := by omega
  have written := ok.keepRight (k := Bytes.toU256 [160]) x.start.context.recipient.toU256 big (by decide)
  rw [show (64 : U256).toNat = 64 from rfl, written.free] at mem
  refine ⟨_, _, stack, Saved.of_eq (Saved.advance (ptr := ptr) ?_ (by omega)) mem, by omega⟩
  exact written.keep _ before

theorem hash (hs : SFunc.RunSpine cert x t_4d54_c77 (some y))
    (hst : x.start.state.stack = u :: v :: w :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m)
    (room : ptr.toNat ≤ 2 ^ 255 + 2 ^ 95) :
    AtReturn (Hashed sig rest) x (some y) := by
  have : SpineStep (fun n e => AtReturn (Hashed sig rest) n e) :=
    inferInstanceAs (SpineStep (AtReturn (Hashed sig rest)))
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_4d54_c77 at hs
  step_spine_all
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, ok.free] at hst hm
  have big : ptr.toNat ≤ 2 ^ 255 + 2 ^ 128 := by omega
  refine finish hs hst hm ?_ room
  iterate 2 refine Saved.keepRight ?_ _ big (by decide)
  iterate 2 refine Saved.keepLeft ?_ _ big (by decide)
  exact ok

end Blanc.V4.Usdc.Authorization.Permit22
