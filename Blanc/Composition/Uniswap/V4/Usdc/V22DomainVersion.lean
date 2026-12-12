import Blanc.Composition.Uniswap.V4.Usdc.V22DomainHash

/-! # The two domain continuations after loading the name -/

namespace Blanc.V4.Usdc.Authorization.Permit22

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F x y : Frame.Run.Node} {m : Memory} {fork : Fork}
  {sig ptr ret u v w a b d : U256} {rest : List U256}

open Blanc.Lift.UniswapV4.PositionManager.PermitWalk (step_chainid)

private theorem chain {g : SFunc} (got : cert.prog[76]? = some g)
    (hs : SFunc.RunSpine cert x g (some y))
    (hst : x.start.state.stack = ret :: rest) (hm : x.start.state.memory.ByteEq m) :
    AtReturn (fun n => (∃ value, n.start.state.stack = value :: rest) ∧
      n.start.state.memory.ByteEq m) x (some y) := by
  cases Option.some.inj (got.symm.trans (show cert.prog[76]? = some t_4d50_c76 from rfl))
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_4d50_c76 at hs
  step_spine_all
  refine cpsStep_contextWord (by decide) (word := fun cx => cx.block.chainId.toU256)
    step_chainid hs hc hst hm hw ?_
  intro n hs hc hst hm hw
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro n ended _ stack mem _ node eq
  cases Option.some.inj (ended.symm.trans eq)
  exact ⟨⟨_, stack⟩, mem⟩

theorem clean {extra : U256} (hs : SFunc.RunSpine cert x t_1d49_c6 (some y))
    (ready : Hashed sig (extra :: ret :: rest) x) :
    AtReturn (Hashed sig rest) x (some y) := by
  obtain ⟨value, top, hst, kept, bound⟩ := ready
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_1d49_c6 at hs
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro n ended _ stack mem _ node eq
  cases Option.some.inj (ended.symm.trans eq)
  exact ⟨value, top, stack, kept.of_eq mem, bound⟩

open SolcPush in
def version (tail : SFunc) : SFunc :=
  (.dest (.next (.plain .pop) (.next (.plain .pop) (.next (.plain .pop)
    (.next (.plain .pop) (.next (.plain .pop) (.next (byte 64) (.next (.plain .mload)
    (.next (.plain (.dup 0)) (.next (byte 64) (.next (.plain .add) (.next (byte 64)
    (.next (.plain .mstore) (.next (.plain (.dup 0)) (.next (byte 1)
    (.next (.plain (.dup 1)) (.next (.plain .mstore) (.next (byte 32) (.next (.plain .add)
    (.next (.push (0x32 :: List.replicate 31 0) (by decide)) (.next (.plain (.dup 1)) (.next (.plain .mstore)
    (.next (.plain .pop) (.next (tag (0x43,0x66)) (.next (tag (0x4d,0x50)) (.callNext 76 tail))))))))))))))))))))))))))

private theorem versioned {tail : SFunc} {Q : Frame.Run.Node → Prop} {name : U256}
    (hs : SFunc.RunSpine cert x (version tail) (some y))
    (hst : x.start.state.stack = a :: b :: d :: u :: v :: name :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m)
    (room : ptr.toNat ≤ 2 ^ 255 + 2 ^ 90)
    (k : ∀ z id top, SFunc.RunSpine cert z tail (some y) →
      z.start.state.stack = id :: ptr :: name :: ret :: rest →
      Saved sig top z.start.state.memory → top.toNat ≤ 2 ^ 255 + 2 ^ 95 →
      LocatedReturn F Q z (some y)) :
    LocatedReturn F Q x (some y) := by
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold version at hs
  step_spine_all
  rw [show (Bytes.toU256 [64]).toNat = 64 from rfl, ok.free] at hst hm
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro g inner z got run _ stack mem _ _ cont _
  obtain ⟨⟨id, words⟩, bytes⟩ := chain got run stack mem z rfl
  have top : (Bytes.toU256 [64] + ptr).toNat = 64 + ptr.toNat := by
    rw [U256.toNat_add, show (Bytes.toU256 [64]).toNat = 64 from rfl, Nat.lowBits_eq_of_lt (by omega)]
  have data : (Bytes.toU256 [32] + ptr).toNat = 32 + ptr.toNat := by
    rw [U256.toNat_add, show (Bytes.toU256 [32]).toNat = 32 from rfl, Nat.lowBits_eq_of_lt (by omega)]
  have before := ok.allocated
  refine k z id (Bytes.toU256 [64] + ptr) cont words (Saved.of_eq ?_ bytes) (by omega)
  exact (((ok.advance (by omega)).keep _ before).keep _ (by omega))

theorem versionCall {name extra dest : U256}
    (hs : SFunc.RunSpine cert x t_4323_c6 (some y))
    (hst : x.start.state.stack = a :: b :: d :: u :: v :: name :: dest :: extra :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m)
    (room : ptr.toNat ≤ 2 ^ 255 + 2 ^ 90) :
    LocatedReturn F (Hashed sig rest) x (some y) := by
  refine versioned (tail := t_4366_c6) hs hst hm ok room ?_
  intro z id top hs hst saved bound
  have hc : z.start.context = z.start.context := rfl
  have hm : z.start.state.memory.ByteEq z.start.state.memory := fun _ => rfl
  have hw : z.start.state.world = z.start.state.world := rfl
  unfold t_4366_c6 at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro g inner n got run _ stack mem _ _ cont _
  cases Option.some.inj (got.symm.trans (show cert.prog[77]? = some t_4d54_c77 from rfl))
  exact fun _ => clean cont (hash run stack mem saved bound n rfl)

theorem versionJump {name : U256}
    (hs : SFunc.RunSpine cert x t_4323_c106 (some y))
    (hst : x.start.state.stack = a :: b :: d :: u :: v :: name :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (ok : Saved sig ptr m)
    (room : ptr.toNat ≤ 2 ^ 255 + 2 ^ 90) :
    LocatedReturn F (Hashed sig rest) x (some y) := by
  refine versioned (tail := t_4366_c106) hs hst hm ok room ?_
  intro z id top hs hst saved bound
  have hc : z.start.context = z.start.context := rfl
  have hm : z.start.state.memory.ByteEq z.start.state.memory := fun _ => rfl
  have hw : z.start.state.world = z.start.state.world := rfl
  unfold t_4366_c106 at hs
  step_spine_all
  refine cpsStep_jump (show cert.prog[77]? = some t_4d54_c77 from rfl) hs hc hst hm hw ?_
  intro nx run _ stack mem _ _
  exact hash run stack mem saved bound

end Blanc.V4.Usdc.Authorization.Permit22
