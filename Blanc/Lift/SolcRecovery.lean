import Blanc.Lift.SolcPush
import Blanc.Lift.SpineCall
import Blanc.Lift.SpineStep
import Blanc.Lift.WordBits

/-! # Solidity recovery buffer

Reserve and clear one output word, then write the four input words
above it. The free pointer at byte 64 remains at the input base. -/

namespace Blanc.Lift.SolcRecovery

open Jaune Blanc.Chain SolcPush

def inputs (f : SFunc) : SFunc :=
  (.next (byte 32) (.next (.plain (.dup 1)) (.next (.plain .sub) (.next (.plain (.swap 0))
    (.next (.plain (.dup 0)) (.next (.plain (.dup 4)) (.next (.plain .sub)
    (.next (.plain (.swap 0)) (.next (.plain (.dup 5)) (.next (.plain .gas) f))))))))))

def payload (f : SFunc) : SFunc :=
  (.next (.plain (.dup 0)) (.next (.plain (.dup 5)) (.next (.plain (.dup 1))
    (.next (.plain .mstore) (.next (byte 32) (.next (.plain .add) (.next (.plain (.dup 4))
    (.next (byte 255) (.next (.plain .and) (.next (.plain (.dup 1)) (.next (.plain .mstore)
    (.next (byte 32) (.next (.plain .add) (.next (.plain (.dup 3)) (.next (.plain (.dup 1))
    (.next (.plain .mstore) (.next (byte 32) (.next (.plain .add) (.next (.plain (.dup 2))
    (.next (.plain (.dup 1)) (.next (.plain .mstore) (.next (byte 32) (.next (.plain .add)
    (.next (.plain (.swap 4)) (.next (.plain .pop) (.next (.plain .pop)
    (.next (.plain .pop) (.next (.plain .pop) (.next (.plain .pop) (.next (byte 32)
    (.next (byte 64) (.next (.plain .mload) (inputs f)))))))))))))))))))))))))))))))))

def prepare (f : SFunc) : SFunc :=
  (.dest (.next (byte 0) (.next (byte 1) (.next (.plain (.dup 6)) (.next (.plain (.dup 6))
    (.next (.plain (.dup 6)) (.next (.plain (.dup 6)) (.next (byte 64)
    (.next (.plain .mload) (.next (byte 0) (.next (.plain (.dup 1)) (.next (.plain .mstore)
    (.next (byte 32) (.next (.plain .add) (.next (byte 64) (.next (.plain .mstore)
    (.next (byte 64) (.next (.plain .mload) (payload f)))))))))))))))))))

def Room (p : U256) : Prop := 96 ≤ p.toNat ∧ p.toNat + 128 < 2 ^ 256

private theorem offsets {p : U256} (room : Room p) :
    (32 + p).toNat = 32 + p.toNat ∧
    (32 + (32 + p)).toNat = 64 + p.toNat ∧
    (32 + (32 + (32 + p))).toNat = 96 + p.toNat ∧
    (32 + (32 + (32 + (32 + p)))).toNat = 128 + p.toNat := by
  obtain ⟨_, fits⟩ := room
  have inc (x : U256) (h : x.toNat + 32 < 2 ^ 256) : (32 + x).toNat = 32 + x.toNat := by
    rw [U256.toNat_add, show (32 : U256).toNat = 32 from rfl, Nat.lowBits_eq_of_lt (by omega)]
  have a := inc p (by omega)
  have b := inc (32 + p) (by omega)
  have c := inc (32 + (32 + p)) (by omega)
  have d := inc (32 + (32 + (32 + p))) (by omega)
  exact ⟨a, by omega, by omega, by omega⟩

private theorem buffer (m : Memory) (p a b c d : U256) (room : Room p) :
    let out := (m.write p.toNat (0 : U256).toBytes).write 64 (32 + p).toBytes
    let args := (((out.write (32 + p).toNat a.toBytes).write (32 + (32 + p)).toNat b.toBytes).write
      (32 + (32 + (32 + p))).toNat c.toBytes).write (32 + (32 + (32 + (32 + p)))).toNat d.toBytes
    args.wordAt 64 = 32 + p ∧ args.wordAt p.toNat = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := offsets room
  have left := room.1
  dsimp only
  rw [h1, h2, h3, h4]
  constructor
  · iterate 4 rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega))]
    exact Memory.wordAt_write_self _ _ _
  · iterate 4 rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by omega))]
    rw [Memory.wordAt_write_disjoint _ _ _ _ (.inl (by rw [U256.length_toBytes]; omega))]
    exact Memory.wordAt_write_self _ _ _

private theorem arrange {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoglessStep R]
    {c : Cert} {x : Frame.Run.Node} {e : Option Frame.Run.Node} {f : SFunc}
    {ctx : CallContext} {m : Memory} {p last : U256} {rest : List U256}
    (hs : SFunc.RunSpine c x (inputs f) e) (hc : x.start.context = ctx)
    (hst : x.start.state.stack = (32 + p) :: 32 :: last :: 1 :: rest)
    (hm : x.start.state.memory.ByteEq m) (room : Room p)
    (buf : m.wordAt 64 = 32 + p ∧ m.wordAt p.toNat = 0)
    (k : ∀ y gas size, SFunc.RunSpine c y f e → y.start.context = ctx →
      y.start.state.stack = gas :: 1 :: (32 + p) :: size :: p :: 32 :: last :: 1 :: rest →
      y.start.state.memory.wordAt 64 = 32 + p →
      y.start.state.memory.wordAt p.toNat = 0 → R y e) : R x e := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold inputs at hs
  step_spine_all
  have back : 32 + p - 32 = p := by
    have eq := (offsets room).1
    apply U256.toNat_inj
    rw [U256.toNat_sub_eq_of_le _ _ (U256.le_iff_toNat_le_toNat.mpr (by rw [eq]; exact Nat.le_add_right _ _)),
      eq, show (32 : U256).toNat = 32 from rfl, Nat.add_sub_cancel_left]
  cases hs with
  | next hop run next _ sub =>
    obtain ⟨stack, memory, _⟩ := step_gas run
    rw [hst] at stack
    refine LoglessStep.step hop rfl (by intro h; cases h) (by intro _ h; cases h) next ?_
    rename_i y _ _
    refine k _ y.start.state.gasLeft.toU256 (last - (32 + p)) sub ((parentNext_context next).1.trans hc) ?_ ?_ ?_
    · rw [stack]
      rw [show Bytes.toU256 [32] = 32 from rfl, back]
      rfl
    · rw [memory]
      exact (Memory.wordAt_eq_of_agreeOn (hm.agreeOn _ _)).trans buf.1
    · rw [memory]
      exact (Memory.wordAt_eq_of_agreeOn (hm.agreeOn _ _)).trans buf.2

private theorem buildInput {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoglessStep R]
    {c : Cert} {x : Frame.Run.Node} {e : Option Frame.Run.Node} {f : SFunc}
    {ctx : CallContext} {m : Memory} {p z a b u d : U256} {rest : List U256}
    (hs : SFunc.RunSpine c x (payload f) e) (hc : x.start.context = ctx)
    (hst : x.start.state.stack = (32 + p) :: a :: b :: u :: d :: 1 :: 0 :: z :: a :: b :: u :: d :: rest)
    (hm : x.start.state.memory.ByteEq
      ((m.write p.toNat (0 : U256).toBytes).write 64 (32 + p).toBytes)) (room : Room p)
    (k : ∀ y gas size last, SFunc.RunSpine c y f e → y.start.context = ctx →
      y.start.state.stack = gas :: 1 :: (32 + p) :: size :: p :: 32 ::
        last :: 1 :: 0 :: z :: a :: b :: u :: d :: rest →
      y.start.state.memory.wordAt 64 = 32 + p →
      y.start.state.memory.wordAt p.toNat = 0 → R y e) : R x e := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold payload at hs
  iterate 32 step_spine
  have buf := buffer m p d (255 &&& u) b a room
  refine arrange (p := p) (last := 32 + (32 + (32 + (32 + (32 + p))))) (rest := 0 :: z :: a :: b :: u :: d :: rest)
    hs hc ?_ hm room buf (fun y gas size => k y gas size _)
  rw [hst]
  exact congrArg (fun x => x :: 32 :: (32 + (32 + (32 + (32 + (32 + p))))) :: 1 :: 0 :: z :: a :: b :: u :: d :: rest) buf.1

theorem ready {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [LoglessStep R]
    {c : Cert} {x : Frame.Run.Node} {e : Option Frame.Run.Node} {f : SFunc}
    {ctx : CallContext} {m : Memory} {z a b u d : U256} {rest : List U256}
    (hs : SFunc.RunSpine c x (prepare f) e) (hc : x.start.context = ctx)
    (hst : x.start.state.stack = z :: a :: b :: u :: d :: rest)
    (hm : x.start.state.memory.ByteEq m) (room : Room (m.wordAt 64))
    (k : ∀ y gas size last, SFunc.RunSpine c y f e → y.start.context = ctx →
      y.start.state.stack = gas :: 1 :: (32 + m.wordAt 64) :: size :: m.wordAt 64 :: 32 ::
        last :: 1 :: 0 :: z :: a :: b :: u :: d :: rest →
      y.start.state.memory.wordAt 64 = 32 + m.wordAt 64 →
      y.start.state.memory.wordAt (m.wordAt 64).toNat = 0 → R y e) : R x e := by
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold prepare at hs
  iterate 18 step_spine
  rw [Memory.wordAt_write_self] at hst
  exact buildInput (m := m) (p := m.wordAt 64) hs hc hst hm room k

/-- The free pointer survives the copy of the reply into the reserved word. -/
theorem returnBase {x y : Frame.Run.Node} {p gas size : U256} {rest : List U256}
    (op : x.start.getOp = some (.next (.message .staticcall))) (next : x.parentNext = some y)
    (legacy : x.start.context.block.rules.stateGas = none)
    (args : x.start.state.stack = gas :: 1 :: (32 + p) :: size :: p :: 32 :: rest)
    (room : Room p) (base : x.start.state.memory.wordAt 64 = 32 + p)
    (ok : y.start.state.stack = 1 :: rest) : y.start.state.memory.wordAt 64 = 32 + p := by
  rcases staticCallNode_effects op next legacy args with
    ⟨fail, _⟩ | ⟨_, _, _, _, _, _, _, _, _, mem, _⟩
  · exact absurd (List.cons.inj (fail.symm.trans ok)).1 (by decide)
  rw [mem, Memory.wordAt_write_disjoint _ _ _ _ (.inr room.1)]
  refine Eq.trans (Memory.wordAt_eq_of_agreeOn ?_) base
  intro _ _ _
  exact Memory.byteAt_extends _ _ _

end Blanc.Lift.SolcRecovery
