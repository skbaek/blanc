import Blanc.Lift.SpineReturn
import Blanc.Lift.StoreKeys
import Blanc.Lift.SpineAll
import Blanc.Lift.WordStore

/-! # Returning helpers with observed mapping keys

Keep the root spine in scope while following a returning helper. In particular,
a hash read during that helper belongs to the root's actual preimages. -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- Writing the mapping key last leaves the base word at offset 32 intact. -/
theorem readMappingKeyLast (mem : Memory) (key base : U256) :
    (((mem.write 32 base.toBytes).write 0 key.toBytes).read 0 64).1 = key.toBytes ++ base.toBytes := by
  rw [show (64 : Nat) = 32 + 32 from rfl, Memory.read_append, Memory.read_wordAt_bytes,
    Memory.read_wordAt_bytes, Memory.wordAt_write_self,
    Memory.wordAt_write_disjoint _ _ _ _ (.inl (Nat.le_refl 32)), Memory.wordAt_write_self]

/- Leave the next hash for a step which records its preimage. -/
open Lean in
macro "step_to_hash" : tactic => do
  let hs := mkIdent `hs
  let hc := mkIdent `hc
  let hst := mkIdent `hst
  let hm := mkIdent `hm
  let hw := mkIdent `hw
  `(tactic| repeat
    fail_if_success have := cpsStep_keccak256 (R := AtReturn (fun _ => True)) $hs $hc $hst $hm $hw
    step_spine)

def LocatedReturn (F : Frame.Run.Node) (Q : Frame.Run.Node → Prop)
    (x : Frame.Run.Node) (endN : Option Frame.Run.Node) : Prop :=
  (⟨some F⟩ : SpineOrigin).At x → AtReturn Q x endN

/-- A successful persistent write on a particular frame spine, retaining
the actual transition even when both worlds read the same value. -/
structure StoreSite (F : Frame.Run.Node) (index value : Nat) (before after : World)
    (x : Frame.Run.Node) : Prop where
  mem : x ∈ Frame.Run.spine F.run
  store : IsSStoreNode x
  key : (SStoreKey x).toNat = index
  val : (SStoreVal x).toNat = value
  pre : x.start.state.world = before
  post : ∃ y : Frame.Run.Node, x.parentNext = some y ∧ y.start.state.world = after

namespace LocatedReturn

variable {F x mid : Frame.Run.Node} {Q : Frame.Run.Node → Prop} {c : Cert} {f : SFunc}
  {ctx : CallContext} {rest : List U256} {mem : Memory} {w : World}

instance : SpineStep (LocatedReturn F Q) where
  step _ _ _ next k loc := k (loc.next next)

/-- The callee inherits the caller's memory at the entry jump. -/
theorem callMemory {i : Nat} {tag : U256}
    (hs : SFunc.RunSpine c x (.callNext i f) (some mid))
    (hc : x.start.context = ctx) (hst : x.start.state.stack = tag :: rest)
    (hm : x.start.state.memory.ByteEq mem) (hw : x.start.state.world = w)
    (k : ∀ g inner y, c.prog[i]? = some g → SFunc.RunSpine c inner g (some y) →
      inner.start.context = ctx → inner.start.state.stack = rest →
      inner.start.state.memory.ByteEq mem → inner.start.state.world = w →
      (⟨some F⟩ : SpineOrigin).At inner → SFunc.RunSpine c y f (some mid) →
      y.start.context = ctx → LocatedReturn F Q y (some mid)) :
    LocatedReturn F Q x (some mid) := by
  intro loc z eq
  cases hs with
  | callRet _ _ got _ hn pb subrun _ cont =>
    have stack := pb.stack_eq
    rw [hst, List.singleton_append] at stack
    have context := (parentNext_context hn).1.trans hc
    exact k _ _ _ got subrun context (List.cons.inj stack).2.symm
      (by rw [pb.memory_eq]; exact hm) (pb.world_eq.trans hw)
      (loc.next hn) cont (subrun.end_context.1.trans context) (subrun.returnAt (loc.next hn)) z eq

theorem call {i : Nat} {tag : U256}
    (hs : SFunc.RunSpine c x (.callNext i f) (some mid))
    (hc : x.start.context = ctx) (hst : x.start.state.stack = tag :: rest)
    (hw : x.start.state.world = w)
    (k : ∀ g inner y, c.prog[i]? = some g → SFunc.RunSpine c inner g (some y) →
      inner.start.context = ctx → inner.start.state.stack = rest → inner.start.state.world = w →
      (⟨some F⟩ : SpineOrigin).At inner → SFunc.RunSpine c y f (some mid) →
      y.start.context = ctx → LocatedReturn F Q y (some mid)) :
    LocatedReturn F Q x (some mid) := by
  exact callMemory hs hc hst (mem := x.start.state.memory) (fun _ => rfl) hw
    (fun g inner y got run ctx stack _ => k g inner y got run ctx stack)

theorem storeAt {key value : U256} {index : Nat}
    (hs : SFunc.RunSpine c x (.next (.plain .sstore) f) (some mid))
    (hc : x.start.context = ctx) (hst : x.start.state.stack = key :: value :: rest)
    (hm : x.start.state.memory.ByteEq mem) (hw : x.start.state.world = w)
    (slot : key.toNat = index)
    (k : ∀ y post, SFunc.RunSpine c y f (some mid) → y.start.context = ctx →
      y.start.state.stack = rest → y.start.state.memory.ByteEq mem → y.start.state.world = post →
      WordStore ctx.recipient index value.toNat w post →
      StoreSite F index value.toNat w post x → LocatedReturn F Q y (some mid)) :
    LocatedReturn F Q x (some mid) := by
  intro loc z eq
  cases hs with
  | next op run next step tail =>
    obtain ⟨stack, memEq, _, _, _, _, _⟩ := step_sstore_world hst run
    have written := WordStore.of_sstore (congrArg CallContext.recipient hc) slot hst run
    refine k _ _ tail ((parentNext_context next).1.trans hc) stack (memEq ▸ hm) rfl
      (hw ▸ written) ?_ (loc.next next) z eq
    refine ⟨(loc F rfl).subset (spine_self_mem x), (isSStore_of_runSpine_sstore op run next step).1,
      ?_, ?_, hw, _, next, rfl⟩
    · rw [SStoreKey, hst]
      exact slot
    · rw [SStoreVal, hst]
      rfl

theorem store {key value : U256} {index : Nat}
    (hs : SFunc.RunSpine c x (.next (.plain .sstore) f) (some mid))
    (hc : x.start.context = ctx) (hst : x.start.state.stack = key :: value :: rest)
    (hm : x.start.state.memory.ByteEq mem) (hw : x.start.state.world = w)
    (slot : key.toNat = index)
    (k : ∀ y post, SFunc.RunSpine c y f (some mid) → y.start.context = ctx →
      y.start.state.stack = rest → y.start.state.memory.ByteEq mem → y.start.state.world = post →
      WordStore ctx.recipient index value.toNat w post → LocatedReturn F Q y (some mid)) :
    LocatedReturn F Q x (some mid) := by
  exact storeAt hs hc hst hm hw slot fun y post tail ctxEq stack me world written _ =>
    k y post tail ctxEq stack me world written

theorem logTopics {off sz : U256} {n : Fin 5} {topics : List U256}
    (hs : SFunc.RunSpine c x (.next (.plain (.log n)) f) (some mid))
    (hc : x.start.context = ctx) (hst : x.start.state.stack = off :: sz :: topics ++ rest)
    (count : topics.length = n.val)
    (hm : x.start.state.memory.ByteEq mem) (hw : x.start.state.world = w)
    (k : ∀ y, SFunc.RunSpine c y f (some mid) → y.start.context = ctx →
      y.start.state.stack = rest → y.start.state.memory.ByteEq mem → y.start.state.world = w →
      LocatedReturn F Q y (some mid)) : LocatedReturn F Q x (some mid) := by
  intro loc z eq
  cases hs with
  | next _ run next _ tail =>
    obtain ⟨stack, me, world⟩ := step_log hst count run
    exact k _ tail ((parentNext_context next).1.trans hc) stack
      (fun j => (me j).trans (hm j)) (world.trans hw) (loc.next next) z eq

theorem logThree {off sz a b d : U256}
    (hs : SFunc.RunSpine c x (.next (.plain (.log 3)) f) (some mid))
    (hc : x.start.context = ctx) (hst : x.start.state.stack = off :: sz :: a :: b :: d :: rest)
    (hm : x.start.state.memory.ByteEq mem) (hw : x.start.state.world = w)
    (k : ∀ y, SFunc.RunSpine c y f (some mid) → y.start.context = ctx →
      y.start.state.stack = rest → y.start.state.memory.ByteEq mem → y.start.state.world = w →
      LocatedReturn F Q y (some mid)) : LocatedReturn F Q x (some mid) :=
  logTopics (topics := [a, b, d]) hs hc hst rfl hm hw k

theorem hashPair {pre : Bytes}
    (hs : SFunc.RunSpine c x (.next (.plain .keccak256) f) (some mid))
    (hc : x.start.context = ctx) (hst : x.start.state.stack = 0 :: 64 :: rest)
    (hm : x.start.state.memory.ByteEq mem) (hw : x.start.state.world = w)
    (input : (mem.read 0 64).1 = pre)
    (k : ∀ y, SFunc.RunSpine c y f (some mid) → y.start.context = ctx →
      y.start.state.stack = pre.keccak :: rest → y.start.state.memory.ByteEq mem →
      y.start.state.world = w → pre ∈ (Frame.Run.spine F.run).flatMap Keys.nodePre →
      LocatedReturn F Q y (some mid)) : LocatedReturn F Q x (some mid) := by
  intro loc
  have seen : pre ∈ (Frame.Run.spine F.run).flatMap Keys.nodePre := by
    refine List.mem_flatMap.mpr ⟨x, (loc F rfl).subset (spine_self_mem x), ?_⟩
    rw [Keys.nodePre_of_getOp hs.toPrefix.headOp_eq]
    unfold Keys.opPre
    rw [hst]
    exact List.mem_singleton.mpr ((Memory.read_eq_of_agreeOn (hm.agreeOn 0 64)).trans input).symm
  refine cpsStep_keccak256 (R := LocatedReturn F Q) hs hc hst hm hw ?_ loc
  intro y tail ctxEq stack me world
  change _ = (mem.read 0 64).1.keccak :: rest at stack
  rw [input] at stack
  exact k y tail ctxEq stack me world seen

end LocatedReturn
end Blanc.Lift
