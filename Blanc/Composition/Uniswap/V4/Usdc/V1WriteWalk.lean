import Blanc.Lift.PrefixExponent
import Blanc.Chain.MappingWords
import Blanc.Lift.StorePrefix
import Blanc.Composition.Uniswap.V4.Usdc.StoreKinds
import Blanc.Lift.Usdc.ImplV1.TransferArithmetic
import Blanc.Lift.WordBits
import Blanc.Lift.WordStore

/-! # Shared prefix walk for USDC V1 writing handlers

On every prefix exit classify the actual stores. On a return to the caller carry the
world effect separately. For nested mappings, both hashes are taken from the run.
-/

namespace Blanc.V4.Usdc.V1Walk

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.Usdc.ImplV1 Blanc.V4.Headline

def noEntries : List Bool := List.replicate cert.prog.length false

theorem noEntries_checked : entriesNoSStore cert.prog noEntries = true := by
  decide +kernel

/-- Storage obligations are unconditional, while the handler's effect is required at a return. -/
def Returns (F : Frame.Run.Node) (Q : Frame.Run.Node → Prop)
    (nd : Frame.Run.Node) (endN : Option Frame.Run.Node) : Prop :=
  (⟨some F⟩ : SpineOrigin).At nd → StoresToReturn (UsdcStoreKind F) nd endN ∧
    ∀ mid, endN = some mid → Q mid

instance {F : Frame.Run.Node} {Q : Frame.Run.Node → Prop} :
    SpineStep (Returns F Q) where
  step hop quiet free next k loc := by
    obtain ⟨stores, effect⟩ := k (loc.next next)
    exact ⟨SpineStep.step hop quiet free next stores, effect⟩

instance {F : Frame.Run.Node} {Q : Frame.Run.Node → Prop} :
    SpineCut (Returns F Q) where
  cut hop quiet free last _ := ⟨SpineCut.cut hop quiet free last, fun _ eq => by cases eq⟩

theorem reverted {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {Q : Frame.Run.Node → Prop} (hs : SFunc.RunPrefix cert nd (.last .revert) endN) :
    Returns F Q nd endN := by
  intro _
  refine ⟨StoresToReturn.quiet noEntries_checked hs rfl, ?_⟩
  intro mid eq
  subst endN
  cases hs

theorem storeAt {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {Q : Frame.Run.Node → Prop} {f : SFunc} {ctx : CallContext} {index : Nat}
    {key value : U256} {rest : List U256} {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd (.next (.plain .sstore) f) endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (slot : key.toNat = index)
    (classified : UsdcStoreKind F nd)
    (hst : nd.start.state.stack = key :: value :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (k : ∀ nx, SFunc.RunPrefix cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      WordStore usdc index value.toNat w nx.start.state.world → Returns F Q nx endN) :
    Returns F Q nd endN := by
  intro loc
  cases hs with
  | cut _ last => exact ⟨StoresToReturn.last last (fun _ => classified), fun _ eq => by cases eq⟩
  | next _ run next _ tail =>
    obtain ⟨stack, memEq, _, _, _, _, _⟩ := step_sstore_world hst run
    have store := WordStore.of_sstore ((congrArg CallContext.recipient hc).trans asUsdc) slot hst run
    obtain ⟨stores, effect⟩ := k _ tail ((parentNext_context next).1.trans hc) stack (memEq ▸ hm)
      (hw ▸ store) (loc.next next)
    exact ⟨StoresToReturn.next next (fun _ => classified) stores, effect⟩

theorem storeSupply {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {Q : Frame.Run.Node → Prop} {f : SFunc} {ctx : CallContext}
    {key value : U256} {rest : List U256} {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd (.next (.plain .sstore) f) endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (slot : key.toNat = 11)
    (hst : nd.start.state.stack = key :: value :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (k : ∀ nx, SFunc.RunPrefix cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      WordStore usdc 11 value.toNat w nx.start.state.world → Returns F Q nx endN) :
    Returns F Q nd endN := by
  have keyEq : (SStoreKey nd).toNat = 11 := by
    simpa only [SStoreKey, hst, List.headD_cons] using slot
  have classified : UsdcStoreKind F nd := by
    refine .plain (by rw [keyEq]; decide) (fun eq => by omega) ?_
    rw [keyEq]
    exact fun h => ((show 11 ∉ usdcStringSlots by decide) h).elim
  exact storeAt hs hc asUsdc slot classified hst hm hw k

theorem storeMapping {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {Q : Frame.Run.Node → Prop} {f : SFunc} {ctx : CallContext} {pre : Bytes}
    {key value : U256} {rest : List U256} {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd (.next (.plain .sstore) f) endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (size : pre.length = 64) (slot : key.toNat = hashSlot pre 0)
    (seen : (pre, 0) ∈ usdcFrameRefs F)
    (hst : nd.start.state.stack = key :: value :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (k : ∀ nx, SFunc.RunPrefix cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      WordStore usdc (hashSlot pre 0) value.toNat w nx.start.state.world → Returns F Q nx endN) :
    Returns F Q nd endN := by
  have classified : UsdcStoreKind F nd := by
    refine .mapping pre size seen ?_
    simpa only [SStoreKey, hst, List.headD_cons] using slot
  exact storeAt hs hc asUsdc slot classified hst hm hw k

theorem logTopics {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {Q : Frame.Run.Node → Prop} {f : SFunc} {ctx : CallContext}
    {n : Fin 5} {off sz : U256} {topics : List U256} {rest : List U256} {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd (.next (.plain (.log n)) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = off :: sz :: topics ++ rest)
    (count : topics.length = n.val)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (k : ∀ nx, SFunc.RunPrefix cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w → Returns F Q nx endN) : Returns F Q nd endN := by
  cases hs with
  | cut hop last => exact SpineCut.cut hop rfl (by intro h; cases h) last
  | next hop run next _ tail =>
    refine SpineStep.step hop rfl (by intro h; cases h) next ?_
    obtain ⟨hs', hm', hw'⟩ := step_log hst count run
    exact k _ tail ((parentNext_context next).1.trans hc) hs'
      (fun j => (hm' j).trans (hm j)) (hw'.trans hw)

theorem logThree {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {Q : Frame.Run.Node → Prop} {f : SFunc} {ctx : CallContext}
    {off sz t0 t1 t2 : U256} {rest : List U256} {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd (.next (.plain (.log 3)) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = off :: sz :: t0 :: t1 :: t2 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (k : ∀ nx, SFunc.RunPrefix cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w → Returns F Q nx endN) : Returns F Q nd endN :=
  logTopics (topics := [t0, t1, t2]) hs hc hst rfl hm hw k

theorem exponent {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {Q : Frame.Run.Node → Prop} {f : SFunc} {ctx : CallContext}
    {x y : U256} {rest : List U256} {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd (.next (.plain .exp) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = x :: y :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (k : ∀ nx, SFunc.RunPrefix cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = U256.exp x y :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w → Returns F Q nx endN) :
    Returns F Q nd endN :=
  cpsPre_exp hs hc hst hm hw k

/- Follow a V1 require, including the packed-byte exponent when present.
The fall-through reverts and the taken branch continues the same store walk. -/
open Lean in
macro "v1_require " block:ident " else " failure:ident : tactic => do
  let hs := mkIdent `hs
  let hc := mkIdent `hc
  let hst := mkIdent `hst
  let hm := mkIdent `hm
  let hw := mkIdent `hw
  let nx := mkIdent `nx
  `(tactic| (
    unfold $block:ident at $hs:ident
    step_spine_all
    try
      refine exponent $hs $hc $hst $hm $hw ?_
      intro $nx $hs $hc $hst $hm $hw
      step_spine_all
    refine cpsPre_branch $hs $hc $hst $hm $hw ?_ ?_
    · intro $nx _ $hs $hc $hst $hm $hw
      unfold $failure:ident at $hs:ident
      step_spine_all
      exact reverted $hs
    intro $nx _ $hs $hc $hst $hm $hw))

theorem hashPairSeen {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {f : SFunc} {ctx : CallContext} {pre : Bytes}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunPrefix cert nd (.next (.plain .keccak256) f) endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = 0 :: 64 :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (input : (mem.read 0 64).1 = pre)
    (loc : (⟨some F⟩ : SpineOrigin).At nd) : (pre, 0) ∈ usdcFrameRefs F := by
  have hop : nd.start.getOp = some (.next (.plain .keccak256)) := hs.headOp_eq
  have inSpine := (loc F rfl).subset (spine_self_mem nd)
  have stepSeen := mem_everywhere (spine_step_mem_did F.run nd inSpine)
  have asHere : RunsAs usdc nd.start.context = true := by
    rw [hc]
    exact beq_iff_eq.mpr asUsdc
  have readEq := (Memory.read_eq_of_agreeOn (hm.agreeOn 0 64)).trans input
  have hashed : pre ∈ hashedBy usdc (did F.run) := by
    refine List.mem_filterMap.mpr ⟨.step nd.start, stepSeen, ?_⟩
    change (if RunsAs usdc nd.start.context = true then hashInput? nd.start else none) = _
    rw [ite_eq_left asHere]
    unfold hashInput?
    change (match nd.start.getOp, nd.start.state.stack with
      | some (.next (.plain .keccak256)), i :: sz :: _ =>
        some (nd.start.state.memory.read i.toNat sz.toNat).1
      | _, _ => none) = _
    rw [show nd.start.getOp = some (.next (.plain .keccak256)) from hop, hst]
    exact congrArg some readEq
  unfold usdcFrameRefs
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem (f := (·, 0)) hashed))

theorem hashPair {F nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {Q : Frame.Run.Node → Prop} {f : SFunc} {ctx : CallContext} {pre : Bytes}
    {rest : List U256} {mem : Memory} {w : World}
    (hs : SFunc.RunPrefix cert nd (.next (.plain .keccak256) f) endN)
    (hc : nd.start.context = ctx) (asUsdc : ctx.recipient = usdc)
    (hst : nd.start.state.stack = 0 :: 64 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = w)
    (input : (mem.read 0 64).1 = pre)
    (k : ∀ nx, SFunc.RunPrefix cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = pre.keccak :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = w → (pre, 0) ∈ usdcFrameRefs F →
      Returns F Q nx endN) : Returns F Q nd endN := by
  intro loc
  have refs := hashPairSeen hs hc asUsdc hst hm input loc
  cases hs with
  | cut hop last =>
    exact ⟨SpineCut.cut hop rfl (by intro h; cases h) last, fun _ eq => by cases eq⟩
  | next hop run next _ tail =>
    have readEq := (Memory.read_eq_of_agreeOn (hm.agreeOn 0 64)).trans input
    obtain ⟨hs', hm', hw'⟩ := step_keccak256 hst run
    change _ = (nd.start.state.memory.read 0 64).1.keccak :: rest at hs'
    rw [readEq] at hs'
    obtain ⟨stores, effect⟩ := k _ tail ((parentNext_context next).1.trans hc) hs'
      (fun j => (hm' j).trans (hm j)) (hw'.trans hw) refs (loc.next next)
    exact ⟨SpineStep.step hop rfl (by intro h; cases h) next stores, effect⟩

def encodedMask : U256 := Nat.toU256 (2 ^ 160 - 1)

theorem twice_mask (a : Address) : encodedMask &&& (encodedMask &&& a.toU256) = a.toU256 := by
  rw [WordBits.U256.and_comm encodedMask a.toU256]
  change encodedMask &&& (a.toU256 &&& Nat.toU256 (2 ^ 160 - 1)) = _
  rw [Address.toU256_and_mask160, WordBits.U256.and_comm]
  exact Address.toU256_and_mask160 a

end Blanc.V4.Usdc.V1Walk
