import Blanc.Lift.SpineStep

/-! # Continuation proofs to individual persistent stores -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- A continuation proof aimed at one actual persistent store. The suffix condition
keeps each location tied to the original frame, including inside an internal helper. -/
def BeforeStore (F w : Frame.Run.Node) (P : Prop) (nd : Frame.Run.Node)
    (_ : Option Frame.Run.Node) : Prop :=
  Frame.Run.spine nd.run <:+ Frame.Run.spine F.run → w ∈ Frame.Run.spine nd.run →
    IsSStoreNode w → P

instance {F w : Frame.Run.Node} {P : Prop} : SpineStep (BeforeStore F w P) where
  step hop _ noStore next k loc later stored := by
    rw [spine_of_parentNext_some next] at loc later
    apply k ((List.suffix_cons _ _).trans loc) _ stored
    rcases List.mem_cons.mp later with rfl | later
    · exact (noStore (Option.some.inj (hop.symm.trans stored.1))).elim
    · exact later

/-- Close a region checked to contain no store, with a separate rule for its return. -/
theorem BeforeStore.close {c : Cert} {mask : List Bool} {F w nd : Frame.Run.Node} {P : Prop} {f : SFunc} {endN : Option Frame.Run.Node}
    (checked : entriesNoSStore c.prog mask = true)
    (run : SFunc.RunSpine c nd f endN) (quiet : f.noSStore mask = true)
    (after : ∀ mid, endN = some mid → SpineSStoreP mid (fun _ => False)) : BeforeStore F w P nd endN :=
  fun _ later stored => (run.noSStore_of_tree checked quiet after w later stored).elim

/-- The actual next store is the target if its remaining continuation has no store. -/
theorem BeforeStore.atStore {c : Cert} {mask : List Bool} {F w nd : Frame.Run.Node} {P : Prop} {f : SFunc}
    {endN : Option Frame.Run.Node} (checked : entriesNoSStore c.prog mask = true)
    (run : SFunc.RunSpine c nd (.next (.plain .sstore) f) endN)
    (quiet : f.noSStore mask = true) (after : ∀ mid, endN = some mid → SpineSStoreP mid (fun _ => False))
    (atNode : nd = w → P) : BeforeStore F w P nd endN := by
  cases run with
  | next _ _ next _ tail =>
    intro _ later stored
    rw [spine_of_parentNext_some next] at later
    rcases List.mem_cons.mp later with rfl | later
    · exact atNode rfl
    · exact (tail.noSStore_of_tree checked quiet after w later stored).elim

/-- Enter an internal helper actually reached before the target store, retaining its continuation
when it returns. -/
theorem BeforeStore.enterCall {cert : Cert} {F w nd : Frame.Run.Node} {P : Prop} {idx : Nat} {g f : SFunc}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory} {W : World} {d : U256}
    {rest : List U256} (found : cert.prog[idx]? = some g)
    (run : SFunc.RunSpine cert nd (.callNext idx f) endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: rest) (hm : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx ek, SFunc.RunSpine cert nx g ek → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      (∀ mid, ek = some mid → SFunc.RunSpine cert mid f endN) → BeforeStore F w P nx ek) :
    BeforeStore F w P nd endN := by
  cases run with
  | callHalt d hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact SpineStep.step (R := BeforeStore F w P) hop rfl (by intro h; cases h) next
      (k _ none subrun ((parentNext_context next).1.trans hc) (List.cons.inj st).2.symm
        (byteEq_of_eq burn.memory_eq hm) (burn.world_eq.trans hw) (fun _ h => by cases h))
  | @callRet _ nx mid _ e _ _ _ d _ hg hop next burn subrun _ cont =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact SpineStep.step (R := BeforeStore F w P) hop rfl (by intro h; cases h) next
      (k nx (some mid) subrun ((parentNext_context next).1.trans hc) (List.cons.inj st).2.symm
        (byteEq_of_eq burn.memory_eq hm) (burn.world_eq.trans hw)
        (fun _ h => by cases Option.some.inj h; exact cont))

/-- Writing the key at zero and then the base at 32 prepares exactly the ordinary mapping input. -/
theorem readMapping (mem : Memory) (key base : U256) :
    (((mem.write 0 key.toBytes).write 32 base.toBytes).read 0 64).1 = key.toBytes ++ base.toBytes := by
  have first : ((mem.write 0 key.toBytes).write 32 base.toBytes).wordAt 0 = key := by
    rw [Memory.wordAt_write_disjoint _ _ _ _ (.inr (by decide)), Memory.wordAt_write_self]
  rw [show (64 : Nat) = 32 + 32 from rfl, Memory.read_append, Memory.read_wordAt_bytes,
    Memory.read_wordAt_bytes, first, Memory.wordAt_write_self]

/-- An input to an actually reached hash along the walk is in the original spine's hash list. -/
theorem BeforeStore.hashInput {cert : Cert} {F w nd : Frame.Run.Node} {P : Prop} {f : SFunc} {endN : Option Frame.Run.Node}
    {i len : U256} {rest : List U256} {mem : Memory}
    (run : SFunc.RunSpine cert nd (.next (.plain .keccak256) f) endN)
    (stack : nd.start.state.stack = i :: len :: rest) (memory : nd.start.state.memory.ByteEq mem)
    (k : (mem.read i.toNat len.toNat).1 ∈ (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)) →
      BeforeStore F w P nd endN) : BeforeStore F w P nd endN := by
  intro loc later stored
  have observed : nd ∈ Frame.Run.spine F.run := loc.subset (spine_self_mem nd)
  have op : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .keccak256)) := by
    cases run with
    | next hop _ _ _ _ => exact hop
  have raw := nodeHash_keccak op stack
  have readEq : (nd.start.state.memory.read i.toNat len.toNat).1 = (mem.read i.toNat len.toNat).1 :=
    Memory.read_eq_of_agreeOn (memory.agreeOn _ _)
  have input : hashedAt? (bare nd) = some (mem.read i.toNat len.toNat).1 := by
    unfold nodeHash at raw
    cases input : hashedAt? (bare nd) with
    | none => rw [input] at raw; cases raw
    | some bytes =>
      rw [input, Option.toList_some, List.singleton_inj, readEq] at raw
      exact congrArg some raw
  exact k (List.mem_filterMap.mpr ⟨nd, observed, input⟩) loc later stored

/-- Walk a mapping hash and expose both its exact digest and its recorded input. -/
theorem BeforeStore.mappingHash {cert : Cert} {F w nd : Frame.Run.Node} {P : Prop} {f : SFunc}
    {endN : Option Frame.Run.Node} {ctx : CallContext} {mem : Memory} {W : World}
    {key base : U256} {rest : List U256}
    (run : SFunc.RunSpine cert nd (.next (.plain .keccak256) f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = 0 :: 64 :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (input : (mem.read 0 64).1 = key.toBytes ++ base.toBytes)
    (k : ∀ nx, SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = keccakTwoWords key base :: rest → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W →
      key.toBytes ++ base.toBytes ∈ (Frame.Run.spine F.run).filterMap (fun y => hashedAt? (bare y)) →
      BeforeStore F w P nx endN) : BeforeStore F w P nd endN := by
  refine BeforeStore.hashInput (F := F) (w := w) (P := P) run hst hm ?_
  intro observed
  change (mem.read 0 64).1 ∈ _ at observed
  rw [input] at observed
  refine cpsStep_keccak256 (R := BeforeStore F w P) run hc hst hm hw ?_
  intro nx next cx stack memory world
  change nx.start.state.stack = keccakBytes (mem.read 0 64).1 :: rest at stack
  rw [input] at stack
  exact k nx next cx stack memory world observed

end Blanc.Lift
